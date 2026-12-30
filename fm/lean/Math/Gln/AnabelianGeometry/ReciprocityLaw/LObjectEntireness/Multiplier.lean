import Gln.AnabelianGeometry.ReciprocityLaw.LObjectEntireness.CupProduct
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Lifting
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Multiplier
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Subquotients
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
open NumberField Filter Topology Matrix LObject DeRham DeRham.Multiplier

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {p : ℕ} [Fact p.Prime]
  (P : Presentation X) (V : X.topLevel.Layer p)

def topRep : GaloisGroup K →ₜ* GL (Fin V.N) ℚ_[p] := V.ρ

theorem isClass_dotProduct (v : Fin V.N → ℚ_[p]) : IsClass fun x : X.Δ => v ⬝ᵥ V.cls x :=
  ⟨continuous_const.dotProduct (V.continuousOn_cls.comp_continuous continuous_subtype_val
    fun x => ⟨trivial, x.2⟩),
    fun x y => by rw [← dotProduct_add, ← V.cls_mul ⟨trivial, x.2⟩ ⟨trivial, y.2⟩]; rfl⟩

def cupMatrix : Matrix (Fin V.N) (Fin V.N) ℚ_[p] :=
  ∑ i, (vecMulVec (V.cls (P.a i)) (V.cls (P.b i)) - vecMulVec (V.cls (P.b i)) (V.cls (P.a i)))

theorem cupProduct_dotProduct (u v : Fin V.N → ℚ_[p]) :
    cupProduct P.a P.b (fun x => u ⬝ᵥ V.cls x) (fun x => v ⬝ᵥ V.cls x) = u ⬝ᵥ cupMatrix P V *ᵥ v := by
  simp [cupProduct, cupMatrix, -Finset.sum_sub_distrib, sum_mulVec, dotProduct_sum, sub_mulVec,
    vecMulVec_mulVec, dotProduct_comm v, mul_comm]

variable {P} (hP : P.n = 0)
include hP

theorem IsClass.exists_dotProduct {f : X.Δ → ℚ_[p]} (hf : IsClass f) :
    ∃ v, f = fun x : X.Δ => v ⬝ᵥ V.cls x := by
  let l : X.topLevel.H1 p := ⟨fun x => f ⟨x.1.1, x.2⟩,
    hf.continuous.comp (continuous_subtype_val.subtype_val.subtype_mk _),
    fun _ _ => hf.map_mul ⟨_, _⟩ ⟨_, _⟩,
    fun _ ⟨_, hI, _⟩ => (P.cuspGroups.subset hI).elim fun i => (i.cast hP).elim0⟩
  exact ⟨_, funext fun x => Layers.Classes.apply_eq_dotProduct_cls V l ⟨⟨x, trivial⟩, x.2⟩⟩

theorem rank_ne_zero : V.N ≠ 0 := fun h => by
  have : IsEmpty (Fin V.N) := h ▸ inferInstance
  obtain ⟨f, hf, ha, -⟩ := exists_class (p := p) P.isPresentation 1 1
  obtain ⟨v, rfl⟩ := hf.exists_dotProduct V hP
  simpa [dotProduct] using ha ⟨0, by have := P.hyperbolic; omega⟩

theorem det_cupMatrix : (cupMatrix P V).det ≠ 0 := fun h => by
  obtain ⟨v, ne, hv⟩ := exists_mulVec_eq_zero_iff.2 h
  have zero := (isClass_dotProduct V v).eq_zero P.isPresentation hP fun f hf => by
    obtain ⟨u, rfl⟩ := hf.exists_dotProduct V hP
    rw [cupProduct_dotProduct, hv, dotProduct_zero]
  exact ne ((dotProductEquiv ℚ_[p] _).map_eq_zero_iff.1
    (Layers.Classes.linearMap_ext_cls V fun x hx => zero ⟨x, hx.2⟩))

variable {ε : GaloisGroup K →ₜ* ℤ_[p]ˣ} (hε : IsMultiplier P ε)
include hε

theorem exists_duality : ∃ D : Duality (topRep V), ∀ σ, D.μ σ = (ε σ).val := by
  have : NeZero V.N := ⟨rank_ne_zero V hP⟩
  have unit := (det_cupMatrix V hP).isUnit
  have cup (σ : GaloisGroup K) :
      (topRep V σ).val * cupMatrix P V * (topRep V σ).valᵀ = ((ε σ).val : ℚ_[p]) • cupMatrix P V := by
    obtain ⟨e, rfl⟩ := X.surjective σ
    have conj (x : X.Δ) : V.cls (MulAut.conjNormal e x) = (topRep V (X.proj e)).val *ᵥ V.cls x :=
      V.cls_conj ⟨e, trivial⟩ x
    refine toBilin'.injective (LinearMap.ext₂ fun u v => ?_)
    have h := hε e _ _ (isClass_dotProduct V u) (isClass_dotProduct V v)
    simp only [conj, dotProduct_mulVec _ (topRep V (X.proj e)).val, cupProduct_dotProduct] at h
    rwa [toBilin'_apply', toBilin'_apply', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      mulVec_transpose, smul_mulVec, dotProduct_smul]
  refine ⟨{
    J := (cupMatrix P V)⁻¹
    μ := (PadicInt.Coe.ringHom.toMonoidHom.comp (Units.coeHom _)).comp ε.toMonoidHom
    det_ne_zero := (isUnit_nonsing_inv_det _ unit).ne_zero
    similitude σ := ?_
    continuous := (Units.continuous_val.comp (map_continuous ε)).subtype_val
    eq_one σ hσ := ?_ }, fun _ => rfl⟩
  · change (topRep V σ).valᵀ * _ * (topRep V σ).val = ((ε σ).val : ℚ_[p]) • _
    refine ((topRep V σ).isUnit.mul ((isUnit_iff_isUnit_det _).2 unit)).mul_left_cancel ?_
    rw [← mul_assoc, ← mul_assoc, cup]
    simp [mul_nonsing_inv _ unit, mul_nonsing_inv_cancel_right _ _ unit]
  · change ((ε σ).val : ℚ_[p]) = 1
    have h := cup σ
    rw [hσ] at h
    exact smul_left_injective ℚ_[p] ((isUnit_iff_isUnit_det _).2 unit).ne_zero (by simpa using h.symm)

theorem IsMultiplier.eventually_eq (tate : AxSenTate p) {B : DeRhamRing p}
    (fontaineMazur : FontaineMazur B) (pure : Step.AbelianPure) (hX : X.IsHyperbolic)
    (ramified : X.FinitelyRamified p) (weights : ∀ v : Place K, (p : 𝓞 K) ∈ v.asIdeal → X.WeightsAt v) :
    ∀ᶠ σ in 𝓝 1, ε σ = cyclotomicCharacter _ p σ.toRingEquiv := by
  obtain ⟨V⟩ := hX.nonempty_layer X.topLevel p
  obtain ⟨D, hD⟩ := exists_duality V hP hε
  have zero := D.isWeightZero (ramified _ V) fun e => by
    obtain ⟨v, hp, hv⟩ := exists_place e
    obtain ⟨top, h₀, h₁⟩ := weights v hp p _ V ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e)
      (fun x hx => (PadicComplex.norm_extends p _).trans_lt (hv x hx)) (rank_ne_zero V hP)
    have le := hodgeTatePart_le (topRep V) e
    refine D.hasWeight_one tate (top_unique (top.ge.trans (sup_le_sup (le 0) (le 1)))) fun i hi => ?_
    interval_cases i
    exacts [ne_bot_of_le_ne_bot h₀ (le 0), ne_bot_of_le_ne_bot h₁ (le 1)]
  have := zero.finiteIndex tate (lifting B tate) fontaineMazur
    (subquotientsAreDeRham B tate (lifting B tate)) pure
  filter_upwards [(Subgroup.isOpen_of_isClosed_of_finiteIndex
    (invMonoidHom.comp (globalCyclotomic p K) * D.μ).ker
    (isClosed_singleton.preimage zero.continuous)).mem_nhds (one_mem _)] with σ hσ
  exact Units.ext (PadicInt.ext
    ((eq_of_inv_mul_eq_one (a := globalCyclotomic p K σ) (b := D.μ σ) hσ).trans (hD σ)).symm)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObjectEntireness
