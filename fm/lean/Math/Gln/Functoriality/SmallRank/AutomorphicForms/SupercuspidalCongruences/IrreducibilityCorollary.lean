import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SupercuspidalCongruences.RootsOfUnitySums
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CuspFormDefs
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.UnramifiedTwist
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.IsomorphismClasses
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Local
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation
open AutomorphicRepresentationsGL (Cusp)

namespace TameTaylorWilesSystems.SupercuspidalCongruence

def HeckeAlgebraConnected (m : ℕ) (K : Fld) [NumberField K] (T : Finset (Ideal Zb)) (t : Ideal Zb → ℕ)
    (θ : Ideal Zb → G → ℂˣ) (M : IntermediateField ℚ ℂ) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (_ : Algebra O ℂ) (𝕋 : Type) (_ : CommRing 𝕋) (_ : Algebra O 𝕋)
    (eig : Cusp K (Fin m) → (𝕋 →ₐ[O] ℂ)),
    CellEstimates.HeckeCongruences.AllOrNone O 𝕋 ∧ (∀ σ : ℂ ≃ₐ[O] ℂ, ∀ z ∈ M, σ z = z) ∧
    (∀ φ, ∃ π, IsWeightZeroTypedForm T t θ π ∧ eig π = φ) ∧
    (∀ (σ : ℂ ≃ₐ[O] ℂ) π, IsWeightZeroTypedForm T t θ π → ∃ π', IsWeightZeroTypedForm T t θ π' ∧ Act σ.toRingEquiv π π' ∧
      eig π' = (σ : ℂ →ₐ[O] ℂ).comp (eig π)) ∧
    ∀ π π', IsWeightZeroTypedForm T t θ π → IsWeightZeroTypedForm T t θ π' → CellEstimates.HeckeCongruences.Congr (eig π) (eig π') →
      ∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), HasCongruentHeckePolynomials ι π' π

def IrreducibilityHypothesis : Prop := ∀ (m : ℕ) (K : Fld) [NumberField K], m.Prime → m ≠ 2 → Fd K → ∃ d : ℕ,
  ∀ (T : Finset (Ideal Zb)) (t : Ideal Zb → ℕ) (θ : Ideal Zb → G → ℂˣ) (M : IntermediateField ℚ ℂ),
    GreenbergWilesCohomology.Reps (kp K) T → T.Nonempty → FiniteDimensional ℚ M →
    (∀ P ∈ T, Spl K P ∧ Dec P ≤ Gal K ∧ (t P).Prime ∧ d < t P ∧ d < GaloisComparison.qq K P) →
    ∀ π₀ : Cusp K (Fin m), IsWeightZeroTypedForm T t θ π₀ → HeckeAlgebraConnected m K T t θ M

theorem primeRankTameTypeExistence_of_irreducibility (H : IrreducibilityHypothesis) : PrimeRankTameTypeExistence := by
  intro m K _ hm h2 hK
  obtain ⟨d, hd⟩ := H m K hm h2 hK
  refine ⟨d, fun T t θ M hT hT0 hM hP π π' hπ hπ' => ?_⟩
  obtain ⟨O, _, _, 𝕋, _, _, eig, hall, hfix, hsur, hact, hcg⟩ := hd T t θ M hT hT0 hM hP π hπ
  let R : Cusp K (Fin m) → Cusp K (Fin m) → Prop := fun x y => IsWeightZeroTypedForm T t θ x ∧ IsWeightZeroTypedForm T t θ y ∧
    ((∃ (l : ℕ) (_ : Fact l.Prime) (ι : Ql l ≃+* ℂ), HasCongruentHeckePolynomials ι x y) ∨
      ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ M, σ z = z) ∧ Act σ x y)
  have key : ∀ π₁ π₂, IsWeightZeroTypedForm T t θ π₁ → IsWeightZeroTypedForm T t θ π₂ → CellEstimates.HeckeCongruences.Congr (eig π₁) (eig π₂) → R π₂ π₁ :=
    fun π₁ π₂ h1 h2 hc => ⟨h2, h1, .inl (hcg π₁ π₂ h1 h2 hc)⟩
  rcases hall (fun φ => ∃ π₁, IsWeightZeroTypedForm T t θ π₁ ∧ eig π₁ = φ ∧ Relation.ReflTransGen R π π₁) (by
    rintro σ _ ⟨π₁, h1, rfl, hc⟩
    obtain ⟨π₂, h2, ha, he⟩ := hact σ π₁ h1
    exact ⟨π₂, h2, he, hc.tail ⟨h1, h2, .inr ⟨σ.toRingEquiv, hfix σ, ha⟩⟩⟩) (by
    rintro φ φ' hc ⟨π₂, h2, rfl, hch⟩
    obtain ⟨π₁, h1, rfl⟩ := hsur φ
    exact ⟨π₁, h1, rfl, hch.tail (key π₁ π₂ h1 h2 hc)⟩) with h | h
  · obtain ⟨π₁, h1, h2, h3⟩ := h (eig π')
    obtain ⟨lam, hlam⟩ := Ideal.exists_maximal (integralClosure ℤ ℂ)
    exact h3.tail (key π' π₁ hπ' h1 ⟨lam, hlam, fun x => ⟨0, lam.zero_mem, by simp [h2]⟩⟩)
  · exact (h _ ⟨π, hπ, rfl, .refl⟩).elim

end TameTaylorWilesSystems.SupercuspidalCongruence
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem nu0 (x : WeilDeligneTheory.Pt) : BaseChangeAndInduction.nu x 0 = 1 := by
  ext a
  simp [WeilDeligneTheory.E.coe_normQuasicharacter]

theorem twist_nu_zero {x : WeilDeligneTheory.Pt} (a : LocalHarmonicAnalysis.LinkedSegments.Cl x) : BaseChangeAndInduction.tw (BaseChangeAndInduction.nu x 0) a = a := by
  unfold BaseChangeAndInduction.tw
  rw [nu0]
  have : AutomorphicRepresentationsGL.twC a.out.2 ((1 : BaseChangeAndInduction.Chr x).comp Matrix.GeneralLinearGroup.det) = a.out.2 := by
    rw [MonoidHom.one_comp]
    unfold AutomorphicRepresentationsGL.twC
    congr 1
    ext g y
    simp
  rw [this]
  exact LocalHarmonicAnalysis.LinkedSegments.cl_out a

theorem unramifiedTwist_refl {K : Fld} [NumberField K] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal) :
    PolarisedDeformation.IsUnramifiedTwistAt π π P := ⟨hP, 0, (twist_nu_zero _).symm⟩

end UnitaryFormTowers
end TameTaylorWilesSystems
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open scoped Matrix

namespace TameTaylorWilesSystems
namespace UnitaryFormTowers

theorem coord {F : Type} [Field F] {a : ℕ} (V : Submodule F (Fin a → F)) (D : Set (Fin a → F))
    (hV : ∀ d ∈ D, ∀ v ∈ V, (fun k => d k * v k) ∈ V) (hd : ∀ i j, i ≠ j → ∃ d ∈ D, d i ≠ d j)
    {v : Fin a → F} (hv : v ∈ V) {i : Fin a} (hi : v i ≠ 0) : Pi.single i 1 ∈ V := by
  classical
  have ex : ∀ j, ∃ d, j ≠ i → d ∈ D ∧ d i ≠ d j := fun j => by
    by_cases h : j = i
    · exact ⟨0, fun h' => (h' h).elim⟩
    · obtain ⟨d, hd1, hd2⟩ := hd i j (Ne.symm h); exact ⟨d, fun _ => ⟨hd1, hd2⟩⟩
  choose g hg using ex
  have key : ∀ U : Finset (Fin a), (∀ j ∈ U, j ≠ i) →
      (fun k => (∏ j ∈ U, (g j k - g j j)) * v k) ∈ V := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simpa using hv
    | insert j U hj ih =>
      intro hU
      have hU' : ∀ x ∈ U, x ≠ i := fun x hx => hU x (Finset.mem_insert_of_mem hx)
      have h1 := hV _ (hg j (hU j (Finset.mem_insert_self _ _))).1 _ (ih hU')
      have h2 := V.smul_mem (g j j) (ih hU')
      have := V.sub_mem h1 h2
      convert this using 1
      funext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_insert hj]
      ring
  set U := Finset.univ.erase i
  have hf := key U (fun j hj => Finset.ne_of_mem_erase hj)
  set f := (fun k => (∏ j ∈ U, (g j k - g j j)) * v k)
  have fi : f i ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 ?_) hi
    exact (hg j (Finset.ne_of_mem_erase hj)).2
  have fk : ∀ k, k ≠ i → f k = 0 := fun k hk =>
    mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (sub_self _)) _
  have : Pi.single i 1 = (f i)⁻¹ • f := by
    funext k
    by_cases hk : k = i
    · subst hk; simp [fi]
    · simp [hk, fk k hk]
  rw [this]; exact V.smul_mem _ hf

theorem top_of_single {F : Type} [Field F] {a : ℕ} (V : Submodule F (Fin a → F))
    (h : ∀ j, Pi.single j 1 ∈ V) : V = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w => ?_
  rw [← Finset.univ_sum_single w]
  refine Submodule.sum_mem _ fun j _ => ?_
  have : Pi.single j (w j) = w j • (Pi.single j 1 : Fin a → F) := by
    rw [← Pi.single_smul]; simp
  rw [this]; exact V.smul_mem _ (h j)

theorem irr_of_shape {l a : ℕ} [Fact l.Prime] {K k' : Fld} {P : Ideal Zb} {ρb : Rep a (kl l)}
    (h : PolarisedDeformation.Shape K k' P ρb) : Irr (loc K P) ρb := by
  obtain ⟨hle, -, -, -, X, ψ, hd, hdist, hconn⟩ := h
  have sub : ∀ g ∈ Ine P ⊓ Gal k', g ∈ loc k' P := fun g hg => ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  suffices hI : Irr (loc K P) (cj X ρb) by
    refine hI.iso ⟨X⁻¹, fun g _ => ?_⟩
    simp [cj, mul_assoc]
  intro V hV
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
  let D : Set (Fin a → kl l) := {d | ∃ g ∈ Ine P ⊓ Gal k', d = fun k => (ψ k g : kl l)}
  have hDV : ∀ d ∈ D, ∀ w ∈ V, (fun k => d k * w k) ∈ V := by
    rintro d ⟨g, hg, rfl⟩ w hw
    have hgK : g ∈ loc K P := ⟨(sub g hg).1, IntermediateField.fixingSubgroup_antitone hle (sub g hg).2⟩
    have := hV g hgK w hw
    rw [hd g (sub g hg)] at this
    simp only [TensorProductLifting.dg] at this
    convert this using 1
    funext k; simp [Matrix.mulVec_diagonal]
  have hDd : ∀ i j, i ≠ j → ∃ d ∈ D, d i ≠ d j := by
    intro i j hij
    obtain ⟨g, hg, hne⟩ := hdist i j hij
    exact ⟨_, ⟨g, hg, rfl⟩, fun e => hne (Units.ext e)⟩
  have ei := coord V D hDV hDd hv hi
  refine top_of_single V fun j => ?_
  obtain ⟨g, hg, hne⟩ := hconn j i
  have hu := hV g hg _ ei
  refine coord V D hDV hDd hu (i := j) ?_
  simpa [Matrix.mulVec_single] using hne

end UnitaryFormTowers
end TameTaylorWilesSystems
end
