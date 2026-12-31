import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.ChainComplexComparison
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Main
import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.DoubleCosetPushforward
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped NumberField Classical
open ArithmeticGroupCohomology (Level Fn Induces)
noncomputable section
namespace ArtinGaloisProofs.x2fin

def Spn (T H : Type) [CommRing T] [Algebra ℂ T] [AddCommGroup H] [Module T H] : Prop :=
  ∃ (m : ℕ) (v : Fin m → H), ∀ x, ∃ z : Fin m → ℂ, x = ∑ j, algebraMap ℂ T (z j) • v j

theorem Spn.of_equiv {T H H' : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup H] [Module T H] [AddCommGroup H'] [Module T H']
    (h : Spn T H') (e : H ≃ₗ[T] H') : Spn T H := by
  obtain ⟨m, v, hv⟩ := h
  refine ⟨m, fun j => e.symm (v j), fun x => ?_⟩
  obtain ⟨z, hz⟩ := hv (e x)
  exact ⟨z, by simpa [map_sum] using congrArg e.symm hz⟩

theorem Spn.prod {T H H' : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup H] [Module T H] [AddCommGroup H'] [Module T H']
    (h : Spn T H) (h' : Spn T H') : Spn T (H × H') := by
  obtain ⟨m, v, hv⟩ := h
  obtain ⟨m', v', hv'⟩ := h'
  refine ⟨m + m', Fin.append (fun j => (v j, 0)) (fun j => (0, v' j)), fun x => ?_⟩
  obtain ⟨z, hz⟩ := hv x.1
  obtain ⟨z', hz'⟩ := hv' x.2
  refine ⟨Fin.append z z', ?_⟩
  rw [Fin.sum_univ_add]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, hz, hz']

theorem Spn.of_inj {T H H' : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup H] [Module T H] [AddCommGroup H'] [Module ℂ H']
    [Module.Finite ℂ H'] (β : H →+ H') (hi : Function.Injective β) (hc : ∀ (c : ℂ) x, β (algebraMap ℂ T c • x) = c • β x) :
    Spn T H := by
  letI : Module ℂ H := Module.compHom H (algebraMap ℂ T)
  let L : H →ₗ[ℂ] H' := { toFun := β, map_add' := map_add β, map_smul' := hc }
  haveI : Module.Finite ℂ H := Module.Finite.of_injective L hi
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := ℂ) (M := H)
  refine ⟨m, v, fun x => ?_⟩
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hv ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range v))
  exact ⟨z, hz.symm⟩

variable {𝒢 Γ N T : Type} [Group 𝒢] [Group Γ] [CommRing T] [Algebra ℂ T] [AddCommGroup N] [Module ℂ N]

theorem ind_inj {R : Type} [CommRing R] (M : Rep T Γ) (M' : Rep R Γ) (b : M.V →+ M'.V) (r : M'.V →+ M.V)
    (hr : ∀ x, r (b x) = x) (hb : ∀ γ x, b (M.ρ γ x) = M'.ρ γ (b x)) (hr' : ∀ γ x, r (M'.ρ γ x) = M.ρ γ (r x)) (n : ℕ)
    (A : ∀ c : ℂ, T) (B : ∀ c : ℂ, R) (hc : ∀ c x, b (A c • x) = B c • b x) :
    ∃ β : groupCohomology M n →+ groupCohomology M' n, Function.Injective β ∧ ∀ c x, β (A c • x) = B c • β x := by
  obtain ⟨β, hβ, hl, -⟩ := ArithmeticGroupCohomology.semiMap R T Γ Γ (MonoidHom.id Γ) M M' b n hb
  obtain ⟨β', hβ', -, -⟩ := ArithmeticGroupCohomology.semiMap T R Γ Γ (MonoidHom.id Γ) M' M r n hr'
  refine ⟨β, Function.LeftInverse.injective (g := β') fun x => ?_, fun c x => hl (B c) (A c) (fun y => hc c y) x⟩
  induction x using groupCohomology_induction_on with | @h z => ?_
  obtain ⟨z', h1, h2⟩ := hβ z
  obtain ⟨z'', h3, h4⟩ := hβ' z'
  rw [h2, h4]
  congr 1
  apply (ModuleCat.mono_iff_injective (groupCohomology.iCocycles M n)).1 inferInstance
  funext γ
  exact (h3 γ).trans ((congrArg r (h1 γ)).trans (hr _))

section levels
variable (L L' : Level ℂ 𝒢) (a : L.Act T) (ρ : Representation ℂ Γ N) (ι : Γ →* 𝒢)

theorem algebraMap_smul_val (c : ℂ) (f : Fn a N) (g : 𝒢) : (algebraMap ℂ T c • f).val g = c • f.val g := by
  rw [algebraMap_smul]; rfl

theorem sub_val (hχ : L.χ = 1) (f : Fn a N) {k : 𝒢} (hk : k ∈ L.K) (g : 𝒢) : f.val (g * k) = f.val g :=
  (f.2 ⟨k, hk⟩ g).trans (by simp [hχ, Fn.val])

def incl (hχ : L.χ = 1) (hχ' : L'.χ = 1) (hle : L'.K ≤ L.K) : Fn a N →+ Fn L'.scalarHeckeAction N where
  toFun f := ⟨f.val, fun k g => (sub_val L a hχ f (hle k.2) g).trans (by simp [hχ'])⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable [Fintype (L.K ⧸ L'.K.subgroupOf L.K)]

theorem avg_inv (hχ' : L'.χ = 1) (f : Fn L'.scalarHeckeAction N) (k : L.K) (g : 𝒢) :
    ∑ q : L.K ⧸ L'.K.subgroupOf L.K, f.val (g * k.1 * (q.out : L.K).1) =
      ∑ q : L.K ⧸ L'.K.subgroupOf L.K, f.val (g * (q.out : L.K).1) := by
  refine Fintype.sum_equiv (MulAction.toPerm k) _ _ fun q => ?_
  have h : ((k • q).out : L.K)⁻¹ * (k * q.out) ∈ L'.K.subgroupOf L.K := QuotientGroup.eq.1 <| by
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have e : g * k.1 * (q.out : L.K).1 = g * ((k • q).out : L.K).1 * (((k • q).out : L.K)⁻¹ * (k * q.out)).1 := by
    simp [mul_assoc]
  show f.val _ = f.val (g * ((k • q).out : L.K).1)
  rw [e, sub_val L' L'.scalarHeckeAction hχ' f (Subgroup.mem_subgroupOf.1 h)]

def avg (hχ : L.χ = 1) (hχ' : L'.χ = 1) : Fn L'.scalarHeckeAction N →+ Fn a N where
  toFun f := ⟨fun g => (Fintype.card (L.K ⧸ L'.K.subgroupOf L.K) : ℂ)⁻¹ • ∑ q : L.K ⧸ L'.K.subgroupOf L.K, f.val (g * (q.out : L.K).1),
    fun k g => (congrArg _ (avg_inv L L' hχ' f k g)).trans (by simp [hχ])⟩
  map_zero' := Fn.ext fun g => by
    show (Fintype.card (L.K ⧸ L'.K.subgroupOf L.K) : ℂ)⁻¹ • ∑ q : L.K ⧸ L'.K.subgroupOf L.K, (0 : N) = 0
    simp
  map_add' f f' := Fn.ext fun g => by
    show (Fintype.card (L.K ⧸ L'.K.subgroupOf L.K) : ℂ)⁻¹ • ∑ q : L.K ⧸ L'.K.subgroupOf L.K,
      (f.val (g * (q.out : L.K).1) + f'.val (g * (q.out : L.K).1)) = _
    rw [Finset.sum_add_distrib, smul_add]; rfl

theorem avg_incl (hχ : L.χ = 1) (hχ' : L'.χ = 1) (hle : L'.K ≤ L.K) (f : Fn a N) :
    avg L L' a hχ hχ' (incl L L' a hχ hχ' hle f) = f := by
  refine Fn.ext fun g => ?_
  show _ • ∑ q : L.K ⧸ L'.K.subgroupOf L.K, f.val (g * (q.out : L.K).1) = _
  rw [Finset.sum_congr rfl fun q _ => sub_val L a hχ f (q.out : L.K).2 g, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

theorem finitelySpanned_of_smaller_level (hχ : L.χ = 1) (hχ' : L'.χ = 1) (hle : L'.K ≤ L.K) (n : ℕ)
    (hfin : Module.Finite ℂ (AutomorphicCohomology.coefficientCohomology L'.scalarHeckeAction ρ ι n)) : Spn T (AutomorphicCohomology.coefficientCohomology a ρ ι n) := by
  obtain ⟨β, hi, hc⟩ := ind_inj (AutomorphicCohomology.coefficientModule a ρ ι) (AutomorphicCohomology.coefficientModule L'.scalarHeckeAction ρ ι) (incl L L' a hχ hχ' hle) (avg L L' a hχ hχ')
    (avg_incl L L' a hχ hχ' hle) (fun γ f => Fn.ext (a := L'.scalarHeckeAction) (N := N) fun g => rfl)
    (fun γ f => Fn.ext (a := a) (N := N) fun g => by
      show _ • ∑ q : L.K ⧸ L'.K.subgroupOf L.K, ρ γ (f.val ((ι γ)⁻¹ * (g * (q.out : L.K).1))) =
        ρ γ (_ • ∑ q : L.K ⧸ L'.K.subgroupOf L.K, f.val ((ι γ)⁻¹ * g * (q.out : L.K).1))
      rw [map_smul, map_sum]
      simp only [mul_assoc]) n (algebraMap ℂ T) (fun c => c) (fun c f => Fn.ext (a := L'.scalarHeckeAction) (N := N) fun g => by
      refine (algebraMap_smul_val L a c f g).trans ?_
      exact (algebraMap_smul_val (N := N) L' L'.scalarHeckeAction c (incl (N := N) L L' a hχ hχ' hle f) g).symm)
  exact Spn.of_inj β hi hc

end levels
end ArtinGaloisProofs.x2fin
