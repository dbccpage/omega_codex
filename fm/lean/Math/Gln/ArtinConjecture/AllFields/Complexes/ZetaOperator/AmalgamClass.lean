import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLiftMain
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.SplitLattice
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBockstein
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S}

set_option maxHeartbeats 400000 in
theorem _root_.ArtinAllFields.Zeta.mirror (κ : X.KroneckerData R) (h : H.Ok 1) (ch : (p : R) = 0) {u σ ψ} {τ : Fin (r + 1) → Chr q K} (hτ : IsBasis (p := p) S u σ τ ψ) (b : Bool)
    (rd : IsRed R q (H.red (τ σ) {b})) :
    ∃ (m : H.low.Ch →ₗ[R] (H.high 1 .univ).Ch) (ω : _) (c : Rˣ), IsHom (deg K * n + rk S : ℕ) m ∧ IsTop X S (τ σ) ω ∧
      H.FromEnd (τ σ) b ω id (norm R q (H.red (τ σ) {b}) ∘ inc _ _ ∘ m) ∧
      ∀ cap : CyclicPatchedModules.Cap r → Module.End R (H.high 1 .univ).Ch, (∀ i, IsRed R q (H.red (τ i) .univ)) →
        (∀ i, IsIteratedBockstein R q (H.red (τ (i.getD σ)) .univ) (if i = none then 2 else 1) (cap i)) →
        ∀ η, CyclicPatchedModules.deg η = r → Htpy R 0 (H.theta (kernel κ _ _) ∘ (η.map cap).prod ∘ m)
          (X.zeta S (kernel κ n n) (fun x => c.val * ∑ a, (CyclicPatchedModules.alt (some a :: η) : R) * (ψ a x).toAdd.val) H.low) := by
  obtain rfl := hτ.card
  obtain ⟨ω, U, mω, cy, one, unit, tp⟩ := exists_top X ch hτ h.lev
  obtain ⟨c, k⟩ := lattice κ h ch hτ rd mω cy one
  choose ζ hζ pa nu using k
  choose T s hom sum using H.shapiro_low
  obtain ⟨ε, th⟩ := theta_sweep κ h
  obtain ⟨δ, hδ⟩ : IsUnit (if b then 1 else -1 : ℤ) := by cases b <;> simp
  obtain ⟨m, hm⟩ : ∃ m : H.low.Ch →ₗ[R] (H.high 1 .univ).Ch,
      ⇑m = fun x => δ.val • ∑ a₂ ∈ U, ∑ a₁ ∈ T a₂, H.mirrorChainMap 1 _ .univ _ (H.sweep 1 _ .univ _ (ζ _) (s a₂ a₁ x)) :=
    ⟨δ.val • ∑ a₂ ∈ U, ∑ a₁ ∈ T a₂, H.mirrorChainMap 1 _ .univ _ ∘ₗ H.sweep 1 _ .univ _ (ζ _) ∘ₗ s a₂ a₁,
      by ext1; simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply]⟩
  obtain ⟨c', hc⟩ : IsUnit (δ.val * (U.card * ε.val) : R) := (δ.isUnit.map (Int.castRingHom R)).mul (unit.mul (ε.isUnit.map (Int.castRingHom R)))
  refine ⟨m, _, c' * c, ?_, tp, ?_, fun cap red bock η dg => ?_⟩ <;> rw [hm]
  · exact .zsmul (.sum fun _ _ => .sum fun _ _ => (((isHom_mirrorChainMap h _ _ _).2.comp (H.isHom_sweep _ _ h.lev (hζ _)).2).comp (hom _ _)).cast (by omega)) _
  · simp only [Function.comp_def, map_zsmul, map_sum, inc_mirrorChainMap h, hδ]
    have := fromEnd_sum (H := H) (τ := τ σ) (b := b) (ω := fun a : GA K 1 => Fix.map (toOne (X := X) (S := S) (χ := univ R (τ σ)) a) ω)
      (f := fun a y => H.mirrorChainMap 1 a .univ (H.high 1 {b}) (H.sweep 1 a .univ (autGrp X S a) (ζ a) y)) (rd.linear_norm ⟨p, Fact.out, ch, hτ.pow⟩) 
    have := this pa U hom sum
    exact this
  have cl (c : R) : IsClassFn S fun x => c * ∑ a, (CyclicPatchedModules.alt (some a :: η) : R) * (ψ a x).toAdd.val :=
    ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => (Filter.eventually_all.2 fun a => (hτ.cls a).smooth.eventually_eq x).mono fun _ e => by simp only [e],
      fun x v => by simp only [(hτ.cls _).princ], fun x v e => by simp only [(hτ.cls _).unram x v e]⟩
  have key a₂ a₁ : Htpy R 0 (fun x => H.theta (kernel κ _ _) ((η.map cap).prod (H.mirrorChainMap 1 _ .univ _ (H.sweep 1 _ .univ _ (ζ _) (s a₂ a₁ x)))))
      fun x => ε.val • X.zeta S (kernel κ n n) (fun x => c.val * ∑ a, (CyclicPatchedModules.alt (some a :: η) : R) * (ψ a x).toAdd.val) H.low (Sys.map _ _ Prod.fst id (s a₂ a₁ x)) := by
    obtain ⟨ζ', z, A, B⟩ := cap_sweep ch hτ κ h red cap bock dg (a := (a₁, a₂)) (Γ := autGrp X S _) (fun _ m => m.2) (hζ (a₁, a₂))
    have := (((A.left (isHom_theta h (isKernel κ _ _)).2).cast (add_neg_cancel _)).trans
      (th _ _ _ z _ (cl c) fun j x le => (B j x le).trans (nu _ j η dg x le))).right (hom a₂ a₁)
    simpa only [Function.comp_def, LinearMap.smul_apply, add_zero] using this
  refine ((Htpy.sum (s := U) fun a₂ _ => .sum (s := T a₂) fun a₁ _ => key a₂ a₁).zsmul δ).congr fun x => ?_
  simp only [Function.comp_apply, map_zsmul, ← Finset.smul_sum, ← map_sum, sum, Units.val_mul, mul_assoc, zeta_smul κ h (cl c)]
  simp only [LinearMap.smul_apply, hc, mul_smul, Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul, Finset.sum_const, map_nsmul, smul_comm U.card]

end ArtinAllFields.Zeta.AmalgamCycle
