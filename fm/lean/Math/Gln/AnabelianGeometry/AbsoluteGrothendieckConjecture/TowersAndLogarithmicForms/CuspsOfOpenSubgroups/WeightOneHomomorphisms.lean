import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.GaloisFixesCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
theorem padicComplex_galois_smul_mul (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a * b) = σ • a * σ • b := map_mul (galoisExtendCompletion σ) a b
theorem padicComplex_galois_smul_add (σ : padicAbsGaloisGroup p) (a b : ℂ_[p]) : σ • (a + b) = σ • a + σ • b := map_add (galoisExtendCompletion σ) a b
theorem padicComplex_galois_smul_neg₂ (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ • (-a) = -(σ • a) := map_neg (galoisExtendCompletion σ) a
theorem absGalois_smul_inv (σ : padicAbsGaloisGroup p) (a : ℂ_[p]) : σ • a⁻¹ = (σ • a)⁻¹ := map_inv₀ (galoisExtendCompletion σ) a
theorem padicComplex_galois_smul_zero (σ : padicAbsGaloisGroup p) : σ • (0 : ℂ_[p]) = 0 := map_zero (galoisExtendCompletion σ)
variable (p)

def openStabilizerSubfieldPadicComplex : Subfield ℂ_[p] where
  carrier := {c | ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U, σ • c = c}
  mul_mem' := fun ⟨U, hU⟩ ⟨U', hU'⟩ => ⟨U ⊓ U', fun σ h => by rw [padicComplex_galois_smul_mul, hU σ h.1, hU' σ h.2]⟩
  add_mem' := fun ⟨U, hU⟩ ⟨U', hU'⟩ => ⟨U ⊓ U', fun σ h => by rw [padicComplex_galois_smul_add, hU σ h.1, hU' σ h.2]⟩
  one_mem' := ⟨⊤, fun σ _ => smul_one σ⟩
  zero_mem' := ⟨⊤, fun σ _ => smul_zero σ⟩
  neg_mem' := fun ⟨U, hU⟩ => ⟨U, fun σ h => by rw [padicComplex_galois_smul_neg₂, hU σ h]⟩
  inv_mem' := fun _ ⟨U, hU⟩ => ⟨U, fun σ h => by rw [absGalois_smul_inv, hU σ h]⟩

theorem chi_apply_ne_zero (σ : padicAbsGaloisGroup p) : chi p σ ≠ 0 :=
  ((padicCyclotomicChar σ).isUnit.map (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p)).ne_zero

theorem tate_eq_zero_of_smul_eq_chi_zpow_mul (hp : p ≠ 2) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (m : ℤ) (hm : m ≠ 0)
    (c : ℂ_[p]) (hc : ∀ σ ∈ U, σ • c = chi p σ ^ m * c) : c = 0 := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3))
    (U.comap (padicInertiaSubgroup p).subtype) (hU.preimage continuous_subtype_val) m hm c fun σ hσ => ?_
  rw [chiPow_eq]
  exact hc σ hσ

theorem exists_weightOneHom_subgroupCuspGenerator_eq (X : Ctx p) (A : Arith X) (V : Subgroup X.F) [Finite (X.F ⧸ V)] (hV : IsOpen (V : Set X.F))
    (l : X.F → ℤ_[p]) (hl : IsHom p V l) :
    ∃ w ∈ WeightOneHomomorphisms A V, ∀ i, w (subgroupCuspGenerator V X.x i) = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l (subgroupCuspGenerator V X.x i)) := by
  classical
  obtain ⟨U, hU⟩ := hom_galois_subgroupCuspGenerator_eq_chi_mul p X A V hV
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (openStabilizerSubfieldPadicComplex p) ℂ_[p])
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hπ1 : ∀ (a : ℂ_[p]) (ha : a ∈ openStabilizerSubfieldPadicComplex p) (c : ℂ_[p]), (π (c * a) : ℂ_[p]) = π c * a := fun a ha c => by
    have : c * a = (⟨a, ha⟩ : openStabilizerSubfieldPadicComplex p) • c := mul_comm c a
    rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
  have hπ0 : (π 1 : ℂ_[p]) = 1 := by
    have := congrArg (fun f => ((f (1 : openStabilizerSubfieldPadicComplex p) : openStabilizerSubfieldPadicComplex p) : ℂ_[p])) hπ
    simpa using this
  let y : subgroupCusps V X.x → V := fun i => ⟨subgroupCuspGenerator V X.x i, subgroupCuspGenerator_mem X.x V hV i⟩
  have h0 : (fun _ => 0) ∈ WeightOneHomomorphisms A V := ⟨continuousOn_const, fun _ _ _ _ => by simp, U, U.isOpen,
    fun u hu v hv => ⟨(hU u hu).1 v hv, by simp [padicComplex_galois_smul_zero]⟩⟩
  have hiso : Isometry (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) :=
    AddMonoidHomClass.isometry_of_norm _ (fun a => AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota_norm a)
  have hφ : isContinuousHomToCp p V (fun v : V => AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l v)) :=
    ⟨hiso.continuous.comp (hl.1.comp_continuous continuous_subtype_val fun v => v.2),
      fun u v => by simp only [Subgroup.coe_mul, hl.2 _ u.2 _ v.2, map_add]⟩
  have main : ∀ c : ℂ_[p], ∃ w ∈ WeightOneHomomorphisms A V, ∀ i, w (y i) = π (c * (fun v : V => AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l v)) (y i)) := by
    refine Submodule.span_induction
      (p := fun φ _ => ∀ c : ℂ_[p], ∃ w ∈ WeightOneHomomorphisms A V, ∀ i, w (y i) = π (c * φ (y i))) ?_ ?_ ?_ ?_ (A.ht V hV _ hφ)
    · rintro ψ ⟨hψ, k, H, hH, hk⟩ c
      let Ψ : X.F → ℂ_[p] := fun z => if h : z ∈ V then ψ ⟨z, h⟩ else 0
      have hΨ : ∀ z (h : z ∈ V), Ψ z = ψ ⟨z, h⟩ := fun z h => dif_pos h
      have hΨc : ContinuousOn Ψ V := by
        rw [continuousOn_iff_continuous_restrict]
        exact hψ.1.congr fun z => (hΨ z z.2).symm
      have hΨa : ∀ u ∈ V, ∀ u' ∈ V, Ψ (u * u') = Ψ u + Ψ u' := fun u hu u' hu' => by
        rw [hΨ _ (V.mul_mem hu hu'), hΨ _ hu, hΨ _ hu']; exact hψ.2 ⟨u, hu⟩ ⟨u', hu'⟩
      have hfix : ∀ i, ∀ σ ∈ (U : Subgroup (padicAbsGaloisGroup p)) ⊓ H ⊓ A.G1,
          σ • ψ (y i) = chi p σ ^ (1 - k) * ψ (y i) := by
        rintro i σ ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨hu, e1⟩ := hk ⟨σ, h3⟩ h2 (y i)
        have e2 := (hU ⟨σ, h3⟩ h1).2 i Ψ hΨc hΨa
        rw [hΨ _ hu, hΨ _ (y i).2] at e2
        have e3 : chi p σ ^ k * σ • ψ (y i) = chi p σ * ψ (y i) := e1.symm.trans e2
        have hn := chi_apply_ne_zero p σ
        rw [zpow_sub₀ hn, zpow_one]
        field_simp
        linear_combination e3
      have hop : IsOpen (((U : Subgroup (padicAbsGaloisGroup p)) ⊓ H ⊓ A.G1 : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
        (U.isOpen.inter hH).inter A.G1_open
      by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨U', hU'⟩ := (π c).2
        refine ⟨fun z => π c * Ψ z, ⟨continuousOn_const.mul hΨc, fun u hu u' hu' => by
          simp only [hΨa u hu u' hu', mul_add], H ⊓ U', hH.inter U'.isOpen, fun u hu v hv => ?_⟩, fun i => ?_⟩
        · obtain ⟨h1, e1⟩ := hk u hu.1 ⟨v, hv⟩
          refine ⟨h1, ?_⟩
          simp only []
          rw [hΨ _ h1, hΨ _ hv, e1, padicComplex_galois_smul_mul, hU' u hu.2, zpow_one]; ring
        · have : ψ (y i) ∈ openStabilizerSubfieldPadicComplex p := ⟨⟨_, hop⟩, fun σ hσ => by simpa using hfix i σ hσ⟩
          simp only []
          rw [hπ1 _ this, hΨ _ (y i).2]
      · refine ⟨_, h0, fun i => ?_⟩
        rw [tate_eq_zero_of_smul_eq_chi_zpow_mul p X.hyp.1.1 _ hop (1 - k) (by omega) _ (hfix i)]
        simp
    · intro c
      exact ⟨_, h0, fun i => by simp⟩
    · intro φ φ' _ _ h h' c
      obtain ⟨w, ⟨a1, a2, W, a3, a4⟩, hw⟩ := h c
      obtain ⟨w', ⟨b1, b2, W', b3, b4⟩, hw'⟩ := h' c
      refine ⟨fun z => w z + w' z, ⟨a1.add b1, fun u hu u' hu' => by
        simp only [a2 u hu u' hu', b2 u hu u' hu']; ring, W ⊓ W', a3.inter b3, fun u hu v hv =>
          ⟨(a4 u hu.1 v hv).1, ?_⟩⟩, fun i => ?_⟩
      · simp only [(a4 u hu.1 v hv).2, (b4 u hu.2 v hv).2, padicComplex_galois_smul_add]; ring
      · simp only [hw, hw', Pi.add_apply, mul_add, map_add]; rfl
    · intro a φ _ h c
      obtain ⟨w, hw, hw'⟩ := h (c * a)
      exact ⟨w, hw, fun i => by rw [hw' i, Pi.smul_apply, smul_eq_mul, mul_assoc]⟩
  obtain ⟨w, hw, hw'⟩ := main 1
  refine ⟨w, hw, fun i => (hw' i).trans ?_⟩
  have hK : AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l (subgroupCuspGenerator V X.x i)) ∈ openStabilizerSubfieldPadicComplex p := ⟨⊤, fun σ _ => padicAbsGalois_smul_algebraMap σ _⟩
  exact (hπ1 _ hK 1).trans (by rw [hπ0, one_mul])

end
end AbsoluteGrothendieck.CrossedProductTowers.CP
