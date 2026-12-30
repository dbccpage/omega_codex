import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.InvariantForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.TowerAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormKillingGenerator

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem conj_mem_weightOneHoms_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (hE : T.E = ⊤) {V : Subgroup X.F} [hN : V.Normal]
    (hV : IsOpen (V : Set X.F)) {w : X.F → ℂ_[p]} (hw : w ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A V) {g : T.KK} (hg : T.IsFormOfHomomorphism V w g) (t : X.F) :
    (fun v => w (t⁻¹ * v * t)) ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A V ∧ T.IsFormOfHomomorphism V (fun v => w (t⁻¹ * v * t)) (T.a t g) := by
  have := (h.gal X A T.toPre0AtEveryPrime V hV).1
  obtain ⟨Dx, hD, -⟩ := (h.om X A T V hV).2
  have h1 := (((h.om X A T V hV).1 w hw).2 g hg).2.2.2.2 ⟨SemidirectProduct.inl t, mem_geometricGroup_of_eq_top_atEveryPrime T.toPre0AtEveryPrime hE t⟩ V
    (fun v => w (t⁻¹ * v * t)) Dx hD (by
      intro v v' hv
      have e : v' = t * v * t⁻¹ := by
        apply SemidirectProduct.inl_injective (φ := A.ρ1)
        rw [hv, map_mul, map_mul, map_inv]
      subst e
      refine ⟨⟨fun h1 => ?_, fun h1 => hN.conj_mem v h1 t⟩, ?_⟩
      · simpa [mul_assoc] using hN.conj_mem _ h1 t⁻¹
      · simp [chi, mul_assoc]
        exact (one_smul (padicAbsGaloisGroup p) (w v)).symm)
  rw [← geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (mem_geometricGroup_of_eq_top_atEveryPrime T.toPre0AtEveryPrime hE t), ← geometricAction_eq_act_inl_atEveryPrime T.toPre0AtEveryPrime (mem_geometricGroup_of_eq_top_atEveryPrime T.toPre0AtEveryPrime hE t), towerAct_coordinate_atEveryPrime T.toPre0AtEveryPrime hE, hD,
    mul_one] at h1
  exact h1

theorem mem_weightOneHoms_of_restrict_atEveryPrime {V H : Subgroup X.F} [hN : V.Normal] (hV : IsOpen (V : Set X.F)) (hle : V ≤ H)
    {W : X.F → ℂ_[p]} (hW : ∀ a ∈ H, ∀ b ∈ H, W (a * b) = W a + W b) (hw : W ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A V) :
    W ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A H := by
  have hH : IsOpen (H : Set X.F) := Subgroup.isOpen_mono hle hV
  obtain ⟨hc, -, U, hU, hu⟩ := hw
  obtain ⟨U', hU'⟩ := AbsoluteGrothendieck.CrossedProductTowers.CP.exists_openSubgroup_action_mapsTo_open p A.G1_open A.ρ1 A.cont H hH
  have : V.FiniteIndex := by
    have := V.quotient_finite_of_isOpen hV
    exact Subgroup.finiteIndex_of_finite_quotient
  have h1 : W 1 = 0 := by simpa using hW 1 H.one_mem 1 H.one_mem
  have hpow : ∀ a ∈ H, ∀ n : ℕ, W (a ^ n) = n * W a := by
    intro a ha n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, hW _ (H.pow_mem ha n) _ ha, ih]; push_cast; ring
  refine ⟨fun a ha => ContinuousAt.continuousWithinAt ?_, hW, U ⊓ U'.toSubgroup, hU.inter U'.isOpen,
    fun u hu1 v hv => ⟨hU' u hu1.2 v hv, ?_⟩⟩
  · have c1 : ContinuousAt (fun b : X.F => a⁻¹ * b) a := (continuous_const.mul continuous_id).continuousAt
    have m1 : (V : Set X.F) ∈ nhds (a⁻¹ * a) := hV.mem_nhds (by simp [V.one_mem])
    have c2 : ContinuousAt (fun b : X.F => W a + W (a⁻¹ * b)) a :=
      continuousAt_const.add (ContinuousAt.comp (f := fun b : X.F => a⁻¹ * b) (hc.continuousAt m1) c1)
    refine c2.congr ?_
    filter_upwards [hH.mem_nhds ha] with b hb
    rw [← hW a ha _ (H.mul_mem (H.inv_mem ha) hb), mul_inv_cancel_left]
  · have hn : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
    have h2 := (hu u hu1.1 _ (V.pow_index_mem v)).2
    rw [map_pow, hpow _ (hU' u hu1.2 v hv), hpow _ hv] at h2
    have h3 : (u : padicAbsGaloisGroup p) • (V.index : ℂ_[p]) = V.index :=
      map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (u : padicAbsGaloisGroup p)) _
    have h4 : (u : padicAbsGaloisGroup p) • ((V.index : ℂ_[p]) * W v) =
        (u : padicAbsGaloisGroup p) • (V.index : ℂ_[p]) * (u : padicAbsGaloisGroup p) • W v := smul_mul' (u : padicAbsGaloisGroup p) _ _
    rw [h4, h3] at h2
    apply mul_left_cancel₀ hn
    rw [h2]; ring

theorem mem_formsKillingKernel_of_fixed_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) (hE : T.E = ⊤) {Q : Type} [Group Q] (f : X.F →* Q)
    {V H : Subgroup X.F} [hN : V.Normal] (hV : IsOpen (V : Set X.F)) (hk : f.ker ≤ V) (hle : V ≤ H) {g : T.KK}
    (hg : g ∈ FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f V) (hH : ∀ t ∈ H, T.a t g = g) : g ∈ FormsKillingKernelAtEveryPrime T.toPre0AtEveryPrime f H := by
  obtain ⟨w, hw, h0, hg⟩ := hg
  have hHo : IsOpen (H : Set X.F) := Subgroup.isOpen_mono hle hV
  have : V.FiniteIndex := by
    have := V.quotient_finite_of_isOpen hV
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, t, W, ht, hW, hWV⟩ := exists_transfer_of_normal_of_le V H hle w hw.2.1
  set c : Qb p := ((n + 1 : ℕ) : Qb p)⁻¹ with hc
  have hs := characterDifferential_sum_atEveryPrime h.gal h.om T hV (w := fun i v => w ((t i)⁻¹ * v * t i)) (g := fun _ => g)
    (fun i => (conj_mem_weightOneHoms_atEveryPrime h T hE hV hw hg (t i)).1)
    (fun i => by simpa only [hH _ (ht i)] using (conj_mem_weightOneHoms_atEveryPrime h T hE hV hw hg (t i)).2) (fun _ => c) Finset.univ
  have e1 : ∑ _j : Fin (n + 1), algebraMap (Qb p) T.KK c * g = g := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      ← map_natCast (algebraMap (Qb p) T.KK), ← map_mul, hc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.succ_ne_zero), map_one, one_mul]
  rw [e1] at hs
  have e2 : ∀ v ∈ V, ∑ j : Fin (n + 1), algebraMap (Qb p) ℂ_[p] c * w ((t j)⁻¹ * v * t j) =
      algebraMap (Qb p) ℂ_[p] c * W v := fun v hv => by rw [hWV v hv, Finset.mul_sum]
  have k1 := mem_weightOne_congr_atEveryPrime hs.1 e2
  have k2 := characterDifferential_congr_atEveryPrime T.toPre0AtEveryPrime hs.2 e2
  have k3 : (fun v => algebraMap (Qb p) ℂ_[p] c * W v) ∈ CrossedProductTowers.WeightOneHomomorphismsAtEveryPrime A H :=
    mem_weightOneHoms_of_restrict_atEveryPrime hV hle (fun a ha b hb => by rw [hW a ha b hb, mul_add]) k1
  obtain ⟨g', hg'⟩ := exists_characterDifferential_atEveryPrime h.gal h.om T hHo k3
  have k4 := characterDifferential_unique_atEveryPrime h.gal h.om T hV k1 k2 (characterDifferential_restrict_atEveryPrime h.gal h.om T hHo k3 hg' hV hle).2
  refine ⟨_, k3, fun v hv => ?_, k4 ▸ hg'⟩
  show _ * W v = 0
  rw [hWV v (hk hv), Finset.sum_eq_zero fun i _ => h0 _ (by simp [hv]), mul_zero]

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
