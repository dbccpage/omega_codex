import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.VanishingEstimate

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.P ProPGrothendieck.SurfaceGroupOuterActions.A Filter Topology
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem gr_of : FixingNormalSubgroupKillsImage := by
  intro p hp Y A f N hA hf nN N0 iv V₀ o₀ l₀ h₀
  classical
  obtain ⟨G, g1, g2, H, pw⟩ := gr_ad Y
  have mA : ∀ w ∈ A.support, ∀ k ∈ w, k ∈ G := fun w s k o => g1 k (hA w s k o)
  obtain rfl : f = fun l => A.sum fun w a => a • w.foldr lg l := funext hf
  have T := natural_operator_sum_words H A mA
  obtain ⟨x, xN, x1⟩ : ∃ x ∈ N, x ≠ 1 := by
    by_contra o
    push Not at o
    exact N0 ((Subgroup.eq_bot_iff_forall N).2 o)
  generalize hL : A.support.sup List.length = L at *
  have p2 := hp.1.two_le
  have cT : IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  have cD := characteristic_depthLayer cT (L + 3)
  obtain ⟨g, x₀, l', sf₀, B₀⟩ := exists_surface_generators_dual_basis Y cT.1
  have iD : L + 3 ≤ (depthLayer (⊤ : Subgroup Y.Q) (L + 3)).index := by
    have d := pow_card_dvd_relIndex_of_dual_basis B₀ (O := depthLayer ⊤ (L + 3)) (n := L + 3) fun y a i => a.2 _ (B₀.1 i).1
    rw [Subgroup.relIndex_top_right] at d
    have := (depthLayer (⊤ : Subgroup Y.Q) (L + 3)).quotient_finite_of_isOpen cD.1
    have g0 : Fintype.card (Fin g ⊕ Fin g) ≠ 0 := by have := sf₀.1; simp; omega
    exact (Nat.lt_pow_self hp.1.one_lt).le.trans ((Nat.le_self_pow g0 _).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) d))
  obtain ⟨V, cr, sub⟩ := exists_Cr_subset_of_isOpen Y (W := ((V₀ : Set Y.Q) ∩ {x}ᶜ) ∩ (depthLayer (⊤ : Subgroup Y.Q) (L + 3) : Set Y.Q)) ((o₀.inter isOpen_compl_singleton).inter cD.1) ⟨⟨one_mem _, fun e => x1 e.symm⟩, one_mem _⟩
  have VV₀ : V ≤ V₀ := fun y m => (sub m).1.1
  have xV : x ∉ V := fun m => (sub m).1.2 rfl
  have VD : V ≤ depthLayer ⊤ (L + 3) := fun y m => (sub m).2
  obtain ⟨h, z, m, sfV, B⟩ := exists_surface_generators_dual_basis Y cr.1
  have oP : IsOpen ((N ⊔ V : Subgroup Y.Q) : Set Y.Q) := Subgroup.isOpen_mono le_sup_right cr.1
  obtain ⟨h', x', -, sfP, -⟩ := exists_surface_generators_dual_basis Y oP
  have r1 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y V).2 h _ ⟨cr.1, z, fun _ => rfl, sfV⟩).1
  have r2 := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y (N ⊔ V)).2 h' _ ⟨oP, x', fun _ => rfl, sfP⟩).1
  have := V.quotient_finite_of_isOpen cr.1
  have i0 : V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have ix := Subgroup.relIndex_mul_index (le_sup_right : V ≤ N ⊔ V)
  have iV : L + 3 ≤ V.index := iD.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero i0) (Subgroup.index_dvd_of_le VD))
  have a2 : 2 ≤ V.relIndex (N ⊔ V) := by
    have a0 : V.relIndex (N ⊔ V) ≠ 0 := fun e => i0 (by rw [← ix, e, zero_mul])
    have a1 : V.relIndex (N ⊔ V) ≠ 1 := fun e => xV (Subgroup.relIndex_eq_one.1 e (Subgroup.mem_sup_left xN))
    omega
  have hc : 2 * h' + L + 3 ≤ Fintype.card (Fin h ⊕ Fin h) := by
    obtain ⟨t, ht⟩ : ∃ t, Y.g - 1 = t + 1 := ⟨Y.g - 2, by have := Y.sf.1; omega⟩
    rw [Fintype.card_sum, Fintype.card_fin, r1, r2, ht]
    have b1 : 2 * (N ⊔ V).index ≤ V.index := ix ▸ Nat.mul_le_mul_right _ a2
    have b2 := Nat.mul_le_mul_right (t + 1) b1
    have b3 : V.index ≤ V.index * (t + 1) := Nat.le_mul_of_pos_right _ t.succ_pos
    linarith
  obtain ⟨c, dp⟩ := dp_of p Y.Q V (proP_surfaceGroup Y) finite_forms_zmod cr
  have zero : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → (A.sum fun w a => a • w.foldr lg l) = 0 := fun l hl =>
    gr_k T cr N _ rfl B sfP (C := ∑ w ∈ A.support, ‖A w‖) (Finset.sum_nonneg fun _ _ => norm_nonneg _) (L := L) (c := c) hc (fun n l hl b y => by
      have co := characteristic_depthLayer cr n
      simpa [hL] using norm_sum_log_words_le (D := (p : ℝ) ^ (n + c)) (one_le_pow₀ (Nat.one_le_cast.2 hp.1.one_le)) (fun k mk => natural_operator_log H mk) co.1 (fun k mk l hl R b z =>
        norm_log_le_prime_pow_mul H pw mk (g2 k mk).1 (Ke_of_Cr co (continuous_coe_pow (g2 k mk).1 _)) (dp k (g2 k mk) n _ fun _ => Iff.rfl).2 hl b z) A mA hl b y)
      (fun n l hl => iv _ (normal_of_Cr (characteristic_depthLayer cr n)) (characteristic_depthLayer cr n).1 l hl) hl
  exact (Ho_indicator_and_eq_zero_of_restrict (T.ho o₀ h₀) cr.1 VV₀).2 fun y hy => by
    have := congrFun (T.rs cr.1 VV₀ h₀) y
    rw [zero _ (Ho_indicator_and_eq_zero_of_restrict h₀ cr.1 VV₀).1, Set.indicator_of_mem hy] at this
    exact this.symm
end ProPGrothendieck.SO.A
