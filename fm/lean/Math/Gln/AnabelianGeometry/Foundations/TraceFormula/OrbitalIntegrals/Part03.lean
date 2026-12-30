import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.ConstantExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.TwistedRepresentative
noncomputable section
open Classical Matrix MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {t : K} {x : P ka K} {N : ℤ} {J : NonUnitalMatrixSubalgebra ka K k}
  {Om : Type} [Field Om] {W' : G X k → Om} {W : GL (Fin k) K → Om}

theorem mem_zc_iff {δ c : G X k} : c ∈ TwistedCentralizer₂ X δ ↔ c⁻¹ * δ * tg X c = δ := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure (show c * δ = _ by rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h; exact h.symm)⟩
  induction h using Subgroup.closure_induction with
  | mem g hg => rw [mul_assoc, ← show g * δ = _ from hg, inv_mul_cancel_left]
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul, _root_.mul_inv_rev, ← mul_assoc, mul_assoc b⁻¹, mul_assoc b⁻¹, ha, hb]
  | inv a _ ha => conv_lhs => rw [← ha, map_inv]
                  group

theorem uc_normal (δ : G X k) : (TwistedCentralizerUnits X x δ).Normal := ⟨fun n hn c =>
  (Subgroup.closure_le ((TwistedCentralizerUnits X x δ).comap (MulAut.conj c).toMonoidHom)).2 (fun a ha => ha.elim fun g hg => Subgroup.subset_closure
    ⟨c.1 * g, by
      show (c.1 * g)⁻¹ * (c.1 * a.1 * c.1⁻¹) * (c.1 * g) ∈ _
      convert hg using 1; group⟩) hn⟩

theorem weight_twistedConj_mul_onePlus (hX : X.IsValidConstantExtension) (hW : IsTwistedClassLift X x N J W' W) (δ g : G X k) {j} (hj : j ∈ OnePlusExtendedSubalgebra X J) :
    wt X x N J W' ((g * j)⁻¹ * δ * tg X (g * j)) = wt X x N J W' (g⁻¹ * δ * tg X g) := by
  have : (g * j)⁻¹ * δ * tg X (g * j) = j⁻¹ * (g⁻¹ * δ * tg X g) * tg X j := by rw [map_mul]; group
  rw [this, wt, wt, mul_mem_cancel_right (tg_mem_JJ hX hj), mul_mem_cancel_left (inv_mem hj)]
  split_ifs with h
  · rw [(hW _ h).1 j hj]
  · rfl

theorem weight_twistedConj_out (hX : X.IsValidConstantExtension) (hW : IsTwistedClassLift X x N J W' W) (δ g : G X k) {A : Subgroup (G X k)} (hA : A ≤ OnePlusExtendedSubalgebra X J) :
    wt X x N J W' ((g : G X k ⧸ A).out⁻¹ * δ * tg X (g : G X k ⧸ A).out) = wt X x N J W' (g⁻¹ * δ * tg X g) := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul A g
  rw [hj, weight_twistedConj_mul_onePlus hX hW _ _ (hA j.2)]

theorem weight_twistedConj_centralizer_smul (hX : X.IsValidConstantExtension) (hW : IsTwistedClassLift X x N J W' W) (δ : G X k) {A : Subgroup (G X k)} (hA : A ≤ OnePlusExtendedSubalgebra X J) (c : TwistedCentralizer₂ X δ) (y : G X k ⧸ A) :
    wt X x N J W' ((c • y).out⁻¹ * δ * tg X (c • y).out) = wt X x N J W' (y.out⁻¹ * δ * tg X y.out) := by
  induction y using QuotientGroup.induction_on with
  | H g =>
    rw [show c • (g : G X k ⧸ A) = (c.1 * g : G X k) from rfl, weight_twistedConj_out hX hW _ _ hA, weight_twistedConj_out hX hW _ _ hA, map_mul, _root_.mul_inv_rev,
      ← mul_assoc, mul_assoc g⁻¹, mul_assoc g⁻¹, mem_zc_iff.1 c.2]

theorem relIndex_onePlusExtendedSubalgebra_ne_zero (hB : ClosureApproximationDescent) (H : LocalExtensionProperties X x t) (hk : 1 ≤ k) (hJ : IsNilpotentLevelSubalgebra x N J) : (Kb X x N).relIndex (OnePlusExtendedSubalgebra X J) ≠ 0 := fun h =>
  (hB ka K X ℚ k H.ok hk x N (zero_le_one.trans hJ.1)).2.2.2 (Subgroup.relIndex_eq_zero_of_le_right (fun _ => mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ) h)

theorem isBiinvariantCompactSupport_weight (hB : ClosureApproximationDescent) (H : LocalExtensionProperties X x t) (hk : 1 ≤ k) (hJ : IsNilpotentLevelSubalgebra x N J) (hW : IsTwistedClassLift X x N J W' W) : IsBiinvariantCompactSupport X x N (wt X x N J W') := by
  refine ⟨fun u h hh => ?_, ?_⟩
  · simp only [wt, mul_mem_cancel_right (mem_jj_of_mem_kb H hJ hh), mul_mem_cancel_left (mem_jj_of_mem_kb H hJ hh)]
    split_ifs with hu
    · rw [(hW u hu).2.1 h hh, ← (hW u hu).2.1 _ (conj_mem_kb H hJ.1 (mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ hu) hh), mul_assoc, mul_inv_cancel_left]
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · have hf := Set.finite_of_ncard_ne_zero ((ncard_coset_image_eq_relIndex _ _ 1).trans_ne (relIndex_onePlusExtendedSubalgebra_ne_zero hB H hk hJ))
    refine ⟨hf.toFinset.image Quotient.out, fun u hu => ⟨_, Finset.mem_image_of_mem _ (hf.mem_toFinset.2 ⟨u, ?_, rfl⟩), ?_⟩⟩
    · by_contra h; exact hu (if_neg h)
    · rw [one_mul]; exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)

theorem fo_wt_twisted_conj_mul [CharZero Om] (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) (hW : IsTwistedClassLift X x N J W' W) {δ : G X k} (m : Om)
    (h : HasFiniteOrbitSupport (TwistedCentralizerUnits X x δ) (lo X x N δ (wt X x N J W'))) :
    HasFiniteOrbitSupport (TwistedCentralizerUnits X x δ) fun y : G X k ⧸ OnePlusExtendedSubalgebra X J => wt X x N J W' (y.out⁻¹ * δ * tg X y.out) * m := by
  obtain ⟨⟨-, T, hT⟩, hs⟩ := h
  have hA : Kb X x N ≤ OnePlusExtendedSubalgebra X J := fun _ => mem_jj_of_mem_kb H hJ
  have key : ∀ g : G X k, wt X x N J W' ((g : G X k ⧸ OnePlusExtendedSubalgebra X J).out⁻¹ * δ * tg X (g : G X k ⧸ OnePlusExtendedSubalgebra X J).out) * m ≠ 0 →
      lo X x N δ (wt X x N J W') g ≠ 0 := fun g hg => by
    rw [lo, weight_twistedConj_out H.ok hW _ _ hA, ← weight_twistedConj_out H.ok hW _ _ le_rfl]; exact left_ne_zero_of_mul hg
  refine ⟨⟨fun c y => congrArg (· * m) (weight_twistedConj_centralizer_smul H.ok hW δ le_rfl c y), T.image (Subgroup.quotientMapOfLE hA), fun y => ?_⟩, fun y => ?_⟩
  · induction y using QuotientGroup.induction_on with
    | H g => exact fun hg => (hT _ (key g hg)).imp fun c hc => Finset.mem_image.2 ⟨_, hc, rfl⟩
  · induction y using QuotientGroup.induction_on with
    | H g =>
      refine fun hg => ⟨fun c hc => Subgroup.subset_closure ⟨g, mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ ?_⟩,
        ((hs _ (key g hg)).2.image (Subgroup.quotientMapOfLE hA)).subset ?_⟩
      · rw [mul_assoc]; exact QuotientGroup.eq.1 (Eq.symm hc)
      · rintro _ ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩

theorem twist_trivial_extension (g : GL (Fin k) K) : tg (one ka K) g = g := rfl
theorem baseChange_trivial_extension (g : GL (Fin k) K) : io (one ka K) g = g := rfl

theorem io_mem_jj (H1 : LocalExtensionProperties (one ka K) x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g : GL (Fin k) K} (h : g ∈ OnePlusExtendedSubalgebra (one ka K) J) : io X g ∈ OnePlusExtendedSubalgebra X J :=
  mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (by rw [io_val_sub_one]; exact matrixBaseChangeHom_mem_constantExtensionSpan (mem_of_matrixBaseChangeHom_mem_constantExtensionSpan (X := one ka K) H1.ok (S := J.toSubmodule) (sub_one_mem_constantExtensionSpan_of_mem_JJ H1 hJ h)))

theorem ox_wt_eq_sum_orbitTransversal [CharZero Om] (hB : ClosureApproximationDescent) (hC : TwistedClassNorms) (hE : CloseNormsCloseTwistedClasses) (H : LocalExtensionProperties X x t) (H1 : LocalExtensionProperties (one ka K) x t) (hn : 1 ≤ X.n) (hk : 1 ≤ k)
    (hJ : IsNilpotentLevelSubalgebra x N J) (hW : IsTwistedClassLift X x N J W' W) {γ : GL (Fin k) K} {δ} (hP : IsEllipticNormPair X γ δ) {f : G (one ka K) k ⧸ OnePlusExtendedSubalgebra (one ka K) J → Om}
    (hf : ∀ y, f y = wt (one ka K) x N J W (y.out⁻¹ * γ * y.out) * ((Kb (one ka K) x N).relIndex (OnePlusExtendedSubalgebra (one ka K) J) : Om))
    {S} (hS : IsOrbitTransversalModSubgroup (TwistedCentralizerUnits (one ka K) x γ) f S) : LocalOrbitalSum X x N δ (wt X x N J W') = ∑ y ∈ S, f y := by
  obtain ⟨u, hu, hk'⟩ := key_exists_elliptic_norm_pair_conj_mem hE H hn hk hJ hP
  have hZ := (((hC ka K X ℚ k H.ok hk _).2 γ hP.1).2 hu).1
  have hA : Kb X x N ≤ OnePlusExtendedSubalgebra X J := fun _ => mem_jj_of_mem_kb H hJ
  have z1 : ∀ e : GL (Fin k) K, e ∈ TwistedCentralizer₂ (one ka K) γ ↔ Commute γ e := fun e => by
    rw [mem_zc_iff, twist_trivial_extension, mul_assoc, inv_mul_eq_iff_eq_mul]; rfl
  have z2 : ∀ c, u * c * u⁻¹ ∈ TwistedCentralizer₂ X δ ↔ c ∈ TwistedCentralizer₂ X (u⁻¹ * δ * tg X u) := fun c => by
    rw [mem_zc_iff, mem_zc_iff, ← mul_right_inj u⁻¹, ← mul_left_inj (tg X u), map_mul, map_mul, map_inv]
    exact Eq.congr (by group) rfl
  let φ : TwistedCentralizer₂ (one ka K) γ →* TwistedCentralizer₂ X δ := (((MulAut.conj u).toMonoidHom.comp (io X)).comp (TwistedCentralizer₂ (one ka K) γ).subtype).codRestrict _
    fun e => (z2 _).2 ((hZ _).2 ⟨e.1, (z1 _).1 e.2, rfl⟩)
  have hφ : ∀ e, (φ e).1 = u * io X e.1 * u⁻¹ := fun _ => rfl
  have hs : Function.Surjective φ := fun c => by
    obtain ⟨e, he, e2⟩ := (hZ _).1 ((z2 (u⁻¹ * c.1 * u)).1 (by simp [mul_assoc]))
    exact ⟨⟨e, (z1 _).2 he⟩, Subtype.ext (by rw [hφ, e2]; group)⟩
  have hi : Function.Injective φ := fun a b h => by
    have := congrArg Subtype.val h
    rw [hφ, hφ, mul_left_inj, mul_right_inj] at this
    exact Subtype.ext (Units.ext (matrixBaseChangeHom_injective (X := X) (congrArg Units.val this)))
  have hU : (TwistedCentralizerUnits (one ka K) x γ).map φ = TwistedCentralizerUnits X x δ := by
    rw [TwistedCentralizerUnits, MonoidHom.map_closure, TwistedCentralizerUnits]
    congr 1
    ext c
    obtain ⟨e, rfl⟩ := hs c
    rw [hi.mem_set_image]
    refine ⟨fun ⟨g, hg⟩ => ⟨u * io X g, ?_⟩, fun ⟨g, hg⟩ => ?_⟩
    · convert io_mem_kb_zero H (mem_level_zero_iff_forall_over.1 hg x rfl) using 1
      rw [hφ, map_mul, map_mul, map_inv]; group
    · obtain ⟨v, hv⟩ := lattice_exists_conj_mem_maximalCompact_of_baseChange H (c := e.1) (g := u⁻¹ * g) (by convert hg using 1; rw [hφ]; group)
      exact ⟨v, io_mem_kb_zero H1 hv⟩
  have tw : ∀ g, (u * g)⁻¹ * δ * tg X (u * g) = g⁻¹ * (u⁻¹ * δ * tg X u) * tg X g := fun g => by rw [map_mul]; group
  have nj : ∀ g, g⁻¹ * (u⁻¹ * δ * tg X u) * tg X g ∈ OnePlusExtendedSubalgebra X J → g⁻¹ * io X γ * g ∈ OnePlusExtendedSubalgebra X J := fun g hg => by
    rw [← hu.2.2, ← norm_twistedConj_of_localExtension H]; exact (nm_tg_mem_jj H.ok hg _).1
  have := uc_normal (x := x) δ
  refine orbitSum_eq_sum_of_rel hS (weight_twistedConj_centralizer_smul H.ok hW δ hA) (fun c y => ∃ j ∈ OnePlusExtendedSubalgebra X J, c = (u * io X y.out * j : G X k)) φ _
    (relIndex_onePlusExtendedSubalgebra_ne_zero hB H hk hJ) hs ?_ ?_ (fun e => by rw [← hU, Subgroup.mem_map_iff_mem hi]) (fun y => ncard_coset_image_eq_relIndex _ _ _) ?_ ?_
  · rintro _ y y' ⟨j, hj, rfl⟩ ⟨j', hj', h⟩
    rw [← y.out_eq', ← y'.out_eq']
    refine QuotientGroup.eq.2 (mem_onePlusExtendedSubalgebra_one_of_io_mem H hJ ?_)
    convert mul_mem (mul_mem hj (hA (QuotientGroup.eq.1 h))) (inv_mem hj') using 1
    rw [map_mul, map_inv]; group
  · rintro _ y e ⟨j, hj, rfl⟩
    have : (e • y).out⁻¹ * (e.1 * y.out) ∈ OnePlusExtendedSubalgebra (one ka K) J := QuotientGroup.eq.1 (by
      rw [QuotientGroup.out_eq']; conv_lhs => rw [← QuotientGroup.out_eq' y]
      rfl)
    refine ⟨_, mul_mem (io_mem_jj H1 hJ this) hj, congrArg QuotientGroup.mk (?_ : (φ e).1 * _ = _)⟩
    rw [hφ, map_mul, map_mul, map_inv]; group
  · intro c hc
    obtain ⟨g, hg⟩ : ∃ g, c.out = u * g := ⟨u⁻¹ * c.out, by group⟩
    have h1 : c.out⁻¹ * δ * tg X c.out ∈ OnePlusExtendedSubalgebra X J := by by_contra h; exact hc (if_neg h)
    rw [hg, tw] at h1
    obtain ⟨h, j, hj, rfl⟩ := onePlus_coset_descent_hilbert90 H hJ (g := g) (by
      convert mul_mem (inv_mem (hk' g (nj g h1))) h1 using 1; group)
    obtain ⟨i, hi⟩ := QuotientGroup.mk_out_eq_mul (OnePlusExtendedSubalgebra (one ka K) J) h
    refine ⟨QuotientGroup.mk h, _, mul_mem (inv_mem (io_mem_jj H1 hJ i.2)) hj, ?_⟩
    rw [← QuotientGroup.out_eq' c, hg, hi, map_mul]
    congr 1; group
  · rintro _ y ⟨j, hj, rfl⟩
    rw [lo, weight_twistedConj_out H.ok hW _ _ hA, weight_twistedConj_mul_onePlus H.ok hW _ _ hj, tw, hf, wt, wt]
    have e : io X (y.out⁻¹ * γ * y.out) = (io X y.out)⁻¹ * io X γ * io X y.out := by rw [map_mul, map_mul, map_inv]
    by_cases h : y.out⁻¹ * γ * y.out ∈ OnePlusExtendedSubalgebra (one ka K) J
    · have h2 := hk' _ (e ▸ io_mem_jj H1 hJ h)
      nth_rw 2 [← tg_io_eq] at h2
      rw [if_pos h, if_pos h2, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (relIndex_onePlusExtendedSubalgebra_ne_zero hB H1 hk hJ)),
        (hW _ h2).2.2 (y.out⁻¹ * γ * y.out) (by rw [norm_twistedConj_of_localExtension H, hu.2.2, e, inv_mul_cancel]; exact one_mem _)]
    · rw [if_neg h, if_neg fun h2 => h (mem_onePlusExtendedSubalgebra_one_of_io_mem H hJ (e ▸ nj _ h2)), zero_mul, zero_div]

theorem orbitalIntegral_second_lemma_of_norm : Lo.Nrm → E0 → ClosureApproximationDescent → TwistedClassNorms → OrbitalSumFiniteness → CloseNormsCloseTwistedClasses → L2 := by
  intro _ h0 hB hC hO hE ka K _ _ _ X Om _ _ k hX hk x N J W' W hJ hW hW1
  obtain ⟨t, ht⟩ := SUnitFiniteGeneration.unif_ex hX.2.1 x
  obtain ⟨h1, hn, -⟩ := h0 ka K X ℚ 1 hX le_rfl
  have H := localExtensionProperties_of_isUnif h0 hX ht
  have H1 := localExtensionProperties_of_isUnif h0 h1 ht
  have b1 := isBiinvariantCompactSupport_weight hB H1 hk hJ hW1
  refine ⟨isBiinvariantCompactSupport_weight hB H hk hJ hW, b1, fun γ hγ => ?_⟩
  have hP1 : IsEllipticNormPair (one ka K) γ γ := ⟨hγ, Commute.refl γ, mul_one γ⟩
  obtain ⟨S, hS⟩ := exists_isOrbitTransversal (fo_wt_twisted_conj_mul H1 hJ hW1 ((Kb (one ka K) x N).relIndex (OnePlusExtendedSubalgebra (one ka K) J) : Om)
    ((hO ka K _ Om k h1 hk γ γ hP1).1 x N _ (zero_le_one.trans hJ.1) b1))
  have e1 := ox_wt_eq_sum_orbitTransversal hB hC hE H1 H1 le_rfl hk hJ hW1 hP1 (fun _ => rfl) hS
  refine ⟨fun δ hP => (ox_wt_eq_sum_orbitTransversal hB hC hE H H1 hn hk hJ hW hP (fun _ => rfl) hS).trans e1.symm, fun h => ?_⟩
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1 ▸ h)
  have h2 : y.out⁻¹ * γ * y.out ∈ OnePlusExtendedSubalgebra (one ka K) J := by by_contra h; exact left_ne_zero_of_mul hy (if_neg h)
  refine ⟨1, io X y.out, Commute.one_right _, ?_⟩
  convert inv_mem (mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ (io_mem_jj H1 hJ h2)) using 1
  simp [TwistedNorm₃, nm, mul_assoc]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
