import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.IntegralWords.LogarithmWords

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U V W O : Subgroup Y.Q} {D : Subgroup (MulAut Y.Q)}

theorem Cr_of_Lv (c : IsOpenCharacteristicSubgroup W) {n : ℕ} (h : IsLevelBelow W V n) : IsOpenCharacteristicSubgroup V := by
  obtain ⟨g, x, L, -, B⟩ := exists_surface_generators_dual_basis Y c.1
  have h1 : ∀ {l : Y.Q → ℤ_[p]}, IsZeroExtendedHom W l → l 1 = 0 := fun {l} hl => by simpa using hl.2.2 1 W.one_mem 1 W.one_mem
  refine ⟨Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun k d u a => (h _).2 ⟨c.2 k d u ((h u).1 a).1, fun l hl => ((h u).1 a).2 _ (isForm_comp_of_isOpenInvariant hl d (Ke_of_Cr c d))⟩⟩
  filter_upwards [c.1.mem_nhds W.one_mem, eventually_all.2 fun i => ((B.1 i).1.1.norm.tendsto' 1 0 (by simp [h1 (B.1 i).1])).eventually_le_const (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-n))] with y a b
  exact (h y).2 ⟨a, fun l hl => B.z hl y ▸ Finset.dvd_sum fun i _ => (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (b i))).mul_right _⟩

theorem pow_prime_pow_mem_of_Lv {n : ℕ} (h : IsLevelBelow W V n) {y} (m : y ∈ W) : y ^ p ^ n ∈ V :=
  (h _).2 ⟨pow_mem m _, fun l hl => by rw [u_n hl m, nsmul_eq_mul]; exact Dvd.intro _ (by push_cast; rfl)⟩

theorem exists_uniform_exponent_levels (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (vu : IsVirtuallyUnipotentOnLayers D) (cU : IsOpenCharacteristicSubgroup U) (cW : IsOpenCharacteristicSubgroup W) : ∃ e₀ : ℕ, ∀ n V, IsLevelBelow W V n →
    (∀ t ∈ D, ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ ⇑(t ^ p ^ (n + e₀)) = f) ∧ (∀ t ∈ D, ∃ m, EqOnHomology V ((pb (t ^ p ^ (n + e₀)) - 1) ^ m) 0) ∧
      ∀ t ∈ D, ∃ m, EqOnHomology U ((pb (t ^ p ^ (n + e₀)) - 1) ^ m) 0 := by
  obtain ⟨c1, d1⟩ := dp_of p Y.Q W (proP_surfaceGroup Y) finite_forms_zmod cW
  obtain ⟨c2, d2⟩ := dp_of p Y.Q U (proP_surfaceGroup Y) finite_forms_zmod cU
  refine ⟨c1 + c2, fun n V hV => ?_⟩
  have cV := Cr_of_Lv cW hV
  have T1 : ∀ t ∈ D, ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → f ∘ ⇑(t ^ p ^ (n + (c1 + c2))) = f := fun t ht f hf => by
    have := comp_pow_eq_of_comp_eq ((d1 t (P.automorphism_condition_top_iff.1 (hD t ht).1) n V hV).2 f hf) (p ^ c2)
    rwa [← pow_mul, ← pow_add, add_assoc] at this
  have T2 : ∀ t ∈ D, ∀ f : Y.Q → ZMod p, IsZeroExtendedHom U f → f ∘ ⇑(t ^ p ^ (n + (c1 + c2))) = f := fun t ht f hf => by
    have := comp_pow_eq_of_comp_eq ((d2 t (P.automorphism_condition_top_iff.1 (hD t ht).1) 0 U (fun y => by simp)).2 f hf) (p ^ (n + c1))
    rwa [← pow_mul, ← pow_add, show 0 + c2 + (n + c1) = n + (c1 + c2) by omega] at this
  exact ⟨T1, fun t ht => exists_pb_sub_one_pow_Eo_zero (hD t ht).1.1 cV (vu t ht V cV) _ (T1 t ht), fun t ht => exists_pb_sub_one_pow_Eo_zero (hD t ht).1.1 cU (vu t ht U cU) _ (T2 t ht)⟩

theorem pairing_pow (hI : IsIntersectionPairingFamily I) (o : IsOpen (O : Set Y.Q)) {y} (m : y ∈ O) (e : ℕ) : I O (y ^ e) = (e : ℤ_[p]) • I O y := funext fun z => by
  by_cases hz : z ∈ O
  · simpa using intersectionPairing_pow_pow hI o m hz e 1
  · rw [Pi.smul_apply, (u_ho hI o (pow_mem m e)).2.1 z hz, (u_ho hI o m).2.1 z hz, smul_zero]

theorem foldr_lg_smul (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (o : IsOpen (O : Set Y.Q)) {f : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O f) (c : ℂ_[p]) (w : List D) :
    w.foldr (lg ·.1) (c • f) = c • w.foldr (lg ·.1) f := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [List.foldr_cons, ih, lg_smul₂ (hD t.1 t.2).1 o (Ho_foldr_lg hD o h w), List.foldr_cons]

theorem foldr_lg_add (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (o : IsOpen (O : Set Y.Q)) {f g : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O f) (h' : IsZeroExtendedHom O g) (w : List D) :
    w.foldr (lg ·.1) (f + g) = w.foldr (lg ·.1) f + w.foldr (lg ·.1) g := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    have := F.lg_add_smul_of_form (hD t.1 t.2).1 o (Ho_foldr_lg hD o h w) (Ho_foldr_lg hD o h' w) 1
    rw [List.foldr_cons, ih, List.foldr_cons, List.foldr_cons]
    simpa using this

theorem foldr_lg_zero (w : List D) : w.foldr (lg ·.1) (0 : Y.Q → ℂ_[p]) = 0 := by
  induction w with
  | nil => rfl
  | cons t w ih => rw [List.foldr_cons, ih, F.log_zero_form]

theorem foldr_lg_sum (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (o : IsOpen (O : Set Y.Q)) {ι : Type} (s : Finset ι) (c : ι → ℂ_[p]) {f : ι → Y.Q → ℂ_[p]} (h : ∀ i, IsZeroExtendedHom O (f i)) (w : List D) :
    w.foldr (lg ·.1) (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • w.foldr (lg ·.1) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using foldr_lg_zero w
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, foldr_lg_add hD o (Ho_of_mem_span (Submodule.smul_mem _ _ (Submodule.subset_span (h i))))
      (Ho_of_mem_span (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (h j)))), ih, foldr_lg_smul hD o (h i)]

theorem exists_logWord_pairing_ne_zero (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) (hI : IsIntersectionPairingFamily I) (o : IsOpen (O : Set Y.Q)) {l : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom O l) (w : List D) (ne : w.foldr (lg ·.1) l ≠ 0) :
    ∃ y ∈ O, w.foldr (lg ·.1) (zC p ∘ I O y) ≠ 0 := by
  obtain ⟨g, x, L, -, B⟩ := exists_surface_generators_dual_basis Y o
  have e : l = ∑ i, l ((Subtype.val ∘ x) i) • (zC p ∘ L i) := funext fun y => by
    rw [B.2 l h y]; simp [mul_comm]
  by_contra no
  refine ne ?_
  rw [e, foldr_lg_sum hD o _ _ (fun i => isForm_padicComplex_comp (B.1 i).1)]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨y, my, ey⟩ := ((hI O o).1 (L i)).1 (B.1 i).1
  rw [← ey, not_not.1 fun hne => no ⟨y, my, hne⟩, smul_zero]
end ProPGrothendieck.SO.A
