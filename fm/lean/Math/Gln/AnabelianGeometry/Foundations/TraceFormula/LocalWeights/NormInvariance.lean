import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.FrobeniusOrder
noncomputable section
open Classical Matrix Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ} {I J C : NonUnitalMatrixSubalgebra ka K k}
  {Om : Type} [Field Om]

theorem character_ne_zero_on_onePlusExtendedSubalgebra {Θ : GL (Fin k) K → Om} (h : Chr x N I J Θ) {g} (hg : g ∈ OnePlusExtendedSubalgebra (one ka K) J) : Θ g ≠ 0 := by
  have h1 := h.2.1 g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, h.1 1 ⟨one_mem _, fun _ _ _ _ => by simp⟩] at h1
  exact left_ne_zero_of_mul_eq_one h1.symm

theorem mem_onePlusExtendedSubalgebra_of_eq_one_add {g : GL (Fin k) K} {y} (e : g.val = 1 + y) (hy : y ∈ J) : g ∈ OnePlusExtendedSubalgebra (one ka K) J :=
  mem_onePlusExtendedSubalgebra_one_of_sub_one_mem (by rwa [e, add_sub_cancel_left])

theorem exists_subspace_forall_character_eq_one (Om : Type) [Field Om] (ht : B.IsUnif x t) (hI : IsNilpotentLevelSubalgebra x N I) (hJ : Nil x J) (hle : ∀ y ∈ I, y ∈ J)
    (hid : ∀ a ∈ J, ∀ b ∈ I, a * b ∈ I ∧ b * a ∈ I) : ∃ S : Submodule ka (Matrix (Fin k) (Fin k) K), (∀ y ∈ S, y ∈ I) ∧
    (∀ a ∈ I, ∀ b ∈ I, a * b ∈ S) ∧ (∀ a ∈ J, ∀ b ∈ I, a * b - b * a ∈ S) ∧ (∀ h, Cong x N h → h.val - 1 ∈ S) ∧
    ∀ Θ : GL (Fin k) K → Om, Chr x N I J Θ → ∀ u : GL (Fin k) K, u.val - 1 ∈ S → Θ u = 1 := by
  refine ⟨{ carrier := {y | y ∈ I ∧ ∀ Θ : GL (Fin k) K → Om, Chr x N I J Θ → ∀ (c : ka) (u : GL (Fin k) K), u.val = 1 + c • y → Θ u = 1}
            add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ }, fun y hy => hy.1, ?_, ?_, ?_, fun Θ h u hu => hu.2 Θ h 1 u (by simp)⟩
  · refine fun {a b} ha hb => ⟨add_mem ha.1 hb.1, fun Θ h c u hu => ?_⟩
    have ha' := SMulMemClass.smul_mem c ha.1
    have hb' := SMulMemClass.smul_mem c hb.1
    obtain ⟨g, hg⟩ := exists_unit_eq_one_add_of_nil hI.2.1 ha'
    obtain ⟨g', hg'⟩ := exists_unit_eq_one_add_of_nil hI.2.1 hb'
    rw [h.2.2 g (mem_onePlusExtendedSubalgebra_of_eq_one_add hg ha') g' (mem_onePlusExtendedSubalgebra_of_eq_one_add hg' hb') u (by rw [hu, hg, hg', smul_add]; abel), ha.2 Θ h c g hg, hb.2 Θ h c g' hg', mul_one]
  · refine ⟨zero_mem _, fun Θ h c u hu => ?_⟩
    rw [show u = 1 from Units.ext (by simpa using hu)]
    exact h.1 1 ⟨one_mem _, fun _ _ _ _ => by simp⟩
  · exact fun d y hy => ⟨SMulMemClass.smul_mem d hy.1, fun Θ h c u hu => hy.2 Θ h (c * d) u (by rw [hu, smul_smul])⟩
  · refine fun a ha b hb => ⟨mul_mem ha hb, fun Θ h c u hu => ?_⟩
    rw [← smul_mul_assoc] at hu
    have ha' := SMulMemClass.smul_mem c ha
    generalize c • a = a at hu ha'
    obtain ⟨g, hg⟩ := exists_unit_eq_one_add_of_nil hI.2.1 ha'
    obtain ⟨g', hg'⟩ := exists_unit_eq_one_add_of_nil hI.2.1 hb
    obtain ⟨s, hs⟩ := exists_unit_eq_one_add_of_nil hI.2.1 (add_mem ha' hb)
    have e1 := h.2.1 g (mem_onePlusExtendedSubalgebra_of_eq_one_add hg (hle _ ha')) g' (mem_onePlusExtendedSubalgebra_of_eq_one_add hg' (hle _ hb))
    have e2 := h.2.2 g (mem_onePlusExtendedSubalgebra_of_eq_one_add hg ha') g' (mem_onePlusExtendedSubalgebra_of_eq_one_add hg' hb) s (by rw [hs, hg, hg']; abel)
    have e3 := h.2.2 s (mem_onePlusExtendedSubalgebra_of_eq_one_add hs (add_mem ha' hb)) u (mem_onePlusExtendedSubalgebra_of_eq_one_add hu (mul_mem ha' hb)) (g * g')
      (by rw [Units.val_mul, hs, hg, hg', hu]; noncomm_ring)
    rw [e1, ← e2] at e3
    exact ((mul_eq_left₀ (character_ne_zero_on_onePlusExtendedSubalgebra h (mem_onePlusExtendedSubalgebra_of_eq_one_add hs (hle _ (add_mem ha' hb))))).1 e3.symm)
  · refine fun a ha b hb => ⟨sub_mem (hid a ha b hb).1 (hid a ha b hb).2, fun Θ h c u hu => ?_⟩
    rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc] at hu
    have hb' := SMulMemClass.smul_mem c hb
    generalize c • b = b at hu hb'
    have h1 := hid a ha b hb'
    obtain ⟨g, hg⟩ := exists_unit_eq_one_add_of_nil hJ ha
    obtain ⟨w, hw⟩ := exists_unit_eq_one_add_of_nil hI.2.1 (add_mem hb' h1.2)
    obtain ⟨w', hw'⟩ := exists_unit_eq_one_add_of_nil hI.2.1 (add_mem hb' h1.1)
    have mg := mem_onePlusExtendedSubalgebra_of_eq_one_add hg ha
    have mw := mem_onePlusExtendedSubalgebra_of_eq_one_add hw (hle _ (add_mem hb' h1.2))
    have e1 := h.2.1 g mg w mw
    have e2 := h.2.1 w' (mem_onePlusExtendedSubalgebra_of_eq_one_add hw' (hle _ (add_mem hb' h1.1))) g mg
    have e0 : (g * w : GL (Fin k) K) = w' * g := Units.ext (by rw [Units.val_mul, Units.val_mul, hg, hw, hw']; noncomm_ring)
    have e3 := h.2.2 w (mem_onePlusExtendedSubalgebra_of_eq_one_add hw (add_mem hb' h1.2)) u (mem_onePlusExtendedSubalgebra_of_eq_one_add hu (sub_mem h1.1 h1.2)) w' (by rw [hw, hw', hu]; abel)
    rw [e0, e2, mul_comm] at e1
    rw [mul_left_cancel₀ (character_ne_zero_on_onePlusExtendedSubalgebra h mg) e1] at e3
    exact (mul_eq_left₀ (character_ne_zero_on_onePlusExtendedSubalgebra h mw)).1 e3.symm
  · refine fun g hg => ⟨hI.2.2 g hg, fun Θ h c u hu => ?_⟩
    obtain ⟨w, hw, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices ht hI.1 (Submodule.smul_mem _ c ((cong_iff_sub_one_mem_boundedValuationMatrices ht N g).1 hg).2)
    rw [show u = w from Units.ext (hu.trans e.symm)]
    exact h.1 w hw

theorem exists_commGroup_map_mul_eq_one_iff_mem {G : Type} [Group G] (H A B Z : Subgroup G) (hZ : Z ≤ B) (hB : B ≤ H) (hA : A ≤ H)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hz : ∀ g ∈ H, ∀ b ∈ B, b⁻¹ * (g * b * g⁻¹) ∈ Z) (hd : ∀ g ∈ H, ∃ a ∈ A, ∃ b ∈ B, g = a * b) :
    ∃ (Q : Type) (_ : CommGroup Q) (f : G → Q), (∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) ∧ ∀ g ∈ H, f g = 1 ↔ g ∈ Z := by
  have : (Z.subgroupOf H).Normal := ⟨fun n hn g => by
    have := mul_mem hn (show n⁻¹ * (g * n * g⁻¹) ∈ Z.subgroupOf H from hz g g.2 n (hZ hn))
    rwa [mul_inv_cancel_left] at this⟩
  let q := QuotientGroup.mk' (Z.subgroupOf H)
  have cen : ∀ (g : H) b (hb : b ∈ B), Commute (q g) (q ⟨b, hB hb⟩) := fun g b hb => by
    have : q ⟨b, hB hb⟩ = q (g * ⟨b, hB hb⟩ * g⁻¹) := QuotientGroup.eq.2 (hz g g.2 b hb)
    rw [map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq] at this
    exact this.symm
  have comm : ∀ u v : H ⧸ Z.subgroupOf H, u * v = v * u := fun u v => by
    obtain ⟨⟨u, hu⟩, rfl⟩ := QuotientGroup.mk'_surjective _ u
    obtain ⟨⟨v, hv⟩, rfl⟩ := QuotientGroup.mk'_surjective _ v
    obtain ⟨a, ha, b, hb, rfl⟩ := hd u hu
    obtain ⟨a', ha', b', hb', rfl⟩ := hd v hv
    show Commute (q (⟨a, hA ha⟩ * ⟨b, hB hb⟩)) (q (⟨a', hA ha'⟩ * ⟨b', hB hb'⟩))
    rw [map_mul q ⟨a, _⟩]
    refine Commute.mul_left ?_ (cen _ b hb).symm
    rw [map_mul]
    exact Commute.mul_right (Commute.map (Subtype.ext (hc a ha a' ha')) q) (cen _ b' hb')
  refine ⟨H ⧸ Z.subgroupOf H, { (inferInstance : Group (H ⧸ Z.subgroupOf H)) with mul_comm := comm },
    fun g => if h : g ∈ H then q ⟨g, h⟩ else 1, fun a ha b hb => ?_, fun g hg => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    exact map_mul q ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [dif_pos hg]
    exact QuotientGroup.eq_one_iff _

section
variable {G Q : Type} [Group G] [CommGroup Q] {H : Subgroup G} {τ : G →* G} {f : G → Q}
theorem nm_succ_eq_mul_iterate (n : ℕ) (g : G) : nm τ (n + 1) g = nm τ n g * τ^[n] g := by simp [nm, List.range_succ]

theorem iterate_mem_of_stable (hτ : ∀ g ∈ H, τ g ∈ H) {g} (hg : g ∈ H) (n : ℕ) : τ^[n] g ∈ H := by
  induction n with
  | zero => exact hg
  | succ n ih => rw [Function.iterate_succ_apply']; exact hτ _ ih

theorem nm_mem_of_stable (hτ : ∀ g ∈ H, τ g ∈ H) {g} (hg : g ∈ H) (n : ℕ) : nm τ n g ∈ H := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => rw [nm_succ_eq_mul_iterate]; exact mul_mem ih (iterate_mem_of_stable hτ hg n)

theorem mul_map_nm_eq_and_nm_map_comm (n : ℕ) (g : G) : g * τ (nm τ n g) = nm τ n g * τ^[n] g ∧ nm τ n (τ g) = τ (nm τ n g) := by
  induction n with
  | zero => simp [nm]
  | succ n ih =>
    rw [nm_succ_eq_mul_iterate, nm_succ_eq_mul_iterate, map_mul, ← mul_assoc, ih.1, ih.2, ← Function.iterate_succ_apply' τ n g]
    exact ⟨rfl, rfl⟩

theorem map_nm_mul_of_map_mul_on_subgroup (hτ : ∀ g ∈ H, τ g ∈ H) (hf : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {a b} (ha : a ∈ H) (hb : b ∈ H) (n : ℕ) :
    f (nm τ n (a * b)) = f (nm τ n a) * f (nm τ n b) := by
  induction n with
  | zero => simpa [nm] using hf 1 (one_mem _) 1 (one_mem _)
  | succ n ih =>
    rw [nm_succ_eq_mul_iterate, nm_succ_eq_mul_iterate, nm_succ_eq_mul_iterate, hf _ (nm_mem_of_stable hτ (mul_mem ha hb) n) _ (iterate_mem_of_stable hτ (mul_mem ha hb) n), ih, iterate_map_mul,
      hf _ (iterate_mem_of_stable hτ ha n) _ (iterate_mem_of_stable hτ hb n), hf _ (nm_mem_of_stable hτ ha n) _ (iterate_mem_of_stable hτ ha n),
      hf _ (nm_mem_of_stable hτ hb n) _ (iterate_mem_of_stable hτ hb n), mul_mul_mul_comm]

theorem map_nm_apply_eq_of_iterate_eq_self (hτ : ∀ g ∈ H, τ g ∈ H) (hf : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {n : ℕ} (hn : ∀ g, τ^[n] g = g) {a} (ha : a ∈ H) :
    f (nm τ n (τ a)) = f (nm τ n a) := by
  have h := congrArg f (mul_map_nm_eq_and_nm_map_comm (τ := τ) n a).1
  rw [hn, hf _ ha _ (hτ _ (nm_mem_of_stable hτ ha n)), hf _ (nm_mem_of_stable hτ ha n) _ ha, mul_comm] at h
  rw [(mul_map_nm_eq_and_nm_map_comm n a).2, mul_right_cancel h]
end
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
