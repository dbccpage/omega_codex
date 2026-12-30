import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.KoszulHomology
import Gln.GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits RamanujanBound Grand Submodule FormsAsCovers.Sheaf Function Set
open FormsAsCovers.Shear.Good (Short exact_of_lift)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {g : G}
  {R : Type} [Ring R] {X Y Z : GrMod 𝒜 (ModuleCat.{0} R)} {a k : ℤ}

theorem exists_boundaries {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ) (j : ℤ) :
    ∃ I, Short (K.cycles j) (K.X j) I ∧ Short I (K.cycles (j + 1)) (K.homology (j + 1)) := by
  have e := (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (K.toCycles_comp_homologyπ j (j + 1))) (K.homologyIsCokernel j (j + 1) (by simp))).epi_kernelLift
  refine ⟨_, ⟨K.iCycles j, _, by simp [← cancel_mono (kernel.ι (K.homologyπ (j + 1)) ≫ K.iCycles _)],
    .mk' (exact_of_lift fun t z => ?_) (inferInstance : Mono (K.iCycles j)) e⟩, _, _, _, shortExact_kernel (K.homologyπ (j + 1))⟩
  exact ⟨_, K.liftCycles_i t (j + 1) (by simp) (by simpa using z =≫ (kernel.ι _ ≫ K.iCycles _))⟩

def weight {V : Type} [AddCommGroup V] [Module R V] (k : ℤ) : (KoszulIndex r → V) →ₗ[R] KoszulIndex r → V := .pi fun T => (if T.card = k then 1 else 0 : ℤ) • .proj T

theorem weight_apply {V : Type} [AddCommGroup V] [Module R V] (v : KoszulIndex r → V) (T) : weight (R := R) k v T = if T.card = k then v T else 0 := by
  by_cases h : T.card = k <;> simp [weight, h]

theorem weight_weight {V : Type} [AddCommGroup V] [Module R V] (v : KoszulIndex r → V) : weight (R := R) k (weight (R := R) k v) = weight (R := R) k v :=
  funext fun T => by simp +contextual [weight_apply]

theorem kos_weight {a b} (v) : kos 𝔸 X a b (weight (R := R) k v) = weight (R := R) (k + 1) (kos 𝔸 X a b v) := funext fun T => by
  rw [weight_apply, kos_apply, kos_apply, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun i m => by simp [weight_apply, ← Finset.card_erase_add_one m, -Finset.card_erase_of_mem, apply_ite (X.act a b _).hom]

theorem onKoszulIndex_weight (f : X ⟶ Y) {a} (v) : onKoszulIndex r f a (weight (R := R) k v) = weight (R := R) k (onKoszulIndex r f a v) :=
  funext fun T => by simp [weight_apply, apply_ite (f.app a).hom]

variable (𝔸 g)

abbrev closed (X : GrMod 𝒜 (ModuleCat.{0} R)) (k a : ℤ) := (kos 𝔸 X (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1))).ker ⊓ (weight k).eqLocus .id

abbrev bounding (X : GrMod 𝒜 (ModuleCat.{0} R)) (a : ℤ) := (kos 𝔸 X (deg 𝔸 g a) (deg 𝔸 g (a + 1))).range

variable {𝔸 g}

theorem exists_onKoszulIndex (h : Short X Y Z) : ∃ (f : X ⟶ Y) (p : Y ⟶ Z),
    (∀ a, Injective (onKoszulIndex r f a)) ∧ (∀ a, Exact (onKoszulIndex r f a) (onKoszulIndex r p a)) ∧ ∀ a, Surjective (onKoszulIndex r p a) := by
  obtain ⟨f, p, _, h⟩ := h
  rw [GrMod.shortExact_iff] at h
  refine ⟨f, p, fun a => (h a).moduleCat_injective_f.comp_left, fun a v => ?_, fun a => (h a).moduleCat_surjective_g.comp_left⟩
  exact funext_iff.trans <| (forall_congr' fun T => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (h a).exact (v T)).trans <|
    Classical.skolem.trans (exists_congr fun _ => funext_iff.symm)

variable [BigLength R]

variable (𝔸 g) in
def part (X : GrMod 𝒜 (ModuleCat.{0} R)) (k a : ℤ) : ℝ≥0∞ := ParametrisedFamilies.gauge R (closed 𝔸 g X k a) (bounding 𝔸 g X a)

theorem part_le_defect : part 𝔸 g X k a ≤ defect 𝔸 X (deg 𝔸 g a) (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)) := (ParametrisedFamilies.gauge R).mono_left inf_le_left

theorem part_le_two_pow_mul_elength : part 𝔸 g X k a ≤ 2 ^ (r + 1) * elen (X.obj (deg 𝔸 g (a + 1))) := ((ParametrisedFamilies.gauge R).mono le_top bot_le).trans_eq <| by
  rw [← pi_top .univ, ← pi_univ_bot, QuaternionForms.Gauge.pi]; simp only [ParametrisedFamilies.gauge_bot, moduleLength_congr topEquiv]; simp [moduleLength]

theorem part_eq_zero (h : k < 0 ∨ r + 1 < k) : part 𝔸 g X k a = 0 := (ParametrisedFamilies.gauge R).eq_zero fun v m => ⟨0, (map_zero _).trans <| .trans (funext fun T =>
  ((weight_apply v T).trans (ite_eq_right (by have := T.card_le_univ; rw [Fintype.card_fin] at this; omega))).symm) m.2⟩

theorem defect_le_part {ε} (h : ∀ k, part 𝔸 g X k a ≤ ε) : defect 𝔸 X (deg 𝔸 g a) (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)) ≤ (r + 2 : ℕ) * ε := by
  refine (((ParametrisedFamilies.gauge R).mono_left fun v m => ?_).trans ((ParametrisedFamilies.gauge R).iSup_le_sum (fun k : Fin (r + 2) => closed 𝔸 g X k a) _)).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h _).trans (by simp))
  convert sum_mem_iSup (f := fun k : Fin (r + 2) => weight (R := R) k v) (p := fun k => closed 𝔸 g X k a) fun k =>
    ⟨(kos_weight v).trans (by rw [m, map_zero]), weight_weight v⟩
  ext T
  rw [Finset.sum_apply, Fintype.sum_eq_single ⟨T.card, by simpa [Nat.lt_succ_iff] using T.card_le_univ⟩] <;> simp +contextual [weight_apply, Fin.ext_iff, eq_comm]

theorem gauge_chase {U V W : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (f : U →ₗ[R] W)
    (p : V →ₗ[R] W) {K I K' I'} (h : ∀ x ∈ K, ∃ y ∈ K', p y = f x) (k : ∀ x ∈ K, ∀ y ∈ I', p y = f x → x ∈ I) : ParametrisedFamilies.gauge R K I ≤ ParametrisedFamilies.gauge R K' I' := by
  refine ((ParametrisedFamilies.gauge R).anti_right (Y' := K ⊓ (I'.map p).comap f) fun x ⟨m, y, n, e⟩ => k x m y n e).trans ?_
  rw [QuaternionForms.Gauge.self_inf, ← (ParametrisedFamilies.gauge R).map_left]
  exact ((ParametrisedFamilies.gauge R).mono_left (map_le_iff_le_comap.2 h)).trans ((ParametrisedFamilies.gauge R).map_le p K' I')

theorem part_mid (h : Short X Y Z) : part 𝔸 g Y k a ≤ part 𝔸 g Z k a + part 𝔸 g X k a := by
  obtain ⟨f, p, inj, ex, onto⟩ := exists_onKoszulIndex (r := r) h
  refine ((ParametrisedFamilies.gauge R).triangle _ ((closed 𝔸 g X k a).map (onKoszulIndex r f _) ⊔ bounding 𝔸 g Y a) _).trans (add_le_add
    (gauge_chase (onKoszulIndex r p _) .id (fun y m => ⟨_, ⟨(kos_onKoszulIndex p y).trans (by rw [m.1, map_zero]), (onKoszulIndex_weight p y).symm.trans (congrArg _ m.2)⟩, rfl⟩) ?_) ?_)
  · rintro y ⟨z : kos 𝔸 Y _ (deg 𝔸 g (a + 1 + 1)) y = 0, w : weight k y = y⟩ _ ⟨v, rfl⟩ e
    obtain ⟨v, rfl⟩ := onto _ v
    obtain ⟨x, e⟩ := (ex _ (y - kos 𝔸 Y _ _ v)).1 (by rw [map_sub, ← kos_onKoszulIndex, ← e]; exact sub_self _)
    refine mem_sup.2 ⟨_, ⟨weight (R := R) k x, ⟨inj _ ?_, weight_weight x⟩, rfl⟩, _, ⟨weight (R := R) (k - 1) v, rfl⟩, ?_⟩
    · rw [← kos_onKoszulIndex, onKoszulIndex_weight, kos_weight, e, map_sub, z, kos_kos]; simp only [sub_self, map_zero]
    rw [onKoszulIndex_weight, kos_weight, e, sub_add_cancel, ← map_add, sub_add_cancel, w]
  rw [QuaternionForms.Gauge.sup_self, (ParametrisedFamilies.gauge R).map_left]
  exact (ParametrisedFamilies.gauge R).anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, kos_onKoszulIndex f v⟩)

theorem part_quot (h : Short X Y Z) : part 𝔸 g Z k a ≤ part 𝔸 g X (k + 1) (a + 1) + part 𝔸 g Y k a := by
  obtain ⟨f, p, inj, ex, onto⟩ := exists_onKoszulIndex (r := r) h
  refine ((ParametrisedFamilies.gauge R).mono_left (X' := ((closed 𝔸 g Z k a).comap (onKoszulIndex r p _) ⊓ (weight k).eqLocus .id).map (onKoszulIndex r p _)) fun z m => ?_).trans ?_
  · obtain ⟨y, rfl⟩ := onto _ z
    have e := (onKoszulIndex_weight p y).trans m.2
    exact ⟨weight (R := R) k y, ⟨mem_comap.2 (e ▸ m), weight_weight y⟩, e⟩
  rw [(ParametrisedFamilies.gauge R).map_left]
  refine ((ParametrisedFamilies.gauge R).triangle _ ((onKoszulIndex r p _).ker ⊔ closed 𝔸 g Y k a) _).trans (add_le_add (gauge_chase (kos 𝔸 Y _ _) (onKoszulIndex r f _) ?_ ?_) ?_)
  · rintro y ⟨m, w : weight k y = y⟩
    obtain ⟨x, e⟩ := (ex _ _).1 ((kos_onKoszulIndex p y).symm.trans m.1)
    exact ⟨x, ⟨inj _ (by rw [← kos_onKoszulIndex, e, kos_kos, map_zero]), inj _ (by rw [onKoszulIndex_weight, e, ← kos_weight, w]; exact e.symm)⟩, e⟩
  · rintro y ⟨-, w : weight k y = y⟩ _ ⟨x, rfl⟩ e
    refine mem_sup.2 ⟨_, (ex _).apply_apply_eq_zero (weight (R := R) k x), weight (R := R) k (y - onKoszulIndex r f _ x),
      ⟨(kos_weight _).trans (by rw [map_sub (kos ..), kos_onKoszulIndex, e, sub_self, map_zero]), weight_weight _⟩, by rw [onKoszulIndex_weight, ← map_add, add_sub_cancel, w]⟩
  refine ((ParametrisedFamilies.gauge R).sup_le_add ..).trans ?_
  rw [(ParametrisedFamilies.gauge R).eq_zero (LinearMap.ker_le_comap _), zero_add]
  exact (ParametrisedFamilies.gauge R).anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨_, kos_onKoszulIndex p v⟩)

theorem part_sub (h : Short X Y Z) : part 𝔸 g X k a ≤ part 𝔸 g Y k a + part 𝔸 g Z (k - 1) (a - 1) := by
  obtain ⟨⟨k, rfl⟩, a, rfl⟩ : (∃ n, n + 1 = k) ∧ ∃ n, n + 1 = a := ⟨add_right_surjective 1 k, add_right_surjective 1 a⟩
  obtain ⟨f, p, inj, ex, onto⟩ := exists_onKoszulIndex (r := r) h
  rw [add_sub_cancel_right, add_sub_cancel_right]
  refine ((ParametrisedFamilies.gauge R).triangle _ (closed 𝔸 g X (k + 1) (a + 1) ⊓ (bounding 𝔸 g Y (a + 1)).comap (onKoszulIndex r f _)) _).trans (add_le_add
    (gauge_chase (onKoszulIndex r f _) .id (fun y m => ⟨_, ⟨(kos_onKoszulIndex f y).trans (by rw [m.1, map_zero]), (onKoszulIndex_weight f y).symm.trans (congrArg _ m.2)⟩, rfl⟩)
      fun x m y n (e : y = _) => ⟨m, by rwa [e] at n⟩) ?_)
  rw [part, ← (ParametrisedFamilies.gauge R).comap_eq (f := onKoszulIndex r p (deg 𝔸 g (a + 1))) (onto _)]
  refine gauge_chase (onKoszulIndex r f _) (kos 𝔸 Y _ _) ?_ ?_
  · rintro x ⟨⟨-, w : weight (k + 1) x = x⟩, y, e⟩
    replace e : kos 𝔸 Y _ _ (weight (R := R) k y) = onKoszulIndex r f _ x := by rw [kos_weight, e, ← onKoszulIndex_weight, w]
    exact ⟨weight (R := R) k y, ⟨(kos_onKoszulIndex p _).trans (by rw [e, (ex _).apply_apply_eq_zero]), (onKoszulIndex_weight p _).symm.trans (congrArg _ (weight_weight y))⟩, e⟩
  rintro x - y ⟨v, n⟩ e
  obtain ⟨v, rfl⟩ := onto _ v
  obtain ⟨u, k⟩ := (ex _ (y - kos 𝔸 Y _ _ v)).1 (by rw [map_sub, ← kos_onKoszulIndex, n, sub_self])
  exact ⟨u, inj _ (by rw [← kos_onKoszulIndex, k, map_sub, kos_kos, e, sub_zero])⟩

variable {K Z I H : ℤ → GrMod 𝒜 (ModuleCat.{0} R)} {ε : ℝ≥0∞} {j o : ℤ} (first : ∀ j, Short (Z j) (K j) (I j))
  (second : ∀ j, Short (I j) (Z (j + 1)) (H (j + 1)))
  (exact : ∀ j, ∀ n ∈ Icc (a - (r + 3)) (a + (r + 3)), defect 𝔸 (K j) (deg 𝔸 g n) (deg 𝔸 g (n + 1)) (deg 𝔸 g (n + 1 + 1)) = 0)
include first second exact

theorem part_cycles (small : ∀ i ∈ Icc (j - (r + 2)) (j + (r + 2)), i ≠ o → ∀ k, ∀ n ∈ Icc (a - (r + 3)) (a + (r + 3)), part 𝔸 g (H i) k n ≤ ε) :
    part 𝔸 g (Z j) k a ≤ (r + 2 : ℕ) * ε ∧ part 𝔸 g (I j) k a ≤ (r + 2 : ℕ) * ε := by
  by_cases out : k < 0 ∨ r + 1 < k
  · simp [part_eq_zero out]
  simp only [mem_Icc] at exact small
  have sub (j k n m) := (part_sub (𝔸 := 𝔸) (g := g) (k := k) (a := n) (first j)).trans (add_le_of_nonpos_left (part_le_defect.trans (exact j n m).le))
  have quot (j k n m) := (part_quot (𝔸 := 𝔸) (g := g) (k := k) (a := n) (first j)).trans (add_le_of_nonpos_right (part_le_defect.trans (exact j n m).le))
  obtain l | l := le_or_gt o j
  · have up (m : ℕ) : ∀ i k n : ℤ, k < m ∧ j ≤ i ∧ i + m ≤ j + (r + 2) ∧ a - (r + 3) + m ≤ n ∧ n ≤ a → part 𝔸 g (I i) k n ≤ m * ε := by
      induction m with intro i k n h
      | zero => simp [part_eq_zero (.inl h.1)]
      | succ m ih =>
        grw [part_sub (second i), sub _ _ _ (by omega), ih _ _ _ (by omega), small _ (by omega) (by omega) _ _ (by omega)]; simp [add_mul]
    exact ⟨(sub _ _ _ (by omega)).trans (up _ _ _ _ (by omega)), up _ _ _ _ (by omega)⟩
  have down (m : ℕ) : ∀ i k n : ℤ, r + 1 < k + m ∧ i ≤ j ∧ j - (r + 2) + m ≤ i ∧ a ≤ n ∧ n + m ≤ a + (r + 3) → part 𝔸 g (Z i) k n ≤ m * ε := by
    induction m with intro i k n h
    | zero => simp [part_eq_zero (r := r) (k := k) (by omega)]
    | succ m ih =>
      obtain ⟨i, rfl⟩ : ∃ n, n + 1 = i := add_right_surjective 1 i
      grw [part_mid (second i), quot _ _ _ (by omega), ih _ _ _ (by omega), small _ (by omega) (by omega) _ _ (by omega)]; simp [add_mul, add_comm]
  exact ⟨down _ _ _ _ (by omega), (quot _ _ _ (by omega)).trans (down _ _ _ _ (by omega))⟩

omit first second exact in
def loss (r : ℕ) : ℕ := (r + 2) * (2 * ((r + 2) * 2 ^ (r + 1)))

omit exact

variable (wide : ∀ j, ∀ n ∈ Icc (a - (r + 4)) (a + (r + 4)), defect 𝔸 (K j) (deg 𝔸 g n) (deg 𝔸 g (n + 1)) (deg 𝔸 g (n + 1 + 1)) = 0)
include wide

theorem defect_le (small : ∀ i ∈ Icc (j - (r + 3)) (j + (r + 3)), i ≠ o → ∀ n ∈ Icc (a - (r + 5)) (a + (r + 5)), elen ((H i).obj (deg 𝔸 g n)) ≤ ε)
    (h : X = Z j ∨ X = I j ∨ X = H j) : defect 𝔸 X (deg 𝔸 g a) (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)) ≤ loss r * ε := by
  have key (i k n) (h : j - 1 ≤ i ∧ i ≤ j ∧ a ≤ n ∧ n ≤ a + 1) := part_cycles (𝔸 := 𝔸) (g := g) (j := i) (k := k) (a := n) first second
    (fun j n m => wide j n (by grind)) fun i m z k n l => part_le_two_pow_mul_elength.trans (mul_le_mul' le_rfl (small i (by grind) z _ (by grind)))
  refine (defect_le_part (ε := 2 * ((r + 2 : ℕ) * (2 ^ (r + 1) * ε))) fun k => ?_).trans_eq (by rw [loss]; push_cast; ring)
  rw [two_mul]
  obtain rfl | rfl | rfl := h
  exacts [le_add_right (key j k a (by omega)).1, le_add_right (key j k a (by omega)).2,
    (part_quot (X := I (j - 1)) (Y := Z j) (by simpa using second (j - 1))).trans (add_le_add (key (j - 1) _ _ (by omega)).2 (key j k a (by omega)).1)]

end FormsAsCovers.GenericFibreTheory.Test
