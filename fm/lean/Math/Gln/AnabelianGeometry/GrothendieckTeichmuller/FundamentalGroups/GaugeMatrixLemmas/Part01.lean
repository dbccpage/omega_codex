import Gln.AnabelianGeometry.GrothendieckTeichmuller.EllipticCurves.Uniformization.Part02
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups Filter Topology
namespace PadicSections.GrothendieckTeichmullerTheory.R

def IsGoodVectorFamily {K : Type} (A : K → V) : Prop :=
  (∀ i, A i ≠ 0) ∧ ∀ i j, i ≠ j → A i - A j ≠ 0 ∧ A i + A j ≠ 0

theorem zero_mem_lattice (n : ℤ) : Lat n 0 := fun _ => ⟨0, by simp⟩

theorem isGoodVectorFamily_of_admissible {K : Type} {A : K → V} (h : IsAdmissibleTuple A) : IsGoodVectorFamily A :=
  ⟨fun i e => h.1 i (e ▸ zero_mem_lattice 1), fun i j n =>
    ⟨fun e => (h.2 i j n).1 (e ▸ zero_mem_lattice 2), fun e => (h.2 i j n).2 (e ▸ zero_mem_lattice 2)⟩⟩

theorem eq_zero_of_lattice_of_norm_lt {n : ℤ} {v : V} (h : Lat n v) (hv : ‖v‖ < n) : v = 0 := by
  funext k
  obtain ⟨m, e⟩ := h k
  have h1 : |v k| < n := lt_of_le_of_lt (norm_le_pi_norm v k) hv
  rw [e] at h1
  have h2 : |n * m| < n := by exact_mod_cast h1
  have h3 : n * m = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro _ rfl) h2
  rw [e, h3]; simp

theorem ok_of_isGoodVectorFamily {K : Type} {A : K → V} (hs : ∀ i, ‖A i‖ < 1) (h : IsGoodVectorFamily A) : IsAdmissibleTuple A := by
  refine ⟨fun i c => h.1 i (eq_zero_of_lattice_of_norm_lt c (by simpa using hs i)), fun i j n =>
    ⟨fun c => (h.2 i j n).1 (eq_zero_of_lattice_of_norm_lt c ?_), fun c => (h.2 i j n).2 (eq_zero_of_lattice_of_norm_lt c ?_)⟩⟩
  · have := norm_sub_le (A i) (A j); have := hs i; have := hs j; push_cast; linarith
  · have := norm_add_le (A i) (A j); have := hs i; have := hs j; push_cast; linarith

theorem norm_lt_one_of_periodCoord {v : V} (h : ‖zz Complex.I v‖ < 1) : ‖v‖ < 1 := by
  rw [pi_norm_lt_iff one_pos]
  have a := Complex.abs_re_le_norm (zz Complex.I v)
  have b := Complex.abs_im_le_norm (zz Complex.I v)
  have a' : (zz Complex.I v).re = v 1 := by simp [zz]
  have b' : (zz Complex.I v).im = v 0 := by simp [zz]
  rw [a'] at a; rw [b'] at b
  rw [Fin.forall_fin_two]
  exact ⟨lt_of_le_of_lt b h, lt_of_le_of_lt a h⟩

theorem isGoodVectorFamily_smul {K : Type} {A : K → V} (h : IsGoodVectorFamily A) {r : ℝ} (hr : r ≠ 0) : IsGoodVectorFamily (r • A) := by
  refine ⟨fun i => smul_ne_zero hr (h.1 i), fun i j n => ⟨?_, ?_⟩⟩
  · simpa [smul_sub] using smul_ne_zero hr (h.2 i j n).1
  · simpa only [smul_add, Pi.smul_apply] using smul_ne_zero hr (h.2 i j n).2

theorem lattice_neg₂ {n : ℤ} {v : V} (h : Lat n v) : Lat n (-v) := fun k => by
  obtain ⟨m, e⟩ := h k
  exact ⟨-m, by simp [e]⟩

theorem lattice_of_lattice_rowMul {n : ℤ} {v : V} (g : SL(2, ℤ)) (h : Lat n (rm v g)) : Lat n v := by
  obtain ⟨a, ha⟩ := h 0
  obtain ⟨b, hb⟩ := h 1
  have d := g.2
  rw [det_fin_two] at d
  have d' : (g.1 0 0 : ℝ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by exact_mod_cast d
  simp only [rm, vecMul, dotProduct, Fin.sum_univ_two, map_apply] at ha hb
  push_cast at ha hb
  unfold Lat
  rw [Fin.forall_fin_two]
  refine ⟨⟨a * g.1 1 1 - b * g.1 1 0, ?_⟩, ⟨b * g.1 0 0 - a * g.1 0 1, ?_⟩⟩
  · push_cast; linear_combination (g.1 1 1 : ℝ) * ha - (g.1 1 0 : ℝ) * hb - v 0 * d'
  · push_cast; linear_combination (g.1 0 0 : ℝ) * hb - (g.1 0 1 : ℝ) * ha - v 1 * d'

theorem ok_of_eq_or_eq_neg {K : Type} {A B : K → V} (h : IsAdmissibleTuple A) (e : ∀ i, B i = A i ∨ B i = -A i) : IsAdmissibleTuple B := by
  refine ⟨fun i c => h.1 i ?_, fun i j n => ?_⟩
  · rcases e i with a | a <;> rw [a] at c
    · exact c
    · simpa using lattice_neg₂ c
  · obtain ⟨p, q⟩ := h.2 i j n
    rcases e i with a | a <;> rcases e j with b | b <;> rw [a, b]
    · exact ⟨p, q⟩
    · exact ⟨by rwa [sub_neg_eq_add], by rwa [← sub_eq_add_neg]⟩
    · exact ⟨fun c => q (by convert lattice_neg₂ c using 1; abel),
        fun c => p (by convert lattice_neg₂ c using 1; abel)⟩
    · exact ⟨fun c => p (by convert lattice_neg₂ c using 1; abel),
        fun c => q (by convert lattice_neg₂ c using 1; abel)⟩

theorem hasFreeRayToOrigin_of_isDeckRelated {K : Type} (x y : X K) (g s) (h : IsDeckRelated x y g s 0) (hx : HasFreeRayToOrigin x) : HasFreeRayToOrigin y := by
  intro r hr
  have o := hx r hr
  have o' : IsAdmissibleTuple fun i => rm ((r • x.1.2) i) g :=
    ⟨fun i c => o.1 i (lattice_of_lattice_rowMul g c), fun i j n =>
      ⟨fun c => (o.2 i j n).1 (lattice_of_lattice_rowMul g (by simpa only [rm, sub_vecMul] using c)),
       fun c => (o.2 i j n).2 (lattice_of_lattice_rowMul g (by simpa only [rm, add_vecMul] using c))⟩⟩
  refine ok_of_eq_or_eq_neg o' fun i => ?_
  have e : y.1.2 i = ((s i : ℤ) : ℝ) • rm (x.1.2 i) g := by
    rw [h.2.2 i]; funext k; simp
  rcases Int.units_eq_one_or (s i) with a | a
  · left; simp [e, a, rm, smul_vecMul]
  · right; simp [e, a, rm, smul_vecMul]

def planeComplexSmul (c : ℂ) (w : V) : V := c.re • w + c.im • ![-w 1, w 0]

theorem planeComplexSmul_add (c : ℂ) (v w : V) : planeComplexSmul c (v + w) = planeComplexSmul c v + planeComplexSmul c w := by
  funext k; fin_cases k <;> simp [planeComplexSmul, vecHead, vecTail] <;> ring
theorem planeComplexSmul_sub (c : ℂ) (v w : V) : planeComplexSmul c (v - w) = planeComplexSmul c v - planeComplexSmul c w := by
  funext k; fin_cases k <;> simp [planeComplexSmul, vecHead, vecTail] <;> ring
theorem planeComplexSmul_z (c : ℂ) : planeComplexSmul c 0 = 0 := by
  funext k; fin_cases k <;> simp [planeComplexSmul]
theorem planeComplexSmul_0 (w : V) : planeComplexSmul 0 w = 0 := by simp [planeComplexSmul]
theorem planeComplexSmul_1 (w : V) : planeComplexSmul 1 w = w := by simp [planeComplexSmul]

theorem countable_add_planeComplexSmul_eq_zero {a : V} (ha : a ≠ 0) (w : V) : {c : ℂ | a + planeComplexSmul c w = 0}.Countable := by
  refine Set.Subsingleton.countable fun c hc d hd => ?_
  have hw : w 0 ^ 2 + w 1 ^ 2 ≠ 0 := fun e => by
    have : w = 0 := by
      funext k; fin_cases k
      · show w 0 = 0
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      · show w 1 = 0
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    apply ha
    simpa [this, planeComplexSmul_z] using hc
  have e : planeComplexSmul c w = planeComplexSmul d w := add_left_cancel (hc.trans (Eq.symm hd))
  have e0 : c.re * w 0 + c.im * -w 1 = d.re * w 0 + d.im * -w 1 := congrFun e 0
  have e1 : c.re * w 1 + c.im * w 0 = d.re * w 1 + d.im * w 0 := congrFun e 1
  apply Complex.ext
  · apply mul_right_cancel₀ hw; linear_combination w 0 * e0 + w 1 * e1
  · apply mul_right_cancel₀ hw; linear_combination w 0 * e1 - w 1 * e0

theorem exists_path_isGoodVectorFamily {K : Type} [Finite K] {A B : K → V} (hA : IsGoodVectorFamily A) (hB : IsGoodVectorFamily B) :
    ∃ α : Path (0 : ℂ) 1, ∀ t, IsGoodVectorFamily fun i => A i + planeComplexSmul (α.extend t) (B i - A i) := by
  have hc : {c : ℂ | IsGoodVectorFamily fun i => A i + planeComplexSmul c (B i - A i)}ᶜ.Countable := by
    refine Set.Countable.mono ?_ ((Set.countable_iUnion fun i => countable_add_planeComplexSmul_eq_zero (hA.1 i) (B i - A i)).union
      (Set.countable_iUnion fun i => Set.countable_iUnion fun j => Set.countable_iUnion fun n : i ≠ j =>
        (countable_add_planeComplexSmul_eq_zero (hA.2 i j n).1 ((B i - A i) - (B j - A j))).union
          (countable_add_planeComplexSmul_eq_zero (hA.2 i j n).2 ((B i - A i) + (B j - A j)))))
    intro c hc
    by_contra h
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at h
    refine hc ⟨h.1, fun i j n => ⟨fun e => (h.2 i j n).1 ?_, fun e => (h.2 i j n).2 ?_⟩⟩
    · rw [planeComplexSmul_sub, ← e]; beta_reduce; abel
    · rw [planeComplexSmul_add, ← e]; beta_reduce; abel
  have hp := hc.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  rw [compl_compl] at hp
  obtain ⟨α, hα⟩ := hp.joinedIn 0 (by simpa [planeComplexSmul_0] using hA) 1 (by simpa [planeComplexSmul_1] using hB)
  exact ⟨α, fun t => hα _⟩

theorem exists_norm_bound_on_unitInterval {K : Type} [Finite K] (f : ℝ → K → V) (hf : Continuous f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, ‖f t i‖ < C := by
  have := Fintype.ofFinite K
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1) hf.continuousOn
  refine ⟨max 1 (C + 1), le_max_left _ _, fun t ht i => lt_max_of_lt_right ?_⟩
  have := (norm_le_pi_norm (f t) i).trans (hC t ht)
  linarith

theorem exists_lift_isGoodVectorFamily {K K' : Type} [Finite K] (j : K' ↪ K) (P : ℝ → K' → V) (hP : Continuous P)
    (gP : ∀ t, IsGoodVectorFamily (P t)) {A B : K → V} (hA : IsGoodVectorFamily A) (hB : IsGoodVectorFamily B)
    (h0 : ∀ t ≤ 0, ∀ k, P t k = A (j k)) (h1 : ∀ t, 1 ≤ t → ∀ k, P t k = B (j k)) :
    ∃ Q : ℝ → K → V, Continuous Q ∧ (∀ t, IsGoodVectorFamily (Q t)) ∧ (∀ t ≤ 0, Q t = A) ∧
      (∀ t, 1 ≤ t → Q t = B) ∧ ∀ t k, Q t (j k) = P (3 * t - 1) k := by
  have := Finite.of_injective j j.injective
  obtain ⟨C, C1, hC⟩ := exists_norm_bound_on_unitInterval P hP
  obtain ⟨n, hn⟩ := exists_injective_nat K
  let M : ℝ → K → V := fun s => Function.extend j (P s) fun i _ => C + n i
  have Mj : ∀ s k, M s (j k) = P s k := fun s k => j.injective.extend_apply _ _ _
  have Mn : ∀ s i, (¬ ∃ k, j k = i) → M s i = fun _ => C + n i := fun s i h =>
    Function.extend_apply' _ _ _ h
  have Mc : ∀ i, Continuous fun s => M s i := fun i => by
    by_cases h : ∃ k, j k = i
    · obtain ⟨k, rfl⟩ := h
      simp only [Mj]; fun_prop
    · simp only [Mn _ _ h]; fun_prop
  have Mg : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsGoodVectorFamily (M s) := fun s hs => by
    have b : ∀ k, -C < P s k 0 ∧ P s k 0 < C := fun k =>
      abs_lt.1 (lt_of_le_of_lt (norm_le_pi_norm (P s k) 0) (hC s hs k))
    have nn : ∀ i, (0 : ℝ) ≤ n i := fun i => Nat.cast_nonneg _
    refine ⟨fun i => ?_, fun i l ne => ?_⟩
    · by_cases h : ∃ k, j k = i
      · obtain ⟨k, rfl⟩ := h
        rw [Mj]; exact (gP s).1 k
      · rw [Mn _ _ h]; intro e
        have e0 : C + n i = 0 := congrFun e 0
        linarith [nn i]
    · by_cases h : ∃ k, j k = i <;> by_cases h' : ∃ k, j k = l
      · obtain ⟨k, rfl⟩ := h
        obtain ⟨k', rfl⟩ := h'
        rw [Mj, Mj]; exact (gP s).2 k k' fun e => ne (e ▸ rfl)
      · obtain ⟨k, rfl⟩ := h
        rw [Mj, Mn _ _ h']
        constructor <;> intro e <;> have e0 := congrFun e 0 <;>
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e0 <;> linarith [nn l, (b k).1, (b k).2]
      · obtain ⟨k, rfl⟩ := h'
        rw [Mj, Mn _ _ h]
        constructor <;> intro e <;> have e0 := congrFun e 0 <;>
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e0 <;> linarith [nn i, (b k).1, (b k).2]
      · rw [Mn _ _ h, Mn _ _ h']
        constructor <;> intro e <;> have e0 := congrFun e 0 <;>
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e0
        · exact ne (hn (by exact_mod_cast (by linarith : (n i : ℝ) = n l)))
        · linarith [nn i, nn l]
  have M0 : ∀ s ≤ 0, M s = M 0 := fun s hs => by
    have : P s = P 0 := funext fun k => (h0 s hs k).trans (h0 0 le_rfl k).symm
    simp only [M, this]
  have M1 : ∀ s, 1 ≤ s → M s = M 1 := fun s hs => by
    have : P s = P 1 := funext fun k => (h1 s hs k).trans (h1 1 le_rfl k).symm
    simp only [M, this]
  obtain ⟨α, hα⟩ := exists_path_isGoodVectorFamily (Mg 0 (by simp)) hA
  obtain ⟨β, hβ⟩ := exists_path_isGoodVectorFamily (Mg 1 (by simp)) hB
  refine ⟨fun t i => M (3 * t - 1) i + planeComplexSmul (α.extend (1 - 3 * t)) (A i - M 0 i) +
    planeComplexSmul (β.extend (3 * t - 2)) (B i - M 1 i), continuous_pi fun i => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t k => ?_⟩
  · have := Mc i
    have c1 : Continuous fun t : ℝ => M (3 * t - 1) i := (Mc i).comp (by fun_prop)
    unfold planeComplexSmul
    fun_prop
  · by_cases a : 3 * t - 1 ≤ 0
    · simp only [M0 _ a, β.extend_of_le_zero (by linarith : 3 * t - 2 ≤ 0), planeComplexSmul_0, add_zero]
      exact hα _
    · simp only [α.extend_of_le_zero (by linarith : 1 - 3 * t ≤ 0), planeComplexSmul_0, add_zero]
      by_cases b : 1 ≤ 3 * t - 1
      · simp only [M1 _ b]; exact hβ _
      · simp only [β.extend_of_le_zero (by linarith : 3 * t - 2 ≤ 0), planeComplexSmul_0, add_zero]
        exact Mg _ ⟨by linarith, by linarith⟩
  · funext i
    simp only [M0 _ (by linarith : 3 * t - 1 ≤ 0), β.extend_of_le_zero (by linarith : 3 * t - 2 ≤ 0),
      α.extend_of_one_le (by linarith : 1 ≤ 1 - 3 * t), planeComplexSmul_0, planeComplexSmul_1]
    abel
  · funext i
    simp only [M1 _ (by linarith : 1 ≤ 3 * t - 1), β.extend_of_one_le (by linarith : 1 ≤ 3 * t - 2),
      α.extend_of_le_zero (by linarith : 1 - 3 * t ≤ 0), planeComplexSmul_0, planeComplexSmul_1]
    abel
  · simp only [Mj, h0 0 le_rfl, h1 1 le_rfl, sub_self, planeComplexSmul_z, add_zero]

theorem exists_path_lift_subtuple {K K' : Type} [Finite K] (j : K' ↪ K) (x y : X K) (p' : Path (sx j x) (sx j y))
    (hx : HasFreeRayToOrigin x) (hy : HasFreeRayToOrigin y) (hp : ∀ a, HasFreeRayToOrigin (p' a)) :
    ∃ p : Path x y, (∀ a, HasFreeRayToOrigin (p a)) ∧ umap (sx j) (discretePathClass p) = discretePathClass p' := by
  have pe : ∀ t, HasFreeRayToOrigin (p'.extend t) := fun t => hp _
  obtain ⟨Q, Qc, Qg, Q0, Q1, Qj⟩ := exists_lift_isGoodVectorFamily j (fun t => (p'.extend t).1.2) (by fun_prop)
    (fun t => isGoodVectorFamily_of_admissible (p'.extend t).2) (isGoodVectorFamily_of_admissible x.2) (isGoodVectorFamily_of_admissible y.2)
    (fun t ht k => by rw [p'.extend_of_le_zero ht]; rfl)
    (fun t ht k => by rw [p'.extend_of_one_le ht]; rfl)
  obtain ⟨C, C1, hC⟩ := exists_norm_bound_on_unitInterval Q Qc
  have C0 : 0 < C := by linarith
  obtain ⟨ρ, ρc, ρm, ρ0, ρ1, ρi⟩ : ∃ ρ : unitInterval → ℝ, Continuous ρ ∧ (∀ t, ρ t ∈ Set.Ioc (0 : ℝ) 1) ∧
      ρ 0 = 1 ∧ ρ 1 = 1 ∧ ∀ t : unitInterval, 0 ≤ 3 * (t : ℝ) - 1 → 3 * (t : ℝ) - 1 ≤ 1 → ρ t = C⁻¹ := by
    have i0 := inv_pos.2 C0
    have i1 := inv_le_one_of_one_le₀ C1
    refine ⟨fun t => max C⁻¹ (max (1 - 3 * t) (3 * t - 2)), by fun_prop, fun t =>
      ⟨lt_max_of_lt_left i0, max_le i1 (max_le (by linarith [t.2.1]) (by linarith [t.2.2]))⟩,
      ?_, ?_, fun t a b => max_eq_left (max_le (by linarith) (by linarith))⟩
    · norm_num [i1]
    · norm_num [i1]
  have key : ∀ t : unitInterval, ∀ r ∈ Set.Ioc (0 : ℝ) 1, IsAdmissibleTuple (r • ρ t • Q (3 * t - 1)) := by
    intro t r hr
    have m : r * ρ t ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨mul_pos hr.1 (ρm t).1, mul_le_one₀ hr.2 (ρm t).1.le (ρm t).2⟩
    rw [smul_smul]
    by_cases a : 3 * (t : ℝ) - 1 ≤ 0
    · rw [Q0 _ a]; exact hx _ m
    by_cases b : 1 ≤ 3 * (t : ℝ) - 1
    · rw [Q1 _ b]; exact hy _ m
    refine ok_of_isGoodVectorFamily (fun i => ?_) (isGoodVectorFamily_smul (Qg _) m.1.ne')
    have h := hC (3 * t - 1) ⟨by linarith, by linarith⟩ i
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg m.1.le, ρi t (by linarith) (by linarith), mul_assoc]
    have h' : C⁻¹ * ‖Q (3 * t - 1) i‖ < 1 := (inv_mul_lt_one₀ C0).2 h
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hr.2) h'
  let p : Path x y :=
    { toFun := fun t => ⟨((p'.extend (3 * (3 * t - 1) - 1)).1.1, ρ t • Q (3 * t - 1)),
        by simpa using key t 1 (by simp)⟩
      continuous_toFun := by fun_prop
      source' := by
        apply Subtype.ext
        simp only
        rw [p'.extend_of_le_zero (by norm_num), ρ0, Q0 _ (by norm_num), one_smul]; rfl
      target' := by
        apply Subtype.ext
        simp only
        rw [p'.extend_of_one_le (by norm_num), ρ1, Q1 _ (by norm_num), one_smul]; rfl }
  refine ⟨p, key, ?_⟩
  unfold umap
  rw [PathGroupoidUniversalGroup.lift_apply_ucls]
  have e0 : ∀ (z z' : X K') (r : ℝ) (h), z = z' → r = 1 → (⟨(z.1.1, r • z.1.2), h⟩ : X K') = z' := by
    rintro z _ _ h rfl rfl
    exact Subtype.ext (by simp)
  refine ucls_eq_of_homotopic ⟨⟨⟨⟨fun z =>
    ⟨((p'.extend (z.1 * z.2 + (1 - z.1) * (3 * (3 * z.2 - 1) - 1))).1.1,
      ((z.1 : ℝ) + (1 - z.1) * ρ z.2) •
        (p'.extend (z.1 * z.2 + (1 - z.1) * (3 * (3 * z.2 - 1) - 1))).1.2), pe _ _ ?_⟩,
      by fun_prop⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · have := z.1.2.1; have := z.1.2.2; have := (ρm z.2).1; have := (ρm z.2).2
    constructor <;> nlinarith
  · apply Subtype.ext
    simp only [Set.Icc.coe_zero, zero_mul, zero_add, sub_zero, one_mul]
    refine Prod.ext rfl (funext fun k => ?_)
    exact congrArg (ρ t • ·) (Qj _ k).symm
  · exact e0 _ _ _ _ (by simp) (by simp)
  · rintro s t (rfl | rfl)
    · refine e0 _ _ _ _ ?_ (by simp [ρ0])
      rw [p'.extend_of_le_zero (by simp only [Set.Icc.coe_zero]; linarith [s.2.2])]
      exact (p.map (sx j).continuous).source.symm
    · refine e0 _ _ _ _ ?_ (by simp [ρ1])
      rw [p'.extend_of_one_le (by simp only [Set.Icc.coe_one]; linarith [s.2.2])]
      exact (p.map (sx j).continuous).target.symm

theorem gaugeMatrix_first_lemma (l : BaseFacts) : D0 := fun K _ => by
  refine ⟨fun A h => ?_, hasFreeRayToOrigin_of_isDeckRelated, fun x y hx hy => ?_, fun K' j x y p' => exists_path_lift_subtuple j x y p'⟩
  · have : IsAdmissibleTuple A ↔ IsGoodVectorFamily A := ⟨isGoodVectorFamily_of_admissible, ok_of_isGoodVectorFamily fun i => norm_lt_one_of_periodCoord (h i)⟩
    simp only [this, IsGoodVectorFamily, ne_eq, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · let j : Empty ↪ K := ⟨Empty.elim, fun a => a.elim⟩
    have ok : ∀ A : Empty → V, IsAdmissibleTuple A := fun A => ⟨fun i => i.elim, fun i => i.elim⟩
    let γ := PathConnectedSpace.somePath x.1.1 y.1.1
    obtain ⟨p, h, -⟩ := exists_path_lift_subtuple j x y
      { toFun := fun t => ⟨(γ t, Empty.elim), ok _⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (Prod.ext γ.source (funext fun i => i.elim))
        target' := Subtype.ext (Prod.ext γ.target (funext fun i => i.elim)) } hx hy
      fun _ _ _ => ok _
    exact ⟨p, h⟩

end PadicSections.GrothendieckTeichmullerTheory.R
