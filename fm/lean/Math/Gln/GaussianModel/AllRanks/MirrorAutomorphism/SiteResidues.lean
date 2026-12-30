import Gln.GaussianModel.AllRanks.MirrorAutomorphism.FarPointCounts

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Function Far 𝔸 Matrix
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} {p : Nat.Primes} {𝕜 : Residue W p} {s s' : Qbar} {j j' : ZMod p} {ε : ℝ}

theorem small_add (a : ‖𝕜.num s‖ < 1) (b : ‖𝕜.num s'‖ < 1) : ‖𝕜.num (s + s')‖ < 1 :=
  map_add 𝕜.num s s' ▸ (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt a b)

theorem has_iff {a : ℤ} : 𝕜.Has s a ↔ ‖𝕜.num (a - s)‖ < 1 := by
  have h := 𝕜.has_int a
  refine ⟨fun k => ?_, fun k => by simpa only [Residue.Has, sub_add_sub_cancel] using small_add h k⟩
  rw [Residue.Has, ← norm_neg, ← map_neg, neg_sub] at h
  simpa only [sub_add_sub_cancel] using small_add h k

theorem has_add (a : 𝕜.Has s j) (b : 𝕜.Has s' j') : 𝕜.Has (s + s') (j + j') := by
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (ZMod.intCast_surjective j) (ZMod.intCast_surjective j')
  rw [← Int.cast_add, has_iff, Int.cast_add, add_sub_add_comm]; exact small_add (has_iff.1 a) (has_iff.1 b)

theorem has_mul (a : 𝕜.Has s j) (b : 𝕜.Has s' j') : 𝕜.Has (s * s') (j * j') := by
  obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (ZMod.intCast_surjective j) (ZMod.intCast_surjective j')
  have le (x : ℤ) := (𝕜.norm_intCast x).trans_le (Padic.norm_int_le_one _)
  have mul {u v} (h : ‖𝕜.num u‖ ≤ 1) (k : ‖𝕜.num v‖ < 1) : ‖𝕜.num (u * v)‖ < 1 := by
    rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt k
  rw [has_iff] at a b
  rw [← Int.cast_mul, has_iff]
  convert small_add (small_add (mul (le x) b) (mul (le y) a)) (mul (le (-1)) (mul a.le b)) using 3
  push_cast; ring

theorem has_sub (a : 𝕜.Has s j) (b : 𝕜.Has s' j') : 𝕜.Has (s - s') (j - j') := by simpa [sub_eq_add_neg] using has_add a (has_mul (𝕜.has_int (-1)) b)

theorem has_sum {I : Type*} {S : Finset I} {s : I → Qbar} {j : I → ZMod p} (h : ∀ i, 𝕜.Has (s i) (j i)) : 𝕜.Has (∑ i ∈ S, s i) (∑ i ∈ S, j i) :=
  sum_hom_rel (by simpa using 𝕜.has_int 0) fun i _ _ => has_add (h i)

theorem has_unique (a : 𝕜.Has s j) (b : 𝕜.Has s j') : j = j' := by
  obtain ⟨x, e⟩ := ZMod.intCast_surjective (j - j')
  have := has_sub a b
  rwa [← e, has_iff, sub_self, sub_zero, 𝕜.norm_intCast, Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, e, sub_eq_zero] at this

theorem has_site {x : FarPoint n} {α : Fin n → ℤ} (h : ∀ i, 𝕜.Has (x.α i) (α i)) {t} (low : IsLow p t) : 𝕜.Has (x.site t) (res p α t) := by
  simpa [dotProduct, Pi.single_apply, FarPoint.site, mul_sub, mul_comm] using
    has_add (𝕜.has_res α low) (has_sum (S := univ) fun i => has_mul (𝕜.has_res (Pi.single i 1) low) (has_sub (h i) (𝕜.has_int (α i))))

variable (n) in
theorem exists_compact_agree : ∃ C : Set (GL (Fin n) 𝔸), IsCompact C ∧ ∀ {p g g'}, Agree p g g' → g * g'⁻¹ ∈ C :=
  ⟨joinGL 1 '' integralGL (Fin n), isCompact_integralGL.image (by fun_prop), fun a =>
    ⟨_, a.div.integral, eq_of_realGL_eq_of_finiteGL_eq (by rw [a.div.real_eq]; simp) (finiteGL_joinGL ..)⟩⟩

theorem eventually_of_agree {P : GL (Fin n) 𝔸 → Prop} (h : ∀ᶠ g in recedingFilter n, P g) : ∀ᶠ g in recedingFilter n, ∀ p g', Agree p g g' → P g' :=
  let ⟨_, c, m⟩ := exists_compact_agree n
  (h.recedingFilter_compact c).mono fun g h p g' a => by simpa using h _ (m a.symm)

theorem exists_address_agree {K} (k : IsCompact K) : ∃ K', IsCompact K' ∧ ∀ {p g g' t}, Agree (n := n) p g g' → address g' t ∈ K → address g t ∈ K' :=
  let ⟨_, c, m⟩ := exists_compact_agree n
  ⟨_, (c.prod k).image (f := fun x => x.1.1 *ᵥ x.2) (by fun_prop), fun a h => ⟨(_, _), ⟨m a, h⟩, address_mul.symm.trans (by simp)⟩⟩

variable (W) in
theorem eventually_dist_farModel (w : Pos) (l : Cond n) (pos : 0 < ε) : ∀ᶠ q in cofinite ×ˢ recedingFilter n, ∀ g', Agree q.1 q.2 g' →
    ∀ (𝕜 : Residue W q.1) α s, dist (𝕜.farModel q.2 α s w l) (𝕜.farModel g' α s w l) ≤ ε := by
  classical
  obtain ⟨U, u, V, v, h⟩ := eventually_prod_iff.1 (eventually_degree_move l.1 (mul_pos pos w.2))
  refine ((eventually_agree u).prod_mk v).mono ?_
  rintro ⟨p, g⟩ ⟨near, far⟩ g' (a : Agree p g g') 𝕜 α s
  have one : density (g * g'⁻¹) = 1 := by simpa using a.div.density_eq
  have e t : |density (g * g'⁻¹) • l.1.move (g * g'⁻¹) - l.1| (address g t) = |l.1 (address g t) - l.1 (address g' t)| := by
    rw [one, one_smul, ContinuousProfile.abs_apply, CompactlySupportedContinuousMap.sub_apply, ContinuousProfile.move_apply, ← address_mul, abs_sub_comm]; simp
  have d := h (near g g' a) far
  rw [degree_eq (S := vectors g l.1 ∪ vectors g' l.1) fun t => by rw [e]; contrapose; simp +contextual] at d
  simp only [e, abs_nonneg, max_eq_left] at d
  rw [𝕜.farModel_eq g α s w (subset_union_left (s₂ := vectors g' l.1)), 𝕜.farModel_eq g' α s w (subset_union_right (s₁ := vectors g l.1)), ← a.density_eq]
  refine (Acts.dist_model_le _ (fun _ _ => .nat _) ..).trans ?_
  simp only [sub_self, abs_zero, zero_add, ← sub_div, abs_div, ← sum_div, abs_of_pos (mul_pos w.2 (density_pos g))]
  rwa [mul_comm, ← div_div, div_le_iff₀ w.2]

end Grand.Mirror
