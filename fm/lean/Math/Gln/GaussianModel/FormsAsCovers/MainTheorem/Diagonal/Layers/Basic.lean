import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.AffineCoordinates

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Set
open Grand.Variety (ev od tens tens_subset mul_mem_tens finite_tens image_tens)
open Submodule (subset_span span_le)
open scoped ENNReal Pointwise

variable {R : Type} [OpField R] {X Y Z g g' : Set R} {f z : R} {k : ℕ} {s t D E : ℝ}

theorem move_perm (γ : 𝔖) (f : R) : move (γ : Site ↪ Site) f = γ • f := move_eq _ (Nominal.lies f) fun _ _ => rfl

theorem halves_mul (a b c d : R) : ev a * od b * (ev c * od d) = ev (a * c) * od (b * d) := by simp [(Grand.Variety.commute_evenEmbedding_oddEmbedding c b).mul_mul_mul_comm]

theorem pow_finite (h : Z.Finite) : ∀ k, (pow Z k).Finite | 0 => finite_one | k + 1 => finite_tens h (pow_finite h k)

@[gcongr] theorem pow_mono (h : Y ⊆ Z) : ∀ k, pow Y k ⊆ pow Z k | 0 => le_rfl | k + 1 => Grand.Variety.tens_mono h (pow_mono h k)

theorem image_pow (φ : R →ₒ R) (Z : Set R) (k) : φ '' pow Z k = pow (φ '' Z) k := by
  induction k <;> simp [pow, image_tens, singleton_one, *]

theorem pow_unit (h : ∃ u ∈ Z, IsUnit u) : ∀ k, ∃ u ∈ pow Z k, IsUnit u
  | 0 => ⟨1, rfl, isUnit_one⟩
  | k + 1 => let ⟨_, m, u⟩ := h; let ⟨_, n, v⟩ := pow_unit h k; ⟨_, mul_mem_tens m n, (u.map _).mul (v.map _)⟩

namespace Degrees

variable {root : ℕ → R →ₒ R} (A : Degrees root)

theorem mono (l : s ≤ t) : (A s : Set R) ⊆ A t := fun f m => by
  obtain ⟨γ, e : ev f = _⟩ := exists_move_eq TestsBoundedBy.even f
  simpa only [map_one, _root_.mul_one, e, inv_smul_smul, add_sub_cancel] using! A.copy γ⁻¹ (A.mul m (A.one (sub_nonneg.2 l)))

theorem moved (J) (m : f ∈ A t) : move J f ∈ A t := A.copy _ m

theorem tens (y : Y ⊆ A s) (z : Z ⊆ A t) : tens Y Z ⊆ A (s + t) := tens_subset.2 fun _ a _ b => A.mul (y a) (z b)

theorem pow (z : Z ⊆ A t) : ∀ k : ℕ, pow Z k ⊆ A (k * t)
  | 0 => one_subset.2 (A.one (by simp))
  | k + 1 => (A.tens z (pow z k)).trans (A.mono (by push_cast; linarith))

theorem image (ne : k ≠ 0) : root k '' Z ⊆ A t ↔ Z ⊆ A (k * t) := by simp [subset_def, A.flow ne]

end Degrees

namespace Room

variable (M : Room R) {V W : Submodule M.Λ M.Amb} {r : ℝ≥0∞}

theorem mul_mem (m : f ∈ M.span g) (p : z ∈ M.poly) : f * z ∈ M.span g := (M.span g).smul_mem ⟨.op z, p⟩ m

theorem map_span (φ : R →+ R) (h : ∀ f ∈ g, ∀ p ∈ M.poly, φ (f * p) ∈ M.span g') (m : z ∈ M.span g) : φ z ∈ M.span g' := by
  obtain ⟨n, c, v, rfl⟩ := Submodule.mem_span_set'.1 m
  exact map_sum φ .. ▸ sum_mem fun i _ => h _ (v i).2 _ (c i).2

theorem hom_span (φ : R →+* R) (h : ∀ p ∈ M.poly, φ p ∈ M.poly) (l : Z ⊆ M.span g) : φ '' Z ⊆ M.span (φ '' g) := image_subset_iff.2 fun _ m =>
  M.map_span φ.toAddMonoidHom (fun f m p k => by simpa using M.mul_mem (subset_span (mem_image_of_mem φ m)) (h p k)) (l m)

theorem tens_span (y : Y ⊆ M.span g) (z : Z ⊆ M.span g') : tens Y Z ⊆ M.span (tens g g') := tens_subset.2 fun _ a v b => by
  refine M.map_span (g' := tens g g') ((AddMonoidHom.mulRight (od v)).comp ev.toAddMonoidHom) (fun f m p i => ?_) (y a)
  refine M.map_span (g' := tens g g') ((AddMonoidHom.mulLeft (ev (f * p))).comp od.toAddMonoidHom) (fun f' n q j => ?_) (z b)
  simpa [(Grand.Variety.commute_evenEmbedding_oddEmbedding p f').mul_mul_mul_comm] using
    M.mul_mem (z := ev p * od q) (subset_span (mul_mem_tens m n)) (M.poly.mul_mem (M.copy_poly _ i) (M.copy_poly _ j))

theorem Γ_mono : Monotone M.Γ := fun _ _ l _ m => by simpa using M.smul_mem (M.sec.one (sub_nonneg.2 l)) m

theorem ne_top (l : V ≤ M.Γ t) : M.G V W ≠ ∞ := ne_top_of_le_ne_top (M.len_eq (t := max t 1) (by positivity) ▸ ENNReal.ofReal_ne_top)
  (M.G.mono (l.trans (M.Γ_mono (le_max_left ..))) bot_le)

theorem mul_le_iff : M.mul Z t ≤ W ↔ ∀ f ∈ Z, ∀ ξ ∈ M.Γ t, f • ξ ∈ W := by simp only [mul, iSup₂_le_iff, Submodule.map_le_iff_le_comap]; rfl

theorem mem_mul {ξ} (m : f ∈ Z) (x : ξ ∈ M.Γ t) : f • ξ ∈ M.mul Z t := M.mul_le_iff.1 le_rfl f m ξ x

@[gcongr] theorem mul_mono (l : Y ⊆ Z) (k : s ≤ t) : M.mul Y s ≤ M.mul Z t := M.mul_le_iff.2 fun _ m _ x => M.mem_mul (l m) (M.Γ_mono k x)

theorem mul_le (h : Z ⊆ M.sec D) (t) : M.mul Z t ≤ M.Γ (D + t) := M.mul_le_iff.2 fun _ m _ => M.smul_mem (h m)

theorem mul_union : M.mul (Y ∪ Z) t = M.mul Y t ⊔ M.mul Z t := iSup_union

theorem mul_single : M.mul {f} t = (M.Γ t).map (M.act f) := iSup_singleton

theorem mul_one : M.mul 1 t = M.Γ t := M.mul_single.trans (by ext; simp)

theorem map_mul : (M.mul Z t).map (M.act f) = M.mul ((f * ·) '' Z) t := by
  simp only [mul, Submodule.map_iSup, iSup_image, ← Submodule.map_comp]; congr! 5; ext; simp [mul_smul]

theorem size_nonneg : 0 ≤ M.size Z t := ENNReal.toReal_nonneg

theorem ofReal_size (h : Z ⊆ M.sec D) : .ofReal (M.size Z t) = M.G (M.mul Z t) ⊥ := ENNReal.ofReal_toReal (M.ne_top (M.mul_le h t))

theorem size_mono (h : Z ⊆ M.sec D) (l : Y ⊆ Z) : M.size Y t ≤ M.size Z t :=
  ENNReal.toReal_mono (M.ne_top (M.mul_le h t)) (M.G.mono_left (M.mul_mono l le_rfl))

theorem gap_eq (y : Y ⊆ M.sec D) (z : Z ⊆ M.sec D) : M.G (M.mul Y t) (M.mul Z t) = .ofReal (M.size (Y ∪ Z) t - M.size Z t) := by
  rw [ENNReal.ofReal_sub _ M.size_nonneg, M.ofReal_size z, M.ofReal_size (union_subset y z), mul_union, sup_comm, M.G.sup_left, sup_bot_eq,
    ENNReal.add_sub_cancel_left (M.ne_top (M.mul_le z t))]

theorem colength_eq (z : Z ⊆ M.sec D) (p : 0 < D + t) : M.G (M.Γ (D + t)) (M.mul Z t) = .ofReal (M.len (D + t) - M.size Z t) := by
  rw [ENNReal.ofReal_sub _ M.size_nonneg, M.ofReal_size z, ← M.len_eq p, ← M.G.add_of_le (M.mul_le z t) bot_le, ENNReal.add_sub_cancel_right (M.ne_top (M.mul_le z t))]

theorem directed (Z : Set R) (t) : Directed (· ≤ ·) fun Y : {Y // Y ⊆ Z ∧ Y.Finite} => M.mul Y t := fun a b =>
  ⟨⟨_, union_subset a.2.1 b.2.1, a.2.2.union b.2.2⟩, M.mul_mono subset_union_left le_rfl, M.mul_mono subset_union_right le_rfl⟩

theorem mul_eq_iSup (Z : Set R) (t) : M.mul Z t = ⨆ Y : {Y // Y ⊆ Z ∧ Y.Finite}, M.mul Y t := le_antisymm
  (M.mul_le_iff.2 fun f m _ x => Submodule.mem_iSup_of_mem ⟨{f}, by simpa⟩ (M.mem_mul rfl x)) (iSup_le fun Y => M.mul_mono Y.2.1 le_rfl)

theorem size_le (z : Z ⊆ M.sec D) (h : ∀ Y ⊆ Z, Y.Finite → M.size Y t ≤ s) : M.size Z t ≤ s := by
  refine ENNReal.toReal_le_of_le_ofReal (M.size_nonneg.trans (h ∅ (by simp) (by simp))) ?_
  rw [mul_eq_iSup, M.G.iSup_left (M.directed _ _)]
  exact iSup_le fun Y => M.ofReal_size (Y.2.1.trans z) ▸ ENNReal.ofReal_le_ofReal (h _ Y.2.1 Y.2.2)

theorem len_le_size (z : Z ⊆ M.sec D) (p : 0 < t) : (∃ u ∈ Z, IsUnit u) → M.len t ≤ M.size Z t
  | ⟨u, m, h⟩ => le_trans (by
      have := M.vol_pos
      rw [size, mul_single, ← Submodule.map_bot (M.act u), M.G.map_eq h.smul_bijective.1, M.len_eq p, ENNReal.toReal_ofReal (by positivity)])
    (M.size_mono z (singleton_subset_iff.2 m))

theorem exists_swap (γ : 𝔖) (h : Z.Finite) : ∃ c ∈ M.sec 0, (∀ z ∈ Z, c * z = γ • z * c) ∧ ∀ Y ⊆ Z, ∀ t, (M.mul Y t).map (M.act c) = M.mul ((γ • ·) '' Y) t := by
  lift Z to Finset R using h
  obtain ⟨c, m, c', n, inv, e⟩ := M.swaps γ Z
  refine ⟨c, m, e, fun Y l t => M.map_mul.trans (le_antisymm ?_ ?_)⟩ <;> refine M.mul_le_iff.2 (forall_mem_image.2 fun f k ξ x => ?_)
  · rw [e f (l k), mul_smul]; exact M.mem_mul ⟨f, k, rfl⟩ (by simpa using M.smul_mem m x)
  · convert M.mem_mul (mem_image_of_mem (c * ·) k) (zero_add t ▸ M.smul_mem n x) using 1
    rw [← mul_smul (c * f), e f (l k), mul_assoc, inv, _root_.mul_one]

theorem size_move (J) (h : Z.Finite) : M.size (move J '' Z) t = M.size Z t := by
  have le {Z : Set R} (h : Z.Finite) (γ : 𝔖) : M.G (M.mul ((γ • ·) '' Z) t) ⊥ ≤ M.G (M.mul Z t) ⊥ := by
    obtain ⟨c, -, -, e⟩ := M.exists_swap γ h
    simpa [e Z le_rfl] using M.G.map_le (M.act c) (M.mul Z t) ⊥
  obtain ⟨γ, e⟩ := Grand.Variety.exists_move_on J h.countable
  rw [image_congr e, size, size, (le h γ).antisymm (by simpa only [image_image, inv_smul_smul, image_id'] using le (h.image (γ • ·)) γ⁻¹)]

theorem le_ideal (z : Z ⊆ M.sec D) (l : Z ⊆ M.span g) : M.mul Z t ≤ M.ideal g :=
  le_iSup_of_le (max D t) (M.mul_mono (subset_inter (z.trans (M.sec.mono le_sup_left)) l) le_sup_right)

theorem ideal_le (l : g ⊆ M.span g') : M.ideal g ≤ M.ideal g' := iSup_le fun _ => M.le_ideal inter_subset_left fun _ m => span_le.2 l m.2

@[gcongr] theorem ideal_mono (l : g ⊆ g') : M.ideal g ≤ M.ideal g' := M.ideal_le (l.trans subset_span)

theorem map_ideal (m : f ∈ M.sec D) (h : ∀ z ∈ g, f * z ∈ M.span g') : (M.ideal g).map (M.act f) ≤ M.ideal g' := by
  rw [ideal, Submodule.map_iSup]
  exact iSup_le fun _ => M.map_mul.trans_le (M.le_ideal (image_subset_iff.2 fun _ k => M.mul_sec m k.1) (image_subset_iff.2 fun _ k =>
    M.map_span (.mulLeft f) (fun z i p j => by simpa [mul_assoc] using M.mul_mem (h z i) j) k.2))

theorem copy_le (γ : 𝔖) (z : Z.Finite) (h : g.Finite) : M.G (M.mul ((γ • ·) '' Z) t) (M.ideal ((γ • ·) '' g)) ≤ M.G (M.mul Z t) (M.ideal g) := by
  obtain ⟨c, m, swap, e⟩ := M.exists_swap γ (z.union h)
  exact (M.G.mono (e Z subset_union_left t).ge (M.map_ideal m fun f k => swap f (.inr k) ▸ M.mul_mem (subset_span ⟨f, k, rfl⟩) (M.poly_mem m))).trans (M.G.map_le ..)

theorem colength_copy (γ : 𝔖) (h : g.Finite) : M.G (M.Γ t) (M.ideal ((γ • ·) '' g)) ≤ M.G (M.Γ t) (M.ideal g) := by
  simpa only [image_one, smul_one, singleton_one, M.mul_one] using M.copy_le (t := t) γ finite_one h

namespace Rules

variable {M} (h : M.Rules)

include h

theorem absorb (p : 0 < s) (l : t ≤ E + s) (q : 0 ≤ E) (Z : Set R) : M.G (M.mul Z t) (M.mul (Z * M.sec E) s) = 0 :=
  M.G.iSup_eq_zero.2 fun f => M.G.iSup_eq_zero.2 fun m => nonpos_iff_eq_zero.1 <| (M.G.mono (Submodule.map_mono (M.Γ_mono l))
    (M.map_mul.trans_le (M.mul_mono (image_subset_iff.2 fun _ => mul_mem_mul m) le_rfl))).trans ((M.G.map_le (M.act f) ..).trans (h.generate q p).le)

theorem exists_row' (p : 0 < s) (v : V ≤ M.Γ t) (l : M.G V (W ⊔ M.ideal g) < r) :
    ∃ (D : ℝ) (Z : Set R), Z.Finite ∧ Z ⊆ M.sec D ∧ Z ⊆ M.span g ∧ M.G V (W ⊔ M.mul Z s) < r := by
  have zero : M.G (M.ideal g) (M.mul (⋃ D, M.sec D ∩ M.span g) s) = 0 := M.G.iSup_eq_zero.2 fun t =>
    M.G.zero_trans (h.absorb (E := |t|) p (by linarith [le_abs_self t]) (abs_nonneg t) _) <| M.G.eq_zero <| M.mul_mono (mul_subset_iff.2 fun _ a _ b =>
      mem_iUnion.2 ⟨_, M.mul_sec a.1 b, M.mul_mem a.2 (M.poly_mem b)⟩) le_rfl
  replace l := ((M.G.triangle ..).trans (add_le_of_nonpos_right ((M.G.sup_sup W _ W _).trans (add_nonpos (M.G.self W).le zero.le)))).trans_lt l
  have ⟨i⟩ : Nonempty {Y // Y ⊆ (⋃ D, M.sec D ∩ M.span g : Set R) ∧ Y.Finite} := ⟨∅, by simp⟩
  have := Nonempty.intro i
  rw [M.mul_eq_iSup, sup_iSup, M.G.iSup_right (i := i) (by exact (M.directed _ _).mono_comp _ fun _ _ l => sup_le_sup_left l W) (M.ne_top v)] at l
  obtain ⟨⟨Z, sub, fin⟩, l⟩ := iInf_lt_iff.1 l
  obtain ⟨D, k⟩ := (fin.eventually_all.2 fun f m => let ⟨D, k⟩ := mem_iUnion.1 (sub m); (eventually_ge_atTop D).mono fun _ l => And.intro (M.sec.mono l k.1) k.2).exists
  exact ⟨D, Z, fin, (k · · |>.1), (k · · |>.2), l⟩

theorem exists_row (p : 0 < s) (v : V ≤ M.Γ t) (l : M.G V (M.ideal g) < r) : ∃ (D : ℝ) (Z : Set R), Z.Finite ∧ Z ⊆ M.sec D ∧ Z ⊆ M.span g ∧ M.G V (M.mul Z s) < r := by
  simpa only [bot_sup_eq] using h.exists_row' (W := ⊥) (g := g) (r := r) p v (by rwa [bot_sup_eq])

theorem len_sub_le {r : ℝ} (m : f ∈ M.sec E) (p : 0 < t) (q : 0 < s) (l : M.G (M.mul {f} t) (M.ideal g) < .ofReal r) :
    M.len t - r ≤ M.size {z | z ∈ M.sec t ∧ f * z ∈ M.span g} s :=
  let ⟨_, _, fin, z, sub, l⟩ := h.exists_row one_pos (M.mul_le (singleton_subset_iff.2 m) t) l
  (h.flat m fin z p q l).trans (M.size_mono (fun _ => And.left) fun _ => And.imp_right (span_le.2 sub ·))

theorem cancel (m : f ∈ M.sec E) (den : M.IsDen f) (c : ∀ z ∈ g, Commute f z) (p : 0 < t) : M.G (M.Γ t) (M.ideal g) ≤ M.G (M.mul {f} t) (M.ideal g) := by
  obtain ⟨τ, poly, inv⟩ := den
  obtain ⟨u, rfl⟩ := IsUnit.of_mul_eq_one_right _ inv
  obtain rfl := Units.eq_inv_of_mul_eq_one_right inv
  refine le_of_forall_gt_imp_ge_of_dense fun _ l => ?_
  obtain ⟨r, -, l, k⟩ := ENNReal.lt_iff_exists_real_btwn.1 l
  refine le_trans (ge_of_tendsto (x := 𝓝[>] 0) (f := fun s => ENNReal.ofReal (M.len (t + s) - (M.len t - r)))
    (ENNReal.tendsto_ofReal ((Continuous.tendsto' (by fun_prop) 0 r (by simp)).mono_left nhdsWithin_le_nhds)) (eventually_mem_nhdsWithin.mono fun s q => ?_)) k.le
  grw [h.len_sub_le m p q l, ← M.colength_eq (Z := {z | z ∈ M.sec t ∧ ↑u * z ∈ M.span g}) (fun _ => And.left) (add_pos p q)]
  refine M.G.mono (M.Γ_mono (le_add_of_nonneg_right (le_of_lt q))) (M.le_ideal (fun _ => And.left) fun z k => ?_)
  simpa using M.map_span (g' := g) (.mulLeft ↑u⁻¹) (fun f i x j => by
    simpa [← mul_assoc, (c f i).units_inv_left.eq] using M.mul_mem (M.mul_mem (subset_span i) poly) j) k.2

theorem flow_le {r : ℝ} (ne : k ≠ 0) (z : Z ⊆ M.sec D) (p : 0 < t) (l : M.G (M.mul Z (k * t)) (M.ideal g) < .ofReal r) :
    M.G (M.mul (M.root k '' Z) t) (M.ideal (M.root k '' g)) ≤ .ofReal (r / k ^ M.d) := by
  obtain ⟨E, Y, -, y, sub, l⟩ := h.exists_row (s := k * t) (by positivity) (M.mul_le z _) l
  replace z := z.trans (M.sec.mono (le_max_left D E))
  replace y := y.trans (M.sec.mono (le_max_right D E))
  have root {Z : Set R} (z : Z ⊆ M.sec (max D E)) := (M.sec.image (t := max D E / k) ne).2 (z.trans (M.sec.mono (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 ne)).ge))
  refine (M.G.anti_right (M.le_ideal (t := t) (root y) (M.hom_span (M.root k).toRingHom (fun _ => (M.root_poly ne).2) sub))).trans ?_
  rw [M.gap_eq z y, h.scale _ ne y, h.scale _ ne (union_subset z y), ← mul_sub, image_union] at l
  rw [M.gap_eq (root z) (root y)]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' (by positivity)).2 (ENNReal.ofReal_lt_ofReal_iff'.1 l).1.le)

end Rules

end Room

end FormsAsCovers.Summit.Diagonal.Layers
