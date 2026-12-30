import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension IsUltrametricDist
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
section
variable {p : ℕ} [Fact p.Prime]
theorem norm_pow_sub_one_lt_one₃ {o : PadicAlgCl p} (h : ‖o - 1‖ < 1) (n : ℕ) : ‖o ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show o ^ (n + 1) - 1 = (o ^ n - 1) * (o - 1) + ((o ^ n - 1) + (o - 1)) by ring]
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ ((norm_add_le_max _ _).trans_lt (max_lt ih h)))
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ih h.le
theorem norm_eq_one_and_norm_sub_one_lt_of_pow_eq_one {η : PadicAlgCl p} (h : η ^ p = 1) : ‖η‖ = 1 ∧ ‖η - 1‖ < 1 := by
  have hp : p.Prime := Fact.out
  have n : ‖η‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 (by rw [← norm_pow, h, norm_one])
  refine ⟨n, ?_⟩
  let R := (NormedField.valuation (K := PadicAlgCl p)).integer
  have m : η ∈ R := show ‖η‖₊ ≤ 1 from n.le
  obtain ⟨s, e⟩ := exists_add_pow_prime_eq hp (⟨η, m⟩ - 1 : R) 1
  have e' := congrArg Subtype.val e
  have s1 : ‖(((⟨η, m⟩ - 1) * s : R) : PadicAlgCl p)‖ ≤ 1 := (fun x : R => show ‖x.1‖ ≤ 1 from show ‖x.1‖₊ ≤ 1 from x.2) _
  push_cast at e' s1
  have q : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
  have : (η - 1) ^ p = -(p * ((η - 1) * s)) := by rw [sub_add_cancel, h, one_pow] at e'; linear_combination -e'
  refine (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.ne_zero).1 ?_
  rw [← norm_pow, this, norm_neg, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) q s1
theorem norm_crossRatio_add_one_lt_one {η o : PadicAlgCl p} (h : η ^ p = 1) (e : η ≠ 1) (l : 1 ≤ ‖o - 1‖) : o ≠ η * η ∧ ‖xr 1 (η * η) η o - (-1 : ℤ)‖ < 1 := by
  obtain ⟨n, m⟩ := norm_eq_one_and_norm_sub_one_lt_of_pow_eq_one h
  have a : ‖η * η - 1‖ < 1 := sq η ▸ norm_pow_sub_one_lt_one₃ m 2
  have b : ‖o - η * η‖ = ‖o - 1‖ := by
    rw [show o - η * η = (o - 1) + -(η * η - 1) by ring, norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact (a.trans_le l).ne'), norm_neg, max_eq_left (a.le.trans l)]
  have c : o - η * η ≠ 0 := norm_pos_iff.1 (by linarith)
  have d : ‖o + η‖ ≤ ‖o - 1‖ := by
    rw [show o + η = (o - 1) + (1 + η) by ring]
    exact (norm_add_le_max _ _).trans (max_le le_rfl ((norm_add_le_max _ _).trans (by simpa [n] using l)))
  refine ⟨sub_ne_zero.1 c, ?_⟩
  have := sub_ne_zero.2 e
  have c' : o - η ^ 2 ≠ 0 := sq η ▸ c
  rw [show xr 1 (η * η) η o - (-1 : ℤ) = -((η - 1) * ((o + η) / (o - η * η))) by rw [xr]; push_cast; field_simp; ring, norm_neg, norm_mul, norm_div, b]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) m (div_le_one_of_le₀ d (norm_nonneg _))
end
theorem crossRatio_eq_crossRatio_crossRatio {k : Type} [Field k] {a b c s t v w : k} (h : a - b ≠ 0) (i : c - a ≠ 0) (j : c - b ≠ 0) (hs : s - b ≠ 0) (ht : t - b ≠ 0) (hv : v - b ≠ 0) (hw : w - b ≠ 0)
    (x : w - t ≠ 0) (y : v - s ≠ 0) : xr s t v w = xr (xr a b c s) (xr a b c t) (xr a b c v) (xr a b c w) := by
  have e : ∀ {s t}, s - b ≠ 0 → t - b ≠ 0 → xr a b c s - xr a b c t = (c - b) * (a - b) * (s - t) / ((c - a) * (s - b) * (t - b)) := fun h k => by
    simp only [xr]; field_simp; ring
  rw [xr.eq_1 (xr a b c s), e hw hs, e hv ht, e hw ht, e hv hs, xr]
  field_simp
theorem mem_subfield_of_crossRatio_mem {k : Type} [Field k] {η o : k} (z : η ≠ 0) (e : η ≠ 1) (f : η * η ≠ 1) (h : o ≠ η * η) (L : Subfield k) (m : η ∈ L) (n : xr 1 (η * η) η o ∈ L) : o ∈ L := by
  have a := sub_ne_zero.2 e
  have b : o - η ^ 2 ≠ 0 := sq η ▸ sub_ne_zero.2 h
  have c : 1 - η ^ 2 ≠ 0 := sq η ▸ sub_ne_zero.2 f.symm
  have d : xr 1 (η * η) η o + η = η * (1 - η * η) / (o - η * η) := by rw [xr]; field_simp; ring
  rw [show o = η * η + η * (1 - η * η) / (xr 1 (η * η) η o + η) by rw [d]; field_simp; ring]
  exact add_mem (mul_mem m m) (div_mem (mul_mem m (sub_mem (one_mem _) (mul_mem m m))) (add_mem n m))
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
  {X : Mx (cy p K Ω) 0 r P E} {κ : E →* CuspidalAut X.S} {ι : Ω →+* PadicAlgCl p} {u : Subgroup P → Cusp₂ X.S → PadicAlgCl p} {ζ : ℕ → PadicAlgCl p}
  (tr : RootsInFinitelyGeneratedField) (H : AllLayersGenusZero X.S) (A : At u ζ) (G : Gd X κ ι u) (p2 : p ≠ 2) {O : Subgroup P} {a b c d : Cusp₂ X.S} (l : IsLayer₂ X.S O) (s : ThreeDistinctCuspClasses O a b c) (t : ThreeDistinctCuspClasses O a b d)
include tr H A G p2 l s t
theorem crossRatio_mem_range_of_near_neg_one (n : ‖cr u O a b c d - (-1 : ℤ)‖ < 1) : cr u O a b c d ∈ Set.range ι := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, h⟩ := G O a b c d (-1) l s t n fun x => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (Int.natCast_dvd_natCast.1 x))
  have m : ∀ N, CuspidalAut.mp (κ 1) N = N := fun N => by rw [map_one]; exact Subgroup.map_id N
  have q : ∀ N, CuspidalAut.PreservesLayerAndCuspClasses (κ 1) N := fun N => ⟨m N, fun x => by rw [map_one]; exact .rfl⟩
  obtain ⟨T, -, v, -⟩ := (H _ (l.step k s.1)).1.2
  refine tr p Ω _ ι (cr u (sb O a b k) a b c '' T) _ (fun n => cr u (sb O a b n) a b c d) hp.one_lt (T.finite_toSet.image _) fun n => ⟨A.root O a b c d n l s t, fun g f => ?_⟩
  have := h 1 g (fun y => by rw [map_one, f _ (.inr ⟨y, rfl⟩)]; rfl) (by rw [map_one, map_one]) (q _) (q _) (fun x => by
    obtain ⟨y, ⟨i, j⟩, -⟩ := v x
    exact f _ (.inl ⟨y, i, by simp only [cr, (A.sep _ x y (l.step k s.1)).2 j]⟩)) n
  rw [Tr, m, map_one] at this
  exact this.symm
theorem crossRatio_mem_range_of_one_le_norm_sub_one (n : 1 ≤ ‖cr u O a b c d - 1‖) : cr u O a b c d ∈ Set.range ι := by
  have hp : p.Prime := Fact.out
  have k := (H O l).2.1
  have l' := l.step 1 s.1
  have ym := k.gm a
  have y1 : ps O a b (gn O a) = 1 := by simp [(k.ps a b).2.2, dv, s.1, SameCuspClass.rfl]
  generalize gn O a = y at ym y1
  have s1 : ThreeDistinctCuspClasses O a b (y • c) := s.cl ⟨y, ym, rfl⟩
  have s2 : ThreeDistinctCuspClasses O a b (y • y • c) := s1.cl ⟨y, ym, rfl⟩
  have z := fun {x y} (h : ¬ SameCuspClass O x y) => sub_ne_zero.2 (mt (A.sep _ x y l').1 (mt (.mono (coveringSubgroup_le 1)) h))
  have e0 : cr u (sb O a b 1) a b c c = 1 := (div_eq_one_iff_eq (mul_ne_zero (z s.2.2) (z s.2.1))).2 (mul_comm _ _)
  have e1 := A.deck O a b c c 1 l s s y ym
  have e2 := A.deck O a b c _ 1 l s s1 y ym
  have hη : (ζ 1 ^ (ps O a b y).appr 1) ^ p = 1 := by rw [← pow_mul, mul_comm, pow_mul, show ζ 1 ^ p = 1 by simpa using (A.prim 1).pow_eq_one, one_pow]
  have h1 : ζ 1 ^ (ps O a b y).appr 1 ≠ 1 := fun x => by
    have i := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 (ps O a b y))
    have j := (Nat.cast_dvd_cast (α := ℤ_[p]) ((A.prim 1).dvd_of_pow_eq_one _ x))
    rw [Nat.cast_pow] at j
    have := dvd_add i j
    rw [sub_add_cancel, y1, pow_one] at this
    exact PadicInt.prime_p.not_dvd_one this
  rw [e0, mul_one] at e1
  rw [e1] at e2
  generalize ζ 1 ^ (ps O a b y).appr 1 = η at hη h1 e1 e2
  have h0 : η ≠ 0 := fun x => by simp [x, hp.ne_zero] at hη
  have h2 : η * η ≠ 1 := fun x => by
    obtain ⟨j, rfl⟩ := hp.odd_of_ne_two p2
    rw [pow_succ, pow_mul, sq, x, one_pow, one_mul] at hη
    exact h1 hη
  have r := A.root O a b c d 1 l s t
  have n' : 1 ≤ ‖cr u (sb O a b 1) a b c d - 1‖ := not_lt.1 fun x => n.not_gt (r ▸ norm_pow_sub_one_lt_one₃ x _)
  obtain ⟨o2, nr⟩ := norm_crossRatio_add_one_lt_one hη h1 n'
  have w : ∀ {x y}, cr u (sb O a b 1) a b c x ≠ cr u (sb O a b 1) a b c y → ¬ SameCuspClass (sb O a b 1) x y := fun f g => f (by simp only [cr, (A.sep _ _ _ l').2 g])
  have t1 : ThreeDistinctCuspClasses (sb O a b 1) c (y • y • c) (y • c) := ⟨w (by rw [e0, e2]; exact h2.symm), w (by rwa [e0, e1]), w (by rw [e1, e2]; simpa [h0] using h1)⟩
  have t2 : ThreeDistinctCuspClasses (sb O a b 1) c (y • y • c) d := ⟨t1.1, w (by rw [e0]; exact sub_ne_zero.1 (norm_pos_iff.1 (by linarith))), w (by rwa [e2])⟩
  have x : cr u (sb O a b 1) c (y • y • c) (y • c) d = xr 1 (η * η) η (cr u (sb O a b 1) a b c d) := by
    rw [← e2, ← e1, ← e0]
    exact crossRatio_eq_crossRatio_crossRatio (z s.1) (z s.2.1) (z s.2.2) (z s.2.2) (z s2.2.2) (z s1.2.2) (z t.2.2) (sub_ne_zero.2 (mt (A.sep _ _ _ l').1 t2.2.2)) (sub_ne_zero.2 (mt (A.sep _ _ _ l').1 t1.2.1))
  have g := crossRatio_mem_range_of_near_neg_one tr H A G p2 l' t1 t2 (x ▸ nr)
  have m : η ∈ ι.range := (IsAlgClosed.splits (Polynomial.X ^ p - Polynomial.C (1 : Ω))).mem_range_of_isRoot (Polynomial.X_pow_sub_C_ne_zero hp.pos _) (by simp [hη])
  rw [← r]
  exact pow_mem (mem_subfield_of_crossRatio_mem h0 h1 h2 o2 ι.fieldRange m (x ▸ g)) _
end
theorem cuspCoordinatesDescent_of (ly : LayersGenusZero) (tr : RootsInFinitelyGeneratedField) : CuspCoordinatesDescent := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ _ A G O a b c d l
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  by_cases h0 : cr u O a b c d = 0
  · exact ⟨0, by rw [h0, map_zero]⟩
  by_cases h1 : cr u O a b c d = 1
  · exact ⟨1, by rw [h1, map_one]⟩
  have z := h0
  simp only [cr, xr, div_eq_zero_iff, mul_eq_zero, not_or] at z
  obtain ⟨⟨da, cb⟩, db, ca⟩ := z
  have w : ∀ {x y}, ¬ u O x - u O y = 0 → ¬ SameCuspClass O x y := fun f g => f (sub_eq_zero.2 ((A.sep _ _ _ l).2 g))
  have e : cr u O a b c d = 1 - cr u O c b a d := by
    have : u O a - u O c ≠ 0 := sub_ne_zero.2 (Ne.symm (sub_ne_zero.1 ca))
    simp only [cr, xr]; field_simp; ring
  have z : cr u O c b a d ≠ 0 := fun x => h1 (by rw [e, x, sub_zero])
  simp only [cr, xr, Ne, div_eq_zero_iff, mul_eq_zero, not_or] at z
  obtain ⟨⟨dc, ab⟩, -, ac⟩ := z
  by_cases f : 1 ≤ ‖cr u O a b c d - 1‖
  · exact crossRatio_mem_range_of_one_le_norm_sub_one tr (ly p n P X.S) A G p2 l ⟨w ab, w ca, w cb⟩ ⟨w ab, w da, w db⟩ f
  rw [e]
  refine sub_mem (one_mem ι.fieldRange) (crossRatio_mem_range_of_one_le_norm_sub_one tr (ly p n P X.S) A G p2 l ⟨w cb, w ac, w ab⟩ ⟨w cb, w dc, w db⟩ (not_lt.1 fun x => ?_))
  have := (norm_add_le_max _ _).trans_lt (max_lt (not_le.1 f) x)
  rw [e, show 1 - cr u O c b a d - 1 + (cr u O c b a d - 1) = -1 by ring, norm_neg, norm_one] at this
  exact this.false
end ProPGrothendieck.AbsoluteGenusZero
