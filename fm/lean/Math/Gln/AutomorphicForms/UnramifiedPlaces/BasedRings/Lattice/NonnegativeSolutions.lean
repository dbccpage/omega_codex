import Gln.AutomorphicForms.UnramifiedPlaces.BasedRings.BasisCoefficients
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace UnramifiedPlaces.BasedRingRigidity
open ChamberAlternants N.BasedRingsWithPoints.PointedBasedRing
variable {n : ℕ}
namespace L
def IsHarmonicAt (g : WeightLattice n → ℝ) (a : WeightLattice n) : Prop := ∑ i, g (a + e1 i) = n * g a ∧ ∑ i, g (a - e1 i) = n * g a
theorem IsHarmonicAt.le {g : WeightLattice n → ℝ} (p : 0 ≤ g) {a} (h : IsHarmonicAt g a) (i) : g (a + e1 i) ≤ n * g a ∧ g (a - e1 i) ≤ n * g a :=
  ⟨h.1 ▸ Finset.single_le_sum (f := fun i => g (a + e1 i)) (fun _ _ => p _) (Finset.mem_univ i), h.2 ▸ Finset.single_le_sum (f := fun i => g (a - e1 i)) (fun _ _ => p _) (Finset.mem_univ i)⟩
theorem liouville_eq_one_of_nonneg {g : WeightLattice n → ℝ} (p : 0 ≤ g) (z : g 0 = 1) (h : ∀ a, IsHarmonicAt g a) : g = 1 := by
  let K : Set (WeightLattice n → ℝ) := {g | 0 ≤ g ∧ g 0 = 1 ∧ ∀ a, IsHarmonicAt g a}
  have bd : ∀ a, ∃ C, ∀ g ∈ K, g a ≤ C := xn_ind ⟨1, fun g m => m.2.1.le⟩ fun a i ⟨C, q⟩ =>
    ⟨⟨n * C, fun g m => ((m.2.2 a).le m.1 i).1.trans (by gcongr; exact q g m)⟩, n * C, fun g m => ((m.2.2 a).le m.1 i).2.trans (by gcongr; exact q g m)⟩
  choose C bd using bd
  have cp : IsCompact K := (isCompact_Icc (a := 0) (b := C)).of_isClosed_subset (isClosed_Ici.inter ((isClosed_eq (continuous_apply 0) continuous_const).inter (by
    show IsClosed {g : WeightLattice n → ℝ | ∀ a, IsHarmonicAt g a}; rw [Set.ofPred_forall]; exact isClosed_iInter fun a => (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))))) fun g m => ⟨m.1, fun a => bd a g m⟩
  have lin : ∀ (g g' : WeightLattice n → ℝ) (s t : ℝ) c, (∀ a, IsHarmonicAt g a) → (∀ a, IsHarmonicAt g' a) → ∀ a, IsHarmonicAt (fun a => s * g a + t * g' (a + c)) a := fun g g' s t c x y a => by
    simp only [IsHarmonicAt, Finset.sum_add_distrib, ← Finset.mul_sum, add_right_comm a _ c, sub_add_eq_add_sub a _ c, (x a).1, (x a).2, (y _).1, (y _).2]; constructor <;> ring
  have cv : Convex ℝ K := fun g x g' y s t a b e => ⟨add_nonneg (smul_nonneg a x.1) (smul_nonneg b y.1), by simp [x.2.1, y.2.1, e], by simpa [Pi.add_def, Pi.smul_def] using lin g g' s t 0 x.2.2 y.2.2⟩
  have ex : K.extremePoints ℝ ⊆ {1} := fun g m => by
    obtain ⟨⟨p, z, h⟩, m⟩ := mem_extremePoints.1 m
    have ch : ∀ i a, g (a + e1 i) = g (e1 i) * g a := fun i a => by
      have n0 : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
      have u : g (e1 i) ≤ n := by simpa [z] using ((h 0).le p i).1
      have := congrFun (m (fun a => (1 - g (e1 i) / n) * g a + (n : ℝ)⁻¹ * g (a + e1 i)) ⟨fun a => add_nonneg (mul_nonneg (sub_nonneg.2 ((div_le_one n0).2 u)) (p a)) (mul_nonneg (by positivity) (p _)), by simp [z]; ring, lin _ _ _ _ _ h h⟩
        (fun a => (1 + g (e1 i) / n) * g a + -(n : ℝ)⁻¹ * g (a + e1 i)) ⟨fun a => by
          have := (inv_mul_le_iff₀ n0).2 ((h a).le p i).1; have := mul_nonneg (div_nonneg (p (e1 i)) n0.le) (p a); simp only [Pi.zero_apply]; linarith, by simp [z]; ring, lin _ _ _ _ _ h h⟩
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext; simp; ring⟩).1 a
      field_simp at this; linarith
    have iv : ∀ i, g (e1 i) * g (0 - e1 i) = 1 := fun i => by rw [← ch]; simpa
    have sq : ∀ i, g (0 + e1 i) + g (0 - e1 i) - 2 = (g (e1 i) - 1) ^ 2 * g (0 - e1 i) := fun i => by rw [zero_add]; linear_combination (2 - g (e1 i)) * iv i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg (g (e1 i) - 1)) (p (0 - e1 i))).1 (show ∑ i, _ = 0 by
      simp only [← sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, (h 0).1, (h 0).2, z]; simp; ring)
    have o : ∀ i, g (e1 i) = 1 := fun i => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 (this i (Finset.mem_univ i))).resolve_right (right_ne_zero_of_mul_eq_one (iv i))))
    exact funext (xn_ind z fun a i q => ⟨by rw [ch, o, q]; simp, by have := ch i (a - e1 i); rw [o, sub_add_cancel, one_mul] at this; exact this.symm.trans q⟩)
  have := closure_mono (convexHull_mono (𝕜 := ℝ) ex)
  rw [closure_convexHull_extremePoints cp cv, convexHull_singleton, closure_singleton] at this
  exact this ⟨p, z, h⟩
variable (hd : BasedRingDeepChamberStatement) {D : WeightLattice n → ℝ} (p : ∀ a, 0 < D a) (h : ∀ᶠ a in deep n, IsHarmonicAt D a)
include hd p h
theorem rat_bd (ν) : ∃ C, ∀ᶠ a in deep n, D (a + ν) ≤ C * D a := xn_ind (p := fun ν => ∃ C, ∀ᶠ a in deep n, D (a + ν) ≤ C * D a) ⟨1, by simp⟩ (fun ν i ⟨C, q⟩ =>
  ⟨⟨n * C, (q.and (hd.sh h ν)).mono fun a x => by rw [← add_assoc, mul_assoc]; exact (x.2.le (fun a => (p a).le) i).1.trans (by gcongr; exact x.1)⟩,
    n * C, (q.and (hd.sh h ν)).mono fun a x => by rw [← add_sub_assoc, mul_assoc]; exact (x.2.le (fun a => (p a).le) i).2.trans (by gcongr; exact x.1)⟩) ν
theorem rat (ν) : Tendsto (fun a => D (a + ν) / D a) (deep n) (𝓝 1) := (tendsto_iff_ultrafilter _ _ _).2 fun U u => by
  have : ∀ ν, ∃ x, 0 ≤ x ∧ Tendsto (fun a => D (a + ν) / D a) U (𝓝 x) := fun ν =>
    let ⟨C, q⟩ := rat_bd hd p h ν
    let ⟨x, m, l⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).ultrafilter_le_nhds (U.map fun a => D (a + ν) / D a) (le_principal_iff.2 (mem_map.2 (u (q.mono fun a x => ⟨(div_pos (p _) (p _)).le, (div_le_iff₀ (p a)).2 x⟩))))
    ⟨x, m.1, l⟩
  choose g g0 t using this
  have e := liouville_eq_one_of_nonneg g0 (tendsto_nhds_unique (t 0) (by simp [fun a => (p a).ne'])) fun c =>
    ⟨tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => t _) (((t c).const_mul (n : ℝ)).congr' (((hd.sh h c).filter_mono u).mono fun a x => by simp only [← add_assoc, ← Finset.sum_div, x.1, mul_div_assoc])),
     tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => t _) (((t c).const_mul (n : ℝ)).congr' (((hd.sh h c).filter_mono u).mono fun a x => by simp only [← add_sub_assoc, ← Finset.sum_div, x.2, mul_div_assoc]))⟩
  simpa [e] using t ν
omit hd p h
theorem deep_succ {q : WeightLattice (n + 1) → Prop} : (∀ᶠ l in deep (n + 1), q l) ↔ ∀ᶠ a in deep n, ∀ᶠ m in atTop, q (Fin.cons m a) := eventually_map.trans eventually_curry_iff
theorem cons_s (m : ℤ) (a : WeightLattice n) (i) : (Fin.cons m (a + e1 i) : WeightLattice (n + 1)) = Fin.cons m a + e1 i.succ := by ext j; refine j.cases ?_ (fun j => ?_) <;> simp [e1, Pi.single_apply]
theorem cons_z (m : ℤ) (a : WeightLattice n) : (Fin.cons (m + 1) a : WeightLattice (n + 1)) = Fin.cons m a + e1 0 := by ext j; refine j.cases ?_ (fun j => ?_) <;> simp [e1]
theorem hm {B : Br} {Φ : B.A →+* WeightLaurentPolynomials n} {io} (g : B.IsGenericMap₂ Φ) (h : B.IsBasisLatticeIndexing Φ io) : ∀ᶠ a in deep n, IsHarmonicAt (fun a => (B.d (B.b (io a)) : ℝ)) a := h.mono fun a x => by
  have u := congrArg B.d x.2.2.1; have v := congrArg B.d x.2.2.2
  rw [map_mul, map_sum] at u v; rw [B.ds] at v; rw [g.dx] at u v
  simp only [IsHarmonicAt]; exact ⟨by exact_mod_cast u.symm, by exact_mod_cast v.symm⟩
theorem _root_.UnramifiedPlaces.BasedRingRigidity.sub (hd : BasedRingDeepChamberStatement) : BasedRingSubStatement := fun n B Φ io g h => by
  set D := fun a => (B.d (B.b (io a)) : ℝ)
  have p : ∀ a, 0 < D a := fun a => Int.cast_pos.2 (B.dp _)
  have k : ∀ {u : ℕ → ℝ} {C c c' : ℝ}, 0 < c → c < c' → (∀ᶠ m in atTop, u m ≤ C * c ^ m) → ∀ᶠ m in atTop, u m ≤ c' ^ m := fun {u C c c'} x y z =>
    (z.and ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div x).2 y)).eventually_ge_atTop C)).mono fun m e => e.1.trans ((le_div_iff₀ (pow_pos x m)).1 (div_pow c' c m ▸ e.2))
  let f : WeightLattice n → Set ℝ := fun a => {c | 0 < c ∧ ∀ c' > c, ∀ᶠ m : ℕ in atTop, D (Fin.cons m a) ≤ c' ^ m}
  have l : ∀ {a a'}, (∀ᶠ m : ℤ in atTop, D (Fin.cons m a) ≤ (n + 1 : ℕ) * D (Fin.cons m a')) → f a' ⊆ f a := fun e c x => ⟨x.1, fun c' y => let ⟨t, u, v⟩ := exists_between y
    k (x.1.trans u) v (((tendsto_natCast_atTop_atTop.eventually e).and (x.2 t u)).mono fun m e => e.1.trans (by gcongr; exact e.2))⟩
  have hh := deep_succ.1 (hm g h)
  obtain ⟨t, e⟩ := (hd n).2.2.2 f (eventually_all.2 fun i => (hh.and (hd.sh hh (e1 i))).mono fun a x => (l (x.2.mono fun m y => by
    simpa only [cons_s, add_sub_cancel_right] using (y.le (fun a => (p a).le) i.succ).2)).antisymm (l (x.1.mono fun m y => cons_s m a i ▸ (y.le (fun a => (p a).le) i.succ).1)))
  have := (hd n).1
  refine e.mono fun a x c' y => ?_
  obtain ⟨c, u, v⟩ := exists_between y
  obtain ⟨a', x', z⟩ := (e.and (deep_succ.1 ((rat hd p (hm g h) (e1 0)).eventually_le_const u))).exists
  obtain ⟨M, z⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually z)
  have c0 := one_pos.trans u
  refine (show c ∈ f a from (x'.trans x.symm).le ⟨c0, fun c' y => k (C := D (Fin.cons M a') / c ^ M) c0 y (eventually_atTop.2 ⟨M, fun m o => ?_⟩)⟩).2 c' v
  induction m, o using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_pos c0 M).ne']
  | succ m o q => rw [Nat.cast_succ, cons_z, pow_succ, ← mul_assoc, mul_comm]; exact ((div_le_iff₀ (p _)).1 (z m o)).trans (by gcongr)
end L
end UnramifiedPlaces.BasedRingRigidity
