import Gln.GaussianModel.AllRanks.CuspForms.Whittaker.BlockSubgroups
import Gln.GaussianModel.AllRanks.CuspForms.DeterminantCentre
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.LatticeGradedPieces
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Poisson.RapidDecay

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Cusp.Bessel
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open mixedEmbedding (mixedSpace)
open scoped Pointwise Classical
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {S : Finset (Place E)}

theorem exists_matrix (y : GL (Fin n) (mixedSpace E)) {k : ∀ p : Place E, _} (m : ∀ p, k p ∈ maximalCompact n p) :
    ∃ g : GA n E, compArch g = y ∧ ∀ p, comp p g = k p := by
  have (y : GL (Fin n) (mixedSpace E)) {k : ∀ p : Place E, _} (m : ∀ p, k p ∈ maximalCompact n p) :
      ∃ X : Matrix _ _ (Adele E), arch.mapMatrix X = y.1 ∧ ∀ p, (ev p).mapMatrix X = (k p).1 :=
    ⟨of fun i j => withArch (y i j) (0, ⟨fun p => k p i j, .of_forall fun p => (Bounded.mem_maximalCompact.1 (m p) i j).1⟩),
      Matrix.ext fun _ _ => arch_withArch .., fun _ => rfl⟩
  obtain ⟨X, a, b⟩ := this y m
  obtain ⟨Y, c, d⟩ := this y⁻¹ fun p => inv_mem (m p)
  have e : X * Y = 1 := Matrix.ext fun i j => Adele.ext congr($(show arch.mapMatrix (X * Y) = arch.mapMatrix 1 by rw [map_mul, a, c, map_one, y.mul_inv]) i j)
    fun p => congr($(show (ev p).mapMatrix (X * Y) = (ev p).mapMatrix 1 by rw [map_mul, b, d, map_one, Units.mul_inv]) i j)
  exact ⟨⟨X, Y, e, mul_eq_one_comm.1 e⟩, Units.ext a, fun p => Units.ext (b p)⟩

theorem isCompact_units {M : Type} [Monoid M] [TopologicalSpace M] [T1Space M] [ContinuousMul M] {Z : Set M} (c : IsCompact Z) :
    IsCompact {u : Mˣ | u.1 ∈ Z ∧ u⁻¹.1 ∈ Z} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.2 c))

theorem real_iwasawa {𝕜 : Type} [RCLike 𝕜] (x : Matrix (Fin n) (Fin n) 𝕜) : ∃ k : unitaryGroup (Fin n) 𝕜, (x * k.1).BlockTriangular id := by
  have h : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by simp
  let f (i : Fin n) := WithLp.toLp 2 (star (x i.rev))
  refine ⟨⟨_, (EuclideanSpace.basisFun _ 𝕜).toMatrix_orthonormalBasis_mem_unitary
    ((InnerProductSpace.gramSchmidtOrthonormalBasis h f).reindex Fin.revPerm)⟩, fun i j l => ?_⟩
  simpa [mul_apply, Module.Basis.toMatrix_apply, PiLp.inner_apply, f, mul_comm] using
    inner_eq_zero_symm.1 (InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular h f (Fin.rev_lt_rev.2 l))

variable (n E) in
def rotation : ({w : InfinitePlace E // w.IsReal} → unitaryGroup (Fin n) ℝ) × ({w : InfinitePlace E // w.IsComplex} → unitaryGroup (Fin n) ℂ) →*
    Matrix (Fin n) (Fin n) (mixedSpace E) where
  toFun k := of fun i j => (fun w => (k.1 w).1 i j, fun w => (k.2 w).1 i j)
  map_one' := by ext i j w <;> rcases eq_or_ne i j with rfl | e <;> simp [*]
  map_mul' _ _ := by ext i j w <;> simp [mul_apply, Prod.fst_sum, Prod.snd_sum]

theorem norm_rotation (k i j) : ‖rotation n E k i j‖ ≤ 1 :=
  max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => entry_norm_bound_of_unitary (k.1 w).2 i j)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => entry_norm_bound_of_unitary (k.2 w).2 i j)

theorem exists_rotation (x : Matrix (Fin n) (Fin n) (mixedSpace E)) : ∃ k, (x * rotation n E k).BlockTriangular id := by
  choose a p using fun w => real_iwasawa (x.map fun y : mixedSpace E => y.1 w)
  choose b q using fun w => real_iwasawa (x.map fun y : mixedSpace E => y.2 w)
  refine ⟨(a, b), fun i j l => ?_⟩
  ext w
  · simpa [mul_apply, Prod.fst_sum, rotation] using p w l
  · simpa [mul_apply, Prod.snd_sum, rotation] using q w l

theorem exists_triangular (g : GA n E) : ∃ c : GA n E, (∀ i j, c i j ∈ cube E 1 ∧ c⁻¹ i j ∈ cube E 1) ∧ (g * c).1.BlockTriangular id := by
  have (p : Place E) : ∃ k ∈ maximalCompact n p, (comp p g * k).1.BlockTriangular id := by
    obtain ⟨μ, y, e⟩ := Whittaker.exists_iwasawa (comp p g • .std _ _ n : LatAt n p)
    rw [RamanujanBound.Lat.diag, ← mul_smul, ← inv_smul_eq_iff, ← mul_smul] at e
    refine ⟨_, RamanujanBound.Lat.smul_std_eq.1 e, ?_⟩
    rw [mul_inv_cancel_left]
    exact (triangular_upper y).mul (blockTriangular_diagonal _)
  choose k m t using this
  obtain ⟨o, z⟩ := exists_rotation (compArch g).1
  obtain ⟨c, a, b⟩ := exists_matrix ((rotation n E).toHomUnits o) m
  have unit := mem_unitsOff_empty.1 (mem_unitsOff.2 fun p _ => (b p).symm ▸ m p)
  have small (o) (c : GA n E) (a : compArch c = (rotation n E).toHomUnits o) (i j) : ‖arch (c i j)‖ ≤ 1 := by
    rw [← compArch_apply, a]; exact norm_rotation o i j
  refine ⟨c, fun i j => ⟨⟨small o c a i j, (unit i j).1⟩, small o⁻¹ c⁻¹ (by simp only [map_inv, a]) i j, (unit i j).2⟩,
    fun i j l => Adele.ext ?_ fun p => ?_⟩
  · rw [← compArch_apply, map_mul, a, map_zero]; exact z l
  · rw [← RamanujanBound.Cusp.comp_apply, map_mul, b, t p l, map_zero]

theorem diagGL_upper_apply {R : Type} [CommRing R] (a : Fin n → Rˣ) (y : Above n → R) (i j : Fin n) :
    (diagGL a * upper y) i j = a i * upper y i j := diagonal_mul ..

theorem exists_diagGL {R : Type} [CommRing R] {b : GL (Fin n) R} (t : b.1.BlockTriangular id) : ∃ a y, diagGL a * upper y = b := by
  choose a e using IsUnit.prod_univ_iff.1 (det_of_isUpperTriangular t ▸ isUnits_det_units b)
  have (i j : Fin n) : (diagGL a⁻¹ * b) i j = (a i)⁻¹ * b i j := diagonal_mul ..
  refine ⟨a, entries (diagGL a⁻¹ * b).1, ?_⟩
  rw [upper_entries (fun i j l => by rw [this, t l, mul_zero]) fun i => by rw [this, ← e, Units.inv_mul], map_inv, mul_inv_cancel_left]

theorem diagGL_mul_upper {R : Type} [CommRing R] (a : Fin n → Rˣ) (y) : ∃ z, diagGL a * upper y = upper z * diagGL a := by
  refine ⟨fun p => a p.1.1 * y p * (a p.1.2)⁻¹, ?_⟩
  ext i j
  simp only [Units.val_mul, coe_diagGL, diagonal_mul, mul_diagonal, upper_apply]
  split_ifs <;> simp [*]

def shell (m : InfinitePlace E ⊕ S → ℤ) : Idele E := (∏ w, atInf w (inf w (dilate E (m (.inl w))))) * ∏ p : S, (primeIdele p.1)⁻¹ ^ m (.inr p)

theorem norm_arch_le {x : Idele E} {r : ℝ} : ‖arch x.1‖ ≤ r ↔ ∀ w, ‖(inf w x).1‖ ≤ r := by
  simp only [norm_le_iff_normAtPlace, normAtPlace_arch]; rfl

theorem norm_inf_dilate (w) (t : ℝ) : ‖(inf w (dilate E t)).1‖ = t.exp := by
  refine (normAtPlace_arch w (dilate E t).1).symm.trans ?_
  rw [arch_dilate, Algebra.algebraMap_eq_smul_one, mixedEmbedding.normAtPlace_smul]; simp

theorem inorm_atInf (w : InfinitePlace E) (u) : inorm (atInf w u) = ‖u.1‖ ^ w.mult := by
  change (∏ w', ‖(inf w' (atInf w u)).1‖ ^ w'.mult) * ∏ᶠ v, ‖(fin v (atInf w u)).1‖ = _
  rw [Fintype.prod_eq_single w fun _ ne => by simp [inf_ne ne]]; simp

theorem inf_shell (m : InfinitePlace E ⊕ S → ℤ) (w) : ‖(inf w (shell m)).1‖ = Real.exp (m (.inl w)) := by
  rw [shell, map_mul, map_prod, Fintype.prod_eq_single w fun _ ne => inf_ne ne.symm _]; simp [norm_inf_dilate]

theorem norm_shell (m : InfinitePlace E ⊕ S → ℤ) (p) : ‖ev p (shell m).1‖ = if h : p ∈ S then (pnorm p : ℝ) ^ m (.inr ⟨p, h⟩) else 1 := by
  have (w : InfinitePlace E) (u) : ev p (atInf w u).1 = 1 := rfl
  simp only [shell, Units.val_mul, Units.coe_prod, map_mul, map_prod, this, Finset.prod_const_one, one_mul, norm_prod, ev_zpow, ev_inv, norm_zpow, norm_inv]
  split_ifs with h
  · rw [Fintype.prod_eq_single ⟨p, h⟩ fun q ne => by simp [ev_primeIdele_ne (Subtype.coe_ne_coe.2 ne.symm)], norm_ev_primeIdele, inv_inv]
  · exact Finset.prod_eq_one fun q _ => by simp [ev_primeIdele_ne (ne_of_mem_of_not_mem q.2 h).symm]

theorem exists_shell {a : Idele E} (h : ∀ p ∉ S, ‖ev p a.1‖ = 1) :
    ∃ m : InfinitePlace E ⊕ S → ℤ, ((shell m)⁻¹ * a).1 ∈ cube E (Real.exp 1) ∧ ((shell m)⁻¹ * a)⁻¹.1 ∈ cube E (Real.exp 1) := by
  have key {x y : Idele E} (l : ∀ w, ‖(inf w y).1‖.log ≤ ‖(inf w x).1‖.log + 1) (e : ∀ p, ‖ev p x.1‖ = ‖ev p y.1‖) : (x⁻¹ * y).1 ∈ cube E (Real.exp 1) := by
    refine ⟨norm_arch_le.2 fun w => le_of_mul_le_mul_left ?_ (inf w x).norm_pos, fun p => by simp [e, inv_mul_le_one]⟩
    rw [← norm_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel_left, ← Real.exp_log (inf w x).norm_pos, ← Real.exp_add,
      ← Real.log_le_iff_le_exp (inf w y).norm_pos]
    exact l w
  let m (v : InfinitePlace E ⊕ S) := v.elim (fun w => ⌊‖(inf w a).1‖.log⌋) fun p => -ord p.1 a
  have e (p) : ‖ev p (shell m).1‖ = ‖ev p a.1‖ := by rw [norm_shell]; split_ifs with o; exacts [(norm_ev p a).symm, (h p o).symm]
  have l (w) : ‖(inf w (shell m)).1‖.log = ⌊‖(inf w a).1‖.log⌋ := by rw [inf_shell]; simp [m]
  refine ⟨m, key (fun w => l w ▸ (Int.lt_floor_add_one _).le) e, ?_⟩
  rw [_root_.mul_inv_rev, inv_inv]
  exact key (fun w => by grw [l, Int.floor_le]; simp) fun p => (e p).symm

variable (n E) in
theorem exists_cover : ∃ C, IsCompact C ∧ ∀ S : Finset (Place E), ∀ g ∈ unitsOff n S, ∃ (m : Fin n → InfinitePlace E ⊕ S → ℤ) (y : _), ∃ c ∈ C,
    diagGL (fun i => shell (m i)) * upper y * c = g := by
  refine ⟨_, ((isCompact_univ_pi fun _ => isCompact_units (isCompact_cube (r := Real.exp 1))).image continuous_diagGL).mul
    (isCompact_units (isCompact_cube (K := E) (r := 1)).matrix), fun S g o => ?_⟩
  obtain ⟨c, small, t⟩ := exists_triangular g
  obtain ⟨a, y, e⟩ := exists_diagGL t
  have (i : Fin n) (p : Place E) (h : p ∉ S) : ‖ev p (a i).1‖ = 1 := by
    have := mul_mem (mem_unitsOff.1 o p h) (mem_unitsOff.1 (mem_unitsOff_empty.2 fun i j => (small i j).imp And.right And.right) p (by simp))
    rw [← map_mul, ← e] at this
    obtain ⟨l, r⟩ := Bounded.mem_maximalCompact.1 this i i
    rw [RamanujanBound.Cusp.comp_apply, diagGL_upper_apply, upper_self, mul_one, mem_integers] at l
    rw [← map_inv, RamanujanBound.Cusp.comp_apply, _root_.mul_inv_rev, ← upper_unipotentInv, ← map_inv, Units.val_mul, coe_diagGL, mul_diagonal, upper_self, one_mul,
      mem_integers, Pi.inv_apply, ev_inv, norm_inv] at r
    exact l.antisymm ((inv_le_one₀ (norm_ev_pos ..)).1 r)
  choose m near using fun i => exists_shell (this i)
  obtain ⟨z, move⟩ := diagGL_mul_upper ((fun i => shell (m i))⁻¹ * a) y
  refine ⟨m, z, _, Set.mul_mem_mul (b := c⁻¹) ⟨(fun i => shell (m i))⁻¹ * a, fun i _ => near i, rfl⟩ ⟨fun i j => (small i j).2, fun i j => (small i j).1⟩, ?_⟩
  rw [← mul_assoc, mul_assoc _ (upper z), ← move, ← mul_assoc, ← map_mul, mul_inv_cancel_left, e, mul_inv_cancel_right]

theorem summable_pi {ι X : Type} [Fintype ι] {f : ι → X → ℝ} (p : ∀ i x, 0 ≤ f i x) (s : ∀ i, Summable (f i)) :
    Summable fun x : ι → X => ∏ i, f i (x i) := by
  have q (x : ι → X) := Finset.univ.prod_nonneg fun i _ => p i (x i)
  refine summable_of_sum_le (c := ∏ i, ∑' x, f i x) q fun T => ?_
  grw [Finset.sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun i => T.image (· i))
    (fun x m => Fintype.mem_piFinset.2 fun i => T.mem_image_of_mem _ m) fun x _ _ => q x, ← Finset.prod_univ_sum]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun x _ => p i x) fun i _ => (s i).sum_le_tsum _ fun x _ => p i x

theorem summable_powers {q c ε : ℝ} {k : ℕ} (o : 1 < q) (p : 0 < c) (a : 0 < ε) (b : ε < k) :
    Summable fun m : ℤ => ((1 + c * q ^ m) ^ k)⁻¹ * (q ^ m) ^ ε := by
  have r : 0 < q := by positivity
  have geo {δ : ℝ} (l : δ < 0) : Summable fun m : ℕ => (q ^ m) ^ δ := by
    simpa only [Real.rpow_pow_comm r.le] using summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg o l)
  refine .of_nat_of_neg (((geo (sub_neg.2 b)).div_const (c ^ k)).of_nonneg_of_le (fun _ => by positivity) fun m => ?_)
    ((geo (neg_neg_of_pos a)).of_nonneg_of_le (fun _ => by positivity) fun m => ?_)
  · rw [Real.rpow_sub_natCast (by positivity), div_div, ← mul_pow, zpow_natCast, inv_mul_eq_div]
    gcongr; linarith
  · rw [Real.rpow_neg_eq_inv_rpow, _root_.zpow_neg, zpow_natCast]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))

variable (S) in
theorem summable_shell {N : ℕ} {ε : ℝ} (ne : N ≠ 0) (a : 0 < ε) :
    ∀ᶠ k in atTop, Summable fun m : InfinitePlace E ⊕ S → ℤ => envelope N k (shell m).1 * inorm (shell m) ^ ε := by
  obtain ⟨k, b⟩ := exists_nat_gt ε
  filter_upwards [eventually_ge_atTop (2 * k * Fintype.card (InfinitePlace E ⊕ S))] with K big
  let q (v : InfinitePlace E ⊕ S) : ℝ := v.elim (fun w => Real.exp w.mult) (pnorm ·.1)
  let c (v : InfinitePlace E ⊕ S) : ℝ := v.elim 1 fun p => ‖(N : p.1.adicCompletion E)‖
  have o (v) : 1 < q v := by cases v; exacts [by simp [q, InfinitePlace.mult_pos], one_lt_pnorm' _]
  have p (v) : 0 < c v := by cases v <;> simp [c, ne]
  have r (v) (m : ℤ) := zpow_pos (one_pos.trans (o v)) m
  have pos (v) (m : ℤ) : 0 < (1 + c v * q v ^ m) ^ k := by have := p v; have := r v m; positivity
  have e (w : InfinitePlace E) (m : ℤ) : Real.exp w.mult ^ m = Real.exp m ^ w.mult := by
    rw [← Real.rpow_intCast, ← Real.exp_mul, Real.exp_nat_mul]
  refine (summable_pi (fun v m => by have := pos v m; have := r v m; positivity) fun v => (summable_powers (o v) (p v) a b).mul_left (2 ^ k)).of_nonneg_of_le
    (fun m => mul_nonneg envelope_nonneg (Real.rpow_nonneg (inorm_pos _).le _)) fun m => ?_
  simp only [← mul_assoc]
  rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ fun v _ => (r v _).le, show ∏ v, q v ^ m v = inorm (shell m) by
    simp [shell, q, e, inorm_atInf, norm_inf_dilate]]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (inorm_pos _).le _)
  unfold envelope
  split_ifs with h
  · have one : 1 ≤ 1 + ‖arch (shell m).1‖ := by simp
    have l : ∀ v, c v * q v ^ m v ≤ (1 + ‖arch (shell m).1‖) ^ 2
      | .inl w => by
        simp only [c, q, Sum.elim_inl, Pi.one_apply, one_mul, e, ← inf_shell]
        exact (pow_le_pow_left₀ (norm_nonneg _) (norm_arch_le.1 (le_add_of_nonneg_left zero_le_one) w) _).trans
          (pow_le_pow_right₀ one (by unfold InfinitePlace.mult; split_ifs <;> simp))
      | .inr v => le_trans (by simpa [c, q, norm_shell] using h v.1) (one_le_pow₀ one)
    generalize 1 + ‖arch (shell m).1‖ = A at one l
    refine le_trans ?_ (Finset.prod_le_prod₀ (f := fun _ => (A ^ (2 * k))⁻¹) (fun _ _ => by positivity) fun v _ => ?_)
    · rw [Finset.prod_const, inv_pow, ← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one big)
    · rw [le_mul_inv_iff₀ (pos ..), inv_mul_le_iff₀ (by positivity), pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by have := p v; have := r v (m v); positivity) (by linarith [l v, one_le_pow₀ (n := 2) one]) k
  · exact Finset.prod_nonneg fun v _ => by have := pos v (m v); positivity

end Grand.Cusp.Bessel
