import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.CoefficientRing
import Gln.AnabelianGeometry.Foundations.LFunctions.Dwork.MatrixDescent
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkFiniteExtension
open DworkRamifiedWittVectors
theorem surj {R ι : Type} [CommRing R] (π : R) [IsAdicComplete (Ideal.span {π}) R] (T : Matrix ι ι R →+ Matrix ι ι R) (h1 : ∀ y, T (π • y) = π • T y)
    (h2 : ∀ z, ∃ y w, z = T y + π • w) (z : Matrix ι ι R) : ∃ y, T y = z := by
  choose y w h using h2
  have h3 : ∀ k y, T (π ^ k • y) = π ^ k • T y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro y; rw [pow_succ, mul_smul, ih, h1, mul_smul]
  have h4 : ∀ k, z = T (∑ i ∈ Finset.range k, π ^ i • y (w^[i] z)) + π ^ k • w^[k] z := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, map_add, h3, Function.iterate_succ_apply', pow_succ, mul_smul, add_assoc, ← smul_add, ← h, ← ih]
  choose L hL using fun a b => exists_adic_limit_of_pow_dvd_sub π (fun k => (∑ i ∈ Finset.range k, π ^ i • y (w^[i] z)) a b) fun k => by
    simp [Finset.sum_range_succ]
  refine ⟨Matrix.of L, Matrix.ext fun a b => (sub_eq_zero.1 (eq_zero_of_forall_pow_dvd_of_isAdicComplete π _ fun k => ?_)).symm⟩
  choose v hv using fun a b => hL a b k
  have : ∑ i ∈ Finset.range k, π ^ i • y (w^[i] z) = Matrix.of L + π ^ k • Matrix.of v := by
    ext a b; exact eq_add_of_sub_eq' (hv a b)
  have e := h4 k
  rw [this, map_add, h3, add_assoc, ← smul_add] at e
  rw [e]; simp [← mul_add]
variable {p : ℕ} [hp : Fact p.Prime] {E : ℤ[X]}
theorem lang (hL : Lang) (hE : Eis p E) {R : Type} [CommRing R] [IsDomain R] [CharP R p] [PerfectRing R p] (hR : ∀ P : R[X], P.Monic → P.Splits) {r d : ℕ} (hr : 1 ≤ r)
    (U : Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E R)) (hU : IsUnit U) : ∃ X, IsUnit X ∧ X = U * (mp E (iterateFrobenius R p r)).mapMatrix X := by
  obtain ⟨-, -, -, c, -, red, e, f⟩ := d1_holds p E hE R
  obtain ⟨l1, l2⟩ := hL p r d R hp.out hr hR
  set σ := (mp (p := p) E (iterateFrobenius R p r)).mapMatrix (m := Fin d) with hσ
  have k : ∀ A : Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E R), red.mapMatrix A = 0 → ∃ W, A = la p E R • W := fun A hA => by
    choose W hW using fun a b => Ideal.mem_span_singleton.1 (f.le (show red (A a b) = 0 from congrFun (congrFun hA a) b))
    exact ⟨Matrix.of W, Matrix.ext hW⟩
  have e1 : ∀ y : Matrix (Fin d) (Fin d) R, red.mapMatrix (y.map (te p E)) = y := fun y => Matrix.ext fun a b => e _
  have e2 : ∀ y : Matrix (Fin d) (Fin d) R, red.mapMatrix (σ (y.map (te p E))) = (iterateFrobenius R p r).mapMatrix y :=
    fun y => Matrix.ext fun a b => (congrArg red (ramifiedWittMap_teichmuller ..)).trans (e _)
  obtain ⟨x, hx⟩ := l1 (hU.map red.mapMatrix).unit
  have hx' : x.val = red.mapMatrix U * (iterateFrobenius R p r).mapMatrix x.val := hx
  let T : Matrix (Fin d) (Fin d) (RamifiedWittVector₂ p E R) →+ _ := AddMonoidHom.mk' (fun Y => U * σ Y - Y) fun a b => by rw [map_add, mul_add]; abel
  have t : ∀ Y, T Y = U * σ Y - Y := fun _ => rfl
  have t1 : ∀ Y, T (la p E R • Y) = la p E R • T Y := fun Y => by
    rw [t, t, smul_sub, ← Matrix.mul_smul]; congr 2
    ext a b; simp [hσ, ramifiedWittMap_root]
  have s := surj _ T t1 fun z => by
    choose y hy using fun a b => l2 ((x⁻¹.val * red.mapMatrix z) a b)
    have hy' : (iterateFrobenius R p r).mapMatrix (Matrix.of y) - Matrix.of y = x⁻¹.val * red.mapMatrix z := Matrix.ext hy
    obtain ⟨W, hW⟩ := k (z - T ((x.val * Matrix.of y).map (te p E))) (by
      rw [t, map_sub, map_sub, map_mul, e1, e2, map_mul, ← mul_assoc, ← hx', ← mul_sub, hy', Units.mul_inv_cancel_left, sub_self])
    exact ⟨_, W, eq_add_of_sub_eq' hW⟩
  obtain ⟨W, hW⟩ := k (T (x.val.map (te p E))) (by rw [t, map_sub, map_mul, e1, e2, ← hx', sub_self])
  obtain ⟨Y, rfl⟩ := s W
  obtain ⟨V, hV⟩ := k (x.val.map (te p E) * x⁻¹.val.map (te p E) - 1) (by rw [map_sub, map_mul, e1, e1, map_one, Units.mul_inv, sub_self])
  have u : IsUnit (x.val.map (te p E) * x⁻¹.val.map (te p E)) := isUnit_matrix_of_congr_of_isAdicComplete (la p E R) isUnit_one fun a b => ⟨_, congrFun (congrFun hV a) b⟩
  refine ⟨x.val.map (te p E) - la p E R • Y, isUnit_matrix_of_congr_of_isAdicComplete (la p E R) (isUnit_of_mul_isUnit_left u) fun a b => by simp, ?_⟩
  rw [← t1, ← sub_eq_zero, ← map_sub, t, sub_eq_zero] at hW
  exact hW.symm
variable {Q R : Type} [CommRing Q] [CommRing R]
theorem desc (g : Dg p E Q) (g' : Dg p E R) {I : Q →+* R} (hI : Function.Injective I) (k : ℕ) (x) (h : la p E R ^ k ∣ mp E I x) : la p E Q ^ k ∣ x := by
  have := g'.dom
  exact pow_dvd_of_map_pow_dvd_map (mp E I) _ (by rw [ramifiedWittMap_root]; exact g'.ne) (g.desc g' I hI) k x (by rwa [ramifiedWittMap_root])
theorem inj (g : Dg p E Q) (g' : Dg p E R) {I : Q →+* R} (hI : Function.Injective I) : Function.Injective (mp (p := p) E I) := by
  have := g.isAdicComplete₃
  exact (injective_iff_map_eq_zero _).2 fun x hx => eq_zero_of_forall_pow_dvd_of_isAdicComplete _ x fun k => desc g g' hI k x (hx ▸ dvd_zero _)
theorem exists_preimage_of_fixed_ramifiedWitt (g : Dg p E Q) (g' : Dg p E R) {I : Q →+* R} (hI : Function.Injective I) (σ : R →+* R) (hσ : ∀ a, σ a = a → ∃ b, I b = a)
    (x : RamifiedWittVector₂ p E R) (hx : mp E σ x = x) : ∃ y, mp E I y = x := by
  have := g'.dom
  have := g.isAdicComplete₃
  have := g'.isAdicComplete₃
  have : ∀ N, ∃ y, la p E R ^ N ∣ mp E I y - x := fun N => by
    induction N generalizing x with
    | zero => simp
    | succ N ih =>
      obtain ⟨a, y, rfl⟩ := g'.dig x
      rw [map_add, map_mul, ramifiedWittMap_root, ramifiedWittMap_teichmuller] at hx
      have e := g'.inj (σ a) a ⟨y - mp E σ y, by linear_combination hx⟩
      rw [e, add_right_inj] at hx
      obtain ⟨b, rfl⟩ := hσ a e
      obtain ⟨z, hz⟩ := ih y (mul_left_cancel₀ g'.ne hx)
      refine ⟨te p E b + la p E Q * z, ?_⟩
      rw [map_add, map_mul, ramifiedWittMap_root, ramifiedWittMap_teichmuller, add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ hz
  choose y hy using this
  obtain ⟨L, hL⟩ := exists_adic_limit_of_pow_dvd_sub (la p E Q) y fun n => desc g g' hI n _ (by
    simpa using dvd_sub ((pow_dvd_pow _ n.le_succ).trans (hy (n + 1))) (hy n))
  refine ⟨L, sub_eq_zero.1 (eq_zero_of_forall_pow_dvd_of_isAdicComplete (la p E R) _ fun n => ?_)⟩
  have := _root_.map_dvd (mp E I) (hL n)
  rw [map_pow, ramifiedWittMap_root, map_sub] at this
  simpa using dvd_sub (hy n) this
theorem agree (g : Dg p E Q) (N : ℕ) (x : RamifiedWittVector₂ p E Q) : ∃ T : Finset Q, ∀ f f' : Q →+* R, (∀ a ∈ T, f a = f' a) → la p E R ^ N ∣ mp E f x - mp E f' x := by
  obtain ⟨T, hT⟩ := g.exists_finset_approx_mod_pow N x
  refine ⟨T, fun f f' h => ?_⟩
  obtain ⟨y, hy⟩ := hT _ (f.eqLocus f').subtype fun a ha => ⟨⟨a, h a ha⟩, rfl⟩
  have a := _root_.map_dvd (mp E f) hy
  have b := _root_.map_dvd (mp E f') hy
  rw [map_pow, ramifiedWittMap_root, map_sub, mp_mp] at a b
  rw [show f.comp (f.eqLocus f').subtype = f'.comp (f.eqLocus f').subtype from RingHom.ext fun x => x.2] at a
  simpa using dvd_sub b a
theorem small (g : Dg p E Q) (em : RamifiedWittVector₂ p E Q →+* PadicAlgCl p) (h : ∀ x, ‖em x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ x, la p E Q ^ N ∣ x → ‖em x‖ < ε := by
  have p1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε p1
  refine ⟨E.natDegree * N, fun x hx => ?_⟩
  rw [pow_mul] at hx
  obtain ⟨y, rfl⟩ := (pow_dvd_pow_of_dvd g.dvd N).trans hx
  rw [map_mul, norm_mul, map_pow, map_natCast, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (h y)).trans_lt hN
theorem fld [Finite Q] (g : Dg p E Q) (em : RamifiedWittVector₂ p E Q →+* PadicAlgCl p) (h : ∀ x, ‖em x‖ ≤ 1) :
    ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧ ∀ x, em x ∈ L := by
  let s := insert (em (la p E Q)) (Set.range fun a : Q => em (te p E a))
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have fd := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := s) fun x _ => Algebra.IsIntegral.isIntegral x
  set L := IntermediateField.adjoin ℚ_[p] s
  refine ⟨L, fd, fun x => ?_⟩
  have a : ∀ N x, ∃ y, em y ∈ L ∧ la p E Q ^ N ∣ x - y := fun N => by
    induction N with
    | zero => exact fun x => ⟨0, by simp, by simp⟩
    | succ N ih =>
      intro x
      obtain ⟨a, y, rfl⟩ := g.dig x
      obtain ⟨z, z1, z2⟩ := ih y
      refine ⟨te p E a + la p E Q * z, ?_, ?_⟩
      · rw [map_add, map_mul]
        exact add_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)) (mul_mem (IntermediateField.subset_adjoin _ _ (Or.inl rfl)) z1)
      · rw [add_sub_add_left_eq_sub, ← mul_sub, pow_succ']
        exact mul_dvd_mul_left _ z2
  have : FiniteDimensional ℚ_[p] L.toSubalgebra.toSubmodule := fd
  refine (Submodule.closed_of_finiteDimensional L.toSubalgebra.toSubmodule).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := small g em h hε
  obtain ⟨y, y1, y2⟩ := a N x
  exact ⟨_, y1, by rw [dist_eq_norm, ← map_sub]; exact hN _ y2⟩
end PadicSections.G.FunctionFieldLanglands.DworkTheory.DworkFiniteExtension
