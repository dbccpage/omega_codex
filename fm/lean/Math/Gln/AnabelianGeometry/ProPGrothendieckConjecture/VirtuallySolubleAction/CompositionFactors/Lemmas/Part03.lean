import Mathlib

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix Submodule Module
variable {C Γ : Type} [Field C] [Group Γ] {n : ℕ}
variable (C Γ) in
def tsP : ℕ → Submodule C (Γ → C)
  | 0 => ⊥
  | d + 1 => ⨅ h : Γ, (tsP d).comap (LinearMap.funLeft C C (· * h) - LinearMap.id)
theorem mem_tsP_succ_iff_difference_mem {d} {f : Γ → C} : f ∈ tsP C Γ (d + 1) ↔ ∀ h, (fun g => f (g * h)) - f ∈ tsP C Γ d := mem_iInf _
theorem degreeFiltration_le_succ (d) : tsP C Γ d ≤ tsP C Γ (d + 1) := by
  induction d with
  | zero => exact bot_le
  | succ d i => exact fun f m => mem_tsP_succ_iff_difference_mem.2 fun h => i (mem_tsP_succ_iff_difference_mem.1 m h)
def tsI (W : Γ → Matrix (Fin n) (Fin n) C) (M : Submodule C (Γ → C)) : Prop := ∀ P : Γ → Matrix (Fin n) (Fin n) C, (∀ i j, (P · i j) ∈ M) → (∀ g, (W g * P g).trace = 0) → P = 0
omit [Group Γ] in
theorem linearMap_matrix_apply_mem_of_entries_mem {M : Submodule C (Γ → C)} {P : Γ → Matrix (Fin n) (Fin n) C} (m : ∀ i j, (P · i j) ∈ M) (l : Matrix (Fin n) (Fin n) C →ₗ[C] C) : (fun g => l (P g)) ∈ M := by
  convert sum_mem (t := Finset.univ) fun i _ => sum_mem (t := Finset.univ) fun j _ => smul_mem M (l (single i j 1)) (m i j) using 1
  funext g
  conv_lhs => rw [matrix_eq_sum_single (P g)]
  simp only [map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
variable [CharZero C] (W : Γ →* Matrix (Fin n) (Fin n) C) (sp : span C (Set.range W) = ⊤)
include sp
theorem tsI_tsP (d) : tsI W (tsP C Γ d) := by
  induction d with
  | zero => exact fun P m _ => funext fun g => Matrix.ext fun i j => congrFun ((mem_bot C).1 (m i j)) g
  | succ d ih =>
  intro P m z
  let Φ := Finsupp.linearCombination C fun h g => W h * P (g * h)
  let ω := Finsupp.linearCombination C W
  have a1 : ∀ b, (∀ i j, (fun g => (Φ b g - ω b * P g) i j) ∈ tsP C Γ d) ∧ (∀ g, (W g * Φ b g).trace = 0) ∧ ∀ g, Φ (b.mapDomain (g * ·)) 1 = W g * Φ b g ∧ ω (b.mapDomain (g * ·)) = W g * ω b := fun b => by
    induction b using Finsupp.induction_linear with
    | zero => simpa using fun _ _ => by exact zero_mem (tsP C Γ d)
    | add a b s t =>
      refine ⟨fun i j => ?_, fun g => by simp [mul_add, s.2.1, t.2.1], fun g => by simp [Finsupp.mapDomain_add, mul_add, s.2.2, t.2.2]⟩
      convert add_mem (s.1 i j) (t.1 i j) using 1
      funext g; simp [add_mul]; ring
    | single h c =>
      refine ⟨fun i j => ?_, fun g => by simp [Φ, ← mul_assoc, ← map_mul, z], fun g => by simp [Φ, ω, mul_assoc]⟩
      convert linearMap_matrix_apply_mem_of_entries_mem (P := fun g => P (g * h) - P g) (fun i j => mem_tsP_succ_iff_difference_mem.1 (m i j) h) (c • entryLinearMap C C i j ∘ₗ LinearMap.mulLeft C (W h)) using 1
      funext g; simp [Φ, ω, mul_sub]
  have a2 : ∀ b, ω b = 0 → Φ b = 0 := fun b o => ih _ (by simpa [o] using (a1 b).1) (a1 b).2.1
  obtain ⟨s, hs⟩ := ω.exists_rightInverse_of_surjective (by rw [Finsupp.range_linearCombination, sp])
  replace hs : ∀ a, ω (s a) = a := LinearMap.congr_fun hs
  have a3 : ∀ g a, Φ (s a) g = W g⁻¹ * Φ (s (W g * a)) 1 := fun g a => by
    have := a2 (s (W g * a) - (s a).mapDomain (g * ·)) (by rw [map_sub, hs, ((a1 _).2.2 g).2, hs, sub_self])
    rw [map_sub, sub_eq_zero] at this
    rw [this, ((a1 _).2.2 g).1, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have a4 : ∀ j l, (fun g => P g j l - P 1 j l) ∈ tsP C Γ d := fun j l => by
    let N : Γ → Matrix (Fin n) (Fin n) C := fun g => of fun k i => Φ (s (single i j 1)) g k l
    have n1 : ∀ g, (N g).trace = (N 1).trace := fun g => by
      have : N g = W g⁻¹ * (N 1 * W g) := Matrix.ext fun k i => by
        have e : W g * single i j (1 : C) = ∑ t, W g t i • single t j (1 : C) := by
          ext u v; simp [Matrix.mul_apply, Matrix.sum_apply, single_apply, ite_and]
        simp only [N, of_apply]
        rw [a3 g, e]
        simp [Matrix.mul_apply, Matrix.sum_apply, mul_comm, -smul_single]
      rw [this, trace_mul_comm, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    have n2 : (fun g => (N 1).trace - n * P g j l) ∈ tsP C Γ d := by
      convert sum_mem (t := Finset.univ) fun i _ => (a1 (s (single i j 1))).1 i l using 1
      funext g
      rw [← n1 g]
      simp [N, trace, hs, Finset.sum_sub_distrib]
    have n0 : (n : C) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos j).ne'
    cases d with
    | zero =>
      have k := congrFun ((mem_bot C).1 n2)
      exact (mem_bot C).2 (funext fun g => mul_left_cancel₀ n0 (by simp only [Pi.zero_apply] at k ⊢; linear_combination k 1 - k g))
    | succ d =>
      have k : ∀ c : C, (fun _ => c) ∈ tsP C Γ (d + 1) := fun c => mem_tsP_succ_iff_difference_mem.2 fun h => by simp
      convert smul_mem _ (n : C)⁻¹ (sub_mem (k ((N 1).trace - n * P 1 j l)) n2) using 1
      funext g; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
  cases d with
  | zero =>
    have c : ∀ g, P g = P 1 := fun g => Matrix.ext fun j l => sub_eq_zero.1 (congrFun ((mem_bot C).1 (a4 j l)) g)
    have : traceLinearMap _ C C ∘ₗ LinearMap.mulRight C (P 1) = 0 := LinearMap.ext_on_range sp fun g => by simpa [c g] using z g
    exact funext fun g => (c g).trans (Matrix.ext fun j l => by simpa [trace_single_mul] using LinearMap.congr_fun this (single l j 1))
  | succ d =>
    refine ih P (fun j l => ?_) z
    convert add_mem (a4 j l) (show (fun _ => P 1 j l) ∈ tsP C Γ (d + 1) from mem_tsP_succ_iff_difference_mem.2 fun h => by simp) using 1
    funext g; simp
theorem independent_over_span_of_unipotent_at_place {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra A C] (F : Subfield C) (fg : (span A (F : Set C)).FG) (tr : ∀ g, (W g).trace ∈ F) (Φ : Set (Γ → C))
    (hΦ : ∀ φ ∈ Φ, (∀ g, ∃ a, algebraMap A C a = φ g) ∧ ∀ h, (fun g => φ (g * h)) - φ ∈ IsLocalRing.maximalIdeal A • span A Φ) : tsI W (span C Φ) := by
  let 𝓕 : Submodule A C → Submodule A (Γ → C) := fun N => span A {f | ∃ m ∈ N, ∃ φ ∈ Φ, f = m • φ}
  have f0 : ∀ N, ∀ m ∈ N, ∀ y ∈ span A Φ, m • y ∈ 𝓕 N := fun N m o y k =>
    (span_le (p := (𝓕 N).comap ((LinearMap.lsmul C _ m).restrictScalars A))).2 (fun φ u => subset_span ⟨m, o, φ, u, rfl⟩) k
  have f1 : ∀ N, ∀ f ∈ 𝓕 N, ∀ g, f g ∈ N := fun N f k g => (span_le (p := N.comap (LinearMap.proj (R := A) (φ := fun _ => C) g))).2 (by
    rintro _ ⟨m, o, φ, u, rfl⟩
    obtain ⟨a, e⟩ := (hΦ φ u).1 g
    change m * φ g ∈ N
    rw [← e, mul_comm, ← Algebra.smul_def]
    exact smul_mem _ _ o) k
  have f2 : ∀ N, ∀ f ∈ 𝓕 N, ∀ h, (fun g => f (g * h)) - f ∈ 𝓕 (IsLocalRing.maximalIdeal A • N) := fun N f k h => by
    exact mem_comap.1 ((span_le (p := (𝓕 (IsLocalRing.maximalIdeal A • N)).comap (LinearMap.funLeft A C (· * h) - LinearMap.id))).2 (by
      rintro _ ⟨m, o, φ, u, rfl⟩
      have : m • ((fun g => φ (g * h)) - φ) ∈ 𝓕 (IsLocalRing.maximalIdeal A • N) := smul_induction_on (p := fun y => m • y ∈ 𝓕 _) ((hΦ φ u).2 h)
        (fun r a y b => by rw [smul_comm, ← smul_assoc]; exact f0 _ _ (smul_mem_smul a o) y b) fun x y a b => by rw [smul_add]; exact add_mem a b
      rwa [smul_sub] at this) k)
  have f3 : ∀ {N N'}, N ≤ N' → 𝓕 N ≤ 𝓕 N' := fun l => span_mono fun _ ⟨m, o, k⟩ => ⟨m, l o, k⟩
  have f4 : ∀ f ∈ span C Φ, ∃ T : Submodule A C, T.FG ∧ f ∈ 𝓕 T := fun f k => by
    obtain ⟨r, c, v, rfl⟩ := mem_span_set'.1 k
    exact ⟨_, fg_span (Set.finite_range c), sum_mem fun i _ => subset_span ⟨_, subset_span ⟨i, rfl⟩, _, (v i).2, rfl⟩⟩
  intro P m z
  obtain ⟨b, b1, b2, b3⟩ := exists_linearIndependent C (Set.range W)
  let B := Basis.mk b3 (by rw [Subtype.range_coe, b2, sp])
  have := FiniteDimensional.fintypeBasisIndex B
  choose h hh using fun i : b => b1 i.2
  replace hh : ∀ i, W (h i) = B i := fun i => (hh i).trans (Basis.mk_apply _ _ i).symm
  choose T t1 t2 using fun i => f4 _ (linearMap_matrix_apply_mem_of_entries_mem m (B.coord i))
  obtain ⟨M, m1, m2, m3⟩ : ∃ M : Submodule A C, M.FG ∧ (∀ i, T i ≤ M) ∧ ∀ x ∈ F, ∀ y ∈ M, x * y ∈ M := ⟨span A F * ⨆ i, T i, fg.mul (fg_iSup T t1), fun i y o => by
      simpa using mul_mem_mul (subset_span (R := A) F.one_mem) (le_iSup T i o), fun x o y k => Submodule.mul_induction_on k (fun u a v c => by
        rw [← mul_assoc]
        exact mul_mem_mul ((span_le (p := (span A (F : Set C)).comap (LinearMap.mulLeft A x))).2 (fun w s => subset_span (F.mul_mem o s)) a) c) fun u v a c => by rw [mul_add]; exact add_mem a c⟩
  have key : ∀ i g k, B.coord i (P g) ∈ IsLocalRing.maximalIdeal A ^ k • M := fun i g k => by
    let X : Submodule F C := ⟨(IsLocalRing.maximalIdeal A ^ k • M).toAddSubmonoid, fun x y o => smul_induction_on (p := fun y => x.1 * y ∈ IsLocalRing.maximalIdeal A ^ k • M) o
      (fun r a y c => by rw [mul_smul_comm]; exact smul_mem_smul a (m3 _ x.2 y c)) fun u v a c => by rw [mul_add]; exact add_mem a c⟩
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff X _).1 fun l o => ?_
    have pl : ∀ d s, k ≤ s + d → ∀ f ∈ 𝓕 (IsLocalRing.maximalIdeal A ^ s • M), (fun g => (l (f g) : C)) ∈ tsP C Γ d := fun d => by
      induction d with
      | zero => exact fun s e f u => (mem_bot C).2 (funext fun g => congrArg Subtype.val ((mem_dualAnnihilator _).1 o _ (smul_mono_left (Ideal.pow_le_pow_right e) (f1 _ f u g))))
      | succ d ih =>
        refine fun s e f u => mem_tsP_succ_iff_difference_mem.2 fun h => ?_
        convert ih (s + 1) (by omega) _ (by rw [pow_succ', mul_smul]; exact f2 _ f u h) using 1
        funext g; simp
    have := congrFun (tsI_tsP W sp k (fun g => ∑ i, (l (B.coord i (P g)) : C) • B i) (fun u v => ?_) fun g => ?_) g
    · classical
      simpa [Finsupp.single_apply] using congrArg (B.coord i) this
    · convert sum_mem (t := Finset.univ) fun i _ => smul_mem _ (B i u v) (pl k 0 (by omega) _ (f3 (by simpa using m2 i) (t2 i))) using 1
      funext g; simp [Matrix.sum_apply, mul_comm]
    · have e := z g
      rw [← B.sum_repr (P g), Finset.mul_sum, trace_sum] at e
      have := congrArg (fun x => (l x : C)) e
      simp only [map_sum, map_zero, AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at this
      rw [Finset.mul_sum, trace_sum, ← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, mul_smul_comm, trace_smul, trace_smul, ← hh, ← map_mul, smul_eq_mul, smul_eq_mul, mul_comm, mul_comm _ (trace _)]
      exact (congrArg Subtype.val (map_smul l ⟨_, tr _⟩ _)).symm
  have := Module.Finite.iff_fg.2 m1
  refine funext fun g => B.forall_coord_eq_zero_iff.1 fun i => ?_
  have k := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M) _ (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  exact congrArg Subtype.val ((mem_bot A).1 (k.le (show (⟨_, smul_le_right (key i g 0)⟩ : M) ∈ _ from (mem_iInf _).2 fun s => (mem_smul_top_iff _ _ _).2 (key i g s))))
omit sp [CharZero C] in
theorem traces_mem_finite_extension [IsAlgClosed C] {A J : Type} [CommRing A] [Algebra A C] [Fintype J] (F : Subfield C) (hF : ∀ x ∈ F, ∃ a, algebraMap A C a = x) (u : Γ → J → C) (hu : ∀ g j, u g j ∈ F)
    (L : (J → C) →ₗ[C] Matrix (Fin n) (Fin n) C) (hL : ∀ g, W g = L (u g)) : ∃ F' : Subfield C, (span A (F' : Set C)).FG ∧ ∀ g, (W g).trace ∈ F' := by
  classical
  have f1 : (span F (Set.range W)).FG := (fg_span (Set.finite_range fun j => L (Pi.single j 1))).of_le (span_le.2 (by
    rintro _ ⟨g, rfl⟩
    rw [hL, pi_eq_sum_univ' (u g), map_sum]
    exact sum_mem fun j _ => by rw [map_smul]; exact smul_mem _ (⟨_, hu g j⟩ : F) (subset_span ⟨j, rfl⟩)))
  have e : Subalgebra.toSubmodule (Algebra.adjoin F (Set.range W)) = span F (Set.range W) := by
    rw [Algebra.adjoin_eq_span]
    exact congrArg (fun T : Submonoid _ => span F (T : Set (Matrix (Fin n) (Fin n) C))) (Submonoid.closure_eq (MonoidHom.mrange W))
  have i1 : ∀ g, IsIntegral F (W g).trace := fun g => by
    obtain ⟨q, q1, q2⟩ := IsIntegral.of_mem_of_fg _ (e ▸ f1) (W g) (Algebra.subset_adjoin (Set.mem_range_self g))
    rw [trace_eq_sum_roots_charpoly]
    refine (integralClosure F C).multiset_sum_mem fun x o => ⟨q, q1, ?_⟩
    have s := mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots o)
    have := spectrum.subset_polynomial_aeval (W g) (q.map (algebraMap F C)) ⟨x, s, rfl⟩
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, q2, spectrum.mem_iff, sub_zero] at this
    by_contra k
    exact this ((IsUnit.mk0 _ (by simpa only [Polynomial.eval_map] using k)).map _)
  obtain ⟨s, hs⟩ := f1.map ((traceLinearMap (Fin n) C C).restrictScalars F)
  have i2 : ∀ x ∈ (s : Set C), IsIntegral F x := fun x o => by
    have : x ∈ span F (s : Set C) := subset_span o
    rw [hs, map_span] at this
    exact (span_le (p := Subalgebra.toSubmodule (integralClosure F C))).2 (by rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact i1 g) this
  have := IntermediateField.finiteDimensional_adjoin i2
  obtain ⟨t, ht⟩ : (Subalgebra.toSubmodule (IntermediateField.adjoin F (s : Set C)).toSubalgebra).FG := Module.Finite.iff_fg.1 this
  refine ⟨(IntermediateField.adjoin F (s : Set C)).toSubfield, ⟨t, le_antisymm (span_mono fun x o => ht.le (subset_span o)) (span_le.2 fun x o => ?_)⟩, fun g => ?_⟩
  · have : x ∈ span F (t : Set C) := ht.ge o
    clear o
    induction this using span_induction with
    | mem x o => exact subset_span o
    | zero => exact zero_mem _
    | add _ _ _ _ a b => exact add_mem a b
    | smul a x _ b =>
      obtain ⟨c, k⟩ := hF a a.2
      change a.1 * x ∈ span A _
      rw [← k, ← Algebra.smul_def]
      exact smul_mem _ _ b
  · exact (span_le (p := Subalgebra.toSubmodule (IntermediateField.adjoin F (s : Set C)).toSubalgebra)).2 (IntermediateField.subset_adjoin F _) (hs.ge ⟨_, subset_span ⟨g, rfl⟩, rfl⟩)
omit sp [CharZero C] in
def dualMatrixRepresentation : Γ →* Matrix (Fin n) (Fin n) C := ⟨⟨fun g => (W g⁻¹)ᵀ, by simp⟩, fun g h => by simp⟩
omit [CharZero C] in
theorem span_dualMatrixRepresentation_eq_top : span C (Set.range (dualMatrixRepresentation W)) = ⊤ := by
  have := congrArg (map (transposeLinearEquiv _ _ C C).toLinearMap) sp
  rw [map_span, Submodule.map_top, LinearEquiv.range] at this
  refine top_unique (this.ge.trans (span_mono ?_))
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨g⁻¹, by simp [dualMatrixRepresentation]⟩
omit [CharZero C] in
theorem bilinear_eq_zero_of_tsI {m : ℕ} {V : Γ → Matrix (Fin m) (Fin m) C} {M} (i : tsI V M) (k : ∀ i j, (W · i j) ∈ M) (B : Matrix (Fin m) (Fin m) C →ₗ[C] Matrix (Fin n) (Fin n) C →ₗ[C] C) (z : ∀ g, B (V g) (W g) = 0) : B = 0 := by
  have e : ∀ a b, B a b = (a * of fun j i => B (single i j 1) b).trace := fun a b => by
    conv_lhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, LinearMap.sum_apply, trace, diag, Matrix.mul_apply, of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have := i (fun g => of fun j i => B (single i j 1) (W g)) (fun j i => linearMap_matrix_apply_mem_of_entries_mem k _) fun g => (e _ _).symm.trans (z g)
  refine LinearMap.ext fun a => LinearMap.ext_on_range sp fun g => ?_
  rw [e, congrFun this g]; simp
omit sp [CharZero C] [Group Γ] in
open Kronecker in
theorem span_kronecker_eq_top {m : ℕ} (V : Γ → Matrix (Fin m) (Fin m) C) (W : Γ → Matrix (Fin n) (Fin n) C) (h : ∀ B : Matrix (Fin m) (Fin m) C →ₗ[C] Matrix (Fin n) (Fin n) C →ₗ[C] C, (∀ g, B (V g) (W g) = 0) → B = 0) :
    span C (Set.range fun g => V g ⊗ₖ W g) = ⊤ := by
  rw [← dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro l o
  have := h ((kroneckerBilinear (R := C)).compr₂ l) fun g => (mem_dualAnnihilator _).1 o _ (subset_span ⟨g, rfl⟩)
  refine (mem_bot C).2 ((stdBasis C _ _).ext fun ⟨⟨a, b⟩, c, d⟩ => ?_)
  rw [stdBasis_eq_single, ← one_mul (1 : C), ← single_kronecker_single]
  exact LinearMap.congr_fun₂ this _ _
end ProPGrothendieck.VirtuallySolubleAction
