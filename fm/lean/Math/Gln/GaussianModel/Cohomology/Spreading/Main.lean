import Gln.GaussianModel.Cohomology.Spreading.GenericDoubleCover
import Gln.GaussianModel.Cohomology.Variety.SubschemeClass

noncomputable section

namespace GaussianCohomology

open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive

variable {k R : Type} [Field k] [Infinite k] [OpField R] [Algebra k R] [IsHard (lin R)] {T X : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth]
  {m n : ℕ} {g : X.G} {φ : CorrespondenceSpace T X R} {x : ClassSpace X R} {c : ℝ}

namespace Spread

omit [Infinite k] [IsHard (lin R)] in
variable (k R) in
theorem exists_generic (σ : Type) [Finite σ] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra (MvPolynomial σ k) K)
    (_ : IsScalarTower k (MvPolynomial σ k) K) (_ : IsFractionRing (MvPolynomial σ k) K), Nonempty (RatExt k K R) :=
  ⟨FractionRing (MvPolynomial σ k), _, _, _, inferInstance, inferInstance, nonempty_ratExt _ _ _ σ⟩

section

variable {K F σ : Type} [Field K] [Algebra k K] [OpField F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {i : R →ₒ[k] F}

omit [Infinite k] [IsHard (lin R)] in
theorem up_box (y : ClassSpace T R) (x : ClassSpace X R) : up K i (y ⊠ x) = change (T.extendMap K) i.toRingHom y ⊠ change (X.extendMap K) i.toRingHom x := by
  have gT := ground_extend K T
  have gX := ground_extend K X
  rw [cross_eq_mul, cross_eq_mul, up, change_pull_mul (gT.prod gX) gT gX (semilinear K i) (gT.fst_prodMap gX) (gT.snd_prodMap gX)]

omit [Infinite k] [IsHard (lin R)] in
theorem change_square (square : x * x = c • logLine g ^ n) :
    change (X.extendMap K) i.toRingHom x * change (X.extendMap K) i.toRingHom x = c • logLine ((X.extendMap K).deg g) ^ n := by
  have gX := (ground_extend K X).changes i.toRingHom (semilinear K i)
  rw [← change_mul gX, square, map_smul]
  refine congrArg (c • ·) ?_
  clear square
  induction n with
  | zero => simpa using change_one gX
  | succ n ih => rw [pow_succ, pow_succ, change_mul gX, ih, change_logLine (ground_extend K X) (semilinear K i)]

theorem isCov_generic [Fintype σ] [Algebra (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K] {f : X.Form}
    {s : σ → X.A} (r : IsRational K i) (tr : f.Transversal) (hh : X.VeryAmple f.deg) (hs : Submodule.span k (.range s) = X.deg (f.deg + f.deg))
    (D : (X.extend K).Double f.deg) [D.cover.IsSmooth] (ef : D.f = (X.extendMap K).ring f.val) (eQ : D.Q = ∑ a, var k K a • (X.extendMap K).ring (s a))
    (p : X.PureDim n) (pos : 0 < c) (square : x * x = c • logLine f.deg ^ n) (zx : pull (X.cutMap (.span {f.val})) x = 0) : IsCov (odd F D) := by
  have := i.isHard
  have := Infinite.of_injective _ (algebraMap k K).injective
  obtain ⟨P, _, _, y, one⟩ : ∃ (P : Variety k) (_ : P.Projective) (_ : P.IsSmooth) (y : ClassSpace P R), y ⬝ y = 1 :=
    ⟨space k (Fin (0 + 1)), inferInstance, inferInstance, 1, by simpa [dot_def] using space_chi k R 0⟩
  obtain ⟨E, ψ, H⟩ := exists_lift_cover r tr hh hs D ef eQ (φ := y ⊠ x) (by rw [pull_box, zx, map_zero])
  obtain ⟨δ, neg, e⟩ := exists_odd D ψ (map E.emb.alg (change (P.extendMap K) i.toRingHom y))
  refine isCov_odd D (p.extend K) (g := (X.extendMap K).deg f.deg) (hh.extend K).polarises.ample
    (eq_zero_of_odd (.of_isFractionRing k K σ) r hh hs f.mem D ef eQ) E.emb neg (half_pos pos) fun a => ?_
  replace H := H (y ⊠ y) a
  rw [up_box, up_box, map_cross, ← e, transpose_box, comp_box, comp_box, app_box, app_mult, box_dot_box, map_smul,
    change_dot (ground_extend K P) (semilinear K i), one, dot_def (change (X.extendMap K) _ x), mul_left_comm _ a, change_square square] at H
  simp only [mul_smul_comm, map_smul, mul_comm a, ← dot_def, smul_apply, smul_eq_mul] at H
  linear_combination H / 2

end

theorem isCov_of_section (p : X.PureDim n) {f : X.Form} (tr : f.Transversal) (hh : X.VeryAmple f.deg) (pos : 0 < c) (square : x * x = c • logLine f.deg ^ n)
    (zx : pull (X.cutMap (.span {f.val})) x = 0) (z : pull ((Map.id T).prodMap (X.cutMap (.span {f.val}))) φ = 0) : IsCov (φᵀ ⊚ φ) := by
  obtain ⟨N, s, hs⟩ := X.exists_span_deg (f.deg + f.deg)
  obtain ⟨K, _, _, _, _, _, ⟨F⟩⟩ := exists_generic k R (Fin N)
  have := F.emb.isHard
  have := Infinite.of_injective _ (algebraMap k K).injective
  obtain ⟨D, ef, eQ⟩ := exists_double hs (var k K)
  have := tr.isSmooth_cover hh hs (Variables.of_isFractionRing k K (Fin N)).indep D ef eQ
  have S := semilinear K F.emb
  have gX := ground_extend K X
  have gT := ground_extend K T
  obtain ⟨E, ψ, H⟩ := exists_lift_cover F.rational tr hh hs D ef eQ z
  have cov := isCov_map (isProj_odd D) (isCov_generic F.rational tr hh hs D ef eQ p pos square zx) E.emb
  rw [odd, map_smul, map_sub, map_Δ, map_graph, ← odd] at cov
  refine ((cov.conj ψᵀ).smul zero_le_two).of_imitates_change gT (E.emb.toOpHom.comp F.emb.toOpHom)
    (fun c => (congrArg E.emb (S c)).trans (E.emb.commutes' _)) fun G => ?_
  replace H := H G 1
  rw [ClassSpace.map_one, pull_one, mult_one, mult_one, Δ_comp, Δ_comp, ← change_transpose gT gX S, ← change_comp gT gX gT S, change_dot (gT.prod gT) S,
    up, map_change ((gT.prod gT).changes _ S)] at H
  rw [dot_comm, ← H, transpose_transpose, map_smul, smul_apply, smul_eq_mul, dot_comm]
  rfl

theorem isCov_of_positive (p : X.PureDim n) (hh : X.VeryAmple g) (pos : 0 < c) (square : x * x = c • logLine g ^ n) (zx : logLine g * x = 0)
    (z : mult (logLine g) ⊚ φ = 0) : IsCov (φᵀ ⊚ φ) := by
  obtain ⟨N, s, hs⟩ := X.exists_span_deg g
  obtain ⟨K, _, _, _, _, _, ⟨F⟩⟩ := exists_generic k R (Fin N)
  have v := Variables.of_isFractionRing k K (Fin N)
  have := F.emb.isHard
  have := Infinite.of_injective _ (algebraMap k K).injective
  let f : (X.extend K).Form := ⟨_, ∑ a, var k K a • (X.extendMap K).ring (s a),
    sum_mem fun a _ => Submodule.smul_mem _ _ ((X.extendMap K).map_mem (hs.le (Submodule.subset_span ⟨a, rfl⟩)))⟩
  have tr := hh.transversal_generic hs v.indep f rfl
  have S := semilinear K F.emb
  have gX := ground_extend K X
  have gT := ground_extend K T
  have log : change (X.extendMap K) F.emb.toRingHom (logLine g) = logLine f.deg := change_logLine gX S g
  refine .of_change gT F.emb.toOpHom S ?_
  rw [change_comp gT gX gT S, change_transpose gT gX S]
  refine isCov_of_section (p.extend K) tr (hh.extend K) pos (change_square (i := F.emb) square) ?_ <|
    pull_section v F.rational hh.generated hs tr rfl (by rw [← log, ← change_mult gX S, ← change_comp gT gX gX S, z, map_zero])
  have := tr.isSmooth
  have gP := (ground_extend K (space k (Fin (0 + 1)))).changes F.emb.toRingHom S
  have := pull_section (T := space k (Fin (0 + 1))) v F.rational hh.generated hs tr rfl (φ := 1 ⊠ change (X.extendMap K) F.emb.toRingHom x)
    (by rw [comp_box, app_mult, ← log, ← change_mul (gX.changes _ S), zx, map_zero, map_zero])
  replace := congr(push (snd ..) $this)
  rwa [pull_box, push_snd_box, pull_id, ← change_one gP, chi_change gP, ← pow_zero (logLine (1 : ℤ)), space_chi, one_smul, map_zero] at this

omit [Infinite k] [IsHard (lin R)] in
theorem logLine_pow (p : X.PureDim n) (g : X.G) : (logLine g : ClassSpace X R) ^ (n + 1) = 0 := by
  rw [← mul_one (_ ^ _), ← chern_pow_eq_mul, chern_pow _ (Nat.lt_succ_of_le (dim_le_iff.2 p.dim_le))]; rfl

theorem isCov_of_polarises (p : X.PureDim (2 * m)) (hg : X.Polarises g) (z : mult (logLine g) ⊚ φ = 0) : IsCov ((-1 : ℝ) ^ m • φᵀ ⊚ φ) := by
  obtain ⟨W, _, _, h, s, q, hh, zs, ss⟩ : ∃ (W : Variety k) (_ : W.Projective) (_ : W.IsSmooth) (h : W.G) (s : ClassSpace W R), W.PureDim (2 * m) ∧ W.Polarises h ∧
      logLine h * s = 0 ∧ chi (s * s) = (-1) ^ m * (m + 1) := by
    let P := space k (Fin (m + 1))
    have pol := (ordinary_space k (Fin (m + 1))).polarises
    obtain ⟨s, a, b⟩ := singlet (a := pull (P.fst P) (logLine (1 : ℤ))) (b := pull (P.snd P) (logLine (1 : ℤ))) (x := (1 : ClassSpace _ R)) (n := m)
      (by rw [← pull_pow, space_pow, map_zero, zero_mul]) (by rw [← pull_pow, space_pow, map_zero])
    refine ⟨P.prod P, inferInstance, inferInstance, _, s, two_mul m ▸ (pureDim_space_fin k m).prod (pureDim_space_fin k m), pol.prod pol, ?_, ?_⟩
    · rw [logLine_prod (X := P) (Y := P) (1 : ℤ) (1 : ℤ)]; simpa [cross_eq_mul] using a
    · rw [b, one_mul, mul_one, ← pull_pow, ← pull_pow, ← cross_eq_mul, map_zsmul, chi_box, space_chi]; simp
  obtain ⟨N, very, pos⟩ := ((hg.prod hh).eventually_veryAmple.and (Filter.eventually_gt_atTop 0)).exists
  have log : logLine (X := X.prod W) (g, h) = pull (X.fst W) (logLine g : ClassSpace X R) + pull (X.snd W) (logLine h) := by simp [logLine_prod, cross_eq_mul]
  have a : pull (X.fst W) (logLine g : ClassSpace X R) ^ (2 * m + 1) = 0 := by rw [← pull_pow, logLine_pow p, map_zero]
  have b : pull (X.snd W) (logLine h : ClassSpace W R) ^ (2 * m + 1) = 0 := by rw [← pull_pow, logLine_pow q, map_zero]
  obtain ⟨x, zx, square⟩ := singlet (x := 1) ((mul_one _).trans a) b
  have choose := Nat.choose_pos (Nat.le_add_right (2 * m) (2 * m))
  have := isCov_of_positive (φ := mult (pull (X.snd W) s) ⊚ (graph (X.fst W))ᵀ ⊚ φ) (x := x) (p.prod q) very
    (c := (2 * m + 1) / (N ^ (2 * m + 2 * m) * (2 * m + 2 * m).choose (2 * m))) (by positivity) ?_ (by rw [logLine_nsmul, smul_mul_assoc, log, zx, smul_zero]) ?_
  · have e := congr($(mult_push (pull (X.snd W) (s * s)) (X.fst W)) ⊚ φ)
    rw [push_fst_pull_snd, ss] at e
    simp only [transpose_comp, transpose_mult, transpose_transpose, pull_mul, mult_mul, CorrespondenceSpace.comp_assoc] at this e
    rw [← e] at this
    convert this.smul (r := (m + 1)⁻¹) (by positivity) using 1
    simp [smul_smul, mul_comm ((-1 : ℝ) ^ m), Nat.cast_add_one_ne_zero]
  · rw [logLine_nsmul, smul_pow, log, add_pow, Finset.sum_eq_single_of_mem (2 * m) (by simp) fun i _ ne => ne.lt_or_gt.elim
      (fun l => by rw [pow_eq_zero_of_le (by omega) b]; simp) fun l => by rw [pow_eq_zero_of_le l a]; simp, square, Nat.add_sub_cancel, one_mul, mul_one]
    generalize pull (X.fst W) (logLine g : ClassSpace X R) ^ (2 * m) * _ = y
    rw [← nsmul_eq_mul' y, ← Int.cast_smul_eq_zsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    exact congrArg (· • y) (by simp [field])
  · have := congr($(mult_comp_graph (logLine g : ClassSpace X R) (X.fst W))ᵀ ⊚ φ)
    simp only [transpose_comp, transpose_mult, CorrespondenceSpace.comp_assoc, z, map_zero] at this
    rw [logLine_nsmul, ← CorrespondenceSpace.comp_assoc, ← mult_mul, smul_mul_assoc, log, add_mul, ← pull_mul, zs, map_zero, add_zero, mul_comm, ← smul_mul_assoc, mult_mul,
      CorrespondenceSpace.comp_assoc, ← this, map_zero]

end Spread

theorem isCov_primitive (hd : X.PureDim (2 * m)) (hg : X.Ample g) (z : mult (logLine g) ⊚ φ = 0) : IsCov ((-1 : ℝ) ^ m • φᵀ ⊚ φ) := by
  have e : φᵀ ⊚ φ = φᵀ ⊚ mult (∑ c : X.Component, push (X.cutMap c.1.ideal) 1) ⊚ φ := by
    rw [(Finset.sum_congr rfl fun c _ => push_cutMap_one R _).trans (idempotents_components X R).complete]; simp
  simp only [e, map_sum, sum_apply, Finset.smul_sum, mult_push]
  refine .sum fun c _ => ?_
  let f := X.cutMap c.1.ideal
  have : IsDomain (X.cut c.1.ideal).A := Ideal.Quotient.isDomain _
  have pol := (hg.comap f Function.surjective_id).polarises fun a t => by
    obtain ⟨s, m, n⟩ := c.1.exists_form
    obtain ⟨r, e⟩ := t _ (Ideal.mem_map_of_mem f.ring m)
    exact (mul_eq_zero.1 e).resolve_left (pow_ne_zero r (mt Ideal.Quotient.eq_zero_iff_mem.1 n)) ▸ zero_mem _
  simpa using Spread.isCov_of_polarises (φ := (graph f)ᵀ ⊚ φ) (hd _ c.2 ▸ c.1.pureDim_cut) pol
    (by simpa [z] using congr($(mult_comp_graph (logLine g : ClassSpace X R) f)ᵀ ⊚ φ).symm)

end GaussianCohomology
