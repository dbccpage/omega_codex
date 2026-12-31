import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.AngularBumps
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.MeanVanishing
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.LeafDeterminant

namespace FormsAsCovers.Infinity.Phase
open Grand.Limit hiding Tame
open FormsAsCovers.Graph Set Filter Topology Patch Patch.Fn
open Complex (I normSq)
open scoped ContDiff ComplexConjugate

variable {d k : ℕ}

theorem flat_sectorialHarmonic {w σ : Point k → ℂ} {x} (q : IsQuat w σ) (ne : normSq (w x) + normSq (σ x) ≠ 0) (γ) :
    FlatAt x fun y => sectorialHarmonic γ (w y) (normSq (w y) + normSq (σ y)) := by
  obtain ⟨J, C, a, b, s, add, mul, inv, out⟩ := q.exists_rules x
  rw [Complex.normSq_apply] at ne
  have i := inv (add (add (mul a a) (mul b b)) s) ne
  have ii := mul i i
  have u := add (mul a a) (mul (C (-1)) (mul b b))
  have v := mul a b
  obtain ⟨N, e⟩ : ∃ N, (w x).re * (w x).re + (w x).im * (w x).im + normSq (σ x) = N := ⟨_, rfl⟩
  rw [e] at ne
  refine out (mul (add (mul (C γ.re) (add (mul u u) (mul (C (-4)) (mul v v)))) (mul (C (-4 * γ.im)) (mul u v))) (mul i (mul ii ii))) ?_ fun y => ?_
  · simp only [e]; rw [eq_sub_of_add_eq' e]; field_simp; ring
  · simp only [sectorialHarmonic, ← Complex.normSq_apply, div_eq_mul_inv, ← inv_pow]
    exact congrArg₂ _ (by simp [pow_succ]; ring) (by ring)

variable {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} {Z : Sheet k A} {i j : Fin k} {W : P → ℂ}

variable (Z W) in
def AgreesFar : Prop := ∀ ε > 0, ∃ D, IsVertical (fib A) D ∧
  ∀ p ∈ Z.S, ε ≤ ‖detAt (Z.pt p) ^ 4 - W p‖ → -(fib A p * Real.log ‖(matrices (Z.pt p)).2‖) ≤ D p

variable (Z W) in
structure IsPhase : Prop where
  modulus {p} : p ∈ Z.S → ‖W p‖ = ‖detAt (Z.pt p)‖ ^ 4
  flat (γ) : ∀ ε > 0, ∃ U ∈ units P, ∀ p ∈ Z.S, |(γ * W p).re / (normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p))) ^ 5 - U p / fib A p| ≤ ε
  far : AgreesFar Z W

variable (X : Z.Affine i j)
local notation "𝒮" => Function.support (DFunLike.coe (Region.cut (Sheet.Affine.region X)))

theorem det_poly : (fun p => detAt (Z.pt p)) ∈ OnC X.polys 𝒮 := by
  have w : (fun p => (Z.pt p).1 i j) ∈ OnC X.polys 𝒮 := ⟨⟨X.region.a, Algebra.subset_adjoin (by simp), fun p m => (X.g_eq (X.pos m) i j).1⟩,
    X.region.b, Algebra.subset_adjoin (by simp), fun p m => (X.g_eq (X.pos m) i j).2⟩
  have g (a b : Fin k) : (fun p => (Z.pt p).1 a b) ∈ OnC X.polys 𝒮 :=
    onC_congr (add_mem (X.on_poly (X.label_mem a b)) (mul_mem (X.on_poly (X.ratio_mem a b)) w)) le_rfl fun _ _ => sub_add_cancel ..
  exact onC_congr (sum_mem (t := .univ) fun (σ : Equiv.Perm (Fin k)) _ => zsmul_mem (prod_mem (t := .univ) fun a _ => g (σ a) a) σ.sign) le_rfl
    fun p _ => by simp [detAt, Matrix.det_apply']

theorem IsPhase.vanishes (h : IsPhase Z W) {γ : ℂ} (o : ‖γ‖ = 1) :
    IsLimitOfFlatFunctions X.region fun p => (γ * (detAt (Z.pt p) ^ 4 - W p)).re / (normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p))) ^ 5 := by
  obtain ⟨⟨f, -, hf⟩, g, -, hg⟩ := X.det_mem
  have mem {p} (m : X.region.cut p ≠ 0) := (X.mem (X.pos m)).1
  have big {p} (m : p ∈ Z.S) : 4⁻¹ ≤ normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) := by
    grw [← Complex.normSq_nonneg (detSigma _), ← Complex.sq_norm, ← Z.label m]; norm_num
  have lip {p} (m : p ∈ Z.S) (v) : |(γ * v).re / (normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p))) ^ 5| ≤ ‖v‖ * 1024 := by
    rw [abs_div, abs_pow, abs_of_nonneg (le_trans (by simp) (big m))]
    grw [← big m, Complex.abs_re_le_norm]; norm_num [o]; linarith
  have top {p} (m : p ∈ 𝒮) : ‖detAt (Z.pt p)‖ ^ 4 ≤ ‖f‖ ^ 2 := by grw [← f.abs_le p, hf p m]; simp [← Complex.sq_norm, ← pow_mul]
  constructor
  · intro ε pε
    obtain ⟨v, -, hv⟩ := on_comp (A := A) (S := 𝒮) (φ := fun p => f p + g p) ⟨f + g, trivial, fun _ _ => rfl⟩ (c := 4⁻¹) (by norm_num)
      (fun p m => by rw [hf p m, hg p m]; exact big (mem m)) (F := (·⁻¹)) fun t p => contDiffAt_inv _ p.ne'
    obtain ⟨r, -, hr⟩ := (Subalgebra.smul_mem _ (pow_mem (det_poly X) 4) γ).1
    have hw (p) (m : p ∈ 𝒮) : (r * v ^ 5) p = sectorialHarmonic γ (detAt (Z.pt p)) (normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p))) := by
      simp [sectorialHarmonic, hv p m, hr p m, hf p m, hg p m, div_eq_mul_inv]
    generalize r * v ^ 5 = w at hw
    have fw : X.region.Flat w := X.flat' (h := fun x => sectorialHarmonic γ (detAt x) (normSq (detAt x) + normSq (detSigma x))) (fun c d o x => by
        rw [norm_mul] at o
        simp [detAt, detSigma, rescale, Matrix.mulVec_smul, ← Complex.sq_norm, ← mul_assoc, o, mul_comm ‖d‖])
      (fun x _ ne => flat_sectorialHarmonic isQuat_det (add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 ne) (Complex.normSq_nonneg _)).ne' γ) hw
    obtain ⟨U, hU, near⟩ := h.flat γ ε pε
    obtain ⟨u, hu⟩ := exists_fn_eq_clip_div_fib (A := A) (.of_unit hU) (B := ε + ‖f‖ ^ 2 * 1024) (by positivity)
    replace hu (p) (m : p ∈ 𝒮) : u p = U p / fib A p := (hu p).trans <| clamp_eq_self_of_abs_le <| by
      have a := _root_.abs_le.1 (near p (mem m))
      have b := _root_.abs_le.1 (lip (mem m) (W p))
      rw [_root_.abs_le]
      constructor <;> linarith [top m, h.modulus (mem m)]
    refine ⟨w - u, fun δ pδ y v sub => ?_, fun p m => ?_⟩
    · rw [map_sub, mul_sub, sub_mul, map_sub, fw δ pδ y v sub, kl_apply u,
        kl_mul_cl u.divisor (.of_unit hU) fun p l ne => by rw [hu p (sub p ne).1, mul_div_cancel₀ _ l.ne'], cl_unit hU]; simp
    · have m : p ∈ 𝒮 := by simp [m]
      rw [Fn.sub_apply, hu p m, hw p m, sectorialHarmonic, mul_sub, Complex.sub_re, ← abs_neg]
      exact le_of_eq_of_le (congrArg _ (by ring)) (near p (mem m))
  intro ε pε
  obtain ⟨D, v, le⟩ := h.far (ε / 1024) (by positivity)
  obtain ⟨M, one, hM⟩ : ∃ M ≥ (1 : ℝ), ∀ p ∈ 𝒮, ‖(matrices (Z.pt p)).2‖ ≤ M * ‖Z.u i j p‖ := by
    obtain ⟨M, o, H⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun a => eventually_all.2 fun b => eventually_ge_atTop (‖X.ra a b‖ + ‖X.rb a b‖))).exists
    refine ⟨M, o, fun p m => ?_⟩
    simp (disch := positivity) only [pi_norm_le_iff_of_nonneg]
    refine fun a b => (div_le_iff₀ (norm_pos_iff.2 (X.mem (X.pos m)).2)).1 ?_
    grw [← norm_div, Complex.norm_le_abs_re_add_abs_im, ← H a b, ← Fn.abs_le _ p, ← Fn.abs_le _ p]; simp only [X.r_eq (X.pos m)]; rfl
  have pM := Real.log_nonneg one
  refine ⟨fun p => 2 * D p + 2 * Real.log M * fib A p,
    ⟨v.1, v.2, (v.divisor.const_mul _).add (v.1.isDivisor.const_mul _), fun p => ?_, fun y => ?_⟩, fun p m l => ?_⟩
  · have : 0 ≤ D p := v.nonneg p
    have := fib_nonneg A p
    dsimp; positivity
  · rw [cl_add, cl_mul, cl_mul]; simp only [add_mul, smul_mul_assoc, map_add, map_smul, v.eq, Region.isVertical_fib.eq]; simp
  replace m : p ∈ 𝒮 := by simp [m]
  have pu := norm_pos_iff.2 (X.mem (X.pos m)).2
  rw [show X.region.s p = _ from X.s_eq (X.pos m), ← Complex.sq_norm (Z.u i j p), Real.log_pow]
  have h₁ := Real.log_le_log (pu.trans_le ((norm_le_pi_norm ((matrices (Z.pt p)).2 i) j).trans (norm_le_pi_norm _ i))) (hM p m)
  rw [Real.log_mul (by positivity) pu.ne'] at h₁
  push_cast
  linarith [le p (mem m) (by linarith [l.trans (lip (mem m) _)]), mul_le_mul_of_nonneg_left h₁ (fib_nonneg A p)]

theorem IsPhase.volume_eq_zero (h : IsPhase Z W) {δ : ℝ} (eδ : Z.δ = 20 * δ) : ∀ (u : Fn A), ∀ η > 0, (∀ p, 0 ≤ u p) →
    (∀ p, u p ≠ 0 → p ∈ Z.S ∧ offset (Z.pt p) ≤ δ ∧ ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖ ∧ ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖ ∧
      η ≤ normSq (Z.u i j p) ∧ η ≤ normSq (detAt (Z.pt p) ^ 4 - W p)) → deg (kl u * kl X.s * X.Ω) = 0 := by
  obtain ⟨κ, mκ, c, F, rF, inside, pos, one⟩ := X.exists_window eδ
  have pδ : 0 < δ := by linarith only [Z.δ_pos, eδ]
  intro u η pη nn sub
  obtain ⟨N, mN, hN⟩ := add_mem X.det_mem.1 X.det_mem.2
  obtain ⟨⟨a, ma, ha⟩, b, mb, hb⟩ := pow_mem (det_poly X) 4
  replace one (p ne) := have ⟨a, b, c, d, _⟩ := sub p ne; one p a b c d
  rw [← meet_apply]
  refine meet_eq_zero X.harmonic X.nef (fun t => h.vanishes X (γ := bif t then 1 else -I) (by cases t <;> simp))
    (q := fun t => (2 * ‖u‖ / η) • (N ^ 5 * bif t then a else b))
    (fun t => Subalgebra.smul_mem _ (mul_mem (pow_mem mN 5) (by cases t; exacts [mb, ma])) _) mκ Metric.isOpen_ball (by positivity) inside
    (Metric.mem_ball_self pδ) rF ⟨nn, η, pη, fun p ne => ?_⟩ (fun p ne => (one p ne).1) fun p m => ?_
  · have m : p ∈ 𝒮 := by simp [one p ne]
    exact ⟨m, (sub p ne).2.2.2.2.1.trans (X.s_eq (X.pos m)).ge⟩
  replace m : p ∈ 𝒮 := by simp [m]
  have mS := (X.mem (X.pos m)).1
  have ne : normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 (norm_pos_iff.1 (by linarith [Z.label mS]))) (Complex.normSq_nonneg _)).ne'
  refine le_of_le_of_eq (b := κ p * F (sqDist c (X.region.pt p)) * (‖u‖ / η * normSq (detAt (Z.pt p) ^ 4 - W p))) ?_ (congrArg _ ?_)
  · obtain e | ne := eq_or_ne (u p) 0
    · exact e ▸ mul_nonneg (pos p) (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
    · grw [(one p ne).2, ← (sub p ne).2.2.2.2.2, one_mul, div_mul_cancel₀ _ pη.ne']; exact le_of_abs_le (u.abs_le p)
  have same : normSq (W p) = normSq (detAt (Z.pt p) ^ 4) := by simp only [← Complex.sq_norm, h.modulus mS, norm_pow]
  rw [Complex.normSq_apply, Complex.normSq_apply] at same
  simp [Complex.normSq_apply (_ - _), ha p m, hb p m, hN p m]
  field_simp; linear_combination ‖u‖ * same

end FormsAsCovers.Infinity.Phase
