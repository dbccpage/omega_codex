import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.NumericallyTrivial
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section

namespace FormsAsCovers.Infinity.Patch

open Grand.Limit hiding Tame
open FormsAsCovers.Graph Set Filter Topology Fn
open Complex (I normSq)
open scoped ContDiff ComplexConjugate

variable {d k : ℕ} {P : Type} [Meets d P] [TopologicalSpace P] [DiscreteTopology P] {A : units P} {Z : Sheet k A} {i j : Fin k}

theorem zonal_sub {a b a' b' : ℝ} (e : a' + b' = a + b) (ne : a + b ≠ 0) :
    zonal false a' b' - zonal false a b = (b - b') * (2 / (a + b) ^ 3) ∧
      zonal true a' b' - zonal true a b = (b - b') * (6 / (a + b) ^ 4 * ((a - b') / (a + b))) := by
  simp only [zonal, e]; rw [eq_sub_of_add_eq e]; constructor <;> field_simp <;> ring

variable (Z) in
structure Sheet.IsBase (a b : P → ℝ) : Prop where
  nonneg {p} : p ∈ Z.S → 0 ≤ a p ∧ 0 ≤ b p
  length {p} : p ∈ Z.S → a p + b p = normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p))
  flat (t) : ∀ ε > 0, ∃ U ∈ units P, ∀ p ∈ Z.S, |zonal t (a p) (b p) - U p / fib A p| ≤ ε
  boundary : ∃ D, IsVertical (fib A) D ∧ ∀ p ∈ Z.S, b p * -(fib A p * Real.log ‖(matrices (Z.pt p)).2‖) ≤ D p

namespace Sheet.Affine

variable (X : Z.Affine i j)

def Ω : Graph.Cycle P := (∏ a ∈ Finset.univ.erase i, kl (X.ra a j ^ 2)) * ∏ b ∈ Finset.univ.erase j, kl (X.ra i b ^ 2)

def polys : Subalgebra ℝ (Fn A) := Algebra.adjoin ℝ ({X.region.a, X.region.b, X.region.s} ∪ X.region.consts X.Ω : Set (Fn A))

local notation "𝒞" => Region.consts (region X) (Ω X)
local notation "𝒮" => Function.support (DFunLike.coe (Region.cut (region X)))
local notation "𝒫" => polys X

theorem region_flat_ratio (a b) : X.region.Flat (X.ra a b) := flat_ratio 1 a b 1 fun p l => by simp [X.r_eq l]

theorem nef (δ) (p : δ > 0) : NefOn A (X.region.above δ) X.Ω := by
  have (s : Finset (Fin k)) (a b : Fin k → Fin k) {y} (n : NefOn A (X.region.above δ) y) :
      NefOn A (X.region.above δ) ((∏ t ∈ s, kl (X.ra (a t) (b t) ^ 2)) * y) := by
    induction s using Finset.cons_induction with
    | empty => simpa
    | cons t s m ih => rw [Finset.prod_cons, mul_assoc]; exact ih.mul_sq (X.region_flat_ratio _ _ δ p)
  have h := this (Finset.univ.erase j) (fun _ => i) id (nefOn_of_nef .one)
  rw [mul_one] at h
  exact this _ id (fun _ => j) h

theorem mem_consts {f} (h : ∀ κ, X.region.Cutoff κ → lap κ X.Ω f = 0 ∧ lap κ X.Ω (f ^ 2) = 0) : f ∈ 𝒞 :=
  Algebra.mem_iInf.2 fun ⟨κ, c⟩ => have ⟨δ, p, sub⟩ := c.sub; (X.nef δ p).mem_constants c.nonneg sub (h κ c).1 (h κ c).2

theorem mem_of_on {φ : P → ℝ} {f : Fn A} (h : φ ∈ AgreeingOnSubalgebra 𝒞 𝒮) (e : ∀ p, 0 < X.χ p → f p = φ p) : f ∈ 𝒞 := by
  obtain ⟨g, m, e'⟩ := h
  refine Algebra.mem_iInf.2 fun ⟨κ, c⟩ h => DFunLike.ext _ _ fun u => ?_
  obtain ⟨δ, -, sub⟩ := c.sub
  replace e (p ne) := (e p (X.pos (sub p ne).1)).trans (e' p (sub p ne).1).symm
  have := DFunLike.congr_fun (Algebra.mem_iInf.1 m ⟨κ, c⟩ h) u
  simp only [Dist.smul_apply, lap_apply] at this ⊢
  rw [meet_comm, meet_congr X.Ω (u := κ * u) (g := g * h) fun p ne => by simp [e p (left_ne_zero_of_mul ne)], meet_comm, this]
  congr 1; ext p
  by_cases z : κ p = 0 <;> simp [z, e]

theorem ratio_mem (a b) : (fun p => Z.u a b p / Z.u i j p) ∈ OnC 𝒞 𝒮 := by
  have key (a b) (h : a = i ∧ b = j ∨ kl (X.ra a b ^ 2) ∣ X.Ω) : (fun p => Z.u a b p / Z.u i j p) ∈ OnC 𝒞 𝒮 := by
    obtain h | ⟨y, e⟩ := h
    · exact onC_congr (one_mem _) le_rfl fun p m => by simp [h, X.mem (X.pos m)]
    have z {κ} (c : X.region.Cutoff κ) : lap κ X.Ω (X.ra a b ^ 2) = 0 := DFunLike.ext _ _ fun u => by
      obtain ⟨δ, p, sub⟩ := c.sub
      rw [lap_apply, meet_comm, meet_apply, e, Dist.zero_apply]
      simpa only [mul_assoc] using (X.region_flat_ratio a b δ p).sq_sq y (κ * u) fun p ne => sub p (left_ne_zero_of_mul ne)
    refine ⟨⟨X.ra a b, X.mem_consts fun κ c => ⟨(X.region_flat_ratio a b).lap c _, z c⟩, fun p m => (X.r_eq (X.pos m) a b).1⟩,
      X.rb a b, X.mem_consts fun κ c => ⟨(flat_ratio (-I) a b 1 fun p l => by simp [X.r_eq l]).lap c _, ?_⟩, fun p m => (X.r_eq (X.pos m) a b).2⟩
    have h : X.region.Flat (X.ra a b ^ 2 - X.rb a b ^ 2) := flat_ratio 1 a b 2 fun p l => by simp [X.r_eq l, sq]
    have := h.lap c X.Ω
    rwa [map_sub, z c, zero_sub, neg_eq_zero] at this
  refine onC_congr (mul_mem (key a j ((em (a = i)).imp (⟨·, rfl⟩) fun ne => ?_)) (key i b ((em (b = j)).imp (⟨rfl, ·⟩) fun ne => ?_))) le_rfl fun p m => ?_
  · exact (Finset.dvd_prod_of_mem (fun a => kl (X.ra a j ^ 2)) (by simpa)).mul_right _
  · exact (Finset.dvd_prod_of_mem (fun b => kl (X.ra i b ^ 2)) (by simpa)).mul_left _
  · obtain ⟨a, b⟩ := mul_ne_zero_iff.1 (X.mem (X.pos m)).2
    simp only [Pi.mul_apply, Sheet.u]; field_simp

theorem label_mem (a b) : (fun p => (Z.pt p).1 a b - Z.u a b p / Z.u i j p * (Z.pt p).1 i j) ∈ OnC 𝒞 𝒮 := by
  suffices ∀ c : ℂ, (fun p => (c * ((Z.pt p).1 a b - Z.u a b p / Z.u i j p * (Z.pt p).1 i j)).re) ∈ AgreeingOnSubalgebra 𝒞 𝒮 from
    ⟨on_congr (this 1) le_rfl (by simp), on_congr (this (-I)) le_rfl (by simp)⟩
  intro c
  have ma := X.mem_of_on (X.ratio_mem a b).1 fun p l => (X.r_eq l a b).1
  have mb := X.mem_of_on (X.ratio_mem a b).2 fun p l => (X.r_eq l a b).2
  obtain ⟨g, r, t, mr, mt, e⟩ : ∃ g r t : Fn A, r ∈ 𝒞 ∧ t ∈ 𝒞 ∧ ∀ p, 0 < X.χ p →
      (c * (Z.pt p).1 a b).re = g p ∧ c * (Z.u a b p / Z.u i j p) = ⟨r p, t p⟩ :=
    ⟨c.re • X.ga a b - c.im • X.gb a b, _, _, sub_mem (Subalgebra.smul_mem _ ma c.re) (Subalgebra.smul_mem _ mb c.im),
      add_mem (Subalgebra.smul_mem _ mb c.re) (Subalgebra.smul_mem _ ma c.im), fun p l => by simp [X.g_eq l, X.r_eq l, Complex.ext_iff]⟩
  refine ⟨g - r * X.region.a + t * X.region.b, X.mem_consts fun κ cut => ?_, fun p m => ?_⟩
  swap
  · dsimp only
    rw [mul_sub, ← mul_assoc, Complex.sub_re, (e p (X.pos m)).1, (e p (X.pos m)).2]; simp [region, X.g_eq (X.pos m)]; ring
  replace mr : ∀ f, lap κ X.Ω (r * f) = _ := Algebra.mem_iInf.1 mr ⟨κ, cut⟩
  replace mt : ∀ f, lap κ X.Ω (t * f) = _ := Algebra.mem_iInf.1 mt ⟨κ, cut⟩
  have h (f m) := (X.harmonic f m).lap cut X.Ω
  simp only [List.forall_mem_cons] at h
  have f₀ : X.region.Flat g := flat_axial c a b (fun a _ => a) (fun q x => q.flat_harmonic x _ List.mem_cons_self) fun p l => (e p l).1.symm
  have f₁ : X.region.Flat (2 * (g * g) - (r * r + t * t) * X.s) := flat_product c c a b a b fun p l => by simp only [e p l]; simp
  have f₂ : X.region.Flat (2 * (g * X.region.a) - r * X.s) := flat_product c 1 a b i j fun p l => by
    simp only [e p l]; simp [region, X.g_eq l, X.mem l]
  have f₃ : X.region.Flat (2 * (g * X.region.b) + t * X.s) := flat_product c (-I) a b i j fun p l => by
    simp only [e p l]; simp [region, X.g_eq l, X.mem l]
  refine ⟨by simp [mr, mt, h.1, h.2.1, f₀.lap cut], Dist.cancel 2 ?_⟩
  have add {f g : Fn A} (a : lap κ X.Ω f = 0) (b : lap κ X.Ω g = 0) : lap κ X.Ω (f + g) = 0 := by simp [a, b]
  have R {f : Fn A} (m : ℤ) (a : lap κ X.Ω f = 0) : lap κ X.Ω (m • (r * f)) = 0 := by rw [map_zsmul, mr, a]; simp
  have T {f : Fn A} (m : ℤ) (a : lap κ X.Ω f = 0) : lap κ X.Ω (m • (t * f)) = 0 := by rw [map_zsmul, mt, a]; simp
  rw [← map_nsmul, smul_zero, ← add (add (add (f₁.lap cut _) (R (-2) (f₂.lap cut _))) (T 2 (f₃.lap cut _)))
    (add (R (-4) (T 1 h.2.2.1)) (add (R 1 (R 1 h.2.2.2.1)) (T 1 (T 1 h.2.2.2.2.1))))]
  congr 1; simp only [region]; ring

theorem on_poly {φ : P → ℂ} (h : φ ∈ OnC 𝒞 𝒮) : φ ∈ OnC 𝒫 𝒮 :=
  ⟨h.1.imp fun _ m => ⟨Algebra.subset_adjoin (.inr m.1), m.2⟩, h.2.imp fun _ m => ⟨Algebra.subset_adjoin (.inr m.1), m.2⟩⟩

theorem det_mem : (fun p => normSq (detAt (Z.pt p))) ∈ AgreeingOnSubalgebra 𝒫 𝒮 ∧ (fun p => normSq (detSigma (Z.pt p))) ∈ AgreeingOnSubalgebra 𝒫 𝒮 := by
  have w : (fun p => (Z.pt p).1 i j) ∈ OnC 𝒫 𝒮 := ⟨⟨X.region.a, Algebra.subset_adjoin (by simp), fun p m => (X.g_eq (X.pos m) i j).1⟩,
    X.region.b, Algebra.subset_adjoin (by simp), fun p m => (X.g_eq (X.pos m) i j).2⟩
  have s : (fun p => normSq (Z.u i j p)) ∈ AgreeingOnSubalgebra 𝒫 𝒮 := ⟨X.region.s, Algebra.subset_adjoin (by simp), fun p m => X.s_eq (X.pos m)⟩
  have g (a b : Fin k) : (fun p => (Z.pt p).1 a b) ∈ OnC 𝒫 𝒮 :=
    onC_congr (add_mem (X.on_poly (X.label_mem a b)) (mul_mem (X.on_poly (X.ratio_mem a b)) w)) le_rfl fun _ _ => sub_add_cancel ..
  have det (M : P → Matrix (Fin k) (Fin k) ℂ) (h : ∀ a b, (M · a b) ∈ OnC 𝒫 𝒮) : (fun p => (M p).det) ∈ OnC 𝒫 𝒮 :=
    onC_congr (sum_mem (t := .univ) fun (σ : Equiv.Perm (Fin k)) _ => zsmul_mem (prod_mem (t := .univ) fun a _ => h (σ a) a) σ.sign) le_rfl
      fun p _ => by simp [Matrix.det_apply']
  have adj (a b : Fin k) := det (fun p => (Matrix.of (Z.pt p).1).updateRow a (Pi.single b 1)) fun a' b' => by
    simp only [Matrix.updateRow_apply]; split_ifs; exacts [Subalgebra.algebraMap_mem _ _, g a' b']
  refine ⟨on_normSq (det _ g), on_congr (mul_mem s (on_normSq (sum_mem (t := .univ) fun b _ => sum_mem (t := .univ) fun a _ =>
    mul_mem (adj a b) (X.on_poly (X.ratio_mem a b))))) le_rfl fun p m => ?_⟩
  have := (X.mem (X.pos m)).2
  simp only [Pi.mul_apply, ← map_mul, Finset.sum_apply, detSigma, dotProduct, Matrix.mulVec, Matrix.adjugate_apply, Finset.mul_sum]
  congr! 3; field_simp; simp only [Sheet.u]; ring

variable {a b : P → ℝ}

theorem vanishes (h : Z.IsBase a b) (t) :
    X.region.Vanishes fun p => zonal t (a p) (b p) - zonal t (normSq (detAt (Z.pt p))) (normSq (detSigma (Z.pt p))) := by
  obtain ⟨⟨f, -, hf⟩, g, -, hg⟩ := X.det_mem
  have mem {p} (m : X.region.cut p ≠ 0) := (X.mem (X.pos m)).1
  have big {p} (m : p ∈ Z.S) : 4⁻¹ ≤ normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) := by
    grw [← Complex.normSq_nonneg (detSigma _), ← Complex.sq_norm, ← Z.label m]; norm_num
  have lip {p} (m : p ∈ Z.S) : |zonal t (a p) (b p) - zonal t (normSq (detAt (Z.pt p))) (normSq (detSigma (Z.pt p)))| ≤
      (normSq (detSigma (Z.pt p)) + b p) * 1536 := by
    have l := big m
    have p₁ := Complex.normSq_nonneg (detAt (Z.pt p))
    have p₂ := Complex.normSq_nonneg (detSigma (Z.pt p))
    obtain ⟨p₃, p₄⟩ := h.nonneg m
    have pN := lt_of_lt_of_le (show (0 : ℝ) < 4⁻¹ by norm_num) l
    obtain ⟨e₁, e₂⟩ := zonal_sub (h.length m) pN.ne'
    cases t <;> simp only [e₁, e₂] <;> rw [abs_mul] <;> refine mul_le_mul (abs_sub_le_of_nonneg_of_le p₂ (by linarith) p₄ (by linarith)) ?_ (abs_nonneg _) (by positivity)
    · grw [abs_of_pos (by positivity), ← l]; norm_num
    · grw [abs_mul, abs_of_pos (by positivity), abs_div, abs_of_pos pN,
        div_le_one_of_le₀ (abs_sub_le_of_nonneg_of_le p₁ (by linarith) p₄ (by linarith [h.length m])) pN.le, ← l]; norm_num
  constructor
  · intro ε pε
    have mN := on_comp (A := A) (S := 𝒮) (φ := fun p => f p + g p) ⟨f + g, trivial, fun _ _ => rfl⟩ (c := 4⁻¹) (by norm_num)
      (fun p m => by rw [hf p m, hg p m]; exact big (mem m)) (F := (·⁻¹)) fun t p => contDiffAt_inv _ p.ne'
    obtain ⟨v, -, hv⟩ := mN
    obtain ⟨w, hw⟩ : ∃ w : Fn A, ∀ p ∈ 𝒮, w p = zonal t (f p) (g p) := by
      cases t
      exacts [⟨(f - g) * v ^ 3, fun p m => by simp [zonal, hv p m, div_eq_mul_inv]⟩,
        ⟨(f ^ 2 - 4 * f * g + g ^ 2) * v ^ 5, fun p m => by simp [zonal, hv p m, div_eq_mul_inv]⟩]
    replace hw (p m) := (hw p m).trans (congrArg₂ _ (hf p m) (hg p m))
    have fw : X.region.Flat w := X.flat' (h := fun x => zonal t (normSq (detAt x)) (normSq (detSigma x))) (fun c d o x => by
        rw [norm_mul] at o
        simp [detAt, detSigma, rescale, Matrix.mulVec_smul, ← Complex.sq_norm, ← mul_assoc, o, mul_comm ‖d‖])
      (fun x _ ne => isQuat_det.flat_zonal (add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 ne) (Complex.normSq_nonneg _)).ne' t) hw
    obtain ⟨U, hU, near⟩ := h.flat t ε pε
    obtain ⟨u, hu⟩ := exists_fn_eq_clip_div_fib (A := A) (.of_unit hU) (B := ε + (‖g‖ + (‖f‖ + ‖g‖)) * 1536 + ‖w‖) (by positivity)
    replace hu (p) (m : p ∈ 𝒮) : u p = U p / fib A p := (hu p).trans <| clamp_eq_self_of_abs_le <| by
      have a := _root_.abs_le.1 (near p (mem m))
      have b := _root_.abs_le.1 (lip (mem m))
      have c := _root_.abs_le.1 (w.abs_le p)
      rw [_root_.abs_le]
      constructor <;> linarith [hw p m, hf p m, hg p m, le_of_abs_le (f.abs_le p), le_of_abs_le (g.abs_le p), h.length (mem m), h.nonneg (mem m)]
    refine ⟨u - w, fun δ pδ y v sub => ?_, fun p m => ?_⟩
    · rw [map_sub, mul_sub, sub_mul, map_sub, fw δ pδ y v sub, kl_apply u,
        kl_mul_cl u.divisor (.of_unit hU) fun p l ne => by rw [hu p (sub p ne).1, mul_div_cancel₀ _ l.ne'], cl_unit hU]; simp
    · have m : p ∈ 𝒮 := by simp [m]
      simpa [hu p m, hw p m] using near p (mem m)
  obtain ⟨D, v, le⟩ := h.boundary
  obtain ⟨M, o, hM⟩ : ∃ M ≥ (1 : ℝ), ∀ p ∈ 𝒮, ‖(matrices (Z.pt p)).2‖ ≤ M * ‖Z.u i j p‖ ∧ ‖(Z.pt p).1‖ ≤ M := by
    obtain ⟨M, o, H⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun a => eventually_all.2 fun b =>
      (eventually_ge_atTop (‖X.ra a b‖ + ‖X.rb a b‖)).and (eventually_ge_atTop (‖X.ga a b‖ + ‖X.gb a b‖)))).exists
    refine ⟨M, o, fun p m => ?_⟩
    simp (disch := positivity) only [pi_norm_le_iff_of_nonneg]
    refine ⟨fun a b => (div_le_iff₀ (norm_pos_iff.2 (X.mem (X.pos m)).2)).1 ?_, fun a b => ?_⟩
    · grw [← norm_div, Complex.norm_le_abs_re_add_abs_im, ← (H a b).1, ← Fn.abs_le _ p, ← Fn.abs_le _ p]; simp only [X.r_eq (X.pos m)]; rfl
    · grw [Complex.norm_le_abs_re_add_abs_im, ← (H a b).2, ← Fn.abs_le _ p, ← Fn.abs_le _ p]; simp only [X.g_eq (X.pos m)]; rfl
  obtain ⟨L, pL, hL⟩ := (((isCompact_closedBall 0 M).prod (isCompact_closedBall 0 M)).image
    (f := fun x : (Fin k → Fin k → ℂ) × (Fin k → Fin k → ℂ) => ∑ b, ∑ a, (Matrix.of x.1).adjugate b a * x.2 a b)
    (continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
      ((Continuous.matrix_adjugate continuous_fst).matrix_elem b a).mul (by fun_prop))).isBounded.exists_pos_norm_le
  have pM := Real.log_nonneg o
  refine ⟨fun p => 3072 * D p + 1536 * (L ^ 2 + 2 * (‖f‖ + ‖g‖) * Real.log M) * fib A p,
    ⟨v.1, v.2, (v.divisor.const_mul _).add (v.1.isDivisor.const_mul _), fun p => ?_, fun y => ?_⟩, fun p m => ?_⟩
  · have : 0 ≤ D p := v.nonneg p
    have := fib_nonneg A p
    dsimp; positivity
  · rw [cl_add, cl_mul, cl_mul]; simp only [add_mul, smul_mul_assoc, map_add, map_smul, v.eq, Region.isVertical_fib.eq]; simp
  replace m : p ∈ 𝒮 := by simp [m]
  have pD : 0 ≤ D p := v.nonneg p
  have z := fib_nonneg A p
  obtain l | l := le_total (-(fib A p * Real.log (X.region.s p))) 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) l).trans (by positivity)
  have ne := (X.mem (X.pos m)).2
  have pu := norm_pos_iff.2 ne
  rw [show X.region.s p = _ from X.s_eq (X.pos m), ← Complex.sq_norm (Z.u i j p)] at l ⊢
  have h₁ : ‖detSigma (Z.pt p)‖ ≤ L * ‖Z.u i j p‖ := by
    rw [← div_le_iff₀ pu, ← norm_div]
    refine hL _ ⟨((Z.pt p).1, (Z.u i j p)⁻¹ • (matrices (Z.pt p)).2), by simpa [norm_smul, inv_mul_le_iff₀' pu] using (hM p m).symm, ?_⟩
    simp only [detSigma, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, matrices, Pi.smul_apply, smul_eq_mul]
    congr! 2; ring
  have h₂ := Real.log_le_log (pu.trans_le ((norm_le_pi_norm ((matrices (Z.pt p)).2 i) j).trans (norm_le_pi_norm _ i))) (hM p m).1
  rw [Real.log_mul (by positivity) pu.ne'] at h₂
  have h₃ := Real.negMulLog_le_one_sub_self (sq_nonneg ‖Z.u i j p‖)
  have h₄ : b p ≤ ‖f‖ + ‖g‖ := by linarith [hf p m, hg p m, le_of_abs_le (f.abs_le p), le_of_abs_le (g.abs_le p), h.length (mem m), h.nonneg (mem m)]
  grw [lip (mem m), ← Complex.sq_norm, h₁]
  rw [Real.negMulLog] at h₃
  rw [Real.log_pow] at h₃ ⊢
  push_cast at h₃ ⊢
  linarith [le p (mem m), mul_le_mul_of_nonneg_left h₂ (mul_nonneg (h.nonneg (mem m)).2 z), mul_le_mul_of_nonneg_left h₄ (mul_nonneg pM z),
    mul_le_mul_of_nonneg_left (h₃.trans (sub_le_self _ (sq_nonneg _))) (mul_nonneg (sq_nonneg L) z)]

theorem exists_window {δ : ℝ} (eδ : Z.δ = 20 * δ) : ∃ κ ∈ 𝒞, ∃ (c : ℝ × ℝ) (F : ℝ → ℝ), Radial ((3 * δ) ^ 2) F ∧
    (∀ c' ∈ Metric.ball c δ, ∀ p, κ p ≠ 0 → sqDist c' (X.region.pt p) ≤ (3 * δ) ^ 2 → X.region.cut p = 1) ∧
    (∀ p, 0 ≤ κ p * F (sqDist c (X.region.pt p))) ∧ ∀ p ∈ Z.S, offset (Z.pt p) ≤ δ → ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖ →
      ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖ → X.region.cut p = 1 ∧ κ p * F (sqDist c (X.region.pt p)) = 1 := by
  have pδ : 0 < δ := by linarith [Z.δ_pos]
  obtain ⟨β, sβ, β₀, β₁, β₂⟩ : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ t, 0 ≤ β t) ∧ (∀ t ≤ 2, β t = 1) ∧ ∀ t ≥ 4, β t = 0 :=
    ⟨fun t => Real.smoothTransition (3 - t), Real.smoothTransition.contDiff.comp (by fun_prop), fun _ => Real.smoothTransition.nonneg _,
      fun _ _ => Real.smoothTransition.one_of_one_le (by linarith), fun _ _ => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  have bump {φ : P → ℂ} {f g : Fn A} (m : φ ∈ OnC 𝒞 𝒮) (e : ∀ p, 0 < X.χ p → f p = (φ p).re ∧ g p = (φ p).im) {r : ℝ} (pr : 0 < r) :
      ∃ κ ∈ 𝒞, (∀ p, 0 ≤ κ p) ∧ ∀ p, 0 < X.χ p → (κ p ≠ 0 → ‖φ p‖ ≤ 2 * r) ∧ (‖φ p‖ ≤ 1.21 * r → κ p = 1) := by
    replace e (p : P) (l : 0 < X.χ p) : ((r ^ 2)⁻¹ • (f * f + g * g)) p = (r ^ 2)⁻¹ * normSq (φ p) := by simp [e p l, Complex.normSq_apply, mul_add]
    have m := X.mem_of_on (Subalgebra.smul_mem _ (on_normSq m) (r ^ 2)⁻¹) e
    refine ⟨_, Algebra.mem_iInf.2 fun κ => comp_mem_constants (Algebra.mem_iInf.1 m κ) sβ, fun _ => β₀ _, fun p l => ?_⟩
    rw [Fn.comp_apply, e p l, ← Complex.sq_norm]
    exact ⟨fun ne => le_of_not_ge fun l => ne (β₂ _ ((le_inv_mul_iff₀ (by positivity)).2 (by nlinarith))),
      fun l => β₁ _ ((inv_mul_le_iff₀ (by positivity)).2 (by grw [l]; linarith [sq_nonneg r]))⟩
  let o (a b : Fin k) : ℂ := if a = b then 1 else 0
  choose κ₁ m₁ p₁ h₁ using fun a b => bump (X.ratio_mem a b) (fun p l => X.r_eq l a b) one_pos
  choose κ₂ m₂ p₂ h₂ using fun a b => bump (φ := fun p => (Z.pt p).1 a b - o a b - Z.u a b p / Z.u i j p * ((Z.pt p).1 i j - o i j))
    (f := X.ga a b - C (o a b).re - (X.ra a b * (X.ga i j - C (o i j).re) - X.rb a b * (X.gb i j - C (o i j).im)))
    (g := X.gb a b - C (o a b).im - (X.ra a b * (X.gb i j - C (o i j).im) + X.rb a b * (X.ga i j - C (o i j).re)))
    (onC_congr (sub_mem (add_mem (X.label_mem a b) (Subalgebra.smul_mem _ (X.ratio_mem a b) (o i j))) (Subalgebra.algebraMap_mem _ (o a b)))
      le_rfl fun p _ => by simp; ring) (fun p l => by simp [X.g_eq l, X.r_eq l]) (mul_pos two_pos pδ)
  have off (p) {r : ℝ} (pr : 0 < r) : offset (Z.pt p) ≤ r ↔ (∀ a b, ‖(Z.pt p).1 a b - o a b‖ ≤ r) ∧ ∀ a b, ‖Z.u a b p‖ ≤ r := by
    simp only [offset, Prod.dist_eq, max_le_iff, dist_pi_le_iff pr.le, Pi.zero_apply, dist_zero_right]
    simp only [dist_eq_norm, pi_norm_le_iff_of_nonneg pr.le]; rfl
  have one {p} (l : 1 ≤ X.χ p) : X.region.cut p = 1 := (ramp_nonneg_le_one_spec _ p).2.2.2 (by simp; linarith)
  refine ⟨(2 * X.χ).clampUnitInterval * ∏ a, ∏ b, κ₁ a b * κ₂ a b, X.mem_of_on ⟨∏ a, ∏ b, κ₁ a b * κ₂ a b,
    prod_mem fun a _ => prod_mem fun b _ => mul_mem (m₁ a b) (m₂ a b), fun p m => ?_⟩ fun _ _ => rfl, ((o i j).re, (o i j).im),
    fun t => β (t / (2 * δ ^ 2)), ⟨by fun_prop, fun t l => β₂ _ ((le_div_iff₀ (by positivity)).2 (by nlinarith))⟩, ?_⟩
  · rw [mul_apply, (ramp_nonneg_le_one_spec (2 * X.χ) p).2.2.2 (X.half_lt m).le, one_mul]
  have prod (f : Fin k → Fn A) (p : P) : (∏ a, f a) p = ∏ a, f a p := map_prod (ev p) ..
  simp only [mul_apply, prod]
  refine ⟨fun c m p ne near => ?_, fun p => mul_nonneg (mul_nonneg (ramp_nonneg_le_one_spec _ p).1
    (Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => mul_nonneg (p₁ a b p) (p₂ a b p))) (β₀ _), fun p m near l₁ l₂ => ?_⟩
  · simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies] at ne
    have l : 0 < X.χ p := by simpa using (ramp_nonneg_le_one_spec _ p).2.2.1 ne.1
    have r (a b) := (h₁ a b p l).1 (ne.2 a b).1
    obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 (X.mem l).2
    simp only [sqDist, Region.pt, region, X.g_eq l, X.s_eq l, ← Complex.sq_norm] at near
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at m
    have three {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 ≤ (3 * δ) ^ 2) : |x| ≤ 3 * δ ∧ |y| ≤ 3 * δ ∧ |z| ≤ 3 * δ := by
      refine ⟨?_, ?_, ?_⟩ <;> exact abs_le_of_sq_le_sq (by linarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]) (by positivity)
    obtain ⟨t₁, t₂, t₃⟩ := three near
    have w : ‖(Z.pt p).1 i j - o i j‖ ≤ 8 * δ := by
      grw [Complex.norm_le_abs_re_add_abs_im, Complex.sub_re, Complex.sub_im]
      linarith [abs_sub_le ((Z.pt p).1 i j).re c.1 (o i j).re, abs_sub_le ((Z.pt p).1 i j).im c.2 (o i j).im]
    refine one (X.one (X.mem l).1 ((off p Z.δ_pos).2 ⟨fun a b => ?_, fun a b => ?_⟩) ?_ ?_)
    · grw [norm_le_norm_add_norm_sub' _ (Z.u a b p / Z.u i j p * ((Z.pt p).1 i j - o i j)), (h₂ a b p l).1 (ne.2 a b).2, norm_mul, r a b, w]; linarith
    · grw [← div_mul_cancel₀ (Z.u a b p) (X.mem l).2, norm_mul, r a b, le_of_abs_le t₃]; linarith
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => (div_le_iff₀ (norm_pos_iff.2 n₁)).1 ?_
      simpa [Sheet.u, mul_div_mul_right _ _ n₂] using r a j
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => (div_le_iff₀ (norm_pos_iff.2 n₂)).1 ?_
      simpa [Sheet.u, mul_div_mul_left _ _ n₁] using r i b
  have l' := X.one m (by linarith) (by linarith [norm_nonneg ((Z.pt p).2.1 i)]) (by linarith [norm_nonneg ((Z.pt p).2.2 j)])
  have l := one_pos.trans_le l'
  obtain ⟨g, u⟩ := (off p pδ).1 near
  have r (a b) : ‖Z.u a b p / Z.u i j p‖ ≤ 1.21 * 1 := by
    rw [norm_div]; refine div_le_of_le_mul₀ (norm_nonneg _) (by norm_num) ?_
    exact (norm_mul_le_of_le ((norm_le_pi_norm _ a).trans l₁) ((norm_le_pi_norm _ b).trans l₂)).trans_eq (by rw [Sheet.u, norm_mul]; ring)
  have e (a b) := (h₂ a b p l).2 (by grw [norm_sub_le _ (_ * _), norm_mul, r a b, g a b, g i j]; linarith)
  refine ⟨one l', ?_⟩
  rw [(ramp_nonneg_le_one_spec (2 * X.χ) p).2.2.2 (by simp; linarith), β₁]
  · simp [e, (h₁ _ _ p l).2 (r _ _)]
  have := pow_le_pow_left₀ (norm_nonneg _) (g i j) 2
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at this
  simp only [sqDist, Region.pt, region, X.g_eq l, X.s_eq l, ← Complex.sq_norm]
  grw [div_le_iff₀ (by positivity), u i j]; linarith [sq_nonneg δ]

theorem volume_eq_zero (h : Z.IsBase a b) {δ : ℝ} (eδ : Z.δ = 20 * δ) : ∀ (u : Fn A), ∀ η > 0, (∀ p, 0 ≤ u p) →
    (∀ p, u p ≠ 0 → p ∈ Z.S ∧ offset (Z.pt p) ≤ δ ∧ ‖(Z.pt p).2.1‖ ≤ 1.1 * ‖(Z.pt p).2.1 i‖ ∧ ‖(Z.pt p).2.2‖ ≤ 1.1 * ‖(Z.pt p).2.2 j‖ ∧
      η ≤ normSq (Z.u i j p) ∧ η ≤ (normSq (detSigma (Z.pt p)) - b p) ^ 2) → deg (kl u * kl X.s * X.Ω) = 0 := by
  obtain ⟨κ, mκ, c, F, rF, inside, pos, one⟩ := X.exists_window eδ
  have pδ : 0 < δ := by linarith only [Z.δ_pos, eδ]
  intro u η pη nn sub
  obtain ⟨⟨f, mf, hf⟩, g, mg, hg⟩ := X.det_mem
  replace one (p ne) := have ⟨a, b, c, d, _⟩ := sub p ne; one p a b c d
  rw [← meet_apply]
  refine X.harmonic.meet_eq_zero X.nef (X.vanishes h) (q := fun t => (‖u‖ / η / 6) • if t then (f + g) ^ 5 else (3 : ℝ) • ((g - f) * (f + g) ^ 3))
    (fun t => Subalgebra.smul_mem _ ?_ _) mκ Metric.isOpen_ball (by positivity) inside (Metric.mem_ball_self pδ) rF
    ⟨nn, η, pη, fun p ne => ?_⟩ (fun p ne => (one p ne).1) fun p m => ?_
  · cases t
    exacts [Subalgebra.smul_mem _ (mul_mem (sub_mem mg mf) (pow_mem (add_mem mf mg) 3)) _, pow_mem (add_mem mf mg) 5]
  · have m : p ∈ 𝒮 := by simp [one p ne]
    exact ⟨m, (sub p ne).2.2.2.2.1.trans (X.s_eq (X.pos m)).ge⟩
  replace m : p ∈ 𝒮 := by simp [m]
  have mS := (X.mem (X.pos m)).1
  have ne : normSq (detAt (Z.pt p)) + normSq (detSigma (Z.pt p)) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 (norm_pos_iff.1 (by linarith [Z.label mS]))) (Complex.normSq_nonneg _)).ne'
  refine le_of_le_of_eq (b := κ p * F (sqDist c (X.region.pt p)) * (‖u‖ / η * (normSq (detSigma (Z.pt p)) - b p) ^ 2)) ?_ (congrArg _ ?_)
  · obtain e | ne := eq_or_ne (u p) 0
    · exact e ▸ mul_nonneg (pos p) (by positivity)
    · grw [(one p ne).2, ← (sub p ne).2.2.2.2.2, one_mul, div_mul_cancel₀ _ pη.ne']; exact le_of_abs_le (u.abs_le p)
  · simp [zonal_sub (h.length mS) ne, hf p m, hg p m]; field_simp; ring

end Sheet.Affine

end FormsAsCovers.Infinity.Patch
