import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphCorrection

noncomputable section
namespace FormsAsCovers.Summit.Exact.Steady
open Filter Topology FormsAsCovers.Infinity FormsAsCovers.Near.Arch
open FormsAsCovers.Infinity.True.Single (HasTaylor)
open Newton (tw)
open Thom (dyCovector)
open scoped ComplexConjugate

section
open FormsAsCovers.Infinity.Norm Complex
variable {n : ℕ} {x : Point n} {δ : ℝ}

def bell (c w : ℂ) : ℝ := 2 * (conj c * w).re + normSq w

def bellOf {A : Type} [Ring A] [Algebra ℝ A] (c d : ℂ) (p q : A) : A := (2 * (conj c / d).re) • p - (2 * (conj c / d).im) • q + (normSq d)⁻¹ • (p * p + q * q)

def bellAt (x : Point n) (c : ℂ) : Fn n := bellOf c (detAt x) (reDet - reDet.1 x • 1) (imDet - imDet.1 x • 1)

theorem bellAt_apply (ne : detAt x ≠ 0) (c y) : (bellAt x c).1 y = bell c (detAt y / detAt x - 1) := by
  rw [bell, div_sub_one ne, normSq_div, mul_div_left_comm, mul_re, normSq_apply (_ - _)]
  simp [bellAt, bellOf, reDet, imDet]; ring

theorem times_bell (ne : detAt x ≠ 0) (c w) :
    times x (bellAt x c) w = (0, by₁ (dyCovector true x) (c • w), -by₁ (dyCovector false x) (conj c • w), -by₁ (dyCovector true x) (by₁ (dyCovector false x) w)) := by
  obtain ⟨r₁, r₂, r₃⟩ := linear_det ne (f := reDet) 2⁻¹ 2⁻¹ (funext fun x => (re_eq_add_conj _).trans (by ring))
  obtain ⟨i₁, i₂, i₃⟩ := linear_det ne (f := imDet) (2 * I)⁻¹ (-(2 * I)⁻¹) (funext fun x => (im_eq_sub_conj _).trans (by ring))
  have const s : derivLinearMap x s (1 : Fn n) = 0 := by ext; simp [derivLinearMap, show cx (1 : Fn n) = fun _ => 1 from rfl]
  have flat : hessianLinearMap x (1 : Fn n) = 0 := by ext; simp [hessianLinearMap, curl, show cx (1 : Fn n) = fun _ => 1 from rfl]
  have one (f : Fn n) s : derivLinearMap x s (f * f) = (2 * cx f x) • derivLinearMap x s f := by ext; simp [derivLinearMap, complexify_mul₃, der_mul (smooth f) (smooth f)]; ring
  have two {f : Fn n} (z : hessianLinearMap x f = 0) : hessianLinearMap x (f * f) = (2 : ℂ) • cross (derivLinearMap x false f) (derivLinearMap x true f) :=
    (congrArg (hessianMatrix · x) (complexify_mul₃ f f)).trans ((hessianMatrix_mul (smooth f) (smooth f) x).trans (by rw [show hessianMatrix (cx f) x = 0 from z, two_smul, smul_zero, zero_add, zero_add]; rfl))
  have zero (f : Fn n) : cx (f - f.1 x • 1) x = 0 := by simp [cx]
  have ne' : conj (detAt x) ≠ 0 := by simpa
  obtain ⟨a, b, h⟩ : derivLinearMap x false (bellAt x c) = c • dyCovector true x ∧ derivLinearMap x true (bellAt x c) = -conj c • dyCovector false x ∧ hessianLinearMap x (bellAt x c) = cross (-dyCovector true x) (dyCovector false x) := by
    simp only [bellAt, bellOf, map_add, map_sub, map_neg, map_smul, one, zero, const, flat, two (f := reDet - reDet.1 x • 1) (by simp [r₃, flat]),
      two (f := imDet - imDet.1 x • 1) (by simp [i₃, flat]), r₁, r₂, r₃, i₁, i₂, i₃, smul_zero, sub_zero, LinearMap.smul_apply, LinearMap.neg_apply]
    simp only [← coe_smul, ofReal_mul, ofReal_inv, ofReal_ofNat, re_eq_add_conj, im_eq_sub_conj, ← mul_conj, map_div₀, conj_conj]
    have := I_sq
    refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> clear * - this <;> grind
  simp only [times, a, b, h, by₂_cross]
  simp [bellAt_apply ne, ne, bell]

def node : Fin 4 → ℂ := ![1, I, -1, -I]

theorem norm_node (p : 0 ≤ δ) (j) : ‖δ * node j‖ = δ := by fin_cases j <;> simp [node, p]

theorem exists_nodes {S ω Δ C} (t : HasTaylor S x ω Δ C) (ne : detAt x ≠ 0) (pδ : 0 < δ) (half : δ ≤ 2⁻¹) : ∃ w : Fin 4 → _,
    ∑ j, times x (bellAt x (δ * node j)) (w j) = (4 * δ ^ 2) • ((0, ω.2) : Jet n) ∧ ∀ j h, ‖h - δ * node j‖ ≤ δ ^ 3 → Size S (2 * (n - 1)) (Δ h - w j) (72 * C * δ ^ 3) := by
  obtain ⟨a, b, eq, p, q, rest⟩ := t
  obtain ⟨w, ew⟩ : ∃ w : ℂ → _, ∀ h, w h = ∑ e, tw e h • a e + ∑ e, ∑ f, (2⁻¹ * (tw e h * tw f h)) • b e f := ⟨_, fun _ => rfl⟩
  refine ⟨fun j => w (δ * node j), ?_, fun j h near => ?_⟩
  · obtain ⟨x₁, x₂, x₃⟩ : ∑ j, (δ * node j) • w (δ * node j) = (4 * δ ^ 2 : ℂ) • a true ∧ ∑ j, conj (δ * node j) • w (δ * node j) = (4 * δ ^ 2 : ℂ) • a false ∧
        ∑ j, w (δ * node j) = (4 * δ ^ 2 : ℂ) • (2⁻¹ : ℂ) • (b true false + b false true) := by
      simp only [ew, Fin.sum_univ_four, Fintype.sum_bool, node, Matrix.cons_val, tw, RingHom.id_apply, map_mul, map_neg, map_one, conj_ofReal, conj_I]
      have := I_sq
      refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> clear * - this <;> grind
    simp only [times_bell ne, ← prod_mk_sum, Finset.sum_neg_distrib, ← map_sum, x₁, x₂, x₃, eq, ← coe_smul]
    simp; abel
  have size := norm_node pδ.le j; have := (p true).nonneg
  dsimp only
  generalize δ * node j = c at size near
  have le : ‖h‖ ≤ 2 * δ := by linarith [norm_le_norm_add_norm_sub' h c, pow_le_of_le_one pδ.le (by linarith) three_ne_zero]
  have norm e z : ‖tw e z‖ = ‖z‖ := by cases e <;> simp [tw]
  have := (rest h (by linarith)).plus ((Size.sum (c := δ ^ 3 * C) fun e => ((p e).smul (tw e (h - c))).of_le (by grw [norm, near])).plus
    (Size.sum fun e => Size.sum (c := δ ^ 3 * C) fun f => ((q e f).smul (2⁻¹ * (tw e h * tw f (h - c) + tw e (h - c) * tw f c))).of_le (by
      grw [norm_mul, norm_add_le, norm_mul, norm_mul, norm, norm, norm, norm, near, show ‖h‖ ≤ 1 by linarith, show ‖c‖ ≤ 1 by linarith]; simp; linarith)))
  convert this.of_le (d := 72 * C * δ ^ 3) (by grw [le]; simp; linarith [show 0 ≤ C * δ ^ 3 by positivity]) using 1
  simp only [ew, Fintype.sum_bool, map_sub]; module

end

open FormsAsCovers.Infinity.Norm (Setup Size Jet jet poly poly_mem)
open FormsAsCovers.Infinity.Norm.Setup
open FormsAsCovers.Infinity.True hiding Fit Pulls HasNormsOnClassAndDivisor
open MvPolynomial (X)
variable {P : Type} {Y : Tests.Space P} {m : ℕ} {F : Setup Y} {Z : Y.Convex} {A : Norm.Atlas (m + 2) F.toFibre} {U : Ultrafilter P} {x : Point (m + 2)} {g : F.coords} {t R δ ε : ℝ}
  (conv : A.Converges U x) (beside : Beside A t x) (on : ∀ᶠ p in U, 0 < F.z p) (narrow : IsNarrow A Z.1) (base : OnBase Z g R) (N : ℕ)
include conv beside on narrow base

theorem exists_bell {c : ℂ} (le : ‖c‖ ≤ 1) :
    ∃ f : F.coords, (Around A x fun p y => f.1 p = (bellAt x c).1 y) ∧ ‖coLong N F Z (F.near F.z U) (g * f)‖ ≤ 60 * R * largeScaleNormConstant F Z / (N + 1) := by
  have ne := (A.ne beside.mem).2.2; have pt := beside.pos; have := base.pos; have := large_scale_norm_const_pos (F := F) (Z := Z); have one := pow_le_one₀ (n := 7) pt.le beside.one
  have part {β} flat i := base.exists_part (N := N) conv beside.mem on (pow_pos pt 7) one (β := β) flat (by
    simpa only [← pow_mul] using narrow x beside.mem beside.det t pt beside.eq β i)
  obtain ⟨p, e₀, l₀, s₀⟩ := part (β := reDet) (linear_det ne 2⁻¹ 2⁻¹ (funext fun _ => (Complex.re_eq_add_conj _).trans (by ring))).2.2 (.inl rfl)
  obtain ⟨q, e₁, l₁, s₁⟩ := part (β := imDet) (linear_det ne (2 * Complex.I)⁻¹ (-(2 * Complex.I)⁻¹) (funext fun _ => (Complex.im_eq_sub_conj _).trans (by ring))).2.2 (.inr rfl)
  refine ⟨bellOf c (detAt x) p q, (Eventually.and e₀ e₁).mono fun y e p a => by simp [bellAt, bellOf, e.1 p a, e.2 p a], ?_⟩
  have ratio : ‖conj c / detAt x‖ ≤ 3 := by grw [norm_div, Complex.norm_conj, le, one_div, beside.det_le.2]
  simp only [bellOf, mul_add, mul_sub, mul_smul_comm, map_add, map_sub, map_smul]
  grw [norm_add_le, norm_sub_le, norm_smul, norm_smul, norm_smul, norm_add_le, l₀, l₁, s₀, s₁, one]
  simp only [Real.norm_eq_abs, abs_mul, abs_two, Complex.normSq_eq_norm_sq, ← inv_pow, abs_sq]
  grw [Complex.abs_re_le_norm, Complex.abs_im_le_norm, ratio, beside.det_le.2]; apply le_of_eq; ring

theorem exists_expansion {ω Δ C w θ v} {G : List (Norm.Term F (m + 1))} {ξ : Fin 4 → _} (taylor : HasTaylor (A.short x) x ω Δ C) (pδ : 0 < δ) (half : δ ≤ 2⁻¹)
    (present : A.Presents x G w) (close : A.JetLE x (m + 1) (ω - jet w x) ε) (form : HasForm A x (m + 1) θ v) (near : Size (A.short x) (2 * (m + 1)) (ω.1 - v) ε)
    (nodes : ∀ j, ∃ h v, ‖h - δ * node j‖ ≤ δ ^ 3 ∧ HasForm A x (m + 1) (ξ j) v ∧ Size (A.short x) (2 * (m + 1)) (Δ h - v) (δ ^ 3)) :
    ∃ f : Fin 4 → F.coords, (∀ j, (Around A x fun p y => (f j).1 p = (bellAt x (δ * node j)).1 y) ∧ ‖coLong N F Z (F.near F.z U) (g * f j)‖ ≤ 60 * R * largeScaleNormConstant F Z / (N + 1)) ∧
      ‖(long N F Z).cls (F.near F.z U) (poly g G - X (F.z * g.1) * θ - (4 * δ ^ 2)⁻¹ • ∑ j, X (F.z * (g * f j).1) * ξ j)‖ ≤
        (ε + ε) * (R * linearApproxConst m F) + δ * ((72 * C + 1) * rate F ^ (m + 1)) * (60 * R * largeScaleNormConstant F Z / (N + 1)) := by
  have mem := beside.mem
  obtain ⟨u, sum, size⟩ := exists_nodes taylor (A.ne mem).2.2 pδ half
  choose f around small using fun j => exists_bell conv beside on narrow base N ((norm_node pδ.le j).trans_le (by linarith))
  choose h v' dist forms sizes using nodes
  replace size j : Size (A.short x) (2 * (m + 1)) (u j - v' j) _ := sub_sub_sub_cancel_left (v' j) (u j) _ ▸ (sizes j).sub (size j _ (dist j))
  choose E error using fun j => exists_form mem (size j)
  obtain ⟨Λ, norm, prod, eq⟩ := base.toSized.exists_linear conv mem on m
  have flat := prod (f := 1) (h := 1) form (.of_forall fun _ _ _ => rfl)
  rw [one_times, mul_one] at flat
  have polys {Q : Fin 4 → _} (i : ∀ j, Q j ∈ F.polys) : (4 * δ ^ 2)⁻¹ • ∑ j, X (F.z * (g * f j).1) * Q j ∈ F.polys :=
    Subalgebra.smul_mem _ (sum_mem fun j _ => mul_mem (X_mem (g * f j).2.one) (i j)) _
  have zero {k} := (Size.zero (S := A.short x) (k := k)).of_le near.nonneg
  have first := (norm_long (N := N) (Z := Z) (l := F.near F.z U) (sub_mem (sub_mem (poly_mem g G) (mul_mem (X_mem g.2.one) form.mem)) (polys fun j => ((forms j).add (error j)).mem))).trans <|
    (congrArg _ (by
      simp only [map_sub (F.cls _), map_smul (F.cls _), map_sum (F.cls _), map_mul (F.cls _), co_apply, ← prod ((forms _).add (error _)) (around _), eq present, ← flat, add_sub_cancel]
      rw [← map_sum, sum, ← Λ.map_smul, inv_smul_smul₀ (by positivity), ← Λ.map_sub, ← Λ.map_sub]
      exact congrArg Λ (Prod.ext (by simp) (by simp)))).trans_le (norm _ _ (Norm.Atlas.JetLE.sub (a := (ω.1 - v, 0)) ⟨near, zero, zero, zero⟩ close))
  have second := (norm_smul_le (4 * δ ^ 2)⁻¹ _).trans <| mul_le_mul_of_nonneg_left (norm_sum_le_of_le Finset.univ fun j _ =>
    norm_mul_le_of_le (small j) ((norm_long (error j).mem).trans ((error j).norm_le conv mem on (size j)))) (norm_nonneg _)
  simp only [← coLong_apply, ← map_mul, ← map_sum, ← map_smul] at second
  refine ⟨f, fun j => ⟨around j, small j⟩, le_of_eq_of_le ?_ ((norm_add_le_of_le first second).trans_eq (congrArg₂ _ rfl ?_))⟩
  · rw [← map_add]; congr 2; simp only [mul_add, Finset.sum_add_distrib]; module
  rw [Real.norm_of_nonneg (by positivity), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp; push_cast; ring

end FormsAsCovers.Summit.Exact.Steady
