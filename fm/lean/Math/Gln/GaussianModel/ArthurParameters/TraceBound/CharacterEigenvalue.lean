import Gln.GaussianModel.ArthurParameters.TraceBound.Annihilation
import Gln.GaussianModel.ArthurParameters.Satake.Stalk

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {u : List C.Node} {x A : Satake.Mat u u}
open Satake (Mat correspondenceCycle dual)

section
open Satake

theorem sum_weights {M : Type} [AddCommMonoid M] (w : C.Weyl) (f : _ → M) : ∑ a, f (w.wt (G.wt a)) = ∑ a, f (G.wt a) := by
  obtain ⟨σ, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Matrix.det_apply (G.lift w : GL n ℚ).1 ▸ (Matrix.isUnits_det_units (G.lift w : GL n ℚ)).ne_zero)
  exact Fintype.sum_equiv σ _ _ fun a => congrArg f (G.wt_lift w _ _ (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_smul ne) a (Finset.mem_univ a))).symm

variable (G) in
theorem exists_cocycle : ∃ l : C.AffWeyl → Frac ι, (∀ x y, l (x * y) = l x + x • l y) ∧ ∀ s : C.Node, 2 * l s.refl = (∑ b, G.lineDeg b s : ℤ) * root s.aff := by
  let Q (μ : ι → ℤ) (j : ℤ) : Frac ι := (j : Frac ι) * Satake.wt μ + (j * (j - 1) / 2 : Frac ι) * Satake.δ
  let l (v) := ∑ b, ∑ a, (Q (G.wt a) (G.depthAt b v a) - Q (G.wt a) (G.depth b a))
  have act (x : C.AffWeyl) (μ) (j : ℤ) : x • Q μ j = (j : Frac ι) * x • Satake.wt μ + (j * (j - 1) / 2 : Frac ι) * Satake.δ := by
    simp [Q, smul_sub, show x • (2 : Frac ι) = 2 from mod_cast smul_int x 2]
  have mul (x y) : l (x * y) = l x + x • l y := by
    refine eq_add_of_sub_eq' ?_
    simp only [l, Finset.smul_sum, ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    let d (v : C.AffWeyl) (μ) := μ ⬝ᵥ v.shift + if 0 ≤ (v.lin⁻¹.wt μ - G.wt b) ⬝ᵥ C.reg then 0 else 1
    refine (sum_weights (G := G) x.lin fun μ => Q μ (d (x * y) μ) - Q μ (d x μ)).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [show d (x * y) (x.lin.wt (G.wt a)) = x.lin.wt (G.wt a) ⬝ᵥ x.shift + G.depthAt b y a by simp [d, depthAt, add_assoc],
      show d x (x.lin.wt (G.wt a)) = x.lin.wt (G.wt a) ⬝ᵥ x.shift + G.depth b a by simp [d, Chevalley.depth], smul_sub, act, act, smul_wt]
    simp only [Q, Int.cast_add]; ring
  refine ⟨l, mul, fun s => ?_⟩
  have one : l 1 = 0 := by simpa using mul 1 1
  have := mul s.refl s.refl
  replace this := one.symm.trans ((congrArg l s.aff.refl_mul_self).symm.trans this)
  trans l s.refl - s.refl • l s.refl
  · linear_combination -this
  simp only [l, lineDeg, Finset.smul_sum, ← Finset.sum_sub_distrib, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [smul_sub, act, act, show s.refl • Satake.wt (G.wt a) = _ from Satake.refl_wt s.aff _]
  simp only [Q, Int.cast_mul, Int.cast_sub]; ring

theorem sum_line {l : C.AffWeyl → Frac ι} {a : C.Node → ℤ} (mul : ∀ x y, l (x * y) = l x + x • l y) (node : ∀ s : C.Node, 2 * l s.refl = a s * root s.aff)
    (D w : List C.Node) (m) : ∑ j : Fin (D ++ w).length, (if j < D.length then a (D ++ w)[j] else 0 : ℤ) * line (D ++ w) m j = 2 * l (walk D m) := by
  have one : l 1 = 0 := by simpa using mul 1 1
  induction D generalizing m with
  | nil => simp [walkOf, one]
  | cons s D ih =>
    obtain _ | ⟨b, m⟩ := m
    · simp [walkOf, one, line]
    have := congrArg (Satake.step s.aff b • ·) (ih m)
    simp only [Finset.smul_sum, smul_mul', smul_int, show Satake.step s.aff b • (2 : Frac ι) = 2 from mod_cast smul_int _ 2] at this
    rw [walk, walk_cons, mul, mul_add, ← this]
    exact (Fin.sum_univ_succ (n := (D ++ w).length) _).trans (congrArg₂ (· + ·) (by cases b <;> simp [line, one, node]) (by simp [line]))

theorem dual_dual_apply (k : Keeps (Satake.H u) (Satake.H u) x) (a b : Satake.Sub u) : dual (dual x) a.reverse.reverse b.reverse.reverse = x a b := by
  have rev (a : Satake.Sub u) : walls u.reverse a.1.reverse = (walk u a.1)⁻¹ • walls u a.1 / (Satake.sign a.1 : ℤ) := by
    rw [← euler_reverse]; simp [euler, Satake.sign]
  simp only [dual_apply, Satake.flip, Matrix.of_apply, Sub.moves_reverse, walk_reverse, inv_inv, rev]
  by_cases z : x a b = 0
  · simp [z]
  have e : walk u a.1 = walk u b.1 := by simpa only [wordOf_endpoint] using k a b z
  have ne : (Satake.sign b.1 : Frac ι) ≠ 0 := by simp [Satake.sign]
  rw [sign_eq a, e, ← sign_eq]
  simp only [Satake.smul_div, smul_mul', smul_inv_smul, smul_int]
  field_simp [walls_ne_zero]

theorem of_dual_dual (k : Keeps (Satake.H u) (Satake.H u) x) (P : ∀ u : List C.Node, Mat u u → Prop) (h : P u x) : P _ (dual (dual x)) := by
  suffices ∀ v (y : Mat v v), v = u → (∀ a b a' b', a'.1 = a.1 → b'.1 = b.1 → y a' b' = x a b) → P v y from this _ _ u.reverse_reverse fun a b a' b' p q => by
    rw [← dual_dual_apply k]; congr 1 <;> exact Sub.ext (by simpa)
  rintro _ y rfl e
  rwa [show y = x from Matrix.ext fun a b => e a b a b rfl rfl]

end

variable (G) in
theorem exists_ample : ∃ l, Satake.IsAmple l ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] (D w : List C.Node) (F : G.ConeData (D ++ w) k), F.len = D.length →
    ∀ ε, bundle ε F.lam = l (Satake.walk D ε.1) := by
  obtain ⟨l, mul, node⟩ := exists_cocycle G
  refine ⟨l, ⟨mul, fun s => ⟨(∑ b, G.lineDeg b s : ℤ) / 2, half_pos (Int.cast_pos.2 (G.sum_lineDeg_pos s)), ?_⟩⟩, fun k _ _ D w F e ε => mul_left_cancel₀ two_ne_zero ?_⟩
  · simp only [Algebra.smul_def, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_ofNat, map_div₀, map_intCast, map_ofNat]
    linear_combination node s / 2
  rw [← sum_line mul node D w]
  refine (Finset.mul_sum .univ (fun j : Fin (D ++ w).length => F.lam j • line (D ++ w) ε.1 j) 2).trans (Finset.sum_congr rfl fun j _ => ?_)
  have : 2 * F.lam j = if j < D.length then ∑ b, G.lineDeg b (D ++ w)[j] else 0 := by
    change 2 * (∑ b, G.hodge _ k F.len b).1 j = _
    simp only [Prod.fst_sum, Finset.sum_apply, Finset.mul_sum, (G.hodge_eq _ F.len_le).2 j j.2]
    simp [e]
  rw [← this, zsmul_eq_mul]; push_cast; ring

theorem walk_of_character_ne_zero {q d} {a : Mat u.reverse u.reverse} {γ γ' : G.points 𝔊.F.K} (ne : Satake.ch q (G.pos (base 𝔊) (γ.1⁻¹ * γ'.1))⁻¹ _ d a ≠ 0) :
    G.Walk (base 𝔊) u γ.1 γ'.1 := by
  classical
  obtain ⟨j, m, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  suffices ∀ w (j : Satake.Sub w) (γ' : G.points 𝔊.F.K), Satake.walk w j.1 = (G.pos (base 𝔊) (γ⁻¹ * γ').1)⁻¹ → G.Walk (base 𝔊) w γ'.1 γ.1 by
    simpa using (this _ j γ' (by simpa using m)).symm
  intro w
  induction w with
  | nil => exact fun j γ' e => Walk.symm (u := []) ((G.pos_eq_one _ (G.points_le_scheme (γ⁻¹ * γ').2)).1 (by simpa [Satake.walkOf] using e.symm))
  | cons s w ih =>
    refine Satake.Sub.cons.surjective.forall.2 fun ⟨b, j⟩ γ' e => ?_
    obtain ⟨h, p⟩ : ∃ h, G.pos (base 𝔊) ((γ⁻¹ * γ').1 * G.affineRootSL2 (base 𝔊) s.aff h) = G.pos (base 𝔊) (γ⁻¹ * γ').1 * Satake.step s.aff b := by
      cases b; exacts [⟨1, by simp⟩, G.exists_pos_mul _ s (G.points_le_scheme (γ⁻¹ * γ').2)]
    refine ⟨h, ih j (γ' * rationalAffineRootSL2 G _ s h) ?_⟩
    rw [← mul_assoc, Subgroup.coe_mul, coe_panel_eq_affSL, p, mul_inv_rev, ← e]; simp

def galleryCount (γ : G.points 𝔊.F.K) (u : List C.Node) (v : Chamber G (base 𝔊)) : ℂ := Satake.ch 𝔊.q (G.pos (base 𝔊) (γ.1⁻¹ * v.out.1))⁻¹ u 0 1

theorem galleryCount_mk (γ g : G.points 𝔊.F.K) : galleryCount γ u g = Satake.ch 𝔊.q (G.pos (base 𝔊) (γ⁻¹ * g).1)⁻¹ u 0 1 := by
  obtain ⟨i, e⟩ := QuotientGroup.mk_out_eq_mul ((G.I (base 𝔊)).subgroupOf (G.points 𝔊.F.K)) g
  rw [galleryCount, e, ← G.pos_mul_I _ (G.points_le_scheme (γ⁻¹ * g).2) (Subgroup.mem_subgroupOf.1 i.2)]; simp [mul_assoc]

theorem galleryCount_cons (γ : G.points 𝔊.F.K) (s) : galleryCount γ (s :: u) = hop s (galleryCount γ u) := funext <| QuotientGroup.mk_surjective.forall.2 fun g => by
  let J := 𝔊.F.O ⧸ Ideal.span {(base 𝔊).t}
  have := Fintype.ofFinite J
  have card : Fintype.card J = 𝔊.q := Fintype.card_eq_nat_card.trans
    ((congrArg (fun I : Ideal 𝔊.F.O => Nat.card (_ ⧸ I)) (irreducible_unif 𝔊.F.O).maximalIdeal_eq).symm.trans 𝔊.ramified.q_eq.symm)
  have up (g : G.points 𝔊.F.K) (p : (G.pos (base 𝔊) (γ⁻¹ * g).1 • s.aff).Pos) :
      hop s (galleryCount γ u) g = galleryCount γ u g + 𝔊.q * Satake.ch 𝔊.q (G.pos (base 𝔊) (γ⁻¹ * g).1 * s.refl)⁻¹ u 0 1 := by
    rw [heckeOperator_eq_sum₂ s (J := J) (a := Quotient.out) (by convert Function.bijective_id; exact funext Quotient.out_eq), Fintype.sum_option]
    refine congrArg₂ (· + ·) (by simp [toward]) ((Finset.sum_eq_card_nsmul fun j _ => ?_).trans (by rw [Finset.card_univ, card, nsmul_eq_mul]))
    rw [galleryCount_mk, ← mul_assoc, Subgroup.coe_mul, coe_panel_eq_affSL, G.pos_up _ s (G.points_le_scheme (γ⁻¹ * g).2) p (by
      simpa [toward, SL2.mul_apply, ← isUnit_iff_dvd_one] using (show ¬IsUnit (base 𝔊).t from (irreducible_unif 𝔊.F.O).not_isUnit))]
  rw [galleryCount_mk, Satake.stalkCharacter_cons (card ▸ Fintype.card_ne_zero), inv_inv]
  split_ifs with p
  · simp [up g p, galleryCount_mk]
  obtain ⟨h, e⟩ := G.exists_pos_mul (base 𝔊) s (G.points_le_scheme (γ⁻¹ * g).2)
  rw [← coe_panel_eq_affSL, ← Subgroup.coe_mul, mul_assoc] at e
  trans hop s (galleryCount γ u) ↑(g * rationalAffineRootSL2 G (base 𝔊) s h)
  · rw [up _ (by rw [e]; simpa [mul_smul] using p), galleryCount_mk, e]; simp [mul_assoc, add_comm]
  rw [heckeOperator_apply₂, heckeOperator_apply₂]
  refine Finset.sum_congr (Finset.ext fun y => ?_) fun _ _ => rfl
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, near_iff, mul_assoc, ← map_mul]
  exact ((mul_left_surjective h).exists (p := fun m => y = ↑(g * rationalAffineRootSL2 G (base 𝔊) s m))).symm

theorem exists_galleryCount (H : Type) [AddCommGroup H] [Module ℂ H] (γ : G.points 𝔊.F.K) (u) :
    ∃ κ : Chamber G (base 𝔊) →₀ ℂ, ⇑κ = galleryCount γ u ∧ ∀ f : _ → H, Finsupp.linearCombination ℂ f κ = (u.reverse.map (hop ·)).prod f γ := by
  classical
  induction u with
  | nil =>
    refine ⟨.single γ 1, funext (QuotientGroup.mk_surjective.forall.2 fun g => ?_), by simp⟩
    simp only [galleryCount_mk, Satake.stalkCharacter_nil, inv_eq_one, G.pos_eq_one _ (G.points_le_scheme (γ⁻¹ * g).2), Finsupp.single_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  | cons s u ih =>
    obtain ⟨κ, e, h⟩ := ih
    refine ⟨Finsupp.linearCombination ℂ (hop s (Finsupp.single · (1 : ℂ))) κ, ?_, fun f => ?_⟩
    · rw [galleryCount_cons, ← e]
      refine κ.induction_linear (by simp) (by simp +contextual) fun v c => funext fun y => ?_
      simp [heckeOperator_apply₂, Finsupp.single_apply, show Near s v y ↔ Near s y v from ⟨.symm, .symm⟩]
    simp only [List.reverse_cons, List.map_append, List.prod_append, Module.End.mul_apply, ← h, Finsupp.linearCombination_linearCombination]
    congr 2; ext; simp [heckeOperator_apply₂]

theorem finsum_character_smul_eq {H : Type} [AddCommGroup H] [Module ℂ H] {f : Chamber G (base 𝔊) → H} {γ : G.points 𝔊.F.K} {g z} {c : ℂ} (prim : Satake.IsPrimitive x)
    (char : Satake.HasCharacter 𝔊.q (dual x) z) (form : Satake.IsForm 𝔊.q g (hop ·) f) (hom : Satake.IsHom (Satake.H u) (Satake.H u) 0 A) (e : x * A * x = c • x) :
    ∑ᶠ v : Chamber G (base 𝔊), Satake.ch 𝔊.q (G.pos (base 𝔊) (γ.1⁻¹ * v.out.1))⁻¹ _ 0 (dual x * dual A) • f v = (c * z g) • f γ := by
  obtain ⟨r, a, b⟩ := char
  choose κ val sum using exists_galleryCount H γ
  have ne : 𝔊.q ≠ 0 := Nat.card_pos.ne'
  have X := prim.dual.hom
  have B : Satake.IsHom _ _ 0 (dual x * dual A) := X.mul hom.dual
  have e : dual x * dual A * dual x = c • dual x + 0 := by
    rw [Matrix.mul_assoc, ← Satake.dual_mul prim.hom.keeps hom.keeps, ← Satake.dual_mul (prim.hom.keeps.mul hom.keeps) prim.hom.keeps, e]
    ext; simp [Satake.dual, Satake.flip, smul_div_assoc]
  have key (v : Chamber G (base 𝔊)) : Satake.ch 𝔊.q (G.pos (base 𝔊) (γ.1⁻¹ * v.out.1))⁻¹ _ 0 (dual x * dual A) = (c • r.sum fun u t => t • κ u) v := by
    have t := Satake.isCyclic_character ne (G.pos (base 𝔊) (γ.1⁻¹ * v.out.1))⁻¹
    have := t.cyclic X B
    rw [← Matrix.mul_assoc, prim.dual.idem, e, add_zero (0 : ℤ), t.linear c X .zero, a ℂ _ t] at this
    rw [this, show Satake.ch 𝔊.q _ u.reverse 0 0 = 0 by simp [Satake.ch]]
    simp [val, galleryCount, Finsupp.sum]
  simp only [key]
  refine (finsum_eq_sum_of_support_subset _ fun _ h => Finsupp.mem_support_iff.2 (left_ne_zero_of_smul h)).trans ?_
  change Finsupp.linearCombination ℂ f _ = _
  rw [mul_smul, ← Pi.smul_apply (z g), ← b _ _ g f form]
  simp [Finsupp.sum, sum]

theorem bend_dual_dual_eq_bend (k : Satake.Keeps (Satake.H u) (Satake.H u) x) (w) : correspondenceCycle (dual (dual x)) w = correspondenceCycle x w := of_dual_dual k (fun _ y => correspondenceCycle y w = correspondenceCycle x w) rfl

theorem hasCharacter_dual_dual (k : Satake.Keeps (Satake.H u) (Satake.H u) x) {q z} (h : Satake.HasCharacter q x z) : Satake.HasCharacter q (dual (dual x)) z :=
  of_dual_dual k (fun _ y => Satake.HasCharacter q y z) h

end ArthurParameters.Bound
