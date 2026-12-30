import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace ParallelogramDegreeForm

section quad
variable {A : Type*} [AddCommGroup A] (Q : A → ℤ)

def QuadraticPolarForm (x y : A) : ℤ := Q (x + y) - Q x - Q y

variable (hQ : ∀ x y, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y)
include hQ

lemma q0 : Q 0 = 0 := by
  have := hQ 0 0
  simp at this
  linarith

lemma quadratic_parallelogram_neg (x : A) : Q (-x) = Q x := by
  have h := hQ 0 x
  have h0 := q0 Q hQ
  simp at h
  linarith

lemma q3 (x y z : A) :
    Q (x + y + z) = Q (x + y) + Q (x + z) + Q (y + z) - Q x - Q y - Q z := by
  have h1 := hQ (x + y) z
  have h2 := hQ x (y - z)
  have h3 := hQ (x + z) y
  have h4 := hQ y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at h2
  rw [show x + z + y = x + y + z by abel] at h3
  linarith

lemma polarForm_add_left (x y z : A) : QuadraticPolarForm Q (x + y) z = QuadraticPolarForm Q x z + QuadraticPolarForm Q y z := by
  have h := q3 Q hQ x y z
  have h' : Q (y + z) = Q (z + y) := by rw [add_comm]
  unfold QuadraticPolarForm
  linarith

omit hQ in
lemma polarForm_comm (x y : A) : QuadraticPolarForm Q x y = QuadraticPolarForm Q y x := by
  unfold QuadraticPolarForm
  rw [add_comm x y]
  ring

lemma polarForm_zsmul_left (n : ℤ) (x y : A) : QuadraticPolarForm Q (n • x) y = n * QuadraticPolarForm Q x y := by
  have := map_zsmul (AddMonoidHom.mk' (fun x => QuadraticPolarForm Q x y) (fun a b => polarForm_add_left Q hQ a b y)) n x
  simpa using this

lemma polarForm_self (x : A) : QuadraticPolarForm Q x x = 2 * Q x := by
  have h := hQ x x
  have h0 := q0 Q hQ
  simp at h
  unfold QuadraticPolarForm
  rw [← two_nsmul] at *
  linarith

lemma polarForm_zsmul_right (n : ℤ) (x y : A) : QuadraticPolarForm Q x (n • y) = n * QuadraticPolarForm Q x y := by
  rw [polarForm_comm Q, polarForm_zsmul_left Q hQ, polarForm_comm Q]

lemma qsmul (n : ℤ) (x : A) : Q (n • x) = n ^ 2 * Q x := by
  have h := polarForm_self Q hQ (n • x)
  rw [polarForm_zsmul_left Q hQ, polarForm_zsmul_right Q hQ, polarForm_self Q hQ] at h
  linarith

lemma q2 (a b : ℤ) (x y : A) :
    Q (a • x + b • y) = a * b * QuadraticPolarForm Q x y + Q (a • x) + Q (b • y) := by
  have h : QuadraticPolarForm Q (a • x) (b • y) = a * b * QuadraticPolarForm Q x y := by
    rw [polarForm_zsmul_left Q hQ, polarForm_zsmul_right Q hQ, mul_assoc]
  rw [← h]
  unfold QuadraticPolarForm
  ring

lemma quadratic_expand_three (a b c : ℤ) (x y z : A) : Q (a • x + b • y + c • z) =
    a ^ 2 * Q x + b ^ 2 * Q y + c ^ 2 * Q z + a * b * QuadraticPolarForm Q x y + a * c * QuadraticPolarForm Q x z
      + b * c * QuadraticPolarForm Q y z := by
  rw [q3 Q hQ, q2 Q hQ a b, q2 Q hQ a c, q2 Q hQ b c, qsmul Q hQ, qsmul Q hQ, qsmul Q hQ]
  ring
end quad

lemma card_comp {A : Type*} [AddCommGroup A] (f g : A →+ A) (hg : Function.Surjective g) :
    Nat.card {P // f (g P) = 0} = Nat.card {P // f P = 0} * Nat.card {P // g P = 0} := by
  let h : (f.comp g).ker →+ f.ker :=
    (g.comp (f.comp g).ker.subtype).codRestrict f.ker (fun x => by
      have := x.2
      rw [AddMonoidHom.mem_ker] at this ⊢
      exact this)
  have hs : Function.Surjective h := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨⟨x, by simpa [AddMonoidHom.mem_ker] using hy⟩, rfl⟩
  have e1 : Nat.card {P // f (g P) = 0} = Nat.card (f.comp g).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (by simp [AddMonoidHom.mem_ker]))
  have e2 : Nat.card {P // f P = 0} = Nat.card f.ker :=
    Nat.card_congr (Equiv.subtypeEquivRight (by simp [AddMonoidHom.mem_ker]))
  have e3 : Nat.card {P // g P = 0} = Nat.card h.ker := by
    refine Nat.card_congr ⟨fun x => ⟨⟨x.1, by simp [AddMonoidHom.mem_ker, x.2]⟩, ?_⟩,
      fun x => ⟨x.1.1, ?_⟩, fun x => rfl, fun x => rfl⟩
    · rw [AddMonoidHom.mem_ker]
      exact Subtype.ext x.2
    · have := x.2
      rw [AddMonoidHom.mem_ker] at this
      exact congrArg Subtype.val this
  rw [e1, e2, e3, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup h.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective h hs).toEquiv]

end ParallelogramDegreeForm
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace ParallelogramDegreeForm
variable {K : Type} [Field K] {W : WeierstrassCurve K}

lemma exists_pointMap_some {K K' : Type} [Field K] [Field K'] {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}
    (σ : K →+* K') (e : W' = W.map σ) {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h', pm W W' σ (.some x y h) = .some (σ x) (σ y) h' := by
  subst e
  have h' : (W.map σ).toAffine.Nonsingular (σ x) (σ y) :=
    (WeierstrassCurve.Affine.map_nonsingular _ σ.injective x y).2 h
  exact ⟨h', dif_pos h'⟩

lemma pt_congr {K : Type} [Field K] {W : WeierstrassCurve K} {x y x' y' : K}
    (h : W.toAffine.Nonsingular x y) (h' : W.toAffine.Nonsingular x' y') (e : x = x') (f : y = y') :
    (Point.some x y h : Pt W) = .some x' y' h' := by
  subst e f
  rfl

structure Hy (D : CurveFunctionField W) : Prop where
  constAdd : ∀ R S, D.c (R + S) = D.c R + D.c S
  eadd : ∀ i φ ψ, D.ev i (φ + ψ) = D.ev i φ + D.ev i ψ
  ee1 : ∀ i φ, D.ev i φ = 0 ↔ E1 (D.v i) φ
  int : ∀ i, IsIntegralUnitDiscriminant (D.v i) (W.map D.j)
  evalConst₂ : ∀ i R, D.ev i (D.c R) = R
  par : ∀ φ ψ, D.dg (φ + ψ) + D.dg (φ - ψ) = 2 * D.dg φ + 2 * D.dg ψ
  nn : ∀ φ, 0 ≤ D.dg φ
  dgc : ∀ φ R, D.dg (φ + D.c R) = D.dg φ
  dg0 : ∀ φ, D.dg φ = 0 → ∃ R, φ = D.c R
  fin : ∀ φ, φ ≠ 0 → {i | D.ev i φ = 0}.Finite
  two : ∀ φ, φ ≠ 0 → ∀ i, D.ev i φ ≠ 0 → LocalNaiveHeight (D.v i) φ = 1
  bij : Function.Bijective (fun i => D.ev i D.g)
  loc : ∀ i, WithZero.log (LocalNaiveHeight (D.v i) (D.g - D.c (D.ev i D.g))) = 2
  r4 : ∀ i x y h, D.v i x ≤ 1 → D.v i y ≤ 1 ∧ ∃ h',
    D.ev i (.some x y h) = .some (D.π i x) (D.π i y) h'

lemma hy (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hD : T.DegreeIsQuadraticForm) (D : CurveFunctionField W) (hΔ : W.Δ ≠ 0) : Hy D := by
  obtain ⟨gd, evc, par, nn, dgc, dg0, fin, bij, -, loc, -⟩ := hD K W D hΔ
  refine ⟨((hP K D.L W).1 D.j _ rfl).2.1, fun i => (hR _ _ _ _ _ _ _ (gd i)).2.1,
    fun i => (hR _ _ _ _ _ _ _ (gd i)).2.2.1, fun i => (gd i).int, evc, par, nn, dgc, dg0,
    fun φ h => (fin φ h).1, fun φ h i => ((fin φ h).2 i).2, bij, loc,
    fun i => (hR _ _ _ _ _ _ _ (gd i)).2.2.2.1⟩

variable {D : CurveFunctionField W}

structure InducedConstantPointHom (D : CurveFunctionField W) (G : Pt (W.map D.j) →+ Pt (W.map D.j)) (G₀ : Pt W →+ Pt W) : Prop where
  c : ∀ R, G (D.c R) = D.c (G₀ R)
  ev : ∀ i φ, D.ev i (G φ) = G₀ (D.ev i φ)

def ContractsInvX (D : CurveFunctionField W) (G : Pt (W.map D.j) →+ Pt (W.map D.j)) : Prop :=
  ∀ i w, E1 (D.v i) w → w ≠ 0 → E1 (D.v i) (G w) ∧ D.v i (xc (G w))⁻¹ < D.v i (xc w)⁻¹

namespace Hy
variable (H : Hy D)
include H

def cH (D : CurveFunctionField W) (H : Hy D) : Pt W →+ Pt (W.map D.j) := AddMonoidHom.mk' D.c H.constAdd
def eH (D : CurveFunctionField W) (H : Hy D) (i : D.ι) : Pt (W.map D.j) →+ Pt W :=
  AddMonoidHom.mk' (D.ev i) (H.eadd i)

lemma c0 : D.c 0 = 0 := map_zero (cH D H)
lemma e0 (i) : D.ev i 0 = 0 := map_zero (eH D H i)
lemma functionField_ev_sub (i φ ψ) : D.ev i (φ - ψ) = D.ev i φ - D.ev i ψ := map_sub (eH D H i) φ ψ
lemma curve_degree_zero : D.dg 0 = 0 := q0 D.dg H.par

lemma place (hφ : D.dg φ ≠ 0) : ∃ i, D.ev i φ = 0 := by
  by_contra hc
  push Not at hc
  have h0 : φ ≠ 0 := fun e => hφ (e ▸ curve_degree_zero H)
  apply hφ
  unfold CurveFunctionField.dg
  rw [finsum_eq_zero_of_forall_eq_zero]
  intro i
  rw [H.two φ h0 i (hc i)]
  simp

lemma surj {G G₀} (h : InducedConstantPointHom D G G₀) (hg : D.dg (G D.g) ≠ 0) : Function.Surjective G₀ := by
  intro Q
  have e : D.dg (G D.g + D.c (-Q)) ≠ 0 := by rwa [H.dgc]
  obtain ⟨i, hi⟩ := place H e
  refine ⟨D.ev i D.g, ?_⟩
  rw [H.eadd, H.evalConst₂, h.ev] at hi
  exact add_neg_eq_zero.mp hi

lemma finite_ker_of_inducedConstantPointHom {G G₀} (h : InducedConstantPointHom D G G₀) (hg : G D.g ≠ 0) : Finite {P // G₀ P = 0} := by
  have := (H.fin _ hg).to_subtype
  refine Finite.of_surjective (α := {i | D.ev i (G D.g) = 0})
    (fun i => ⟨D.ev i.1 D.g, by have := i.2; simpa [h.ev] using this⟩) ?_
  rintro ⟨P, hP⟩
  obtain ⟨i, rfl⟩ := H.bij.2 P
  exact ⟨⟨i, by simpa [h.ev] using hP⟩, rfl⟩

lemma count {G G₀} (h : InducedConstantPointHom D G G₀) (hg : G D.g ≠ 0)
    (hl : ∀ i, D.ev i (G D.g) = 0 → WithZero.log (LocalNaiveHeight (D.v i) (G D.g)) = 2) :
    D.dg (G D.g) = 2 * Nat.card {P // G₀ P = 0} := by
  have hf := H.fin _ hg
  have e : Nat.card {P // G₀ P = 0} = hf.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hf, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ H.bij)
      (fun i => by simp [h.ev])).symm
  unfold CurveFunctionField.dg
  rw [e, finsum_eq_sum_of_support_subset (s := hf.toFinset), Finset.sum_congr rfl
    (fun i hi => hl i (by simpa using hi))]
  · simp [mul_comm]
  · intro i hi
    simp only [Function.mem_support] at hi
    by_contra hc
    apply hi
    rw [H.two _ hg i (by simpa using hc)]
    simp

end Hy
end ParallelogramDegreeForm
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace ParallelogramDegreeForm
variable {K : Type} [Field K] {W : WeierstrassCurve K} {D : CurveFunctionField W}

section val
variable {K : Type} [Field K] {W : WeierstrassCurve K} {Γ : Type}
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

lemma E1z : E1 v (0 : Pt W) := Or.inl rfl

lemma xc0 : xc (0 : Pt W) = 0 := rfl

lemma localHeight_zero_eq_one : LocalNaiveHeight v (0 : Pt W) = 1 := by
  simp [LocalNaiveHeight, xc0]

lemma one_lt_val_x_of_mem_E1 {w : Pt W} (h : E1 v w) (h0 : w ≠ 0) : 1 < v (xc w) := h.resolve_left h0

lemma hv_eq {w w' : Pt W} (h : E1 v w) (h0 : w ≠ 0) (h' : E1 v w')
    (e : v (xc w')⁻¹ = v (xc w)⁻¹) : LocalNaiveHeight v w' = LocalNaiveHeight v w := by
  have l := one_lt_val_x_of_mem_E1 h h0
  have n : v (xc w) ≠ 0 := (zero_lt_one.trans l).ne'
  have h1 : w' ≠ 0 := by
    rintro rfl
    simp [xc0] at e
    exact n e.symm
  have l' := one_lt_val_x_of_mem_E1 h' h1
  simp only [map_inv₀, inv_inj] at e
  simp only [LocalNaiveHeight, max_eq_right l.le, e]
end val

namespace InducedConstantPointHom
variable {G G' : Pt (W.map D.j) →+ Pt (W.map D.j)} {G₀ G₀' : Pt W →+ Pt W}

lemma add (H : Hy D) (h : InducedConstantPointHom D G G₀) (h' : InducedConstantPointHom D G' G₀') : InducedConstantPointHom D (G + G') (G₀ + G₀') :=
  ⟨fun R => by simp [h.c, h'.c, H.constAdd], fun i φ => by simp [h.ev, h'.ev, H.eadd]⟩

lemma smul (H : Hy D) (h : InducedConstantPointHom D G G₀) (m : ℤ) : InducedConstantPointHom D (m • G) (m • G₀) :=
  ⟨fun R => by
    change m • G (D.c R) = D.c (m • G₀ R)
    rw [h.c]
    exact (map_zsmul (Hy.cH D H) m _).symm,
   fun i φ => by
    change D.ev i (m • G φ) = m • G₀ (D.ev i φ)
    rw [← h.ev]
    exact map_zsmul (Hy.eH D H i) m _⟩

lemma id : InducedConstantPointHom D (AddMonoidHom.id _) (AddMonoidHom.id _) := ⟨fun _ => rfl, fun _ _ => rfl⟩

lemma comp (h : InducedConstantPointHom D G G₀) (h' : InducedConstantPointHom D G' G₀') : InducedConstantPointHom D (G.comp G') (G₀.comp G₀') :=
  ⟨fun R => by simp [h.c, h'.c], fun i φ => by simp [h.ev, h'.ev]⟩

end InducedConstantPointHom

namespace Hy
variable (H : Hy D) (hG : T.FormalGroupFirstOrder)
include H hG

lemma fg (i : D.ι) {P Q : Pt (W.map D.j)} (a : E1 (D.v i) P) (b : E1 (D.v i) Q) :
    E1 (D.v i) (P + Q) ∧ E1 (D.v i) (-P) ∧
    D.v i (xc (P + Q))⁻¹ ≤ max (D.v i (xc P)⁻¹) (D.v i (xc Q)⁻¹) ∧
    (D.v i (xc Q)⁻¹ < D.v i (xc P)⁻¹ → D.v i (xc (P + Q))⁻¹ = D.v i (xc P)⁻¹) ∧
    ∀ m : ℤ, D.v i (m : D.L) = 1 → D.v i (xc (m • P))⁻¹ = D.v i (xc P)⁻¹ :=
  hG _ _ (D.v i) _ P Q (H.int i) a b

lemma e1_neg_and_valuation_eq (i : D.ι) {P : Pt (W.map D.j)} (a : E1 (D.v i) P) :
    E1 (D.v i) (-P) ∧ D.v i (xc (-P))⁻¹ = D.v i (xc P)⁻¹ := by
  have h := fg H hG i a a
  have e := h.2.2.2.2 (-1) (by simp)
  exact ⟨h.2.1, by simpa using e⟩

lemma e1z (i : D.ι) (n : ℤ) {P : Pt (W.map D.j)} (a : E1 (D.v i) P) :
    E1 (D.v i) (n • P) ∧ D.v i (xc (n • P))⁻¹ ≤ D.v i (xc P)⁻¹ := by
  induction n using Int.induction_on with
  | zero => simp [E1z, xc0]
  | succ k ih =>
    have h := fg H hG i ih.1 a
    rw [add_smul, one_smul]
    exact ⟨h.1, h.2.2.1.trans (max_le ih.2 le_rfl)⟩
  | pred k ih =>
    have n := e1_neg_and_valuation_eq H hG i a
    have h := fg H hG i ih.1 n.1
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact ⟨h.1, h.2.2.1.trans (max_le ih.2 n.2.le)⟩

omit H hG in
lemma vm (i : D.ι) {m : ℤ} (hm : (m : K) ≠ 0) : D.v i (m : D.L) = 1 := by
  have e : (m : D.L) = D.j (m : K) := by simp
  rw [e]
  have a := (D.cst i (m : K)).1
  have b := (D.cst i (m : K)⁻¹).1
  rw [map_inv₀, map_inv₀] at b
  have p : 0 < D.v i (D.j (m : K)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hm))
  exact le_antisymm a ((inv_le_one₀ p).1 b)

lemma local_height_smul_add_contraction {G} (hc : ContractsInvX D G) {m : ℤ} (hm : (m : K) ≠ 0) (i : D.ι) {w : Pt (W.map D.j)}
    (hw : E1 (D.v i) w) (h0 : w ≠ 0) : LocalNaiveHeight (D.v i) (m • w + G w) = LocalNaiveHeight (D.v i) w := by
  have a := e1z H hG i m hw
  obtain ⟨b, b'⟩ := hc i w hw h0
  have e := (fg H hG i hw hw).2.2.2.2 m (vm i hm)
  have f := fg H hG i a.1 b
  exact hv_eq hw h0 f.1 ((f.2.2.2.1 (by rw [e]; exact b')).trans e)

theorem cnt {G G₀} (h : InducedConstantPointHom D G G₀) (hc : ContractsInvX D G) {m : ℤ} (hm : (m : K) ≠ 0) :
    D.dg (m • D.g + G D.g) = 2 * Nat.card {P // m • P + G₀ P = 0} ∧
    Finite {P // m • P + G₀ P = 0} ∧ m • D.g + G D.g ≠ 0 ∧
    Function.Surjective (fun P => m • P + G₀ P) := by
  have h1 := (InducedConstantPointHom.id.smul H m).add H h
  set Φ := m • AddMonoidHom.id (Pt (W.map D.j)) + G with hΦ
  set Φ₀ := m • AddMonoidHom.id (Pt W) + G₀ with hΦ₀
  have ap : ∀ x, Φ x = m • x + G x := fun x => rfl
  have ap₀ : ∀ x, Φ₀ x = m • x + G₀ x := fun x => rfl
  have hl : ∀ i, D.ev i (Φ D.g) = 0 → WithZero.log (LocalNaiveHeight (D.v i) (Φ D.g)) = 2 := by
    intro i hi
    rw [h1.ev] at hi
    have l := H.loc i
    set w := D.g - D.c (D.ev i D.g) with hw
    have e : Φ D.g = Φ w := by
      rw [hw, map_sub, h1.c, hi, H.c0, sub_zero]
    have w1 : E1 (D.v i) w := (H.ee1 i w).1 (by
      rw [hw, H.functionField_ev_sub, H.evalConst₂, sub_self])
    have w0 : w ≠ 0 := by
      intro e0
      rw [e0, localHeight_zero_eq_one] at l
      simp at l
    rw [e, ap, local_height_smul_add_contraction H hG hc hm i w1 w0, l]
  have hg : Φ D.g ≠ 0 := by
    obtain ⟨i, hi⟩ := H.bij.2 0
    have hi' : D.ev i D.g = 0 := hi
    have l := hl i (by rw [h1.ev, hi', map_zero])
    intro e0
    rw [e0, localHeight_zero_eq_one] at l
    simp at l
  have hk := H.count h1 hg hl
  have hf := H.finite_ker_of_inducedConstantPointHom h1 hg
  have e : Nat.card {P // Φ₀ P = 0} ≠ 0 := by
    have : Nonempty {P // Φ₀ P = 0} := ⟨⟨0, map_zero _⟩⟩
    exact Nat.card_pos.ne'
  exact ⟨hk, hf, hg, H.surj h1 (by rw [hk]; simpa using e)⟩

theorem finite_ker_and_surjective_smul_add {G G₀} (h : InducedConstantPointHom D G G₀) (hc : ContractsInvX D G) {m : ℤ} (hm : (m : K) ≠ 0) (n : ℤ)
    (hn : ContractsInvX D (n • G)) :
    D.dg (m • D.g + n • G D.g) = 2 * Nat.card {P // m • P + n • G₀ P = 0} ∧
    Finite {P // m • P + n • G₀ P = 0} ∧ m • D.g + n • G D.g ≠ 0 ∧
    Function.Surjective (fun P => m • P + n • G₀ P) :=
  cnt H hG (h.smul H n) hn hm

lemma contractsInvX_zsmul {G} (hc : ContractsInvX D G) (n : ℤ) : ContractsInvX D (n • G) := fun i w hw h0 => by
  obtain ⟨a, b⟩ := hc i w hw h0
  have e := e1z H hG i n a
  exact ⟨e.1, lt_of_le_of_lt e.2 b⟩

end Hy

lemma contractsInvX_comp_self {G : Pt (W.map D.j) →+ Pt (W.map D.j)} (hc : ContractsInvX D G)
    (hi : Function.Injective G) : ContractsInvX D (G.comp G) := fun i w hw h0 => by
  obtain ⟨a, b⟩ := hc i w hw h0
  obtain ⟨a', b'⟩ := hc i (G w) a (fun e => h0 (hi (e.trans (map_zero G).symm)))
  exact ⟨a', b'.trans b⟩

lemma contractsInvX_zero : ContractsInvX D 0 := fun i w hw h0 => by
  refine ⟨E1z, ?_⟩
  have l := one_lt_val_x_of_mem_E1 hw h0
  have : 0 < D.v i (xc w)⁻¹ := by
    rw [map_inv₀]
    exact inv_pos.2 (zero_lt_one.trans l)
  simpa [xc0] using this

end ParallelogramDegreeForm
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace ParallelogramDegreeForm
variable {K : Type} [Field K] {W : WeierstrassCurve K} {D : CurveFunctionField W}

lemma map_pow_of_Rd {L K' Γ : Type} [Field L] [Field K'] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation L Γ} {π : L → K'} (r : IsResidueEmbedding v π) {x : L} (hx : v x ≤ 1) (n : ℕ) :
    π (x ^ n) = π x ^ n := by
  induction n with
  | zero => simpa using r.one
  | succ k ih =>
    rw [pow_succ, pow_succ, r.mul _ _ (by rw [map_pow]; exact pow_le_one₀ zero_le hx) hx, ih]

lemma max_one_pow {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (q : ℕ) :
    max 1 (a ^ q) = (max 1 a) ^ q := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ zero_le h), one_pow]

lemma ev_big {i : D.ι} {φ : Pt (W.map D.j)} (h : ¬ D.v i (xc φ) ≤ 1) : D.ev i φ = 0 := if_neg h

theorem frob (hP : T.PointMapAdditive) (H : Hy D) (σ : D.L →+* D.L) (F : K →+* K) (q : ℕ)
    (hσ : ∀ x, σ x = x ^ q) (hF : ∀ x, F x = x ^ q) (hq : 1 < q) (hW : W.map F = W) :
    ∃ (G : Pt (W.map D.j) →+ Pt (W.map D.j)) (G₀ : Pt W →+ Pt W), (∀ P, G₀ P = pm W W F P) ∧
      InducedConstantPointHom D G G₀ ∧ ContractsInvX D G ∧ Function.Injective G ∧ ∀ φ, D.dg (G φ) = q * D.dg φ := by
  have eW : W.map D.j = (W.map D.j).map σ := by
    rw [WeierstrassCurve.map_map]
    have : σ.comp D.j = D.j.comp F := by
      ext x
      simp [hσ, hF]
    rw [this, ← WeierstrassCurve.map_map, hW]
  obtain ⟨iσ, aσ, xσ⟩ := (hP D.L D.L (W.map D.j)).1 σ _ eW
  obtain ⟨-, aF, -⟩ := (hP K K W).1 F W hW.symm
  have hq0 : q ≠ 0 := by omega
  have hv : ∀ i φ, LocalNaiveHeight (D.v i) (pm _ _ σ φ) = LocalNaiveHeight (D.v i) φ ^ q := fun i φ => by
    unfold LocalNaiveHeight
    rw [xσ, hσ, map_pow, max_one_pow]
  refine ⟨AddMonoidHom.mk' _ aσ, AddMonoidHom.mk' _ aF, fun _ => rfl, ⟨?_, ?_⟩, ?_, iσ, ?_⟩
  · rintro (_ | ⟨x, y, h⟩)
    · rfl
    · obtain ⟨h1, e1⟩ := exists_pointMap_some D.j rfl h
      obtain ⟨h2, e2⟩ := exists_pointMap_some σ eW h1
      obtain ⟨h3, e3⟩ := exists_pointMap_some F hW.symm h
      obtain ⟨h4, e4⟩ := exists_pointMap_some D.j rfl h3
      change pm (W.map D.j) (W.map D.j) σ (pm W (W.map D.j) D.j (.some x y h)) =
        pm W (W.map D.j) D.j (pm W W F (.some x y h))
      rw [e1, e2, e3, e4]
      exact pt_congr _ _ (by simp [hσ, hF]) (by simp [hσ, hF])
  · rintro i (_ | ⟨x, y, h⟩)
    · change D.ev i 0 = pm W W F (D.ev i 0)
      rw [H.e0]
      rfl
    · obtain ⟨h2, e2⟩ := exists_pointMap_some σ eW h
      change D.ev i (pm (W.map D.j) (W.map D.j) σ (.some x y h)) = pm W W F (D.ev i (.some x y h))
      rw [e2]
      by_cases hx : D.v i x ≤ 1
      · obtain ⟨hy, h3, e3⟩ := H.r4 i x y h hx
        have up : ∀ z, D.v i z ≤ 1 → D.v i (σ z) ≤ 1 := fun z hz => by
          rw [hσ, map_pow]
          exact pow_le_one₀ zero_le hz
        obtain ⟨-, h4, e4⟩ := H.r4 i _ _ h2 (up x hx)
        obtain ⟨h5, e5⟩ := exists_pointMap_some F hW.symm h3
        rw [e3, e4, e5]
        exact pt_congr _ _ (by rw [hσ, map_pow_of_Rd (D.rd i) hx, hF])
          (by rw [hσ, map_pow_of_Rd (D.rd i) hy, hF])
      · have l : 1 < D.v i x := not_le.1 hx
        rw [ev_big (φ := .some x y h) hx, ev_big]
        · rfl
        · change ¬ D.v i (σ x) ≤ 1
          rw [hσ, map_pow]
          exact not_le.2 (one_lt_pow₀ l hq0)
  · intro i w hw h0
    have l := one_lt_val_x_of_mem_E1 hw h0
    have p : 0 < D.v i (xc w) := zero_lt_one.trans l
    refine ⟨Or.inr ?_, ?_⟩
    · change 1 < D.v i (xc (pm _ _ σ w))
      rw [xσ, hσ, map_pow]
      exact one_lt_pow₀ l hq0
    · change D.v i (xc (pm _ _ σ w))⁻¹ < _
      rw [xσ, hσ, map_inv₀, map_inv₀, map_pow, ← inv_pow]
      exact pow_lt_self_of_lt_one₀ (inv_pos.2 p) (inv_lt_one_of_one_lt₀ l) hq
  · intro φ
    change ∑ᶠ i, WithZero.log (LocalNaiveHeight (D.v i) (pm _ _ σ φ)) = q * ∑ᶠ i, WithZero.log (LocalNaiveHeight (D.v i) φ)
    simp only [hv, WithZero.log_pow]
    rw [← nsmul_eq_mul, smul_finsum]

end ParallelogramDegreeForm
end EllipticTateModule
end
end
section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace EllipticTateModule
namespace ParallelogramDegreeForm
variable {K : Type} [Field K] {W : WeierstrassCurve K} {D : CurveFunctionField W}

theorem frobenius_charEq_and_degree_eq (H : Hy D) (hG : T.FormalGroupFirstOrder) {G : Pt (W.map D.j) →+ Pt (W.map D.j)} {G₀ : Pt W →+ Pt W}
    (hc : InducedConstantPointHom D G G₀) (ht : ContractsInvX D G) (hi : Function.Injective G) (q : ℕ)
    (hd : ∀ φ, D.dg (G φ) = q * D.dg φ) (a : ℤ)
    (ha : a = q + 1 - Nat.card {P // G₀ P = P}) :
    (∀ P, G₀ (G₀ P) - a • G₀ P + q • P = 0) ∧
    ∀ m n : ℤ, D.dg (m • D.g + n • G D.g) = 2 * (m ^ 2 + a * m * n + q * n ^ 2) := by
  have hQ := H.par
  have hg : D.dg D.g = 2 := D.two
  have g1 := hd D.g
  have g2 := hd (G D.g)
  have one : ((1 : ℤ) : K) ≠ 0 := by simp
  have hbq : QuadraticPolarForm D.dg (G D.g) (G (G D.g)) = q * QuadraticPolarForm D.dg D.g (G D.g) := by
    unfold QuadraticPolarForm
    rw [← map_add]
    simp only [hd]
    ring
  have qf : ∀ m n : ℤ, D.dg (m • D.g + n • G D.g) =
      m * n * QuadraticPolarForm D.dg D.g (G D.g) + m ^ 2 * 2 + n ^ 2 * (q * 2) := fun m n => by
    rw [q2 _ hQ, qsmul _ hQ, qsmul _ hQ, g1, hg]
  have c1 := H.finite_ker_and_surjective_smul_add hG hc ht one (-1) (H.contractsInvX_zsmul hG ht _)
  have k1 : Nat.card {P // (1 : ℤ) • P + (-1 : ℤ) • G₀ P = 0} = Nat.card {P // G₀ P = P} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun P => by
      rw [one_smul, neg_smul, one_smul, ← sub_eq_add_neg, sub_eq_zero, eq_comm]))
  have hb : QuadraticPolarForm D.dg D.g (G D.g) = 2 * a := by
    have := c1.1
    rw [qf, k1] at this
    have : (Nat.card {P // G₀ P = P} : ℤ) = q + 1 - a := by linarith
    linarith
  have qf' : ∀ m n : ℤ, D.dg (m • D.g + n • G D.g) = 2 * (m ^ 2 + a * m * n + q * n ^ 2) :=
    fun m n => by
      rw [qf, hb]
      ring
  refine ⟨?_, qf'⟩
  have c3 := H.finite_ker_and_surjective_smul_add hG hc ht one 1 (H.contractsInvX_zsmul hG ht _)
  have t2 := contractsInvX_comp_self ht hi
  have c2 := H.finite_ker_and_surjective_smul_add hG (hc.comp hc) t2 one (-1) (H.contractsInvX_zsmul hG t2 _)
  let f : Pt W →+ Pt W := AddMonoidHom.id _ - G₀
  let g : Pt W →+ Pt W := AddMonoidHom.id _ + G₀
  have hs : Function.Surjective g := fun R => by
    obtain ⟨P, hP⟩ := c3.2.2.2 R
    exact ⟨P, by simpa [g] using hP⟩
  have kk := card_comp f g hs
  have e1 : Nat.card {P // f (g P) = 0} = Nat.card {P // (1 : ℤ) • P + (-1 : ℤ) • G₀ (G₀ P) = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun P => by
      have : f (g P) = (1 : ℤ) • P + (-1 : ℤ) • G₀ (G₀ P) := by
        simp [f, g, map_add]
        abel
      rw [this]))
  have e2 : Nat.card {P // f P = 0} = Nat.card {P // G₀ P = P} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun P => by
      change P - G₀ P = 0 ↔ _
      rw [sub_eq_zero, eq_comm]))
  have e3 : Nat.card {P // g P = 0} = Nat.card {P // (1 : ℤ) • P + (1 : ℤ) • G₀ P = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (fun P => by simp [g]))
  rw [e1, e2, e3] at kk
  have n3 : (Nat.card {P // (1 : ℤ) • P + (1 : ℤ) • G₀ P = 0} : ℤ) = 1 + a + q := by
    have := c3.1
    rw [qf'] at this
    linarith
  have n1 : (Nat.card {P // G₀ P = P} : ℤ) = q + 1 - a := by linarith
  have n2 : (Nat.card {P // (1 : ℤ) • P + (-1 : ℤ) • G₀ (G₀ P) = 0} : ℤ) =
      (q + 1 - a) * (1 + a + q) := by
    rw [kk]
    push_cast
    rw [n1, n3]
  have hC : QuadraticPolarForm D.dg D.g (G (G D.g)) = 2 * a ^ 2 - 4 * q := by
    have h := c2.1
    change D.dg ((1 : ℤ) • D.g + (-1 : ℤ) • G (G D.g)) = _ at h
    change _ = 2 * (Nat.card {P // (1 : ℤ) • P + (-1 : ℤ) • G₀ (G₀ P) = 0} : ℤ) at h
    rw [q2 _ hQ, qsmul _ hQ, qsmul _ hQ, n2, g2, g1, hg] at h
    linarith
  have hz : D.dg ((1 : ℤ) • G (G D.g) + (-a) • G D.g + (q : ℤ) • D.g) = 0 := by
    rw [quadratic_expand_three _ hQ, polarForm_comm _ (G (G D.g)), hbq, polarForm_comm _ (G (G D.g)), hC,
      polarForm_comm _ (G D.g), hb, g2, g1, hg]
    ring
  have hc' := ((hc.comp hc).smul H 1).add H (hc.smul H (-a)) |>.add H (InducedConstantPointHom.id.smul H (q : ℤ))
  obtain ⟨R, hR⟩ := H.dg0 _ hz
  obtain ⟨i₀, hi₀⟩ := H.bij.2 0
  have hi₀' : D.ev i₀ D.g = 0 := hi₀
  have hv := hc'.ev i₀ D.g
  have hR' : R = 0 := by
    have := H.evalConst₂ i₀ R
    rw [← this, ← hR]
    refine Eq.trans hv ?_
    rw [hi₀', map_zero]
  intro P
  obtain ⟨i, rfl⟩ := H.bij.2 P
  have h := hc'.ev i D.g
  have h' : D.ev i ((1 : ℤ) • G (G D.g) + (-a) • G D.g + (q : ℤ) • D.g) = 0 := by
    rw [hR, hR', H.c0, H.e0]
  have h3 := h.symm.trans h'
  simpa [sub_eq_add_neg] using h3

end ParallelogramDegreeForm

theorem n1 (hP : T.PointMapAdditive) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hC : T.FunctionFieldPlacesExist) (hD : T.DegreeIsQuadraticForm) : T.N1 := by
  intro K _ _ W n hΔ hn
  obtain ⟨D⟩ := hC K W hΔ
  have H := ParallelogramDegreeForm.hy hP hR hD D hΔ
  have hc := (ParallelogramDegreeForm.InducedConstantPointHom.id (D := D)).smul H (n : ℤ)
  have hd : D.dg ((n : ℤ) • D.g) ≠ 0 := by
    have hg : D.dg D.g = 2 := D.two
    rw [ParallelogramDegreeForm.qsmul _ H.par, hg]
    positivity
  have h0 : (n : ℤ) • D.g ≠ 0 := fun e => hd (by rw [e]; exact H.curve_degree_zero)
  have fin := H.finite_ker_of_inducedConstantPointHom hc h0
  have su := H.surj hc hd
  refine ⟨fun Q => ?_, ?_, fun hn' => ?_⟩
  · obtain ⟨P, hP⟩ := su Q
    exact ⟨P, by simpa using hP⟩
  · exact Finite.of_equiv {P : Pt W // ((n : ℤ) • AddMonoidHom.id (Pt W)) P = 0}
      (Equiv.subtypeEquivRight (fun P => by simp))
  · have e : ((n : ℤ) : K) ≠ 0 := by simpa using hn'
    have c := H.cnt hG (G := 0) (G₀ := 0) ⟨fun R => by simp [H.c0], fun i φ => by simp [H.e0]⟩
      ParallelogramDegreeForm.contractsInvX_zero e
    have hg : D.dg D.g = 2 := D.two
    have h1 := c.1
    simp only [AddMonoidHom.zero_apply, add_zero] at h1
    rw [ParallelogramDegreeForm.qsmul _ H.par, hg] at h1
    have e' : Nat.card {P : Pt W // n • P = 0} = Nat.card {P : Pt W // (n : ℤ) • P = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun P => by simp))
    rw [e']
    zify
    linarith

theorem n2 (hP : T.PointMapAdditive) (hG : T.FormalGroupFirstOrder) (hR : T.ReductionIsHom) (hC : T.FunctionFieldPlacesExist) (hD : T.DegreeIsQuadraticForm) : T.N2 := by
  intro K _ _ p f q _ W F a hp hf hq hF hW hΔ ha
  obtain ⟨D⟩ := hC K W hΔ
  have H := ParallelogramDegreeForm.hy hP hR hD D hΔ
  have : Fact p.Prime := ⟨hp⟩
  have : CharP D.L p := charP_of_injective_ringHom D.j.injective p
  let σ : D.L →+* D.L := iterateFrobenius D.L p f
  have hσ : ∀ x, σ x = x ^ q := fun x => by rw [hq]; exact iterateFrobenius_def _ _ _
  have h1 : 1 < q := by
    rw [hq]
    exact Nat.one_lt_pow hf.ne' hp.one_lt
  obtain ⟨G, G₀, e, hc, ht, hi, hd⟩ := ParallelogramDegreeForm.frob hP H σ F q hσ hF h1 hW
  have hFf : (⇑F : K → K) = (· ^ q) := funext hF
  have ha' : a = q + 1 - Nat.card {P // G₀ P = P} := by
    rw [ha, T.trF, ← hFf]
    simp only [e]
  obtain ⟨r1, r2⟩ := ParallelogramDegreeForm.frobenius_charEq_and_degree_eq H hG hc ht hi q hd a ha'
  refine ⟨fun P => by simpa [e] using r1 P, ?_, fun m n hm => ?_⟩
  · have h := H.nn ((-a) • D.g + (2 : ℤ) • G D.g)
    rw [r2] at h
    nlinarith
  · have hm' : (m : K) ≠ 0 := fun h => hm ((CharP.intCast_eq_zero_iff K p m).1 h)
    have c := H.finite_ker_and_surjective_smul_add hG hc ht hm' n (H.contractsInvX_zsmul hG ht _)
    have e' : Nat.card {P // m • P + n • pm W W F P = 0} = Nat.card {P // m • P + n • G₀ P = 0} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun P => by rw [e]))
    have hk : (Nat.card {P // m • P + n • G₀ P = 0} : ℤ) = m ^ 2 + a * m * n + q * n ^ 2 := by
      have := c.1
      rw [r2] at this
      linarith
    rw [e', hk]
    refine ⟨rfl, ?_⟩
    rw [← hk]
    have := c.2.1
    have : Nonempty {P // m • P + n • G₀ P = 0} := ⟨⟨0, by simp⟩⟩
    exact_mod_cast Nat.card_pos

end EllipticTateModule
end
end
