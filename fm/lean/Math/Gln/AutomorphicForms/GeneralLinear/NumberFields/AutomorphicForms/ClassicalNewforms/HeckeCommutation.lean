import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.HeckeDefs

open NumberField Filter Complex CongruenceSubgroup MeasureTheory
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ModularForm Manifold

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.Hecke

class H (κ : ArchimedeanType) : Prop where
  space : St_space κ
  four : St_four κ
  dict : FormSpaceCharacterization₂ κ
  petersson₂ : PeterssonInnerProductCore κ
  level : ∀ N (χ : DirichletCharacter ℂ N), 0 < N → St_level κ χ

variable {κ : ArchimedeanType} [hκ : H κ] {N : ℕ} {χ : DirichletCharacter ℂ N} {f g h : ℍ → ℂ}

lemma form_iff (hN : 0 < N) : IsForm κ χ f ↔ f ∈ S κ χ := (hκ.dict N hN).1 χ f
lemma act_mul (f) {x y : M2} (h : (x * y).det ≠ 0) : act κ f (x * y) = act κ (act κ f x) y := hκ.space.2.1 f x y h
lemma act_sc (f) {x : ℚ} (h : 0 < x) : act κ f (dg x x) = f := hκ.space.2.2.1 f x h
lemma act_V (a : f ∈ V κ) {x : M2} (h : x.det ≠ 0) : act κ f x ∈ V κ := (hκ.space.2.2.2.1 f x h).2.2.1 a
lemma S_fin (hN : 0 < N) : FiniteDimensional ℂ (S κ χ) := by
  have := (hκ.dict N hN).2
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f | f ∈ V κ ∧ Fix κ (Gamma N) f}) fun f a => Submodule.subset_span ⟨a.1, fun γ hγ => ?_⟩
  rw [Gamma_mem] at hγ
  rw [a.2 γ hγ.2.2.1, hγ.2.2.2, map_one, one_smul]

lemma conj_peterssonInner (a : f ∈ V κ) (b : g ∈ V κ) : conj (ip κ g f) = ip κ f g := by
  obtain ⟨P, hP⟩ := hκ.petersson₂.1
  simpa only [hP] using! P.conj_inner_symm ⟨f, a⟩ ⟨g, b⟩
lemma peterssonInner_add_left₂ (a : f ∈ V κ) (b : g ∈ V κ) (c : h ∈ V κ) : ip κ (f + g) h = ip κ f h + ip κ g h := by
  obtain ⟨P, hP⟩ := hκ.petersson₂.1
  simpa only [hP] using! P.add_left ⟨f, a⟩ ⟨g, b⟩ ⟨h, c⟩
lemma peterssonInner_smul_left₂ (x : ℂ) (a : f ∈ V κ) (b : g ∈ V κ) : ip κ (x • f) g = conj x * ip κ f g := by
  obtain ⟨P, hP⟩ := hκ.petersson₂.1
  simpa only [hP] using! P.smul_left ⟨f, a⟩ ⟨g, b⟩ x
lemma peterssonInner_self_re_nonneg (a : f ∈ V κ) : 0 ≤ (ip κ f f).re := by
  obtain ⟨P, hP⟩ := hκ.petersson₂.1
  simpa only [hP] using! P.re_inner_nonneg ⟨f, a⟩
lemma eq_zero_of_ip_self_eq_zero₂ (a : f ∈ V κ) (e : ip κ f f = 0) : f = 0 := by
  obtain ⟨P, hP⟩ := hκ.petersson₂.1
  exact congrArg Subtype.val (P.definite ⟨f, a⟩ (by rw [hP]; exact e))
lemma peterssonInner_add_right (a : f ∈ V κ) (b : g ∈ V κ) (c : h ∈ V κ) : ip κ h (f + g) = ip κ h f + ip κ h g := by
  rw [← conj_peterssonInner c (add_mem a b), peterssonInner_add_left₂ a b c, map_add, conj_peterssonInner c a, conj_peterssonInner c b]
lemma peterssonInner_smul_right (x : ℂ) (a : f ∈ V κ) (b : g ∈ V κ) : ip κ f (x • g) = x * ip κ f g := by
  rw [← conj_peterssonInner a (Submodule.smul_mem _ _ b), peterssonInner_smul_left₂ x b a, map_mul, conj_peterssonInner a b, conj_conj]
lemma peterssonInner_zero_right (a : f ∈ V κ) : ip κ f 0 = 0 := by simpa using peterssonInner_smul_right 0 a a
lemma peterssonInner_zero_left (a : f ∈ V κ) : ip κ 0 f = 0 := by simpa using peterssonInner_smul_left₂ 0 a a
lemma peterssonInner_sub_right (a : f ∈ V κ) (b : g ∈ V κ) (c : h ∈ V κ) : ip κ h (f - g) = ip κ h f - ip κ h g := by
  rw [eq_sub_iff_add_eq, ← peterssonInner_add_right (sub_mem a b) b c, sub_add_cancel]
lemma peterssonInner_sub_left (a : f ∈ V κ) (b : g ∈ V κ) (c : h ∈ V κ) : ip κ (f - g) h = ip κ f h - ip κ g h := by
  rw [eq_sub_iff_add_eq, ← peterssonInner_add_left₂ (sub_mem a b) b c, sub_add_cancel]
lemma peterssonInner_sum_right {ι} (s : Finset ι) (F : ι → ℍ → ℂ) (a : ∀ i, F i ∈ V κ) (c : h ∈ V κ) : ip κ h (∑ i ∈ s, F i) = ∑ i ∈ s, ip κ h (F i) := by
  induction s using Finset.induction_on with
  | empty => simpa using peterssonInner_zero_right c
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, peterssonInner_add_right (a i) (sum_mem fun i _ => a i) c, ih]
lemma peterssonInner_act_act (a : f ∈ V κ) (b : g ∈ V κ) {x : M2} (h : 0 < x.det) : ip κ (act κ f x) (act κ g x) = ip κ f g := (hκ.petersson₂.2 f a g b).2.1 x h
lemma ip_refl_refl (a : f ∈ V κ) (b : g ∈ V κ) : ip κ (κ.refl f) (κ.refl g) = ip κ f g := (hκ.petersson₂.2 f a g b).1
lemma ip_eq_zero_of_mem_span {s : Set (ℍ → ℂ)} (hs : ∀ g ∈ s, g ∈ V κ ∧ ip κ g f = 0) (a : f ∈ V κ) (b : g ∈ Submodule.span ℂ s) : ip κ g f = 0 := by
  have le : Submodule.span ℂ s ≤ V κ := Submodule.span_le.2 fun g hg => (hs g hg).1
  induction b using Submodule.span_induction with
  | mem x hx => exact (hs x hx).2
  | zero => exact peterssonInner_zero_left a
  | add x y hx hy ex ey => rw [peterssonInner_add_left₂ (le hx) (le hy) a, ex, ey, add_zero]
  | smul c x hx ex => rw [peterssonInner_smul_left₂ c (le hx) a, ex, mul_zero]
lemma proj (X : Submodule ℂ (ℍ → ℂ)) [FiniteDimensional ℂ X] (hX : X ≤ V κ) (a : f ∈ V κ) : ∃ x ∈ X, ∀ y ∈ X, ip κ y (f - x) = 0 := by
  obtain ⟨P, hP⟩ := hκ.petersson₂.1
  have : FiniteDimensional ℂ (X.comap (V κ).subtype) := (Submodule.comapSubtypeEquivOfLe hX).symm.finiteDimensional
  obtain ⟨x, hx, h⟩ := proj_abs P (X.comap (V κ).subtype) ⟨f, a⟩
  exact ⟨x, hx, fun y hy => by simpa only [hP] using! h ⟨y, hX hy⟩ hy⟩

lemma co_eq {c} (a : Expands κ f c) : co κ f = c := (hκ.four.1 f c a).1
omit hκ in
lemma S_up (a : f ∈ S κ χ) : act κ f (up 1) = f := by
  have : up 1 = q ModularGroup.T := by ext i j; fin_cases i <;> fin_cases j <;> simp [up, q, ModularGroup.T]
  rw [this, act_q, a.2 _ (Gamma0_mem.2 (by simp [ModularGroup.T]))]; simp [ModularGroup.T]
lemma S_ex (a : f ∈ S κ χ) : Expands κ f (co κ f) := by
  obtain ⟨A, h⟩ := hκ.four.2
  exact (h f a.1 (S_up a)).1
lemma co_neg (a : f ∈ S κ χ) {n : ℤ} (hn : 0 < n) : co κ f (-n) = if κ.k = 0 then co κ (κ.refl f) n else 0 := by
  obtain ⟨A, h⟩ := hκ.four.2
  exact (h f a.1 (S_up a)).2.2 n hn
lemma co_smul (x : ℂ) (a : f ∈ S κ χ) : co κ (x • f) = x • co κ f := co_eq (ex_smul x (S_ex a))
lemma co_lin (x : ℂ) (a : f ∈ S κ χ) (b : g ∈ S κ χ) : co κ (x • f + g) = x • co κ f + co κ g := co_eq (ex_lin x (S_ex a) (S_ex b))
lemma refl_S (hN : 0 < N) (a : f ∈ S κ χ) : κ.refl f ∈ S κ χ :=
  (form_iff hN).1 ((hκ.level N χ hN).2.2 f ((form_iff hN).2 a)).1

def Up (p : ℕ) : Module.End ℂ (ℤ → ℂ) where
  toFun c n := c (p * n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def CoefficientDilation (d : ℕ) : Module.End ℂ (ℤ → ℂ) where
  toFun c n := if (d : ℤ) ∣ n then c (n / d) else 0
  map_add' _ _ := by ext n; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext n; simp
def HeckeOperatorOnCoeffs (p : ℕ) (x : ℂ) : Module.End ℂ (ℤ → ℂ) := (√(p : ℝ) : ℂ)⁻¹ • (x • CoefficientDilation p + (p : ℂ) • Up p)
omit hκ
lemma Up_Up (p q : ℕ) : Commute (Up p) (Up q) := by
  refine LinearMap.ext fun c => funext fun n => ?_
  show c (q * (p * n)) = c (p * (q * n))
  rw [mul_left_comm]
lemma Dn_mul {p q : ℕ} (hp : 0 < p) : CoefficientDilation p * CoefficientDilation q = CoefficientDilation (p * q) := by
  refine LinearMap.ext fun c => funext fun n => ?_
  show (if (p : ℤ) ∣ n then (if (q : ℤ) ∣ n / p then c (n / p / q) else 0) else 0) = if ((p * q : ℕ) : ℤ) ∣ n then c (n / (p * q : ℕ)) else 0
  have hp' : (p : ℤ) ≠ 0 := by positivity
  push_cast
  by_cases h : (p : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := h
    simp [Int.mul_ediv_cancel_left _ hp', mul_dvd_mul_iff_left hp', Int.mul_ediv_mul_of_pos _ _ (show (0:ℤ) < p by positivity)]
  · simp [h, show ¬ (p * q : ℤ) ∣ n from fun h' => h (dvd_of_mul_right_dvd h')]
lemma Dn_Dn {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : Commute (CoefficientDilation p) (CoefficientDilation q) := by
  rw [Commute, SemiconjBy, Dn_mul hp, Dn_mul hq, mul_comm]
lemma Up_Dn {p q : ℕ} (h : p.Coprime q) : Commute (Up p) (CoefficientDilation q) := by
  refine LinearMap.ext fun c => funext fun n => ?_
  show (if (q : ℤ) ∣ p * n then c (p * n / q) else 0) = if (q : ℤ) ∣ n then c (p * (n / q)) else 0
  by_cases h' : (q : ℤ) ∣ n
  · simp [h', h'.mul_left, Int.mul_ediv_assoc _ h']
  · simp [h', show ¬ (q : ℤ) ∣ p * n from fun e => h' ((Nat.isCoprime_iff_coprime.2 h.symm).dvd_of_dvd_mul_left e)]
lemma commute_Tc_Dn_of_coprime {p q : ℕ} (x) (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) : Commute (HeckeOperatorOnCoeffs p x) (CoefficientDilation q) :=
  (((Dn_Dn hp hq).smul_left _).add_left ((Up_Dn h).smul_left _)).smul_left _
lemma commute_Tc_Tc_of_coprime {p q : ℕ} (x y) (hp : 0 < p) (hq : 0 < q) (h : p.Coprime q) : Commute (HeckeOperatorOnCoeffs p x) (HeckeOperatorOnCoeffs q y) :=
  (((commute_Tc_Dn_of_coprime x hp hq h).smul_right _).add_right (((((Up_Dn h.symm).symm.smul_left _).add_left ((Up_Up p q).smul_left _)).smul_left _).smul_right _)).smul_right _
lemma sqrt_mul_heckeOperatorOnCoeffs {p : ℕ} (hp : 0 < p) (x c n) : √(p : ℝ) * HeckeOperatorOnCoeffs p x c n = p * c (p * n) + if (p : ℤ) ∣ n then x * c (n / p) else 0 := by
  have := sq_pos hp
  simp [HeckeOperatorOnCoeffs, Up, CoefficientDilation]; split_ifs <;> field_simp <;> ring
include hκ

lemma ex_T {c} {p : ℕ} (hp : 0 < p) (a : Expands κ f c) : Expands κ (hecke κ χ f p) (HeckeOperatorOnCoeffs p (χ p) c) := by
  obtain ⟨h1, h2⟩ := (hκ.four.1 f c a).2.2.2 p hp
  have := ex_smul (√(p : ℝ) : ℂ)⁻¹ (ex_lin (χ p) h1 h2)
  rwa [← hecke_eq f hp, inv_smul_smul₀ (sq_pos hp)] at this
lemma ex_B {c} {d : ℕ} (hd : 0 < d) (a : Expands κ f c) : Expands κ (act κ f (dg d 1)) (CoefficientDilation d c) := ((hκ.four.1 f c a).2.2.2 d hd).1
lemma ex_D {c} {d : ℕ} (hd : 0 < d) (a : Expands κ f c) : Expands κ (dilateUpperHalfPlane f d) (((√(d : ℝ) : ℂ) ^ κ.k)⁻¹ • CoefficientDilation d c) := by
  have := ex_smul ((√(d : ℝ) : ℂ) ^ κ.k)⁻¹ (ex_B hd a)
  rwa [act_dil f hd, inv_smul_smul₀ (zpow_ne_zero _ (sq_pos hd))] at this
lemma ex_J {c} (a : Expands κ f c) : Expands κ (act κ f (dg (-1) 1)) (star c) := (hκ.four.1 f c a).2.2.1
lemma T_T {c} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : Expands κ f c) : hecke κ χ (hecke κ χ f p) q = hecke κ χ (hecke κ χ f q) p := by
  by_cases e : p = q
  · rw [e]
  refine ex_ext (ex_T hq.pos (ex_T hp.pos a)) ?_
  rw [← Module.End.mul_apply, ← (commute_Tc_Tc_of_coprime _ _ hp.pos hq.pos ((Nat.coprime_primes hp hq).2 e)).eq]
  exact ex_T hp.pos (ex_T hq.pos a)
lemma T_D {c} {p d M : ℕ} {ψ : DirichletCharacter ℂ M} (hp : 0 < p) (hd : 0 < d) (h : p.Coprime d) (e : χ p = ψ p) (a : Expands κ f c) :
    hecke κ χ (dilateUpperHalfPlane f d) p = dilateUpperHalfPlane (hecke κ ψ f p) d := by
  refine ex_ext (ex_T hp (ex_D hd a)) ?_
  rw [map_smul, ← Module.End.mul_apply, (commute_Tc_Dn_of_coprime _ hp hd h).eq, e]
  exact ex_D hd (ex_T hp a)
lemma T_R {c} {p : ℕ} (hp : 0 < p) (a : Expands κ f c) : hecke κ χ (κ.refl f) p = κ.refl (hecke κ χ f p) := by
  cases κ with
  | hol w => rfl
  | maass t =>
    have key : ∀ f c, Expands (.maass t) f c → Expands (.maass t) ((ArchimedeanType.maass t).refl f) fun n => c (-n) := by
      rintro f c ⟨a0, ⟨A, a1⟩, a2⟩
      refine ⟨by simpa, ⟨A, fun n => a1 _⟩, fun z => ?_⟩
      have e1 : (J • z).im = z.im := by rw [← coe_im, coe_J_smul]; simp
      have e2 : (J • z).re = -z.re := by rw [← coe_re, coe_J_smul]; simp
      have := (Equiv.neg ℤ).hasSum_iff.2 (a2 (J • z))
      rw [e1, e2] at this
      convert this using 1
      · ext n; simp
      · rfl
    refine ex_ext (ex_T hp (key _ _ a)) ?_
    convert key _ _ (ex_T (χ := χ) hp a) using 1
    ext n
    refine mul_left_cancel₀ (sq_pos hp) ?_
    rw [sqrt_mul_heckeOperatorOnCoeffs hp, sqrt_mul_heckeOperatorOnCoeffs hp]
    by_cases h : (p : ℤ) ∣ n <;> simp [h, Int.neg_ediv_of_dvd]

end GeneralLinearForms.ClassicalNewforms.Hecke
