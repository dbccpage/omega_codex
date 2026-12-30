import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.AffineWeylGroup
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Satake
open Matrix Cartan
open MvPolynomial (X aeval IsWeightedHomogeneous)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Cartan ι}

abbrev Pol (ι : Type) := MvPolynomial (Option ι) ℂ

structure Fractions (ι : Type) where
  K : Type
  [field : Field K]
  [pol : Algebra (Pol ι) K]
  [const : Algebra ℂ K]
  [tower : IsScalarTower ℂ (Pol ι) K]
  [frac : IsFractionRing (Pol ι) K]

def fractions (ι : Type) : Fractions ι := Classical.choice ⟨⟨FractionRing (Pol ι)⟩⟩

def Frac (ι : Type) : Type := (fractions ι).K
instance : Field (Frac ι) := (fractions ι).field
instance : Algebra (Pol ι) (Frac ι) := (fractions ι).pol
instance : Algebra ℂ (Frac ι) := (fractions ι).const
instance : IsScalarTower ℂ (Pol ι) (Frac ι) := (fractions ι).tower
instance : IsFractionRing (Pol ι) (Frac ι) := (fractions ι).frac
instance : CharZero (Frac ι) := (algebraMap ℂ _).charZero_iff (RingHom.injective _) |>.1 inferInstance

def frac : Pol ι →ₐ[ℂ] Frac ι := IsScalarTower.toAlgHom ..

theorem frac_injective : Function.Injective (frac (ι := ι)) := IsFractionRing.injective (Pol ι) _

@[simp] theorem frac_eq_zero {p : Pol ι} : frac p = 0 ↔ p = 0 := map_eq_zero_iff _ frac_injective

theorem exists_div (a : Frac ι) : ∃ n d, d ≠ 0 ∧ a = frac n / frac d :=
  let ⟨n, d, h, e⟩ := IsFractionRing.div_surjective (A := Pol ι) a
  ⟨n, d, nonZeroDivisors.ne_zero h, e.symm⟩

def wtP : (ι → ℤ) →+ Pol ι := .mk' (fun μ => ∑ i, μ i • X (some i)) (by simp [add_mul, Finset.sum_add_distrib])

@[simp] theorem wtP_single (i : ι) : wtP (Pi.single i 1) = X (some i) := by simp [wtP, Pi.single_apply]

theorem aeval_wtP (x : Option ι → ℂ) (μ) : aeval x (wtP μ) = ∑ i, μ i * x (some i) := by simp [wtP]

def wt : (ι → ℤ) →+ Frac ι := (frac : Pol ι →ₐ[ℂ] _).toAddMonoidHom.comp wtP

theorem frac_wtP (μ : ι → ℤ) : frac (wtP μ) = wt μ := rfl

def δ : Frac ι := frac (X none)

theorem δ_ne_zero : (δ : Frac ι) ≠ 0 := by simp [δ]

def affineRootPolynomial (a : C.AffRoot) : Pol ι := wtP a.root.wt + (a.level : Pol ι) * X none

def root (a : C.AffRoot) : Frac ι := wt a.root.wt + (a.level : Frac ι) * δ

theorem frac_affineRootPolynomial (a : C.AffRoot) : frac (affineRootPolynomial a) = root a := by simp [root, affineRootPolynomial, δ, frac_wtP]

@[simp] theorem root_neg (a : C.AffRoot) : root (-a) = -root a := by simp [root, add_comm]

def atCo (ν : ι → ℤ) (k : ℂ) : Pol ι →ₐ[ℂ] ℂ := aeval fun o => o.elim k (ν ·)

@[simp] theorem atCo_wtP (ν μ : ι → ℤ) (k) : atCo ν k (wtP μ) = (μ ⬝ᵥ ν : ℤ) := by rw [atCo, aeval_wtP]; simp [dotProduct]

@[simp] theorem atCo_none (ν : ι → ℤ) (k) : atCo ν k (X none) = k := by simp [atCo]

@[simp] theorem root_ne_zero (a : C.AffRoot) : root a ≠ 0 := by
  rw [← frac_affineRootPolynomial, Ne, frac_eq_zero]
  exact fun h => by simpa [affineRootPolynomial] using congr(atCo a.root.co 0 $h)

theorem wt_injective : Function.Injective (wt (ι := ι)) := fun μ κ h => funext fun i => by
  simpa using congr(atCo (Pi.single i 1) 0 $(frac_injective (a₁ := wtP μ) (a₂ := wtP κ) h))

def affineWeylPolynomialAction₂ (w : C.AffWeyl) : Pol ι →ₐ[ℂ] Pol ι :=
  aeval fun o => o.elim (X none) fun i => wtP (w.lin.wt (Pi.single i 1)) + ((w.lin.wt (Pi.single i 1) ⬝ᵥ w.shift : ℤ) : Pol ι) * X none

@[simp] theorem affineWeylPolynomialAction_X_none (w : C.AffWeyl) : affineWeylPolynomialAction₂ w (X none) = X none := by simp [affineWeylPolynomialAction₂]

theorem affineWeylPolynomialAction_wtP (w : C.AffWeyl) (μ) : affineWeylPolynomialAction₂ w (wtP μ) = wtP (w.lin.wt μ) + ((w.lin.wt μ ⬝ᵥ w.shift : ℤ) : Pol ι) * X none := by
  induction μ using Pi.single_induction with
  | zero => simp
  | add f g p q => simp only [map_add, p, q, add_dotProduct, Int.cast_add]; ring
  | single i k =>
    rw [show (Pi.single i k : ι → ℤ) = k • Pi.single i 1 by rw [← Pi.single_smul]; simp]
    simp only [map_zsmul, smul_dotProduct, wtP_single]; simp [affineWeylPolynomialAction₂, mul_assoc]

theorem pol_ext {A : Type} [CommRing A] [Algebra ℂ A] {f g : Pol ι →ₐ[ℂ] A} (p : f (X none) = g (X none)) (q : ∀ μ, f (wtP μ) = g (wtP μ)) (r) :
    f r = g r := by
  congr 1; ext1 (_ | i)
  exacts [p, by simpa using q (Pi.single i 1)]

@[simp] theorem affineWeylPolynomialAction_one (r) : affineWeylPolynomialAction₂ (1 : C.AffWeyl) r = r := pol_ext (g := .id ..) (by simp) (by simp [affineWeylPolynomialAction_wtP]) r

theorem affineWeylPolynomialAction_mul (v w : C.AffWeyl) (r) : affineWeylPolynomialAction₂ (v * w) r = affineWeylPolynomialAction₂ v (affineWeylPolynomialAction₂ w r) :=
  pol_ext (g := (affineWeylPolynomialAction₂ v).comp (affineWeylPolynomialAction₂ w)) (by simp) (fun μ => by simp [affineWeylPolynomialAction_wtP]; ring) r

def act (w : C.AffWeyl) : Frac ι →+* Frac ι := IsFractionRing.lift (g := (frac.comp (affineWeylPolynomialAction₂ w)).toRingHom)
  (frac_injective.comp (Function.LeftInverse.injective (g := affineWeylPolynomialAction₂ w⁻¹) fun r => by simp [← affineWeylPolynomialAction_mul]))

theorem act_frac (w : C.AffWeyl) (r) : act w (frac r) = frac (affineWeylPolynomialAction₂ w r) := IsFractionRing.lift_algebraMap ..

attribute [irreducible] act

instance : MulSemiringAction C.AffWeyl (Frac ι) where
  smul w := act w
  one_smul a := show act _ a = a by obtain ⟨n, d, -, rfl⟩ := exists_div a; simp [act_frac]
  mul_smul v w a := show act _ a = act v (act w a) by obtain ⟨n, d, -, rfl⟩ := exists_div a; simp [act_frac, affineWeylPolynomialAction_mul]
  smul_zero w := map_zero (act w)
  smul_add w := map_add (act w)
  smul_one w := map_one (act w)
  smul_mul w := map_mul (act w)

variable (w : C.AffWeyl) (a : C.AffRoot)

theorem smul_frac (r) : w • frac r = frac (affineWeylPolynomialAction₂ w r) := act_frac w r

@[simp] theorem smul_const (c : ℂ) : w • algebraMap ℂ (Frac ι) c = algebraMap ℂ _ c := by rw [← frac.commutes, smul_frac, AlgHom.commutes]

instance : SMulCommClass C.AffWeyl ℂ (Frac ι) := ⟨by simp [Algebra.smul_def]⟩

@[simp] theorem smul_const_smul (c : ℂ) (r : Frac ι) : w • c • r = c • w • r := smul_comm ..

@[simp] theorem smul_int (k : ℤ) : w • (k : Frac ι) = k := map_intCast (act w) k

@[simp] theorem smul_div (r s : Frac ι) : w • (r / s) = w • r / w • s := map_div₀ (act w) r s

@[simp] theorem smul_δ : w • (δ : Frac ι) = δ := by simp [δ, smul_frac]

theorem smul_wt (μ) : w • wt μ = wt (w.lin.wt μ) + ((w.lin.wt μ ⬝ᵥ w.shift : ℤ) : Frac ι) * δ := by simp [← frac_wtP, smul_frac, affineWeylPolynomialAction_wtP, δ]

@[simp] theorem smul_root : w • root a = root (w • a) := by simp [root, smul_wt]; ring

@[simp] theorem refl_refl (r : Frac ι) : a.refl • a.refl • r = r := by simp [← mul_smul]

theorem refl_wt (μ) : a.refl • wt μ = wt μ - ((μ ⬝ᵥ a.root.co : ℤ) : Frac ι) * root a := by
  simp only [smul_wt, AffRoot.refl_lin, AffRoot.refl_shift, Root.refl_wt, map_sub, map_zsmul, dotProduct_smul, sub_dotProduct, smul_dotProduct]
  simp [root]; ring

variable (ι) in
def forms (d : ℤ) : Submodule ℂ (Frac ι) := (MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Option ι → ℤ) d).map frac.toLinearMap

variable {r s : Frac ι} {i j d : ℤ}

instance : SetLike.GradedMonoid (forms ι) where
  one_mem := ⟨1, MvPolynomial.isWeightedHomogeneous_one .., map_one frac⟩
  mul_mem := by rintro i j _ _ ⟨r, p, rfl⟩ ⟨s, q, rfl⟩; exact ⟨r * s, IsWeightedHomogeneous.mul p q, map_mul frac ..⟩

theorem one_mem_forms : 1 ∈ forms ι 0 := SetLike.one_mem_graded _

theorem mul_mem_forms (p : r ∈ forms ι i) (q : s ∈ forms ι j) (e : i + j = d := by omega) : r * s ∈ forms ι d := e ▸ SetLike.mul_mem_graded p q

theorem pow_mem_forms (p : r ∈ forms ι 1) (n : ℕ) : r ^ n ∈ forms ι n := by simpa using SetLike.pow_mem_graded n p

theorem X_mem (o) : frac (X o) ∈ forms ι 1 := ⟨_, MvPolynomial.isWeightedHomogeneous_X ℂ 1 o, rfl⟩

theorem δ_mem : δ ∈ forms ι 1 := X_mem _

theorem int_mem (k : ℤ) : (k : Frac ι) ∈ forms ι 0 := SetLike.intCast_mem_graded _ k

theorem wt_mem (μ) : wt μ ∈ forms ι 1 := by
  simp only [← frac_wtP, wtP, AddMonoidHom.mk'_apply, map_sum, map_zsmul]
  exact sum_mem fun i _ => zsmul_mem (X_mem _) _

theorem root_mem : root a ∈ forms ι 1 := add_mem (wt_mem _) (mul_mem_forms (int_mem _) δ_mem)

theorem forms_induction {P : ℤ → Frac ι → Prop} (h : r ∈ forms ι d) (zero : ∀ d, P d 0) (one : P 0 1) (add : ∀ d r s, P d r → P d s → P d (r + s))
    (smul : ∀ d r (c : ℂ), P d r → P d (c • r)) (mul : ∀ d r s, r ∈ forms ι d → s ∈ forms ι 1 → (s = δ ∨ ∃ μ, s = wt μ) → P d r → P (d + 1) (s * r)) :
    P d r := by
  obtain ⟨p, h, rfl⟩ := h
  have mono (m : Multiset (Option ι)) : frac (m.map X).prod ∈ forms ι m.card ∧ P m.card (frac (m.map X).prod) := by
    induction m using Multiset.induction with
    | empty => simpa using ⟨one_mem_forms, one⟩
    | cons o m ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, Multiset.card_cons]
      refine ⟨mul_mem_forms (X_mem o) ih.1, mul _ _ _ ih.1 (X_mem o) ?_ ih.2⟩
      obtain _ | i := o
      exacts [.inl rfl, .inr ⟨Pi.single i 1, by simp [← frac_wtP]⟩]
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simpa using zero d
  | add _ _ _ _ p q => simpa using add _ _ _ p q
  | monomial m c e =>
    convert smul _ _ c (mono m.toMultiset).2
    · simp [← e, Finsupp.weight_apply]
    · rw [← map_smul, MvPolynomial.monomial_eq, MvPolynomial.C_mul', Finset.prod_multiset_map_count]; simp [Finsupp.prod]

theorem forms_le (h : r ∈ forms ι d) : (d < 0 → r = 0) ∧ (d = 0 → ∃ c : ℂ, r = c • 1) := by
  refine forms_induction (P := fun d r => (d < 0 → r = 0) ∧ (d = 0 → ∃ c : ℂ, r = c • 1)) h (fun _ => ⟨by simp, fun _ => ⟨0, by simp⟩⟩)
    ⟨by simp, fun _ => ⟨1, by simp⟩⟩ (fun d r s p q => ⟨fun h => by simp [p.1 h, q.1 h], fun h => ?_⟩)
    (fun d r c p => ⟨fun h => by simp [p.1 h], fun h => ?_⟩) fun d r s _ _ _ p => ⟨fun h => by simp [p.1 (by omega)], fun h => ⟨0, by simp [p.1 (by omega)]⟩⟩
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (p.2 h) (q.2 h); exact ⟨_, (add_smul ..).symm⟩
  · obtain ⟨a, rfl⟩ := p.2 h; exact ⟨_, smul_smul ..⟩

theorem forms_neg (h : r ∈ forms ι d) (lt : d < 0 := by omega) : r = 0 := (forms_le h).1 lt

theorem forms_zero (h : r ∈ forms ι 0) : ∃ c : ℂ, r = c • 1 := (forms_le h).2 rfl

theorem smul_mem_forms (h : r ∈ forms ι d) : w • r ∈ forms ι d := by
  refine forms_induction (P := fun d r => w • r ∈ forms ι d) h (by simp) (by simpa using one_mem_forms) (fun _ _ _ p q => by simpa using add_mem p q)
    (fun _ _ c p => by simpa using Submodule.smul_mem _ c p) fun d r s _ _ e p => ?_
  rw [smul_mul']
  refine mul_mem_forms (i := 1) ?_ p
  obtain rfl | ⟨μ, rfl⟩ := e
  exacts [by simpa using δ_mem, smul_wt w μ ▸ add_mem (wt_mem _) (mul_mem_forms (int_mem _) δ_mem)]

theorem diff_mem_forms (h : r ∈ forms ι d) : (r - a.refl • r) / root a ∈ forms ι (d - 1) := by
  refine forms_induction (P := fun d r => (r - a.refl • r) / root a ∈ forms ι (d - 1)) h (by simp) (by simp)
    (fun _ _ _ p q => by convert add_mem p q using 1; rw [smul_add]; ring)
    (fun _ _ c p => by simpa [← smul_sub, smul_div_assoc] using Submodule.smul_mem _ c p) fun d r s m k e p => ?_
  have q : (s - a.refl • s) / root a ∈ forms ι 0 := by obtain rfl | ⟨μ, rfl⟩ := e <;> simp [refl_wt, int_mem]
  convert add_mem (mul_mem_forms (d := d + 1 - 1) k p) (mul_mem_forms q (smul_mem_forms a.refl m)) using 1
  rw [smul_mul']; ring

theorem frac_mem_of_mul {p : Pol ι} (m : r ∈ forms ι i) (ne : r ≠ 0) (h : r * frac p ∈ forms ι (i + d)) : frac p ∈ forms ι d := by
  obtain ⟨r, m, rfl⟩ := m
  obtain ⟨s, k, e⟩ := h
  obtain rfl : s = r * p := frac_injective (by simpa using e)
  let := MvPolynomial.weightedGradedAlgebra ℂ (1 : Option ι → ℤ)
  have := DirectSum.coe_decompose_mul_add_of_left_mem (MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Option ι → ℤ)) (b := p) (j := d) m
  rw [DirectSum.decompose_of_mem_same _ k] at this
  exact ⟨p, by rw [mul_left_cancel₀ (by simpa using ne) this]; exact Subtype.prop _, rfl⟩

section
variable {F : Type} [Field F] [Algebra ℂ F] (φ : Pol ι →ₐ[ℂ] F)

def HasValue (r : Frac ι) (c : F) : Prop := ∃ n d, φ d ≠ 0 ∧ r * frac d = frac n ∧ c * φ d = φ n

theorem hasValue_frac (p) : HasValue φ (frac p) (φ p) := ⟨p, 1, by simp⟩

namespace HasValue
variable {φ} {b c : F}

theorem zero : HasValue φ 0 0 := by simpa using hasValue_frac φ 0

theorem one : HasValue φ 1 1 := by simpa using hasValue_frac φ 1

theorem add : HasValue φ r b → HasValue φ s c → HasValue φ (r + s) (b + c) := fun ⟨n, d, h, p, q⟩ ⟨n', d', h', p', q'⟩ =>
  ⟨n * d' + n' * d, d * d', by simp [h, h'], by simp [← p, ← p']; ring, by simp [← q, ← q']; ring⟩

theorem mul : HasValue φ r b → HasValue φ s c → HasValue φ (r * s) (b * c) := fun ⟨n, d, h, p, q⟩ ⟨n', d', h', p', q'⟩ =>
  ⟨n * n', d * d', by simp [h, h'], by simp [← p, ← p']; ring, by simp [← q, ← q']; ring⟩

theorem smul (z : ℂ) (h : HasValue φ r b) : HasValue φ (z • r) (z • b) := by simpa using (hasValue_frac φ (z • 1)).mul h

theorem sub (p : HasValue φ r b) (q : HasValue φ s c) : HasValue φ (r - s) (b - c) := by simpa [sub_eq_add_neg] using p.add (q.smul (-1))

theorem pow (h : HasValue φ r b) : ∀ n : ℕ, HasValue φ (r ^ n) (b ^ n)
  | 0 => by simpa using one
  | n + 1 => by simpa [pow_succ] using (pow h n).mul h

theorem sum {I : Type} (S : Finset I) {r : I → Frac ι} {c : I → F} (h : ∀ i ∈ S, HasValue φ (r i) (c i)) : HasValue φ (∑ i ∈ S, r i) (∑ i ∈ S, c i) := by
  induction S using Finset.cons_induction with
  | empty => exact zero
  | cons i S _ ih => simp only [Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem unique (p : HasValue φ r b) (q : HasValue φ r c) : b = c := by
  obtain ⟨n, d, h, e, f⟩ := p.sub q
  obtain rfl : n = 0 := by simpa using e.symm
  simpa [h, sub_eq_zero] using f

theorem inv (h : HasValue φ r b) (ne : b ≠ 0) : HasValue φ r⁻¹ b⁻¹ := by
  have : r ≠ 0 := fun e => ne (h.unique (e ▸ zero))
  obtain ⟨n, d, h, p, q⟩ := h
  exact ⟨d, n, by simp [← p, ← q, this, ne, h]⟩

theorem div (p : HasValue φ r b) (q : HasValue φ s c) (ne : c ≠ 0) : HasValue φ (r / s) (b / c) := by simpa [div_eq_mul_inv] using p.mul (q.inv ne)

end HasValue

def val (r : Frac ι) : F := Classical.epsilon (HasValue φ r)

theorem HasValue.eq {φ : Pol ι →ₐ[ℂ] F} {c} (h : HasValue φ r c) : val φ r = c := unique (Classical.epsilon_spec ⟨c, h⟩) h

theorem hasValue_form (h : r ∈ forms ι d) : HasValue φ r (val φ r) := let ⟨p, _, e⟩ := h; Classical.epsilon_spec ⟨_, e ▸ hasValue_frac φ p⟩

end
end ArthurParameters.Satake
