import Mathlib
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
section coc
variable (Γ : Type) [Group Γ] (X : Type) [MulAction Γ X]
def CocycleSubgroup : Subgroup (Γ → X → ℂˣ) where
  carrier := {c | ∀ g h x, c (g * h) x = c g (h • x) * c h x}
  one_mem' := fun _ _ _ => (mul_one _).symm
  mul_mem' := fun {a b} ha hb g h x => by simp only [Pi.mul_apply, ha g h x, hb g h x]; exact mul_mul_mul_comm ..
  inv_mem' := fun {a} ha g h x => by simp only [Pi.inv_apply, ha g h x, mul_inv]
def Coc : Type := CocycleSubgroup Γ X
instance : CommGroup (Coc Γ X) := inferInstanceAs (CommGroup (CocycleSubgroup Γ X))
variable {Γ X} {X' : Type} [MulAction Γ X']
theorem Coc.cocycle_mul₂ (c : Coc Γ X) (g h : Γ) (x : X) : c.1 (g * h) x = c.1 g (h • x) * c.1 h x := c.2 g h x
@[simp] theorem Coc.mul_ap (c c' : Coc Γ X) (g : Γ) (x : X) : (c * c').1 g x = c.1 g x * c'.1 g x := rfl
@[simp] theorem Coc.inv_ap (c : Coc Γ X) (g : Γ) (x : X) : (c⁻¹).1 g x = (c.1 g x)⁻¹ := rfl
@[simp] theorem Coc.one_ap (g : Γ) (x : X) : (1 : Coc Γ X).1 g x = 1 := rfl
@[simp] theorem Coc.pow_ap (c : Coc Γ X) (n : ℕ) (g : Γ) (x : X) : (c ^ n).1 g x = c.1 g x ^ n := rfl
def Coc.ch (c : Coc Γ X) (g : Γ) : ℂ := ∑ᶠ x, if g • x = x then (c.1 g x : ℂ) else 0
def Coc.prod (c : Coc Γ X) (c' : Coc Γ X') : Coc Γ (X × X') :=
  ⟨fun g x => c.1 g x.1 * c'.1 g x.2, fun g h x => by
    show c.1 (g * h) x.1 * c'.1 (g * h) x.2 = c.1 g (h • x.1) * c'.1 g (h • x.2) * (c.1 h x.1 * c'.1 h x.2)
    rw [c.cocycle_mul₂, c'.cocycle_mul₂]; exact mul_mul_mul_comm ..⟩
def Coc.orb (c : Coc Γ X) (x : X) : Coc Γ (MulAction.orbit Γ x) := ⟨fun g y => c.1 g y, fun g h y => c.2 g h y⟩
def Coc.Kill (c : Coc Γ X) (N : Subgroup Γ) : Prop := ∀ n ∈ N, ∀ x, n • x = x ∧ c.1 n x = 1
def Coc.Reg (c : Coc Γ X) (A : Subgroup Γ) : Prop := ∀ x y, (∀ a ∈ A, c.1 a x = c.1 a y) → x = y
variable (X) in
def Trs (H : Subgroup Γ) : Prop := Nonempty X ∧ ∀ x y : X, ∃ h ∈ H, h • x = y
variable (X) in
def Fix (A : Subgroup Γ) : Prop := ∀ a ∈ A, ∀ x : X, a • x = x
end coc
def IsEigenvalueMultiset {Γ : Type} [Group Γ] (t : Multiset ℂ) (θ : Γ → ℂ) (g : Γ) : Prop := ∀ j : ℕ, (t.map (· ^ j)).sum = θ (g ^ j)
structure Sys (Γ : Type) [Group Γ] where
  p : ℕ
  A : Subgroup Γ
  η : Γ →* ℂˣ
  Lv : Set (Subgroup Γ)
  Pl : Type
  Fr : Pl → Γ
  In : Pl → Subgroup Γ
  Ne : Pl → Pl → Prop
  Y : Type
  sat : Y → Pl → Multiset ℂ
  Dn : Y → (Γ → ℂ) → Prop
namespace Sys
variable {Γ : Type} [Group Γ] (S : Sys Γ) {X : Type} [MulAction Γ X]
def Adm (c : Coc Γ X) : Prop := Finite X ∧ Fix X S.A ∧ ∃ N ∈ S.Lv, c.Kill N
def Ok (c : Coc Γ X) : Prop := S.Adm c ∧ Trs X (⊤ : Subgroup Γ) ∧ c.Reg S.A
def Good (c : Coc Γ X) (w : S.Pl) : Prop := S.In w ≤ S.A ∧ c.Kill (S.In w)
def Val (χ : Coc Γ X) (w : S.Pl) (z : X → ℂˣ) : Prop := ∀ x, χ.1 (S.Fr w ^ MulAction.period (S.Fr w) x) x = z x
def All (P : ∀ (X : Type) [MulAction Γ X], Coc Γ X → Prop) : Prop := ∀ (X : Type) [MulAction Γ X] (c : Coc Γ X), S.Ok c → P X c
def Base : Prop := S.p.Prime ∧ S.η ^ S.p = 1 ∧ S.η ≠ 1 ∧ S.A ≤ S.η.ker ∧ S.A ∈ S.Lv ∧
  (∀ N ∈ S.Lv, N.Normal ∧ N.FiniteIndex ∧ ∀ N' ∈ S.Lv, N ⊓ N' ∈ S.Lv) ∧ ∀ w w', S.Ne w w' → S.Ne w' w
def DescentExists : Prop := S.All fun _ _ c => ∃ y, S.Dn y c.ch
def DescentUniqueUpToTwist : Prop := S.All fun _ _ c => ∀ y y', S.Dn y c.ch → S.Dn y' c.ch → ∃ j : ℕ, ∀ w, S.Good c w →
  S.sat y' w = (S.sat y w).map ((S.η (S.Fr w) : ℂ) ^ j * ·)
def Res : Prop := ∀ y θ θ', S.Dn y θ → (∀ g ∈ S.η.ker, θ' g = θ g) → S.Dn y θ'
def Pw : Prop := S.All fun X _ c => ∀ y, S.Dn y c.ch → ∀ w, S.Good c w → IsEigenvalueMultiset ((S.sat y w).map (· ^ S.p)) c.ch (S.Fr w ^ S.p) ∧
  (¬ Trs X S.η.ker → IsEigenvalueMultiset (S.sat y w) c.ch (S.Fr w))
def Inv : Prop := S.All fun _ _ c => ∀ y, S.Dn y c.ch → ∃ y', S.Dn y' (c⁻¹).ch ∧ ∀ w, S.Good c w → S.sat y' w = (S.sat y w).map (·⁻¹)
def TensorDescent : Prop := S.All fun X _ c => S.All fun X' _ c' => (c.prod c').Reg S.A → ∀ y y', S.Dn y c.ch → S.Dn y' c'.ch →
  ∃ z : MulAction.orbitRel.Quotient Γ (X × X') → S.Y, (∀ o, S.Dn (z o) ((c.prod c').orb o.out).ch) ∧
    ∀ w, S.Good c w → S.Good c' w → ∑ᶠ o, S.sat (z o) w = (S.sat y w).bind fun a => (S.sat y' w).map (a * ·)
def MarkedCharactersExist : Prop := ∀ (X : Type) [MulAction Γ X], Finite X → Fix X S.A → Trs X (⊤ : Subgroup Γ) → ∀ N ∈ S.Lv, ∀ (w w₀ : S.Pl) (z z₀ : X → ℂˣ) (l : ℕ),
  S.In w ≤ S.A → S.In w₀ ≤ S.A → S.Ne w w₀ ∨ (w = w₀ ∧ z = z₀) → (∀ x, IsOfFinOrder (z x) ∧ z (S.Fr w • x) = z x) →
  (∀ x, IsOfFinOrder (z₀ x) ∧ z₀ (S.Fr w₀ • x) = z₀ x) → 0 < l → ∃ χ : Coc Γ X, S.Adm χ ∧ S.Good χ w ∧ S.Good χ w₀ ∧
    S.Val χ w z ∧ S.Val χ w₀ z₀ ∧ ∃ i ∈ N ⊓ S.A, ∃ x₀, orderOf (χ.1 i x₀) = l ∧ ∀ x ≠ x₀, χ.1 i x = 1
structure Ax : Prop where
  base : S.Base
  ex : S.DescentExists
  uq : S.DescentUniqueUpToTwist
  res : S.Res
  pw : S.Pw
  inv : S.Inv
  ten : S.TensorDescent
  mark : S.MarkedCharactersExist
def cyc (c : Coc Γ X) (g : Γ) (x : X) : Multiset ℂ :=
  Polynomial.nthRoots (MulAction.period g x) (c.1 (g ^ MulAction.period g x) x : ℂ)
abbrev Cy (g : Γ) (X : Type) [MulAction Γ X] : Type := MulAction.orbitRel.Quotient (Subgroup.zpowers g) X
def Shape : Prop := S.All fun X _ c => ∀ y, S.Dn y c.ch → ∀ w, S.Good c w → S.η (S.Fr w) ≠ 1 →
  ∃ a : Cy (S.Fr w) X → ℕ, S.sat y w = ∑ᶠ j, (cyc c (S.Fr w) j.out).map ((S.η (S.Fr w) : ℂ) ^ a j * ·)
def Cls (a b : ℂ) : Prop := a ^ (S.p * S.A.index) = b ^ (S.p * S.A.index)
def Iso (c : Coc Γ X) (g : Γ) (x : X) : Prop := ∀ x', x' ∉ MulAction.orbit (Subgroup.zpowers g) x →
  ∀ a ∈ cyc c g x, ∀ b ∈ cyc c g x', ¬ S.Cls a b
def IsolatedCyclePartLemma : Prop := S.All fun X _ c => ∀ y, S.Dn y c.ch → ∀ w x, S.Good c w → S.η (S.Fr w) ≠ 1 →
  MulAction.stabilizer Γ x ≤ Subgroup.zpowers (S.Fr w) ⊔ S.A → S.Iso c (S.Fr w) x → ∃ a : ℕ,
    (S.sat y w).filter (fun b => ∃ e ∈ cyc c (S.Fr w) x, S.Cls b e) = (cyc c (S.Fr w) x).map ((S.η (S.Fr w) : ℂ) ^ a * ·)
def Two (c : Coc Γ X) (w w₀ : S.Pl) (x x₀ : X) : Prop := S.Good c w ∧ S.Good c w₀ ∧ S.η (S.Fr w) ≠ 1 ∧ S.η (S.Fr w₀) ≠ 1 ∧
  S.Fr w • x = x ∧ S.Fr w₀ • x₀ = x₀ ∧ S.Iso c (S.Fr w) x ∧ S.Iso c (S.Fr w₀) x₀
def DD (c : Coc Γ X) (w w₀ : S.Pl) (x x₀ : X) (d : ℕ) : Prop := ∀ y, S.Dn y c.ch → ∃ a : ℕ,
  (S.η (S.Fr w) : ℂ) ^ (a + d) * c.1 (S.Fr w) x ∈ S.sat y w ∧ (S.η (S.Fr w₀) : ℂ) ^ a * c.1 (S.Fr w₀) x₀ ∈ S.sat y w₀
def Pth : Prop := ∀ (X : Type) [MulAction Γ X] (φ : Coc Γ X) w w₀ x x₀, S.Adm φ → S.Ok (φ ^ S.p) → S.Good φ w → S.Good φ w₀ →
  S.Ne w w₀ ∨ w = w₀ → S.Two (φ ^ S.p) w w₀ x x₀ → S.DD (φ ^ S.p) w w₀ x x₀ 0
def TwoPlaceComparison : Prop := ∀ (X : Type) [MulAction Γ X] (φ : Coc Γ X) w w₀ y, S.Adm φ → S.Ok (φ ^ S.p) → S.Good φ w → S.Good φ w₀ →
  S.Ne w w₀ → S.η (S.Fr w) ≠ 1 → S.η (S.Fr w₀) ≠ 1 → (∃ x₀ : X, S.Fr w₀ • x₀ = x₀) → S.Dn y (φ ^ S.p).ch → ∃ j : ℕ,
    (S.sat y w).sum = (S.η (S.Fr w) : ℂ) ^ j * (φ ^ S.p).ch (S.Fr w) ∧
    (S.sat y w₀).sum = (S.η (S.Fr w₀) : ℂ) ^ j * (φ ^ S.p).ch (S.Fr w₀)
end Sys
def AllS (P : ∀ (Γ : Type) [Group Γ], Sys Γ → Prop) : Prop := ∀ (Γ : Type) [Group Γ] (S : Sys Γ), S.Ax → P Γ S
def Eig : Prop := (∀ s t : Multiset ℂ, (∀ j : ℕ, (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) → s = t) ∧
  ∀ (Γ : Type) [Group Γ] (X : Type) [MulAction Γ X] [Finite X] (c : Coc Γ X) (g : Γ),
    IsEigenvalueMultiset (∑ᶠ j : Sys.Cy g X, Sys.cyc c g j.out) c.ch g ∧ (∀ x, 0 < MulAction.period g x ∧ (Sys.cyc c g x).card = MulAction.period g x ∧
      (Sys.cyc c g x).Nodup ∧ (∀ x' ∈ MulAction.orbit (Subgroup.zpowers g) x, Sys.cyc c g x' = Sys.cyc c g x) ∧
      (g • x = x → Sys.cyc c g x = {(c.1 g x : ℂ)}) ∧ (g • x ≠ x → (Sys.cyc c g x).sum = 0)) ∧
    (∀ h, c.ch (h * g * h⁻¹) = c.ch g) ∧ c.ch g = (∑ᶠ o : MulAction.orbitRel.Quotient Γ X, (c.orb o.out).ch g) ∧
    (c⁻¹).ch g = c.ch g⁻¹ ∧ (∀ (X' : Type) [MulAction Γ X'] [Finite X'] (c' : Coc Γ X'), (c.prod c').ch g = c.ch g * c'.ch g ∧
      ∀ (x : X) (x' : X'), Trs X (⊤ : Subgroup Γ) → Trs X' (⊤ : Subgroup Γ) → MulAction.stabilizer Γ x = MulAction.stabilizer Γ x' →
        (∀ h ∈ MulAction.stabilizer Γ x, c.1 h x = c'.1 h x') → c.ch g = c'.ch g) ∧
    ∀ (x : X) (ψ : MulAction.stabilizer Γ x →* ℂˣ), Trs X (⊤ : Subgroup Γ) → ∃ e : Coc Γ X, (∀ h : MulAction.stabilizer Γ x, e.1 h x = ψ h) ∧
      ∀ N : Subgroup Γ, N.Normal → (∀ n ∈ N, ∃ hn : n ∈ MulAction.stabilizer Γ x, ψ ⟨n, hn⟩ = 1) → e.Kill N
def L6 : Prop := AllS fun _ _ S => S.IsolatedCyclePartLemma
def L7 : Prop := AllS fun _ _ S => S.IsolatedCyclePartLemma → S.Shape
def L8 : Prop := AllS fun _ _ S => S.Pth
def L9 : Prop := AllS fun _ _ S => S.Shape → S.Pth → S.TwoPlaceComparison
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace CocycleEigenvalues
open Polynomial

theorem poly_sum {s t : Multiset ℂ} (h : ∀ j : ℕ, (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) (p : ℂ[X]) :
    (s.map (fun z => p.eval z)).sum = (t.map (fun z => p.eval z)).sum := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add, Multiset.sum_map_add, hp, hq]
  | monomial n a => simp only [eval_monomial, Multiset.sum_map_mul_left, h n]

theorem count_sum (a : ℂ) (q : ℂ[X]) (s : Multiset ℂ) (hq : ∀ b ∈ s, b ≠ a → q.eval b = 0) :
    (s.map (fun z => q.eval z)).sum = (s.count a : ℂ) * q.eval a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have ih' := ih (fun z hz => hq z (Multiset.mem_cons_of_mem hz))
    rw [Multiset.map_cons, Multiset.sum_cons, ih']
    by_cases hb : b = a
    · subst hb; simp only [Multiset.count_cons_self]; push_cast; ring
    · rw [hq b (Multiset.mem_cons_self b s) hb, Multiset.count_cons_of_ne (Ne.symm hb)]; simp

theorem multiset_eq (s t : Multiset ℂ) (h : ∀ j : ℕ, (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) : s = t := by
  ext a
  let q : ℂ[X] := ∏ b ∈ (s + t).toFinset.erase a, (X - C b)
  have hz : ∀ b ∈ s + t, b ≠ a → q.eval b = 0 := fun b hb hba => by
    simp only [q, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hba, Multiset.mem_toFinset.2 hb⟩) (by simp)
  have hq : q.eval a ≠ 0 := by
    simp only [q, eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun b hb => ?_
    simp only [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hb).symm
  have e := poly_sum h q
  rw [count_sum a q s fun b hb => hz b (Multiset.mem_add.2 (Or.inl hb)),
    count_sum a q t fun b hb => hz b (Multiset.mem_add.2 (Or.inr hb))] at e
  exact_mod_cast mul_right_cancel₀ hq e

theorem root_pow_sum {f : ℕ} (hf : 0 < f) {a : ℂ} (ha : a ≠ 0) (j : ℕ) :
    ((nthRoots f a).map (· ^ j)).sum = if f ∣ j then (f : ℂ) * a ^ (j / f) else 0 := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  set ζ := Complex.exp (2 * Real.pi * Complex.I / f)
  rw [hζ.nthRoots_eq hα, Multiset.map_map]
  have e : (((Multiset.range f).map ((· ^ j) ∘ fun i => ζ ^ i * α))).sum = α ^ j * ∑ i ∈ Finset.range f, (ζ ^ j) ^ i := by
    rw [Finset.mul_sum, Finset.sum, Finset.range_val]
    congr 1
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i j]; ring
  rw [e]
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have h1 : ζ ^ (f * m) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    rw [h1, Nat.mul_div_cancel_left _ hf, ← hα, ← pow_mul]; simp; ring
  · have h1 : ζ ^ j ≠ 1 := fun h => hd ((hζ.pow_eq_one_iff_dvd j).1 h)
    have h2 : (∑ i ∈ Finset.range f, (ζ ^ j) ^ i) * (ζ ^ j - 1) = 0 := by
      rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    rw [(mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 h1), mul_zero]

theorem root_card {f : ℕ} (hf : 0 < f) {a : ℂ} : Multiset.card (nthRoots f a) = f := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq a hf
  have hζ := Complex.isPrimitiveRoot_exp f hf.ne'
  rw [hζ.nthRoots_eq hα]; simp

theorem root_nodup {f : ℕ} (hf : 0 < f) {a : ℂ} (ha : a ≠ 0) : (nthRoots f a).Nodup :=
  (Complex.isPrimitiveRoot_exp f hf.ne').nthRoots_nodup ha

theorem root_one (a : ℂ) : nthRoots 1 a = {a} := by
  rw [(IsPrimitiveRoot.one : IsPrimitiveRoot (1 : ℂ) 1).nthRoots_eq (pow_one a)]; simp

end CocycleEigenvalues
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace CocycleEigenvalues
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {X' : Type} [MulAction Γ X']

theorem c_one (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have h := c.cocycle_mul₂ 1 1 x
  rw [mul_one, one_smul] at h
  exact mul_left_cancel (a := c.1 1 x) (by rw [mul_one]; exact h.symm)

theorem c_pow (c : Coc Γ X) {h : Γ} {x : X} (hx : h • x = x) (m : ℕ) : c.1 (h ^ m) x = c.1 h x ^ m := by
  induction m with
  | zero => simpa using c_one c x
  | succ m ih => rw [pow_succ, c.cocycle_mul₂, hx, ih, pow_succ]

theorem c_inv (c : Coc Γ X) {g : Γ} {x : X} (hx : g • x = x) : c.1 g⁻¹ x = (c.1 g x)⁻¹ := by
  have h := c.cocycle_mul₂ g⁻¹ g x
  rw [inv_mul_cancel, c_one, hx] at h
  exact eq_inv_of_mul_eq_one_left h.symm

theorem c_comm (c : Coc Γ X) {k h : Γ} (hc : k * h = h * k) {x : X} (hx : k • x = x) :
    c.1 k (h • x) = c.1 k x := by
  have h1 := c.cocycle_mul₂ k h x
  have h2 := c.cocycle_mul₂ h k x
  rw [hc, h2, hx, mul_comm] at h1
  exact (mul_right_cancel h1).symm

theorem c_conj (c : Coc Γ X) {g a : Γ} {x : X} (hx : g • a • x = a • x) :
    c.1 g (a • x) = c.1 (a⁻¹ * g * a) x := by
  have hs : (a⁻¹ * g * a) • x = x := by rw [mul_smul, mul_smul, hx, inv_smul_smul]
  have h1 := c.cocycle_mul₂ g a x
  have h2 := c.cocycle_mul₂ a (a⁻¹ * g * a) x
  have e : a * (a⁻¹ * g * a) = g * a := by group
  rw [e, hs, h1, mul_comm] at h2
  exact mul_left_cancel h2

theorem cocycleChar_conj (c : Coc Γ X) (g h : Γ) : c.ch (h * g * h⁻¹) = c.ch g := by
  refine (finsum_eq_of_bijective (fun x => h • x) (MulAction.bijective h) fun x => ?_).symm
  have e : (h * g * h⁻¹) • h • x = h • x ↔ g • x = x := by
    rw [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
  by_cases hx : g • x = x
  · have e' := e.2 hx
    rw [if_pos hx, if_pos e', c_conj c (a := h) e']
    have := c_conj c (g := h * g * h⁻¹) (a := h) (x := x) e'
    have e2 : h⁻¹ * (h * g * h⁻¹) * h = g := by group
    rw [e2]
  · rw [if_neg hx, if_neg (fun q => hx (e.1 q))]

theorem cocycleChar_inv (c : Coc Γ X) (g : Γ) : (c⁻¹).ch g = c.ch g⁻¹ := by
  refine finsum_congr fun x => ?_
  have e : g⁻¹ • x = x ↔ g • x = x := by rw [inv_smul_eq_iff]; exact eq_comm
  by_cases hx : g • x = x
  · rw [if_pos hx, if_pos (e.2 hx), c_inv c hx]; rfl
  · rw [if_neg hx, if_neg (fun q => hx (e.1 q))]

theorem cocycleChar_eq_sum_fixedPoints [Fintype X] (c : Coc Γ X) (g : Γ) : c.ch g = ∑ x, if g • x = x then (c.1 g x : ℂ) else 0 :=
  finsum_eq_sum_of_fintype _

theorem cocycleChar_prod [Finite X] [Finite X'] (c : Coc Γ X) (c' : Coc Γ X') (g : Γ) :
    (c.prod c').ch g = c.ch g * c'.ch g := by
  cases nonempty_fintype X
  cases nonempty_fintype X'
  rw [cocycleChar_eq_sum_fixedPoints, cocycleChar_eq_sum_fixedPoints, cocycleChar_eq_sum_fixedPoints, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
  have e : g • (x, x') = (x, x') ↔ g • x = x ∧ g • x' = x' := by
    rw [Prod.smul_mk, Prod.mk.injEq]
  by_cases h1 : g • x = x <;> by_cases h2 : g • x' = x'
  · rw [if_pos (e.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
    show ((c.1 g x * c'.1 g x' : ℂˣ) : ℂ) = _
    push_cast; rfl
  · rw [if_neg (fun q => h2 (e.1 q).2), if_neg h2, mul_zero]
  · rw [if_neg (fun q => h1 (e.1 q).1), if_neg h1, zero_mul]
  · rw [if_neg (fun q => h1 (e.1 q).1), if_neg h1, zero_mul]

theorem term_eq (c : Coc Γ X) (c' : Coc Γ X') {x : X} {x' : X'} (hs : ∀ s : Γ, s • x = x ↔ s • x' = x')
    (ha : ∀ s : Γ, s • x = x → c.1 s x = (c'.1 s x')) (g a : Γ) :
    (if g • a • x = a • x then (c.1 g (a • x) : ℂ) else 0) = if g • a • x' = a • x' then (c'.1 g (a • x') : ℂ) else 0 := by
  have e1 : ∀ {Y : Type} [MulAction Γ Y] (y : Y), g • a • y = a • y ↔ (a⁻¹ * g * a) • y = y := fun y => by
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  have e : g • a • x = a • x ↔ g • a • x' = a • x' := by rw [e1, e1, hs]
  by_cases h : g • a • x = a • x
  · rw [if_pos h, if_pos (e.1 h), c_conj c h, c_conj c' (e.1 h), ha _ ((e1 x).1 h)]
  · rw [if_neg h, if_neg (fun q => h (e.2 q))]

theorem cocycle_character_eq_of_agree_on_stabilizer (c : Coc Γ X) (c' : Coc Γ X') (g : Γ) (x : X) (x' : X')
    (hT : Trs X (⊤ : Subgroup Γ)) (hT' : Trs X' (⊤ : Subgroup Γ))
    (hst : MulAction.stabilizer Γ x = MulAction.stabilizer Γ x')
    (hag : ∀ h ∈ MulAction.stabilizer Γ x, c.1 h x = c'.1 h x') : c.ch g = c'.ch g := by
  have hs : ∀ s : Γ, s • x = x ↔ s • x' = x' := fun s => by
    rw [← MulAction.mem_stabilizer_iff, hst, MulAction.mem_stabilizer_iff]
  have key : ∀ a b : Γ, a • x = b • x ↔ a • x' = b • x' := fun a b => by
    have e1 : ∀ {Y : Type} [MulAction Γ Y] (y : Y), a • y = b • y ↔ (b⁻¹ * a) • y = y := fun y => by
      rw [mul_smul, inv_smul_eq_iff]
    rw [e1, e1, hs]
  have ht : ∀ y : X, ∃ a : Γ, a • x = y := fun y => (hT.2 x y).imp fun a h => h.2
  choose t ht using ht
  refine finsum_eq_of_bijective (fun y => t y • x') ⟨fun y z h => ?_, fun y' => ?_⟩ fun y => ?_
  · have := (key _ _).2 h
    rwa [ht, ht] at this
  · obtain ⟨a, -, rfl⟩ := hT'.2 x' y'
    exact ⟨a • x, (key _ _).1 (ht _)⟩
  · have := term_eq c c' hs (fun s h => hag s (MulAction.mem_stabilizer_iff.2 h)) g (t y)
    rwa [ht y] at this

theorem exists_cocycle_extending_stabilizer_character (x : X) (ψ : MulAction.stabilizer Γ x →* ℂˣ) (hT : Trs X (⊤ : Subgroup Γ)) :
    ∃ e : Coc Γ X, (∀ h : MulAction.stabilizer Γ x, e.1 h x = ψ h) ∧
      ∀ N : Subgroup Γ, N.Normal → (∀ n ∈ N, ∃ hn : n ∈ MulAction.stabilizer Γ x, ψ ⟨n, hn⟩ = 1) → e.Kill N := by
  have ht : ∀ y : X, ∃ a : Γ, a • x = y ∧ (y = x → a = 1) := fun y => by
    by_cases hy : y = x
    · exact ⟨1, by rw [hy, one_smul], fun _ => rfl⟩
    · obtain ⟨a, -, ha⟩ := hT.2 x y
      exact ⟨a, ha, fun h => absurd h hy⟩
  choose t ht ht1 using ht
  have hs : ∀ (g : Γ) (y : X), (t (g • y))⁻¹ * g * t y ∈ MulAction.stabilizer Γ x := fun g y => by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ht, inv_smul_eq_iff, ht]
  let e : Coc Γ X := ⟨fun g y => ψ ⟨_, hs g y⟩, fun g h y => by
    show ψ ⟨_, hs (g * h) y⟩ = ψ ⟨_, hs g (h • y)⟩ * ψ ⟨_, hs h y⟩
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    show (t ((g * h) • y))⁻¹ * (g * h) * t y = (t (g • h • y))⁻¹ * g * t (h • y) * ((t (h • y))⁻¹ * h * t y)
    rw [mul_smul]; group⟩
  refine ⟨e, fun h => ?_, fun N hN hk n hn y => ?_⟩
  · show ψ ⟨_, hs h x⟩ = ψ h
    congr 1
    apply Subtype.ext
    show (t ((h : Γ) • x))⁻¹ * h * t x = h
    have h1 : (h : Γ) • x = x := h.2
    rw [h1, ht1 x rfl]; simp
  · have hc : (t y)⁻¹ * n * t y ∈ N := by simpa using hN.conj_mem n hn (t y)⁻¹
    obtain ⟨hm, h1⟩ := hk _ hc
    have hy : n • y = y := by
      have h2 := MulAction.mem_stabilizer_iff.1 hm
      rw [mul_smul, mul_smul, ht, inv_smul_eq_iff, ht] at h2
      exact h2
    refine ⟨hy, ?_⟩
    show ψ ⟨_, hs n y⟩ = 1
    rw [← h1]
    congr 1
    apply Subtype.ext
    show (t (n • y))⁻¹ * n * t y = (t y)⁻¹ * n * t y
    rw [hy]

end CocycleEigenvalues
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace CocycleEigenvalues
open MulAction
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]

theorem per_pos [Finite X] (g : Γ) (x : X) : 0 < period g x := by
  rw [period_eq_minimalPeriod]
  exact Function.minimalPeriod_pos_of_mem_periodicPts ((MulAction.injective g).mem_periodicPts x)

theorem per_dvd {g h : Γ} (hc : g * h = h * g) (x : X) : period g (h • x) ∣ period g x := by
  rw [← pow_smul_eq_iff_period_dvd, smul_smul, ((Commute.pow_left (show Commute g h from hc) _).eq), mul_smul,
    pow_period_smul]

theorem per_comm {g h : Γ} (hc : g * h = h * g) (x : X) : period g (h • x) = period g x := by
  refine Nat.dvd_antisymm (per_dvd hc x) ?_
  have hc' : g * h⁻¹ = h⁻¹ * g := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hc, mul_inv_cancel_right]
  simpa using per_dvd hc' (h • x)

theorem val_orbit (c : Coc Γ X) {g : Γ} {x x' : X} (hx : x' ∈ orbit (Subgroup.zpowers g) x) :
    period g x' = period g x ∧ c.1 (g ^ period g x) x' = c.1 (g ^ period g x) x := by
  obtain ⟨⟨h, hh⟩, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
  have hc : g * g ^ k = g ^ k * g := (Commute.zpow_right (Commute.refl g) k).eq
  have hc' : g ^ period g x * g ^ k = g ^ k * g ^ period g x :=
    (Commute.pow_left (show Commute g (g ^ k) from hc) _).eq
  exact ⟨per_comm hc x, c_comm c hc' (pow_period_smul g x)⟩

theorem cyc_orbit (c : Coc Γ X) {g : Γ} {x x' : X} (hx : x' ∈ orbit (Subgroup.zpowers g) x) :
    Sys.cyc c g x' = Sys.cyc c g x := by
  obtain ⟨h1, h2⟩ := val_orbit c hx
  unfold Sys.cyc
  rw [h1, h2]

theorem cyc_clause [Finite X] (c : Coc Γ X) (g : Γ) (x : X) :
    0 < period g x ∧ Multiset.card (Sys.cyc c g x) = period g x ∧
      (Sys.cyc c g x).Nodup ∧ (∀ x' ∈ orbit (Subgroup.zpowers g) x, Sys.cyc c g x' = Sys.cyc c g x) ∧
      (g • x = x → Sys.cyc c g x = {(c.1 g x : ℂ)}) ∧ (g • x ≠ x → (Sys.cyc c g x).sum = 0) := by
  have hp := per_pos g x
  refine ⟨hp, root_card hp, root_nodup hp (Units.ne_zero _), fun x' h => cyc_orbit c h, fun h => ?_, fun h => ?_⟩
  · unfold Sys.cyc
    rw [period_eq_one_iff.2 h, pow_one, root_one]
  · have h1 : period g x ≠ 1 := fun q => h (period_eq_one_iff.1 q)
    have h2 := root_pow_sum hp (Units.ne_zero (c.1 (g ^ period g x) x)) 1
    rw [if_neg (fun q => h1 (Nat.dvd_one.1 q))] at h2
    simpa [Sys.cyc] using h2

theorem sum_orbits [Finite X] (H : Type) [Group H] [MulAction H X] (F : X → ℂ) :
    ∑ᶠ x, F x = ∑ᶠ o : orbitRel.Quotient H X, ∑ᶠ y : orbit H o.out, F y := by
  cases nonempty_fintype X
  have := Fintype.ofFinite (orbitRel.Quotient H X)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Finset.sum_fiberwise Finset.univ (fun x => (Quotient.mk (orbitRel H X) x : orbitRel.Quotient H X)) F]
  refine Finset.sum_congr rfl fun o _ => ?_
  have : Fintype (orbit H o.out) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_subtype _ (fun x => ?_) _
  have e := @Quotient.eq _ (orbitRel H X) x o.out
  rw [Quotient.out_eq o] at e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact e.trans orbitRel_apply

theorem cocycle_character_eq_finsum_orbits [Finite X] (c : Coc Γ X) (g : Γ) :
    c.ch g = ∑ᶠ o : orbitRel.Quotient Γ X, (c.orb o.out).ch g := by
  refine (sum_orbits Γ _).trans (finsum_congr fun o => finsum_congr fun y => ?_)
  have e : g • (y : X) = y ↔ g • y = y := by rw [Subtype.ext_iff]; rfl
  by_cases h : g • (y : X) = y
  · rw [if_pos h, if_pos (e.1 h)]; rfl
  · rw [if_neg h, if_neg (fun q => h (e.2 q))]

theorem orbit_term (c : Coc Γ X) {g : Γ} {x x' : X} (hx : x' ∈ orbit (Subgroup.zpowers g) x) (j : ℕ) :
    (if g ^ j • x' = x' then (c.1 (g ^ j) x' : ℂ) else 0) =
      if period g x ∣ j then (c.1 (g ^ period g x) x : ℂ) ^ (j / period g x) else 0 := by
  obtain ⟨h1, h2⟩ := val_orbit c hx
  have e : g ^ j • x' = x' ↔ period g x ∣ j := by rw [pow_smul_eq_iff_period_dvd, h1]
  by_cases h : period g x ∣ j
  · rw [if_pos (e.2 h), if_pos h]
    obtain ⟨m, rfl⟩ := h
    have hf : g ^ period g x • x' = x' := by
      have := pow_period_smul g x'
      rwa [h1] at this
    rcases Nat.eq_zero_or_pos (period g x) with h0 | h0
    · rw [h0]; simp [c_one]
    · rw [pow_mul, c_pow c hf, h2, Nat.mul_div_cancel_left _ h0]; simp
  · rw [if_neg (fun q => h (e.1 q)), if_neg h]

theorem sum_cycle [Finite X] (c : Coc Γ X) (g : Γ) (x : X) (j : ℕ) :
    ∑ᶠ y : orbit (Subgroup.zpowers g) x, (if g ^ j • (y : X) = y then (c.1 (g ^ j) y : ℂ) else 0) =
      ((Sys.cyc c g x).map (· ^ j)).sum := by
  have : Fintype (orbit (Subgroup.zpowers g) x) := Fintype.ofFinite _
  have hp := per_pos g x
  have e : (Fintype.card (orbit (Subgroup.zpowers g) x)) = period g x := by
    rw [period_eq_minimalPeriod]; exact (minimalPeriod_eq_card g x).symm
  rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun y _ => orbit_term c y.2 j, Sys.cyc,
    root_pow_sum hp (Units.ne_zero _), Finset.sum_const, Finset.card_univ, e, nsmul_eq_mul]
  by_cases h : period g x ∣ j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, mul_zero]

theorem ev_clause [Finite X] (c : Coc Γ X) (g : Γ) :
    IsEigenvalueMultiset (∑ᶠ j : Sys.Cy g X, Sys.cyc c g j.out) c.ch g := by
  intro j
  have := Fintype.ofFinite (Sys.Cy g X)
  rw [finsum_eq_sum_of_fintype]
  let P : Multiset ℂ →+ ℂ := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (· ^ j))
  have e : ((∑ o : Sys.Cy g X, Sys.cyc c g o.out).map (· ^ j)).sum =
      ∑ o : Sys.Cy g X, ((Sys.cyc c g o.out).map (· ^ j)).sum := map_sum P _ _
  rw [e]
  refine Eq.symm ((sum_orbits (Subgroup.zpowers g) _).trans ?_)
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun o _ => sum_cycle c g o.out j

end CocycleEigenvalues
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.L7
open MulAction Sys
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {Ω : Type} [MulAction Γ Ω]

theorem c_one (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have := c.cocycle_mul₂ 1 1 x
  rw [mul_one, one_smul] at this
  exact mul_eq_left.1 this.symm

theorem pow_fix (c : Coc Γ X) {h : Γ} {x : X} (hx : h • x = x) (k : ℕ) : c.1 (h ^ k) x = c.1 h x ^ k := by
  induction k with
  | zero => simp [c_one]
  | succ k ih => rw [pow_succ, c.cocycle_mul₂, hx, ih, pow_succ]

theorem val_pow (c : Coc Γ X) {g : Γ} {x : X} {n : ℕ} (hn : g ^ n • x = x) :
    c.1 (g ^ n) x = c.1 (g ^ period g x) x ^ (n / period g x) := by
  have hd := pow_smul_eq_iff_period_dvd.1 hn
  rw [← pow_fix c (pow_period_smul g x), ← pow_mul, Nat.mul_div_cancel' hd]

theorem cyc_pow (E : Eig) [Finite X] (c : Coc Γ X) {g : Γ} {x : X} {n : ℕ} (hn : g ^ n • x = x) {e : ℂ}
    (he : e ∈ cyc c g x) : e ^ n = c.1 (g ^ n) x := by
  have hd := pow_smul_eq_iff_period_dvd.1 hn
  have h0 := ((E.2 Γ X c g).2.1 x).1
  rw [cyc, Polynomial.mem_nthRoots h0] at he
  rw [val_pow c hn, Units.val_pow_eq_pow_val, ← he, ← pow_mul, Nat.mul_div_cancel' hd]

theorem conj (c : Coc Γ X) {h i : Γ} {x : X} (hi : i • h • x = h • x) : c.1 (h⁻¹ * i * h) x = c.1 i (h • x) := by
  have h1 := c.cocycle_mul₂ h⁻¹ h x
  rw [inv_mul_cancel, c_one] at h1
  rw [mul_assoc, c.cocycle_mul₂, c.cocycle_mul₂, mul_smul, hi, mul_left_comm, ← h1, mul_one]

theorem detect (φ : Coc Γ Ω) {A N : Subgroup Γ} [A.Normal] [N.Normal] (hF : Fix Ω A) (hT : Trs Ω (⊤ : Subgroup Γ))
    {i : Γ} (hi : i ∈ N ⊓ A) {x₀ : Ω} (h0 : φ.1 i x₀ ≠ 1) (h1 : ∀ x ≠ x₀, φ.1 i x = 1) (u v : Ω)
    (h : ∀ a ∈ N ⊓ A, φ.1 a u = φ.1 a v) : u = v := by
  obtain ⟨k, -, hk⟩ := hT.2 u x₀
  have := h (k⁻¹ * i * k) (Subgroup.Normal.conj_mem' inferInstance i hi k)
  rw [conj φ (hF i hi.2 _), conj φ (hF i hi.2 _), hk] at this
  have h2 : k • v = x₀ := by
    by_contra hc
    exact h0 (this.trans (h1 _ hc))
  exact MulAction.injective k (hk.trans h2.symm)

variable {S : Sys Γ}

theorem sat_pow (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl}
    (hw : S.Good c w) {b : ℂ} (hb : b ∈ S.sat y w) : ∃ x, ∃ e ∈ cyc c (S.Fr w) x, b ^ S.p = e ^ S.p := by
  haveI := hc.1.1
  have h1 := (hS.pw X c hc y hy w hw).1
  have h2 := (E.2 Γ X c (S.Fr w)).1
  have h3 : (S.sat y w).map (· ^ S.p) = (∑ᶠ j : Sys.Cy (S.Fr w) X, cyc c (S.Fr w) j.out).map (· ^ S.p) := by
    refine E.1 _ _ fun j => ?_
    rw [h1 j, ← pow_mul, ← h2, Multiset.map_map]
    simp only [Function.comp_def, pow_mul]
  have h4 : b ^ S.p ∈ (S.sat y w).map (· ^ S.p) := Multiset.mem_map_of_mem _ hb
  rw [h3, Multiset.mem_map] at h4
  obtain ⟨e, he, h5⟩ := h4
  haveI := Fintype.ofFinite (Sys.Cy (S.Fr w) X)
  rw [finsum_eq_sum_of_fintype, Multiset.mem_sum] at he
  obtain ⟨j, -, hj⟩ := he
  exact ⟨_, e, hj, h5.symm⟩

theorem part (E : Eig) (hS : S.Ax) (h6 : S.IsolatedCyclePartLemma) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl}
    (hw : S.Good c w) (hη : S.η (S.Fr w) ≠ 1) (x : X) (hst : stabilizer Γ x ≤ Subgroup.zpowers (S.Fr w) ⊔ S.A) (K : ℕ)
    (hP : ∀ x', ∀ e ∈ cyc c (S.Fr w) x', e ^ (S.p * S.A.index * K) = 1 ↔ x' ∈ orbit (Subgroup.zpowers (S.Fr w)) x) :
    ∃ a : ℕ, (S.sat y w).filter (fun b => b ^ (S.p * S.A.index * K) = 1) =
      (cyc c (S.Fr w) x).map ((S.η (S.Fr w) : ℂ) ^ a * ·) := by
  haveI := hc.1.1
  have hcl : ∀ a b : ℂ, S.Cls a b → a ^ (S.p * S.A.index * K) = b ^ (S.p * S.A.index * K) := fun a b h => by
    rw [pow_mul, pow_mul b]; exact congrArg (· ^ K) h
  obtain ⟨a, ha⟩ := h6 X c hc y hy w x hw hη hst (fun x' hx' a ha b hb h =>
    hx' ((hP x' b hb).1 (by rw [← hcl a b h]; exact (hP x a ha).2 (mem_orbit_self x))))
  refine ⟨a, ?_⟩
  rw [← ha]
  refine Multiset.filter_congr fun b hb => ⟨fun h => ?_, fun ⟨e, he, h⟩ => ?_⟩
  · obtain ⟨x', e, he, h1⟩ := sat_pow E hS hc hy hw hb
    have h2 : S.Cls b e := by unfold Cls; rw [pow_mul, pow_mul e, h1]
    have h3 := (hP x' e he).1 (by rw [← hcl b e h2, h])
    exact ⟨e, ((E.2 Γ X c (S.Fr w)).2.1 x).2.2.2.1 x' h3 ▸ he, h2⟩
  · rw [hcl b e h]; exact (hP x e he).2 (mem_orbit_self x)

theorem orb_admissible {c : Coc Γ X} (hc : S.Adm c) (hr : c.Reg S.A) (x : X) : S.Ok (c.orb x) := by
  obtain ⟨hf, hF, N, hN, hK⟩ := hc
  refine ⟨⟨inferInstance, fun a ha u => Subtype.ext (hF a ha _), N, hN,
    fun n hn u => ⟨Subtype.ext (hK n hn _).1, (hK n hn _).2⟩⟩, ⟨⟨⟨x, mem_orbit_self x⟩⟩, fun u v => ?_⟩,
    fun u v h => Subtype.ext (hr _ _ h)⟩
  obtain ⟨h, hh⟩ := exists_smul_eq Γ u v
  exact ⟨h, trivial, hh⟩

theorem prod_kill {c : Coc Γ X} {φ : Coc Γ Ω} {N : Subgroup Γ} (h : c.Kill N) (h' : φ.Kill N) : (c.prod φ).Kill N :=
  fun n hn u => ⟨Prod.ext (h n hn _).1 (h' n hn _).1, by
    show c.1 n u.1 * φ.1 n u.2 = 1
    rw [(h n hn _).2, (h' n hn _).2, mul_one]⟩

theorem prod_adm (hS : S.Ax) {c : Coc Γ X} {φ : Coc Γ Ω} (h : S.Adm c) (h' : S.Adm φ) : S.Adm (c.prod φ) := by
  obtain ⟨hf, hF, N, hN, hK⟩ := h
  obtain ⟨hf', hF', N', hN', hK'⟩ := h'
  exact ⟨inferInstance, fun a ha u => Prod.ext (hF a ha _) (hF' a ha _), N ⊓ N', (hS.base.2.2.2.2.2.1 N hN).2.2 N' hN',
    prod_kill (fun n hn => hK n hn.1) (fun n hn => hK' n hn.2)⟩

theorem mem_cycle {A : Subgroup Γ} [A.Normal] (hF : Fix X A) {g h : Γ} (hh : h ∈ Subgroup.zpowers g ⊔ A) (x : X) :
    h • x ∈ orbit (Subgroup.zpowers g) x := by
  obtain ⟨k, hk, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hh
  exact ⟨⟨k, hk⟩, by show k • x = _; rw [mul_smul, hF a ha]⟩

theorem fix_of_cycle {g : Γ} {ω : Ω} (hg : g • ω = ω) (k : Subgroup.zpowers g) : (k : Γ) • ω = ω :=
  (Subgroup.zpowers_le.2 (mem_stabilizer_iff.2 hg) : _ ≤ stabilizer Γ ω) k.2

theorem filter_bind (s s' : Multiset ℂ) (m : ℕ) (t : ℂ) (hs : ∀ a ∈ s, a ^ m = 1)
    (ht : s'.filter (fun b => b ^ m = 1) = {t}) :
    (s.bind fun a => s'.map (a * ·)).filter (fun b => b ^ m = 1) = s.map (t * ·) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_bind, Multiset.filter_add, ih fun b hb => hs b (Multiset.mem_cons_of_mem hb), Multiset.filter_map,
      Multiset.map_cons]
    have : s'.filter ((fun b => b ^ m = 1) ∘ (a * ·)) = {t} := by
      rw [← ht]
      exact Multiset.filter_congr fun b _ => by simp [mul_pow, hs a (Multiset.mem_cons_self _ _)]
    rw [this]; simp [mul_comm]

theorem cyc_orb (c : Coc Γ X) (φ : Coc Γ Ω) {g : Γ} {ω : Ω} (hg : g • ω = ω) (h1 : φ.1 g ω = 1) (r : X × Ω) (x : X)
    (hx : (x, ω) ∈ orbit Γ r) : cyc ((c.prod φ).orb r) g ⟨(x, ω), hx⟩ = cyc c g x := by
  have hf : ∀ n : ℕ, g ^ n • ω = ω := fun n => fix_of_cycle hg ⟨g ^ n, Subgroup.npow_mem_zpowers g n⟩
  have hp : period g (⟨(x, ω), hx⟩ : orbit Γ r) = period g x := by
    apply Nat.dvd_antisymm
    · rw [← pow_smul_eq_iff_period_dvd]
      exact Subtype.ext (Prod.ext (pow_period_smul g x) (hf _))
    · rw [← pow_smul_eq_iff_period_dvd]
      exact congrArg (fun u : orbit Γ r => u.1.1) (pow_period_smul g (⟨(x, ω), hx⟩ : orbit Γ r))
  unfold cyc
  rw [hp]
  congr 2
  show c.1 _ x * φ.1 _ ω = _
  rw [pow_fix φ hg, h1, one_pow, mul_one]
end SolubleTowers.L7
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace SolubleTowers.L7
open MulAction Sys
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {Ω : Type} [MulAction Γ Ω] {S : Sys Γ}

theorem pow_iff {e : ℂ} {v : ℂˣ} {n p K : ℕ} (h : e ^ n = v) : e ^ (p * n * K) = 1 ↔ v ^ (p * K) = 1 := by
  rw [show p * n * K = n * (p * K) by ring, pow_mul, h, ← Units.val_pow_eq_pow_val, Units.val_eq_one]

theorem fsum {ι : Type} (s : Finset ι) (f : ι → Multiset ℂ) (P : ℂ → Prop) [DecidablePred P] :
    (∑ i ∈ s, f i).filter P = ∑ i ∈ s, (f i).filter P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.filter_add, ih]

theorem multiset_map_finset_sum₂₄ {ι : Type} (s : Finset ι) (f : ι → Multiset ℂ) (P : ℂ → ℂ) :
    (∑ i ∈ s, f i).map P = ∑ i ∈ s, (f i).map P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, Multiset.map_add, ih]

theorem core (E : Eig) (hS : S.Ax) (h6 : S.IsolatedCyclePartLemma) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl}
    (hw : S.Good c w) (hη : S.η (S.Fr w) ≠ 1) {φ : Coc Γ Ω} (hφ : S.Ok φ) (hφw : S.Good φ w) (hr : (c.prod φ).Reg S.A)
    (ω : Ω) (hg : S.Fr w • ω = ω) (hst : stabilizer Γ ω ≤ Subgroup.zpowers (S.Fr w) ⊔ S.A) (h1 : φ.1 (S.Fr w) ω = 1)
    (K : ℕ) (hK : ∀ x, c.1 (S.Fr w ^ S.A.index) x ^ (S.p * K) = 1)
    (hK' : ∀ u, φ.1 (S.Fr w ^ S.A.index) u ^ (S.p * K) = 1 ↔ u = ω) :
    ∃ a : Cy (S.Fr w) X → ℕ, S.sat y w = ∑ᶠ j, (cyc c (S.Fr w) j.out).map ((S.η (S.Fr w) : ℂ) ^ a j * ·) := by
  haveI := hc.1.1
  haveI := hφ.1.1
  haveI : S.A.Normal := (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).1
  have hn : S.Fr w ^ S.A.index ∈ S.A := Subgroup.pow_index_mem S.A _
  obtain ⟨y', hy'⟩ := hS.ex Ω φ hφ
  obtain ⟨z, hz, hz'⟩ := hS.ten X c hc Ω φ hφ hr y y' hy hy'
  have hsum := hz' w hw hφw
  obtain ⟨t, ht⟩ := part E hS h6 hφ hy' hφw hη ω hst K fun u e he => by
    rw [pow_iff (cyc_pow E φ (hφ.1.2.1 _ hn u) he), hK']
    exact ⟨fun h => h ▸ mem_orbit_self _, fun ⟨k, hk⟩ => hk.symm.trans (fix_of_cycle hg k)⟩
  rw [((E.2 Γ Ω φ (S.Fr w)).2.1 ω).2.2.2.2.1 hg, h1, Multiset.map_singleton, Units.val_one, mul_one] at ht
  have hall : ∀ b ∈ S.sat y w, b ^ (S.p * S.A.index * K) = 1 := fun b hb => by
    obtain ⟨x, e, he, h⟩ := sat_pow E hS hc hy hw hb
    have := (pow_iff (cyc_pow E c (hc.1.2.1 _ hn x) he)).2 (hK x)
    rw [mul_assoc, pow_mul] at this ⊢
    rw [h, this]
  have hfb := filter_bind _ _ _ _ hall ht
  let F : Cy (S.Fr w) X → orbitRel.Quotient Γ (X × Ω) := fun j => Quotient.mk _ (j.out, ω)
  have hcyc : ∀ (h : Γ) (x x' : X), h • (x, ω) = (x', ω) → x' ∈ orbit (Subgroup.zpowers (S.Fr w)) x := fun h x x' hh => by
    rw [← show h • x = x' from congrArg Prod.fst hh]
    exact mem_cycle hc.1.2.1 (hst (congrArg Prod.snd hh : h • ω = ω)) x
  have hF : Function.Bijective F := by
    constructor
    · intro j j' h
      obtain ⟨k, hk⟩ : (j.out, ω) ∈ orbit Γ (j'.out, ω) := orbitRel_apply.1 (Quotient.exact h)
      rw [← Quotient.out_eq j, ← Quotient.out_eq j']
      exact Quotient.sound (orbitRel_apply.2 (hcyc k _ _ hk))
    · intro o
      obtain ⟨⟨x, u⟩, rfl⟩ := Quotient.exists_rep o
      obtain ⟨h, -, hh⟩ := hφ.2.1.2 u ω
      refine ⟨Quotient.mk _ (h • x), Quotient.sound (orbitRel_apply.2 ?_)⟩
      obtain ⟨k, hk⟩ : (Quotient.mk (orbitRel (Subgroup.zpowers (S.Fr w)) X) (h • x)).out ∈
        orbit (Subgroup.zpowers (S.Fr w)) (h • x) := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel _ X) (h • x))
      refine ⟨k * h, Prod.ext ?_ ?_⟩
      · show ((k : Γ) * h) • x = _
        rw [mul_smul]; exact hk
      · show ((k : Γ) * h) • u = ω
        rw [mul_smul, hh]; exact fix_of_cycle hg k
  have hpart : ∀ j, ∃ a : ℕ, (S.sat (z (F j)) w).filter (fun b => b ^ (S.p * S.A.index * K) = 1) =
      (cyc c (S.Fr w) j.out).map ((S.η (S.Fr w) : ℂ) ^ a * ·) := fun j => by
    have hm : (j.out, ω) ∈ orbit Γ (F j).out :=
      orbitRel_apply.1 ((orbitRel Γ (X × Ω)).symm' (Quotient.mk_out (s := orbitRel Γ (X × Ω)) (j.out, ω)))
    have hok := orb_admissible (prod_adm hS hc.1 hφ.1) hr (F j).out
    have hk := prod_kill hw.2 hφw.2
    rw [← cyc_orb c φ hg h1 _ _ hm]
    refine part E hS h6 hok (hz _) ⟨hw.1, fun n hn u => ⟨Subtype.ext (hk n hn _).1, (hk n hn _).2⟩⟩ hη ⟨_, hm⟩
      (fun h hh => hst (congrArg (fun u : orbit Γ (F j).out => u.1.2) (mem_stabilizer_iff.1 hh) : h • ω = ω)) K fun u e he => ?_
    rw [pow_iff (cyc_pow E _ (hok.1.2.1 _ hn u) he)]
    show (c.1 _ u.1.1 * φ.1 _ u.1.2) ^ _ = 1 ↔ _
    rw [mul_pow, hK, one_mul, hK']
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_smul_eq Γ (⟨_, hm⟩ : orbit Γ (F j).out) u
      rw [← hk]
      refine mem_cycle hok.1.2.1 (hst ?_) _
      exact (congrArg (fun u : orbit Γ (F j).out => u.1.2) hk).trans h
    · rintro ⟨k, hk⟩
      exact (congrArg (fun u : orbit Γ (F j).out => u.1.2) hk).symm.trans (fix_of_cycle hg k)
  choose a ha using hpart
  haveI := Fintype.ofFinite (Cy (S.Fr w) X)
  haveI := Fintype.ofFinite (orbitRel.Quotient Γ (X × Ω))
  rw [← hsum, finsum_eq_sum_of_fintype, ← Fintype.sum_bijective F hF (fun j => S.sat (z (F j)) w) _ fun _ => rfl,
    fsum, Finset.sum_congr rfl fun j _ => ha j] at hfb
  have hp : (S.η (S.Fr w) : ℂ) ^ S.p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hS.base.2.1]; rfl
  have hinv : (S.η (S.Fr w) : ℂ) ^ (t * (S.p - 1)) * (S.η (S.Fr w) : ℂ) ^ t = 1 := by
    rw [← pow_add, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hS.base.1.pos, pow_mul', hp, one_pow]
  refine ⟨fun j => t * (S.p - 1) + a j, ?_⟩
  have h2 := congrArg (Multiset.map ((S.η (S.Fr w) : ℂ) ^ (t * (S.p - 1)) * ·)) hfb
  rw [Multiset.map_map, multiset_map_finset_sum₂₄] at h2
  simp only [Function.comp_def, ← mul_assoc, hinv, one_mul, Multiset.map_id', Multiset.map_map, ← pow_add] at h2
  rw [finsum_eq_sum_of_fintype]
  exact h2.symm
end SolubleTowers.L7
namespace SolubleTowers
open MulAction Sys L7
theorem l7 (E : Eig) : L7 := by
  intro Γ _ S hS h6 X _ c hc y hy w hw hη
  obtain ⟨N, hN, hK⟩ := hc.1.2.2
  obtain ⟨hA1, hA2, -⟩ := hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1
  obtain ⟨hN1, hN2, -⟩ := hS.base.2.2.2.2.2.1 _ hN
  set g := S.Fr w with hg
  set C := Subgroup.zpowers g ⊔ S.A with hC
  haveI : C.FiniteIndex := Subgroup.finiteIndex_of_le (le_sup_right : S.A ≤ C)
  let ω : Γ ⧸ C := ((1 : Γ) : Γ ⧸ C)
  have hst : stabilizer Γ ω = C := stabilizer_quotient C
  have hgω : g • ω = ω := mem_stabilizer_iff.1 (hst.ge (Subgroup.mem_sup_left (Subgroup.mem_zpowers g)))
  have hF : Fix (Γ ⧸ C) S.A := fun a ha u => by
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective u
    show ((a * h : Γ) : Γ ⧸ C) = _
    rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
    exact Subgroup.mem_sup_right (hA1.conj_mem' a ha h)
  have hT : Trs (Γ ⧸ C) (⊤ : Subgroup Γ) := ⟨⟨ω⟩, fun u v => by
    obtain ⟨h, hh⟩ := exists_smul_eq Γ u v
    exact ⟨h, trivial, hh⟩⟩
  obtain ⟨l, hl, hlp⟩ := Nat.exists_infinite_primes (S.A.index * (S.p * N.index) + 1)
  have hξ := Complex.isPrimitiveRoot_exp l hlp.ne_zero
  have hξ' := hξ.isUnit_unit hlp.ne_zero
  set ξ := (hξ.isUnit hlp.ne_zero).unit
  let z : Γ ⧸ C → ℂˣ := fun u => if u = ω then 1 else ξ
  have hz : ∀ u, IsOfFinOrder (z u) ∧ z (g • u) = z u := fun u => by
    constructor
    · simp only [z]; split_ifs
      · exact IsOfFinOrder.one
      · exact isOfFinOrder_iff_pow_eq_one.2 ⟨l, hlp.pos, hξ'.pow_eq_one⟩
    · have : g • u = ω ↔ u = ω := ⟨fun h => MulAction.injective g (h.trans hgω.symm), fun h => h ▸ hgω⟩
      simp only [z, this]
  obtain ⟨φ, hφ, hφw, -, hv, -, i, hi, x₀, h0, h1⟩ :=
    hS.mark (Γ ⧸ C) inferInstance hF hT N hN w w z z 2 hw.1 hw.1 (Or.inr ⟨rfl, rfl⟩) hz hz two_pos
  have h0' : φ.1 i x₀ ≠ 1 := fun h => by simp [h] at h0
  have hdet := detect φ hF hT hi h0' h1
  have hn : g ^ S.A.index ∈ S.A := Subgroup.pow_index_mem S.A _
  refine core E hS h6 hc hy hw hη ⟨hφ, hT, fun u v h => hdet u v fun a ha => h a ha.2⟩ hφw ?_ ω hgω hst.le ?_ N.index
    (fun x => ?_) fun u => ?_
  · intro u v h
    have h2 : u.2 = v.2 := hdet _ _ fun a ha => by
      have h3 : c.1 a u.1 * φ.1 a u.2 = c.1 a v.1 * φ.1 a v.2 := h a ha.2
      rwa [(hK a ha.1 _).2, (hK a ha.1 _).2, one_mul, one_mul] at h3
    refine Prod.ext (hc.2.2 _ _ fun a ha => ?_) h2
    have h3 : c.1 a u.1 * φ.1 a u.2 = c.1 a v.1 * φ.1 a v.2 := h a ha
    rwa [h2, mul_left_inj] at h3
  · have := hv ω
    rwa [← hg, period_eq_one_iff.2 hgω, pow_one, show z ω = 1 from if_pos rfl] at this
  · rw [pow_mul', ← pow_fix c (hc.1.2.1 _ hn x), (hK _ (Subgroup.pow_index_mem N _) x).2, one_pow]
  · rw [val_pow φ (hF _ hn u), hv u]
    simp only [z]
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false, ← pow_mul, hξ'.pow_eq_one_iff_dvd]
      have hd := pow_smul_eq_iff_period_dvd.1 (hF _ hn u)
      have hpos : 0 < S.A.index / period g u :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hA2.index_ne_zero) hd) ((E.2 Γ _ φ g).2.1 u).1
      refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hpos (Nat.mul_pos hS.base.1.pos (Nat.pos_of_ne_zero hN2.index_ne_zero))) ?_
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)) hl
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.L8
open MulAction
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]
theorem one_val (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have := c.cocycle_mul₂ 1 1 x
  simpa using this
theorem pow_fix (c : Coc Γ X) {g : Γ} {x : X} (h : g • x = x) (k : ℕ) : c.1 (g ^ k) x = c.1 g x ^ k := by
  induction k with
  | zero => simp [one_val]
  | succ k ih => rw [pow_succ, c.cocycle_mul₂, h, ih, pow_succ]
theorem comm_val (c : Coc Γ X) {k h : Γ} {x : X} (hc : k * h = h * k) (hx : k • x = x) : c.1 k (h • x) = c.1 k x := by
  have h1 := c.cocycle_mul₂ k h x
  rw [hc, c.cocycle_mul₂, hx, mul_comm] at h1
  exact (mul_right_cancel h1).symm
theorem orb_val (c : Coc Γ X) {g : Γ} {m : ℕ} {x x' : X} (hx : g ^ m • x = x) (h : x' ∈ orbit (Subgroup.zpowers g) x) :
    c.1 (g ^ m) x' = c.1 (g ^ m) x := by
  obtain ⟨⟨_, k, rfl⟩, rfl⟩ := h
  exact comm_val c (((Commute.refl g).zpow_right k).pow_left m).eq hx
theorem orb_fix {g : Γ} {x x' : X} (hx : g • x = x) (h : x' ∈ orbit (Subgroup.zpowers g) x) : x' = x := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := h
  exact (Subgroup.zpowers_le.2 (mem_stabilizer_iff.2 hx) : Subgroup.zpowers g ≤ stabilizer Γ x) ha
theorem per_val (c : Coc Γ X) {g : Γ} {m : ℕ} {x : X} (hx : g ^ m • x = x) :
    c.1 (g ^ m) x = c.1 (g ^ period g x) x ^ (m / period g x) := by
  rw [← pow_fix c (pow_period_smul g x), ← pow_mul, Nat.mul_div_cancel' (pow_smul_eq_iff_period_dvd.1 hx)]
theorem per_smul (g : Γ) (x : X) : period g (g • x) = period g x := by
  have : ∀ k : ℕ, g ^ k • g • x = g • x ↔ g ^ k • x = x := fun k => by
    rw [smul_smul, ← pow_succ, pow_succ', mul_smul, smul_left_cancel_iff]
  exact Nat.dvd_antisymm (pow_smul_eq_iff_period_dvd.1 ((this _).2 (pow_period_smul g x)))
    (pow_smul_eq_iff_period_dvd.1 ((this _).1 (pow_period_smul g _)))
def Sep (g : Γ) (m T : ℕ) (z : X → ℂˣ) : Prop := (∀ x, IsOfFinOrder (z x) ∧ z (g • x) = z x) ∧
  ∀ x x', (z x ^ (m / period g x)) ^ T = (z x' ^ (m / period g x')) ^ T → x' ∈ orbit (Subgroup.zpowers g) x
theorem ex_sep [Finite X] (g : Γ) {m T : ℕ} (hm : 0 < m) (hT : 0 < T) (h : ∀ x : X, g ^ m • x = x) :
    ∃ z : X → ℂˣ, Sep g m T z := by
  let K := Nat.card (Sys.Cy g X)
  let e : X → ℕ := fun x => (Finite.equivFin (Sys.Cy g X) (Quotient.mk _ x)).1
  have hL : m * T * (K + 1) ≠ 0 := by positivity
  have hξ := Complex.isPrimitiveRoot_exp _ hL
  obtain ⟨ξ, hξ'⟩ := hξ.isUnit hL
  rw [← hξ', IsPrimitiveRoot.coe_units_iff] at hξ
  refine ⟨fun x => ξ ^ (period g x * e x), fun x => ⟨(hξ.isOfFinOrder hL).pow, ?_⟩, fun x x' hh => ?_⟩
  · have : (Quotient.mk _ (g • x) : Sys.Cy g X) = Quotient.mk _ x :=
      Quotient.sound ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩
    simp only [e, per_smul, this]
  · have k1 : ∀ x : X, ((ξ ^ (period g x * e x)) ^ (m / period g x)) ^ T = ξ ^ (m * T * e x) := fun x => by
      rw [← pow_mul, ← pow_mul]; congr 1
      conv_rhs => rw [← Nat.mul_div_cancel' (pow_smul_eq_iff_period_dvd.1 (h x))]
      ring
    have k2 : ∀ x : X, m * T * e x < m * T * (K + 1) := fun x =>
      Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_lt (Fin.is_lt _)) (by positivity)
    rw [k1, k1] at hh
    have := Nat.eq_of_mul_eq_mul_left (by positivity) (hξ.pow_inj (k2 _) (k2 _) hh)
    have := (Finite.equivFin (Sys.Cy g X)).injective (Fin.ext this)
    exact Quotient.exact this.symm
def Mark (χ : Coc Γ X) (B : Subgroup Γ) : Prop := ∃ ζ : ℂˣ, ζ ≠ 1 ∧ ζ ≠ ζ⁻¹ ∧
  ∀ t, ∃ i ∈ B, χ.1 i t = ζ ∧ ∀ x ≠ t, χ.1 i x = 1
theorem mark_of (χ : Coc Γ X) {B : Subgroup Γ} (hB : B.Normal) (hF : Fix X B) (hT : Trs X (⊤ : Subgroup Γ))
    (h : ∃ i ∈ B, ∃ x₀, orderOf (χ.1 i x₀) = 5 ∧ ∀ x ≠ x₀, χ.1 i x = 1) : Mark χ B := by
  obtain ⟨i, hi, x₀, ho, h1⟩ := h
  refine ⟨χ.1 i x₀, fun h => by simp [h] at ho, fun h => ?_, fun t => ?_⟩
  · have : χ.1 i x₀ ^ 2 = 1 := by rw [sq]; nth_rewrite 1 [h]; simp
    have := orderOf_dvd_of_pow_eq_one this
    rw [ho] at this; omega
  · obtain ⟨a, -, ha⟩ := hT.2 t x₀
    have k : ∀ y, χ.1 (a⁻¹ * i * a) y = χ.1 i (a • y) := fun y => by
      have := χ.cocycle_mul₂ a⁻¹ a y
      rw [inv_mul_cancel, one_val] at this
      rw [χ.cocycle_mul₂, χ.cocycle_mul₂, hF i hi, mul_right_comm, ← this, one_mul]
    refine ⟨a⁻¹ * i * a, by simpa using hB.conj_mem i hi a⁻¹, by rw [k, ha], fun x hx => ?_⟩
    rw [k]; refine h1 _ fun h => hx ?_
    rw [← ha] at h; exact smul_left_cancel a h
theorem mark_sep {χ : Coc Γ X} {B : Subgroup Γ} (h : Mark χ B) {x y x' y' : X} (hxy : x ≠ y)
    (he : ∀ i ∈ B, χ.1 i x * (χ.1 i y)⁻¹ = χ.1 i x' * (χ.1 i y')⁻¹) : x' = x ∧ y' = y := by
  obtain ⟨ζ, h1, h2, h⟩ := h
  have hx : x' = x := by
    by_contra hx
    obtain ⟨i, hi, a, b⟩ := h x
    have := he i hi
    rw [a, b y hxy.symm, b x' hx] at this
    by_cases hy : y' = x
    · rw [hy, a] at this; exact h2 (by simpa using this)
    · rw [b y' hy] at this; exact h1 (by simpa using this)
  refine ⟨hx, ?_⟩
  by_contra hy
  obtain ⟨i, hi, a, b⟩ := h y
  have := he i hi
  rw [hx, a, b y' hy] at this
  exact h1 (by simpa using this)
theorem reg_prod {θ ψ χ : Coc Γ X} {N A : Subgroup Γ} (h : Mark χ (N ⊓ A)) (hθ : θ.Kill N) (hψ : ψ.Kill N)
    (hr : θ.Reg A) : ((θ * (ψ * χ)).prod (ψ * χ)⁻¹).Reg A := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ he
  have he' : ∀ a ∈ A, θ.1 a x * (ψ.1 a x * χ.1 a x) * (ψ.1 a y * χ.1 a y)⁻¹ =
      θ.1 a x' * (ψ.1 a x' * χ.1 a x') * (ψ.1 a y' * χ.1 a y')⁻¹ := he
  have k : ∀ i ∈ N ⊓ A, χ.1 i x * (χ.1 i y)⁻¹ = χ.1 i x' * (χ.1 i y')⁻¹ := fun i hi => by
    simpa only [(hθ i hi.1 _).2, (hψ i hi.1 _).2, one_mul] using he' i hi.2
  by_cases h1 : x = y
  · by_cases h2 : x' = y'
    · subst h1 h2
      rw [hr x x' fun a ha => by simpa only [mul_inv_cancel_right] using he' a ha]
    · obtain ⟨a, b⟩ := mark_sep h h2 fun i hi => (k i hi).symm
      rw [a, b]
  · obtain ⟨a, b⟩ := mark_sep h h1 k
    rw [a, b]
def IsIsolatedAt (c : Coc Γ X) (k : Γ) (x : X) : Prop := ∀ x', c.1 k x' = c.1 k x → x' = x
theorem is_prod {θ ψ χ : Coc Γ X} {N : Subgroup Γ} [N.Normal] (hθ : θ.Kill N) (hψ : ψ.Kill N) {g : Γ} {m : ℕ} {x : X}
    (hx : g • x = x) (hm : ∀ x : X, g ^ m • x = x) {z : X → ℂˣ} (hz : Sep g m N.index z)
    (hv : ∀ x, χ.1 (g ^ period g x) x = z x) (hi : IsIsolatedAt θ (g ^ m) x) :
    IsIsolatedAt ((θ * (ψ * χ)).prod (ψ * χ)⁻¹) (g ^ m) (x, x) := by
  rintro ⟨a, b⟩ he
  have he' : θ.1 (g ^ m) a * (ψ.1 (g ^ m) a * χ.1 (g ^ m) a) * (ψ.1 (g ^ m) b * χ.1 (g ^ m) b)⁻¹ =
      θ.1 (g ^ m) x * (ψ.1 (g ^ m) x * χ.1 (g ^ m) x) * (ψ.1 (g ^ m) x * χ.1 (g ^ m) x)⁻¹ := he
  rw [mul_inv_cancel_right] at he'
  have k : ∀ c : Coc Γ X, c.Kill N → ∀ y, c.1 (g ^ m) y ^ N.index = 1 := fun c hc y => by
    rw [← pow_fix c (hm y)]; exact (hc _ (N.pow_index_mem _) y).2
  have h2 := congrArg (· ^ N.index) he'
  simp only [mul_pow, inv_pow, k θ hθ, k ψ hψ, one_mul, mul_inv_eq_one] at h2
  rw [per_val χ (hm a), per_val χ (hm b), hv, hv] at h2
  have h3 := hz.2 a b h2
  rw [orb_val ψ (hm a) h3, orb_val χ (hm a) h3, mul_inv_cancel_right] at he'
  have h4 := hi a he'
  subst h4
  rw [orb_fix hx h3]
end SolubleTowers.L8
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.L8
open MulAction
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {S : Sys Γ}
def mm (S : Sys Γ) : ℕ := S.p * S.A.index
theorem systemExponent_pos (hS : S.Ax) : 0 < mm S :=
  Nat.mul_pos hS.base.1.pos (Nat.pos_of_ne_zero (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).2.1.index_ne_zero)
theorem pow_systemExponent_mem (hS : S.Ax) (g : Γ) : g ^ mm S ∈ S.A := by
  have := (hS.base.2.2.2.2.2.1 _ hS.base.2.2.2.2.1).1
  rw [mm, pow_mul]; exact S.A.pow_index_mem _
theorem eta_p (hS : S.Ax) (g : Γ) : (S.η g : ℂ) ^ S.p = 1 := by
  have := congrArg (fun f : Γ →* ℂˣ => ((f g : ℂˣ) : ℂ)) hS.base.2.1
  simpa using this
theorem eta_prim (hS : S.Ax) {g : Γ} (h : S.η g ≠ 1) : IsPrimitiveRoot (S.η g : ℂ) S.p := by
  have := Fact.mk hS.base.1
  have := orderOf_eq_prime (eta_p hS g) (by simpa using h)
  rw [← this]; exact IsPrimitiveRoot.orderOf _
theorem cls_eq (hS : S.Ax) {c : Coc Γ X} {g : Γ} {x : X} (hx : g • x = x) (a : ℕ) :
    ((S.η g : ℂ) ^ a * c.1 g x) ^ mm S = c.1 (g ^ mm S) x := by
  rw [pow_fix c hx, mul_pow, ← pow_mul, mul_comm a, mm, mul_assoc, pow_mul _ S.p, eta_p hS]; simp
theorem satake_map_pow_systemExponent (E : Eig) (hS : S.Ax) [Fintype X] {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl}
    (hw : S.Good c w) : (S.sat y w).map (· ^ mm S) = Finset.univ.val.map fun x => (c.1 (S.Fr w ^ mm S) x : ℂ) := by
  refine E.1 _ _ fun j => ?_
  have h := (hS.pw X c hc y hy w hw).1 (S.A.index * j)
  rw [← pow_mul, ← mul_assoc, pow_mul, Coc.ch, finsum_eq_sum_of_fintype] at h
  simp only [Multiset.map_map, Function.comp_def, ← pow_mul, mm, mul_assoc] at h ⊢
  rw [h]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : S.Fr w ^ mm S • x = x := hc.1.2.1 _ (pow_systemExponent_mem hS _) x
  have hx2 : (S.Fr w ^ (S.p * S.A.index)) ^ j • x = x := hc.1.2.1 _ (S.A.pow_mem (pow_systemExponent_mem hS _) j) x
  rw [← mul_assoc, pow_mul, if_pos hx2, ← Units.val_pow_eq_pow_val]
  exact congrArg _ (pow_fix c hx j)
theorem sat_cls (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl}
    (hw : S.Good c w) {s : ℂ} (hs : s ∈ S.sat y w) : ∃ x, (c.1 (S.Fr w ^ mm S) x : ℂ) = s ^ mm S := by
  have := hc.1.1; have := Fintype.ofFinite X
  have := Multiset.mem_map_of_mem (· ^ mm S) hs
  rw [satake_map_pow_systemExponent E hS hc hy hw] at this
  simpa using this
theorem sat_uni (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl}
    (hw : S.Good c w) {x : X} (hi : IsIsolatedAt c (S.Fr w ^ mm S) x) {s s' : ℂ} (hs : s ∈ S.sat y w) (hs' : s' ∈ S.sat y w)
    (h : s ^ mm S = c.1 (S.Fr w ^ mm S) x) (h' : s' ^ mm S = c.1 (S.Fr w ^ mm S) x) : s' = s := by
  have := hc.1.1; have := Fintype.ofFinite X
  by_contra hn
  have k := congrArg (Multiset.count (c.1 (S.Fr w ^ mm S) x : ℂ)) (satake_map_pow_systemExponent E hS hc hy hw)
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hs
  rw [ht] at hs' k
  have h1 := Multiset.mem_map_of_mem (· ^ mm S) ((Multiset.mem_cons.1 hs').resolve_left hn)
  simp only [h'] at h1
  have h2 := Multiset.one_le_count_iff_mem.2 h1
  rw [Multiset.map_cons, h, Multiset.count_cons_self, Multiset.count_map _ Finset.univ.val] at k
  have h3 : (Finset.univ.filter fun a : X => (c.1 (S.Fr w ^ mm S) x : ℂ) = c.1 (S.Fr w ^ mm S) a).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      rw [hi a (Units.ext (Finset.mem_filter.1 ha).2.symm), hi b (Units.ext (Finset.mem_filter.1 hb).2.symm)]
  have h4 : _ = (Finset.univ.filter fun a : X => (c.1 (S.Fr w ^ mm S) x : ℂ) = c.1 (S.Fr w ^ mm S) a).card := k
  omega
theorem sat_ex (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {y : S.Y} (hy : S.Dn y c.ch) {w : S.Pl}
    (hw : S.Good c w) (hη : S.η (S.Fr w) ≠ 1) {x : X} (hx : S.Fr w • x = x) :
    ∃ a : ℕ, (S.η (S.Fr w) : ℂ) ^ a * c.1 (S.Fr w) x ∈ S.sat y w := by
  have := hc.1.1; have := Fintype.ofFinite (Sys.Cy (S.Fr w) X)
  obtain ⟨e1, e2, -⟩ := E.2 Γ X c (S.Fr w)
  have k : (S.sat y w).map (· ^ S.p) = (∑ᶠ j : Sys.Cy (S.Fr w) X, Sys.cyc c (S.Fr w) j.out).map (· ^ S.p) := by
    refine E.1 _ _ fun j => ?_
    rw [(hS.pw X c hc y hy w hw).1 j, ← pow_mul, ← e1]
    simp only [Multiset.map_map, Function.comp_def, ← pow_mul]
  have m : (c.1 (S.Fr w) x : ℂ) ∈ ∑ᶠ j : Sys.Cy (S.Fr w) X, Sys.cyc c (S.Fr w) j.out := by
    rw [finsum_eq_sum_of_fintype, Multiset.mem_sum]
    refine ⟨Quotient.mk _ x, Finset.mem_univ _, ?_⟩
    rw [orb_fix hx (x' := (Quotient.mk _ x : Sys.Cy (S.Fr w) X).out) (Quotient.mk_out (s := orbitRel _ X) x), (e2 x).2.2.2.2.1 hx]
    simp
  have := Multiset.mem_map_of_mem (· ^ S.p) m
  rw [← k, Multiset.mem_map] at this
  obtain ⟨s, hs, h⟩ := this
  have : NeZero S.p := ⟨hS.base.1.ne_zero⟩
  obtain ⟨a, -, ha⟩ := (eta_prim hS hη).eq_pow_of_pow_eq_one (ξ := s / c.1 (S.Fr w) x)
    (by rw [div_pow, h, div_self (by simp)])
  exact ⟨a, by rwa [ha, div_mul_cancel₀ _ (Units.ne_zero _)]⟩
theorem is_of (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Adm c) {g : Γ} {x : X} (hx : g • x = x) (h : S.Iso c g x) :
    IsIsolatedAt c (g ^ mm S) x := by
  have := hc.1
  intro x' he
  by_contra hn
  obtain ⟨-, e2, -⟩ := E.2 Γ X c g
  obtain ⟨b, hb⟩ := Multiset.card_pos_iff_exists_mem.1 ((e2 x').2.1.symm ▸ (e2 x').1)
  refine h x' (fun ho => hn (orb_fix hx ho)) (c.1 g x) (by rw [(e2 x).2.2.2.2.1 hx]; simp) b hb ?_
  have h1 := (Polynomial.mem_nthRoots (e2 x').1).1 hb
  have h2 : g ^ mm S • x' = x' := hc.2.1 _ (pow_systemExponent_mem hS g) x'
  show _ ^ mm S = _ ^ mm S
  rw [← Units.val_pow_eq_pow_val, ← pow_fix c hx, ← he, per_val c h2, Units.val_pow_eq_pow_val, ← h1, ← pow_mul,
    Nat.mul_div_cancel' (pow_smul_eq_iff_period_dvd.1 h2)]
def FrobeniusFixedPointConditions (S : Sys Γ) (w w₀ : S.Pl) (x x₀ : X) : Prop :=
  S.η (S.Fr w) ≠ 1 ∧ S.η (S.Fr w₀) ≠ 1 ∧ S.Fr w • x = x ∧ S.Fr w₀ • x₀ = x₀
theorem exponentDifference_ex (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {w w₀ : S.Pl} {x x₀ : X} (hw : S.Good c w)
    (hw₀ : S.Good c w₀) (hP : FrobeniusFixedPointConditions S w w₀ x x₀) : ∃ d, S.DD c w w₀ x x₀ d := by
  obtain ⟨y, hy⟩ := hS.ex X c hc
  obtain ⟨a, ha⟩ := sat_ex E hS hc hy hw hP.1 hP.2.2.1
  obtain ⟨b, hb⟩ := sat_ex E hS hc hy hw₀ hP.2.1 hP.2.2.2
  refine ⟨a + (S.p - 1) * b, fun y' hy' => ?_⟩
  obtain ⟨j, hj⟩ := hS.uq X c hc y y' hy hy'
  refine ⟨j + b, ?_, ?_⟩
  · rw [hj w hw]
    refine Multiset.mem_map.2 ⟨_, ha, ?_⟩
    have : j + b + (a + (S.p - 1) * b) = j + a + S.p * b := by
      obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hS.base.1.ne_zero
      rw [hq]; simp; ring
    rw [this, pow_add, pow_add, pow_mul, eta_p hS]; ring
  · rw [hj w₀ hw₀]
    exact Multiset.mem_map.2 ⟨_, hb, by ring⟩
theorem exponentDifference_uni (E : Eig) (hS : S.Ax) {c : Coc Γ X} (hc : S.Ok c) {w w₀ : S.Pl} {x x₀ : X} (hw : S.Good c w)
    (hw₀ : S.Good c w₀) (hP : FrobeniusFixedPointConditions S w w₀ x x₀) (hi : IsIsolatedAt c (S.Fr w ^ mm S) x) (hi₀ : IsIsolatedAt c (S.Fr w₀ ^ mm S) x₀) {d d' : ℕ}
    (h : S.DD c w w₀ x x₀ d) (h' : S.DD c w w₀ x x₀ d') : d ≡ d' [MOD S.p] := by
  obtain ⟨y, hy⟩ := hS.ex X c hc
  obtain ⟨a, a1, a2⟩ := h y hy
  obtain ⟨b, b1, b2⟩ := h' y hy
  have k : ∀ {g : Γ}, S.η g ≠ 1 → ∀ {m n : ℕ} {u : ℂˣ}, (S.η g : ℂ) ^ m * u = (S.η g : ℂ) ^ n * u → m ≡ n [MOD S.p] :=
    fun hg m n u h => by
      have h2 := mul_right_cancel₀ u.ne_zero h
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj, pow_eq_pow_iff_modEq] at h2
      rwa [(IsPrimitiveRoot.coe_units_iff.1 (eta_prim hS hg)).eq_orderOf]
  have k1 := k hP.1 (sat_uni E hS hc hy hw hi b1 a1 (cls_eq hS hP.2.2.1 _) (cls_eq hS hP.2.2.1 _))
  have k2 := k hP.2.1 (sat_uni E hS hc hy hw₀ hi₀ b2 a2 (cls_eq hS hP.2.2.2 _) (cls_eq hS hP.2.2.2 _))
  exact Nat.ModEq.add_left_cancel k2 k1
theorem adm_mul (hS : S.Ax) {c c' : Coc Γ X} (h : S.Adm c) (h' : S.Adm c') : S.Adm (c * c') := by
  obtain ⟨a, b, N, hN, k⟩ := h
  obtain ⟨-, -, N', hN', k'⟩ := h'
  exact ⟨a, b, _, (hS.base.2.2.2.2.2.1 N hN).2.2 N' hN', fun n hn x =>
    ⟨(k n hn.1 x).1, by simp [(k n hn.1 x).2, (k' n hn.2 x).2]⟩⟩
theorem kill_mul {c c' : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) (h' : c'.Kill N) : (c * c').Kill N :=
  fun n hn x => ⟨(h n hn x).1, by simp [(h n hn x).2, (h' n hn x).2]⟩
theorem kill_inv {c : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) : (c⁻¹).Kill N :=
  fun n hn x => ⟨(h n hn x).1, by simp [(h n hn x).2]⟩
theorem kill_pow {c : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) (k : ℕ) : (c ^ k).Kill N :=
  fun n hn x => ⟨(h n hn x).1, by simp [(h n hn x).2]⟩
theorem condition_inv {c : Coc Γ X} (h : S.Ok c) : S.Ok c⁻¹ := by
  obtain ⟨⟨a, b, N, hN, k⟩, t, r⟩ := h
  exact ⟨⟨a, b, N, hN, kill_inv k⟩, t, fun x y h => r x y fun a ha => by simpa using h a ha⟩
end SolubleTowers.L8
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.L8
open MulAction
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {S : Sys Γ}
theorem reg_l {c c' : Coc Γ X} {A : Subgroup Γ} (h : (c.prod c'⁻¹).Reg A) (x₀ : X) : c.Reg A ∧ c'.Reg A :=
  ⟨fun x y he => (Prod.ext_iff.1 (h (x, x₀) (y, x₀) fun a ha => congrArg (· * (c'.1 a x₀)⁻¹) (he a ha))).1,
   fun x y he => (Prod.ext_iff.1 (h (x₀, x) (x₀, y) fun a ha => congrArg (c.1 a x₀ * ·⁻¹) (he a ha))).2⟩
theorem is_l {c c' : Coc Γ X} {k : Γ} {x : X} (h : IsIsolatedAt (c.prod c'⁻¹) k (x, x)) : IsIsolatedAt c k x ∧ IsIsolatedAt c' k x :=
  ⟨fun y he => (Prod.ext_iff.1 (h (y, x) (congrArg (· * (c'.1 k x)⁻¹) he))).1,
   fun y he => (Prod.ext_iff.1 (h (x, y) (congrArg (c.1 k x * ·⁻¹) he))).2⟩
theorem cocycleChar_diagonal_orbit_mul_prod_inv (E : Eig) [Finite X] (hT : Trs X (⊤ : Subgroup Γ)) (θ c : Coc Γ X) (x : X) :
    (((θ * c).prod c⁻¹).orb (x, x)).ch = θ.ch := by
  funext g
  refine (((E.2 Γ X θ g).2.2.2.2.2.1 _ (((θ * c).prod c⁻¹).orb (x, x))).2 x ⟨(x, x), mem_orbit_self _⟩ hT
    ⟨⟨⟨_, mem_orbit_self _⟩⟩, fun a b => ?_⟩ ?_ fun h _ => ?_).symm
  · obtain ⟨h, hh⟩ := exists_smul_eq Γ a b
    exact ⟨h, trivial, hh⟩
  · ext h
    simp only [mem_stabilizer_iff, Subtype.ext_iff, orbit.coe_smul, Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, and_self]
  · exact (mul_inv_cancel_right (θ.1 h x) (c.1 h x)).symm
theorem diag (E : Eig) (hS : S.Ax) {θ c : Coc Γ X} (h1 : S.Ok (θ * c)) (h2 : S.Ok c) (hr : ((θ * c).prod c⁻¹).Reg S.A)
    {y : S.Y} (hy : S.Dn y (θ * c).ch) : ∃ y₂ z, S.Dn y₂ c.ch ∧ S.Dn z θ.ch ∧ ∀ w, S.Good θ w → S.Good c w →
      ∀ s ∈ S.sat z w, ∃ a ∈ S.sat y w, ∃ b ∈ S.sat y₂ w, a * b⁻¹ = s := by
  have := h2.1.1
  obtain ⟨y₂, hy₂⟩ := hS.ex X c h2
  obtain ⟨y', hy', k⟩ := hS.inv X c h2 y₂ hy₂
  obtain ⟨z, z1, z2⟩ := hS.ten X _ h1 X _ (condition_inv h2) hr y y' hy hy'
  obtain ⟨x⟩ := h2.2.1.1
  let o : orbitRel.Quotient Γ (X × X) := Quotient.mk _ (x, x)
  obtain ⟨h, hh⟩ : o.out ∈ orbit Γ (x, x) := Quotient.mk_out (s := orbitRel _ _) (x, x)
  refine ⟨y₂, z o, hy₂, ?_, fun w a b s hs => ?_⟩
  · have := z1 o
    rw [← hh] at this
    rw [← cocycleChar_diagonal_orbit_mul_prod_inv E h2.2.1 θ c (h • x)]
    exact this
  · have := Fintype.ofFinite (orbitRel.Quotient Γ (X × X))
    have m : s ∈ ∑ᶠ o, S.sat (z o) w := by
      rw [finsum_eq_sum_of_fintype, Multiset.mem_sum]; exact ⟨o, Finset.mem_univ _, hs⟩
    rw [z2 w ⟨a.1, kill_mul a.2 b.2⟩ ⟨b.1, kill_inv b.2⟩, k w b] at m
    simpa using m
theorem frobenius_value_mul_mem_satake (E : Eig) (hS : S.Ax) {θ c : Coc Γ X} (h1 : S.Ok (θ * c)) (h2 : S.Ok c) {y y₂ : S.Y}
    (hy : S.Dn y (θ * c).ch) (hy₂ : S.Dn y₂ c.ch) {w : S.Pl} (g1 : S.Good θ w) (g2 : S.Good c w) {x : X}
    (hx : S.Fr w • x = x) (hi : IsIsolatedAt ((θ * c).prod c⁻¹) (S.Fr w ^ mm S) (x, x)) {m n : ℕ}
    (hm : ∃ a ∈ S.sat y w, ∃ b ∈ S.sat y₂ w, a * b⁻¹ = (S.η (S.Fr w) : ℂ) ^ m * θ.1 (S.Fr w) x)
    (hn : (S.η (S.Fr w) : ℂ) ^ n * c.1 (S.Fr w) x ∈ S.sat y₂ w) :
    (S.η (S.Fr w) : ℂ) ^ (m + n) * (θ * c).1 (S.Fr w) x ∈ S.sat y w := by
  obtain ⟨a, ha, b, hb, h⟩ := hm
  obtain ⟨x₁, e1⟩ := sat_cls E hS h1 hy ⟨g1.1, kill_mul g1.2 g2.2⟩ ha
  obtain ⟨x₂, e2⟩ := sat_cls E hS h2 hy₂ g2 hb
  have h3 := congrArg (· ^ mm S) h
  simp only [cls_eq hS hx] at h3
  rw [mul_pow, inv_pow, ← e1, ← e2, ← Units.val_inv_eq_inv_val, ← Units.val_mul, Units.val_inj] at h3
  have h4 := hi (x₁, x₂) (h3.trans (mul_inv_cancel_right (θ.1 _ x) (c.1 _ x)).symm)
  rw [(Prod.mk.inj h4).2] at e2
  have h5 := sat_uni E hS h2 hy₂ g2 (is_l hi).2 hn hb (cls_eq hS hx _) e2.symm
  have h6 : b ≠ 0 := by rw [h5]; simp
  rw [mul_inv_eq_iff_eq_mul₀ h6, h5] at h
  convert ha using 1
  rw [h, Coc.mul_ap, Units.val_mul]; ring
theorem exponentDifference_add (E : Eig) (hS : S.Ax) {θ c : Coc Γ X} (h1 : S.Ok (θ * c)) (h2 : S.Ok c) (hr : ((θ * c).prod c⁻¹).Reg S.A)
    {w w₀ : S.Pl} {x x₀ : X} (hP : FrobeniusFixedPointConditions S w w₀ x x₀) (g1 : S.Good θ w) (g2 : S.Good c w) (g3 : S.Good θ w₀) (g4 : S.Good c w₀)
    (hi : IsIsolatedAt ((θ * c).prod c⁻¹) (S.Fr w ^ mm S) (x, x)) (hi₀ : IsIsolatedAt ((θ * c).prod c⁻¹) (S.Fr w₀ ^ mm S) (x₀, x₀)) {d e : ℕ}
    (hd : S.DD θ w w₀ x x₀ d) (he : S.DD c w w₀ x x₀ e) : S.DD (θ * c) w w₀ x x₀ (d + e) := by
  intro y hy
  obtain ⟨y₂, z, hy₂, hz, k⟩ := diag E hS h1 h2 hr hy
  obtain ⟨a, a1, a2⟩ := hd z hz
  obtain ⟨b, b1, b2⟩ := he y₂ hy₂
  refine ⟨a + b, ?_, frobenius_value_mul_mem_satake E hS h1 h2 hy hy₂ g3 g4 hP.2.2.2 hi₀ (k w₀ g3 g4 _ a2) b2⟩
  rw [add_add_add_comm]
  exact frobenius_value_mul_mem_satake E hS h1 h2 hy hy₂ g1 g2 hP.2.2.1 hi (k w g1 g2 _ a1) b1
theorem pth (E : Eig) (hS : S.Ax) : S.Pth := by
  intro X _ φ w w₀ x x₀ hφ hp g g₀ hne hT
  obtain ⟨-, -, t1, t2, t3, t4, t5, t6⟩ := hT
  have hP : FrobeniusFixedPointConditions S w w₀ x x₀ := ⟨t1, t2, t3, t4⟩
  have ip := is_of E hS hp.1 t3 t5
  have ip₀ := is_of E hS hp.1 t4 t6
  have i1 : IsIsolatedAt φ (S.Fr w ^ mm S) x := fun a h => ip a (congrArg (· ^ S.p) h)
  have i₀ : IsIsolatedAt φ (S.Fr w₀ ^ mm S) x₀ := fun a h => ip₀ a (congrArg (· ^ S.p) h)
  have r1 : φ.Reg S.A := fun a b h => hp.2.2 a b fun i hi => congrArg (· ^ S.p) (h i hi)
  obtain ⟨hf, hF, N, hN, hK⟩ := hφ
  obtain ⟨hNn, hNf, hNA⟩ := hS.base.2.2.2.2.2.1 N hN
  have hm : ∀ (g : Γ) (x : X), g ^ mm S • x = x := fun g x => hF _ (pow_systemExponent_mem hS g) x
  choose z hz using fun g : Γ => ex_sep g (systemExponent_pos hS) (Nat.pos_of_ne_zero hNf.index_ne_zero) (hm g)
  obtain ⟨χ, c1, c2, c3, c4, c5, c6⟩ := hS.mark X hf hF hp.2.1 N hN w w₀ (z (S.Fr w)) (z (S.Fr w₀)) 5 g.1 g₀.1
    (hne.imp id fun h => ⟨h, by rw [h]⟩) (hz _).1 (hz _).1 (by norm_num)
  have hM := mark_of χ (hS.base.2.2.2.2.2.1 _ (hNA _ hS.base.2.2.2.2.1)).1 (fun a ha => hF a ha.2) hp.2.1 c6
  have ad : ∀ i, S.Adm (φ ^ i) := fun i => ⟨hf, hF, N, hN, kill_pow hK i⟩
  have gd : ∀ i, S.Good (φ ^ i) w ∧ S.Good (φ ^ i) w₀ := fun i => ⟨⟨g.1, kill_pow g.2 i⟩, g₀.1, kill_pow g₀.2 i⟩
  have gc : ∀ i, S.Good (φ ^ i * χ) w ∧ S.Good (φ ^ i * χ) w₀ := fun i =>
    ⟨⟨g.1, kill_mul (gd i).1.2 c2.2⟩, g₀.1, kill_mul (gd i).2.2 c3.2⟩
  have rr := fun i => reg_prod hM hK (kill_pow hK i) r1
  have ii := fun i => is_prod hK (kill_pow hK i) t3 (hm _) (hz _) c4 i1
  have ii₀ := fun i => is_prod hK (kill_pow hK i) t4 (hm _) (hz _) c5 i₀
  have ok : ∀ i, S.Ok (φ ^ i * χ) := fun i => ⟨adm_mul hS (ad i) c1, hp.2.1, (reg_l (rr i) x).2⟩
  have sc : ∀ i, φ * (φ ^ i * χ) = φ ^ (i + 1) * χ := fun i => by rw [pow_succ', mul_assoc]
  obtain ⟨d, hd⟩ := exponentDifference_ex E hS ⟨⟨hf, hF, N, hN, hK⟩, hp.2.1, r1⟩ g g₀ hP
  obtain ⟨e, he⟩ := exponentDifference_ex E hS (ok 0) (gc 0).1 (gc 0).2 hP
  obtain ⟨f, hf'⟩ := exponentDifference_ex E hS hp (gd _).1 (gd _).2 hP
  have ind : ∀ i, S.DD (φ ^ i * χ) w w₀ x x₀ (i * d + e) := fun i => by
    induction i with
    | zero => simpa using he
    | succ i ih =>
      have := exponentDifference_add E hS (sc i ▸ ok (i + 1)) (ok i) (rr i) hP g (gc i).1 g₀ (gc i).2 (ii i) (ii₀ i) hd ih
      rw [sc] at this
      convert this using 1
      ring
  have sp : φ ^ S.p * (φ ^ 0 * χ) = φ ^ S.p * χ := by simp
  have h2 := exponentDifference_add E hS (sp ▸ ok S.p) (ok 0) (reg_prod hM (kill_pow hK _) (kill_pow hK 0) hp.2.2) hP (gd _).1 (gc 0).1
    (gd _).2 (gc 0).2 (is_prod (kill_pow hK _) (kill_pow hK 0) t3 (hm _) (hz _) c4 ip)
    (is_prod (kill_pow hK _) (kill_pow hK 0) t4 (hm _) (hz _) c5 ip₀) hf' he
  rw [sp] at h2
  have h3 := (exponentDifference_uni E hS (ok _) (gc _).1 (gc _).2 hP (is_l (ii _)).2 (is_l (ii₀ _)).2 h2 (ind _)).add_right_cancel' e
  obtain ⟨q, rfl⟩ := (Nat.modEq_zero_iff_dvd.1 (h3.trans (Nat.modEq_zero_iff_dvd.2 ⟨d, rfl⟩)))
  intro y hy
  obtain ⟨a, a1, a2⟩ := hf' y hy
  refine ⟨a, ?_, a2⟩
  rwa [pow_add, pow_mul, eta_p hS, one_pow, mul_one] at a1
end SolubleTowers.L8
namespace SolubleTowers
theorem l8 (E : Eig) : L8 := fun _ _ _ hS => L8.pth E hS
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace L9
open Sys
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]

theorem cocycle_apply_one₅ (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have h := c.cocycle_mul₂ 1 1 x
  simp only [mul_one, one_smul] at h
  exact (left_eq_mul.1 h)

theorem cocycle_pow_of_fixed (c : Coc Γ X) (h : Γ) (x : X) (hx : h • x = x) (k : ℕ) : c.1 (h ^ k) x = c.1 h x ^ k := by
  induction k with
  | zero => simpa using cocycle_apply_one₅ c x
  | succ k ih => rw [pow_succ, c.cocycle_mul₂, hx, ih, pow_succ]

theorem cocycle_conj_of_fixed (c : Coc Γ X) (i b : Γ) (y : X) (hi : i • (b • y) = b • y) :
    c.1 (b⁻¹ * i * b) y = c.1 i (b • y) := by
  have h1 : c.1 b⁻¹ (b • y) * c.1 b y = 1 := by
    have := c.cocycle_mul₂ b⁻¹ b y
    rw [inv_mul_cancel, cocycle_apply_one₅] at this
    exact this.symm
  rw [mul_assoc, c.cocycle_mul₂, c.cocycle_mul₂ i b y, mul_smul, hi]
  calc c.1 b⁻¹ (b • y) * (c.1 i (b • y) * c.1 b y) = (c.1 b⁻¹ (b • y) * c.1 b y) * c.1 i (b • y) := by
        rw [mul_comm (c.1 i (b • y)), mul_assoc]
    _ = _ := by rw [h1, one_mul]

theorem period_dvd (g : Γ) (x : X) {T : ℕ} (h : g ^ T • x = x) : MulAction.period g x ∣ T :=
  Function.IsPeriodicPt.minimalPeriod_dvd (MulAction.isPeriodicPt_smul_iff.2 h)

theorem cyc_pow (c : Coc Γ X) (g : Γ) (x : X) {T : ℕ} (hT : 0 < T) (h : g ^ T • x = x) {b : ℂ}
    (hb : b ∈ cyc c g x) : b ^ T = (c.1 (g ^ T) x : ℂ) := by
  have hf : 0 < MulAction.period g x := MulAction.period_pos_of_fixed hT h
  obtain ⟨k, hk⟩ := period_dvd g x h
  have h1 : b ^ MulAction.period g x = (c.1 (g ^ MulAction.period g x) x : ℂ) :=
    (Polynomial.mem_nthRoots hf).1 hb
  rw [hk, pow_mul, h1, pow_mul, cocycle_pow_of_fixed c _ x (MulAction.pow_period_smul g x) k]
  simp

def ft (T : ℕ) (b : ℂ) : ℂ := if b ^ T = 1 then b else 0
def TorsionElementSum (T : ℕ) : Multiset ℂ →+ ℂ := (Multiset.sumAddMonoidHom).comp (Multiset.mapAddMonoidHom (ft T))
theorem Fh_eq_sum_map_ft (T : ℕ) (s : Multiset ℂ) : TorsionElementSum T s = (s.map (ft T)).sum := rfl

theorem Fh_eq_sum_of_pow_eq_one (T : ℕ) (s : Multiset ℂ) (h : ∀ b ∈ s, b ^ T = 1) : TorsionElementSum T s = s.sum := by
  rw [Fh_eq_sum_map_ft, Multiset.map_congr rfl (g := id) (fun b hb => by simp [ft, h b hb])]; simp

theorem Fh_eq_zero_of_pow_ne_one (T : ℕ) (s : Multiset ℂ) (h : ∀ b ∈ s, b ^ T ≠ 1) : TorsionElementSum T s = 0 := by
  rw [Fh_eq_sum_map_ft, Multiset.map_congr rfl (g := fun _ => (0 : ℂ)) (fun b hb => by simp [ft, h b hb])]; simp

def pr (s t : Multiset ℂ) : Multiset ℂ := s.bind fun a => t.map (a * ·)
theorem exists_mul_of_mem_multisetProduct {s t : Multiset ℂ} {b : ℂ} (h : b ∈ pr s t) : ∃ a ∈ s, ∃ c ∈ t, b = a * c := by
  simp only [pr, Multiset.mem_bind, Multiset.mem_map] at h
  obtain ⟨a, ha, c, hc, rfl⟩ := h
  exact ⟨a, ha, c, hc, rfl⟩
theorem sum_multisetProduct (s t : Multiset ℂ) : (pr s t).sum = s.sum * t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [pr]
  | cons a s ih =>
    simp only [pr, Multiset.cons_bind, Multiset.sum_add, Multiset.sum_cons, add_mul] at ih ⊢
    rw [ih, Multiset.sum_map_mul_left]; simp

def prL (t : Multiset ℂ) : Multiset ℂ →+ Multiset ℂ where
  toFun s := pr s t
  map_zero' := by simp [pr]
  map_add' a b := by simp [pr, Multiset.add_bind]
def prR (s : Multiset ℂ) : Multiset ℂ →+ Multiset ℂ where
  toFun t := pr s t
  map_zero' := by simp [pr]
  map_add' a b := by simp [pr, Multiset.bind_add]

theorem Fh_pr_finsum_finsum {ι : Type} [Finite ι] (s t : ι → Multiset ℂ) (T : ℕ) :
    TorsionElementSum T (pr (∑ᶠ j, s j) (∑ᶠ k, t k)) = ∑ᶠ j, ∑ᶠ k, TorsionElementSum T (pr (s j) (t k)) := by
  have h1 : pr (∑ᶠ j, s j) (∑ᶠ k, t k) = ∑ᶠ j, pr (s j) (∑ᶠ k, t k) :=
    AddMonoidHom.map_finsum (prL (∑ᶠ k, t k)) (Set.toFinite _)
  rw [h1, AddMonoidHom.map_finsum (TorsionElementSum T) (Set.toFinite _)]
  refine finsum_congr fun j => ?_
  have h2 : pr (s j) (∑ᶠ k, t k) = ∑ᶠ k, pr (s j) (t k) :=
    AddMonoidHom.map_finsum (prR (s j)) (Set.toFinite _)
  rw [h2, AddMonoidHom.map_finsum (TorsionElementSum T) (Set.toFinite _)]

theorem map_finsum' {ι : Type} [Finite ι] (s : ι → Multiset ℂ) (f : ℂ → ℂ) :
    (∑ᶠ j, s j).map f = ∑ᶠ j, (s j).map f :=
  AddMonoidHom.map_finsum (Multiset.mapAddMonoidHom f) (Set.toFinite _)

theorem sum_finsum' {ι : Type} [Finite ι] (s : ι → Multiset ℂ) : (∑ᶠ j, s j).sum = ∑ᶠ j, (s j).sum :=
  AddMonoidHom.map_finsum (Multiset.sumAddMonoidHom) (Set.toFinite _)

theorem mem_finsum' {ι : Type} [Finite ι] {s : ι → Multiset ℂ} {b : ℂ} (h : b ∈ ∑ᶠ j, s j) : ∃ j, b ∈ s j := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype] at h
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.1 h
  exact ⟨j, hj⟩

end L9
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace L9
open Sys
variable {Γ : Type} [Group Γ] {X X' : Type} [MulAction Γ X] [MulAction Γ X']

theorem kill_mono {c : Coc Γ X} {N N' : Subgroup Γ} (h : c.Kill N) (hle : N' ≤ N) : c.Kill N' :=
  fun n hn => h n (hle hn)
theorem kill_mul {c c' : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) (h' : c'.Kill N) : (c * c').Kill N :=
  fun n hn x => ⟨(h n hn x).1, by simp [(h n hn x).2, (h' n hn x).2]⟩
theorem kill_pow {c : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) (k : ℕ) : (c ^ k).Kill N :=
  fun n hn x => ⟨(h n hn x).1, by simp [(h n hn x).2]⟩
theorem kill_inv {c : Coc Γ X} {N : Subgroup Γ} (h : c.Kill N) : (c⁻¹).Kill N :=
  fun n hn x => ⟨(h n hn x).1, by simp [(h n hn x).2]⟩
theorem kill_prod {c : Coc Γ X} {c' : Coc Γ X'} {N : Subgroup Γ} (h : c.Kill N) (h' : c'.Kill N) :
    (c.prod c').Kill N := fun n hn x =>
  ⟨Prod.ext (h n hn x.1).1 (h' n hn x.2).1, by
    show c.1 n x.1 * c'.1 n x.2 = 1
    rw [(h n hn x.1).2, (h' n hn x.2).2, one_mul]⟩
theorem kill_orb {c : Coc Γ X} {N : Subgroup Γ} (x : X) (h : c.Kill N) : (c.orb x).Kill N :=
  fun n hn P => ⟨Subtype.ext (h n hn P.1).1, (h n hn P.1).2⟩

variable (S : Sys Γ)

theorem adm_mul (hb : S.Base) {c c' : Coc Γ X} (h : S.Adm c) (h' : S.Adm c') : S.Adm (c * c') := by
  obtain ⟨hf, hx, N, hN, hk⟩ := h
  obtain ⟨_, _, N', hN', hk'⟩ := h'
  have h3 := (hb.2.2.2.2.2.1 N hN).2.2 N' hN'
  exact ⟨hf, hx, N ⊓ N', h3, kill_mul (kill_mono hk inf_le_left) (kill_mono hk' inf_le_right)⟩
theorem adm_pow {c : Coc Γ X} (h : S.Adm c) (k : ℕ) : S.Adm (c ^ k) := by
  obtain ⟨hf, hx, N, hN, hk⟩ := h
  exact ⟨hf, hx, N, hN, kill_pow hk k⟩
theorem adm_inv {c : Coc Γ X} (h : S.Adm c) : S.Adm c⁻¹ := by
  obtain ⟨hf, hx, N, hN, hk⟩ := h
  exact ⟨hf, hx, N, hN, kill_inv hk⟩
theorem adm_prod (hb : S.Base) {c : Coc Γ X} {c' : Coc Γ X'} (h : S.Adm c) (h' : S.Adm c') : S.Adm (c.prod c') := by
  obtain ⟨hf, hx, N, hN, hk⟩ := h
  obtain ⟨hf', hx', N', hN', hk'⟩ := h'
  have h3 := (hb.2.2.2.2.2.1 N hN).2.2 N' hN'
  exact ⟨@Finite.instProd _ _ hf hf', fun a ha x => Prod.ext (hx a ha x.1) (hx' a ha x.2), N ⊓ N', h3,
    kill_prod (kill_mono hk inf_le_left) (kill_mono hk' inf_le_right)⟩
theorem adm_orb {c : Coc Γ X} (x : X) (h : S.Adm c) : S.Adm (c.orb x) := by
  obtain ⟨hf, hx, N, hN, hk⟩ := h
  exact ⟨Subtype.finite, fun a ha P => Subtype.ext (hx a ha P.1), N, hN, kill_orb x hk⟩

theorem admissible_orb {c : Coc Γ X} (x : X) (h : S.Adm c) (hr : c.Reg S.A) : S.Ok (c.orb x) :=
  ⟨adm_orb S x h, ⟨⟨⟨x, MulAction.mem_orbit_self x⟩⟩, fun P Q => by
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq Γ P Q
    exact ⟨h, Subgroup.mem_top h, hh⟩⟩, fun P Q hPQ => Subtype.ext (hr _ _ hPQ)⟩

theorem good_mul {c c' : Coc Γ X} {w : S.Pl} (h : S.Good c w) (h' : S.Good c' w) : S.Good (c * c') w :=
  ⟨h.1, kill_mul h.2 h'.2⟩
theorem good_pow {c : Coc Γ X} {w : S.Pl} (h : S.Good c w) (k : ℕ) : S.Good (c ^ k) w := ⟨h.1, kill_pow h.2 k⟩
theorem good_inv {c : Coc Γ X} {w : S.Pl} (h : S.Good c w) : S.Good c⁻¹ w := ⟨h.1, kill_inv h.2⟩
theorem good_prod {c : Coc Γ X} {c' : Coc Γ X'} {w : S.Pl} (h : S.Good c w) (h' : S.Good c' w) :
    S.Good (c.prod c') w := ⟨h.1, kill_prod h.2 h'.2⟩
theorem good_orb {c : Coc Γ X} {w : S.Pl} (x : X) (h : S.Good c w) : S.Good (c.orb x) w := ⟨h.1, kill_orb x h.2⟩

def IsMarkedAt (I : Γ → Γ) (x₁ : X) (τ : ℂˣ) (c : Coc Γ X) : Prop := ∀ b y, c.1 (I b) y = if b • y = x₁ then τ else 1

theorem cocycle_Reg_of_Mrk {I : Γ → Γ} {x₁ : X} {τ : ℂˣ} {c : Coc Γ X} (hI : ∀ b, I b ∈ S.A) (hτ : τ ≠ 1)
    (htr : Trs X (⊤ : Subgroup Γ)) (hm : IsMarkedAt I x₁ τ c) : c.Reg S.A := by
  intro x y h
  by_contra hne
  obtain ⟨b, -, hb⟩ := htr.2 x x₁
  have hy : b • y ≠ x₁ := fun e => hne (smul_left_cancel b (hb.trans e.symm))
  have := h (I b) (hI b)
  rw [hm, hm, if_pos hb, if_neg hy] at this
  exact hτ this

theorem reg_prod {I : Γ → Γ} {x₁ : X} {τ : ℂˣ} {ψ c₁ c₂ : Coc Γ X} (hI : ∀ b, I b ∈ S.A) (hτ : τ ≠ 1) (hτ2 : τ ^ 2 ≠ 1)
    (htr : Trs X (⊤ : Subgroup Γ)) (h1 : IsMarkedAt I x₁ τ c₁) (h2 : IsMarkedAt I x₁ τ c₂) (hψ : ψ.Reg S.A) (hc : c₁ = ψ * c₂) :
    (c₁.prod c₂⁻¹).Reg S.A := by
  have hinv : τ ≠ τ⁻¹ := fun e => hτ2 (by rw [pow_two]; nth_rw 1 [e]; simp)
  rintro ⟨x, x'⟩ ⟨y, y'⟩ h
  have ap : ∀ a u v, (c₁.prod c₂⁻¹).1 a (u, v) = c₁.1 a u * (c₂.1 a v)⁻¹ := fun _ _ _ => rfl
  have key : ∀ b, (if b • x = x₁ then τ else 1) * (if b • x' = x₁ then τ else 1)⁻¹ =
      (if b • y = x₁ then τ else 1) * (if b • y' = x₁ then τ else 1)⁻¹ := fun b => by
    have := h (I b) (hI b)
    rw [ap, ap, h1, h1, h2, h2] at this
    exact this
  by_cases hxx : x = x'
  · subst hxx
    by_cases hyy : y = y'
    · subst hyy
      have : x = y := hψ x y fun a ha => by
        have := h a ha
        rw [ap, ap, hc] at this
        simpa using this
      rw [this]
    · exfalso
      obtain ⟨b, -, hb⟩ := htr.2 y x₁
      have hy : b • y' ≠ x₁ := fun e => hyy (smul_left_cancel b (hb.trans e.symm))
      have := key b
      rw [if_pos hb, if_neg hy, mul_inv_cancel] at this
      exact hτ (by simpa using this.symm)
  · obtain ⟨b, -, hb⟩ := htr.2 x x₁
    have hb' : b • x' ≠ x₁ := fun e => hxx (smul_left_cancel b (hb.trans e.symm))
    obtain ⟨d, -, hd⟩ := htr.2 x' x₁
    have hd' : d • x ≠ x₁ := fun e => hxx (smul_left_cancel d (e.trans hd.symm))
    have k1 := key b
    have k2 := key d
    rw [if_pos hb, if_neg hb'] at k1
    rw [if_pos hd, if_neg hd'] at k2
    have e1 : b • y = x₁ := by
      by_contra hn
      rw [if_neg hn] at k1
      by_cases h' : b • y' = x₁
      · rw [if_pos h'] at k1; exact hinv (by simpa using k1)
      · rw [if_neg h'] at k1; exact hτ (by simpa using k1)
    have e2 : d • y' = x₁ := by
      by_contra hn
      rw [if_neg hn] at k2
      by_cases h' : d • y = x₁
      · rw [if_pos h'] at k2
        have k3 : τ⁻¹ = τ := by simpa using k2
        exact hinv k3.symm
      · rw [if_neg h'] at k2; exact hτ (by simpa using k2)
    have e3 : y = x := smul_left_cancel b (e1.trans hb.symm)
    have e4 : y' = x' := smul_left_cancel d (e2.trans hd.symm)
    rw [e3, e4]

theorem exZ (g : Γ) [Finite X] (B : ℕ) : ∃ z : X → ℂˣ, (∀ x, IsOfFinOrder (z x)) ∧ (∀ x, z (g • x) = z x) ∧
    ∀ x x' m m', 0 < m → m ≤ B → 0 < m' → m' ≤ B → z x ^ m = z x' ^ m' →
      x' ∈ MulAction.orbit (Subgroup.zpowers g) x := by
  have hfin : Finite (Cy g X) := Quotient.finite _
  let e : Cy g X → ℕ := fun j => (Finite.equivFin (Cy g X) j : ℕ)
  have he : Function.Injective e := Fin.val_injective.comp (Finite.equivFin (Cy g X)).injective
  let ℓ : Cy g X → ℕ := fun j => Nat.nth Nat.Prime (B + e j)
  have hp : ∀ j, (ℓ j).Prime := fun j => Nat.prime_nth_prime _
  have hB : ∀ j, B < ℓ j := fun j => by
    have := Nat.add_two_le_nth_prime (B + e j)
    simp only [ℓ]; omega
  have hinj : Function.Injective ℓ := fun a b h =>
    he (Nat.add_left_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime h))
  have hv : ∀ n : ℕ, 0 < n → ∃ v : ℂˣ, orderOf v = n := fun n hn => by
    have hz := Complex.isPrimitiveRoot_exp n hn.ne'
    refine ⟨(hz.isUnit hn.ne').unit, ?_⟩
    rw [← orderOf_units, IsUnit.unit_spec]
    exact hz.eq_orderOf.symm
  choose! v hv' using hv
  let q : X → Cy g X := fun x => Quotient.mk'' x
  have ho : ∀ j, orderOf (v (ℓ j)) = ℓ j := fun j => hv' _ (hp j).pos
  have hom : ∀ j m, 0 < m → m ≤ B → orderOf (v (ℓ j) ^ m) = ℓ j := fun j m h0 h1 => by
    rw [Nat.Coprime.orderOf_pow, ho]
    rw [ho]
    exact (Nat.Prime.coprime_iff_not_dvd (hp j)).2 (Nat.not_dvd_of_pos_of_lt h0 (lt_of_le_of_lt h1 (hB j)))
  refine ⟨fun x => v (ℓ (q x)), fun x => ?_, fun x => ?_, fun x x' m m' h0 h1 h0' h1' h => ?_⟩
  · exact orderOf_pos_iff.1 (by rw [ho]; exact (hp _).pos)
  · have hmem : g • x ∈ MulAction.orbit (Subgroup.zpowers g) x := ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩
    have : q (g • x) = q x := Quotient.sound' (s₁ := MulAction.orbitRel (Subgroup.zpowers g) X) (MulAction.orbitRel_apply.2 hmem)
    simp only [this]
  · have h2 := congrArg orderOf h
    rw [hom _ m h0 h1, hom _ m' h0' h1'] at h2
    have h3 : q x = q x' := hinj h2
    exact MulAction.orbitRel_apply.1 (Quotient.exact' h3.symm)

end L9
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace L9
open Sys
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]

section eig
variable (E : Eig) {Y : Type} [MulAction Γ Y] [Finite Y]
include E
theorem eig_fix (c : Coc Γ Y) (g : Γ) (x : Y) (h : g • x = x) : Sys.cyc c g x = {(c.1 g x : ℂ)} :=
  ((E.2 Γ Y c g).2.1 x).2.2.2.2.1 h
theorem eig_nf (c : Coc Γ Y) (g : Γ) (x : Y) (h : g • x ≠ x) : (Sys.cyc c g x).sum = 0 :=
  ((E.2 Γ Y c g).2.1 x).2.2.2.2.2 h
theorem eig_orb (c : Coc Γ Y) (g : Γ) (x x' : Y) (h : x' ∈ MulAction.orbit (Subgroup.zpowers g) x) :
    Sys.cyc c g x' = Sys.cyc c g x := ((E.2 Γ Y c g).2.1 x).2.2.2.1 x' h
theorem cocycleChar_eq_finsum_cycles (c : Coc Γ Y) (g : Γ) : c.ch g = ∑ᶠ j : Cy g Y, (Sys.cyc c g j.out).sum := by
  have h := (E.2 Γ Y c g).1 1
  have hf : Finite (Cy g Y) := Quotient.finite _
  simp only [pow_one, Multiset.map_id'] at h
  rw [← h, sum_finsum']
end eig

abbrev qc (g : Γ) (x : X) : Cy g X := Quotient.mk'' x

theorem qc_out (g : Γ) (j : Cy g X) : qc g j.out = j := Quotient.out_eq' j
theorem qc_eq (g : Γ) {x x' : X} (h : x' ∈ MulAction.orbit (Subgroup.zpowers g) x) : qc g x' = qc g x :=
  Quotient.sound' (s₁ := MulAction.orbitRel (Subgroup.zpowers g) X) (MulAction.orbitRel_apply.2 h)
theorem out_mem (g : Γ) (x : X) : (qc g x).out ∈ MulAction.orbit (Subgroup.zpowers g) x :=
  MulAction.orbitRel_apply.1 (Quotient.exact' (qc_out g (qc g x)))

def Tag (g : Γ) (T : ℕ) (c₁ c₂ : Coc Γ X) (t : X → ℂˣ) : Prop :=
  (∀ x, c₁.1 (g ^ T) x = t x) ∧ (∀ x, c₂.1 (g ^ T) x = t x) ∧
    ∀ x x', t x = t x' → x' ∈ MulAction.orbit (Subgroup.zpowers g) x

variable (S : Sys Γ) {g : Γ} {T : ℕ} {t : X → ℂˣ} {c c₁ c₂ ψ : Coc Γ X}

theorem iso_of (hT : 0 < T) (hf : ∀ x : X, g ^ T • x = x) (hd : S.p * S.A.index ∣ T) (ht : ∀ x, c.1 (g ^ T) x = t x)
    (hi : ∀ x x', t x = t x' → x' ∈ MulAction.orbit (Subgroup.zpowers g) x) (x : X) : S.Iso c g x := by
  intro x' hx' a ha b hb hc
  obtain ⟨k, hk⟩ := hd
  have h1 := cyc_pow c g x hT (hf x) ha
  have h2 := cyc_pow c g x' hT (hf x') hb
  have h3 : (t x : ℂ) = t x' := by
    rw [← ht, ← ht, ← h1, ← h2, hk, pow_mul a, pow_mul b]
    exact congrArg (· ^ k) hc
  exact hx' (hi x x' (Units.ext h3))

theorem mul_tag {κ β : ℂ} {a : ℕ} (hκ : κ ^ T = 1) : (κ ^ a * β) ^ T = β ^ T := by
  rw [mul_pow, ← pow_mul, mul_comm a, pow_mul, hκ, one_pow, one_mul]

theorem expo [Finite X] (E : Eig) (hT : 0 < T) (hf : ∀ x : X, g ^ T • x = x) (ht : ∀ x, c.1 (g ^ T) x = t x)
    (hi : ∀ x x', t x = t x' → x' ∈ MulAction.orbit (Subgroup.zpowers g) x) {κ : ℂ} (hκT : κ ^ T = 1)
    (a : Cy g X → ℕ) (x : X) (hx : g • x = x) (b : ℕ)
    (hb : κ ^ b * (c.1 g x : ℂ) ∈ ∑ᶠ j : Cy g X, (Sys.cyc c g j.out).map (κ ^ a j * ·)) :
    κ ^ a (qc g x) = κ ^ b := by
  have hfin : Finite (Cy g X) := Quotient.finite _
  obtain ⟨j, hj⟩ := mem_finsum' hb
  obtain ⟨β, hβ, e⟩ := Multiset.mem_map.1 hj
  have h1 : β ^ T = t j.out := by rw [cyc_pow c g _ hT (hf _) hβ, ht]
  have h2 : (κ ^ b * (c.1 g x : ℂ)) ^ T = t x := by
    rw [mul_tag hκT, ← ht]
    rw [cocycle_pow_of_fixed c g x hx]; simp
  have h3 : (t j.out : ℂ) = t x := by
    rw [← h1, ← h2, ← e, mul_tag hκT]
  have h4 : j.out ∈ MulAction.orbit (Subgroup.zpowers g) x := hi _ _ (Units.ext h3.symm)
  have h5 : qc g x = j := by rw [← qc_eq g h4, qc_out]
  rw [eig_orb E c g x _ h4, eig_fix E c g x hx, Multiset.mem_singleton] at hβ
  subst hβ
  rw [h5]
  exact mul_right_cancel₀ (Units.ne_zero _) e

theorem left_eq [Finite X] (E : Eig) (hT : 0 < T) (hf : ∀ x : X, g ^ T • x = x) (ht : Tag g T c₁ c₂ t) (hc : c₁ = ψ * c₂)
    {κ Ka Kb : ℂ} (hκ0 : κ ≠ 0) (hκT : κ ^ T = 1) (a b : Cy g X → ℕ)
    (ha : ∀ x, g • x = x → κ ^ a (qc g x) = Ka) (hb : ∀ x, g • x = x → κ ^ b (qc g x) = Kb) :
    TorsionElementSum T (pr (∑ᶠ j : Cy g X, (Sys.cyc c₁ g j.out).map (κ ^ a j * ·))
      ((∑ᶠ j : Cy g X, (Sys.cyc c₂ g j.out).map (κ ^ b j * ·)).map (·⁻¹))) = Ka * Kb⁻¹ * ψ.ch g := by
  have hfin : Finite (Cy g X) := Quotient.finite _
  rw [map_finsum', Fh_pr_finsum_finsum, cocycleChar_eq_finsum_cycles E ψ g]
  obtain ⟨t1, t2, ti⟩ := ht
  have tg : ∀ (j k : Cy g X), ∀ u ∈ (Sys.cyc c₁ g j.out).map (κ ^ a j * ·),
      ∀ v ∈ ((Sys.cyc c₂ g k.out).map (κ ^ b k * ·)).map (·⁻¹), (u * v) ^ T = t j.out * (t k.out : ℂ)⁻¹ := by
    intro j k u hu v hv
    obtain ⟨u', hu', rfl⟩ := Multiset.mem_map.1 hu
    obtain ⟨v', hv', rfl⟩ := Multiset.mem_map.1 hv
    obtain ⟨v'', hv'', rfl⟩ := Multiset.mem_map.1 hv'
    rw [mul_pow, mul_tag hκT, cyc_pow c₁ g _ hT (hf _) hu', t1, inv_pow, mul_tag hκT,
      cyc_pow c₂ g _ hT (hf _) hv'', t2]
  have hoff : ∀ j k : Cy g X, k ≠ j → TorsionElementSum T (pr ((Sys.cyc c₁ g j.out).map (κ ^ a j * ·))
      (((Sys.cyc c₂ g k.out).map (κ ^ b k * ·)).map (·⁻¹))) = 0 := by
    intro j k hjk
    refine Fh_eq_zero_of_pow_ne_one T _ fun u hu h1 => hjk ?_
    obtain ⟨u1, h2, u2, h3, rfl⟩ := exists_mul_of_mem_multisetProduct hu
    rw [tg j k _ h2 _ h3] at h1
    have h4 : (t j.out : ℂ) = t k.out := by
      have h0 : (t k.out : ℂ) ≠ 0 := Units.ne_zero _
      field_simp at h1
      exact h1
    rw [← qc_out g k, ← qc_out g j]
    exact qc_eq g (ti _ _ (Units.ext h4))
  have hdg : ∀ j : Cy g X, TorsionElementSum T (pr ((Sys.cyc c₁ g j.out).map (κ ^ a j * ·))
      (((Sys.cyc c₂ g j.out).map (κ ^ b j * ·)).map (·⁻¹))) = Ka * Kb⁻¹ * (Sys.cyc ψ g j.out).sum := by
    intro j
    rw [Fh_eq_sum_of_pow_eq_one T _ ?_, sum_multisetProduct]
    · by_cases hx : g • j.out = j.out
      · have e1 := ha _ hx
        have e2 := hb _ hx
        rw [qc_out] at e1 e2
        rw [eig_fix E c₁ g _ hx, eig_fix E c₂ g _ hx, eig_fix E ψ g _ hx, e1, e2]
        simp only [Multiset.map_singleton, Multiset.sum_singleton, hc, Coc.mul_ap, Units.val_mul]
        have h0 : ((c₂.1 g j.out : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
        by_cases hK : Kb = 0
        · simp [hK]
        · field_simp
      · rw [Multiset.sum_map_mul_left, Multiset.map_id', eig_nf E c₁ g _ hx, eig_nf E ψ g _ hx]; simp
    · intro u hu
      obtain ⟨u1, h2, u2, h3, rfl⟩ := exists_mul_of_mem_multisetProduct hu
      rw [tg j j _ h2 _ h3]
      exact mul_inv_cancel₀ (Units.ne_zero _)
  have h1 : ∀ j : Cy g X, (∑ᶠ k : Cy g X, TorsionElementSum T (pr ((Sys.cyc c₁ g j.out).map (κ ^ a j * ·))
      (((Sys.cyc c₂ g k.out).map (κ ^ b k * ·)).map (·⁻¹)))) = Ka * Kb⁻¹ * (Sys.cyc ψ g j.out).sum := fun j => by
    rw [finsum_eq_single _ j (fun k hk => hoff j k hk), hdg]
  rw [finsum_congr h1]
  exact (mul_finsum _ _).symm

end L9
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace L9
open Sys
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]
variable {g : Γ} {T : ℕ} {t : X → ℂˣ} {c₁ c₂ ψ : Coc Γ X}

theorem right_pt (hT : 0 < T) (hf : ∀ x : X, g ^ T • x = x) (ht : Tag g T c₁ c₂ t) (p0 : X × X)
    (P : MulAction.orbit Γ p0) {b : ℂ} (hb : b ∈ Sys.cyc ((c₁.prod c₂⁻¹).orb p0) g P) :
    b ^ T = t P.1.1 * (t P.1.2 : ℂ)⁻¹ := by
  rw [cyc_pow _ g P hT (Subtype.ext (Prod.ext (hf _) (hf _))) hb]
  show ((c₁.1 (g ^ T) P.1.1 * (c₂.1 (g ^ T) P.1.2)⁻¹ : ℂˣ) : ℂ) = _
  rw [ht.1, ht.2.1]; simp

theorem right_off [Finite X] (E : Eig) (hT : 0 < T) (hf : ∀ x : X, g ^ T • x = x) (ht : Tag g T c₁ c₂ t) (p0 : X × X)
    (hoff : ∀ Q : MulAction.orbit Γ p0, Q.1.1 ≠ Q.1.2) {κ : ℂ} (hκT : κ ^ T = 1)
    (a : Cy g (MulAction.orbit Γ p0) → ℕ) :
    TorsionElementSum T (∑ᶠ j : Cy g (MulAction.orbit Γ p0), (Sys.cyc ((c₁.prod c₂⁻¹).orb p0) g j.out).map (κ ^ a j * ·)) = 0 := by
  have hfin : Finite (Cy g (MulAction.orbit Γ p0)) := Quotient.finite _
  rw [AddMonoidHom.map_finsum (TorsionElementSum T) (Set.toFinite _)]
  refine finsum_eq_zero_of_forall_eq_zero fun j => ?_
  by_cases h : (t (j.out : MulAction.orbit Γ p0).1.1 : ℂ) = t (j.out : MulAction.orbit Γ p0).1.2
  · rw [Fh_eq_sum_of_pow_eq_one T _ ?_]
    · have hP : g • (j.out : MulAction.orbit Γ p0) ≠ j.out := by
        intro hP
        have hu : g • (j.out : MulAction.orbit Γ p0).1.1 = (j.out : MulAction.orbit Γ p0).1.1 :=
          congrArg (fun Q : MulAction.orbit Γ p0 => Q.1.1) hP
        obtain ⟨⟨k, hk⟩, e⟩ := ht.2.2 _ _ (Units.ext h)
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
        have h3 : g ^ m ∈ MulAction.stabilizer Γ (j.out : MulAction.orbit Γ p0).1.1 :=
          Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 hu) m
        exact hoff _ ((MulAction.mem_stabilizer_iff.1 h3).symm.trans e)
      rw [Multiset.sum_map_mul_left, Multiset.map_id', eig_nf E _ g _ hP, mul_zero]
    · intro b hb
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hb
      rw [mul_tag hκT, right_pt hT hf ht p0 _ hβ, h]
      exact mul_inv_cancel₀ (Units.ne_zero _)
  · refine Fh_eq_zero_of_pow_ne_one T _ fun b hb h1 => h ?_
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hb
    rw [mul_tag hκT, right_pt hT hf ht p0 _ hβ] at h1
    have h0 : (t (j.out : MulAction.orbit Γ p0).1.2 : ℂ) ≠ 0 := Units.ne_zero _
    field_simp at h1
    exact h1

theorem right_diag (hT : 0 < T) (hf : ∀ x : X, g ^ T • x = x) (ht : Tag g T c₁ c₂ t) (p0 : X × X) [Finite X]
    (hd : ∀ Q : MulAction.orbit Γ p0, Q.1.1 = Q.1.2) {κ : ℂ} (hκT : κ ^ T = 1)
    (a : Cy g (MulAction.orbit Γ p0) → ℕ) (b : ℂ)
    (hb : b ∈ ∑ᶠ j : Cy g (MulAction.orbit Γ p0), (Sys.cyc ((c₁.prod c₂⁻¹).orb p0) g j.out).map (κ ^ a j * ·)) :
    b ^ T = 1 := by
  have hfin : Finite (Cy g (MulAction.orbit Γ p0)) := Quotient.finite _
  obtain ⟨j, hj⟩ := mem_finsum' hb
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hj
  rw [mul_tag hκT, right_pt hT hf ht p0 _ hβ, hd]
  exact mul_inv_cancel₀ (Units.ne_zero _)

variable (S : Sys Γ)

theorem place [Finite X] (E : Eig) (hSh : S.Shape) (v : S.Pl) (hv : S.η (S.Fr v) ≠ 1) (hT : 0 < T)
    (hf : ∀ x : X, S.Fr v ^ T • x = x) (ht : Tag (S.Fr v) T c₁ c₂ t) (hκT : (S.η (S.Fr v) : ℂ) ^ T = 1)
    (hadm : S.Adm (c₁.prod c₂⁻¹)) (hreg : (c₁.prod c₂⁻¹).Reg S.A) (hg₁ : S.Good c₁ v) (hg₂ : S.Good c₂ v)
    (z : MulAction.orbitRel.Quotient Γ (X × X) → S.Y)
    (hz : ∀ o, S.Dn (z o) ((c₁.prod c₂⁻¹).orb o.out).ch) (od : MulAction.orbitRel.Quotient Γ (X × X))
    (hd : ∀ Q : MulAction.orbit Γ od.out, Q.1.1 = Q.1.2)
    (hoff : ∀ o, o ≠ od → ∀ Q : MulAction.orbit Γ o.out, Q.1.1 ≠ Q.1.2) (s₁ s₂ : Multiset ℂ)
    (hten : ∑ᶠ o, S.sat (z o) v = pr s₁ s₂) : TorsionElementSum T (pr s₁ s₂) = (S.sat (z od) v).sum := by
  have hfin : Finite (MulAction.orbitRel.Quotient Γ (X × X)) := Quotient.finite _
  have sh : ∀ o, ∃ a : Cy (S.Fr v) (MulAction.orbit Γ o.out) → ℕ, S.sat (z o) v =
      ∑ᶠ j, (Sys.cyc ((c₁.prod c₂⁻¹).orb o.out) (S.Fr v) j.out).map ((S.η (S.Fr v) : ℂ) ^ a j * ·) := fun o =>
    hSh _ _ (admissible_orb S _ hadm hreg) (z o) (hz o) v (good_orb S _ (good_prod S hg₁ (good_inv S hg₂))) hv
  rw [← hten, AddMonoidHom.map_finsum (TorsionElementSum T) (Set.toFinite _), finsum_eq_single _ od ?_]
  · obtain ⟨a, ha⟩ := sh od
    refine Fh_eq_sum_of_pow_eq_one T _ fun b hb => ?_
    rw [ha] at hb
    exact right_diag hT hf ht _ hd hκT a b hb
  · intro o ho
    obtain ⟨a, ha⟩ := sh o
    rw [ha]
    exact right_off E hT hf ht _ (hoff o ho) hκT a

theorem tag_of {χ φ : Coc Γ X} {N : Subgroup Γ} (p : ℕ) (hp : 0 < p) (hT : 0 < T) (hφ : φ.Kill N) (hgT : g ^ T ∈ N)
    (hf : ∀ x : X, g ^ T • x = x) (z : X → ℂˣ) (hv : ∀ x, χ.1 (g ^ MulAction.period g x) x = z x)
    (hz : ∀ x x' m m', 0 < m → m ≤ T * p → 0 < m' → m' ≤ T * p → z x ^ m = z x' ^ m' →
      x' ∈ MulAction.orbit (Subgroup.zpowers g) x) :
    ∃ t, Tag g T ((φ * χ) ^ p) (χ ^ p) t := by
  have hm : ∀ x, ∃ m, 0 < m ∧ m ≤ T * p ∧ χ.1 (g ^ T) x ^ p = z x ^ m := fun x => by
    obtain ⟨k, hk⟩ := period_dvd g x (hf x)
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => by simp [e] at hk; omega
    have hkT : k ≤ T := Nat.le_of_dvd hT ⟨_, by rw [hk, mul_comm]⟩
    refine ⟨k * p, Nat.mul_pos hk0 hp, Nat.mul_le_mul_right p hkT, ?_⟩
    nth_rw 1 [hk]
    rw [pow_mul g, cocycle_pow_of_fixed χ _ x (MulAction.pow_period_smul g x) k, hv, pow_mul]
  refine ⟨fun x => χ.1 (g ^ T) x ^ p, fun x => ?_, fun x => rfl, fun x x' h => ?_⟩
  · simp [(hφ _ hgT x).2]
  · obtain ⟨m, h0, h1, e⟩ := hm x
    obtain ⟨m', h0', h1', e'⟩ := hm x'
    exact hz x x' m m' h0 h1 h0' h1' (by rw [← e, ← e']; exact h)

theorem mark (hA : S.Ax) {φ : Coc Γ X} (hadm : S.Adm φ) (htr : Trs X (⊤ : Subgroup Γ)) (w w₀ : S.Pl)
    (hw : S.In w ≤ S.A) (hw₀ : S.In w₀ ≤ S.A) (hne : S.Ne w w₀) :
    ∃ (χ₀ : Coc Γ X) (T : ℕ) (I : Γ → Γ) (x₁ : X) (τ : ℂˣ), S.Adm χ₀ ∧ S.Good χ₀ w ∧ S.Good χ₀ w₀ ∧ 0 < T ∧
      S.p * S.A.index ∣ T ∧ (∀ (g : Γ) (x : X), g ^ T • x = x) ∧ (∀ b, I b ∈ S.A) ∧ τ ≠ 1 ∧ τ ^ 2 ≠ 1 ∧
      IsMarkedAt I x₁ τ ((φ * χ₀) ^ S.p) ∧ IsMarkedAt I x₁ τ (χ₀ ^ S.p) ∧
      ∀ v, (v = w ∨ v = w₀) → ∃ t, Tag (S.Fr v) T ((φ * χ₀) ^ S.p) (χ₀ ^ S.p) t := by
  obtain ⟨hfin, hfix, N, hN, hk⟩ := hadm
  have base := hA.base
  have hp := base.1
  have hAL := base.2.2.2.2.1
  have hN' : N ⊓ S.A ∈ S.Lv := (base.2.2.2.2.2.1 N hN).2.2 _ hAL
  obtain ⟨hnorm, hfi, -⟩ := base.2.2.2.2.2.1 _ hN'
  set N' := N ⊓ S.A with hN'def
  have hi0 : 0 < N'.index := Nat.pos_of_ne_zero hfi.index_ne_zero
  set T := S.p * N'.index with hTdef
  have hT : 0 < T := Nat.mul_pos hp.pos hi0
  have hgT : ∀ g : Γ, g ^ T ∈ N' := fun g => by
    rw [hTdef, mul_comm, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.pow_index_mem N' g) _
  have hf : ∀ (g : Γ) (x : X), g ^ T • x = x := fun g x => hfix _ (hgT g).2 x
  obtain ⟨z, z1, z2, z3⟩ := exZ (X := X) (S.Fr w) (T * S.p)
  obtain ⟨z₀, y1, y2, y3⟩ := exZ (X := X) (S.Fr w₀) (T * S.p)
  obtain ⟨l, hlp, hl⟩ := Nat.exists_infinite_primes (2 * S.p + 1)
  obtain ⟨χ, hadm, hg, hg₀, hv, hv₀, i, hi, x₁, hord, hrest⟩ := hA.mark X hfin hfix htr N' hN' w w₀ z z₀ l hw hw₀
    (Or.inl hne) (fun x => ⟨z1 x, z2 x⟩) (fun x => ⟨y1 x, y2 x⟩) hl.pos
  have hpos : 0 < S.p := hp.pos
  have hpw : ∀ n, 0 < n → n ≤ 2 * S.p → χ.1 i x₁ ^ n ≠ 1 := fun n h0 h1 e => by
    have := Nat.le_of_dvd h0 (hord ▸ orderOf_dvd_of_pow_eq_one e)
    omega
  have hiN : ∀ b : Γ, b⁻¹ * i * b ∈ N' := fun b => by
    have := hnorm.conj_mem i hi.1 b⁻¹
    simpa using this
  have hmk : ∀ b y, χ.1 (b⁻¹ * i * b) y ^ S.p = if b • y = x₁ then χ.1 i x₁ ^ S.p else 1 := fun b y => by
    rw [cocycle_conj_of_fixed χ i b y (hfix i hi.2 _)]
    split_ifs with h
    · rw [h]
    · rw [hrest _ h, one_pow]
  refine ⟨χ, S.p * N'.index, fun b => b⁻¹ * i * b, x₁, χ.1 i x₁ ^ S.p, hadm, hg, hg₀, hT, ?_, hf, fun b => (hiN b).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_dvd_mul_left _ (Subgroup.index_dvd_of_le inf_le_right)
  · exact hpw _ hpos (by omega)
  · rw [← pow_mul]; exact hpw _ (Nat.mul_pos hpos two_pos) (by omega)
  · intro b y
    have h1 : φ.1 (b⁻¹ * i * b) y = 1 := (hk _ (hiN b).1 y).2
    simp only [Coc.pow_ap, Coc.mul_ap, h1, one_mul]
    exact hmk b y
  · intro b y
    exact hmk b y
  · rintro v (rfl | rfl)
    · exact tag_of (N := N) _ hpos hT hk (hgT _).1 (hf _) z hv z3
    · exact tag_of (N := N) _ hpos hT hk (hgT _).1 (hf _) z₀ hv₀ y3

end L9
end SolubleTowers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace L9
open Sys
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] (S : Sys Γ)

theorem eta_p (hb : S.Base) (g : Γ) : S.η g ^ S.p = 1 := by
  have := DFunLike.congr_fun hb.2.1 g
  simpa using this

theorem eta_T (hb : S.Base) {T : ℕ} (hd : S.p * S.A.index ∣ T) (g : Γ) : (S.η g : ℂ) ^ T = 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_assoc, pow_mul]
  have : (S.η g : ℂ) ^ S.p = 1 := by
    have := congrArg (Units.val) (eta_p S hb g)
    simpa using this
  rw [this, one_pow]

theorem pow_tr (hb : S.Base) {g₀ : Γ} (g : Γ) (h : S.η g₀ ≠ 1) {a b : ℕ}
    (e : (S.η g₀ : ℂ) ^ a = (S.η g₀ : ℂ) ^ b) : (S.η g : ℂ) ^ a = (S.η g : ℂ) ^ b := by
  have hp := hb.1
  have := Fact.mk hp
  have e1 : S.η g₀ ^ a = S.η g₀ ^ b := Units.ext (by simpa using e)
  have ho : orderOf (S.η g₀) = S.p := orderOf_eq_prime (eta_p S hb g₀) h
  rw [pow_eq_pow_iff_modEq, ho] at e1
  have e2 : S.η g ^ a = S.η g ^ b := by
    rw [pow_eq_pow_iff_modEq]
    exact e1.of_dvd (orderOf_dvd_of_pow_eq_one (eta_p S hb g))
  have := congrArg Units.val e2
  simpa using this

theorem exponent_const_on_fixed_points [Finite X] (E : Eig) (hA : S.Ax) (hSh : S.Shape) (hP : S.Pth) {φ : Coc Γ X} (w w₀ : S.Pl)
    (hne : S.Ne w w₀) (hadm : S.Adm φ) (hok : S.Ok (φ ^ S.p)) (hg : S.Good φ w) (hg₀ : S.Good φ w₀)
    (hη : S.η (S.Fr w) ≠ 1) (hη₀ : S.η (S.Fr w₀) ≠ 1) {T : ℕ} (hT : 0 < T) (hd : S.p * S.A.index ∣ T)
    (hf : ∀ (g : Γ) (x : X), g ^ T • x = x)
    (ht : ∀ v, (v = w ∨ v = w₀) → ∃ t : X → ℂˣ, (∀ x, (φ ^ S.p).1 (S.Fr v ^ T) x = t x) ∧
      ∀ x x', t x = t x' → x' ∈ MulAction.orbit (Subgroup.zpowers (S.Fr v)) x)
    (y : S.Y) (hy : S.Dn y (φ ^ S.p).ch) (x₀ : X) (hx₀ : S.Fr w₀ • x₀ = x₀) :
    ∃ A : ℕ, ∀ v, (v = w ∨ v = w₀) → ∃ a : Cy (S.Fr v) X → ℕ,
      S.sat y v = (∑ᶠ j, (Sys.cyc (φ ^ S.p) (S.Fr v) j.out).map ((S.η (S.Fr v) : ℂ) ^ a j * ·)) ∧
      ∀ x, S.Fr v • x = x → (S.η (S.Fr v) : ℂ) ^ a (qc (S.Fr v) x) = (S.η (S.Fr v) : ℂ) ^ A := by
  have hb := hA.base
  obtain ⟨a₀, ha₀⟩ := hSh X (φ ^ S.p) hok y hy w₀ (good_pow S hg₀ _) hη₀
  obtain ⟨t₀, t₀1, t₀2⟩ := ht w₀ (Or.inr rfl)
  refine ⟨a₀ (qc _ x₀), fun v hv => ?_⟩
  have gv : S.Good φ v := by rcases hv with rfl | rfl <;> assumption
  have ηv : S.η (S.Fr v) ≠ 1 := by rcases hv with rfl | rfl <;> assumption
  have nv : S.Ne v w₀ ∨ v = w₀ := by
    rcases hv with rfl | rfl
    · exact Or.inl hne
    · exact Or.inr rfl
  obtain ⟨a, ha⟩ := hSh X (φ ^ S.p) hok y hy v (good_pow S gv _) ηv
  obtain ⟨t, t1, t2⟩ := ht v hv
  refine ⟨a, ha, fun x hx => ?_⟩
  have two : S.Two (φ ^ S.p) v w₀ x x₀ := ⟨good_pow S gv _, good_pow S hg₀ _, ηv, hη₀, hx, hx₀,
    iso_of S hT (hf _) hd t1 t2 x, iso_of S hT (hf _) hd t₀1 t₀2 x₀⟩
  obtain ⟨b, hb1, hb2⟩ := hP X φ v w₀ x x₀ hadm hok gv hg₀ nv two y hy
  rw [ha] at hb1
  rw [ha₀] at hb2
  have e1 := expo E hT (hf _) t1 t2 (eta_T S hb hd _) a x hx b hb1
  have e2 := expo E hT (hf _) t₀1 t₀2 (eta_T S hb hd _) a₀ x₀ hx₀ b hb2
  rw [e1]
  exact (pow_tr S hb _ hη₀ e2).symm

theorem satake_cycle_exponent_comparison [Finite X] (E : Eig) (hSh : S.Shape) (hb : S.Base) {c₁ c₂ ψ : Coc Γ X} {T : ℕ} {t : X → ℂˣ} (v : S.Pl)
    (hv : S.η (S.Fr v) ≠ 1) (hT : 0 < T) (hd : S.p * S.A.index ∣ T) (hf : ∀ x : X, S.Fr v ^ T • x = x)
    (ht : Tag (S.Fr v) T c₁ c₂ t) (hc : c₁ = ψ * c₂)
    (hadm : S.Adm (c₁.prod c₂⁻¹)) (hreg : (c₁.prod c₂⁻¹).Reg S.A) (hg₁ : S.Good c₁ v) (hg₂ : S.Good c₂ v)
    (z : MulAction.orbitRel.Quotient Γ (X × X) → S.Y)
    (hz : ∀ o, S.Dn (z o) ((c₁.prod c₂⁻¹).orb o.out).ch) (od : MulAction.orbitRel.Quotient Γ (X × X))
    (hdg : ∀ Q : MulAction.orbit Γ od.out, Q.1.1 = Q.1.2)
    (hoff : ∀ o, o ≠ od → ∀ Q : MulAction.orbit Γ o.out, Q.1.1 ≠ Q.1.2) (y y₁ y₂ y₂' : S.Y) (A₁ A₂ e : ℕ)
    (a b : Cy (S.Fr v) X → ℕ)
    (sa : S.sat y₁ v = ∑ᶠ j, (Sys.cyc c₁ (S.Fr v) j.out).map ((S.η (S.Fr v) : ℂ) ^ a j * ·))
    (sb : S.sat y₂ v = ∑ᶠ j, (Sys.cyc c₂ (S.Fr v) j.out).map ((S.η (S.Fr v) : ℂ) ^ b j * ·))
    (fa : ∀ x, S.Fr v • x = x → (S.η (S.Fr v) : ℂ) ^ a (qc (S.Fr v) x) = (S.η (S.Fr v) : ℂ) ^ A₁)
    (fb : ∀ x, S.Fr v • x = x → (S.η (S.Fr v) : ℂ) ^ b (qc (S.Fr v) x) = (S.η (S.Fr v) : ℂ) ^ A₂)
    (hinv : S.sat y₂' v = (S.sat y₂ v).map (·⁻¹))
    (hten : ∑ᶠ o, S.sat (z o) v = (S.sat y₁ v).bind fun a => (S.sat y₂' v).map (a * ·))
    (he : S.sat (z od) v = (S.sat y v).map ((S.η (S.Fr v) : ℂ) ^ e * ·)) :
    (S.sat y v).sum = (S.η (S.Fr v) : ℂ) ^ (A₁ + (S.p - 1) * A₂ + (S.p - 1) * e) * ψ.ch (S.Fr v) := by
  have hκT := eta_T S hb hd (S.Fr v)
  have hκ0 : (S.η (S.Fr v) : ℂ) ≠ 0 := Units.ne_zero _
  have L := left_eq E hT hf ht hc hκ0 hκT a b fa fb
  rw [← sa, ← sb, ← hinv] at L
  have R := place S E hSh v hv hT hf ht hκT hadm hreg hg₁ hg₂ z hz od hdg hoff (S.sat y₁ v) (S.sat y₂' v) hten
  rw [he, Multiset.sum_map_mul_left, Multiset.map_id'] at R
  rw [L] at R
  have hp1 : (S.η (S.Fr v) : ℂ) ^ (S.p - 1) = (S.η (S.Fr v) : ℂ)⁻¹ := by
    have h1 : (S.η (S.Fr v) : ℂ) ^ S.p = 1 := by
      have := congrArg Units.val (eta_p S hb (S.Fr v))
      simpa using this
    have h2 : (S.η (S.Fr v) : ℂ) ^ (S.p - 1) * (S.η (S.Fr v) : ℂ) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hb.1.pos, h1]
    exact eq_inv_of_mul_eq_one_left h2
  rw [pow_add, pow_add, pow_mul, pow_mul, hp1]
  have hke : (S.η (S.Fr v) : ℂ) ^ e ≠ 0 := pow_ne_zero _ hκ0
  calc (S.sat y v).sum = ((S.η (S.Fr v) : ℂ) ^ e)⁻¹ * ((S.η (S.Fr v) : ℂ) ^ e * (S.sat y v).sum) := by
        rw [inv_mul_cancel_left₀ hke]
    _ = _ := by rw [← R, inv_pow, inv_pow]; ring

theorem cocycleChar_diagonal_orbit [Finite X] (E : Eig) {c₁ c₂ ψ : Coc Γ X} (hc : c₁ = ψ * c₂) (htr : Trs X (⊤ : Subgroup Γ)) (p0 : X × X)
    (hT : Trs (MulAction.orbit Γ p0) (⊤ : Subgroup Γ)) (hdg : p0.1 = p0.2) : ((c₁.prod c₂⁻¹).orb p0).ch = ψ.ch := by
  funext g
  refine ((E.2 Γ (MulAction.orbit Γ p0) ((c₁.prod c₂⁻¹).orb p0) g).2.2.2.2.2.1 X ψ).2
    ⟨p0, MulAction.mem_orbit_self _⟩ p0.1 hT htr ?_ ?_
  · ext h
    simp only [MulAction.mem_stabilizer_iff]
    constructor
    · intro h1
      exact congrArg (fun Q : MulAction.orbit Γ p0 => Q.1.1) h1
    · intro h1
      exact Subtype.ext (Prod.ext h1 (by show h • p0.2 = p0.2; rw [← hdg]; exact h1))
  · intro h _
    show c₁.1 h p0.1 * (c₂.1 h p0.2)⁻¹ = ψ.1 h p0.1
    rw [← hdg, hc]; simp

end L9

theorem tr2 (E : Eig) {Γ : Type} [Group Γ] (S : Sys Γ) (hA : S.Ax) (hSh : S.Shape) (hP : S.Pth) : S.TwoPlaceComparison := by
  open L9 in
  intro X _ φ w w₀ y hadm hok hg hg₀ hne hη hη₀ ⟨x₀, hx₀⟩ hy
  have hfin : Finite X := hadm.1
  have base := hA.base
  have htr := hok.2.1
  obtain ⟨χ, T, I, x₁, τ, hχ, gχ, gχ₀, hT, hd, hf, hI, hτ, hτ2, m1, m2, htag⟩ :=
    mark S hA hadm htr w w₀ hg.1 hg₀.1 hne
  have hc : (φ * χ) ^ S.p = φ ^ S.p * χ ^ S.p := mul_pow _ _ _
  have a₁ := adm_mul S base hadm hχ
  have ok1 : S.Ok ((φ * χ) ^ S.p) := ⟨adm_pow S a₁ _, htr, cocycle_Reg_of_Mrk S hI hτ htr m1⟩
  have ok2 : S.Ok (χ ^ S.p) := ⟨adm_pow S hχ _, htr, cocycle_Reg_of_Mrk S hI hτ htr m2⟩
  have hinvPowValid : S.Ok (χ ^ S.p)⁻¹ := ⟨adm_inv S ok2.1, htr, fun x y h => ok2.2.2 x y fun a ha =>
    inv_injective (h a ha)⟩
  have hreg := reg_prod S hI hτ hτ2 htr m1 m2 hok.2.2 hc
  have Cadm := adm_prod S base ok1.1 hinvPowValid.1
  obtain ⟨y₁, d₁⟩ := hA.ex X _ ok1
  obtain ⟨y₂, d₂⟩ := hA.ex X _ ok2
  obtain ⟨y₂', d₂', hinv⟩ := hA.inv X _ ok2 y₂ d₂
  obtain ⟨z, hz, hten⟩ := hA.ten X _ ok1 X _ hinvPowValid hreg y₁ y₂' d₁ d₂'
  let od : MulAction.orbitRel.Quotient Γ (X × X) := Quotient.mk'' (x₀, x₀)
  have hod : (Quotient.out od : X × X) ∈ MulAction.orbit Γ (x₀, x₀) :=
    MulAction.orbitRel_apply.1 (Quotient.exact' (Quotient.out_eq' od))
  have hdg : ∀ Q : MulAction.orbit Γ (Quotient.out od : X × X), Q.1.1 = Q.1.2 := by
    rintro ⟨Q, h, rfl⟩
    obtain ⟨h', e'⟩ := hod
    simp only [← e']
    rfl
  have hoff : ∀ o, o ≠ od → ∀ Q : MulAction.orbit Γ (Quotient.out o : X × X), Q.1.1 ≠ Q.1.2 := by
    rintro o ho ⟨Q, h, rfl⟩ e
    obtain ⟨b, -, hb⟩ := htr.2 (h • (Quotient.out o : X × X)).1 x₀
    refine ho ?_
    have m : ((x₀, x₀) : X × X) ∈ MulAction.orbit Γ (Quotient.out o : X × X) := by
      refine ⟨b * h, ?_⟩
      show (b * h) • (Quotient.out o : X × X) = (x₀, x₀)
      rw [mul_smul]
      refine Prod.ext hb ?_
      show b • (h • (Quotient.out o : X × X)).2 = x₀
      rw [← show (h • (Quotient.out o : X × X)).1 = (h • (Quotient.out o : X × X)).2 from e]
      exact hb
    have e2 : od = Quotient.mk'' (Quotient.out o : X × X) :=
      Quotient.sound' (s₁ := MulAction.orbitRel Γ (X × X)) (MulAction.orbitRel_apply.2 m)
    exact (e2.trans (Quotient.out_eq' o)).symm
  have hch := cocycleChar_diagonal_orbit E hc htr (Quotient.out od : X × X) (admissible_orb S _ Cadm hreg).2.1
    (hdg ⟨_, MulAction.mem_orbit_self _⟩)
  have hdy : S.Dn (z od) (φ ^ S.p).ch := by
    have := hz od
    rwa [hch] at this
  obtain ⟨e, he⟩ := hA.uq X _ hok y (z od) hy hdy
  obtain ⟨A₁, hA₁⟩ := exponent_const_on_fixed_points S E hA hSh hP w w₀ hne a₁ ok1 (good_mul S hg gχ) (good_mul S hg₀ gχ₀) hη hη₀ hT hd hf
    (fun v hv => by
      obtain ⟨t, ht⟩ := htag v hv
      exact ⟨t, ht.1, ht.2.2⟩) y₁ d₁ x₀ hx₀
  obtain ⟨A₂, hA₂⟩ := exponent_const_on_fixed_points S E hA hSh hP w w₀ hne hχ ok2 gχ gχ₀ hη hη₀ hT hd hf
    (fun v hv => by
      obtain ⟨t, ht⟩ := htag v hv
      exact ⟨t, ht.2.1, ht.2.2⟩) y₂ d₂ x₀ hx₀
  have key : ∀ v, (v = w ∨ v = w₀) → (S.sat y v).sum =
      (S.η (S.Fr v) : ℂ) ^ (A₁ + (S.p - 1) * A₂ + (S.p - 1) * e) * (φ ^ S.p).ch (S.Fr v) := by
    intro v hv
    have gφ : S.Good φ v := by rcases hv with rfl | rfl <;> assumption
    have gc : S.Good χ v := by rcases hv with rfl | rfl <;> assumption
    have ηv : S.η (S.Fr v) ≠ 1 := by rcases hv with rfl | rfl <;> assumption
    have g₁ := good_pow S (good_mul S gφ gc) S.p
    have g₂ := good_pow S gc S.p
    obtain ⟨t, ht⟩ := htag v hv
    obtain ⟨a, sa, fa⟩ := hA₁ v hv
    obtain ⟨b, sb, fb⟩ := hA₂ v hv
    exact satake_cycle_exponent_comparison S E hSh base v ηv hT hd (hf _) ht hc Cadm hreg g₁ g₂ z hz od hdg hoff y y₁ y₂ y₂' A₁ A₂ e a b sa sb fa fb
      (hinv v g₂) (hten v g₁ (good_inv S g₂)) (he v (good_pow S gφ _))
  exact ⟨_, key w (Or.inl rfl), key w₀ (Or.inr rfl)⟩

theorem l9 (E : Eig) : L9 := fun _ _ S hA hSh hP => tr2 E S hA hSh hP

end SolubleTowers
end
end
