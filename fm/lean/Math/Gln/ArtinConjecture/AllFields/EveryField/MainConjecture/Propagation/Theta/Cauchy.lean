import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Defs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

omit [Algebra ℤ_[p] R] [Algebra ℤ_[p] A]

scoped instance (priority := 50) algebra_laurent : Algebra R (LaurentRing₃ R) := (HahnSeries.C (Γ := ℤ) (R := R)).toAlgebra

theorem eventually_atBot_lau_coeff_eq_zero (f : LaurentRing₃ R) : ∀ᶠ k in atBot, ∀ i < k, LaurentRing₃.coeff i f = 0 :=
  (eventually_le_atBot (HahnSeries.order f)).mono fun _ l _ lt => HahnSeries.coeff_eq_zero_of_lt_order (lt.trans_le l)

theorem laurent_coeff_mul_eq_zero_of_lt_add {f g : LaurentRing₃ R} {k l : ℤ} (a : ∀ i < k, LaurentRing₃.coeff i f = 0) (b : ∀ i < l, LaurentRing₃.coeff i g = 0) : ∀ i < k + l, LaurentRing₃.coeff i (f * g) = 0 := fun i lt =>
  HahnSeries.coeff_mul.trans (Finset.sum_eq_zero fun x m => by
    have := (Finset.mem_addAntidiagonal.1 m).2.2
    by_cases h : x.1 < k; exacts [mul_eq_zero_of_left (a _ h) _, mul_eq_zero_of_right _ (b _ (by omega))])

theorem fg_low {M : Submodule (PowerSeries (Witt p)) (LaurentRing₃ A)} (h : M.FG) : ∀ᶠ k in atBot, ∀ f ∈ M, ∀ i < k, LaurentRing₃.coeff i f = 0 := by
  obtain ⟨s, rfl⟩ := h
  filter_upwards [s.eventually_all.2 fun f _ => eventually_atBot_lau_coeff_eq_zero f] with k h f m
  induction m using Submodule.span_induction with
  | mem f m => exact h f m
  | zero => simp
  | add _ _ _ _ a b => simp +contextual [a, b]
  | smul r f _ a =>
    rw [Algebra.smul_def, ← zero_add k]
    exact laurent_coeff_mul_eq_zero_of_lt_add (fun i l => (PowerSeries.coeff_coe (r.map (algebraMap _ A)) i).trans (if_pos l)) a

variable (R) in
def cfL (g : T.LevelClassGroup ⧸ U.toSubgroup) (k : ℤ) : FiniteClassGroupRing R U →ₗ[R] R :=
  ⟨⟨(cf · g k), by simp [cf]⟩, fun r m => HahnSeries.coeff_single_zero_mul (r := r) (x := m.coeff g) (a := k)⟩

theorem finiteClassGroupRing_ext_coeff {x y : FiniteClassGroupRing R U} (h : ∀ g k, cfL R g k x = cfL R g k y) : x = y := by ext g; exact HahnSeries.ext (funext (h g))

def Low (k : ℤ) (x : FiniteClassGroupRing R U) : Prop := ∀ g, ∀ i < k, cfL R g i x = 0

theorem ev_low (x : FiniteClassGroupRing R U) : ∀ᶠ k in atBot, Low k x := eventually_all.2 fun g => eventually_atBot_lau_coeff_eq_zero (x.coeff g)

theorem Low.mul {k l} {x y : FiniteClassGroupRing R U} (a : Low k x) (b : Low l y) : Low (k + l) (x * y) := fun g i lt => by
  show LaurentRing₃.coeff i ((x * y).coeff g) = 0
  rw [MonoidAlgebra.coeff_mul_apply_left, map_finsuppSum]
  exact Finset.sum_eq_zero fun _ _ => laurent_coeff_mul_eq_zero_of_lt_add (a _) (b _) i lt

theorem exists_enum {J : Type} [Inhabited J] (s : Finset J) : ∃ (m : ℕ) (e : ℕ → J), ∀ f : J → R, ∑ j ∈ s, f j = ∑ j ∈ .range m, f (e j) :=
  ⟨s.toList.length, (s.toList[·]!), fun f => by rw [Finset.sum_range, ← Finset.sum_map_toList, ← Fin.sum_univ_fun_getElem]; exact Finset.sum_congr rfl fun i _ => congrArg f (getElem!_pos ..).symm⟩

theorem cauchy (k : ℤ) (u : FiniteClassGroupRing R U) {ℓ : FiniteClassGroupRing R U →ₗ[R] R} {N} (h : ∀ x, Low N x → ℓ x = 0) : ∃ (t : FiniteClassGroupRing R U →+ FiniteClassGroupRing R U) (m : ℕ) (r : ℕ → R) (a b : ℕ → (T.LevelClassGroup ⧸ U.toSubgroup) × ℤ),
    (∀ x, Low k x → t x = 0) ∧ ∀ x y, ℓ (u * ((x - t x) * (y - t y))) = ∑ j ∈ .range m, r j * cfL R (a j).1 (a j).2 x * cfL R (b j).1 (b j).2 y := by
  let := Fintype.ofFinite (T.LevelClassGroup ⧸ U.toSubgroup)
  obtain ⟨β, hβ⟩ : ∃ β : (T.LevelClassGroup ⧸ U.toSubgroup) × ℤ → FiniteClassGroupRing R U, ∀ a g i, cfL R g i (β a) = if (g, i) = a then 1 else 0 := by
    obtain ⟨s, e⟩ : ∃ s : ℤ → LaurentRing₃ R, ∀ i j, LaurentRing₃.coeff i (s j) = if i = j then 1 else 0 := ⟨fun j => HahnSeries.single j (1 : R), fun _ _ => HahnSeries.coeff_single.trans (by congr)⟩
    exact ⟨fun a => .single a.1 (s a.2), fun a g i => by show cf _ g i = _; by_cases k : g = a.1 <;> simp [cf, Prod.ext_iff, k, e]⟩
  obtain ⟨mid, eq⟩ : ∃ mid : ℤ → ℤ → FiniteClassGroupRing R U → FiniteClassGroupRing R U, ∀ k l x, mid k l x = ∑ a ∈ .univ ×ˢ .Ico k l, cfL R a.1 a.2 x • β a := ⟨_, fun _ _ _ => rfl⟩
  have co (k l x g i) : cfL R g i (mid k l x) = if k ≤ i ∧ i < l then cfL R g i x else 0 := by simp [eq, hβ]
  have this (x : FiniteClassGroupRing R U) : ∃ y, ∀ g i, cfL R g i y = if i < k then cfL R g i x else 0 := (ev_low x).exists.elim fun l z =>
    ⟨mid l k x, fun g i => by obtain a | a := lt_or_ge i l <;> simp [co, a, z g i]⟩
  choose t ht using this
  obtain ⟨l, hu⟩ := (ev_low u).exists
  let I := Finset.univ (α := T.LevelClassGroup ⧸ U.toSubgroup) ×ˢ Finset.Ico k (N - l - k)
  obtain ⟨m, e, sum⟩ := exists_enum (R := R) (I ×ˢ I)
  refine ⟨.mk' t fun x y => finiteClassGroupRing_ext_coeff fun g i => by simp only [map_add, ht, ite_add_zero], m, fun j => ℓ (u * (β (e j).1 * β (e j).2)), (e · |>.1), (e · |>.2),
    fun x z => finiteClassGroupRing_ext_coeff fun g i => by simpa [ht] using z g i, fun x y => .trans ?_ (sum fun a => ℓ (u * (β a.1 * β a.2)) * cfL R a.1.1 a.1.2 x * cfL R a.2.1 a.2.2 y)⟩
  have cut (x) {y} (z : Low k y) : ℓ (u * ((x - t x) * y)) = ℓ (u * (y * mid k (N - l - k) x)) := by
    rw [mul_comm y, ← sub_eq_zero, ← map_sub, ← mul_sub, ← sub_mul]
    refine h _ fun g i lt => hu.mul (Low.mul (k := N - l - k) (fun g i lt => ?_) z) g i (by omega)
    rw [map_sub, map_sub, ht, co]; split_ifs <;> first | omega | ring
  rw [AddMonoidHom.mk'_apply, cut x fun g i l => by simp [ht, l], cut y fun g i l => by simp [co, l.not_ge], eq, eq, Finset.sum_mul_sum, Finset.sum_product I I]
  simp only [Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [smul_mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul]; ring

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
