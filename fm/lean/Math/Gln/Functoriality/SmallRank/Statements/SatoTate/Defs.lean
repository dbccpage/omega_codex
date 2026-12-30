import Mathlib
section
open Filter MeasureTheory Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
abbrev W (n : ℕ) := Fin n → ℤ
abbrev IntLaurentPolynomialRing (n : ℕ) := AddMonoidAlgebra ℤ (W n)
section
variable {n : ℕ}
def laurentMonomial₃ (w : W n) : IntLaurentPolynomialRing n := AddMonoidAlgebra.single w 1
def er (r : Fin n) : W n := Pi.single r 1
def e1 (n : ℕ) : IntLaurentPolynomialRing n := ∑ r, laurentMonomial₃ (er r)
def HasNonnegCoeffs (f : IntLaurentPolynomialRing n) : Prop := ∀ w, 0 ≤ f.coeff w
def pw (s : Perm (Fin n)) : W n →+ W n := ⟨⟨fun w => w ∘ s.symm, rfl⟩, fun _ _ => rfl⟩
def act (s : Perm (Fin n)) : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (pw s)
def bar : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom : W n →+ W n)
def Lead (f : IntLaurentPolynomialRing n) (M : W n) : Prop := f.coeff M = 1 ∧ ∀ w, f.coeff w ≠ 0 → toLex w ≤ toLex M
def mass (f : IntLaurentPolynomialRing n) : ℤ := f.coeff.sum fun _ c => c
def weightMultiset₂ (f : IntLaurentPolynomialRing n) : Multiset (W n) := f.coeff.sum fun w c => c.toNat • ({w} : Multiset (W n))
def evC (x : Fin n → ℂˣ) : IntLaurentPolynomialRing n →+* ℂ := (AddMonoidAlgebra.lift ℤ ℂ (W n)
  { toFun := fun w => ((∏ i, x i ^ (Multiplicative.toAdd w i) : ℂˣ) : ℂ)
    map_one' := by simp
    map_mul' := fun a b => by simp [zpow_add, Finset.prod_mul_distrib] }).toRingHom
end
abbrev T (n : ℕ) := UnitAddTorus (Fin n)
def dz (n : ℕ) : Measure (T n) := Measure.pi fun _ => AddCircle.haarAddCircle
def ev {n : ℕ} (t : T n) : IntLaurentPolynomialRing n →+* ℂ := (AddMonoidAlgebra.lift ℤ ℂ (W n)
  { toFun := fun w => UnitAddTorus.mFourier (Multiplicative.toAdd w) t
    map_one' := by simp [UnitAddTorus.mFourier_zero]
    map_mul' := fun a b => by simp [UnitAddTorus.mFourier_add] }).toRingHom
def fc {n : ℕ} (f : T n → ℂ) (β : W n) : ℂ := ∫ t, f t * ev t (laurentMonomial₃ (-β)) ∂dz n
def Del (n : ℕ) : IntLaurentPolynomialRing n := ∏ p ∈ (Finset.univ : Finset (Fin n)).offDiag, (laurentMonomial₃ (er p.1) - laurentMonomial₃ (er p.2))
def deep : (n : ℕ) → Filter (W n)
  | 0 => ⊤
  | n + 1 => (deep n).bind fun M => atTop.map fun j : ℤ => (Fin.cons j M : W (n + 1))

structure Based (R B : Type) [CommRing R] where
  b : Module.Basis B ℤ R
  o : B
  bo : b o = 1
  pos : ∀ a c e, 0 ≤ b.repr (b a * b c) e
section
variable {R B : Type} [CommRing R] {n : ℕ}
def Based.Sheet (𝓑 : Based R B) (π π' : R) (φ : R →+* IntLaurentPolynomialRing n) : Prop :=
  (∀ a, HasNonnegCoeffs (φ (𝓑.b a)) ∧ φ (𝓑.b a) ≠ 0) ∧ φ π = e1 n ∧ φ π' = bar (e1 n)
def Based.IsLatticeLabelling (𝓑 : Based R B) (π : R) (φ : R →+* IntLaurentPolynomialRing n) (v : W n → B) : Prop :=
  ∀ᶠ M in deep n, Lead (φ (𝓑.b (v M))) M ∧ π * 𝓑.b (v M) = ∑ r, 𝓑.b (v (M + er r))
end
def LatticeTheorem : Prop := ∀ (n : ℕ) (R B : Type) [CommRing R] (𝓑 : Based R B) (π π' : R) (φ : R →+* IntLaurentPolynomialRing n),
  (∀ c, 0 ≤ 𝓑.b.repr π c) → (∀ c, 0 ≤ 𝓑.b.repr π' c) →
  (∀ a c, 𝓑.b.repr (π * 𝓑.b a) c = 𝓑.b.repr (π' * 𝓑.b c) a) → 𝓑.Sheet π π' φ →
  ∀ i : Fin n, ∃ s : Perm (Fin n), (s i).val = 0 ∧ ∃ v, 𝓑.IsLatticeLabelling π ((act s).comp φ) v
def UnitDiscRootsMonomialPower : Prop := ∀ (n : ℕ) (P : Polynomial (IntLaurentPolynomialRing n)), P.Monic → (∀ (t : T n) (η : ℂ), P.eval₂ (ev t) η = 0 → ‖η‖ ≤ 1) →
  ∀ (K : Type) [Field K] (ι : IntLaurentPolynomialRing n →+* K), Function.Injective ι → ∀ ξ : K, ξ ≠ 0 → P.eval₂ ι ξ = 0 →
    ∃ (m : ℕ) (w : W n), 0 < m ∧ ξ ^ m = ι (laurentMonomial₃ w)
structure Dat (R B : Type) [CommRing R] extends Based R B where
  d : B → B
  θ : R →+* R
  θb : ∀ a, θ (b a) = b (d a)
  dd : ∀ a, d (d a) = a
  tr : ∀ a c, b.repr (b a * b c) o = if c = d a then 1 else 0
  π : R
  πp : ∀ c, 0 ≤ b.repr π c
  gen : ∀ a, ∃ i j : ℕ, 0 < b.repr (π ^ i * θ π ^ j) a
section
variable {R B : Type} [CommRing R]
def Dat.ip (D : Dat R B) (x y : R) : ℤ := D.b.repr (x * D.θ y) D.o
def Dat.Sh (D : Dat R B) {n : ℕ} (φ : R →+* IntLaurentPolynomialRing n) : Prop := D.toBased.Sheet D.π (D.θ D.π) φ
structure Gal (D : Dat R B) (n : ℕ) where
  k : R →+* IntLaurentPolynomialRing n
  v : W n → B
  G : Subgroup (Perm (Fin n))
  h : IntLaurentPolynomialRing n
  m : ℕ
  Φ : W n → IntLaurentPolynomialRing n
  sh : D.Sh k
  star : ∀ x, k (D.θ x) = bar (k x)
  mul : ∀ x, ∀ᶠ M in deep n, x * D.b (v M) = (k x).coeff.sum fun w c => c • D.b (v (M + w))
  lead : ∀ᶠ M in deep n, Lead (k (D.b (v M))) M
  uniq : ∀ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ → ∃ s, ∀ x, φ x = act s (k x)
  inv : ∀ s ∈ G, ∀ x, act s (k x) = k x
  h0 : h ≠ 0
  hΦ : ∀ β, Del n ^ m * Φ β = ∑ s : G, act s (h * laurentMonomial₃ β)
  vΦ : ∀ᶠ M in deep n, k (D.b (v M)) = Φ M
  cond : ∃ f : R, k f ≠ 0 ∧ ∀ l, ∃ y, k y = k f * ∑ s : G, act s (laurentMonomial₃ l)
variable {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.u (t : T n) : ℂ := ev t (Del n ^ g.m) / ev t g.h
def Gal.HasMu : Prop := ∃ μ : Measure (T n), IsProbabilityMeasure μ ∧ ∀ x, (D.b.repr x D.o : ℂ) = ∫ t, ev t (g.k x) ∂μ
def Gal.E : Prop := Function.Injective g.k ∧ (∀ s ∈ g.G, ∀ t, ‖ev t (act s g.h)‖ = ‖ev t g.h‖) ∧ MemLp g.u 2 (dz n) ∧
  (∀ x, ∫ t, ‖ev t (g.k x) * g.u t‖ ^ 2 ∂dz n ≤ (Nat.card g.G : ℝ) * D.ip x x) ∧
  ∀ x y β, g.k y = g.Φ β → (D.ip x y : ℂ) = fc (fun t => ev t (g.k x) * g.u t) β
def Gal.U : Prop := (∃ C : ℤ, ∀ β : W n, (∀ i j, i ≠ j → C ≤ |β i - β j|) →
    ∃ ρ, g.k (D.b ρ) = g.Φ β ∨ g.k (D.b ρ) = -g.Φ β) ∧
  ∀ s ∈ g.G, ∃ γ, act s g.h = laurentMonomial₃ γ * g.h ∨ act s g.h = -(laurentMonomial₃ γ * g.h)
end
section
variable {n : ℕ} (blk : Fin n → ℕ)
def alt (μ : W n) : IntLaurentPolynomialRing n := ∑ s : Perm (Fin n) with ∀ i, blk (s i) = blk i, (s.sign : ℤ) • laurentMonomial₃ (pw s μ)
def del (i : Fin n) : ℤ := (Finset.univ.filter fun j => i < j ∧ blk j = blk i).card
def Dom (l : W n) : Prop := ∀ i j, i ≤ j → blk i = blk j → l j ≤ l i
end
def IsSch {R B : Type} [CommRing R] (D : Dat R B) {n : ℕ} (k : R →+* IntLaurentPolynomialRing n) (blk : Fin n → ℕ)
    (lam : B ≃ {l : W n // Dom blk l}) : Prop :=
  Function.Injective k ∧ D.Sh k ∧ (∀ x, k (D.θ x) = bar (k x)) ∧
    ∀ ρ, k (D.b ρ) * alt blk (del blk) = alt blk ((lam ρ).1 + del blk)
def ForAllBasedRingData (P : ∀ (_ : ℕ) (R B : Type) [CommRing R], Dat R B → Prop) : Prop :=
  ∀ (n : ℕ) (R B : Type) [CommRing R] (D : Dat R B), 2 ≤ n → P n R B D
def GaloisDataExist : Prop := ForAllBasedRingData fun n R _ _ D => ∀ φ : R →+* IntLaurentPolynomialRing n, D.Sh φ → Nonempty (Gal D n)
def MeasureDeterminesStructure : Prop := ForAllBasedRingData fun n _ _ _ D => ∀ g : Gal D n, g.HasMu → g.E
def GaloisDataChamberImplication : Prop := ForAllBasedRingData fun n _ _ _ D => ∀ g : Gal D n, g.E → g.U
def SchurBlockClassification : Prop := ForAllBasedRingData fun n _ _ _ D => ∀ g : Gal D n, g.E → g.U →
  ∃ blk lam, IsSch D g.k blk lam ∧ ((∃ a, D.π = D.b a) → blk = fun _ => 0)
def M0 (n : ℕ) : ℕ := 2 * primorial (2 * n)
def MM (n : ℕ) : ℕ := M0 n * (n.choose (n / 2)).factorial
def N9 : Prop := ForAllBasedRingData fun n R B _ D => ∀ (k : R →+* IntLaurentPolynomialRing n) (lam : B ≃ {l : W n // Dom (fun _ => 0) l}) (π : B),
  IsSch D k _ lam → D.π = D.b π → ∀ (α : Fin n → ℂˣ) (ψ : B → Multiset ℂ), (∀ i, ‖(α i : ℂ)‖ = 1) →
  (∀ ρ, ∀ y ∈ ψ ρ, ∃ w, y = evC α (laurentMonomial₃ w)) → (∀ ρ, ((ψ ρ).card : ℤ) = mass (k (D.b ρ))) → ψ D.o = {1} →
  (∀ a c, ((ψ a).bind fun y => (ψ c).map (y * ·)) = (D.b.repr (D.b a * D.b c)).sum fun e m => m.toNat • ψ e) →
  ψ π = Finset.univ.val.map (fun i => (α i : ℂ)) →
  ∃ z : Fin n → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) ∧ (∀ ρ, (ψ ρ).sum = evC z (k (D.b ρ))) ∧
    ((∃ s : Perm (Fin n), z = α ∘ s) ∨ ∃ i j, i ≠ j ∧ (z i / z j) ^ M0 n = 1) ∧
    ((∀ ρ, ψ ρ = (weightMultiset₂ (k (D.b ρ))).map fun w => evC α (laurentMonomial₃ w)) ∨
      ((∃ i j, i ≠ j ∧ (α i / α j) ^ MM n = 1) ∧ ∃ i j, α i ≠ α j ∧ IsOfFinOrder (α i / α j)))
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

theorem laurentMonomial_add (a b : W n) : laurentMonomial₃ (a + b) = laurentMonomial₃ a * laurentMonomial₃ b := by
  simp [laurentMonomial₃, AddMonoidAlgebra.single_mul_single]

@[simp] theorem laurentMonomial_zero₄ : laurentMonomial₃ (0 : W n) = 1 := rfl

theorem laurentMonomial_neg_mul (a : W n) : laurentMonomial₃ (-a) * laurentMonomial₃ a = 1 := by
  rw [← laurentMonomial_add]; simp

theorem laurentMonomial_mul_neg (a : W n) : laurentMonomial₃ a * laurentMonomial₃ (-a) = 1 := by
  rw [← laurentMonomial_add]; simp

theorem isUnit_laurentMonomial (a : W n) : IsUnit (laurentMonomial₃ a) := IsUnit.of_mul_eq_one _ (laurentMonomial_mul_neg a)

theorem laurentMonomial_ne_zero (a : W n) : laurentMonomial₃ a ≠ 0 := (isUnit_laurentMonomial a).ne_zero

theorem coeff_laurentMonomial (a w : W n) : (laurentMonomial₃ a).coeff w = if a = w then 1 else 0 := by
  simp [laurentMonomial₃, Finsupp.single_apply]

@[simp] theorem coeff_laurentMonomial_self (a : W n) : (laurentMonomial₃ a).coeff a = 1 := by simp [coeff_laurentMonomial]

theorem laurentMonomial_injective : Function.Injective (laurentMonomial₃ : W n → IntLaurentPolynomialRing n) := fun a b h => by
  have := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff a) h
  simp only [coeff_laurentMonomial_self, coeff_laurentMonomial] at this
  by_contra hab
  simp [Ne.symm hab] at this

theorem laurentMonomial_inj {a b : W n} : laurentMonomial₃ a = laurentMonomial₃ b ↔ a = b := laurentMonomial_injective.eq_iff

theorem basisWeight_injective : Function.Injective (er : Fin n → W n) := fun a b h => by
  have := congrFun h a
  by_contra hab
  simp [er, hab] at this

theorem eq_sum_smul_laurentMonomial (f : IntLaurentPolynomialRing n) : f = f.coeff.sum fun w c => c • laurentMonomial₃ w := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  simp [laurentMonomial₃, AddMonoidAlgebra.smul_single]

theorem IntLaurentPolynomialRing.ind {P : IntLaurentPolynomialRing n → Prop} (f : IntLaurentPolynomialRing n) (h0 : P 0) (hadd : ∀ f g, P f → P g → P (f + g))
    (hm : ∀ w (c : ℤ), P (c • laurentMonomial₃ w)) : P f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact h0
  | add f g hf hg => exact hadd f g hf hg
  | single a b => simpa [laurentMonomial₃, AddMonoidAlgebra.smul_single] using hm a b

theorem laurent_ringHom_ext_monomial {R : Type*} [Ring R] {φ ψ : IntLaurentPolynomialRing n →+* R} (h : ∀ w, φ (laurentMonomial₃ w) = ψ (laurentMonomial₃ w)) : φ = ψ := by
  refine RingHom.ext fun f => ?_
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [hf, hg]
  | hm w c => simp [map_zsmul, h]

theorem coeff_laurentMonomial_mul (a : W n) (f : IntLaurentPolynomialRing n) (w : W n) : (laurentMonomial₃ a * f).coeff w = f.coeff (w - a) := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [mul_add, hf, hg]
  | hm v c =>
    rw [mul_smul_comm, ← laurentMonomial_add, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.smul_apply, coeff_laurentMonomial]
    congr 1
    simp only [eq_sub_iff_add_eq, add_comm]

@[simp] theorem permWeight_apply₂ (s : Perm (Fin n)) (w : W n) (i : Fin n) : pw s w i = w (s⁻¹ i) := rfl

@[simp] theorem permWeight_one (w : W n) : pw 1 w = w := rfl

theorem permWeight_mul (s t : Perm (Fin n)) (w : W n) : pw (s * t) w = pw s (pw t w) := rfl

theorem permWeight_inv_permWeight (s : Perm (Fin n)) (w : W n) : pw s⁻¹ (pw s w) = w := by
  rw [← permWeight_mul]; simp

theorem permWeight_permWeight_inv (s : Perm (Fin n)) (w : W n) : pw s (pw s⁻¹ w) = w := by
  rw [← permWeight_mul]; simp

@[simp] theorem permWeight_unitVector (s : Perm (Fin n)) (r : Fin n) : pw s (er r) = er (s r) := by
  ext i
  simp only [permWeight_apply₂, er, Pi.single_apply, Perm.inv_eq_iff_eq]

@[simp] theorem act_laurentMonomial (s : Perm (Fin n)) (w : W n) : act s (laurentMonomial₃ w) = laurentMonomial₃ (pw s w) := by
  simp [act, laurentMonomial₃]

@[simp] theorem act_one (f : IntLaurentPolynomialRing n) : act 1 f = f := by
  have : act (1 : Perm (Fin n)) = RingHom.id _ := laurent_ringHom_ext_monomial fun w => by simp
  simp [this]

theorem act_mul (s t : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : act (s * t) f = act s (act t f) := by
  have : act (s * t) = (act s).comp (act t) := laurent_ringHom_ext_monomial fun w => by simp [permWeight_mul]
  simp [this]

@[simp] theorem act_inv_act (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : act s⁻¹ (act s f) = f := by
  rw [← act_mul]; simp

@[simp] theorem act_act_inv (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : act s (act s⁻¹ f) = f := by
  rw [← act_mul]; simp

theorem act_injective (s : Perm (Fin n)) : Function.Injective (act s) :=
  Function.LeftInverse.injective (act_inv_act s)

theorem coeff_act (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) (w : W n) :
    (act s f).coeff w = f.coeff (pw s⁻¹ w) := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [hf, hg]
  | hm v c =>
    rw [map_zsmul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.smul_apply, act_laurentMonomial, coeff_laurentMonomial]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [← h, permWeight_inv_permWeight]
    · rw [h, permWeight_permWeight_inv]

@[simp] theorem act_e1 (s : Perm (Fin n)) : act s (e1 n) = e1 n := by
  simp only [e1, map_sum, act_laurentMonomial, permWeight_unitVector]
  exact Equiv.sum_comp s fun r => laurentMonomial₃ (er r)

@[simp] theorem act_Del (s : Perm (Fin n)) : act s (Del n) = Del n := by
  simp only [Del, map_prod, map_sub, act_laurentMonomial, permWeight_unitVector]
  refine Finset.prod_equiv (s.prodCongr s) ?_ ?_
  · intro p
    simp
  · intro p _
    simp

@[simp] theorem bar_laurentMonomial (w : W n) : bar (laurentMonomial₃ w) = laurentMonomial₃ (-w) := by
  simp [bar, laurentMonomial₃]

@[simp] theorem bar_bar (f : IntLaurentPolynomialRing n) : bar (bar f) = f := by
  have : (bar : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n).comp bar = RingHom.id _ := laurent_ringHom_ext_monomial fun w => by simp
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n => φ f) this

theorem bar_injective : Function.Injective (bar : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n) :=
  Function.LeftInverse.injective bar_bar

theorem act_bar (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : act s (bar f) = bar (act s f) := by
  have : (act s).comp bar = (bar : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n).comp (act s) := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, act_laurentMonomial, bar_laurentMonomial]
    rfl
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* IntLaurentPolynomialRing n => φ f) this

theorem coeff_bar (f : IntLaurentPolynomialRing n) (w : W n) : (bar f).coeff w = f.coeff (-w) := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg => simp [hf, hg]
  | hm v c =>
    rw [map_zsmul, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
    simp only [Finsupp.smul_apply, bar_laurentMonomial, coeff_laurentMonomial]
    congr 1
    exact if_congr neg_eq_iff_eq_neg rfl rfl

instance isDomain_laurent : IsDomain (IntLaurentPolynomialRing n) := inferInstance

end SchurFunctorLifts
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
structure Lv0 (n : ℕ) where
  R : Type
  B : Type
  inst : CommRing R
  𝓑 : @Based R B inst
  β : @RingHom R (IntLaurentPolynomialRing n) inst.toNonAssocSemiring _
  I : Finset (Fin n)
  p : R
  pp : ∀ c, 0 ≤ 𝓑.b.repr p c
  βp : β p = bar (∑ i ∈ I, laurentMonomial₃ (er i))
  βn : ∀ a, HasNonnegCoeffs (β (𝓑.b a)) ∧ β (𝓑.b a) ≠ 0
  βI : ∀ a w, (β (𝓑.b a)).coeff w ≠ 0 → ∀ i ∉ I, w i = 0
attribute [instance] Lv0.inst
variable {n : ℕ}
namespace Lv0
variable (L : Lv0 n)
def bt (a : L.B) (d : W n) : ℕ := ((L.β (L.𝓑.b a)).coeff d).toNat
def N (a c e : L.B) : ℕ := (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c) e).toNat
def T (a c : L.B) : ℕ := (L.𝓑.b.repr (L.p * L.𝓑.b c) a).toNat
def eb (a : L.B) (d : W n) : ℕ := ∑ i ∈ L.I, L.bt a (d - er i)
def h (x : Fin n) (a : L.B) : ℤ := sSup ((fun w : W n => w x) '' ((L.β (L.𝓑.b a)).coeff.support : Set (W n)))
def mT (a : L.B) (d : W n) : ℝ≥0∞ := ∑' c, (L.T a c : ℝ≥0∞) * L.bt c d
def Cov (a : L.B) : Prop := ∀ c, 0 < L.T a c → ∃ d, 1 ≤ L.bt c d ∧ L.mT a d = L.eb a d
end Lv0
structure Lev (n : ℕ) extends Lv0 n where
  Tb : B → B → ℝ≥0∞
  ha : ∀ a c, (toLv0.T a c : ℝ≥0∞) ≤ Tb a c
  hb : ∀ a d, ∑' c, Tb a c * toLv0.bt c d ≤ toLv0.eb a d
  hc : ∀ a a' e, ∑' c, Tb a c * toLv0.N c a' e ≤ ∑' w, (toLv0.N a a' w : ℝ≥0∞) * Tb w e
namespace Lev
variable (L : Lev n)
def mTb (a : L.B) (d : W n) : ℝ≥0∞ := ∑' c, L.Tb a c * L.bt c d
def df (a : L.B) (d : W n) : ℝ≥0∞ := L.eb a d - L.mTb a d
def Gd (a : L.B) : Prop := (∀ c, 0 < L.T a c → L.Tb a c = L.T a c) ∧
  ∀ c, 0 < L.T a c → ∃ d, 1 ≤ L.bt c d ∧ L.df a d < 1 / 3
end Lev
structure PreLevelTowerStep (L L' : Lv0 n) where
  x : Fin n
  y : L.B
  rep : L'.B → ℤ → L.B
  cl : L.B → L'.R
namespace PreLevelTowerStep
variable {L L' : Lv0 n} (S : PreLevelTowerStep L L')
def classMultiplicity₂ (a : L.B) (c : L'.B) : ℕ := (L'.𝓑.b.repr (S.cl a) c).toNat
structure Ok : Prop where
  xI : S.x ∈ L.I
  I' : L'.I = L.I.erase S.x
  one_le_T_unit : 1 ≤ L.T L.𝓑.o S.y
  yx : (L.β (L.𝓑.b S.y)).coeff (er S.x) ≠ 0
  hy : L.h S.x S.y = 1
  clp : ∀ a c, 0 ≤ L'.𝓑.b.repr (S.cl a) c
  top : ∀ a d, d S.x = 0 → (L'.β (S.cl a)).coeff d = (L.β (L.𝓑.b a)).coeff (d + L.h S.x a • er S.x)
  repl : ∀ c, ∀ᶠ j in atTop, L.h S.x (S.rep c j) = j ∧ S.cl (S.rep c j) = L'.𝓑.b c ∧
    ∀ w, L.h S.x w = j + 1 → L.N S.y (S.rep c j) w = if w = S.rep c (j + 1) then 1 else 0
  clmul : ∀ a c, S.cl a * S.cl c =
    (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).sum fun e m => if L.h S.x e = L.h S.x a + L.h S.x c then m • S.cl e else 0
  clo : S.cl L.𝓑.o = 1
  classStepElementEqOne : S.cl S.y = 1
  pcl : L'.p = (L.𝓑.b.repr L.p).sum fun e m => if L.h S.x e = 0 then m • S.cl e else 0
  prod : ∀ a' (b : L.B), ∀ᶠ j in atTop, ∀ w, L.h S.x w = j + L.h S.x b →
    (L.N (S.rep a' j) b w : ℤ) = (L'.𝓑.b.repr (L'.𝓑.b a' * S.cl b)).sum fun c m => if S.rep c (j + L.h S.x b) = w then m else 0
def X {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0) (a : L'.B) (j : ℤ) (c : L'.B) : ℝ≥0∞ :=
  ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * S.classMultiplicity₂ w c else 0
end PreLevelTowerStep
structure Lim where
  L : (ℤ → ℝ≥0∞) → ℝ≥0∞
  D : Filter ℤ
  Dne : D.NeBot
  Dle : D ≤ atTop
  mono : ∀ z z', (∀ᶠ j in atTop, z j ≤ z' j) → L z ≤ L z'
  add : ∀ z z', L (z + z') = L z + L z'
  const : ∀ c, L (fun _ => c) = c
  smul : ∀ c z, c ≠ ∞ → L (fun j => c * z j) = c * L z
  telescopingLe : ∀ z z' (S : ℤ → ℝ≥0∞), (∀ᶠ j in atTop, S j ≠ ∞) → (∀ᶠ j in atTop, z j + S (j + 1) ≤ z' j + S j) → L z ≤ L z'
  shift : ∀ z, (∃ (E : ℝ≥0∞) (S : ℤ → ℝ≥0∞), E ≠ ∞ ∧ (∀ᶠ j in atTop, S j ≠ ∞) ∧ ∀ᶠ j in atTop, z j + S (j + 1) ≤ E + S j) →
    L (fun j => z (j + 1)) = L z
  lim1 : ∀ z, (∃ C, C ≠ ∞ ∧ ∀ᶠ j in atTop, z j ≤ C) → (∀ᶠ j in D, z j = 0) → L z = 0
  lim2 : ∀ z t, t ≠ ∞ → (∀ᶠ j in atTop, t ≤ z j) → L z = t → ∀ ε > 0, ∀ᶠ j in D, z j < t + ε
def IsAveragedAdjacency (Λ : Lim) {L L' : Lev n} (S : PreLevelTowerStep L.toLv0 L'.toLv0) : Prop := ∀ a c, L'.Tb a c = Λ.L fun j => S.X a j c
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
def LevelHeightBasicFacts : Prop := ∀ (n : ℕ) (L : Lv0 n) (x : Fin n),
  (∀ a c e, 0 < L.N a c e → L.h x e ≤ L.h x a + L.h x c) ∧
  (∀ a, (∃ w, L.bt a w ≠ 0 ∧ w x = L.h x a) ∧ ∀ w, L.bt a w ≠ 0 → w x ≤ L.h x a) ∧
  (∀ a c d, (∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, (L.N a c e : ℤ) * L.bt e d) =
    (L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff d) ∧
  (∀ a, (∀ d, L.mT a d ≠ ∞) → {c | L.T a c ≠ 0}.Finite) ∧ (∀ a c, 0 < L.T a c → L.h x a ≤ L.h x c) ∧
  ∀ a c, 0 < L.T a c → ∀ d, L.bt a d ≤ ∑ i ∈ L.I, L.bt c (d + er i)
def LevelSaturationBase : Prop := ∀ (n : ℕ) (L : Lev n) (x : Fin n) (y : L.B), x ∈ L.I → 1 ≤ L.T L.𝓑.o y → L.bt y (er x) ≠ 0 →
  L.h x y = 1 ∧ L.bt y (er x) = 1 ∧ (∀ d, L.bt y d ≤ if ∃ i ∈ L.I, d = er i then 1 else 0) ∧
  (∀ a w, L.h x a + 1 < L.h x w → L.Tb a w = 0) ∧ (∀ a w, L.h x w = L.h x a + 1 → L.Tb a w = L.N y a w) ∧
  (∀ a d, d x = L.h x a + 1 → L.df a d = 0)
def UnitElementCovered : Prop := ∀ (n : ℕ) (L : Lev n), L.Cov L.𝓑.o
def TopPartsRing : Prop := ∀ (n : ℕ) (L : Lv0 n) (x : Fin n), ∃ (R : Type) (_ : CommRing R) (𝓑 : Based R L.B), 𝓑.o = L.𝓑.o ∧
  ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e = if L.h x e = L.h x a + L.h x c then L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c) e else 0
def ChainQuotientBased : Prop := ∀ (n : ℕ) (R B : Type) [CommRing R] (𝓑 : Based R B) (hh : B → ℤ) (τ : R →+* IntLaurentPolynomialRing n) (y : B),
  (∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → hh e = hh a + hh c) → (∀ a, HasNonnegCoeffs (τ (𝓑.b a)) ∧ τ (𝓑.b a) ≠ 0) →
  hh y = 1 → τ (𝓑.b y) = 1 →
  ∃ (R' B' : Type) (_ : CommRing R') (𝓑' : Based R' B') (q : R →+* R') (τ' : R' →+* IntLaurentPolynomialRing n) (rep : B' → ℤ → B),
    q (𝓑.b y) = 1 ∧ (∀ a c, 0 ≤ 𝓑'.b.repr (q (𝓑.b a)) c) ∧ (∀ x, τ' (q x) = τ x) ∧ (∀ a, HasNonnegCoeffs (τ' (𝓑'.b a)) ∧ τ' (𝓑'.b a) ≠ 0) ∧
    (∀ c, ∀ᶠ j in atTop, hh (rep c j) = j ∧ q (𝓑.b (rep c j)) = 𝓑'.b c ∧ 𝓑.b y * 𝓑.b (rep c j) = 𝓑.b (rep c (j + 1))) ∧
    ∀ a' b, ∀ᶠ j in atTop, 𝓑.b (rep a' j) * 𝓑.b b =
      (𝓑'.b.repr (𝓑'.b a' * q (𝓑.b b))).sum fun c m => m • 𝓑.b (rep c (j + hh b))
def StepEx : Prop := ∀ (n : ℕ) (L : Lv0 n) (x : Fin n) (y : L.B), x ∈ L.I → 1 ≤ L.T L.𝓑.o y → L.bt y (er x) = 1 →
  L.h x y = 1 → (∀ d, L.bt y d ≤ if ∃ i ∈ L.I, d = er i then 1 else 0) →
  ∃ (L' : Lv0 n) (S : PreLevelTowerStep L L'), S.x = x ∧ S.y = y ∧ S.Ok
def Der : Prop := ∀ (n : ℕ) (L L' : Lv0 n) (S : PreLevelTowerStep L L'), S.Ok →
  (∀ a c, ∀ᶠ j in atTop, L'.T a c = L.T (S.rep a j) (S.rep c j)) ∧
  (∀ a c, 0 < L.T a c → L.h S.x c = L.h S.x a → ∀ e, L.T a c * S.classMultiplicity₂ a e ≤ ∑ c' ∈ (L'.𝓑.b.repr (S.cl c)).support, S.classMultiplicity₂ c c' * L'.T e c') ∧
  (∀ c c', c ≠ c' → ∀ᶠ j in atTop, S.rep c j ≠ S.rep c' j) ∧
  (∀ a, S.cl a = (L.𝓑.b.repr (L.𝓑.b S.y * L.𝓑.b a)).sum fun e m => if L.h S.x e = L.h S.x a + 1 then m • S.cl e else 0) ∧
  (∀ a c d, d S.x = 0 → S.classMultiplicity₂ a c * L'.bt c d ≤ L.bt a (d + L.h S.x a • er S.x)) ∧
  (∀ a d, d S.x = 0 → (L.bt a (d + L.h S.x a • er S.x) : ℤ) = ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, (S.classMultiplicity₂ a c : ℤ) * L'.bt c d) ∧
  ∀ a' s' (b : L.B), 0 < L'.𝓑.b.repr (L'.𝓑.b a' * S.cl b) s' → ∀ᶠ j in atTop, 0 < L.N (S.rep a' j) b (S.rep s' (j + L.h S.x b))
def LimEx : Prop := Nonempty Lim
def Hyp {n : ℕ} (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0) : Prop := LevelHeightBasicFacts ∧ LevelSaturationBase ∧ Der ∧ S.Ok ∧ IsAveragedAdjacency Λ S
def NextLevelIdentity : Prop := ∀ (n : ℕ) (Λ : Lim) (L : Lev n) (L' : Lv0 n) (S : PreLevelTowerStep L.toLv0 L'), LevelHeightBasicFacts → LevelSaturationBase → Der → S.Ok →
  let Tb' : L'.B → L'.B → ℝ≥0∞ := fun a c => Λ.L fun j => ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * S.classMultiplicity₂ w c else 0
  (∀ a c, (L'.T a c : ℝ≥0∞) ≤ Tb' a c) ∧ (∀ a d, ∑' c, Tb' a c * L'.bt c d ≤ L'.eb a d)
def Star : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → ∀ a, ∀ᶠ j in atTop, ∀ d, d S.x = 0 →
  (∑' c, S.X a j c * L'.bt c d) + L.bt (S.rep a (j + 1)) (d + j • er S.x) + L.df (S.rep a j) (d + j • er S.x) =
    L'.eb a d + L.bt (S.rep a j) (d + (j - 1) • er S.x)
def L2c : Prop := ∀ (n : ℕ) (Λ : Lim) (L : Lev n) (L' : Lv0 n) (S : PreLevelTowerStep L.toLv0 L'), LevelHeightBasicFacts → LevelSaturationBase → Der → S.Ok →
  let Tb' : L'.B → L'.B → ℝ≥0∞ := fun a c => Λ.L fun j => ∑' w, if L.h S.x w = j then L.Tb (S.rep a j) w * S.classMultiplicity₂ w c else 0
  ∀ a a' e, ∑' c, Tb' a c * L'.N c a' e ≤ ∑' w, (L'.N a a' w : ℝ≥0∞) * Tb' w e
def L3 : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → Star → ∀ a,
  (∀ᶠ j in atTop, ∀ d, d S.x = 0 → L.df (S.rep a (j + 1)) (d + (j + 1) • er S.x) ≤ L.df (S.rep a j) (d + j • er S.x) ∧
    ∀ c, 1 ≤ L'.bt c d → ∃ (k : ℤ) (δ : ℝ), 0 ≤ δ ∧
      δ ≤ (L.df (S.rep a j) (d + j • er S.x)).toReal - (L.df (S.rep a (j + 1)) (d + (j + 1) • er S.x)).toReal ∧
      (S.X a (j + 1) c).toReal - (S.X a j c).toReal = k + δ) ∧
  ∀ d, d S.x = 0 → ∀ ε > 0, ∀ᶠ j in atTop, L.df (S.rep a j) (d + j • er S.x) ≤ L'.df a d + ε
def StepL4 : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → Star → L3 →
  ∀ a', L'.Cov a' → ∀ᶠ j in atTop, L.Gd (S.rep a' j) ∧
    (∀ w, L.h S.x w = j → 0 < L.T (S.rep a' j) w → ∃ c, w = S.rep c j ∧ S.cl w = L'.𝓑.b c ∧ L'.T a' c = L.T (S.rep a' j) w) ∧
    (1 ≤ L.T (S.rep a' j) (S.rep a' (j + 1)) → L.Cov (S.rep a' j))
def StepGood : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → Star → L3 →
  ∀ a', L'.Gd a' → ∀ᶠ j in Λ.D, L.Gd (S.rep a' j) ∧
    ∀ w, L.h S.x w = j → 0 < L.T (S.rep a' j) w → ∃ c, S.cl w = L'.𝓑.b c ∧ L'.T a' c = L.T (S.rep a' j) w
def Pull : Prop := ∀ (n : ℕ) (Λ : Lim) (L L' : Lev n) (S : PreLevelTowerStep L.toLv0 L'.toLv0), Hyp Λ L L' S → ∀ a' c (C : ℝ≥0∞), C ≠ ∞ →
  0 < L'.Tb a' c → (∀ᶠ j in atTop, S.X a' j c ≤ C) → ∀ J ∈ Λ.D, ∃ j ∈ J, ∃ w, L.h S.x w = j ∧ 0 < L.Tb (S.rep a' j) w ∧ 0 < S.classMultiplicity₂ w c
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

namespace LevelAdjacencyFiniteness
variable {n : ℕ} (L : Lv0 n)

theorem expand (r : L.R) (d : W n) : (L.β r).coeff d =
    ∑ e ∈ (L.𝓑.b.repr r).support, L.𝓑.b.repr r e * (L.β (L.𝓑.b e)).coeff d := by
  conv_lhs => rw [← L.𝓑.b.linearCombination_repr r]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

theorem le_expand (r : L.R) (hr : ∀ c, 0 ≤ L.𝓑.b.repr r c) (e : L.B) (d : W n) :
    L.𝓑.b.repr r e * (L.β (L.𝓑.b e)).coeff d ≤ (L.β r).coeff d := by
  rw [expand L r d]
  by_cases he : L.𝓑.b.repr r e = 0
  · rw [he, zero_mul]
    exact Finset.sum_nonneg fun c _ => mul_nonneg (hr c) ((L.βn c).1 d)
  · exact Finset.single_le_sum (f := fun e => L.𝓑.b.repr r e * (L.β (L.𝓑.b e)).coeff d)
      (fun c _ => mul_nonneg (hr c) ((L.βn c).1 d)) (Finsupp.mem_support_iff.2 he)

theorem repr_p_nonneg (c e : L.B) : 0 ≤ L.𝓑.b.repr (L.p * L.𝓑.b c) e := by
  have hp : L.p = Finsupp.linearCombination ℤ L.𝓑.b (L.𝓑.b.repr L.p) := (L.𝓑.b.linearCombination_repr _).symm
  rw [hp, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (L.pp k) (L.𝓑.pos _ _ _)

theorem beta_p_mul (c : L.B) (d : W n) :
    (L.β (L.p * L.𝓑.b c)).coeff d = ∑ i ∈ L.I, (L.β (L.𝓑.b c)).coeff (d + er i) := by
  rw [map_mul, L.βp, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bar_laurentMonomial, coeff_laurentMonomial_mul, sub_neg_eq_add]

theorem weightMult_cast (a : L.B) (d : W n) : (L.bt a d : ℤ) = (L.β (L.𝓑.b a)).coeff d :=
  Int.toNat_of_nonneg ((L.βn a).1 d)

theorem N_cast (a c e : L.B) : (L.N a c e : ℤ) = L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c) e :=
  Int.toNat_of_nonneg (L.𝓑.pos a c e)

theorem T_cast (a c : L.B) : (L.T a c : ℤ) = L.𝓑.b.repr (L.p * L.𝓑.b c) a :=
  Int.toNat_of_nonneg (repr_p_nonneg L c a)

theorem weightMult_ne_zero_iff (a : L.B) (d : W n) : L.bt a d ≠ 0 ↔ (L.β (L.𝓑.b a)).coeff d ≠ 0 := by
  have := weightMult_cast L a d
  constructor <;> intro h <;> omega

theorem mul_ne {f g : IntLaurentPolynomialRing n} {w : W n} (h : (f * g).coeff w ≠ 0) :
    ∃ u v, f.coeff u ≠ 0 ∧ g.coeff v ≠ 0 ∧ u + v = w := by
  rw [AddMonoidAlgebra.coeff_mul] at h
  obtain ⟨u, hu, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, hv, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  dsimp only at h2
  split_ifs at h2 with e
  · exact ⟨u, v, Finsupp.mem_support_iff.1 hu, Finsupp.mem_support_iff.1 hv, e⟩
  · exact absurd rfl h2

end LevelAdjacencyFiniteness
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL.LevelAdjacencyFiniteness
variable {n : ℕ} (L : Lv0 n) (x : Fin n)

theorem stabilizerSet_fin (a : L.B) :
    ((fun w : W n => w x) '' ((L.β (L.𝓑.b a)).coeff.support : Set (W n))).Finite :=
  (Finset.finite_toSet _).image _

theorem supp_ne (a : L.B) : ((L.β (L.𝓑.b a)).coeff.support : Set (W n)).Nonempty := by
  rw [Finset.coe_nonempty, Finsupp.support_nonempty_iff, Ne, AddMonoidAlgebra.coeff_eq_zero]
  exact (L.βn a).2

theorem exists_weightMult_ne_zero (a : L.B) : ∃ w, L.bt a w ≠ 0 := by
  obtain ⟨w, hw⟩ := supp_ne L a
  exact ⟨w, (weightMult_ne_zero_iff L a w).2 (Finsupp.mem_support_iff.1 hw)⟩

theorem exists_bt_ne_zero_and_eq_h (a : L.B) : ∃ w, L.bt a w ≠ 0 ∧ w x = L.h x a := by
  have hne := supp_ne L a
  obtain ⟨w, hw, e⟩ := (hne.image (fun w : W n => w x)).csSup_mem (stabilizerSet_fin L x a)
  exact ⟨w, (weightMult_ne_zero_iff L a w).2 (Finsupp.mem_support_iff.1 hw), e⟩

theorem le_h (a : L.B) (w : W n) (hw : (L.β (L.𝓑.b a)).coeff w ≠ 0) : w x ≤ L.h x a :=
  le_csSup (stabilizerSet_fin L x a).bddAbove ⟨w, Finsupp.mem_support_iff.2 hw, rfl⟩

theorem c6 (a c : L.B) (hT : 0 < L.T a c) (d : W n) : L.bt a d ≤ ∑ i ∈ L.I, L.bt c (d + er i) := by
  have h1 := le_expand L (L.p * L.𝓑.b c) (repr_p_nonneg L c) a d
  rw [beta_p_mul] at h1
  have h2 : ((∑ i ∈ L.I, L.bt c (d + er i) : ℕ) : ℤ) = ∑ i ∈ L.I, (L.β (L.𝓑.b c)).coeff (d + er i) := by
    push_cast; exact Finset.sum_congr rfl fun i _ => weightMult_cast L c _
  have h3 : (L.bt a d : ℤ) ≤ (L.T a c : ℤ) * L.bt a d :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hT)
  rw [T_cast, weightMult_cast] at h3
  have h4 : (L.bt a d : ℤ) ≤ ((∑ i ∈ L.I, L.bt c (d + er i) : ℕ) : ℤ) := by
    rw [h2, weightMult_cast]; linarith
  exact_mod_cast h4

theorem adj_w (a c : L.B) (hT : 0 < L.T a c) (w : W n) (hw : L.bt a w ≠ 0) :
    ∃ i ∈ L.I, L.bt c (w + er i) ≠ 0 := by
  have := c6 L a c hT w
  exact Finset.exists_ne_zero_of_sum_ne_zero (by omega)

theorem unitVector_nonneg (i : Fin n) : 0 ≤ er i x := by
  simp only [er, Pi.single_apply]; split_ifs <;> omega

theorem c5 (a c : L.B) (hT : 0 < L.T a c) : L.h x a ≤ L.h x c := by
  obtain ⟨w, hw, e⟩ := exists_bt_ne_zero_and_eq_h L x a
  obtain ⟨i, -, hi⟩ := adj_w L a c hT w hw
  have := le_h L x c _ ((weightMult_ne_zero_iff L c _).1 hi)
  have := unitVector_nonneg x i
  simp only [Pi.add_apply] at *
  omega

theorem c1 (a c e : L.B) (hN : 0 < L.N a c e) : L.h x e ≤ L.h x a + L.h x c := by
  obtain ⟨w, hw, ew⟩ := exists_bt_ne_zero_and_eq_h L x e
  have h1 := le_expand L (L.𝓑.b a * L.𝓑.b c) (L.𝓑.pos a c) e w
  rw [← N_cast, ← weightMult_cast, map_mul] at h1
  have h2 : (L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff w ≠ 0 := by
    have : (0 : ℤ) < (L.N a c e : ℤ) * L.bt e w := by
      have : 0 < L.bt e w := Nat.pos_of_ne_zero hw
      positivity
    omega
  obtain ⟨u, v, hu, hv, rfl⟩ := mul_ne h2
  have := le_h L x a u hu
  have := le_h L x c v hv
  simp only [Pi.add_apply] at ew
  omega

theorem c3 (a c : L.B) (d : W n) : (∑ e ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support, (L.N a c e : ℤ) * L.bt e d) =
    (L.β (L.𝓑.b a) * L.β (L.𝓑.b c)).coeff d := by
  rw [← map_mul L.β (L.𝓑.b a) (L.𝓑.b c), expand L _ d]
  exact Finset.sum_congr rfl fun e _ => by rw [N_cast, weightMult_cast]

theorem c4 (a : L.B) (hm : ∀ d, L.mT a d ≠ ∞) : {c | L.T a c ≠ 0}.Finite := by
  obtain ⟨w, hw⟩ := exists_weightMult_ne_zero L a
  refine ((L.I.finite_toSet).biUnion fun i _ =>
    ENNReal.finite_const_le_of_tsum_ne_top (hm (w + er i)) one_ne_zero).subset ?_
  intro c hc
  obtain ⟨i, hi, hb⟩ := adj_w L a c (Nat.pos_of_ne_zero hc) w hw
  refine Set.mem_iUnion₂.2 ⟨i, hi, ?_⟩
  show 1 ≤ (L.T a c : ℝ≥0∞) * L.bt c (w + er i)
  have : 1 ≤ L.T a c * L.bt c (w + er i) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero hc hb)
  exact_mod_cast this

end SchurFunctorLifts.LL.LevelAdjacencyFiniteness
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

theorem level_height_basic_facts : LevelHeightBasicFacts := fun _ L x =>
  ⟨LevelAdjacencyFiniteness.c1 L x, fun a => ⟨LevelAdjacencyFiniteness.exists_bt_ne_zero_and_eq_h L x a, fun w hw => LevelAdjacencyFiniteness.le_h L x a w ((LevelAdjacencyFiniteness.weightMult_ne_zero_iff L a w).1 hw)⟩,
    LevelAdjacencyFiniteness.c3 L, LevelAdjacencyFiniteness.c4 L, LevelAdjacencyFiniteness.c5 L x, LevelAdjacencyFiniteness.c6 L⟩

theorem LevelAdjacencyFiniteness.finLev {n : ℕ} (L : Lev n) (a : L.B) : {c | L.T a c ≠ 0}.Finite :=
  LevelAdjacencyFiniteness.c4 L.toLv0 a fun d => ne_top_of_le_ne_top (ENNReal.natCast_ne_top (L.eb a d))
    ((ENNReal.tsum_le_tsum fun c => mul_le_mul_left (L.ha a c) _).trans (L.hb a d))

end SchurFunctorLifts.LL

end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.BasedRingExistence
variable {R B : Type} [CommRing R] (𝓑 : Based R B) (h : B → ℤ)

def t (a c : B) : B →₀ ℤ := (𝓑.b.repr (𝓑.b a * 𝓑.b c)).filter fun e => h e = h a + h c

def mu : (B →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ) →ₗ[ℤ] (B →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun a => Finsupp.linearCombination ℤ fun c => t 𝓑 h a c

theorem mu_single_single (a c : B) : mu 𝓑 h (Finsupp.single a 1) (Finsupp.single c 1) = t 𝓑 h a c := by
  simp [mu, Finsupp.linearCombination_single]

theorem t_apply (a c e : B) :
    t 𝓑 h a c e = if h e = h a + h c then 𝓑.b.repr (𝓑.b a * 𝓑.b c) e else 0 :=
  Finsupp.filter_apply _ _ _

theorem t_comm (a c : B) : t 𝓑 h a c = t 𝓑 h c a := by
  simp only [t, mul_comm (𝓑.b a), add_comm (h a)]

theorem mu_comm (x y : B →₀ ℤ) : mu 𝓑 h x y = mu 𝓑 h y x := by
  have : mu 𝓑 h = (mu 𝓑 h).flip := by
    ext a c : 4
    simp [mu_single_single, t_comm 𝓑 h a c]
  conv_lhs => rw [this]
  rfl

theorem mu_s (x : B →₀ ℤ) (e : B) :
    mu 𝓑 h x (Finsupp.single e 1) = x.sum fun f k => k • t 𝓑 h f e := by
  conv_lhs => rw [← Finsupp.sum_single x]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  have : Finsupp.single f (x f) = (x f) • Finsupp.single f (1 : ℤ) := by simp
  rw [this, map_smul, LinearMap.smul_apply, mu_single_single]

theorem repr_mul (u v : R) (g : B) :
    𝓑.b.repr (u * v) g = (𝓑.b.repr u).sum fun f k => k * 𝓑.b.repr (𝓑.b f * v) g := by
  conv_lhs => rw [← 𝓑.b.linearCombination_repr u]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply,
    smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]

variable {𝓑 h}

theorem mu_t (hf : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → h e ≤ h a + h c) (a c e g : B) :
    mu 𝓑 h (t 𝓑 h a c) (Finsupp.single e 1) g =
      if h g = h a + h c + h e then 𝓑.b.repr (𝓑.b a * 𝓑.b c * 𝓑.b e) g else 0 := by
  have hs : (t 𝓑 h a c).support ⊆ (𝓑.b.repr (𝓑.b a * 𝓑.b c)).support := by
    intro f hm
    rw [Finsupp.mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [t_apply, h0, ite_self]
  rw [mu_s, repr_mul, Finsupp.sum_of_support_subset _ hs _ (by simp), Finsupp.finsetSum_apply]
  split_ifs with hg
  · rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun f hfm => ?_
    have h1 := hf a c f (Finsupp.mem_support_iff.1 hfm)
    simp only [Finsupp.smul_apply, smul_eq_mul, t_apply]
    by_cases h2 : h f = h a + h c
    · have h3 : h g = h f + h e := by omega
      rw [if_pos h2, if_pos h3]
    · have h3 : 𝓑.b.repr (𝓑.b f * 𝓑.b e) g = 0 := by
        by_contra h4
        have := hf f e g h4
        omega
      rw [if_neg h2, h3, zero_mul, mul_zero]
  · refine Finset.sum_eq_zero fun f _ => ?_
    simp only [Finsupp.smul_apply, smul_eq_mul, t_apply]
    by_cases h2 : h f = h a + h c
    · have h3 : ¬ h g = h f + h e := by omega
      rw [if_neg h3, mul_zero]
    · rw [if_neg h2, zero_mul]

theorem t_assoc (hf : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → h e ≤ h a + h c) (a c e : B) :
    mu 𝓑 h (t 𝓑 h a c) (Finsupp.single e 1) = mu 𝓑 h (Finsupp.single a 1) (t 𝓑 h c e) := by
  ext g
  rw [mu_comm 𝓑 h (Finsupp.single a 1), mu_t hf, mu_t hf]
  have e1 : h g = h a + h c + h e ↔ h g = h c + h e + h a := by constructor <;> intro <;> omega
  simp only [e1, mul_comm (𝓑.b c * 𝓑.b e), mul_assoc]

theorem mu_assoc (hf : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → h e ≤ h a + h c) (x y z : B →₀ ℤ) :
    mu 𝓑 h (mu 𝓑 h x y) z = mu 𝓑 h x (mu 𝓑 h y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single a k =>
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single c l =>
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single e m =>
  have s : ∀ (f : B) (k : ℤ), Finsupp.single f k = k • Finsupp.single f (1 : ℤ) := fun f k => by simp
  rw [s a k, s c l, s e m]
  simp only [map_smul, LinearMap.smul_apply, mu_single_single, t_assoc hf a c e]

theorem mu_one (h0 : h 𝓑.o = 0) (c : B) : t 𝓑 h 𝓑.o c = Finsupp.single c 1 := by
  ext e
  rw [t_apply, 𝓑.bo, one_mul, Module.Basis.repr_self, h0, zero_add]
  by_cases hc : e = c
  · simp [hc]
  · simp [hc]

theorem one_mu (h0 : h 𝓑.o = 0) (x : B →₀ ℤ) : mu 𝓑 h (Finsupp.single 𝓑.o 1) x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [hu, hv]
  | single c k =>
  have s : Finsupp.single c k = k • Finsupp.single c (1 : ℤ) := by simp
  rw [s, map_smul, mu_single_single, mu_one h0]

variable (𝓑 h)

def G (_ : Based R B) (_ : B → ℤ) : Type := B →₀ ℤ

instance : AddCommGroup (G 𝓑 h) := inferInstanceAs (AddCommGroup (B →₀ ℤ))

variable {𝓑 h}

@[reducible] def ringG (hf : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → h e ≤ h a + h c) (h0 : h 𝓑.o = 0) :
    CommRing (G 𝓑 h) :=
  { (inferInstance : AddCommGroup (G 𝓑 h)) with
    mul := fun x y => mu 𝓑 h x y
    one := (Finsupp.single 𝓑.o 1 : B →₀ ℤ)
    left_distrib := fun x y z => map_add (mu 𝓑 h x) y z
    right_distrib := fun x y z => LinearMap.congr_fun (map_add (mu 𝓑 h) x y) z
    zero_mul := fun x => LinearMap.congr_fun (map_zero (mu 𝓑 h)) x
    mul_zero := fun x => map_zero (mu 𝓑 h x)
    mul_assoc := fun x y z => mu_assoc hf x y z
    one_mul := fun x => one_mu h0 x
    mul_one := fun x => (mu_comm 𝓑 h _ _).trans (one_mu h0 x)
    mul_comm := fun x y => mu_comm 𝓑 h x y }

theorem exists_based (hf : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → h e ≤ h a + h c) (h0 : h 𝓑.o = 0) :
    ∃ (R' : Type) (_ : CommRing R') (𝓑' : Based R' B), 𝓑'.o = 𝓑.o ∧ ∀ a c e,
      𝓑'.b.repr (𝓑'.b a * 𝓑'.b c) e = if h e = h a + h c then 𝓑.b.repr (𝓑.b a * 𝓑.b c) e else 0 := by
  let _ := ringG hf h0
  let e0 : G 𝓑 h ≃+ (B →₀ ℤ) :=
    { toFun := fun x => x, invFun := fun x => x, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl }
  let bs : Module.Basis B ℤ (G 𝓑 h) := Module.Basis.ofRepr e0.toIntLinearEquiv
  have hm : ∀ a c, bs.repr (bs a * bs c) = t 𝓑 h a c := fun a c => mu_single_single 𝓑 h a c
  refine ⟨G 𝓑 h, ringG hf h0, ⟨bs, 𝓑.o, rfl, fun a c e => ?_⟩, rfl, fun a c e => ?_⟩
  · rw [hm, t_apply]
    split_ifs
    · exact 𝓑.pos a c e
    · exact le_rfl
  · exact (congrArg (· e) (hm a c)).trans (t_apply 𝓑 h a c e)
end SchurFunctorLifts.LL.BasedRingExistence
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL

theorem gr (h0 : LevelHeightBasicFacts) : TopPartsRing := by
  intro n L x
  obtain ⟨h1, h2, -⟩ := h0 n L x
  refine BasedRingExistence.exists_based (𝓑 := L.𝓑) (h := L.h x) (fun a c e hne => h1 a c e ?_) ?_
  · have := L.𝓑.pos a c e
    simp only [Lv0.N]
    omega
  · obtain ⟨⟨w, hw, hx⟩, -⟩ := h2 L.𝓑.o
    have hw0 : w = 0 := by
      by_contra hne
      apply hw
      simp [Lv0.bt, L.𝓑.bo, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hne]
    rw [← hx, hw0]
    rfl

end SchurFunctorLifts.LL
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.LevelTopWeight
variable {n : ℕ}

def tp (x : Fin n) (k : ℤ) : IntLaurentPolynomialRing n →+ IntLaurentPolynomialRing n where
  toFun f := f.coeff.sum fun w c => if w x = k then c • laurentMonomial₃ (w - k • er x) else 0
  map_zero' := by simp
  map_add' f g := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by intro w; split_ifs <;> simp)
      (by intro w a b; split_ifs <;> simp [add_smul])

theorem unitVector_self (x : Fin n) : er x x = 1 := by simp [er]

theorem coeff_smul_laurentMonomial (c : ℤ) (w : W n) : (c • laurentMonomial₃ w : IntLaurentPolynomialRing n).coeff = Finsupp.single w c := by
  simp [laurentMonomial₃, AddMonoidAlgebra.smul_single]

theorem levelPart_smul_monomial (x : Fin n) (k c : ℤ) (w : W n) :
    tp x k (c • laurentMonomial₃ w) = if w x = k then c • laurentMonomial₃ (w - k • er x) else 0 := by
  show ((c • laurentMonomial₃ w : IntLaurentPolynomialRing n).coeff).sum (fun w' c' => if w' x = k then c' • laurentMonomial₃ (w' - k • er x) else 0) = _
  rw [coeff_smul_laurentMonomial, Finsupp.sum_single_index]
  split_ifs <;> simp

theorem levelPart_monomial (x : Fin n) (k : ℤ) (w : W n) :
    tp x k (laurentMonomial₃ w) = if w x = k then laurentMonomial₃ (w - k • er x) else 0 := by
  have := levelPart_smul_monomial x k 1 w
  simpa using this

theorem coeff_topPart (x : Fin n) (k : ℤ) (f : IntLaurentPolynomialRing n) (d : W n) :
    (tp x k f).coeff d = if d x = 0 then f.coeff (d + k • er x) else 0 := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simp
  | hadd f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | hm w c =>
    rw [levelPart_smul_monomial]
    by_cases hw : w x = k
    · rw [if_pos hw, coeff_smul_laurentMonomial]
      by_cases hd : d x = 0
      · rw [if_pos hd, coeff_smul_laurentMonomial, Finsupp.single_apply, Finsupp.single_apply]
        have : (w - k • er x = d) ↔ (w = d + k • er x) := by
          constructor
          · intro h; rw [← h]; simp
          · intro h; rw [h]; simp
        simp only [this]
      · rw [if_neg hd, Finsupp.single_apply, if_neg]
        intro h
        apply hd
        rw [← h]
        simp [unitVector_self, hw]
    · rw [if_neg hw]
      by_cases hd : d x = 0
      · rw [if_pos hd, coeff_smul_laurentMonomial, Finsupp.single_apply, if_neg]
        · simp
        · intro h
          apply hw
          rw [h]
          simp [unitVector_self, hd]
      · simp [hd]

theorem levelPart_eq_zero_of_lt (x : Fin n) (k : ℤ) (f : IntLaurentPolynomialRing n) (h : ∀ w, f.coeff w ≠ 0 → w x < k) : tp x k f = 0 := by
  ext d
  rw [coeff_topPart]
  split_ifs with hd
  · by_contra hc
    have := h _ hc
    simp [unitVector_self, hd] at this
  · simp

theorem topPart_monomial_mul_monomial (x : Fin n) (k l : ℤ) (a b : ℤ) (w v : W n) (hw : w x ≤ k) (hv : v x ≤ l) :
    tp x (k + l) ((a • laurentMonomial₃ w) * (b • laurentMonomial₃ v)) = tp x k (a • laurentMonomial₃ w) * tp x l (b • laurentMonomial₃ v) := by
  have e : (a • laurentMonomial₃ w) * (b • laurentMonomial₃ v) = (a * b) • laurentMonomial₃ (w + v) := by
    rw [laurentMonomial_add, smul_mul_smul_comm]
  rw [e, levelPart_smul_monomial, levelPart_smul_monomial, levelPart_smul_monomial]
  by_cases h1 : w x = k
  · by_cases h2 : v x = l
    · have h3 : (w + v) x = k + l := by simp [h1, h2]
      rw [if_pos h1, if_pos h2, if_pos h3, smul_mul_smul_comm, ← laurentMonomial_add]
      congr 2
      rw [add_smul]
      abel
    · have h3 : (w + v) x ≠ k + l := by simp only [Pi.add_apply]; omega
      rw [if_neg h2, if_neg h3, mul_zero]
  · have h3 : (w + v) x ≠ k + l := by simp only [Pi.add_apply]; omega
    rw [if_neg h1, if_neg h3, zero_mul]

theorem levelPart_sum_mul_sum (x : Fin n) (k l : ℤ) (s t : Finset (W n)) (a b : W n → ℤ)
    (hs : ∀ w ∈ s, w x ≤ k) (ht : ∀ v ∈ t, v x ≤ l) :
    tp x (k + l) ((∑ w ∈ s, a w • laurentMonomial₃ w) * ∑ v ∈ t, b v • laurentMonomial₃ v) =
      tp x k (∑ w ∈ s, a w • laurentMonomial₃ w) * tp x l (∑ v ∈ t, b v • laurentMonomial₃ v) := by
  rw [Finset.sum_mul_sum, map_sum, map_sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun v hv => topPart_monomial_mul_monomial x k l _ _ w v (hs w hw) (ht v hv)

theorem topPart_mul (x : Fin n) (k l : ℤ) (f g : IntLaurentPolynomialRing n) (hf : ∀ w, f.coeff w ≠ 0 → w x ≤ k)
    (hg : ∀ w, g.coeff w ≠ 0 → w x ≤ l) : tp x (k + l) (f * g) = tp x k f * tp x l g := by
  have ef : f = ∑ w ∈ f.coeff.support, f.coeff w • laurentMonomial₃ w := eq_sum_smul_laurentMonomial f
  have eg : g = ∑ w ∈ g.coeff.support, g.coeff w • laurentMonomial₃ w := eq_sum_smul_laurentMonomial g
  have := levelPart_sum_mul_sum x k l f.coeff.support g.coeff.support f.coeff g.coeff
    (fun w hw => hf w (Finsupp.mem_support_iff.1 hw)) (fun w hw => hg w (Finsupp.mem_support_iff.1 hw))
  rwa [← ef, ← eg] at this

theorem topPart_one (x : Fin n) : tp x 0 (1 : IntLaurentPolynomialRing n) = 1 := by
  have := levelPart_monomial x 0 (0 : W n)
  simpa using this

theorem levelPart_zero_bar_variableSum (x : Fin n) (I : Finset (Fin n)) (hx : x ∈ I) :
    tp x 0 (bar (∑ i ∈ I, laurentMonomial₃ (er i))) = bar (∑ i ∈ I.erase x, laurentMonomial₃ (er i)) := by
  rw [← Finset.add_sum_erase I _ hx, map_add, map_add, bar_laurentMonomial, levelPart_monomial, if_neg (by simp [unitVector_self]), zero_add,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ x := Finset.ne_of_mem_erase hi
  rw [bar_laurentMonomial, levelPart_monomial, if_pos (by simp [er, hne.symm])]
  simp

end SchurFunctorLifts.LL.LevelTopWeight
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.LevelTopWeight
variable {n : ℕ}

theorem eq_sum_repr_smul_basis {R B : Type} [CommRing R] (b : Module.Basis B ℤ R) (u : R) :
    u = (b.repr u).sum fun e m => m • b e := by
  have := b.linearCombination_repr u
  rw [Finsupp.linearCombination_apply] at this
  exact this.symm

theorem sum_filt {B M : Type} [AddCommMonoid M] (f g : B →₀ ℤ) (P : B → Prop) [DecidablePred P]
    (hfg : ∀ e, f e = if P e then g e else 0) (F : B → ℤ → M) (hF0 : ∀ e, F e 0 = 0) :
    f.sum F = g.sum fun e m => if P e then F e m else 0 := by
  have hs : f.support ⊆ g.support := by
    intro e he
    rw [Finsupp.mem_support_iff] at he ⊢
    rw [hfg] at he
    split_ifs at he
    · exact he
    · exact absurd rfl he
  rw [Finsupp.sum_of_support_subset f hs F (fun e _ => hF0 e)]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hfg]
  by_cases hP : P e <;> simp [hP, hF0]

theorem mkHom {R S B : Type} [CommRing R] [CommRing S] (b : Module.Basis B ℤ R) (f : B → S) (o : B)
    (ho : b o = 1) (h1 : f o = 1) (hm : ∀ a c, ((b.repr (b a * b c)).sum fun e m => m • f e) = f a * f c) :
    ∃ τ : R →+* S, ∀ a, τ (b a) = f a := by
  let l : R →ₗ[ℤ] S := b.constr ℤ f
  have hl : ∀ a, l (b a) = f a := fun a => b.constr_basis ℤ f a
  have hB : (LinearMap.mul ℤ R).compr₂ l = (LinearMap.mul ℤ S).compl₁₂ l l := by
    refine LinearMap.ext_basis b b fun a c => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply', hl]
    rw [← hm, b.constr_apply]
  refine ⟨{ toFun := l, map_one' := ?_, map_mul' := ?_, map_zero' := l.map_zero, map_add' := l.map_add }, hl⟩
  · show l 1 = 1
    rw [← ho, hl, h1]
  · intro u v
    have := LinearMap.congr_fun₂ hB u v
    simpa using this

section
variable (L : Lv0 n) (x : Fin n)

theorem weightMult_ne_zero_iff_coeff_ne_zero (a : L.B) (w : W n) : L.bt a w ≠ 0 ↔ (L.β (L.𝓑.b a)).coeff w ≠ 0 := by
  have := (L.βn a).1 w
  unfold Lv0.bt
  omega

theorem deg (h0 : LevelHeightBasicFacts) (a : L.B) (w : W n) (hw : (L.β (L.𝓑.b a)).coeff w ≠ 0) : w x ≤ L.h x a :=
  ((h0 n L x).2.1 a).2 w ((weightMult_ne_zero_iff_coeff_ne_zero L a w).2 hw)

theorem h_o (h0 : LevelHeightBasicFacts) : L.h x L.𝓑.o = 0 := by
  obtain ⟨w, hw, hwx⟩ := ((h0 n L x).2.1 L.𝓑.o).1
  rw [weightMult_ne_zero_iff_coeff_ne_zero, L.𝓑.bo, map_one, ← laurentMonomial_zero₄, coeff_laurentMonomial] at hw
  have : w = 0 := by
    by_contra h
    exact hw (if_neg (Ne.symm h))
  rw [← hwx, this]
  rfl

theorem topPart_eq_zero_of_height_lt (h0 : LevelHeightBasicFacts) (a : L.B) (k : ℤ) (hk : L.h x a < k) : tp x k (L.β (L.𝓑.b a)) = 0 :=
  levelPart_eq_zero_of_lt x k _ fun w hw => lt_of_le_of_lt (deg L x h0 a w hw) hk

theorem exTau (h0 : LevelHeightBasicFacts) {R₁ : Type} [CommRing R₁] (𝓑₁ : Based R₁ L.B) (ho : 𝓑₁.o = L.𝓑.o)
    (hr : ∀ a c e, 𝓑₁.b.repr (𝓑₁.b a * 𝓑₁.b c) e =
      if L.h x e = L.h x a + L.h x c then L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c) e else 0) :
    ∃ τ : R₁ →+* IntLaurentPolynomialRing n, ∀ a, τ (𝓑₁.b a) = tp x (L.h x a) (L.β (L.𝓑.b a)) := by
  refine mkHom 𝓑₁.b _ 𝓑₁.o 𝓑₁.bo ?_ fun a c => ?_
  · rw [ho, h_o L x h0, L.𝓑.bo, map_one, topPart_one]
  · rw [sum_filt _ _ (fun e => L.h x e = L.h x a + L.h x c) (hr a c)
        (fun e m => m • tp x (L.h x e) (L.β (L.𝓑.b e))) (fun e => zero_smul _ _),
      ← topPart_mul x _ _ _ _ (deg L x h0 a) (deg L x h0 c), ← map_mul L.β]
    conv_rhs => rw [eq_sum_repr_smul_basis L.𝓑.b (L.𝓑.b a * L.𝓑.b c)]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun e he => ?_
    rw [map_zsmul, map_zsmul]
    split_ifs with h
    · rw [h]
    · have hpos := L.𝓑.pos a c e
      have hne := Finsupp.mem_support_iff.1 he
      have hN : 0 < L.N a c e := by unfold Lv0.N; omega
      have hle := (h0 n L x).1 a c e hN
      rw [topPart_eq_zero_of_height_lt L x h0 e _ (lt_of_le_of_ne hle h), smul_zero]
end
end SchurFunctorLifts.LL.LevelTopWeight
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.LevelTopWeight
variable {n : ℕ}

section
variable (L : Lv0 n) (x : Fin n)

theorem nn_levelPart_basis (a : L.B) (k : ℤ) : HasNonnegCoeffs (tp x k (L.β (L.𝓑.b a))) := fun d => by
  rw [coeff_topPart]
  split_ifs
  · exact (L.βn a).1 _
  · exact le_refl 0

theorem topPart_height_ne_zero (h0 : LevelHeightBasicFacts) (a : L.B) : tp x (L.h x a) (L.β (L.𝓑.b a)) ≠ 0 := by
  obtain ⟨w, hw, hwx⟩ := ((h0 n L x).2.1 a).1
  intro h
  have := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff (w - L.h x a • er x)) h
  simp only [coeff_topPart] at this
  rw [if_pos (by simp [unitVector_self, hwx]), sub_add_cancel] at this
  exact (weightMult_ne_zero_iff_coeff_ne_zero L a w).1 hw this

theorem levelPart_basis_eq_one (y : L.B) (hx : x ∈ L.I) (hy1 : L.bt y (er x) = 1) (hyh : L.h x y = 1)
    (hyd : ∀ d, L.bt y d ≤ if ∃ i ∈ L.I, d = er i then 1 else 0) : tp x (L.h x y) (L.β (L.𝓑.b y)) = 1 := by
  ext d
  rw [coeff_topPart, hyh, one_smul, ← laurentMonomial_zero₄, coeff_laurentMonomial]
  have hc := fun w => (L.βn y).1 w
  by_cases hd0 : d = 0
  · subst hd0
    rw [if_pos (by rfl), if_pos rfl, zero_add]
    unfold Lv0.bt at hy1
    have := hc (er x)
    omega
  · rw [if_neg (Ne.symm hd0)]
    split_ifs with hdx
    · have h2 := hyd (d + er x)
      rw [if_neg] at h2
      · have := hc (d + er x)
        unfold Lv0.bt at h2
        omega
      · rintro ⟨i, _, hi⟩
        have hix := congrFun hi x
        have hi' : i = x := by
          by_contra hne
          simp [er, hdx, unitVector_self, Pi.single_apply, Ne.symm hne] at hix
        subst hi'
        apply hd0
        simpa using hi
    · rfl
end
end SchurFunctorLifts.LL.LevelTopWeight
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL

theorem stepEx (h0 : LevelHeightBasicFacts) (h1 : TopPartsRing) (h2 : ChainQuotientBased) : StepEx := by
  intro n L x y hx hy hy1 hyh hyd
  obtain ⟨R₁, i₁, 𝓑₁, ho, hr⟩ := h1 n L x
  obtain ⟨τ, hτ⟩ := LevelTopWeight.exTau L x h0 𝓑₁ ho hr
  have hgr : ∀ a c e, 𝓑₁.b.repr (𝓑₁.b a * 𝓑₁.b c) e ≠ 0 → L.h x e = L.h x a + L.h x c := by
    intro a c e he
    rw [hr] at he
    split_ifs at he with h
    · exact h
    · exact absurd rfl he
  have hτn : ∀ a, HasNonnegCoeffs (τ (𝓑₁.b a)) ∧ τ (𝓑₁.b a) ≠ 0 := fun a => by
    rw [hτ]
    exact ⟨LevelTopWeight.nn_levelPart_basis L x a _, LevelTopWeight.topPart_height_ne_zero L x h0 a⟩
  have hτy : τ (𝓑₁.b y) = 1 := by
    rw [hτ]
    exact LevelTopWeight.levelPart_basis_eq_one L x y hx hy1 hyh hyd
  obtain ⟨R', B', i', 𝓑', q, τ', rep, hqy, hqp, hτq, hτ'n, hrep, hprod⟩ :=
    h2 n R₁ L.B 𝓑₁ (L.h x) τ y hgr hτn hyh hτy
  have hP1 : ∀ c, 0 ≤ 𝓑'.b.repr ((L.𝓑.b.repr L.p).sum fun e m =>
      if L.h x e = 0 then m • q (𝓑₁.b e) else 0) c := by
    intro c
    simp only [Finsupp.sum, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_nonneg fun e _ => ?_
    split_ifs
    · rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (L.pp e) (hqp e c)
    · simp
  have hβp : L.β L.p = (L.𝓑.b.repr L.p).sum fun e m => m • L.β (L.𝓑.b e) := by
    conv_lhs => rw [LevelTopWeight.eq_sum_repr_smul_basis L.𝓑.b L.p]
    rw [map_finsuppSum]
    simp only [map_zsmul]
  have hP2 : τ' ((L.𝓑.b.repr L.p).sum fun e m => if L.h x e = 0 then m • q (𝓑₁.b e) else 0) =
      bar (∑ i ∈ L.I.erase x, laurentMonomial₃ (er i)) := by
    rw [← LevelTopWeight.levelPart_zero_bar_variableSum x L.I hx, ← L.βp, hβp, map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun e he => ?_
    rw [map_zsmul]
    split_ifs with h
    · rw [map_zsmul, hτq, hτ, h]
    · have hpos := L.pp e
      have hne := Finsupp.mem_support_iff.1 he
      have hT : 0 < L.T e L.𝓑.o := by
        unfold Lv0.T
        rw [L.𝓑.bo, mul_one]
        omega
      have hle := (h0 n L x).2.2.2.2.1 e L.𝓑.o hT
      rw [LevelTopWeight.h_o L x h0] at hle
      rw [map_zero, LevelTopWeight.topPart_eq_zero_of_height_lt L x h0 e 0 (lt_of_le_of_ne hle h), smul_zero]
  have hI : ∀ a w, (τ' (𝓑'.b a)).coeff w ≠ 0 → ∀ i ∉ L.I.erase x, w i = 0 := by
    intro a w hw i hi
    obtain ⟨j, -, hj2, -⟩ := (hrep a).exists
    rw [← hj2, hτq, hτ, LevelTopWeight.coeff_topPart] at hw
    split_ifs at hw with hwx
    · by_cases hix : i = x
      · rw [hix]
        exact hwx
      · have hiI : i ∉ L.I := fun h => hi (Finset.mem_erase.2 ⟨hix, h⟩)
        have := L.βI _ _ hw i hiI
        simpa [er, Pi.single_apply, hix] using this
    · exact absurd rfl hw
  let L' : Lv0 n := ⟨R', B', i', 𝓑', τ', L.I.erase x,
    (L.𝓑.b.repr L.p).sum fun e m => if L.h x e = 0 then m • q (𝓑₁.b e) else 0, hP1, hP2, hτ'n, hI⟩
  refine ⟨L', ⟨x, y, rep, fun a => q (𝓑₁.b a)⟩, rfl, rfl, ?_⟩
  exact {
    xI := hx
    I' := rfl
    one_le_T_unit := hy
    yx := (LevelTopWeight.weightMult_ne_zero_iff_coeff_ne_zero L y (er x)).1 (by omega)
    hy := hyh
    clp := fun a c => hqp a c
    top := by
      intro a d hd
      show (τ' (q (𝓑₁.b a))).coeff d = _
      rw [hτq, hτ, LevelTopWeight.coeff_topPart, if_pos hd]
    repl := by
      intro c
      filter_upwards [hrep c] with j hj
      obtain ⟨hj1, hj2, hj3⟩ := hj
      refine ⟨hj1, hj2, fun w hw => ?_⟩
      show (L.𝓑.b.repr (L.𝓑.b y * L.𝓑.b (rep c j)) w).toNat = _
      have := hr y (rep c j) w
      rw [if_pos (by rw [hw, hyh, hj1]; ring), hj3, 𝓑₁.b.repr_self] at this
      rw [← this]
      by_cases h : w = rep c (j + 1)
      · simp [h]
      · simp [h, Finsupp.single_apply, Ne.symm h]
    clmul := by
      intro a c
      show q (𝓑₁.b a) * q (𝓑₁.b c) = _
      rw [← map_mul, LevelTopWeight.eq_sum_repr_smul_basis 𝓑₁.b (𝓑₁.b a * 𝓑₁.b c), map_finsuppSum]
      simp only [map_zsmul]
      exact LevelTopWeight.sum_filt _ _ (fun e => L.h x e = L.h x a + L.h x c) (hr a c)
        (fun e m => m • q (𝓑₁.b e)) (fun e => zero_smul _ _)
    clo := by
      show q (𝓑₁.b L.𝓑.o) = 1
      rw [← ho, 𝓑₁.bo, map_one]
    classStepElementEqOne := hqy
    pcl := rfl
    prod := by
      intro a' b
      filter_upwards [hprod a' b, hrep a'] with j hj hj'
      intro w hw
      show ((L.𝓑.b.repr (L.𝓑.b (rep a' j) * L.𝓑.b b) w).toNat : ℤ) = _
      have := hr (rep a' j) b w
      rw [if_pos (by rw [hw, hj'.1])] at this
      rw [Int.toNat_of_nonneg (L.𝓑.pos _ _ _), ← this, hj, map_finsuppSum, Finsupp.sum_apply]
      refine Finsupp.sum_congr fun c _ => ?_
      rw [map_zsmul, 𝓑₁.b.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
      split_ifs <;> simp }

end SchurFunctorLifts.LL

end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace FiniteSumExpansion
variable {n : ℕ}

theorem laurent_coeff_finset_sum₂ {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (w : W n) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

theorem expand {R B : Type} [CommRing R] (b : Module.Basis B ℤ R) (x : R) :
    x = ∑ c ∈ (b.repr x).support, b.repr x c • b c := by
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply]; rfl

theorem rmul {R B : Type} [CommRing R] (𝓑 : Based R B) (x y : R) (w : B) :
    𝓑.b.repr (x * y) w = ∑ e ∈ (𝓑.b.repr x).support, 𝓑.b.repr x e * 𝓑.b.repr (𝓑.b e * y) w := by
  conv_lhs => rw [expand 𝓑.b x]
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem cfL (L : Lv0 n) (x : L.R) (w : W n) : (L.β x).coeff w =
    ∑ e ∈ (L.𝓑.b.repr x).support, L.𝓑.b.repr x e * (L.β (L.𝓑.b e)).coeff w := by
  conv_lhs => rw [expand L.𝓑.b x]
  rw [map_sum, laurent_coeff_finset_sum₂]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

theorem weightMult_cast_eq_coeff (L : Lv0 n) (a : L.B) (d : W n) : (L.bt a d : ℤ) = (L.β (L.𝓑.b a)).coeff d :=
  Int.toNat_of_nonneg ((L.βn a).1 d)

theorem pnn (L : Lv0 n) (c a : L.B) : 0 ≤ L.𝓑.b.repr (L.p * L.𝓑.b c) a := by
  rw [rmul]; exact Finset.sum_nonneg fun e _ => mul_nonneg (L.pp e) (L.𝓑.pos _ _ _)

theorem hp0 (h0 : LevelHeightBasicFacts) (L : Lv0 n) (x : Fin n) (e : L.B) (he : e ∈ (L.𝓑.b.repr L.p).support) :
    L.h x e ≤ 0 := by
  obtain ⟨w, hw, hwx⟩ := ((h0 n L x).2.1 e).1
  have hc : 0 < (L.β (L.𝓑.b e)).coeff w := by unfold Lv0.bt at hw; omega
  have hm : 0 < L.𝓑.b.repr L.p e := lt_of_le_of_ne (L.pp e) (Ne.symm (Finsupp.mem_support_iff.1 he))
  have h1 : 0 < (L.β L.p).coeff w := by
    rw [cfL]
    exact lt_of_lt_of_le (mul_pos hm hc) (Finset.single_le_sum
      (f := fun e => L.𝓑.b.repr L.p e * (L.β (L.𝓑.b e)).coeff w)
      (fun e' _ => mul_nonneg (L.pp e') ((L.βn e').1 w)) he)
  rw [L.βp, coeff_bar, laurent_coeff_finset_sum₂] at h1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
  rw [coeff_laurentMonomial] at hi
  have hi' : er i = -w := by
    by_contra hh; exact hi (if_neg hh)
  have : w x = -(er i x) := by rw [hi']; simp
  rw [← hwx, this]
  unfold er; rw [Pi.single_apply]; split_ifs <;> omega

variable {L L' : Lv0 n} (S : PreLevelTowerStep L L')

theorem rep_ne (h : S.Ok) {c c' : L'.B} (hc : c ≠ c') : ∀ᶠ j in atTop, S.rep c j ≠ S.rep c' j := by
  filter_upwards [h.repl c, h.repl c'] with j h1 h2 he
  apply hc; apply L'.𝓑.b.injective; rw [← h1.2.1, ← h2.2.1, he]

theorem pick (h : S.Ok) (f : L'.B →₀ ℤ) (s : L'.B) : ∀ᶠ j in atTop,
    (f.sum fun c m => if S.rep c j = S.rep s j then m else 0) = f s := by
  have hall : ∀ᶠ j in atTop, ∀ c ∈ f.support, c ≠ s → S.rep c j ≠ S.rep s j :=
    (Filter.eventually_all_finset _).2 fun c _ => by
      by_cases hc : c = s
      · exact Filter.Eventually.of_forall fun _ h' => absurd hc h'
      · filter_upwards [rep_ne S h hc] with j hj _ using hj
  filter_upwards [hall] with j hj
  unfold Finsupp.sum
  rw [Finset.sum_eq_single s]
  · simp
  · intro c hc hcs; simp [hj c hc hcs]
  · intro hs; rw [Finsupp.notMem_support_iff] at hs; simp [hs]

theorem sh (k : ℤ) {P : ℤ → Prop} (hP : ∀ᶠ j in atTop, P j) : ∀ᶠ j in atTop, P (j + k) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hP
  exact Filter.eventually_atTop.2 ⟨N - k, fun j hj => hN _ (by omega)⟩

theorem c4 (h : S.Ok) (hy : L.h S.x S.y = 1) (a : L.B) : S.cl a = (L.𝓑.b.repr (L.𝓑.b S.y * L.𝓑.b a)).sum
    fun e m => if L.h S.x e = L.h S.x a + 1 then m • S.cl e else 0 := by
  have := h.clmul S.y a
  rw [h.classStepElementEqOne, one_mul] at this
  rw [this, hy]; simp only [add_comm (1 : ℤ) (L.h S.x a)]

theorem c6 (h : S.Ok) (a : L.B) (d : W n) (hd : d S.x = 0) :
    (L.bt a (d + L.h S.x a • er S.x) : ℤ) =
      ∑ c ∈ (L'.𝓑.b.repr (S.cl a)).support, (S.classMultiplicity₂ a c : ℤ) * L'.bt c d := by
  rw [weightMult_cast_eq_coeff, ← h.top a d hd, cfL]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [weightMult_cast_eq_coeff, PreLevelTowerStep.classMultiplicity₂, Int.toNat_of_nonneg (h.clp a c)]

theorem c5 (h : S.Ok) (a : L.B) (c : L'.B) (d : W n) (hd : d S.x = 0) :
    S.classMultiplicity₂ a c * L'.bt c d ≤ L.bt a (d + L.h S.x a • er S.x) := by
  by_cases hc : c ∈ (L'.𝓑.b.repr (S.cl a)).support
  · have h2 : ((S.classMultiplicity₂ a c * L'.bt c d : ℕ) : ℤ) ≤ L.bt a (d + L.h S.x a • er S.x) := by
      rw [c6 S h a d hd]; push_cast
      exact Finset.single_le_sum (f := fun c => (S.classMultiplicity₂ a c : ℤ) * L'.bt c d) (fun _ _ => by positivity) hc
    exact_mod_cast h2
  · rw [Finsupp.notMem_support_iff] at hc
    simp [PreLevelTowerStep.classMultiplicity₂, hc]

theorem c7 (h : S.Ok) (a' s' : L'.B) (b : L.B) (hp : 0 < L'.𝓑.b.repr (L'.𝓑.b a' * S.cl b) s') :
    ∀ᶠ j in atTop, 0 < L.N (S.rep a' j) b (S.rep s' (j + L.h S.x b)) := by
  have e1 := sh (L.h S.x b) (pick S h (L'.𝓑.b.repr (L'.𝓑.b a' * S.cl b)) s')
  have e2 := sh (L.h S.x b) (h.repl s')
  filter_upwards [h.prod a' b, e1, e2] with j hj h1 h2
  have := hj _ h2.1
  rw [h1] at this
  omega

end FiniteSumExpansion
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace FiniteSumExpansion
variable {n : ℕ} {L L' : Lv0 n} (S : PreLevelTowerStep L L')

theorem repr_p_mul_eq_sum (h : S.Ok) (z : L'.R) (e : L'.B) : L'.𝓑.b.repr (L'.p * z) e =
    ∑ e0 ∈ (L.𝓑.b.repr L.p).support,
      if L.h S.x e0 = 0 then L.𝓑.b.repr L.p e0 * L'.𝓑.b.repr (S.cl e0 * z) e else 0 := by
  rw [h.pcl]; unfold Finsupp.sum
  rw [Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun e0 _ => ?_
  beta_reduce
  by_cases hz : L.h S.x e0 = 0
  · rw [if_pos hz, if_pos hz, smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · rw [if_neg hz, if_neg hz, zero_mul, map_zero, Finsupp.zero_apply]

theorem repr_cl_mul_cl_eq_sum (h : S.Ok) (a c : L.B) (e : L'.B) : L'.𝓑.b.repr (S.cl a * S.cl c) e =
    ∑ w ∈ (L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c)).support,
      if L.h S.x w = L.h S.x a + L.h S.x c then
        L.𝓑.b.repr (L.𝓑.b a * L.𝓑.b c) w * L'.𝓑.b.repr (S.cl w) e else 0 := by
  rw [h.clmul]; unfold Finsupp.sum
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  beta_reduce
  by_cases hw : L.h S.x w = L.h S.x a + L.h S.x c
  · rw [if_pos hw, if_pos hw, map_smul, Finsupp.smul_apply, smul_eq_mul]
  · rw [if_neg hw, if_neg hw, map_zero, Finsupp.zero_apply]

theorem c1 (h0 : LevelHeightBasicFacts) (h : S.Ok) (a c : L'.B) :
    ∀ᶠ j in atTop, L'.T a c = L.T (S.rep a j) (S.rep c j) := by
  have hall : ∀ᶠ j in atTop, ∀ e0 ∈ (L.𝓑.b.repr L.p).support,
      L.𝓑.b.repr L.p e0 * L.𝓑.b.repr (L.𝓑.b e0 * L.𝓑.b (S.rep c j)) (S.rep a j) =
      if L.h S.x e0 = 0 then L.𝓑.b.repr L.p e0 * L'.𝓑.b.repr (S.cl e0 * L'.𝓑.b c) a else 0 := by
    refine (Filter.eventually_all_finset _).2 fun e0 he0 => ?_
    by_cases hz : L.h S.x e0 = 0
    · filter_upwards [h.prod c e0, h.repl a, pick S h (L'.𝓑.b.repr (L'.𝓑.b c * S.cl e0)) a]
        with j hj ha hpk
      have := hj (S.rep a j) (by rw [ha.1, hz, add_zero])
      rw [hz, add_zero] at this
      rw [if_pos hz, mul_comm (L.𝓑.b e0), mul_comm (S.cl e0), ← hpk, ← this]
      unfold Lv0.N; rw [Int.toNat_of_nonneg (L.𝓑.pos _ _ _)]
    · filter_upwards [h.repl a, h.repl c] with j ha hc
      rw [if_neg hz]
      have : L.𝓑.b.repr (L.𝓑.b e0 * L.𝓑.b (S.rep c j)) (S.rep a j) = 0 := by
        by_contra hne
        have hpos : 0 < L.N e0 (S.rep c j) (S.rep a j) := by
          unfold Lv0.N; have := L.𝓑.pos e0 (S.rep c j) (S.rep a j); omega
        have h1 := (h0 n L S.x).1 _ _ _ hpos
        have h2 := hp0 h0 L S.x e0 he0
        have h3 := ha.1
        have h4 := hc.1
        omega
      rw [this, mul_zero]
  filter_upwards [hall] with j hj
  unfold Lv0.T
  congr 1
  rw [repr_p_mul_eq_sum S h, rmul L.𝓑]
  exact (Finset.sum_congr rfl hj).symm

theorem c2 (h0 : LevelHeightBasicFacts) (h : S.Ok) (a c : L.B) (hh : L.h S.x c = L.h S.x a) (e : L'.B) :
    L.T a c * S.classMultiplicity₂ a e ≤ ∑ c' ∈ (L'.𝓑.b.repr (S.cl c)).support, S.classMultiplicity₂ c c' * L'.T e c' := by
  have key : (L.T a c : ℤ) * S.classMultiplicity₂ a e ≤
      ∑ c' ∈ (L'.𝓑.b.repr (S.cl c)).support, (S.classMultiplicity₂ c c' : ℤ) * L'.T e c' := by
    have r1 : ∑ c' ∈ (L'.𝓑.b.repr (S.cl c)).support, (S.classMultiplicity₂ c c' : ℤ) * L'.T e c' =
        L'.𝓑.b.repr (L'.p * S.cl c) e := by
      rw [mul_comm, rmul]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [PreLevelTowerStep.classMultiplicity₂, Lv0.T, Int.toNat_of_nonneg (h.clp c c'), Int.toNat_of_nonneg (pnn L' _ _),
        mul_comm (L'.𝓑.b c')]
    rw [r1, repr_p_mul_eq_sum S h, Lv0.T, Int.toNat_of_nonneg (pnn L _ _), rmul L.𝓑, Finset.sum_mul]
    refine Finset.sum_le_sum fun e0 he0 => ?_
    have m0 : 0 ≤ L.𝓑.b.repr L.p e0 := L.pp e0
    have nn : ∀ w ∈ (L.𝓑.b.repr (L.𝓑.b e0 * L.𝓑.b c)).support,
        0 ≤ (if L.h S.x w = L.h S.x e0 + L.h S.x c then
          L.𝓑.b.repr (L.𝓑.b e0 * L.𝓑.b c) w * L'.𝓑.b.repr (S.cl w) e else 0) := fun w _ => by
      split_ifs
      · exact mul_nonneg (L.𝓑.pos _ _ _) (h.clp _ _)
      · exact le_refl 0
    by_cases hz : L.h S.x e0 = 0
    · rw [if_pos hz, repr_cl_mul_cl_eq_sum S h, PreLevelTowerStep.classMultiplicity₂, Int.toNat_of_nonneg (h.clp a e), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ m0
      by_cases ha : a ∈ (L.𝓑.b.repr (L.𝓑.b e0 * L.𝓑.b c)).support
      · refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun w =>
          if L.h S.x w = L.h S.x e0 + L.h S.x c then
            L.𝓑.b.repr (L.𝓑.b e0 * L.𝓑.b c) w * L'.𝓑.b.repr (S.cl w) e else 0) nn ha)
        rw [if_pos (by rw [hz, zero_add, hh])]
      · rw [Finsupp.notMem_support_iff.1 ha, zero_mul]
        exact Finset.sum_nonneg nn
    · rw [if_neg hz]
      have : L.𝓑.b.repr (L.𝓑.b e0 * L.𝓑.b c) a = 0 := by
        by_contra hne
        have hpos : 0 < L.N e0 c a := by
          unfold Lv0.N; have := L.𝓑.pos e0 c a; omega
        have h1 := (h0 n L S.x).1 _ _ _ hpos
        have h2 := hp0 h0 L S.x e0 he0
        omega
      rw [this]; simp
  exact_mod_cast key

end FiniteSumExpansion
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL

theorem der (h0 : LevelHeightBasicFacts) : Der := fun _ _ _ S h =>
  ⟨fun a c => FiniteSumExpansion.c1 S h0 h a c, fun a c _ hh e => FiniteSumExpansion.c2 S h0 h a c hh e,
   fun _ _ hc => FiniteSumExpansion.rep_ne S h hc, fun a => FiniteSumExpansion.c4 S h h.hy a,
   fun a c d hd => FiniteSumExpansion.c5 S h a c d hd, fun a d hd => FiniteSumExpansion.c6 S h a d hd,
   fun a' s' b hp => FiniteSumExpansion.c7 S h a' s' b hp⟩

end SchurFunctorLifts.LL

end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
variable {n : ℕ}
structure LevelTower₂ (n : ℕ) where
  Λ : Lim
  L : ℕ → Lev n
  S : ∀ l, PreLevelTowerStep (L l).toLv0 (L (l + 1)).toLv0
namespace LevelTower₂
variable (t : LevelTower₂ n)
def Ok (l : ℕ) : Prop := (t.S l).Ok ∧ IsAveragedAdjacency t.Λ (t.S l)
def Up (m : ℕ) : Prop := ∀ l < m, t.Ok l
def x (l : ℕ) : Fin n := (t.S l).x
def sg (c : ∀ l, (t.L l).B) : (k l : ℕ) → (ℕ → ℤ) → (t.L l).B
  | 0, l, _ => c l
  | k + 1, l, M => (t.S l).rep (sg c k (l + 1) M) (M l)
def s (k l : ℕ) (M : ℕ → ℤ) : (t.L l).B := t.sg (fun l => (t.L l).𝓑.o) k l M
def wt (k l : ℕ) (M : ℕ → ℤ) : W n := ∑ q ∈ Ico l (l + k), M q • er (t.x q)
def Base : Prop := (t.L 0).I = univ ∧ (∀ a c, (t.L 0).Tb a c = (t.L 0).T a c) ∧
  ∀ a, ∑' c, ((t.L 0).T a c : ℝ≥0∞) ^ 2 = ∑' c, ((t.L 0).T c a : ℝ≥0∞) ^ 2
end LevelTower₂
def dl (r : ℕ) : ℕ → ℤ := Pi.single r 1
def dp : (k l : ℕ) → (ℕ → ℤ) → Filter (ℕ → ℤ)
  | 0, _, M => pure M
  | k + 1, l, M => (dp k (l + 1) M).bind fun M' => atTop.map fun j => Function.update M' l j
def D (k l : ℕ) : Filter (ℕ → ℤ) := ⨆ M, dp k l M
namespace LevelTower₂
variable (t : LevelTower₂ n)
def P (k l : ℕ) (M : ℕ → ℤ) : Prop :=
  (∀ r ∈ Ico l (l + k), 1 ≤ (t.L l).T (t.s k l M) (t.s k l (M + dl r))) ∧ (t.L l).Cov (t.s k l M)
def H (m : ℕ) : Prop := ∀ l ≤ m, ∀ᶠ M in D (m - l) l, t.P (m - l) l M
def Edge (m l : ℕ) : Prop := ∀ᶠ M in D (m - l) l, 1 ≤ (t.L l).T (t.s (m - l) l M) (t.s (m - l) l (M + dl l))
end LevelTower₂
def StepLemmas : Prop := LevelHeightBasicFacts ∧ LevelSaturationBase ∧ UnitElementCovered ∧ Der ∧ Star ∧ L3 ∧ StepL4 ∧ StepGood ∧ Pull
def DpL : Prop := (∀ k l, (D k l).NeBot) ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) → ∀ r ∈ Ico l (l + k), ∀ᶠ M in D k l, p (M + dl r)) ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) → ∀ w : ℕ → ℤ, (∀ q, w q ≠ 0 → q ∈ Ico l (l + k)) → ∀ᶠ M in D k l, p (M + w)) ∧
  (∀ k k' l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D (k + k') l, p M) ↔ ∀ᶠ M in D k' (l + k), ∀ᶠ M' in dp k l M, p M') ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D (k + 1) l, p M) ↔ ∀ᶠ M in D k (l + 1), ∀ᶠ j in atTop, p (Function.update M l j)) ∧
  (∀ k l M (p : (ℕ → ℤ) → Prop), (∀ᶠ M' in dp k l M, p M') → ∀ᶠ M' in dp k l M, ∀ q, q ∉ Ico l (l + k) → M' q = M q) ∧
  (∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D k l, p M) → ∀ a : ℕ → ℤ, ∀ᶠ M in D k l, ∀ M', (∀ q ∈ Ico l (l + k), M' q = M q) →
    (∀ q, q ∉ Ico l (l + k) → M' q = a q) → p M') ∧
  ∀ k l (p : (ℕ → ℤ) → Prop), (∀ᶠ M in D (k + 1) l, p M) → ∀ᶠ M in D (k + 1) l, ∀ i : ℕ, p (M + (i : ℤ) • dl l)
def TowerVariableSets : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m →
  (∀ l ≤ m, (t.L l).I = (t.L 0).I \ (range l).image t.x) ∧ (∀ l < m, t.x l ∈ (t.L l).I) ∧ Set.InjOn t.x (range m)
def Lat : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m → ∀ (c : ∀ l, (t.L l).B) (k l : ℕ), l + k ≤ m →
  ∀ᶠ M in D k l,
    (0 < k → (t.L l).h (t.x l) (t.sg c k l M) = M l ∧ (t.S l).cl (t.sg c k l M) = (t.L (l + 1)).𝓑.b (t.sg c (k - 1) (l + 1) M)) ∧
    (∀ d, (∀ q ∈ Ico l (l + k), d (t.x q) = 0) → (t.L l).bt (t.sg c k l M) (t.wt k l M + d) = (t.L (l + k)).bt (c (l + k)) d) ∧
    ∀ w, (t.L l).bt (t.sg c k l M) w ≠ 0 → (∀ q ∈ Ico l (l + k), w (t.x q) = M q) ∨
      ∃ r ∈ Ico l (l + k), (∀ q ∈ Ico l r, w (t.x q) = M q) ∧ w (t.x r) < M r
def GrownLatticeAdjacent : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up (m + 1) → ∀ l ≤ m,
  ∀ᶠ M in D (m - l) l, 1 ≤ (t.L l).T (t.s (m - l) l M) (t.sg (fun l => (t.S l).y) (m - l) l M)
def IndStep : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m l0 : ℕ), StepLemmas → t.Up m → l0 < m →
  (∀ᶠ M in D (m - (l0 + 1)) (l0 + 1), t.P (m - (l0 + 1)) (l0 + 1) M) → t.Edge m l0 → ∀ᶠ M in D (m - l0) l0, t.P (m - l0) l0 M
def EdgeAtBaseLevel : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m → 0 < m → t.Base → t.Edge m 0
def L6 : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m l0 : ℕ), StepLemmas → t.Up m → l0 < m → t.H l0 → ∀ l < l0,
  ∀ᶠ M in D (m - (l + 1)) (l + 1), ∃ C : ℕ, ∀ᶠ j in atTop,
    (t.L l).eb (t.s (m - l) l (Function.update M l j)) (t.wt (m - l) l (Function.update M l j) + er (t.x l0)) ≤ C
def EdgeAtIntermediateLevel : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m l0 : ℕ), StepLemmas → t.Up m → t.Base → 0 < l0 → l0 < m → t.H l0 → L6 →
  (∀ᶠ M in D (m - (l0 + 1)) (l0 + 1), t.P (m - (l0 + 1)) (l0 + 1) M) → t.Edge m l0
def BaseLevelAdjacencyFormula : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m → t.H m →
  ((∀ c, (t.L m).T (t.L m).𝓑.o c = 0) → ∀ᶠ M in D m 0, ∀ w,
    (t.L 0).T (t.s m 0 M) w = ∑ r ∈ range m, if w = t.s m 0 (M + dl r) then 1 else 0) ∧
  (t.Base → m < n → ∃ c, ∃ j ∈ (t.L m).I, 1 ≤ (t.L m).T (t.L m).𝓑.o c ∧ (t.L m).bt c (er j) ≠ 0)
end SchurFunctorLifts.LL
end
end
section
open Filter Finset
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
def L6a : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m0 : ℕ), StepLemmas → t.Up (m0 + 1) → t.H m0 → ∀ (d : W n) (p : ℕ), p ≤ m0 →
  (∀ q < p, d (t.x q) = 0) → 0 < d (t.x p) → ∀ j ≤ p, j < m0 →
  ∀ᶠ M in D (m0 - j) j, (t.L j).bt (t.s (m0 - j) j (M + dl j)) (t.wt (m0 - j) j (M + dl j) + d - er (t.x j)) =
    (t.L j).bt (t.s (m0 - j) j M) (t.wt (m0 - j) j M + d - er (t.x j))
def Ind : Prop := ∀ (n : ℕ) (t : LevelTower₂ n) (m : ℕ), StepLemmas → t.Up m → t.Base → t.H m
def Build : Prop := StepLemmas → DpL → TowerVariableSets → Lat → GrownLatticeAdjacent → LimEx → StepEx → NextLevelIdentity → L2c → BaseLevelAdjacencyFormula → Ind → LatticeTheorem
end SchurFunctorLifts.LL
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace DeepHarmonicRigidity
variable {n : ℕ}

def walkEndpoint {k : ℕ} (f : Fin k → Fin n) : W n := ∑ i, er (f i)

theorem sw_cons_eq_basisWeight_add {k : ℕ} (q : Fin n) (f : Fin k → Fin n) :
    walkEndpoint (Fin.cons q f : Fin (k + 1) → Fin n) = er q + walkEndpoint f := by
  simp [walkEndpoint, Fin.sum_univ_succ]

theorem sum_walks {k : ℕ} (S : Finset (Fin n)) (φ : (Fin (k + 1) → Fin n) → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin (k + 1) => S), φ f =
      ∑ q ∈ S, ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), φ (Fin.cons q f) := by
  calc _ = ∑ p ∈ S ×ˢ Fintype.piFinset (fun _ : Fin k => S), φ (Fin.cons p.1 p.2) := by
        refine Finset.sum_nbij' (fun f => (f 0, Fin.tail f)) (fun p => Fin.cons p.1 p.2)
          ?_ ?_ ?_ ?_ ?_
        · intro f hf
          simp only [Fintype.mem_piFinset, Finset.mem_product] at hf ⊢
          exact ⟨hf 0, fun i => hf _⟩
        · rintro ⟨q, f⟩ h
          simp only [Fintype.mem_piFinset, Finset.mem_product] at h ⊢
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using h.1
          · simpa using h.2 j
        · intro f _; simp
        · rintro ⟨q, f⟩ _; simp
        · intro f _; simp
    _ = _ := Finset.sum_product _ _ _

theorem walk_eq (S : Finset (Fin n)) (H : W n → ℝ) (a : ℝ)
    (ha : ∀ w, ∑ q ∈ S, H (w + er q) = a * H w) :
    ∀ (k : ℕ) (x : W n), ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), H (x + walkEndpoint f) = a ^ k * H x := by
  intro k
  induction k with
  | zero => intro x; simp [walkEndpoint]
  | succ k ih =>
    intro x
    rw [sum_walks]
    simp_rw [sw_cons_eq_basisWeight_add, ← add_assoc, ih, ← Finset.mul_sum, ha]
    ring

theorem walk_neg (S : Finset (Fin n)) (H : W n → ℝ) (b : ℝ)
    (hb : ∀ w, ∑ q ∈ S, H (w - er q) = b * H w) (k : ℕ) (x : W n) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), H (x - walkEndpoint f) = b ^ k * H x := by
  have h := walk_eq S (fun w => H (-w)) b (fun w => by
    simp only [neg_add']; exact hb (-w)) k (-x)
  have e : ∀ f : Fin k → Fin n, -(-x + walkEndpoint f) = x - walkEndpoint f := fun f => by abel
  simp only [e, neg_neg] at h
  exact h

theorem sw_mem_piFinset_Icc {k : ℕ} (f : Fin k → Fin n) :
    walkEndpoint f ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) k) := by
  rw [Fintype.mem_piFinset]
  intro i
  have h1 : ∀ j, 0 ≤ er (f j) i ∧ er (f j) i ≤ 1 := by
    intro j
    simp only [er, Pi.single_apply]
    split_ifs <;> norm_num
  have hs : walkEndpoint f i = ∑ j, er (f j) i := by simp [walkEndpoint, Finset.sum_apply]
  rw [Finset.mem_Icc, hs]
  refine ⟨Finset.sum_nonneg fun j _ => (h1 j).1, ?_⟩
  refine (Finset.sum_le_sum fun j _ => (h1 j).2).trans ?_
  simp

end DeepHarmonicRigidity
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace DeepHarmonicRigidity
variable {n : ℕ}

theorem ab_key (S : Finset (Fin n)) (H : W n → ℝ) (hH : ∀ w, 0 < H w) (a b : ℝ)
    (ha : ∀ w, ∑ q ∈ S, H (w + er q) = a * H w) (hb : ∀ w, ∑ q ∈ S, H (w - er q) = b * H w)
    (k : ℕ) : ((S.card : ℝ) ^ 2) ^ k ≤ (a * b) ^ k * (((k : ℝ) + 1) ^ n) ^ 2 := by
  set Ω := Fintype.piFinset (fun _ : Fin k => S) with hΩd
  set t := Fintype.piFinset (fun _ : Fin n => Finset.Icc (0 : ℤ) k) with htd
  have hΩ : (Ω.card : ℝ) = (S.card : ℝ) ^ k := by simp [Ω, Fintype.card_piFinset]
  have hI : (Finset.Icc (0 : ℤ) k).card = k + 1 := by simp
  have ht : (t.card : ℝ) = ((k : ℝ) + 1) ^ n := by simp [t, Fintype.card_piFinset, hI]
  have htot : ∑ f ∈ Ω, ∑ f' ∈ Ω, H (walkEndpoint f - walkEndpoint f') = (a * b) ^ k * H 0 := by
    simp_rw [hΩd, walk_neg S H b hb k, ← Finset.mul_sum]
    have h0 := walk_eq S H a ha k 0
    simp only [zero_add] at h0
    rw [h0]; ring
  have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ n := by positivity
  obtain ⟨y, -, hy⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Ω) (t := t)
    (f := walkEndpoint) (fun f _ => sw_mem_piFinset_Icc f) ⟨0, Fintype.mem_piFinset.2 fun _ => by simp⟩
    (b := (S.card : ℝ) ^ k / ((k : ℝ) + 1) ^ n)
    (by rw [nsmul_eq_mul, ht, hΩ, mul_div_cancel₀ _ hpos.ne'])
  set P := Ω.filter (fun f => walkEndpoint f = y) with hPd
  have hsub : P ⊆ Ω := Finset.filter_subset _ _
  have hlow : ((P.card : ℝ)) ^ 2 * H 0 ≤ (a * b) ^ k * H 0 := by
    rw [← htot]
    calc ((P.card : ℝ)) ^ 2 * H 0 = ∑ f ∈ P, ∑ f' ∈ P, H (walkEndpoint f - walkEndpoint f') := by
          rw [Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun f' hf' => by
            rw [(Finset.mem_filter.1 hf).2, (Finset.mem_filter.1 hf').2, sub_self]]
          simp [sq]; ring
      _ ≤ ∑ f ∈ P, ∑ f' ∈ Ω, H (walkEndpoint f - walkEndpoint f') :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ => (hH _).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun _ _ _ => Finset.sum_nonneg fun _ _ => (hH _).le
  have hP2 : ((P.card : ℝ)) ^ 2 ≤ (a * b) ^ k := le_of_mul_le_mul_right hlow (hH 0)
  have hy' : (S.card : ℝ) ^ k ≤ (P.card : ℝ) * ((k : ℝ) + 1) ^ n := (div_le_iff₀ hpos).1 hy
  calc ((S.card : ℝ) ^ 2) ^ k = ((S.card : ℝ) ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ((P.card : ℝ) * ((k : ℝ) + 1) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hy' 2
    _ = (P.card : ℝ) ^ 2 * (((k : ℝ) + 1) ^ n) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hP2 (by positivity)

theorem ab_ge (S : Finset (Fin n)) (H : W n → ℝ) (hH : ∀ w, 0 < H w) (a b : ℝ)
    (ha : ∀ w, ∑ q ∈ S, H (w + er q) = a * H w) (hb : ∀ w, ∑ q ∈ S, H (w - er q) = b * H w) :
    (S.card : ℝ) ^ 2 ≤ a * b := by
  have ha0 : 0 ≤ a := (mul_nonneg_iff_of_pos_right (hH 0)).1
    ((ha 0).symm ▸ Finset.sum_nonneg fun _ _ => (hH _).le)
  have hb0 : 0 ≤ b := (mul_nonneg_iff_of_pos_right (hH 0)).1
    ((hb 0).symm ▸ Finset.sum_nonneg fun _ _ => (hH _).le)
  by_contra hlt
  rw [not_le] at hlt
  set M := (S.card : ℝ) ^ 2
  have hab : 0 ≤ a * b := mul_nonneg ha0 hb0
  have hM : 0 < M := hab.trans_lt hlt
  set r := a * b / M
  have hr0 : 0 ≤ r := div_nonneg hab hM.le
  have hr1 : |r| < 1 := by rw [abs_of_nonneg hr0, div_lt_one hM]; exact hlt
  have hT := tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * n) hr1
  have h4 : (0 : ℝ) < 1 / 4 ^ n := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hT).2 _ h4)
  set k := N + 1
  have hk : (1 : ℝ) ≤ k := by simp [k]
  have h1 : 1 ≤ r ^ k * (((k : ℝ) + 1) ^ n) ^ 2 := by
    have e : r ^ k * (((k : ℝ) + 1) ^ n) ^ 2 = (a * b) ^ k * (((k : ℝ) + 1) ^ n) ^ 2 / M ^ k := by
      rw [div_pow]; ring
    rw [e, one_le_div (pow_pos hM k)]
    exact ab_key S H hH a b ha hb k
  have e1 : (((k : ℝ) + 1) ^ n) ^ 2 ≤ 4 ^ n * (k : ℝ) ^ (2 * n) := by
    calc (((k : ℝ) + 1) ^ n) ^ 2 = ((k : ℝ) + 1) ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ (2 * (k : ℝ)) ^ (2 * n) := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 4 ^ n * (k : ℝ) ^ (2 * n) := by rw [mul_pow, pow_mul]; norm_num
  have h2 := hN k (by simp [k])
  have h3 : r ^ k * (((k : ℝ) + 1) ^ n) ^ 2 ≤ 4 ^ n * ((k : ℝ) ^ (2 * n) * r ^ k) := by
    calc _ ≤ r ^ k * (4 ^ n * (k : ℝ) ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left e1 (pow_nonneg hr0 _)
      _ = _ := by ring
  have h5 : 4 ^ n * ((k : ℝ) ^ (2 * n) * r ^ k) < 4 ^ n * (1 / 4 ^ n) :=
    mul_lt_mul_of_pos_left h2 (by positivity)
  rw [mul_one_div_cancel (by positivity)] at h5
  linarith

end DeepHarmonicRigidity
end SchurFunctorLifts
end
end
