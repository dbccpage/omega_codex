import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
def AllG (P : ∀ (R B : Type) [CommRing R] (D : Dat R B) (n : ℕ), Gal D n → Prop) : Prop :=
  ∀ (R B : Type) [CommRing R] (D : Dat R B) (n : ℕ) (g : Gal D n), 2 ≤ n → P R B D n g
def IpF : Prop := ∀ (R B : Type) [CommRing R] (D : Dat R B), (∀ x, D.θ (D.θ x) = x) ∧
  (∀ x a, D.ip x (D.b a) = D.b.repr x a) ∧ (∀ x y, D.ip x y = (D.b.repr x).sum fun a c => c * D.b.repr y a) ∧
  (∀ x y, D.ip x y = D.ip y x) ∧ (∀ x y w, D.ip (x * y) w = D.ip x (D.θ y * w)) ∧
  (∀ x y w, D.ip (x + y) w = D.ip x w + D.ip y w) ∧ (∀ (c : ℤ) x w, D.ip (c • x) w = c * D.ip x w) ∧
  (∀ x, 0 ≤ D.ip x x) ∧ ∀ x, D.ip x x = 0 → x = 0
section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.IsTraceMeasure (μ : Measure (T n)) : Prop := IsProbabilityMeasure μ ∧ (∀ x, (D.b.repr x D.o : ℂ) = ∫ t, ev t (g.k x) ∂μ) ∧
  ∀ s ∈ g.G, MeasurePreserving (fun t : T n => (t ∘ s : T n)) μ μ
def Gal.Key (μ : Measure (T n)) (F : IntLaurentPolynomialRing n) : Prop := F ≠ 0 ∧ (∀ s ∈ g.G, act s F = F) ∧ ∀ w : W n,
  (Nat.card g.G : ℂ) * ∫ t, ((‖ev t (F * g.h)‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂μ =
    ∫ t, ((‖ev t (F * Del n ^ g.m)‖ ^ 2 : ℝ) : ℂ) * ev t (laurentMonomial₃ w) ∂dz n
def Gal.Den (μ : Measure (T n)) (Z : Set (T n)) : Prop := (∀ s ∈ g.G, ∀ t, ‖ev t (act s g.h)‖ = ‖ev t g.h‖) ∧
  IsClosed Z ∧ MemLp g.u 2 (dz n) ∧ ∀ φ : T n → ℂ, Continuous φ →
    (Nat.card g.G : ℂ) * ∫ t in Zᶜ, φ t ∂μ = ∫ t, φ t * ((‖g.u t‖ ^ 2 : ℝ) : ℂ) ∂dz n
def Gal.IsSignMonomialCocycle (ε : g.G → ℤ) (γ : g.G → W n) : Prop :=
  ∀ s : g.G, (ε s = 1 ∨ ε s = -1) ∧ act s g.h = ε s • (laurentMonomial₃ (γ s) * g.h)
end
def SymMu : Prop := AllG fun _ _ _ _ _ g => g.HasMu → ∃ μ, g.IsTraceMeasure μ
def Avg : Prop := ∀ (n : ℕ) (μ : Measure (T n)) [IsFiniteMeasure μ] (φ : T n → ℂ) (s s' : Perm (Fin n)) (M : ℕ → W n),
  Continuous φ → s ≠ s' → Tendsto (fun r : ℕ => (((r + 1 : ℂ) ^ n)⁻¹ * ∑ c : Fin n → Fin (r + 1),
    ∫ t, φ t * ev t (Del n) * ev t (laurentMonomial₃ (pw s (M r + fun i => (c i : ℤ)) - pw s' (M r + fun i => (c i : ℤ)))) ∂μ)) atTop (𝓝 0)
def KeyT : Prop := IpF → Avg → AllG fun _ _ _ _ _ g => ∀ μ, g.IsTraceMeasure μ → ∃ F, g.Key μ F
def DensitySetExists : Prop := AllG fun _ _ _ _ _ g => ∀ μ F, g.IsTraceMeasure μ → g.Key μ F → ∃ Z, g.Den μ Z
def op {n : ℕ} (r i : Fin n) (a : W n → IntLaurentPolynomialRing n) : W n → IntLaurentPolynomialRing n := fun M => a (M + er r) - laurentMonomial₃ (er i) * a M
def UnimodularRecurrenceVanishing₂ : Prop := ∀ (n : ℕ) (p : IntLaurentPolynomialRing n → ℝ), (∀ f, 0 ≤ p f) → (∀ f f', p (f + f') ≤ p f + p f') → (∀ f, p (-f) = p f) →
  (∀ w f, p (laurentMonomial₃ w * f) = p f) → ∀ (L : Fin n → List (Fin n)) (a : W n → IntLaurentPolynomialRing n),
  (∀ r M, p ((L r).foldr (op r) a M) = 0) → Tendsto (fun M => p (a M)) (deep n) (𝓝 0) → ∀ M, p (a M) = 0
def DifferenceOperatorsAnnihilate : Prop := AllG fun _ _ _ _ n g => ∀ r, (List.finRange n).foldr (op r) g.Φ = 0
def DeepBasisMassDecay : Prop := IpF → AllG fun _ _ _ _ n g => ∀ μ Z, g.IsTraceMeasure μ → g.Den μ Z →
  Tendsto (fun M => ∫ t in Z, ‖ev t (g.Φ M)‖ ∂μ) (deep n) (𝓝 0)
def VanishingIntegralsImplication : Prop := IpF → AllG fun _ _ _ _ _ g => ∀ μ Z, g.IsTraceMeasure μ → g.Den μ Z →
  (∀ β, ∫ t in Z, ‖ev t (g.Φ β)‖ ∂μ = 0) → g.E
def Far {n : ℕ} (C : ℕ) (β : W n) : Prop := ∀ i j, i ≠ j → (C : ℤ) ≤ |β i - β j|
def FZ {n : ℕ} (C : ℕ) (f : T n → ℂ) : Prop := (∀ β, Far C β → ∃ z : ℤ, fc f β = z) ∧ {β | Far C β ∧ fc f β ≠ 0}.Finite
def FinZ : Prop := IpF → AllG fun _ _ _ _ _ g => g.E → g.U → ∃ C, ∀ x, FZ C fun t => ev t (g.k x) * g.u t
def DifferenceOperatorStatement : Prop := ∀ (n C : ℕ) (u : T n → ℂ), MemLp u 2 (dz n) → (∀ j : ℕ, FZ C fun t => ev t (e1 n ^ j) * u t) →
  ∃ (N K : ℕ) (P : IntLaurentPolynomialRing n), 0 < N ∧ ∀ᵐ t ∂dz n, (N : ℂ) * ev t (Del n ^ K) * u t = ev t P
def RootDvdOfSquareIntegrable : Prop := ∀ (n : ℕ) (i j : Fin n) (p : IntLaurentPolynomialRing n), i ≠ j →
  MemLp (fun t => ev t p / ev t (laurentMonomial₃ (er i) - laurentMonomial₃ (er j))) 2 (dz n) → laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ p
def Pol : Prop := RootDvdOfSquareIntegrable → AllG fun _ _ _ _ n g => MemLp g.u 2 (dz n) → (∃ ε γ, g.IsSignMonomialCocycle ε γ) →
  (∃ (N K : ℕ) (P : IntLaurentPolynomialRing n), 0 < N ∧ ∀ᵐ t ∂dz n, (N : ℂ) * ev t (Del n ^ K) * g.u t = ev t P) → ∃ a, a * g.h = Del n ^ g.m
def QId : Prop := IpF → AllG fun _ _ _ D n g => g.E → (∃ ε γ, g.IsSignMonomialCocycle ε γ) → ∀ a, a * g.h = Del n ^ g.m →
  ∀ x y, (a * g.k x * bar (a * g.k y)).coeff 0 = (Nat.card g.G : ℤ) * D.ip x y
def Van {n : ℕ} (blk : Fin n → ℕ) : IntLaurentPolynomialRing n :=
  ∏ p : Fin n × Fin n with p.1 < p.2 ∧ blk p.1 = blk p.2, (laurentMonomial₃ (er p.1) - laurentMonomial₃ (er p.2))
def RootFactorsOfCofactor : Prop := AllG fun _ _ _ _ n g => (∃ ε γ, g.IsSignMonomialCocycle ε γ) → ∀ a, a * g.h = Del n ^ g.m → ∀ i j, i ≠ j →
  (laurentMonomial₃ (er i) - laurentMonomial₃ (er j) ∣ a → swap i j ∈ g.G) ∧ ¬ (laurentMonomial₃ (er i) - laurentMonomial₃ (er j)) ^ 2 ∣ a
def Fac : Prop := RootFactorsOfCofactor → AllG fun _ _ _ _ n g => (∃ ε γ, g.IsSignMonomialCocycle ε γ) → ∀ a, a * g.h = Del n ^ g.m →
  ∃ blk : Fin n → ℕ, (∀ s : Perm (Fin n), (∀ i, blk (s i) = blk i) → s ∈ g.G) ∧
    ∃ γ, a = laurentMonomial₃ γ * Van blk ∨ a = -(laurentMonomial₃ γ * Van blk)
def IsStrictlyBlockDominant {n : ℕ} (blk : Fin n → ℕ) (μ : W n) : Prop := ∀ i j, i < j → blk i = blk j → μ j < μ i
def cY {n : ℕ} (blk : Fin n → ℕ) : ℕ := (Finset.univ.filter fun s : Perm (Fin n) => ∀ i, blk (s i) = blk i).card
def BlockVandermondeEqAlternant : Prop := ∀ (n : ℕ) (blk : Fin n → ℕ), Van blk = alt blk (del blk)
def AlternantProperties : Prop := ∀ (n : ℕ) (blk : Fin n → ℕ), (∀ l, Dom blk l ↔ IsStrictlyBlockDominant blk (l + del blk)) ∧
  (∀ μ (s : Perm (Fin n)), (∀ i, blk (s i) = blk i) → act s (alt blk μ) = (s.sign : ℤ) • alt blk μ) ∧
  (∀ μ, IsStrictlyBlockDominant blk μ → Lead (alt blk μ) μ ∧ (alt blk μ * bar (alt blk μ)).coeff 0 = cY blk) ∧
  (∀ μ ν, Dom blk μ → IsStrictlyBlockDominant blk ν → (alt blk μ).coeff ν = if μ = ν then 1 else 0) ∧
  (∀ μ, e1 n * alt blk μ = ∑ r, alt blk (μ + er r) ∧ bar (e1 n) * alt blk μ = ∑ r, alt blk (μ - er r)) ∧
  ∀ f : IntLaurentPolynomialRing n, (∀ s : Perm (Fin n), (∀ i, blk (s i) = blk i) → act s f = (s.sign : ℤ) • f) →
    (f * bar f).coeff 0 = cY blk → ∃ μ, IsStrictlyBlockDominant blk μ ∧ (f = alt blk μ ∨ f = -alt blk μ)
def DominantWeightsConnected : Prop := ∀ (n : ℕ) (blk : Fin n → ℕ) (q : W n → Prop), q 0 →
  (∀ l r, Dom blk l → q l → (Dom blk (l + er r) → q (l + er r)) ∧ (Dom blk (l - er r) → q (l - er r))) → ∀ l, Dom blk l → q l
def BlockSchurBasis : Prop := AlternantProperties → DominantWeightsConnected → ∀ (R B : Type) [CommRing R] (D : Dat R B) (n : ℕ) (k : R →+* IntLaurentPolynomialRing n) (blk : Fin n → ℕ),
  Function.Injective k → D.Sh k → (∀ x, k (D.θ x) = bar (k x)) →
  (∀ (s : Perm (Fin n)) x, (∀ i, blk (s i) = blk i) → act s (k x) = k x) →
  (∀ ρ, (alt blk (del blk) * k (D.b ρ) * bar (alt blk (del blk) * k (D.b ρ))).coeff 0 = cY blk) →
  (∃ lam, IsSch D k blk lam) ∧ ((∃ a, D.π = D.b a) → ∀ i j, blk i = blk j)
end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace BasedRingInnerProduct
variable {R B : Type} [CommRing R] (D : Dat R B)

theorem θθ (x : R) : D.θ (D.θ x) = x := by
  have : (D.θ.comp D.θ).toIntAlgHom.toLinearMap = (RingHom.id R).toIntAlgHom.toLinearMap :=
    D.b.ext fun a => by simp [D.θb, D.dd]
  exact congrArg (fun f : R →ₗ[ℤ] R => f x) this

theorem d_inj {a c : B} (h : D.d a = D.d c) : a = c := by
  rw [← D.dd a, ← D.dd c, h]

theorem repr_mul_b_o (x : R) (a : B) : D.b.repr (x * D.b (D.d a)) D.o = D.b.repr x a := by
  have : (Finsupp.lapply D.o ∘ₗ D.b.repr.toLinearMap ∘ₗ LinearMap.mulRight ℤ (D.b (D.d a))) =
      Finsupp.lapply a ∘ₗ D.b.repr.toLinearMap := D.b.ext fun c => by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply, LinearEquiv.coe_coe,
      Finsupp.lapply_apply, D.tr, Module.Basis.repr_self]
    by_cases h : c = a
    · subst h; simp
    · rw [if_neg (fun e => h (d_inj D e).symm), Finsupp.single_eq_of_ne (Ne.symm h)]
  exact congrArg (fun f : R →ₗ[ℤ] ℤ => f x) this

theorem basedInner_basis (x : R) (a : B) : D.ip x (D.b a) = D.b.repr x a := by
  simp [Dat.ip, D.θb, repr_mul_b_o]

theorem sum_swap (f g : B →₀ ℤ) : (f.sum fun a c => c * g a) = g.sum fun a c => c * f a := by
  rw [Finsupp.sum_of_support_subset f (Finset.subset_union_left (s₂ := g.support)) _ (by simp),
    Finsupp.sum_of_support_subset g (Finset.subset_union_right (s₁ := f.support)) _ (by simp)]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem ip_eq_sum_repr_mul_repr (x y : R) : D.ip x y = (D.b.repr y).sum fun a c => c * D.b.repr x a := by
  have hy : y = (D.b.repr y).sum fun a c => c • D.b a := by
    conv_lhs => rw [← D.b.linearCombination_repr y]
    rw [Finsupp.linearCombination_apply]
  conv_lhs => rw [hy]
  unfold Dat.ip Finsupp.sum
  rw [map_sum, Finset.mul_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, mul_smul_comm, map_zsmul, Finsupp.smul_apply, D.θb, repr_mul_b_o, smul_eq_mul]

theorem basedInner_eq_sum (x y : R) : D.ip x y = (D.b.repr x).sum fun a c => c * D.b.repr y a := by
  rw [ip_eq_sum_repr_mul_repr, sum_swap]

theorem basedInner_comm (x y : R) : D.ip x y = D.ip y x := by
  rw [basedInner_eq_sum, ip_eq_sum_repr_mul_repr]

theorem basedInner_self (x : R) : D.ip x x = (D.b.repr x).sum fun _ c => c * c := by
  rw [basedInner_eq_sum]; rfl

theorem basedInner_self_nonneg (x : R) : 0 ≤ D.ip x x := by
  rw [basedInner_self]; exact Finset.sum_nonneg fun a _ => mul_self_nonneg _

theorem eq_zero_of_basedInner_self (x : R) (h : D.ip x x = 0) : x = 0 := by
  rw [basedInner_self, Finsupp.sum] at h
  have : ∀ a ∈ (D.b.repr x).support, D.b.repr x a * D.b.repr x a = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg _).mp h
  have hr : D.b.repr x = 0 := by
    ext a
    by_cases ha : a ∈ (D.b.repr x).support
    · simpa using this a ha
    · simpa using Finsupp.notMem_support_iff.mp ha
  simpa using congrArg D.b.repr.symm hr

end BasedRingInnerProduct
theorem ipF : IpF := fun R B _ D => ⟨BasedRingInnerProduct.θθ D, BasedRingInnerProduct.basedInner_basis D, BasedRingInnerProduct.basedInner_eq_sum D, BasedRingInnerProduct.basedInner_comm D,
  fun x y w => by simp [Dat.ip, map_mul, BasedRingInnerProduct.θθ, mul_assoc],
  fun x y w => by simp [Dat.ip, add_mul],
  fun c x w => by
    show D.b.repr (c • x * D.θ w) D.o = c * D.b.repr (x * D.θ w) D.o
    rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul],
  BasedRingInnerProduct.basedInner_self_nonneg D, BasedRingInnerProduct.eq_zero_of_basedInner_self D⟩
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AntisymmetricSorting
variable {n : ℕ} {blk : Fin n → ℕ}

def PreservesBlocks (blk : Fin n → ℕ) (s : Perm (Fin n)) : Prop := ∀ i, blk (s i) = blk i

theorem PreservesBlocks.one : PreservesBlocks blk 1 := fun _ => rfl

theorem PreservesBlocks.mul {s t : Perm (Fin n)} (hs : PreservesBlocks blk s) (ht : PreservesBlocks blk t) : PreservesBlocks blk (s * t) := fun i => by
  rw [Perm.mul_apply, hs, ht]

theorem PreservesBlocks.inv {s : Perm (Fin n)} (hs : PreservesBlocks blk s) : PreservesBlocks blk s⁻¹ := fun i => by
  have := hs (s⁻¹ i)
  simpa using this.symm

theorem preservesBlocks_swap {i j : Fin n} (h : blk i = blk j) : PreservesBlocks blk (swap i j) := fun k => by
  rcases eq_or_ne k i with rfl | h1
  · simp [h]
  rcases eq_or_ne k j with rfl | h2
  · simp [h]
  · rw [swap_apply_of_ne_of_ne h1 h2]

theorem dom_of_s_dominant {μ : W n} (h : IsStrictlyBlockDominant blk μ) : Dom blk μ := fun i j hij hb => by
  rcases hij.eq_or_lt with rfl | h1
  · exact le_rfl
  · exact (h i j h1 hb).le

theorem toLex_perm_le_of_dominant {μ : W n} {t : Perm (Fin n)} (hμ : Dom blk μ) (ht : PreservesBlocks blk t) :
    toLex (pw t μ) ≤ toLex μ := by
  by_contra h
  rw [not_le] at h
  obtain ⟨i, hlt, hi⟩ := h
  have hlt' : ∀ j, j < i → μ j = μ (t⁻¹ j) := hlt
  have hi' : μ i < μ (t⁻¹ i) := hi
  have hu := ht.inv
  set u := t⁻¹ with hu_def
  set A : Finset (Fin n) := Finset.univ.filter fun j => blk j = blk i ∧ μ (u i) ≤ μ j with hA
  have hiA : i ∉ A := by simp [hA, not_le.2 hi']
  have huiA : u i ∈ A := by simp [hA, hu i]
  have hAlt : ∀ j ∈ A, j < i := by
    intro j hj
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hc
    have := hμ i j (not_lt.1 hc) hj.1.symm
    linarith [hj.2]
  have hmap : A.image u ⊆ A := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hl := hlt' j (hAlt j hj)
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨(hu j).trans hj.1, hl ▸ hj.2⟩
  have hcard : A.card ≤ (A.image u).card := by
    rw [Finset.card_image_of_injective _ u.injective]
  have heq := Finset.eq_of_subset_of_card_le hmap hcard
  rw [← heq] at huiA
  obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 huiA
  have : j = i := u.injective hji
  exact hiA (this ▸ hj)

theorem dom_eq {μ ν : W n} {t : Perm (Fin n)} (hμ : Dom blk μ) (hν : Dom blk ν) (ht : PreservesBlocks blk t)
    (h : pw t μ = ν) : μ = ν := by
  have h1 := toLex_perm_le_of_dominant hμ ht
  have h2 := toLex_perm_le_of_dominant hν ht.inv
  rw [h] at h1
  rw [← h, permWeight_inv_permWeight, h] at h2
  exact toLex.injective (le_antisymm h2 h1)

theorem s_dominant_fix {μ : W n} {t : Perm (Fin n)} (hμ : IsStrictlyBlockDominant blk μ) (ht : PreservesBlocks blk t)
    (h : pw t μ = μ) : t = 1 := by
  have key : ∀ i, t⁻¹ i = i := by
    intro i
    have h1 : μ (t⁻¹ i) = μ i := congrFun h i
    have h2 := ht.inv i
    rcases lt_trichotomy (t⁻¹ i) i with h3 | h3 | h3
    · have := hμ _ _ h3 h2.symm.symm
      omega
    · exact h3
    · have := hμ _ _ h3 h2.symm
      omega
  have : t⁻¹ = 1 := Equiv.ext key
  simpa using this

def YoungSubgroupFinset (blk : Fin n → ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun s : Perm (Fin n) => ∀ i, blk (s i) = blk i

theorem mem_youngSubgroupFinset {s : Perm (Fin n)} : s ∈ YoungSubgroupFinset blk ↔ PreservesBlocks blk s := by simp [YoungSubgroupFinset, PreservesBlocks]

theorem alt_eq (μ : W n) : alt blk μ = ∑ s ∈ YoungSubgroupFinset blk, (s.sign : ℤ) • laurentMonomial₃ (pw s μ) := rfl

theorem cY_eq_card_YS : cY blk = (YoungSubgroupFinset blk).card := rfl

theorem exists_sort (w : W n) : ∃ s, PreservesBlocks blk s ∧ Dom blk (pw s w) := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (YoungSubgroupFinset blk) (fun s => toLex (pw s w))
    ⟨1, mem_youngSubgroupFinset.2 PreservesBlocks.one⟩
  have hsY := mem_youngSubgroupFinset.1 hs
  refine ⟨s, hsY, fun i j hij hb => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hij' : i < j := lt_of_le_of_ne hij hne
  have h1 := hmax (swap i j * s) (mem_youngSubgroupFinset.2 ((preservesBlocks_swap hb).mul hsY))
  rw [permWeight_mul] at h1
  refine absurd h1 (not_le.2 ?_)
  refine ⟨i, fun k hk => ?_, ?_⟩
  · show pw s w k = pw (swap i j) (pw s w) k
    rw [permWeight_apply₂ (swap i j), swap_inv, swap_apply_of_ne_of_ne hk.ne (hk.trans hij').ne]
  · show pw s w i < pw (swap i j) (pw s w) i
    rw [permWeight_apply₂ (swap i j), swap_inv, swap_apply_left]
    exact hlt

def Anti (blk : Fin n → ℕ) (f : IntLaurentPolynomialRing n) : Prop :=
  ∀ s : Perm (Fin n), (∀ i, blk (s i) = blk i) → act s f = (s.sign : ℤ) • f

theorem sign_mul_self (t : Perm (Fin n)) : (t.sign : ℤ) * (t.sign : ℤ) = 1 := by
  rcases Int.units_eq_one_or t.sign with h | h <;> simp [h]

theorem coeff_anti {f : IntLaurentPolynomialRing n} (hf : Anti blk f) {t : Perm (Fin n)} (ht : PreservesBlocks blk t) (w : W n) :
    f.coeff (pw t w) = (t.sign : ℤ) * f.coeff w := by
  have h := congrArg (fun g : IntLaurentPolynomialRing n => g.coeff (pw t w)) (hf t ht)
  simp only [coeff_act, permWeight_inv_permWeight, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h
  rw [h, ← mul_assoc, sign_mul_self, one_mul]

theorem coeff_zero_of_not_s_dominant {f : IntLaurentPolynomialRing n} (hf : Anti blk f) {v : W n} (hd : Dom blk v)
    (hs : ¬ IsStrictlyBlockDominant blk v) : f.coeff v = 0 := by
  simp only [IsStrictlyBlockDominant, not_forall, not_lt] at hs
  obtain ⟨i, j, hij, hb, hle⟩ := hs
  have he : v i = v j := le_antisymm hle (hd i j hij.le hb)
  have hfix : pw (swap i j) v = v := by
    ext k
    rw [permWeight_apply₂, swap_inv, swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, he]
    · rw [h2, he]
    · rfl
  have h := coeff_anti hf (preservesBlocks_swap hb) v
  rw [hfix, Perm.sign_swap hij.ne] at h
  simp at h
  omega

theorem exists_s_dominant {f : IntLaurentPolynomialRing n} (hf : Anti blk f) {w : W n} (h : f.coeff w ≠ 0) :
    ∃ s, PreservesBlocks blk s ∧ IsStrictlyBlockDominant blk (pw s w) := by
  obtain ⟨s, hs, hd⟩ := exists_sort (blk := blk) w
  refine ⟨s, hs, ?_⟩
  by_contra hc
  have h1 := coeff_zero_of_not_s_dominant hf hd hc
  rw [coeff_anti hf hs] at h1
  rcases Int.units_eq_one_or s.sign with h2 | h2 <;> simp [h2] at h1 <;> exact h h1

theorem alt_anti (μ : W n) : Anti blk (alt blk μ) := fun t ht => by
  rw [alt_eq, map_sum, Finset.smul_sum]
  refine Finset.sum_bij' (fun s _ => t * s) (fun s _ => t⁻¹ * s)
    (fun s hs => mem_youngSubgroupFinset.2 (PreservesBlocks.mul ht (mem_youngSubgroupFinset.1 hs)))
    (fun s hs => mem_youngSubgroupFinset.2 (PreservesBlocks.mul (PreservesBlocks.inv ht) (mem_youngSubgroupFinset.1 hs))) (fun s _ => by simp) (fun s _ => by simp)
    (fun s _ => ?_)
  rw [map_zsmul, act_laurentMonomial, ← permWeight_mul, smul_smul, Perm.sign_mul]
  simp only [Units.val_mul]
  rw [← mul_assoc, sign_mul_self, one_mul]

theorem coeff_sum' {ι : Type*} (S : Finset ι) (g : ι → IntLaurentPolynomialRing n) (w : W n) :
    (∑ i ∈ S, g i).coeff w = ∑ i ∈ S, (g i).coeff w := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

theorem coeff_alt (μ ν : W n) :
    (alt blk μ).coeff ν = ∑ s ∈ YoungSubgroupFinset blk, (s.sign : ℤ) * if pw s μ = ν then 1 else 0 := by
  rw [alt_eq, coeff_sum']
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial, smul_eq_mul]

theorem exists_of_coeff_alt {μ w : W n} (h : (alt blk μ).coeff w ≠ 0) :
    ∃ s, PreservesBlocks blk s ∧ pw s μ = w := by
  by_contra hc
  refine h ?_
  rw [coeff_alt]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [if_neg fun h1 => hc ⟨s, mem_youngSubgroupFinset.1 hs, h1⟩, mul_zero]

theorem del_lt {i j : Fin n} (hij : i < j) (hb : blk i = blk j) : del blk j < del blk i := by
  unfold del
  rw [Nat.cast_lt]
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun h => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact ⟨hij.trans hk.1, hk.2.trans hb.symm⟩
  · have hm : j ∈ Finset.univ.filter fun m => i < m ∧ blk m = blk i := by simp [hij, hb]
    have := h hm
    simp at this

theorem dom_iff (l : W n) : Dom blk l ↔ IsStrictlyBlockDominant blk (l + del blk) := by
  constructor
  · intro h i j hij hb
    have h1 := h i j hij.le hb
    have h2 := del_lt hij hb
    simp only [Pi.add_apply]
    omega
  · intro h i j hij hb
    have key : ∀ (d : ℕ) (i : Fin n), (j : ℕ) - i ≤ d → i ≤ j → blk i = blk j → l j ≤ l i := by
      intro d
      induction d with
      | zero =>
        intro i h0 h1 _
        have : i = j := by
          apply Fin.ext
          have : (i : ℕ) ≤ j := h1
          omega
        rw [this]
      | succ d ih =>
        intro i h0 h1 h2
        rcases h1.eq_or_lt with rfl | h3
        · exact le_rfl
        set F : Finset (Fin n) := Finset.univ.filter fun m => i < m ∧ blk m = blk i with hF
        have hjF : j ∈ F := by simp [hF, h3, h2]
        set k := F.min' ⟨j, hjF⟩ with hk
        have hkF : k ∈ F := Finset.min'_mem _ _
        have hkj : k ≤ j := Finset.min'_le _ _ hjF
        have hk' : i < k ∧ blk k = blk i := by simpa [hF] using hkF
        have hd : del blk i = del blk k + 1 := by
          have hs : F = insert k (Finset.univ.filter fun m => k < m ∧ blk m = blk k) := by
            ext m
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hm
              have hm' := hm
              simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hm'
              rcases (Finset.min'_le F m hm).eq_or_lt with h4 | h4
              · exact Or.inl h4.symm
              · exact Or.inr ⟨h4, hm'.2.trans hk'.2.symm⟩
            · rintro (rfl | h4)
              · exact hkF
              · simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨hk'.1.trans h4.1, h4.2.trans hk'.2⟩
          have hc : F.card = (Finset.univ.filter fun m => k < m ∧ blk m = blk k).card + 1 := by
            rw [hs, Finset.card_insert_of_notMem]
            simp
          show ((F.card : ℕ) : ℤ) = _
          rw [hc]
          simp [del]
        have h5 := h i k hk'.1 hk'.2.symm
        simp only [Pi.add_apply] at h5
        have h6 : l k ≤ l i := by omega
        have h7 : (i : ℕ) < k := hk'.1
        have h8 := ih k (by omega) hkj (hk'.2.trans h2)
        exact h8.trans h6
    exact key _ i le_rfl hij hb

end AntisymmetricSorting
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AntisymmetricSorting
variable {n : ℕ} {blk : Fin n → ℕ}

theorem coeff_mul_bar (f : IntLaurentPolynomialRing n) :
    (f * bar f).coeff 0 = ∑ w ∈ f.coeff.support, (f.coeff w) ^ 2 := by
  have key : ∀ g : IntLaurentPolynomialRing n, (f * g).coeff 0 = ∑ w ∈ f.coeff.support, f.coeff w * g.coeff (-w) := by
    intro g
    conv_lhs => rw [eq_sum_smul_laurentMonomial f]
    rw [Finsupp.sum, Finset.sum_mul, coeff_sum']
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_laurentMonomial_mul, zero_sub,
      smul_eq_mul]
  rw [key]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [coeff_bar, neg_neg, sq]

theorem sign_mul_ne (t : Perm (Fin n)) {c : ℤ} (h : c ≠ 0) : (t.sign : ℤ) * c ≠ 0 := by
  rcases Int.units_eq_one_or t.sign with h2 | h2 <;> simpa [h2] using h

def StrictlyDominantSupport (blk : Fin n → ℕ) (f : IntLaurentPolynomialRing n) : Finset (W n) := f.coeff.support.filter fun ν => IsStrictlyBlockDominant blk ν

theorem mem_strictlyDominantSupport {f : IntLaurentPolynomialRing n} {ν : W n} : ν ∈ StrictlyDominantSupport blk f ↔ f.coeff ν ≠ 0 ∧ IsStrictlyBlockDominant blk ν := by
  simp [StrictlyDominantSupport]

theorem coeff_zero_mul_bar_of_antisymmetric {f : IntLaurentPolynomialRing n} (hf : Anti blk f) :
    (f * bar f).coeff 0 = (cY blk : ℤ) * ∑ ν ∈ StrictlyDominantSupport blk f, (f.coeff ν) ^ 2 := by
  have hN : f.coeff.support =
      (StrictlyDominantSupport blk f ×ˢ YoungSubgroupFinset blk).image (fun p : W n × Perm (Fin n) => pw p.2 p.1) := by
    ext w
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finsupp.mem_support_iff]
    constructor
    · intro hw
      obtain ⟨s, hs, hd⟩ := exists_s_dominant hf hw
      refine ⟨pw s w, s⁻¹, ⟨mem_strictlyDominantSupport.2 ⟨?_, hd⟩, mem_youngSubgroupFinset.2 hs.inv⟩, permWeight_inv_permWeight s w⟩
      rw [coeff_anti hf hs]
      exact sign_mul_ne s hw
    · rintro ⟨ν, s, ⟨h1, h2⟩, rfl⟩
      rw [coeff_anti hf (mem_youngSubgroupFinset.1 h2)]
      exact sign_mul_ne s (mem_strictlyDominantSupport.1 h1).1
  have hinj : Set.InjOn (fun p : W n × Perm (Fin n) => pw p.2 p.1) (StrictlyDominantSupport blk f ×ˢ YoungSubgroupFinset blk : Finset _) := by
    rintro ⟨ν, s⟩ h1 ⟨ν', s'⟩ h2 h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    have h' : pw s ν = pw s' ν' := h
    have hY := (mem_youngSubgroupFinset.1 h2.2).inv.mul (mem_youngSubgroupFinset.1 h1.2)
    have h3 : pw (s'⁻¹ * s) ν = ν' := by rw [permWeight_mul, h', permWeight_inv_permWeight]
    have hd := (mem_strictlyDominantSupport.1 h1.1).2
    have hd' := (mem_strictlyDominantSupport.1 h2.1).2
    have h4 := dom_eq (dom_of_s_dominant hd) (dom_of_s_dominant hd') hY h3
    subst h4
    have h5 := s_dominant_fix hd hY h3
    have h6 : s = s' := by
      have := congrArg (fun x => s' * x) h5
      simpa using this
    rw [h6]
  rw [coeff_mul_bar, hN, Finset.sum_image hinj, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have : ∀ s ∈ YoungSubgroupFinset blk, (f.coeff (pw s ν)) ^ 2 = (f.coeff ν) ^ 2 := fun s hs => by
    rw [coeff_anti hf (mem_youngSubgroupFinset.1 hs), mul_pow, sq (s.sign : ℤ), sign_mul_self, one_mul]
  simp only []
  rw [Finset.sum_congr rfl this, Finset.sum_const, cY_eq_card_YS, nsmul_eq_mul]

theorem coeff_alt_s_dominant {μ ν : W n} (hμ : Dom blk μ) (hν : IsStrictlyBlockDominant blk ν) :
    (alt blk μ).coeff ν = if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    rw [if_pos rfl, coeff_alt, Finset.sum_eq_single 1]
    · simp
    · intro s hs h1
      rw [if_neg fun h2 => h1 (s_dominant_fix hν (mem_youngSubgroupFinset.1 hs) h2), mul_zero]
    · intro h1
      exact absurd (mem_youngSubgroupFinset.2 PreservesBlocks.one) h1
  · rw [if_neg h]
    by_contra hc
    obtain ⟨s, hs, h1⟩ := exists_of_coeff_alt hc
    exact h (dom_eq hμ (dom_of_s_dominant hν) hs h1)

theorem lead_alt {μ : W n} (hμ : IsStrictlyBlockDominant blk μ) : Lead (alt blk μ) μ := by
  refine ⟨by rw [coeff_alt_s_dominant (dom_of_s_dominant hμ) hμ, if_pos rfl], fun w hw => ?_⟩
  obtain ⟨s, hs, rfl⟩ := exists_of_coeff_alt hw
  exact toLex_perm_le_of_dominant (dom_of_s_dominant hμ) hs

theorem norm_alt {μ : W n} (hμ : IsStrictlyBlockDominant blk μ) :
    (alt blk μ * bar (alt blk μ)).coeff 0 = cY blk := by
  have hS : StrictlyDominantSupport blk (alt blk μ) = {μ} := by
    ext ν
    rw [mem_strictlyDominantSupport, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      rw [coeff_alt_s_dominant (dom_of_s_dominant hμ) h2] at h1
      by_contra hc
      exact h1 (if_neg (Ne.symm hc))
    · rintro rfl
      exact ⟨by rw [coeff_alt_s_dominant (dom_of_s_dominant hμ) hμ, if_pos rfl]; simp, hμ⟩
  rw [coeff_zero_mul_bar_of_antisymmetric (alt_anti μ), hS, Finset.sum_singleton, coeff_alt_s_dominant (dom_of_s_dominant hμ) hμ, if_pos rfl]
  simp

theorem sum_monomial_mul_alternant (g : Fin n → W n) (hg : ∀ (s : Perm (Fin n)) r, pw s (g r) = g (s r)) (μ : W n) :
    (∑ r, laurentMonomial₃ (g r)) * alt blk μ = ∑ r, alt blk (μ + g r) := by
  simp only [alt_eq]
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, Finset.sum_mul, Finset.smul_sum]
  simp only [map_add, hg, laurentMonomial_add]
  rw [← Equiv.sum_comp s (fun r => (s.sign : ℤ) • (laurentMonomial₃ (g r) * laurentMonomial₃ (pw s μ)))]
  exact Finset.sum_congr rfl fun r _ => by rw [mul_comm]

theorem e1_mul_alt (μ : W n) : e1 n * alt blk μ = ∑ r, alt blk (μ + er r) :=
  sum_monomial_mul_alternant er (fun s r => permWeight_unitVector s r) μ

theorem bar_e1_mul_alt (μ : W n) : bar (e1 n) * alt blk μ = ∑ r, alt blk (μ - er r) := by
  have h := sum_monomial_mul_alternant (blk := blk) (fun r => -er r) (fun s r => by simp) μ
  simpa [e1, map_sum, sub_eq_add_neg] using h

theorem classify {f : IntLaurentPolynomialRing n} (hf : Anti blk f) (hn : (f * bar f).coeff 0 = cY blk) :
    ∃ μ, IsStrictlyBlockDominant blk μ ∧ (f = alt blk μ ∨ f = -alt blk μ) := by
  have hpos : (0 : ℤ) < cY blk := by
    rw [cY_eq_card_YS]
    exact_mod_cast Finset.card_pos.2 ⟨1, mem_youngSubgroupFinset.2 PreservesBlocks.one⟩
  have h1 : ∑ ν ∈ StrictlyDominantSupport blk f, (f.coeff ν) ^ 2 = 1 := by
    have h := coeff_zero_mul_bar_of_antisymmetric hf
    rw [hn] at h
    have h2 : (cY blk : ℤ) * (∑ ν ∈ StrictlyDominantSupport blk f, (f.coeff ν) ^ 2 - 1) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · omega
    · omega
  have hcard : (StrictlyDominantSupport blk f).card = 1 := by
    have hle : ∑ ν ∈ StrictlyDominantSupport blk f, (1 : ℤ) ≤ ∑ ν ∈ StrictlyDominantSupport blk f, (f.coeff ν) ^ 2 := by
      refine Finset.sum_le_sum fun ν hν => ?_
      have h2 := (mem_strictlyDominantSupport.1 hν).1
      have : 0 < (f.coeff ν) ^ 2 := by positivity
      omega
    rw [h1] at hle
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    have h2 : (StrictlyDominantSupport blk f).card ≠ 0 := by
      intro h0
      rw [Finset.card_eq_zero.1 h0] at h1
      simp at h1
    omega
  obtain ⟨ν, hν⟩ := Finset.card_eq_one.1 hcard
  have hmem : ν ∈ StrictlyDominantSupport blk f := by rw [hν]; exact Finset.mem_singleton_self ν
  obtain ⟨hc0, hd⟩ := mem_strictlyDominantSupport.1 hmem
  rw [hν, Finset.sum_singleton] at h1
  have hone := coeff_alt_s_dominant (blk := blk) (dom_of_s_dominant hd) hd
  rw [if_pos rfl] at hone
  have key : ∀ w, f.coeff w = f.coeff ν * (alt blk ν).coeff w := by
    intro w
    by_cases hw : f.coeff w = 0
    · rw [hw]
      by_contra hc
      have h2 : (alt blk ν).coeff w ≠ 0 := fun h3 => hc (by rw [h3, mul_zero])
      obtain ⟨s, hs, rfl⟩ := exists_of_coeff_alt h2
      rw [coeff_anti hf hs] at hw
      exact sign_mul_ne s hc0 hw
    · obtain ⟨s, hs, hd'⟩ := exists_s_dominant hf hw
      have h2 : pw s w ∈ StrictlyDominantSupport blk f := by
        refine mem_strictlyDominantSupport.2 ⟨?_, hd'⟩
        rw [coeff_anti hf hs]
        exact sign_mul_ne s hw
      rw [hν, Finset.mem_singleton] at h2
      have h3 : w = pw s⁻¹ ν := by rw [← h2, permWeight_inv_permWeight]
      rw [h3, coeff_anti hf hs.inv, coeff_anti (alt_anti ν) hs.inv, hone]
      ring
  refine ⟨ν, hd, ?_⟩
  have h2 : (f.coeff ν - 1) * (f.coeff ν + 1) = 0 := by linarith [h1, sq (f.coeff ν)]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · left
    have h4 : f.coeff ν = 1 := by omega
    refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
    rw [key w, h4, one_mul]
  · right
    have h4 : f.coeff ν = -1 := by omega
    refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
    rw [key w, h4]
    simp

end AntisymmetricSorting
end SchurFunctorLifts
end
end
