import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicKernel
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.Main
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
open MC (𝕆 Ints)
open scoped MC
variable [Fact (7 ≤ p)] [NeZero N] {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O]
  [Algebra ℤ_[p] O] [Ints p O] {X : Side p K} {T S : Set (Pl K)} {𝒱 : Weight N} {w : P → ℤ} {δ : Fin N → (Af K)ˣ →* Oˣ} {a : Pl K → ℕ → O} {θ : ((Af K)ˣ → O) → 𝕆 O → Prop}

variable {𝔰} in
theorem Occurs.exists_euler (occ : Occurs 𝔰 X T S δ a θ) (hS : 𝔰.IsModulus S) (lev : IsLev p T) (le : T ⊆ S) (cls : IsClassical 𝔰 X T δ 𝒱 w)
    : ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (A : Pl K → ℕ → Matrix J J O) (m : J → O) (s : J → Finset I)
      (x : _) (r : _) (h : I → Mat K N N → O), m ≠ 0 ∧ (∀ v ∉ S, A v 0 = 1 ∧ ∀ n, A v n *ᵥ m = a v n • m) ∧
      IsEuler S (alg 𝔰 S 𝒱 (w ·.1)) (fun v n => (A v n).map Ints.e) s x r (Ints.e ∘ h ·) ∧
      ∀ j la t, IsClassFn S la → θ la t → m j • t = ∑ i ∈ s j, theta 𝔰 S la (x i) (r i) (h i) := by
  have := (Ints.inj (p := p) (self := ‹Ints p O›)).isDomain
  have := ‹Ints p O›.pid
  have : IsDiscreteValuationRing O := by
    refine { not_a_field' := fun e => ?_ }
    obtain ⟨π, z, lt, -⟩ := MC.Val.exists_gen p O
    obtain ⟨u, k⟩ := (isField_iff_maximalIdeal_eq.2 e).mul_inv_cancel z
    exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt (MC.Val.norm_le p u)).ne (by rw [← norm_mul, ← map_mul, k, map_one, norm_one])
  obtain ⟨D, h, hD⟩ := HidaTheory.exists_dat 𝔰 X lev cls
  exact HidaTheory.main h le hD hS occ

end ArtinAllFields.EF.Op.EulerCycleRatio
