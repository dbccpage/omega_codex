import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Kernels.Defs
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}

variable (K 𝒦 𝒱) in
structure Reader where
  U : Subgroup (FiniteAdelicGeneralLinear₂ K N)
  ϰ : U →* ℂ_[p]ˣ
  read : Kern K 𝒦 𝒱 →L[ℂ_[p]] ℂ_[p]

structure Reader.Reads (r : Reader K 𝒦 𝒱) (Z : Zeta F N 𝔰.𝔭 X) (S : Set (RamanujanSelberg.Pl K)) (Λ : ∀ v, Line (𝒦 v) N) (π : ArtinSoluble.Z.Form) (C : ℝ) : Prop where
  neat : IsNeat r.U
  fits : Fits X 𝒱 neat r.ϰ S Λ
  bound : ∀ k (M : ℝ), 0 ≤ M → (∀ τ a a' i j, ‖(k : Kern K 𝒦 𝒱) τ a a' i j‖ ≤ M) → ‖r.read k‖ ≤ C * M
  eq : ∃ (η : _) (z : AdelicCochain K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) →L[ℂ_[p]] ℂ_[p]), ClassOf X neat r.ϰ π η ∧ z η = 1 ∧
    (∀ ξ, Exact (X.level 𝒱 neat r.ϰ).IsCo ξ → z ξ = 0) ∧ ∀ k (T : Set (RamanujanSelberg.Pl K)), T.Finite → IsZeta X r.ϰ T k →
      (∀ e : Kern K 𝒦 𝒱 →L[ℂ_[p]] ℂ_[p], (∀ (A : Op.Aux p K) f t, S ⊆ A.S → IsFun p A.S f → e (kerOf r.ϰ Z A f t) = 0) → e k = 0) →
      (∀ w s (g : (Λ w).J), kernelTranslate X s (atP X w g) k = ((Λ w).ϰ g : ℂ_[p]) • k) → r.read k = z (cap (Z.fund r.U) k η)

variable (𝔰) (W : Basic) (L : LimitField p) [B.Over L.toSubgroup]

structure Site where
  K : IntermediateField ℚ Qb
  [nf : NumberField K]
  [alg : Algebra B.F₀ K]
  [tower : IsScalarTower B.F₀ K Qb]
  X : Frame 𝔰.Q K fun v : B.PrimesAboveP L => v.K
  Z : Zeta (fun v : B.PrimesAboveP L => 𝔰.F v.K) W.N 𝔰.𝔭 X

attribute [instance] Site.nf Site.alg Site.tower

variable {W L} {Λ R A : Type} [CommRing Λ] [IsLocalRing Λ] {Y : Fam.Forms B W L Λ} [CommRing R] [Algebra ℂ_[p] R] [NormedCommRing A]
  [NormedAlgebra ℂ_[p] A] [Algebra R A]

structure Jet.HasAnalyticScalars (J : Jet Y R A) : Prop where
  countable : Y.pts.Countable
  euler : ∀ v, Place.ofSeq p v ∉ Y.S₀ → ∀ i, ∃ a, J.Has (fun x m => ((Y.π x m).H B.ι (v m)).coeff i) a
  cen : ∀ ω : Y.pts → ℕ → GQ → ℂ_[p], (∀ x : Y.pts, ∀ᶠ m in NatHyperfilter, Fam.IsCC B (Y.π x m) (ω x m)) → ∀ s, ofSeq p s ∈ L.toSubgroup →
    ∃ a, J.Has (fun x m => ω x m (s m)) a
  read : ∀ (st : ℕ → Site 𝔰 W L) (T : ∀ m, Set (RamanujanSelberg.Pl (st m).K)), Z.IsFieldSeq L.toSubgroup (fun m => (st m).K.fixingSubgroup) →
    (∀ᶠ m in NatHyperfilter, (st m).X.Along (J.e · m) ∧ (T m).Finite ∧ (T m).Nonempty ∧ T m ⊆ tame p _) →
    (∀ v, Place.ofSeq p v ∈ Y.S₀ → ∀ᶠ m in NatHyperfilter, v m ∈ above p (T m)) →
    ∃ (C : ℝ) (r : Y.pts → ∀ m, Reader (st m).K (fun v : B.PrimesAboveP L => v.K) (𝔰.𝒱 W)),
      (∀ x : Y.pts, ∀ᶠ m in NatHyperfilter, (r x m).Reads (st m).Z (T m) J.line (Y.π x m) C) ∧
      ∀ (𝔞 : ∀ m, Op.Aux p (st m).K) (f : ∀ m, (FiniteAdeles₈ (st m).K)ˣ → ℂ_[p]) t, (∀ᶠ m in NatHyperfilter, T m ⊆ (𝔞 m).S ∧ IsFun p (𝔞 m).S (f m)) →
        (∀ m y, f m y = 0 ∨ f m y = 1) → ∃ a, J.Has (fun x m => (r x m).read (kerOf (r x m).ϰ (st m).Z (𝔞 m) (f m) t)) a

end ArtinSoluble.L.Multivectors
