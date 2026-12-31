import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.FourierTransform.Main
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.Stabilisation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.FourierRiemannSums.FourierEquivariance
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing
namespace ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b]

namespace Stage
variable (𝔰 : Stage Q K F) {Y : Set (Mat K N N)}

variable (N) in
theorem isDist_fourier : Kron.IsDist (dom p 𝔰.j K N) 𝔰.fourier := by
  intro U U' hU hU' hd
  have hUU' : Kron.IsTest (dom p 𝔰.j K N) (U ∪ U') :=
    ⟨hU.compact.union hU'.compact, hU.isOpen.union hU'.isOpen, Set.union_subset hU.sub hU'.sub⟩
  funext l
  obtain ⟨m, h1, h2, h3⟩ := ((ArtinAllFieldsProofs.AdelicMatrixGridSums.fourier_spec 𝔰 hU l).and
    ((ArtinAllFieldsProofs.AdelicMatrixGridSums.fourier_spec 𝔰 hU' l).and (ArtinAllFieldsProofs.AdelicMatrixGridSums.fourier_spec 𝔰 hUU' l))).exists
  apply Subtype.ext
  rw [Pi.add_apply, Subring.coe_add, h1, h2, h3]
  unfold ArtinAllFieldsProofs.AdelicMatrixGridSums.riemann
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hd' := Set.disjoint_left.1 hd
  simp only [Set.mem_union]
  split_ifs <;> simp_all

theorem fourier_zero (h : ∀ y ∈ Y, idem (wild p K) • (y - 1) ≠ 0) : 𝔰.fourier Y = 0 := by
  have hz : ∀ l ξ : SquareMatrix₁₃ N K, 𝔰.pt l ξ ∉ Y := fun l ξ hy => h _ hy (by
    refine Matrix.ext fun a b => ArtinSoluble.Z.K.Ad.ev_ext (k := K) fun w => ?_
    simp only [Stage.pt, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, Matrix.map_apply, map_mul, map_sub, map_add,
      ArtinSoluble.Z.K.Ad.ev_idem, Matrix.zero_apply, map_zero]
    by_cases hp : w ∈ wild p K
    · have hj : w ∉ wild 𝔰.j K := fun hj => ArtinAllFieldsProofs.AdelicMatrixGridSums.not_wild_p 𝔰 hj hp
      have hpj : w ∈ wild (p * 𝔰.j) K := by
        show ((p * 𝔰.j : ℕ) : 𝓞 K) ∈ w.asIdeal
        rw [Nat.cast_mul]; exact w.asIdeal.mul_mem_right _ hp
      simp [hp, hj, hpj]
    · simp [hp])
  funext l
  have hex : ∃ w : Witt p, ∀ᶠ m : ℕ in atTop, (w : ℂ_[p]) = ArtinAllFieldsProofs.AdelicMatrixGridSums.riemann 𝔰 Y l m :=
    ⟨0, Eventually.of_forall fun m => by unfold ArtinAllFieldsProofs.AdelicMatrixGridSums.riemann; simp [hz]⟩
  have hm : ∀ᶠ m : ℕ in atTop, ((𝔰.fourier Y l : Witt p) : ℂ_[p]) = ArtinAllFieldsProofs.AdelicMatrixGridSums.riemann 𝔰 Y l m :=
    Classical.epsilon_spec hex
  obtain ⟨m, hm⟩ := hm.exists
  apply Subtype.ext
  rw [hm, Pi.zero_apply]
  unfold ArtinAllFieldsProofs.AdelicMatrixGridSums.riemann
  simp [hz]

theorem fourier_move (h : Kron.IsTest (dom p 𝔰.j K N) Y) (γ l) : 𝔰.fourier (move (wild p K)ᶜ γ '' Y) (γ.2.val * l * γ.1⁻¹.val) = 𝔰.fourier Y l :=
  ArtinAllFieldsProofs.AdelicMatrixGridSums.fourier_move_eq 𝔰 h γ l

theorem good_fourier (h : Kron.IsTest (dom p 𝔰.j K N) Y) {𝒰 : Set (Submodule k (SquareMatrix₁₃ N K))} (ch : IsChain (· ≤ ·) 𝒰) (g : ∀ U ∈ 𝒰, U = ⊥ ∨ GoodOn p 𝔰.j U Y) :
    Good 𝔰.cut 𝒰 (𝔰.fourier Y) :=
  have := Fact.mk 𝔰.prime
  FourierTransform₂.good_four 𝔰.coprime 𝔰.ker_e (ArtinSoluble.L.Op.Ker.isUnit_witt 𝔰.coprime) h ch g

theorem ratTerm_fourier : ∃ c : (Witt p)ˣ, ∀ (a b : ℕ) [NeZero a] [NeZero b] Y, Kron.IsTest (dom p 𝔰.j K (a + b)) Y → ∀ᶠ n in big p, ∀ l,
    ratTerm p n (𝔰.fourier Y) l = c ^ (a * b) * integ (𝔰.fourier · l.1) fun y₁ => integ (𝔰.fourier · l.2) fun y₂ => (tameTerm p n Y (y₁, y₂) : Witt p) :=
  have := Fact.mk 𝔰.prime
  FourierTransform₂.term_four K 𝔰.coprime 𝔰.ker_e (ArtinSoluble.L.Op.Ker.isUnit_witt 𝔰.coprime)

end ArtinAllFields.EF.Op.Stage
