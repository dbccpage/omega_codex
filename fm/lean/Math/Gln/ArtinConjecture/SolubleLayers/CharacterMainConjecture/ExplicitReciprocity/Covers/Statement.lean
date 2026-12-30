import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateLocalEquation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.Main
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Fractions.Main
noncomputable section
open Filter Topology
open scoped Nat
namespace ArtinSoluble.C.Rec.Cover
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι : Type} [Fintype ι] [DecidableEq ι] (G : Cover p K ι) (U : Unif p K) {a b : K} {c : ℂ_[p]}

theorem isAdic (ha : a ≠ 0) : G.D.IsAdic G.D (a • ·) := CoverLemmas.isAdic G ha
theorem act_one : G.act 1 = 1 := CoverLemmas.act_one G
theorem act_mul (ha : a ≠ 0) (hb : b ≠ 0) : G.act (a * b) = G.act a * G.act b := CoverLemmas.act_mul G ha hb
theorem norm_act (ha : a ≠ 0) (α : M p ι) : ‖G.act a α‖ = ‖α‖ := CoverLemmas.norm_act G ha α
theorem isOver_act (ha : a ≠ 0) : M.IsOver (CompletedUnramifiedIntegers p K) (G.act a) := (G.isAdic ha).isOver (G.smul_mor a)

theorem norm_sub_act [Nonempty ι] (hc : ‖c‖ = 1) (α : M p ι) :
    ‖c • G.act U.π α - α‖ = ‖α‖ := CoverLemmas.norm_sub_act G U.ne U.lt hc.le α

variable {G} {I : ι → Emb p K} {v : G.X} {Ψ Ψ' : K → ℂ_[p]} {k : Emb p K → ℤ}

theorem IsBase.smul (h : G.IsBase I v) (ha : a ≠ 0) : G.IsBase I (a • v) := CoverLemmas.base_smul h ha
theorem IsBase.exists_smul {v' : G.X} (h : G.IsBase I v) (h' : G.IsBase I v') : ∃ a : K, a ≠ 0 ∧ v' = a • v := CoverLemmas.exists_smul h h'
theorem IsBase.fractionHypotheses_smooth (h : G.IsBase I v) {χ : K →*₀ ℂ_[p]} (hχ : HasIntegerWeights χ k) (hk : ∀ i, 1 ≤ k (I i)) :
    G.FractionHypotheses I v (onUnits (smooth χ k)) k := ⟨h, isSchwartz_onUnits hχ, hk, .inl (by simp [onUnits])⟩

namespace FractionHypotheses
theorem toDisc (h : G.FractionHypotheses I v Ψ k) :
    G.D.FractionHypotheses (fun i => G.q (I i) ^ (k (I i)).toNat) (fun a : K => a • v) Ψ (∏ τ, G.q τ ^ (-k τ).toNat)
      (∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ ^ (k τ).toNat) := CoverLemmas.toDisc h
theorem frac_add (h : G.FractionHypotheses I v Ψ k) (h' : G.FractionHypotheses I v Ψ' k) :
    G.frac I v (Ψ + Ψ') k = G.frac I v Ψ k + G.frac I v Ψ' k := CoverLemmas.frac_add h h'
theorem frac_smul (h : G.FractionHypotheses I v Ψ k) (c : ℂ_[p]) : G.frac I v (c • Ψ) k = c • G.frac I v Ψ k := CoverLemmas.frac_smul h c
theorem frac_perm (h : G.FractionHypotheses I v Ψ k) (s : Equiv.Perm ι) : G.frac (I ∘ s) v Ψ k = Equiv.Perm.sign s • G.frac I v Ψ k := by
  have h0 := h.toDisc
  have e : Finset.univ.image (I ∘ s) = Finset.univ.image I := by rw [← Finset.image_image, Finset.image_univ_equiv]
  have e' := Matrix.permMatrix_mulVec (σ := s) (v := fun i => G.q (I i) ^ (k (I i)).toNat)
  rw [Cover.frac, e, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ_[p], ← Disc.mul_const (D := G.D), Cover.frac,
    h0.mul_frac (Disc.const_mem trivial)]
  refine (congrArg (G.D.frac · (fun a : K => a • v) Ψ (∏ τ, G.q τ ^ (-k τ).toNat)
    (∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ ^ (k τ).toNat)) e'.symm).trans ?_
  refine Disc.FractionHypotheses.frac_congr (fun i j => ?_) { h0 with num := CoverLemmas.smul_hol _ h0.num } { h0 with zeros := ?_ } (by
    rw [Matrix.det_permutation]; convert Submodule.zero_mem _
    ext x; obtain h | h := Int.units_eq_one_or (Equiv.Perm.sign s) <;> simp [h])
  · simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; split_ifs <;> simp
  · rw [e']
    exact ⟨fun i => h0.zeros.mem (s i), fun i => h0.zeros.zero (s i), h0.zeros.inj, h0.zeros.cont, h0.zeros.proper,
      fun ρ hρ U hU t => h0.zeros.near ρ hρ U hU (s.surjective.forall.2 t)⟩
theorem frac_base (h : G.FractionHypotheses I v Ψ k) (ha : a ≠ 0) : G.frac I (a • v) (fun x => Ψ (a * x)) k = G.frac I v Ψ k := CoverLemmas.frac_base ha
theorem act_frac (h : G.FractionHypotheses I v Ψ k) (ha : a ≠ 0) :
    G.act a (G.frac I v Ψ k) = (algChar k a)⁻¹ • G.frac I v (fun x => Ψ (a * x)) k := CoverLemmas.act_frac h ha
theorem mul_frac (h : G.FractionHypotheses I v Ψ k) {τ : Emb p K} (hτ : τ ∉ Set.range I) :
    G.D.mul (G.q τ) (G.frac I v Ψ k) = G.frac I v Ψ (k - Pi.single τ 1) := CoverLemmas.mul_frac h hτ
theorem tendsto_frac (h : G.FractionHypotheses I v Ψ k) (h1 : ∀ a, Ψ a ≠ 0 → ‖a‖ = 1) :
    Tendsto (fun n : ℕ => (∏ τ ∈ (Finset.univ.image I)ᶜ, G.q τ v) ^ n ! •
      G.frac I v Ψ fun τ => if τ ∈ Finset.univ.image I then k τ else k τ + n !) atTop (𝓝 (G.frac I v Ψ k)) := CoverLemmas.tendsto_frac h h1
end FractionHypotheses

variable {χ : K →*₀ ℂ_[p]}

theorem IsBase.frac_smul_base (h : G.IsBase I v) (hχ : HasIntegerWeights χ k) (hk : ∀ i, 1 ≤ k (I i)) (ha : a ≠ 0) :
    G.frac I (a • v) (onUnits (smooth χ k)) k - smooth χ k a • G.frac I v (onUnits (smooth χ k)) k ∈ G.cob U (χ U.π) := CoverLemmas.frac_smul_base U h hχ hk ha

theorem IsBase.frac_fourier (z : P.Roots p) (h : G.IsBase I v) (hχ : HasIntegerWeights χ k) (hk : ∀ τ, 1 ≤ k τ ↔ τ ∈ Set.range I)
    (h1 : ∃ a ≠ 0, smooth χ k a ≠ 1) :
    G.frac I v (fourier z (onUnits (smooth χ k)⁻¹)) k - invGamma z U (smooth χ k) • G.frac I v (onUnits (smooth χ k)) k ∈
      G.cob U (χ U.π) := CoverLemmas.frac_fourier U z h hχ hk h1

end ArtinSoluble.C.Rec.Cover
