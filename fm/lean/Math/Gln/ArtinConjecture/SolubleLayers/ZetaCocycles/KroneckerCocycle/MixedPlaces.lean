import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Uniformisation
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Rigidity
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.Pairing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.PolarParts
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.ConjugateTypes
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K
open ArtinSoluble.P ArtinSoluble.P.Phase
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {C : Type} [NormedField C]
  [NormedAlgebra (PadicAlgCl p) C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p]
  (T : FlipDat X B f) (L : Cover B f κ)

theorem FlipDat.tendsto_cofinite_zero_locFn {n : Type} [Fintype n] [DecidableEq n] (r s : ℕ) (x : n → Af k) {m : ℕ} (hm : m ≠ 0) (e e') :
    Tendsto (L.tv r (T.locFn L r s x m e) e') cofinite (𝓝 0) := ResidueDiscCover.tendsto_tv_cofinite_zero L T.seven (ResidueDiscCover.locFn_analytic T L r s x hm e) e'

theorem ResidueDiscCover.IsUnif.form_frac {X₀ : CMTypeData k p} {𝔾 : ResidueDiscCover.Grp k p} {Y ev} (h : ResidueDiscCover.IsUnif (𝔾 := 𝔾) X Y ev) (s : X₀.Same X) {n : Type} [Fintype n]
    [DecidableEq n] [Nonempty n] {Z : Set (n → Af k)} (hZ : X₀.IsFin Z) {Λ} (hΛ : ResidueDiscCover.IsForm (Z ∩ zeroAt X₀.conn) Λ) {μ : _ → _ → ℂ_[p]}
    (E : ∀ a, X₀.IsParam Z a → ∀ F ∈ X₀.stalk ⊤ Z, μ F a = Λ (ResidueDiscCover.sym ev F a)) {t} (ht : X.HasValues Z μ t) {φ} (hφ : IsSchwartz Z φ) (e) :
    Λ (ResidueDiscCover.frac X Y φ e) = (-1) ^ dim k n * X.per e * t (X.frac φ e) := by
  obtain ⟨S, le, c, o, F, m, a, P, H⟩ := h.exists_presents (by rwa [CMTypeData.IsFin, s.conn]) hφ e
  rw [← ht S le c o _ F a P, E a (by simpa only [CMTypeData.IsParam, CMTypeData.Near, CMTypeData.core, ResidueDiscCover.TowerGerms.stalk_same s, s.tube, s.mixed] using P.1) F
    ((ResidueDiscCover.TowerGerms.stalk_same s _ _).le m), ← smul_eq_mul, ← map_smul, ← sub_eq_zero, ← map_sub, ← norm_le_zero_iff]
  rw [s.conn] at H
  exact hΛ.bound _ (continuousOn_const.congr fun y i => sub_eq_zero.2 (H y i)) 0 le_rfl fun y i => norm_le_zero_iff.2 (sub_eq_zero.2 (H y i))

theorem local_flip : ∃ cs : FlipCst k p C f, (∀ r, (T.cm cs 0).Same (T.cm cs r)) ∧
    ∀ (n : Type) [Fintype n] [DecidableEq n] [Nonempty n], ∃ sg : ℕ → ℤˣ, ∀ Z : Set (n → Af k), (T.cm cs 0).IsFin Z →
      ∀ μ, (T.cm cs 0).IsResidue Z μ → ∀ w ∈ (T.cm cs 0).mult,
        ∃ ν : (n × Bool → IntAwayPrime p) → AdelicDistribution k p n, (∀ α, IsDist (ν α)) ∧ ∀ r t, (T.cm cs r).HasValues Z μ t →
          ∀ x m, m ≠ 0 → coset (insert w X.conn) x m ⊆ Z → ∀ s, T.IsDen s x → ∀ e, sg r • T.value L cs ν r s x m e =
            T.c ((T.cm cs r).per e * t ((T.cm cs r).frac (schwartz (insert w X.conn) x m) e)) := by
  obtain ⟨cs, 𝔾, Y, hv, M⟩ := ResidueDiscCover.exists_model T L
  obtain ⟨ev, h⟩ := ResidueDiscCover.exists_isUnif (Y 0)
  have (r : ℕ) : ∃ b, (T.cm cs 0).Same (X.flip (T.τ true r) b) ∧ ResidueDiscCover.IsUnif (X.flip (T.τ true r) b) (Y r) ev := by
    obtain ⟨b, s⟩ := ResidueDiscCover.types_same T (cs.b 0) r
    exact h.exists_idele (X.flip (T.τ true r) b) (Y r) (ResidueDiscCover.exists_isUnif _) s (hv r)
  choose b S U using this
  refine ⟨{ cs with b := b }, fun r => ResidueDiscCover.TowerGerms.same_trans (S 0) (S r), fun n _ _ _ => ?_⟩
  obtain ⟨sg, M⟩ := M n
  refine ⟨fun r => ((-1) ^ dim k n)⁻¹ * sg r, fun Z hZ μ hμ w hw => ?_⟩
  obtain ⟨Λ, F, E⟩ := (U 0).exists_form (U 0).isWitt hZ hμ
  obtain ⟨ν, d, M⟩ := M _ inter_subset_right Λ F w hw
  refine ⟨ν, d, fun r t ht x m hm le s hs e => ?_⟩
  have φ := (isSchwartz_schwartz (insert w X.conn) x hm).2.2
  rw [mul_smul, inv_smul_eq_iff]
  refine (M r x m hm s hs e).trans ((congrArg T.c ((U r).form_frac (ResidueDiscCover.TowerGerms.same_trans (S 0) (S r)) hZ F E ht
    ⟨φ.1, φ.2, fun y i => φ.3 y fun j => i (le j)⟩ e)).trans ?_)
  rw [mul_assoc, map_mul, Units.smul_def, zsmul_eq_mul]
  exact congrArg₂ _ (by simp) rfl

end ArtinSoluble.Z.K
