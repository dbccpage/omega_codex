import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralProjection.HeckeOperator
import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralProjection
open NumberField DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW

section ind
variable {F : Type} [Field F] [NumberField F] {N : ℕ}

def Eig (u : RamanujanSelberg.Pl F) (a : Multiset ℂ) (v : RamanujanSelberg.G F N → ℂ) : Prop :=
  ∀ ϖ, RamanujanSelberg.Unif u ϖ → ∀ j ≤ N, ∀ g, RamanujanSelberg.hecke u (RamanujanSelberg.blockScalarDiagonal j ϖ) v g =
    ↑√(RamanujanSelberg.q u) ^ (j * (N - j)) * a.esymm j * v g

theorem eventually_heckeEigen_of_mem_formSpace {f v : RamanujanSelberg.G F N → ℂ} (hv : v ∈ ArtinGalois.Aut.SatakeSpan f) :
    ∀ᶠ u : RamanujanSelberg.Pl F in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u f a → Eig u a v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨-, -, hxs⟩ := hx
    filter_upwards [hxs] with u hu
    intro a ha ϖ hϖ j hj g
    exact (hu a ha).2.2 ϖ hϖ j hj g
  | zero =>
    refine Filter.Eventually.of_forall fun u a _ ϖ _ j _ g => ?_
    rw [← heckeL_apply, map_zero]
    simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with u h1 h2
    intro a ha ϖ hϖ j hj g
    rw [← heckeL_apply, map_add, Pi.add_apply, heckeL_apply, heckeL_apply, h1 a ha ϖ hϖ j hj g,
      h2 a ha ϖ hϖ j hj g, Pi.add_apply]
    ring
  | smul c x _ hx =>
    filter_upwards [hx] with u h1
    intro a ha ϖ hϖ j hj g
    rw [← heckeL_apply, map_smul, Pi.smul_apply, heckeL_apply, h1 a ha ϖ hϖ j hj g, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
end ind

theorem indep_of {k : Fld} [NumberField k] [IsCMField k] {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw}
    (hD : ∀ τ τ' : ArtinGalois.PW.Mem Tw i,
      (∀ᶠ w in Filter.cofinite, ∀ hw : w ∉ Tw.S, τ.1 ⟨w, hw⟩ = τ'.1 ⟨w, hw⟩) → τ = τ')
    (v : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ) (hv : ∀ τ, ArtinGalois.AutomorphicHeckeAnalysis.Mz.IsVectorOfMember τ (v τ))
    (hs : ∀ x, ∑ᶠ τ, v τ x = 0) : ∀ τ, v τ = 0 := by
  let _ : Fintype (ArtinGalois.PW.Mem Tw i) := Fintype.ofFinite _
  choose f hf hvf using hv
  have hsat : ∀ τ w (hw : w ∉ Tw.S), RamanujanSelberg.Sat w (f τ) (τ.1 ⟨w, hw⟩) := by
    intro τ w hw
    obtain ⟨hc, hm⟩ := hf τ
    exact hm.2.2.1 ⟨w, hw⟩
  let C : Set (RamanujanSelberg.Pl k) := {u | u ∉ Tw.S ∧ ∀ τ, ∀ a, RamanujanSelberg.Sat u (f τ) a → Eig u a (v τ)}
  have hCc : ∀ᶠ u in Filter.cofinite, u ∈ C := by
    have h1 : ∀ᶠ u : RamanujanSelberg.Pl k in Filter.cofinite, u ∉ Tw.S := (Tw.S.finite_toSet).compl_mem_cofinite
    have h2 : ∀ᶠ u : RamanujanSelberg.Pl k in Filter.cofinite, ∀ τ, ∀ a, RamanujanSelberg.Sat u (f τ) a → Eig u a (v τ) :=
      Filter.eventually_all.2 fun τ => eventually_heckeEigen_of_mem_formSpace (hvf τ)
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  let P := {p : (u : RamanujanSelberg.Pl k) × ℕ × (u.adicCompletion k)ˣ // p.1 ∈ C ∧ RamanujanSelberg.Unif p.1 p.2.2 ∧ p.2.1 ≤ 2 * n + 1}
  let T : P → (RamanujanSelberg.G k (2 * n + 1) → ℂ) →ₗ[ℂ] (RamanujanSelberg.G k (2 * n + 1) → ℂ) := fun p =>
    heckeL p.1.1 (RamanujanSelberg.blockScalarDiagonal p.1.2.1 p.1.2.2)
  let lam : ArtinGalois.PW.Mem Tw i → P → ℂ := fun τ p =>
    ↑√(RamanujanSelberg.q p.1.1) ^ (p.1.2.1 * (2 * n + 1 - p.1.2.1)) * (τ.1 ⟨p.1.1, p.2.1.1⟩).esymm p.1.2.1
  have heig : ∀ τ ∈ Finset.univ, ∀ p, T p (v τ) = lam τ p • v τ := by
    intro τ _ p
    funext g
    exact p.2.1.2 τ _ (hsat τ p.1.1 p.2.1.1) p.1.2.2 p.2.2.1 p.1.2.1 p.2.2.2 g
  have hdist : ∀ τ ∈ Finset.univ, ∀ τ' ∈ Finset.univ, τ ≠ τ' → ∃ p, lam τ p ≠ lam τ' p := by
    intro τ _ τ' _ hne
    by_contra hall
    push_neg at hall
    apply hne
    apply hD
    filter_upwards [hCc] with u hu
    intro hw
    obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.WeakTransferDataEquality.exists_unif u
    have hq : ((√(RamanujanSelberg.q u) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (ArtinGaloisProofs.WeakTransferDataEquality.q_pos u))
    apply eq_of_esymm (N := 2 * n + 1) _ _ (hsat τ u hw).1 (hsat τ' u hw).1
    intro j hj
    have := hall ⟨⟨u, j, ϖ⟩, hu, hϖ, hj⟩
    exact mul_left_cancel₀ (pow_ne_zero _ hq) this
  have hsum : ∑ τ ∈ Finset.univ, v τ = 0 := by
    funext x
    rw [Finset.sum_apply]
    have := hs x
    rwa [finsum_eq_sum_of_fintype] at this
  intro τ
  exact indep_eig T lam Finset.univ v heig hdist hsum τ (Finset.mem_univ _)

end ArtinGaloisProofs.HeckeSpectralProjection
