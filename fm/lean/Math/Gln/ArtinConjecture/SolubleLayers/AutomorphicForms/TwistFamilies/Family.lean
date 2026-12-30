import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.CongruentCharacter
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Grading
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.BoundaryValue
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.LocalPairing.MomentBoundaryValues
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter CharacterExtensions
open PadicHodge (Qp Γ)

open ArtinSoluble.D.Tests.MomentBoundaryValues in
theorem CharacterExtensions.exists_dot {p m : ℕ} [Fact p.Prime] {C σ : Type} [NormedField C] [NormedAlgebra (Qp p) C] (B : Boundary p C) [Fintype σ] (ℓ)
    {l : Fin m → Chars p σ → ℕ → Qp p} (h : ∀ j, ∃ a : MvPowerSeries σ B.F, Bdd a ∧ ∀ χ, B.Takes atTop (ev a χ) fun n => algebraMap _ C (l j χ n))
    {y : Fin m → Chars p σ → Qp p} (k : ∀ j, IsIwasawa (y j)) :
    ∃ a : MvPowerSeries σ B.F, Bdd a ∧ ∀ χ, B.Takes atTop (ev a χ) fun n => algebraMap _ C (∑ j, l j χ n * y j (B.θ ℓ n * χ)) := by
  obtain ⟨a, b, t⟩ : ∑ j, (fun x : ZMod 1 × _ × ℕ => algebraMap _ C (l j x.2.1 x.2.2)) * (fun x => algebraMap _ C (y j (B.θ ℓ x.2.2 * x.2.1))) ∈ bv B 0 fun _ => .univ :=
    sum_mem fun j _ => mul_mem ((h j).imp fun a t => ⟨t.1, fun _ χ _ => ⟨(t.2 χ).1, (t.2 χ).2.filter_mono inf_le_left⟩⟩) 
      (by simpa only [mul_comm (B.θ ℓ _)] using iwasawa_mem_boundaryValues B (0 : ZMod 1) (fun _ => .univ) ℓ (k j))
  exact ⟨a, b, fun χ => ⟨(t 0 χ trivial).1, (eventually_inf_principal.1 (t 0 χ trivial).2).mono fun n e => (e (Subsingleton.elim _ _)).trans (by simp)⟩⟩

theorem deRhamCriterionTriangular_holds : ArtinGalois.TriangularDeRhamStatements.DeRhamCriterionTriangular := by
  rintro p _ h7 f f0 C _ _ B H σ _ π ℓ U _ _ _ ρ r d η hf hπ hℓ hρ ⟨b₀, tri⟩ hr
  have : NeZero f := ⟨f0.ne'⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen hf.1).isCompact
  rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin] at hr
  obtain ⟨e, tri, sm⟩ := exists_small hρ b₀ fun g _ _ l => (tri g g.2).1 l
  obtain ⟨Λ, _, _, _, _, τ, x₀, ω, x, hτ, h₀, hω, good, disc, same, eq⟩ := exists_family (by omega) hf hr B.toRoots hπ hℓ _ (mat_cont hρ e) tri sm
  obtain ⟨b, m, k, l, gr⟩ := exists_graded h7 hf hr B.toRoots hτ h₀ hω good.frequently
  choose a bd t using fun c (hc : IsFamily H π ρ c) ν i => exists_dot B ℓ (fun j => exists_value h7 B disc b (l ν i j)) fun j => hc.2 _ (k j).1.2 (e.coord (k j).2)
  classical
  refine ⟨fun c => if h : IsFamily H π ρ c then a c h else 0, fun c ν i => ?_, fun χ => ⟨1, _,
    (gr _ (disc.pt χ) (same χ)).mono fun n => graded_map e.equivFun fun g m u => ?_, fun c hc ν i => ?_⟩⟩
  · dsimp only; split_ifs; exacts [bd .., ⟨0, by simp⟩]
  · exact (eq χ n ⟨g, m⟩ _).trans ((congrArg _ ((ρ g).toMatrix_mulVec_repr e e u)).trans (e.equivFun.map_smul _ _).symm)
  · simp only [dif_pos hc, Pi.one_apply, Units.val_one, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact t c hc ν i χ

theorem twistFamily_successive_extensions (p : ℕ) [Fact p.Prime] : PadicPeriodTheoremForCharacter p := fun h7 f f0 C _ _ B H σ _ π ℓ μ r hf hπ hℓ h hr => by
  have e (g u) : P.ofChar μ g u = (μ g).1 • u := rfl
  have one : μ 1 = 1 := by simpa using h.1 1 H.one_mem 1 H.one_mem
  exact deRhamCriterionTriangular_holds p h7 f f0 C B H σ π ℓ _ (P.ofChar μ) r 1 (fun _ => μ) hf hπ hℓ ⟨by ext; simp [e, one], fun a m b n => by ext; simp [e, h.1 a m b n],
    fun φ u => by simp only [e, map_smul]; exact h.2.smul continuousOn_const⟩
    ⟨.singleton _ _, fun g _ => ⟨fun _ _ l => (l.ne (Subsingleton.elim _ _)).elim, by simp [LinearMap.toMatrix_apply, e]⟩⟩ (by simpa)

end ArtinSoluble.X.CohomologyInFamilies
