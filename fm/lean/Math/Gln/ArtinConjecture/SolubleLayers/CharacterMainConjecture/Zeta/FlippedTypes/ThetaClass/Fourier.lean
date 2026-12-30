import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ThetaClass.HaarCosetSums
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open NumberField IsDedekindDomain Filter Topology Matrix
open Z.K hiding Pl emb psi
variable {k F n : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] [Fintype n] [DecidableEq n]
  {p : ℕ} [Fact p.Prime] (β : Module.Basis n k F) (b : (Af k)ˣ)

theorem exists_haar (X : CMTypeData k p) (h : X.mixed = ∅) : ∃ c : ℂ,
    ‖X.ι c‖ ^ 2 * ∏ σ ∈ X.Φ, ‖X.ι (σ (Algebra.discr k β)) * padicEmb X.ι σ b.val ^ (2 * Fintype.card n)‖ = 1 ∧
    ∀ (A : Type) [Fintype A] (a : A → ℂ) (x : A → n → Af k) (M : ℕ) (γ : F) (G : F × F → ℂ), M ≠ 0 → γ ≠ 0 →
      (∀ z, ∑ q, (box .univ (x q) (M : k)).indicator (fun _ => a q) (cd β b X.conn z) = G z) →
      (∀ z, G z ≠ 0 → ∀ v ∈ ov F X.conn, v.valuation F (γ * z.2) = 1) →
      ∀ l, ∑ q, a q * schwartz X.conn (x q) M (scaledAdelicCoordinates β b⁻¹ (γ * l)) =
        c * nrm (ov F X.conn) γ * transform (ov F X.conn) (fun z => G (γ * z.1, (γ * z.2.1)⁻¹)) l := by
  have fin (K : Type) [Field K] [NumberField K] : {v : Pl K | (p : 𝓞 K) ∈ v.asIdeal}.Finite := by
    simpa only [Ideal.dvd_span_singleton] using Ideal.finite_factors (I := .span {(p : 𝓞 K)}) (by simp [NeZero.ne p])
  have pk (w) (m : w ∈ X.conn) : (p : 𝓞 k) ∈ w.asIdeal := (exists_induces X.ι w).1 (m.imp fun _ => And.right)
  have pF (v) (m : v ∈ ov F X.conn) : (p : 𝓞 F) ∈ v.asIdeal := map_natCast (algebraMap (𝓞 k) (𝓞 F)) p ▸ pk _ m
  obtain ⟨P, hP⟩ := ((fin k).subset pk).exists_finset_coe
  obtain ⟨V, hV⟩ := ((fin F).subset pF).exists_finset_coe
  obtain ⟨b₀, b0, hb, -⟩ := HaarVolumes.exists_val P fun w => -(Ad.val w b.1).log
  simp only [neg_neg, fun w => WithZero.exp_log (b.isUnit.map (Ad.val w)).ne_zero] at hb
  have ne := mul_ne_zero (Algebra.discr_not_zero_of_basis k β) (pow_ne_zero (2 * Fintype.card n) b0)
  refine ⟨√(HaarVolumes.ab P (Algebra.discr k β * b₀ ^ (2 * Fintype.card n))), ?_, ?_⟩
  · rw [← norm_pow, ← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (HaarVolumes.ab_pos P ne).le, ← HaarVolumes.norm_ab X h hP.symm ne]
    refine congrArg _ (Finset.prod_congr rfl fun σ m => ?_)
    obtain ⟨w, i, -⟩ := existsUnique_induces X.ι σ
    obtain ⟨e, -, h1, h2, h3⟩ := padicEmb_spec i
    have := (Ad.v_alg b₀).trans (hb w (hP.superset ⟨σ, m, i⟩))
    have : ‖padicEmb X.ι σ b.1‖ = ‖X.ι (σ b₀)‖ := by rw [h3, ← h1]; exact ((h2 _ _).2 this.ge).antisymm ((h2 _ _).2 this.le)
    simp only [map_mul, map_pow, norm_mul, norm_pow, this]
  rw [← hV] at pF ⊢; rw [← hP] at hV ⊢
  exact fun A _ a x M γ G => HaarVolumes.sum_schwartz β b (Set.ext_iff.1 hV) (fun v m => HaarVolumes.dif_eq X.unr (pF v m)) b0 hb

end ArtinSoluble.C.Zeta.Flip.ThetaClass
