import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergIntegrals.RowwiseSmoothing
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SemidefiniteForms
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.RowSmoothingIdentity
open LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer

theorem blk_val {x : LocalCorrespondence.LF} {n m j : ℕ} (hm : m ≤ n) (h : x.G m) (u : Fin j × Fin m → x.K) :
    LocalCorrespondence.blk n h u = (emb hm h * lw hm (of fun a b => u (a, b))).val := by
  refine Matrix.ext fun a b => ?_
  rw [embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply]
  simp only [LocalCorrespondence.blk, of_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp_all

theorem ev_unit {x : LocalCorrespondence.LF} {n : ℕ} (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  have h : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [LocalCorrespondence.ev, dif_pos h]
  congr 1
  exact Units.ext rfl

theorem blk_one {x : LocalCorrespondence.LF} {n m j : ℕ} (hm : m ≤ n) (u : Fin j × Fin m → x.K) :
    LocalCorrespondence.blk n (1 : x.G m) u = (lw hm (of fun a b => u (a, b))).val := by
  rw [blk_val hm, map_one, one_mul]

theorem unitriangular_iff_blockTriangular_and_diag {K : Type} [Field K] {m : ℕ} (u : GL (Fin m) K) :
    UniT u ↔ u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  refine ⟨fun h => ⟨fun i j l => by rw [h i j (le_of_lt l), one_apply_ne]; exact ne_of_gt l, fun i => by
    rw [h i i le_rfl, one_apply_eq]⟩, fun h i j l => ?_⟩
  rcases l.lt_or_eq with e | rfl
  · rw [h.1 e, one_apply_ne (ne_of_gt e)]
  · rw [h.2, one_apply_eq]

theorem superdiagonalSum_eq_sum_ite₂ {A : Type} [CommRing A] {m : ℕ} (u : Matrix (Fin m) (Fin m) A) :
    supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : i ⋖ j ↔ i.val + 1 = j.val := by rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  simp [e]

theorem irred_of {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Irred σ.π := by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ =>
      e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)

theorem whittakerSystem_of_functional_ne_zero {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ)
    (hΛ : ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      Λ (σ.π u b) = (D.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) (h0 : Λ ≠ 0) :
    WhittakerFunctionalData σ.π D.ψ Λ :=
  ⟨D.cont, D.ne, σ.smooth, irred_of σ, fun u hu y => by
    rw [superdiagonalSum_eq_sum_ite₂]; exact hΛ u ((unitriangular_iff_blockTriangular_and_diag u).1 hu).1 ((unitriangular_iff_blockTriangular_and_diag u).1 hu).2 y, h0⟩

theorem supp {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {n m : ℕ} (hmn : m < n) (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ)
    (hΛ : ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      Λ (σ.π u b) = (D.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b) (a : σ.V) :
    ∃ R : ℕ, ∀ (h : x.G m) (u : Fin (n - m - 1) × Fin m → x.K),
      LocalCorrespondence.ev (fun g => Λ (σ.π g a)) (LocalCorrespondence.blk n h u) ≠ 0 → ∀ p, ‖u p‖ ≤ (x.q : ℝ) ^ R := by
  by_cases h0 : Λ = 0
  · exact ⟨0, fun h u e => absurd (by rw [blk_val hmn.le, ev_unit, h0]; rfl) e⟩
  have S := whittakerSystem_of_functional_ne_zero D σ Λ hΛ h0
  obtain ⟨R, hR⟩ := ((x_supp S hmn.le (j := n - m - 1) (by omega) (n - m - 1) a).and
    (eventually_ge_atTop (0 : ℤ))).exists
  refine ⟨R.toNat, fun h u e p => ?_⟩
  rw [blk_val hmn.le, ev_unit] at e
  have := hR.1 h _ (fun b l => absurd b.2 (by omega)) e p.1 p.2
  rw [← Int.toNat_of_nonneg hR.2] at this
  exact this

end ArtinGaloisProofs.RowSmoothingIdentity
