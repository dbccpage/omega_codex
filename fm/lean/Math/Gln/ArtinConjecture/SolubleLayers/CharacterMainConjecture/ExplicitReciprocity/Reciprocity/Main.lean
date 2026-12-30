import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.TowerClasses
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Transport
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.DualMap
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Fourier
open PadicHodge
namespace ArtinSoluble.C.Rec.Ab
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K)

theorem exists_isExp {χ : Char p 𝒢} {k : Emb p K → ℤ} (h : HasIntegerWeights (χ.on A.art) k) {s : Γ p} (hk : 1 ≤ k (emb K s)) :
    ∃ h, IsExp K z (A.toGal χ) s (k (emb K s)) h := by
  have := A.two_le_finrank
  obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
  obtain ⟨T⟩ := exists_tower U (N := Module.finrank ℚ_[p] K - 1) (by omega) (by omega)
  obtain ⟨_, -, -, H⟩ := A.exists_oneLeg z (T.isStd 0 T.pos)
  obtain ⟨_, H⟩ := H s _ (T.isBase_leg _)
  exact (H χ k h hk).imp fun _ => And.left

theorem exists_isReciprocityClassMap {m f : ℕ} {G : Cover p K (Fin m)} {r b} (hG : G.IsInd f r b) : ∃ y, A.IsReciprocityClassMap z U G y := by
  have := A.two_le_finrank
  obtain ⟨T⟩ := exists_tower U (N := Module.finrank ℚ_[p] K - 1) (by omega) (by omega)
  obtain ⟨-, -, -, B, -⟩ := hG.roots
  have hn : Module.finrank ℚ_[p] K = f * m := by simpa using Module.finrank_eq_card_basis B
  have := Nat.mul_le_mul_right m hG.two_le
  obtain _ | j := m
  · omega
  have hj : j < Module.finrank ℚ_[p] K - 1 := by omega
  obtain ⟨e⟩ := T.exists_iso hj hG
  obtain ⟨y, hy⟩ := T.exists_isY_tower A z hj.le
  exact ⟨_, e.isY hy fun I hI => ⟨_, T.isBase_vec _ hI⟩⟩

theorem exists_isDualMap {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {s : Fin m → Γ p} {s' : Fin m' → Γ p}
    (h : Function.Bijective (Sum.elim (emb K ∘ s) (emb K ∘ s'))) : ∃ Θ, A.IsDualMap z U s s' Θ := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hm'
  have := (Fintype.card_of_bijective h).trans card_emb
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  obtain ⟨T, H⟩ := exists_tower_mul U (N := j + i + 1) (by omega) (by omega)
  obtain ⟨μ⟩ := H j i rfl
  obtain ⟨y, hy⟩ := T.exists_isY_tower (j := i) A z (by omega)
  obtain ⟨y', hy'⟩ := T.exists_isY_tower (j := j) A z (by omega)
  have hv := T.isBase_vec (j := i) (I := emb K ∘ s) (by omega) (h.1.comp Sum.inl_injective)
  have hv' := T.isBase_vec (j := j) (I := emb K ∘ s') (by omega) (h.1.comp Sum.inr_injective)
  obtain ⟨𝔉, hF⟩ := μ.exists_fourier T.isMult z U (by simpa using h.comp (Equiv.sumComm _ _).bijective) hv' hv
  exact hy.exists_isDualMap hy' h hv hv' hF

end ArtinSoluble.C.Rec.Ab
