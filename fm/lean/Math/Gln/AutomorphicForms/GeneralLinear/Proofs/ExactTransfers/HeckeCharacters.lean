import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.HeckeCharacterLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.HeckeCharacterPowers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_hkA
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.Proofs₂.HeckeCharacterPowers₂ GeneralLinearForms.Proofs₂.CayleyCharacterShift

variable {k : Type} [Field k] [NumberField k]

def MM (m : ℕ) (τ : k →+* ℂ) : ℤ := if τ = (InfinitePlace.mk τ).embedding then m else 0

theorem agM (m : ℕ) (t : InfinitePlace k → ℝ) (x : k) (hx : x ≠ 0) : archimedeanTypeCharacter (nM (MM m)) t (mixedEmbedding k x) = ag m t (mixedEmbedding k x) := by
  unfold archimedeanTypeCharacter ag om
  congr 1
  refine Finset.prod_congr rfl fun w _ => ?_
  have hz : w.embedding x ≠ 0 := by simpa using hx
  rw [coord_mixedEmbedding_eq_embedding, nM]
  by_cases hc : w.IsReal
  · have e : conj (w.embedding x) = w.embedding x := RingHom.congr_fun (conjugate_embedding_of_isReal hc) x
    rw [conjugate_embedding_of_isReal hc, sub_self, mul_zero, zpow_zero, pow_mul, ← ComplexConjugateQuotient.q1 _ hz, e, div_self hz, one_pow]
  · rw [MM, MM, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding, if_pos rfl,
      if_neg fun e => hc (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e)), sub_zero, ← zpow_natCast]
    norm_cast

theorem inj (m : ℕ) (t : InfinitePlace k → ℝ) (hm : 0 < m) (ht : Gen t) : Function.Injective (sM (MM m) t) := by
  intro τ τ' h
  have him : t (InfinitePlace.mk τ) = t (InfinitePlace.mk τ') := by simpa [sM] using congrArg Complex.im h
  have hw : InfinitePlace.mk τ = InfinitePlace.mk τ' := ht _ _ (InfinitePlace.mk τ) (by rw [him]; ring)
  rcases InfinitePlace.mk_eq_iff.1 hw with e | e
  · exact e
  subst e
  by_contra ne
  simp only [sM, conjugate_conjugate_embedding₂, InfinitePlace.mk_conjugate_eq, add_right_inj, Int.cast_inj, MM] at h
  rcases InfinitePlace.embedding_mk_eq τ with e | e <;> rw [e] at h
  · rw [if_pos rfl, if_neg (Ne.symm ne)] at h; omega
  · rw [if_pos rfl, if_neg ne] at h; omega

theorem pw (chf : ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm) (chd : ArchimedeanModels.DetCharacterShiftsDiagonalOperators) (ue : DeterminantOperators.ArchimedeanPlaceCoordinates) {M : (k →+* ℂ) → ℤ} {t : InfinitePlace k → ℝ} {χ : (Ad k)ˣ →* ℂ} (h1 : IsChar χ) (h2 : HasInfinityType₃ (nM M) t χ)
    {κ : Pl k → ℂ} (h3 : ∀ v, IsUnramifiedWithValueAt χ v (κ v)) (j : ℕ) : ExactTransfers.IsUnramifiedCharacterData (fun v => κ v ^ j) fun τ => j * sM M t τ := by
  have := form chf chd ue (M := fun τ => j * M τ) (t := fun w => j * t w) (char_pow h1 j)
    (by rw [show nM (fun τ => j * M τ) = fun w => j * nM M w from funext fun w => by simp only [nM]; ring]; exact infinityType_pow h2 j) fun v => ChAt_pow_of_ChAt (h3 v) j
  rwa [show sM (fun τ => j * M τ) (fun w => j * t w) = fun τ => j * sM M t τ from funext fun τ => by simp only [sM]; push_cast; ring] at this

theorem main : GodementJacquet.ExistsGenericCharacterTrivialOnUnits → WeakTransferTowers.InfiniteTypeCharacterPullback → ProductsFromTransfers.UnramifiedCharacterOfInfinityType → ProductsFromTransfers.UnramifiedCharacterNormCompatibility → ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm → ArchimedeanModels.DetCharacterShiftsDiagonalOperators → DeterminantOperators.ArchimedeanPlaceCoordinates → ExactTransfers.UnramifiedCharactersWithExponents := by
  intro h0 hN hW hR chf chd ue k K _ _ _ _
  obtain ⟨m, t, hm, ht, hu⟩ := h0 k
  have hu' : ∀ u : (𝓞 k)ˣ, archimedeanTypeCharacter (nM (MM m)) t (mixedEmbedding k ((u : 𝓞 k) : k)) = 1 := fun u => by rw [agM m t _ (by simp), hu]
  obtain ⟨χ, κ, c1, c2, c3, c4⟩ := hW k _ t hu'
  have key : ∀ g : k →+* K, ∃ h : ℕ, 0 < h ∧ ∀ j : ℕ, ExactTransfers.IsUnramifiedCharacterData (letI := g.toAlgebra; characterBaseChange K fun v => κ v ^ (h * j)) fun τ => (h * j : ℕ) * sM (MM m) t (τ.comp g) := fun g => by
    letI := g.toAlgebra
    have hy : ∀ y : K, y ≠ 0 → archimedeanTypeCharacter (nM fun σ => MM m (σ.comp g)) (fun w => t (w.comap g)) (mixedEmbedding K y) = archimedeanTypeCharacter (nM (MM m)) t (mixedEmbedding k (Algebra.norm k y)) := fun y hy => by
      rw [← acW _ _ _ hy, ← acW _ _ _ (Algebra.norm_ne_zero_iff.mpr hy)]
      exact hN k K (MM m) (fun τ => t (InfinitePlace.mk τ)) y hy
    obtain ⟨χ', κ', d1, d2, d3, d4⟩ := hW K _ _ fun u => by
      rw [hy _ (by simp)]
      exact hu' (Units.map (RingOfIntegers.norm k : 𝓞 K →* 𝓞 k) u)
    obtain ⟨h, hh, hk⟩ := hR k K _ _ _ _ κ κ' hy c4 d4
    refine ⟨h, hh, fun j => ?_⟩
    have e : (characterBaseChange K fun v => κ v ^ (h * j)) = fun w => κ' w ^ (h * j) := funext fun w => by
      rw [pow_mul (κ' w), hk w]
      unfold characterBaseChange
      simp only [← pow_mul]; congr 1; ring
    rw [e]
    exact pw chf chd ue d1 d2 d3 _
  choose h hh hk using key
  have p0 : ((∏ g, h g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_pos fun g _ => hh g).ne'
  refine ⟨fun τ => (∏ g, h g : ℕ) * sM (MM m) t τ, fun a b e => inj m t hm ht (mul_left_cancel₀ p0 e), fun N => ⟨fun v => κ v ^ (N * ∏ g, h g), ?_, fun g => ?_⟩⟩
  · simpa only [Nat.cast_mul, mul_assoc] using pw chf chd ue c1 c2 c3 (N * ∏ g, h g)
  · obtain ⟨j, hj⟩ : h g ∣ N * ∏ g, h g := (Finset.dvd_prod_of_mem _ (Finset.mem_univ g)).mul_left N
    have := hk g j
    rw [← hj] at this
    simpa only [Nat.cast_mul, mul_assoc] using this

end GeneralLinearForms.Proofs₂.ExactTransfers_hkA
