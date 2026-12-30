import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.NonabelianProPQuotient

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.SurfaceActionLimitTower

private theorem pow_index_mem_normal {G : Type} [Group G] (N : Subgroup G) [N.Normal] (g : G) : g ^ N.index ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact pow_card_eq_one'

private theorem isOpen_normalCore₂ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (K : Subgroup G) (hK : IsOpen (K : Set G)) : IsOpen (K.normalCore : Set G) := by
  have : Finite (G ⧸ K) := Subgroup.quotient_finite_of_isOpen K hK
  have : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (K.normalCore_isClosed (Subgroup.isClosed_of_isOpen K hK))

section
variable {p : ℕ} [Fact p.Prime] {k F P : Type} [Field k] [CharZero k] [Field F] [Algebra k F] [IsAlgClosed F]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]

theorem a0_main {M : IntermediateField k F} [Algebra.IsAlgebraic M F] {C : Set (ValuationSubring M)} (h : Ge M →* P)
    (pro : ∀ U : OpenSubgroup P, ∃ e, U.toSubgroup.index = p ^ e) (hc : Continuous h) (hk : h.ker = NuS M C {p})
    (O : Subgroup P) (U : Subgroup (Ge M)) (e : ℕ) (hO : IsOpen (O : Set P)) (hU : IsOpen (U : Set (Ge M)))
    (hn : (U.subgroupOf (O.comap h)).Normal) (hi : U.relIndex (O.comap h) = p ^ e)
    (hV : ∀ V, IsPlaceTrivialOnConstants k V → InertiaImage h V = {1} → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) : h.ker ≤ U := by
  have := compactSpace_Ge M
  have Ho : IsOpen ((O.comap h : Subgroup (Ge M)) : Set (Ge M)) := hO.preimage hc
  have No : IsOpen ((U ⊓ O.comap h).normalCore : Set (Ge M)) := isOpen_normalCore₂ _ (hU.inter Ho)
  have ik : ∀ W : ValuationSubring F, IsPlaceTrivialOnConstants k W → W.comap (algebraMap M F) ∉ C → ∀ s : Ge M,
      (∀ x ∈ W, W.valuation (s.1 x - x) < 1) → s ∈ h.ker := by
    intro W hW hC s hs
    rw [hk]
    exact Subgroup.mem_sInf.2 fun X hX => hX.2.2.2 W hW hC s hs
  obtain ⟨a, ha⟩ := pro ⟨O.normalCore, isOpen_normalCore₂ O hO⟩
  have ha' : O.normalCore.index = p ^ a := ha
  have ex : ∀ g : Ge M, g ^ (p ^ a * p ^ e) ∈ (U ⊓ O.comap h).normalCore := by
    intro g
    refine fun b => ?_
    rw [← conj_pow, pow_mul]
    have c1 : (b * g * b⁻¹) ^ p ^ a ∈ O.comap h := by
      show h ((b * g * b⁻¹) ^ p ^ a) ∈ O
      rw [map_pow, ← ha']
      exact O.normalCore_le (pow_index_mem_normal _ _)
    have c2 : (⟨(b * g * b⁻¹) ^ p ^ a, c1⟩ : O.comap h) ^ p ^ e ∈ U.subgroupOf (O.comap h) := by
      rw [← hi]; exact pow_index_mem_normal (U.subgroupOf (O.comap h)) _
    refine Subgroup.mem_inf.2 ⟨?_, pow_mem c1 _⟩
    simpa [Subgroup.mem_subgroupOf] using c2
  have hF : Finite (Ge M ⧸ (U ⊓ O.comap h).normalCore) := Subgroup.quotient_finite_of_isOpen _ No
  have pg : IsPGroup p (Ge M ⧸ (U ⊓ O.comap h).normalCore) := by
    intro x
    refine QuotientGroup.induction_on x fun g => ⟨a + e, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add]
    exact ex g
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 pg
  have mem : (U ⊓ O.comap h).normalCore ∈ {X : Subgroup (Ge M) | X.Normal ∧ IsOpen (X : Set (Ge M)) ∧
      (∀ q, q.Prime → q ∣ X.index → q ∈ ({p} : Set ℕ)) ∧ ∀ V, IsPlaceTrivialOnConstants k V → V.comap (algebraMap M F) ∉ C →
      ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ X} := by
    refine ⟨Subgroup.normalCore_normal _, No, fun q hq hd => ?_, fun V hV' hC s hs => ?_⟩
    · have hd' : q ∣ p ^ m := hm ▸ hd
      exact (Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow hd')
    · refine fun b => ?_
      let σ : F ≃ₐ[M] F := b.1⁻¹
      have e1 : ∀ y, σ (b.1 y) = y := fun y => by simp [σ, AlgEquiv.aut_inv]
      have Wp : IsPlaceTrivialOnConstants k (V.comap (σ : F →+* F)) := pl_comap_algEquiv M hV' σ
      have Wc : (V.comap (σ : F →+* F)).comap (algebraMap M F) ∉ C := by rw [comap_algEquiv_comap_algebraMap_eq]; exact hC
      have Wi : ∀ x ∈ V.comap (σ : F →+* F), (V.comap (σ : F →+* F)).valuation ((b * s * b⁻¹).1 x - x) < 1 := by
        intro x hx
        rw [valuation_comap_algEquiv_lt_one_iff]
        have hs' : σ ((b * s * b⁻¹).1 x - x) = s.1 (σ x) - σ x := by
          rw [map_sub]
          congr 1
          exact e1 (s.1 (σ x))
        rw [hs']
        exact hs _ hx
      have W1 : InertiaImage h (V.comap (σ : F →+* F)) = {1} := by
        ext z
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact MonoidHom.mem_ker.1 (ik _ Wp Wc t ht)
        · rintro rfl
          exact ⟨1, fun x _ => by simp, map_one h⟩
      refine Subgroup.mem_inf.2 ⟨hV _ Wp W1 _ Wi, ?_⟩
      show h _ ∈ O
      rw [MonoidHom.mem_ker.1 (ik _ Wp Wc _ Wi)]
      exact O.one_mem
  rw [hk]
  exact (sInf_le mem).trans ((Subgroup.normalCore_le _).trans inf_le_left)
end

theorem a0_holds : A0 := by
  intro p _ n P _ _ _ S F _ _ _ M C h _ hM O U e hO hU hn hi hV
  have : Algebra.IsAlgebraic M F := hM.1.2.2.2.1
  exact a0_main h S.pro hM.2.1 hM.2.2.2.1 O U e hO hU hn hi hV

end ProPGrothendieck.AbsoluteGenusZero
