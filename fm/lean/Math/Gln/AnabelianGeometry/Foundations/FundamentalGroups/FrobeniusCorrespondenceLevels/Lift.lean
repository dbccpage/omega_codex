import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.ConjugatePairs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.Monotone

noncomputable section

namespace PadicSections
namespace G
namespace PartnerPairLift
open HE FrobeniusOnConstants LevelConstantsFiniteness PartnerPairConjugates

theorem lift (hCF : LevelZeroConjugationFacts.AlgebraicConstantsFinite) (hFE : LevelZeroConjugationFacts.FiniteFieldEmbeddingsFrobenius)
    (hFS : LevelZeroConjugationFacts.FrobeniusOnConstantsExists) (hRF : LevelZeroConjugationFacts.DecompositionFixesLevelField)
    {K : Type} [Field K] (p l : ℕ) [hp : Fact p.Prime] [CharP K p] (D : Datum K)
    (hl : l.Prime) (hpl : p ≠ l) (hR : DensityEvaluationRootConditions p l D) (hp0 : (p : D.Om) = 0)
    (e1 : D.Om → RatFuncZModClosure p) (he1 : IsConstantFieldEmbedding p D e1) (t : D.Om) (m' b m'' b' : ℕ) (hm : m' ≤ m'')
    (hb : b ≤ b') (S : Set (ValuationSubring K)) (hS : S.Finite) :
    ∃ S' : Set (ValuationSubring K), S'.Finite ∧
      ∀ (g : GK K) (x : RatFuncZModGaloisGroup p), g ∈ GLa l D m'' b' →
        (∃ u ∈ D.PL, below u ∉ S' ∧ ∃ n, CPartner p D e1 t (LevelConstants p l D m' b) g u n x) →
        ∃ c ∈ LevelConstantsFixingSubgroup p l D e1 m' b, ∃ y : RatFuncZModGaloisGroup p, x = c * y * c⁻¹ ∧
          y ∈ ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m'' b') ∧
          ∃ u ∈ D.PL, below u ∉ S ∧ ∃ n, CPartner p D e1 t (LevelConstants p l D m'' b') g u n y := by
  classical
  haveI : CharP D.Om p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0
  haveI : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  haveI : CharP (RatFunc (ZMod p)) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (RatFunc (ZMod p))).injective p
  obtain ⟨hDen, hO, hE, -, -⟩ := hR
  have hk2f : (LevelConstants p l D m'' b').Finite := levelConstants_finite p l D hCF hl.pos hO m'' b'
  obtain ⟨i0, hi0⟩ := exists_index p D hE (hk2f.insert t)
  have ht0 : t ∈ D.R i0 := hi0 t (Set.mem_insert _ _)
  have hk20 : ∀ z ∈ LevelConstants p l D m'' b', z ∈ D.R i0 := fun z hz => hi0 z (Set.mem_insert_of_mem _ hz)
  have hEv := hE.2.2.2.2
  unfold AA at hEv
  choose Sf hSf hP using hEv
  obtain ⟨Srf, hSrf, hrf⟩ := hRF p l K D hl hpl hO hE m'' b'
  refine ⟨S ∪ Srf ∪ ⋃ i ∈ Finset.range (i0 + 1), Sf i,
    (hS.union hSrf).union (Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => hSf i), ?_⟩
  rintro g x hg ⟨u, hu, hbu, n, hPx⟩
  have hbS : below u ∉ S := fun h => hbu (Or.inl (Or.inl h))
  have hbrf : below u ∉ Srf := fun h => hbu (Or.inl (Or.inr h))
  have hbi : ∀ i ≤ i0, below u ∉ Sf i := fun i hi h =>
    hbu (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))) h))
  obtain ⟨hF, i, hti, hk, W, hW, c0, hc0, hv, j, hj, hjr, hje, hjc⟩ := hPx
  obtain ⟨ev1, evr, evk, evc, eveq⟩ := hP i0 u hu (hbi i0 le_rfl)
  have evEq : ∀ z, z ∈ D.R i → z ∈ D.R i0 → D.ev i0 u z = D.ev i u z := by
    intro z hzi hz0
    rcases le_total i0 i with h | h
    · exact (evc i h z hz0).symm
    · obtain ⟨-, -, -, evc', -⟩ := hP i u hu (hbi i h)
      exact evc' i0 h z hzi
  have hmono := LevelMonotonicity.levelConstants_mono p l D hO hm hb
  have hkA : ∀ z ∈ algebraicConstants p D, e1 z ∈ kSet (K := RatFunc (ZMod p)) p := fun z hz => he1.2.1 hz
  have h0k : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, zero_pow (pow_pos hp.out.pos 1).ne'⟩
  have e10 : e1 0 = 0 := by
    have := (he1.2.2.2 0 h0k 0 h0k).1
    rw [add_zero] at this
    exact left_eq_add.mp this
  have ev0 : D.ev i0 u 0 = 0 := by
    have := (evr 0 (Subring.zero_mem _) 0 (Subring.zero_mem _)).1
    rw [add_zero] at this
    exact left_eq_add.mp this
  let F : Subfield D.Om := LevelCompositumField l D m'' b' ⊓ constantsSubfield p D
  have hFk : ∀ c : F, (c : D.Om) ∈ LevelConstants p l D m'' b' := fun c =>
    ⟨(Subfield.mem_inf.mp c.2).1, (Subfield.mem_inf.mp c.2).2⟩
  haveI : Finite F := Set.finite_coe_iff.mpr (hk2f.subset fun c hc => hFk ⟨c, hc⟩)
  let φ : F →+* Cl K :=
    { toFun := fun c => j (e1 c)
      map_one' := by
        show j (e1 1) = 1
        rw [he1.2.2.1]; exact j_one p j hj.injOn hjr
      map_mul' := fun x y => by
        show j (e1 ((x : D.Om) * y)) = j (e1 x) * j (e1 y)
        rw [(he1.2.2.2 _ (hFk x).2 _ (hFk y).2).2]
        exact (hjr _ (hkA _ (hFk x).2) _ (hkA _ (hFk y).2)).2
      map_zero' := by
        show j (e1 0) = 0
        rw [e10]; exact j_zero p j hj.injOn hjr
      map_add' := fun x y => by
        show j (e1 ((x : D.Om) + y)) = j (e1 x) + j (e1 y)
        rw [(he1.2.2.2 _ (hFk x).2 _ (hFk y).2).1]
        exact (hjr _ (hkA _ (hFk x).2) _ (hkA _ (hFk y).2)).1 }
  let ψ : F →+* Cl K :=
    { toFun := fun c => D.ev i0 u c
      map_one' := ev1
      map_mul' := fun x y => (evr _ (hk20 _ (hFk x)) _ (hk20 _ (hFk y))).2
      map_zero' := ev0
      map_add' := fun x y => (evr _ (hk20 _ (hFk x)) _ (hk20 _ (hFk y))).1 }
  obtain ⟨a, ha⟩ := hFE p D.Om (Cl K) F φ ψ
  obtain ⟨σ0, hσ0⟩ := hFS p
  have hσ : ∀ k : ℕ, ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, (σ0 ^ k) c = c ^ (p ^ k) := by
    intro k
    induction k with
    | zero => intro c _; simp
    | succ k ih =>
        intro c hc
        rw [pow_succ, AlgEquiv.mul_apply, ih _ (map_mem_kSet₂ p σ0 hc), hσ0 c hc, ← pow_mul, pow_succ,
          mul_comm]
  let σ := σ0 ^ a
  have key7 : ∀ z ∈ LevelConstants p l D m'' b', j (σ (e1 z)) = D.ev i0 u z := by
    intro z hz
    have h := ha ⟨z, Subfield.mem_inf.mpr ⟨hz.1, hz.2⟩⟩
    change D.ev i0 u z = j (e1 z) ^ (p ^ a) at h
    rw [h, ← j_pow p j hj.injOn hjr (hkA z hz.2), hσ a _ (hkA z hz.2)]
  have hσfix : σ ∈ LevelConstantsFixingSubgroup p l D e1 m' b := by
    apply mem_constantFixer_of_forall_fixed p D e1 _ σ
    intro z hz
    apply hj.injOn (map_mem_kSet₂ p σ (hkA z hz.2)) (hkA z hz.2)
    rw [key7 z (hmono hz), evEq z (hk z hz) (hk20 z (hmono hz)), hje z hz]
  have hss : ∀ c : RatFuncZModClosure p, (σ⁻¹).symm c = σ c := fun c => by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_symm]
  have hxfix : ∀ z ∈ LevelConstants p l D m'' b', x (σ (e1 z)) = σ (e1 z) := by
    intro z hz
    have hk1 := map_mem_kSet₂ p σ (hkA z hz.2)
    rw [frConst (RatFunc (ZMod p)) p x W n hW _ hk1]
    apply hj.injOn (pow_mem_kSet₄ p hk1 _) hk1
    rw [j_pow p j hj.injOn hjr hk1, key7 z hz]
    have hgz : g • z = z := hrf u hu hbrf g hg (act_eq p hF) z hz.1
    have h1 := eveq g z (hk20 z hz)
    rw [act_eq p hF, hgz] at h1
    rw [← frConst K p g u n hF _ (evk z (hk20 z hz)), ← h1]
  refine ⟨σ, hσfix, σ⁻¹ * x * σ⁻¹⁻¹, by group, ?_, u, hu, hbS, n, hF, i0, ht0, hk20,
    W.comap ((σ⁻¹).symm : RatFuncZModClosure p →+* RatFuncZModClosure p), fr_conj p x σ⁻¹ W n hW, σ⁻¹ c0,
    map_mem_kSet₂ p σ⁻¹ hc0, val_conj p σ⁻¹ hv, fun c => j ((σ⁻¹).symm c),
    hj.comp (PartnerConjugation.bijOn_symm_kSet p σ⁻¹), ?_, ?_, ?_⟩
  · apply mem_constantFixer_of_forall_fixed p D e1 _ _
    intro z hz
    rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hxfix z hz, AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply]
  · intro c hc d hd
    have hc' := map_mem_kSet₂ p (σ⁻¹).symm hc
    have hd' := map_mem_kSet₂ p (σ⁻¹).symm hd
    simp only [map_add, map_mul]
    exact hjr _ hc' _ hd'
  · intro z hz
    simp only [hss]
    exact key7 z hz
  · simp only [AlgEquiv.symm_apply_apply]
    rw [hjc, evEq t hti ht0]

end PartnerPairLift
end G
end PadicSections

end
