import Gln.ArtinConjecture.AllFields.EveryField.Analysis.SplitVector.LatticeFunction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.SplitVector.Translates
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.An.SplitVector
open ArtinAllFieldsProofs.AnalyticPairing ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (HasAdicSumModPowers)
open scoped ArtinAllFields.EF.Op.Weak
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] {F : Model 𝔈 K}
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E}
  {𝔉 : Vec.Frame N F} {j j' e : ℕ} {Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K}

theorem tendsto_mul_polePairVec_cofinite (hA : IsVecA F S 𝔉 j (famVec F S 𝔉 j)) (hg : MahlerCoeffDivisible F (gOf 𝔉 j Ω)) (z : E.𝔸 (NormalClosureIntegers K)) (β) :
    Tendsto (fun α => z * polePairVec F S 𝔉 j Ω α β) cofinite (𝓝 0) := by
  obtain ⟨c, n⟩ := (isPullOf hA (Matrix.isUnit_nonsing_inv_iff.2 (𝔉.isUnit_change (-(j : ℤ)))) hg).1
  have i : Function.Injective fun α : Pole p (F.Idx N) => ArtinAllFieldsProofs.AnalyticPairing.pp F α β := by
    rintro ⟨a, _⟩ ⟨b, _⟩ h
    obtain rfl : a = b := congrArg (fun (q : Pole p (Vec.Two N F)) i => q.e (.inl i)) h
    rfl
  have := ((EF.Op.Weak.of_null n).comp i.tendsto_cofinite).const_mul z
  rwa [mul_zero] at this

theorem core (hS : S.IsUniv) {R : Finset (GL (Fin N) K)}
    (hR : ∀ r ∈ R, r ∈ Vec.cpt K N ∧ (r, 1) ∈ 𝔉.U j ∧ {k : GL (Fin N) K × GL (Fin N) K | (r⁻¹ * k.1, k.2) ∈ 𝔉.U j'} ⊆ 𝔉.U j)
    (un : ∀ k ∈ 𝔉.U j, ∃! r, r ∈ R ∧ (r⁻¹ * k.1, k.2) ∈ 𝔉.U j') (one : (1, 1) ∈ 𝔉.U j')
    {a b m} {D : Emb p K → ℤ} (ha : a ∈ Vec.cpt K N) (hb : b ∈ Vec.cpt K N) (hΩ : (algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D)
    {z z' : E.𝔸 (NormalClosureIntegers K)} {w u} (H : Has S (fun α β => z * polePairVec F S 𝔉 j Ω α β) w u (ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j a b m D))
    (H' : ∀ a ∈ Vec.cpt K N, ∀ Ω, (algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j' a b m D →
      Has S (fun α β => z' * polePairVec F S 𝔉 j' Ω α β) w u (ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j' a b m D))
    (P : ∀ a χ, IsAlg χ → (∀ σ, w σ ≤ integerWeights χ σ) → ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j' a b m D ∈ ShVal.prods true χ)
    (hA : IsVecA F S 𝔉 j' (famVec F S 𝔉 j'))
    (fine : ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ m D Ω, (algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ Ω = ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j' a b m D → Fine e (gOf 𝔉 j' Ω))
    {ν : NormalClosureIntegers K} (g0 : ∀ Ω, gOf 𝔉 j' Ω 0 = Ω (1, 1) * ν) (α β) :
    z * polePairVec F S 𝔉 j Ω α β - ∑ r ∈ R, algebraMap (NormalClosureIntegers K) (E.𝔸 (NormalClosureIntegers K)) (Ω (r, 1)) *
      translateFirstVariable S r (fun α β => z' * polePairVec F S 𝔉 j' ((𝔉.U j').indicator 1) α β) α β ∈ E.𝕀 (NormalClosureIntegers K) ^ e := by
  have ar (r) (h : r ∈ R) : a * r ∈ Vec.cpt K N := (Vec.OverconvergentVectorExistence.compactSubgroupGL K N).mul_mem ha (hR r h).1
  have pc (r) (h : r ∈ R) : (algebraMap (NormalClosureIntegers K) ℂ_[p]) ∘ (𝔉.U j').indicator (fun k => Ω (r * k.1, k.2)) = ArtinAllFieldsProofs.AnalyticPairing.stdFn 𝔉 j' (a * r) b m D := by
    rw [← Set.indicator_comp_of_zero (map_zero _)]
    refine Set.indicator_congr fun k hk => (congrFun hΩ _).trans ((Set.indicator_of_mem ((hR r h).2.2 ?_) _).trans ?_)
    · simpa using hk
    · simp only [mul_assoc]
  have f1 : Fine e (gOf 𝔉 j' ((𝔉.U j').indicator 1)) := fine 1 (Vec.OverconvergentVectorExistence.compactSubgroupGL K N).one_mem 1 (Vec.OverconvergentVectorExistence.compactSubgroupGL K N).one_mem 0 0 _ <| by
    rw [← Set.indicator_comp_of_zero (map_zero _)]
    exact Set.indicator_congr fun k _ => by simp [monom, algHom_apply]
  have fr := fun r h => fine _ (ar r h) b hb m D _ (pc r h)
  have q := H.eq_sum hS (fun r h => (H' _ (ar r h) _ (pc r h)).translate (tendsto_mul_polePairVec_cofinite hA (fr r h).small z') (P _) (hR r h).1)
    (fun r χ alg big => by simpa only [mul_one, one_mul] using ShVal.prods_translate (x := ⟨0, 1, χ⟩) (P (a * r) χ alg big) r⁻¹ 1 1 1)
    (std_sum (fun r h _ k => (hR r h).2.2 k) un a b m D) α β
  rw [q, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun r h => ?_
  refine tra_sub_mul_tra_mem_ideal (X := fun α β => z' * polePairVec F S 𝔉 j' ((𝔉.U j').indicator fun k => Ω (r * k.1, k.2)) α β)
    (Y := fun α β => z' * polePairVec F S 𝔉 j' ((𝔉.U j').indicator 1) α β) (β := β) (tendsto_mul_polePairVec_cofinite hA (fr r h).small z' β) (tendsto_mul_polePairVec_cofinite hA f1.small z' β) (fun α => ?_) r α
  rw [mul_left_comm, ← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  unfold polePairVec
  refine pull_cong hS hA (Matrix.isUnit_nonsing_inv_iff.2 (𝔉.isUnit_change (-(j' : ℤ)))) (fr r h) f1 ?_ _
  simp only [g0, Set.indicator_of_mem one, mul_one, Pi.one_apply, one_mul]

end ArtinAllFields.EF.An.SplitVector
