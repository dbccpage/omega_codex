import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.HeckeOperators.TwoPlaces

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.ShintaniRecursionProof GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.WhittakerBasePoint
open GeneralLinearForms.Proofs₂.WhittakerTwoPlaces (pz uniformiserPower_comm localComponent_pw_eq_one_of_ne fold_T uniformiserPower_zero_eq_one)

theorem up_inj {R : Type} [CommRing R] {m n : ℕ} (h : m ≤ n) : Function.Injective (up (R := R) h) := by
  intro g g' e
  have e1 : (1 + inc R n m * (g.val - 1) * (inc R n m)ᵀ : Matrix (Fin n) (Fin n) R) = 1 + inc R n m * (g'.val - 1) * (inc R n m)ᵀ := congrArg Units.val e
  have e2 := add_left_cancel e1
  have e3 := congrArg (fun X => (inc R n m)ᵀ * X * inc R n m) e2
  simp only [Matrix.mul_assoc, inc_mul h, Matrix.mul_one] at e3
  simp only [← Matrix.mul_assoc, inc_mul h, Matrix.one_mul] at e3
  exact Units.ext (sub_left_injective e3)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem uh_injective : Function.Injective (uh : G k m → G k (m + 1)) := up_inj _

abbrev ex (F : G k m → ℂ) : G k (m + 1) → ℂ := Function.extend uh F 0

theorem extend_adelicBlockEmbed (F : G k m → ℂ) (a : G k m) : ex F (uh a) = F a := uh_injective.extend_apply _ _ _
theorem ex_not (F : G k m → ℂ) {g : G k (m + 1)} (hg : ¬∃ a, uh a = g) : ex F g = 0 := Function.extend_apply' _ _ _ hg

theorem blockCompactInvariant_extend {u : Pl k} {F : G k m → ℂ} (h : ∀ x ∈ KO u m, ∀ g, F (g * finitePlaceEmbedding u x) = F g) : IsSmallerCompactInvariant u (ex F) := fun κ hκ g => by
  by_cases hg : ∃ a, uh a = g
  · obtain ⟨a, rfl⟩ := hg
    rw [← map_mul, extend_adelicBlockEmbed, extend_adelicBlockEmbed, h κ hκ]
  · rw [ex_not F hg, ex_not F fun ⟨a, ha⟩ => hg ⟨a * (finitePlaceEmbedding u κ)⁻¹, by rw [map_mul, ha, map_inv, mul_inv_cancel_right]⟩]

theorem oH_eq_peL (u u' : Pl k) (ϖ : (u.adicCompletion k)ˣ) (ϖ' : (u'.adicCompletion k)ˣ) (P : MvPolynomial (Fin m ⊕ Fin m) ℂ) (F : G k m → ℂ) (h : G k m) :
    oH u u' ϖ ϖ' P F h = peL (L2 m) (ee u u' ϖ ϖ') P (ex F) (uh h) := by
  unfold oH peL
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have := (fold_T (fun _ => True) (fun (A : G k (m + 1) → ℂ) (h : G k m) => A (uh h)) (ee u u' ϖ ϖ')
    (Sum.elim (fun i : Fin m => eH u ϖ (i.val + 1)) fun i : Fin m => eH u' ϖ' (i.val + 1)) (fun i A _ => ⟨trivial, funext fun h => by
      rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr, ep, eH, hecke, one_mul, map_mul]⟩) (L2 m) n (ex F) trivial).2
  have e : (fun h : G k m => ex F (uh h)) = F := funext fun h => extend_adelicBlockEmbed F h
  rw [e] at this
  exact (congrFun this h).symm

theorem main : EigenvectorFromZeros.AdelicBasicFactsHold → EigenvectorFromZeros.HeckeSumsFiniteRepresentatives → EigenvectorFromZeros.HeckePolynomialsAreTranslateSums → EigenvectorFromZeros.St_p2n → ArchimedeanConverse.TwoPlaceHeckeOperatorFormula := by
  intro kit hepR hpeR hp k _ _ m S u u' ϖ ϖ' p f f' P d a sh shT ω hm hUn hT hS
  obtain ⟨hu, hu', hne⟩ := hT.off
  obtain ⟨hϖ, hϖ'⟩ := hT.unif
  have hcm := kit.cmp
  obtain ⟨μ, hμ, H⟩ := (hpeR k m u u' ϖ ϖ' hϖ hϖ' hne).2 P
  have bij : Set.BijOn (uh : G k m → G k (m + 1)) (uh ⁻¹' ↑μ.support) ↑μ.support :=
    ⟨fun x hx => hx, uh_injective.injOn, fun y hy => by obtain ⟨h, -, rfl⟩ := hμ y hy; exact ⟨h, hy, rfl⟩⟩
  have key : ∀ (Φ : G k (m + 1) → ℂ) g, act μ Φ g = (μ.comapDomain uh bij.injOn).sum fun y c => c * Φ (g * uh y) :=
    fun Φ g => (Finsupp.sum_comapDomain uh μ (fun y c => c * Φ (g * y)) bij).symm
  have sup : ∀ y ∈ (μ.comapDomain uh bij.injOn).support, IsTrivialOffPlaces {u, u'} y := fun y hy => by
    have : uh y ∈ μ.support := by rw [Finsupp.mem_support_iff] at hy ⊢; rwa [Finsupp.comapDomain_apply] at hy
    obtain ⟨h, hh, e⟩ := hμ _ this
    rwa [uh_injective e]
  refine ⟨μ.comapDomain uh bij.injOn, sup, ?_, ?_⟩
  · intro F h1 h2 h
    rw [oH_eq_peL, (H _ (blockCompactInvariant_extend h1) (blockCompactInvariant_extend h2)).2.2, key]
    exact Finsupp.sum_congr fun y _ => by rw [← map_mul, extend_adelicBlockEmbed]
  · have le : IsLeftWhittakerTypeAway S sh := fun Y g a1 a2 a3 => by simpa using hS.hs.typ Y g a1 a2 a3
    have k1 := (hS.hs.sat u hu).1.2.1
    have k2 := (hS.hs.sat u' hu').1.2.1
    have cl : TwoPlaceClass S u u' sh := ⟨blockCompactInvariant_of_invariant kit sh k1, blockCompactInvariant_of_invariant kit sh k2, le⟩
    obtain ⟨l, hl⟩ := pure_ne hp P hT.ne (TT u u' ϖ ϖ' sh) (by unfold TT; simp [uniformiserPower_zero_eq_one, hS.hs.one, pz]) (fun x hx => by
      unfold TT
      rcases hx with hx | hx
      · rw [neg_zero kit hu hϖ hUn sh le k1 _ (localComponent_pw_eq_one_of_ne hcm hne ϖ' x.2) x.1 hx, zero_mul, zero_mul]
      · rw [← uniformiserPower_comm hcm hne, neg_zero kit hu' hϖ' hUn sh le k2 _ (localComponent_pw_eq_one_of_ne hcm hne.symm ϖ x.1) x.2 hx, zero_mul, zero_mul])
    rw [← hecke_polynomial_eq_bidegreeShift kit hepR hu hu' hne hϖ hϖ' hUn P sh cl] at hl
    have on : IsTrivialOffPlaces {u, u'} (finitePlaceEmbedding u' (dg fun i => ϖ' ^ l.2 i) * finitePlaceEmbedding u (dg fun i => ϖ ^ l.1 i) : G k m) := by
      refine ⟨by rw [map_mul, ((hcm k m).jF _ _).1, ((hcm k m).jF _ _).1, one_mul], fun v hv => ?_⟩
      have h1 : v ≠ u := fun e => hv (by simp [e])
      have h2 : v ≠ u' := fun e => hv (by simp [e])
      rw [map_mul, ((hcm k m).jF _ _).2.2 v h1, ((hcm k m).jF _ _).2.2 v h2, one_mul]
    refine ⟨_, on, fun e => hl ?_⟩
    unfold TT
    rw [(H sh cl.1 cl.2.1).2.2, key]
    have : ((μ.comapDomain uh bij.injOn).sum fun y c => c * sh (pw u' ϖ' l.2 * pw u ϖ l.1 * uh y)) = 0 := by
      rw [← e]
      refine Finsupp.sum_congr fun y hy => ?_
      unfold pw
      rw [← map_mul, ← map_mul, hS.mul]
      have o := GeneralLinearForms.Proofs₂.AdjointIdempotent.on_mul on (sup y hy)
      rw [hS.hT.dep _ 1 fun v hv => by
        rw [localComponent_adelicBlockEmbed₂, o.2 v (fun h => hv (by simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at h; rcases h with h | h <;> simp [h])), map_one, map_one], hS.hT.one, one_mul]
    rw [this, zero_mul, zero_mul]

end GeneralLinearForms.Proofs₂.HeckeOperatorTranslateSum
