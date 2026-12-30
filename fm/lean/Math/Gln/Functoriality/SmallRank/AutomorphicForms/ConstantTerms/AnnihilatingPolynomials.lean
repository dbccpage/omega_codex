import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.SplitCentre02
section
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open CellEstimates.MirabolicSeriesAndConstantTerms CellEstimates.ExpPolynomialsAndLatticeHeights
theorem polyShift_rev {N : ℕ} (a : Fin N → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ∃ Q : Polynomial ℂ, Q.eval 0 ≠ 0 ∧ ∀ (B : Type) [AddCommGroup B] [Module ℂ B] (α : ℝ) (υ : ℝ → B),
      (∀ x, c • υ (x - N * α) + ∑ j : Fin N, a j • υ (x - (j : ℕ) * α) = 0) → polyShift Q α υ = 0 := by
  refine ⟨Polynomial.monomial 0 c + ∑ j : Fin N, Polynomial.monomial (N - j) (a j), ?_, ?_⟩
  · rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Finset.sum_eq_zero fun j _ => by
      rw [Polynomial.eval_monomial, zero_pow (by have := j.2; omega), mul_zero]]
    simpa using hc
  · intro B _ _ α υ h
    funext x
    let T : Polynomial ℂ →ₗ[ℂ] B :=
      Polynomial.lsum fun k => LinearMap.toSpanSingleton ℂ B (υ (x + k * α))
    have e : ∀ Q, polyShift Q α υ x = T Q := fun Q => rfl
    have e2 : ∀ k a, T (Polynomial.monomial k a) = a • υ (x + k * α) := fun k a => by
      simp only [T, Polynomial.lsum_apply]
      rw [Polynomial.sum_monomial_index] <;> simp
    rw [e, map_add, map_sum]
    simp only [e2]
    refine Eq.trans ?_ (h (x + N * α))
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.cast_sub j.2.le]; congr 2; ring
theorem mid {r : ℕ} (α β : Fin r → ℝ) (Q Q' : Fin r → Polynomial ℂ)
    (hi : ∀ i, Irrational (α i / β i)) (hQ : ∀ i, (Q i).eval 0 ≠ 0) (hQ' : ∀ i, (Q' i).eval 0 ≠ 0)
    {G Gf X B Y : Type} [Group G] [AddCommGroup X] [Module ℂ X] [NormedAddCommGroup B]
    [NormedSpace ℂ B] [CompleteSpace B] (A : Multiplicative (Fin r → ℝ) →* G) (InQ : Y → G → Prop)
    (ρ : Y → B →ₗ[ℂ] B) (j : Gf → G) (R : Gf → X → X) (P : Submodule ℂ X) (H : X →ₗ[ℂ] G → B)
    (Sph : Set X) (K : Set Gf) (G0 : Set G)
    (hA : ∀ t y p, InQ y p → InQ y (A t * p * (A t)⁻¹))
    (cH : ∀ ξ ∈ P, ∀ g, Continuous fun z => H ξ (A (.ofAdd z) * g))
    (eH : ∀ ξ ∈ P, ∀ y p g, InQ y p → H ξ (p * g) = ρ y (H ξ g))
    (rH : ∀ ξ ∈ P, ∀ g h, H (R h ξ) g = H ξ (g * j h)) (H0 : ∃ ξ ∈ P, H ξ ≠ 0)
    (hS : ∀ ξ ∈ Sph, ξ ∈ P) (hK : ∀ ξ ∈ Sph, ∀ κ ∈ K, R κ ξ = ξ)
    (hgen : P ≤ Submodule.span ℂ {x | ∃ h, ∃ ξ ∈ Sph, x = R h ξ})
    (hIw : ∀ g, ∃ y p t, ∃ g₀ ∈ G0, ∃ κ ∈ K, InQ y p ∧ g = p * A t * g₀ * j κ)
    (hHe : ∀ ξ ∈ Sph, ∀ g ∈ G0, ∀ i, Kills (Q i) i (α i) (fun z => H ξ (A (.ofAdd z) * g)) ∧
      Kills (Q' i) i (β i) (fun z => H ξ (A (.ofAdd z) * g))) :
    ∃ (s : Fin r → ℂ) (H' : X →ₗ[ℂ] G → B), (∃ ξ ∈ P, H' ξ ≠ 0) ∧
      (∀ ξ ∈ P, ∀ y p g t, InQ y p → H' ξ (p * A (.ofAdd t) * g) =
        Complex.exp (∑ i, s i * t i) • ρ y (H' ξ g)) ∧
      ∀ ξ ∈ P, ∀ g h, H' (R h ξ) g = H' ξ (g * j h) := by
  obtain ⟨E, fd, dE, st, hE⟩ := multi r α β Q Q' hi hQ hQ'
  have mv : ∀ ξ ∈ P, ∀ g y p, InQ y p → ∀ z t : Fin r → ℝ,
      H ξ (A (.ofAdd z) * (p * A (.ofAdd t) * g)) = ρ y (H ξ (A (.ofAdd (z + t)) * g)) :=
    fun ξ hξ g y p hp z t => by
    rw [← eH ξ hξ y _ _ (hA (.ofAdd z) y p hp), ofAdd_add, map_mul]
    group
  have all : ∀ ξ ∈ P, ∀ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
    have h1 : ∀ ξ ∈ Sph, ∀ g, InTensor E fun z => H ξ (A (.ofAdd z) * g) := by
      intro ξ hξ g
      obtain ⟨y, p, t, g₀, hg₀, κ, hκ, hp, rfl⟩ := hIw g
      have := ((hE B _ (cH ξ (hS ξ hξ) g₀) (fun i => (hHe ξ hξ g₀ hg₀ i).1)
        (fun i => (hHe ξ hξ g₀ hg₀ i).2)).shift st t.toAdd).map (ρ y)
      convert this using 2 with z
      rw [← mul_assoc, ← rH ξ (hS ξ hξ), hK ξ hξ κ hκ]
      exact mv ξ (hS ξ hξ) g₀ y p hp z t.toAdd
    intro ξ hξ
    have hξ' := hgen hξ
    clear hξ
    induction hξ' using Submodule.span_induction with
    | mem x h =>
      obtain ⟨h, ξ, hξ, rfl⟩ := h
      intro g; simpa only [rH ξ (hS ξ hξ), mul_assoc] using h1 ξ hξ (g * j h)
    | zero => exact fun g => ⟨0, 0, 0, by simp, by simp⟩
    | add x y _ _ h1 h2 => intro g; rw [map_add]; exact (h1 g).add (h2 g)
    | smul c x _ h => intro g; rw [map_smul]; exact (h g).map (c • LinearMap.id)
  obtain ⟨D, s, ⟨⟨ξ₀, g₀⟩, z₀, h0⟩, hD⟩ := exists_D dE st
    (fun (i : P × G) z => H i.1.1 (A (.ofAdd z) * i.2)) (fun i => all i.1.1 i.1.2 i.2) (by
      obtain ⟨ξ, hξ, h⟩ := H0
      obtain ⟨g, hg⟩ := Function.ne_iff.1 h
      exact ⟨(⟨ξ, hξ⟩, g), 0, by simpa using hg⟩)
  let H' : X →ₗ[ℂ] G → B := D.sum fun t c => c • (LinearMap.funLeft ℂ B (A (.ofAdd t) * ·)).comp H
  have eH' : ∀ ξ g, H' ξ g = D.sum fun t c => c • H ξ (A (.ofAdd t) * g) := fun ξ g => by
    simp [H', Finsupp.sum, LinearMap.sum_apply, Finset.sum_apply]
  refine ⟨s, H', ⟨ξ₀.1, ξ₀.2, fun h => h0 ?_⟩, fun ξ hξ y p g t hp => ?_, fun ξ hξ g h => ?_⟩
  · have := eH' ξ₀ (A (.ofAdd z₀) * g₀)
    rw [h] at this
    simpa only [← mul_assoc, ← map_mul, ← ofAdd_add, add_comm z₀, Pi.zero_apply] using this.symm
  · have := congrArg (ρ y) (hD (⟨ξ, hξ⟩, g) 0 t)
    simp only [zero_add, map_smul] at this
    rw [eH', eH', ← this]
    simp only [mv ξ hξ g y p hp, Finsupp.sum, map_sum, map_smul, add_comm t]
  · simp only [eH', rH ξ hξ, mul_assoc]
end SymplecticTransfer.HeckeIntegralRelation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
  {β : Blocks n} {φ : Datum F S0 n b0} {ψ : GlobalAddCharacter F S0}
theorem kills (e6 : E6Satake F n) (e7 : StandardModuleWhittakerExistence F n) {B : URep (L1 F S0 β)}
    (schur : ∀ y ∈ Subgroup.center (L1 F S0 β), ∃ c : ℂ, ∀ x, B.ρ y x = c • x) {H}
    (hH : HFam F S0 n (φ.Pif ψ) B H) {v : Pf F S0} (hu : (φ.fam v).Unr) :
    ∃ W₀ ∈ φ.P ψ v, (∀ k ∈ IntegralGLSubgroup v.1 (Fin n), rt k W₀ = W₀) ∧
      Submodule.span ℂ (Set.range fun g => rt g W₀) = φ.P ψ v ∧
      ∃ Q : Fin β.r → Polynomial ℂ, (∀ i, (Q i).eval 0 ≠ 0) ∧ ∀ W, φ.Pure ψ W → W v = W₀ →
        ∀ g₀ : AdelicGL F S0 (Fin n), GeneralLinearGroup.map (finiteAdeleEval v) g₀.2 = 1 → ∀ i,
          CellEstimates.MirabolicSeriesAndConstantTerms.Kills (Q i) i (Real.log (qv v.1) / Fintype.card (InfinitePlace F))
            fun z => H (whittakerEulerProduct W) (SplitCentreEmbedding F S0 β (.ofAdd z) * g₀) := by
  obtain ⟨W₀, h0, -, hK, -, h1, hsp⟩ :=
    (e7 v.1 (ψ.loc v) (φ.fam v) (φ.z v) (ψ.loc_cont v) (ψ.ne v)).2 hu (φ.lang v)
  refine ⟨W₀, h0, hK, hsp, ?_⟩
  choose N f κ c c0 hf rel using sat_loc e6 β v.1
  choose lam hlam using fun i j => eigen (fun h _ hf => Fam.rInv_whittakerModel _ _ _ _ hf) h0 hK h1 (hf i j)
  choose s y p s0 hs hp e using z_act B schur v
  choose Q hQ kQ using fun i => polyShift_rev (fun j => κ i j * lam i j * s i j)
    (mul_ne_zero (c0 i) (s0 i (N i)))
  refine ⟨Q, hQ, fun W hW hv g₀ hg i z => kQ i _ _ _ fun x => ?_⟩
  obtain ⟨-, eH, rH⟩ := hH.1 _ hW.mem
  set w := SplitCentreEmbedding F S0 β (.ofAdd (Function.update z i x)) * g₀ with hw
  have hw2 : GeneralLinearGroup.map (finiteAdeleEval v) w.2 = 1 := by simpa [hw, SplitCentreEmbedding] using hg
  have cm : ∀ g, w * (1, localToFiniteAdelicGL₂ v g) = (1, localToFiniteAdelicGL₂ v g) * w := fun g =>
    Prod.ext (by simp) (localEmbedding_comm_of_eval_eq_one hw2 g)
  have ex : ∀ g a, H (tensorExtendAtPlace W v (rt g W₀)) a = H (whittakerEulerProduct W) (a * (1, localToFiniteAdelicGL₂ v g)) := fun g a => by
    rw [← rightTranslate_embP_extL, ← hv, tensorExtendAtPlace_self hW.2, rH]; rfl
  have mulP : ∀ g g' : GL (Fin n) (Fv F v.1), ((1, localToFiniteAdelicGL₂ v (g * g')) : AdelicGL F S0 (Fin n)) =
      (1, localToFiniteAdelicGL₂ v g) * (1, localToFiniteAdelicGL₂ v g') := fun g g' => by simp [finitePlaceEmbeddingGL_mul]
  have zz : ∀ k : ℕ, H (whittakerEulerProduct W) ((1, localToFiniteAdelicGL₂ v (zBlk β v.1 i ^ k)) * w) = s i k • H (whittakerEulerProduct W)
      (SplitCentreEmbedding F S0 β (.ofAdd (Function.update z i
        (x - k * (Real.log (qv v.1) / Fintype.card (InfinitePlace F))))) * g₀) := fun k => by
    rw [e, mul_assoc, eH _ _ _ (hp i k), hs, hw, ← mul_assoc, ← map_mul, ← ofAdd_add]
    refine congrArg (fun t => s i k • H (whittakerEulerProduct W) (SplitCentreEmbedding F S0 β (.ofAdd t) * g₀)) (funext fun j => ?_)
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h]
  have := rel i B.E (fun g => H (whittakerEulerProduct W) ((1, localToFiniteAdelicGL₂ v g) * w)) (fun g k hk => by
      simp only [← cm, ← ex, rightTranslate_mul₂, hK k hk]) (fun g u hu => by
      have h2 := inQ_localEmbedding (mem_unipotentRadicalGL_wt.1 hu)
      simp only [finitePlaceEmbeddingGL_one] at h2
      have := eH 1 (1, localToFiniteAdelicGL₂ v u) ((1, localToFiniteAdelicGL₂ v g) * w) ⟨Blocks.HasLeviComponent.one, h2⟩
      rw [map_one] at this
      simp only [mulP, mul_assoc]
      exact this)
  refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)) this
  · rw [zz, mul_smul]
  have h3 := hlam i j B.E
    (LinearMap.proj ((1, localToFiniteAdelicGL₂ v (zBlk β v.1 i ^ (j : ℕ))) * w) ∘ₗ H ∘ₗ tensorExtendAtPlace W v)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, ex, mul_assoc, cm] at h3
  simp only [mulP, mul_assoc]
  rw [h3, ← hv, tensorExtendAtPlace_self hW.2, zz, mul_smul, mul_smul]
theorem gen_step {v : Pf F S0} {W₀} (hsp : Submodule.span ℂ (Set.range fun g => rt g W₀) = φ.P ψ v)
    {S : Submodule ℂ (FiniteAdelicGL₅ F S0 n → ℂ)} (hS : IsRightInvariantSpace S) {W} (hW : φ.Pure ψ W)
    (h : tensorExtendAtPlace W v W₀ ∈ S) : whittakerEulerProduct W ∈ S := by
  have : φ.P ψ v ≤ S.comap (tensorExtendAtPlace W v) := by
    rw [← hsp, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    show tensorExtendAtPlace W v (rt g W₀) ∈ S
    rw [← rightTranslate_embP_extL]; exact hS _ _ h
  rw [← tensorExtendAtPlace_self hW.2 v]; exact this (hW.1 v)
theorem exists_char (e6 : E6Satake F n) (e7 : StandardModuleWhittakerExistence F n) {B : URep (L1 F S0 β)}
    (schur : ∀ y ∈ Subgroup.center (L1 F S0 β), ∃ c : ℂ, ∀ x, B.ρ y x = c • x) {H}
    (hH : HFam F S0 n (φ.Pif ψ) B H) :
    ∃ (s : Fin β.r → ℂ) (H' : (FiniteAdelicGL₅ F S0 n → ℂ) →ₗ[ℂ] AdelicGL F S0 (Fin n) → B.E),
      (∃ ξ ∈ φ.Pif ψ, H' ξ ≠ 0) ∧
      (∀ ξ ∈ φ.Pif ψ, ∀ y p g t, InQA β y p → H' ξ (p * SplitCentreEmbedding F S0 β (.ofAdd t) * g) =
        Complex.exp (∑ i, s i * t i) • B.ρ y (H' ξ g)) ∧
      ∀ ξ ∈ φ.Pif ψ, ∀ g h, H' (rt h ξ) g = H' ξ (g * (1, h)) := by
  classical
  obtain ⟨v, v', hv, hv', p, p', a, b, hp, hp', hne, ha, hb, e, e'⟩ := exists_two_places_distinct_residue_char φ.unr
  have irr := CellEstimates.MirabolicSeriesAndConstantTerms.logIrr p p' a b hp hp' hne ha hb
  rw [← e, ← e'] at irr
  have vne : v ≠ v' := by
    rintro rfl
    rw [div_self (Real.log_pos (one_lt_residueCard₇ _)).ne'] at irr
    exact not_irrational_one irr
  obtain ⟨W₀, h0, hK, hsp, Q, hQ, kQ⟩ := kills e6 e7 schur hH hv
  obtain ⟨W₁, h1, hK', hsp', Q', hQ', kQ'⟩ := kills e6 e7 schur hH hv'
  refine mid (fun _ => Real.log (qv v.1) / Fintype.card (InfinitePlace F))
    (fun _ => Real.log (qv v'.1) / Fintype.card (InfinitePlace F)) Q Q' (fun i => ?_) hQ hQ' (SplitCentreEmbedding F S0 β) (InQA β) (fun y => (B.ρ y).toLinearEquiv.toLinearMap)
    (fun h => (1, h)) rt (φ.Pif ψ) H (whittakerEulerProduct '' {W | φ.Pure ψ W ∧ W v = W₀ ∧ W v' = W₁})
    {h | ∃ k ∈ IntegralGLSubgroup v.1 (Fin n), ∃ k' ∈ IntegralGLSubgroup v'.1 (Fin n), h = localToFiniteAdelicGL₂ v k * localToFiniteAdelicGL₂ v' k'}
    {g | GeneralLinearGroup.map (finiteAdeleEval v) g.2 = 1 ∧ GeneralLinearGroup.map (finiteAdeleEval v') g.2 = 1}
    hasAdelicLeviComponent_conj_splitCentre (fun ξ hξ g => (hH.1 ξ hξ).1.comp (continuous_splitCentre₂.mul continuous_const))
    (fun ξ hξ => (hH.1 ξ hξ).2.1) (fun ξ hξ g h => congrFun ((hH.1 ξ hξ).2.2 h) g) hH.2
    ?_ ?_ ?_ (fun g => ?_) ?_
  rotate_left
  · rintro _ ⟨W, hW, rfl⟩; exact hW.1.mem
  · rintro _ ⟨W, ⟨-, a1, a2⟩, rfl⟩ _ ⟨k, hk, k', hk', rfl⟩
    rw [rightTranslate_mul₂, rightTranslate_embP_prod_whittaker W v', a2, hK' k' hk', ← a2, Function.update_eq_self, rightTranslate_embP_prod_whittaker, a1,
      hK k hk, ← a1, Function.update_eq_self]
  · rw [Datum.Pif_eq, Submodule.span_le]
    rintro _ ⟨W, hW, rfl⟩
    have inv : IsRightInvariantSpace (Submodule.span ℂ {x | ∃ h, ∃ ξ ∈ whittakerEulerProduct ''
        {W | φ.Pure ψ W ∧ W v = W₀ ∧ W v' = W₁}, x = rt h ξ}) := isRightInvariantSpace_span (by
      rintro h _ ⟨h', ξ, hξ, rfl⟩
      exact Submodule.subset_span ⟨h * h', ξ, hξ, rightTranslate_rightTranslate _ _ _⟩)
    refine gen_step hsp inv hW ?_
    rw [tensorExtendAtPlace_eq_pureTensor_update hW.2]
    refine gen_step hsp' inv (hW.update v h0) ?_
    rw [tensorExtendAtPlace_eq_pureTensor_update (hW.update v h0).2]
    exact Submodule.subset_span ⟨1, _, ⟨_, ⟨(hW.update v h0).update v' h1, by
      rw [Function.update_of_ne vne, Function.update_self], Function.update_self ..⟩, rfl⟩,
      (rightTranslate_one₃ _).symm⟩
  · obtain ⟨y, p, t, g₀, hg, k, hk, k', hk', hp, e⟩ := iwasawa_decomposition_two_places₂ β vne g
    exact ⟨y, p, t, g₀, hg, _, ⟨k, hk, k', hk', rfl⟩, hp, e⟩
  · rintro _ ⟨W, ⟨hW, a1, a2⟩, rfl⟩ g hg i
    exact ⟨kQ W hW a1 g hg.1 i, kQ' W hW a2 g hg.2 i⟩
  · rwa [div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem levi_cont' {A : Type} [CommRing A] [TopologicalSpace A] :
    Continuous (β.levi : _ → GL (Fin n) A) := by
  refine cont_gl (fun a b => ?_) fun a b => ?_
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => (l i).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_entry_cont _ _).comp (continuous_apply _), continuous_const]
  · change Continuous fun l : ∀ i, GL (β.B i) A => β.leviMatrix (fun i => ((l i)⁻¹).val) a b
    unfold Blocks.leviMatrix
    split_ifs
    exacts [(gl_inv_entry_cont _ _).comp (continuous_apply _), continuous_const]
theorem heckeRelationsConclusion_of_satake (e6 : E6Satake F n) (e7 : StandardModuleWhittakerExistence F n) (hP : FiniteWhittakerSpaceProperties F S0 n) : HeckeRelationsConclusion F S0 n := by
  intro b0 ψ φ β ρ R H hH
  obtain ⟨s, H', ⟨ξ₀, hξ₀, h0⟩, eH, rH⟩ := exists_char e6 e7 R.schur hH
  obtain ⟨⟨a, g₀⟩, hg₀⟩ := Function.ne_iff.1 h0
  let χ : (∀ i, GL (β.B i) (Af F S0)) → ℂ := fun l => Complex.exp (∑ i, s i * tl (l i))
  have key : ∀ ξ ∈ φ.Pif ψ, ∀ l p g (y : L1 F S0 β), β.HasLeviComponent l p → (∀ i, IsNormOneLift (l i) (y i)) →
      H' ξ (a, p * g) = χ l • R.B.ρ y (H' ξ (a, g)) := fun ξ hξ l p g y hp hy => by
    obtain ⟨p', hp', e⟩ := keyQ hp hy
    rw [← eH ξ hξ y p' _ _ hp', ← e]; simp
  have eqv : ∀ ξ ∈ φ.Pif ψ, ∀ h g, H' (rt h ξ) (a, g) = H' ξ (a, g * h) := fun ξ hξ h g => by
    rw [rH ξ hξ]; simp
  have sm : ∀ ξ ∈ φ.Pif ψ, FSmooth fun g => H' ξ (a, g) := fun ξ hξ => smooth_of_eventually_rightTranslate_eq (by
    filter_upwards [((hP b0 ψ φ).2.1 ξ hξ).1.mem_nhds (rightTranslate_one₃ ξ)] with j hj
    funext g
    rw [rightTranslate_apply₂, ← eqv ξ hξ, show rt j ξ = ξ from hj])
  have χc : IsLocallyConstant χ := by
    have : IsLocallyConstant fun l : ∀ i, GL (β.B i) (Af F S0) => fun i => finiteAdelicAbs F S0 (l i).val.det :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun l => by
        have := fun i => (finiteAdelicAbs_locConst.comp_continuous ((continuous_generalLinearGroup_det (ι := β.B i)).comp
          (continuous_apply (A := fun i => GL (β.B i) (Af F S0)) i))).eventually_eq l
        filter_upwards [eventually_all.2 this] with l' h using funext h
    exact this.comp fun t => Complex.exp (∑ i, s i *
      (Real.log (t i) / (Fintype.card (InfinitePlace F) * Fintype.card (β.B i)) : ℝ))
  have lsm : ∀ ξ ∈ φ.Pif ψ, ∀ g, LSm R.B (H' ξ (a, g)) := fun ξ hξ g => by
    have c1 : IsLocallyConstant fun l => H' ξ (a, β.levi l * g) :=
      (sm ξ hξ).isLocallyConstant.comp_continuous (levi_cont'.mul continuous_const)
    have := (c1.prodMk χc).comp (fun t => t.1 = t.2 • H' ξ (a, g)) {True}
    unfold LSm
    convert this using 1
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Function.comp, Set.mem_singleton_iff, eq_iff_iff,
      iff_true]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := exists_normOneLevi_lift l
      rw [key ξ hξ l _ g y (Blocks.hasLeviComponent_levi l) hy, h y hy]
    · intro h y hy
      rw [key ξ hξ l _ g y (Blocks.hasLeviComponent_levi l) hy] at h
      exact smul_right_injective _ (Complex.exp_ne_zero _) h
  obtain ⟨q, hq, hqe⟩ := R.fin _ hg₀ (lsm ξ₀ hξ₀ g₀)
  let T : (FiniteAdelicGL₅ F S0 n → ℂ) →ₗ[ℂ] (FiniteAdelicGL₅ F S0 n → ⨂[ℂ] i, (ρ i).Y) :=
    LinearMap.pi fun g => q ∘ₗ LinearMap.proj (a, g) ∘ₗ H'
  refine ⟨fun i => s i / (Fintype.card (InfinitePlace F) * Fintype.card (β.B i) : ℝ) - β.rho i,
    T, fun ξ hξ => ⟨(sm ξ hξ).comp q,
      fun l p g hp => ?_⟩, fun h ξ hξ => funext fun g => congrArg q (eqv ξ hξ h g), ξ₀, hξ₀,
      Function.ne_iff.2 ⟨g₀, hq⟩⟩
  obtain ⟨y, hy⟩ := exists_normOneLevi_lift l
  show q (H' ξ (a, p * g)) = _ • PiTensorProduct.map _ (q (H' ξ (a, g)))
  rw [key ξ hξ l p g y hp hy, map_smul, hqe _ l y (lsm ξ hξ g) hy]
  congr 1
  simp only [χ, Complex.exp_sum, sub_add_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  have pos := finiteAdelicAbs_pos (gl_det_isUnit (l i))
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast pos.ne'), ← Complex.ofReal_log pos.le, tl]
  congr 1
  push_cast
  ring
end SymplecticTransfer.HeckeIntegralRelation
namespace SymplecticTransfer
theorem iwasawaGL_holds : IwasawaGLObligation := iwasawaDecompositionGL_holds
theorem heckeRelationsObligation_holds : HeckeRelationsObligation := fun _ _ _ _ _ _ _ e6 e7 _ hP => HeckeIntegralRelation.heckeRelationsConclusion_of_satake e6 e7 hP
end SymplecticTransfer
end
end
