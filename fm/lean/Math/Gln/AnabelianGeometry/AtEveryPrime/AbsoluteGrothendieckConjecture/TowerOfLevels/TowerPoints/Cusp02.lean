import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.Cusp02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.FixedPlace02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.ConjugateStabiliser02


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_Cusp_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p := by
  intro X A hns T O
  have hg := hI.gal X A T ⊤ (by simp)
  obtain ⟨ν, ⟨hν, -⟩, -⟩ := (hg.2.2.2.2.2.1 O).2
  have hst : ∀ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ Cyc ν := by
    intro e h1 h2
    have he : SemidirectProduct.inl (e : ArithSemidirectProduct₂AtEveryPrime A).left = (e : ArithSemidirectProduct₂AtEveryPrime A) := by ext1 <;> simp [h1]
    have hD : (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ T.D := by
      change SemidirectProduct.inl _ ∈ T.E
      rw [he]; exact e.2
    refine (hν _).2 ⟨trivial, hD, fun z => ?_⟩
    rw [tw_a_mem_atEveryPrime hD, show (⟨_, (hD : SemidirectProduct.inl _ ∈ T.E)⟩ : T.E) = e from Subtype.ext he]
    exact h2 z
  by_cases h1 : ν = 1
  · refine ⟨⟨0, X.hyp.2.1.1⟩, 1, fun e a b => ?_⟩
    have h2 := hst e a b
    rw [h1] at h2
    rw [tw_cyc_one h2]; exact Subgroup.one_mem _
  obtain ⟨-, c, hc, -, hmax⟩ := hI.gi X.F ⟨X.hyp.1.2.2.1, Or.inr ⟨_, _, _, _, _, X.hyp.2.1⟩⟩ ν h1
  have hνc : ν ∈ Cyc c := hc ▸ Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hm : MaxCyc c := ⟨fun h => h1 (tw_cyc_one (h ▸ hνc)), fun c' h => hmax c' (h hνc)⟩
  have hle : ∀ e : T.E, (∀ z, z ∈ O.1 ↔ T.act e⁻¹ z ∈ O.1) → semidirectConjHomAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) c ∈ Cyc c := fun e he => by
    have h2 := (hν _).2 ⟨trivial, mv_semidirectConjHom_of_stabilises₂_atEveryPrime T O e⁻¹ he ((hν ν).1 (tw_cyc_self ν)).2⟩
    have h3 := tw_cyc_map _ (continuous_semidirectConjHom₉_atEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A)) (tw_cyc_le hνc h2)
    rw [Subgroup.coe_inv, semidirectConjHom_apply_inv₇_atEveryPrime] at h3
    exact hmax _ h3 (tw_cyc_self _)
  have hcu : c ∈ Cusp X.x := by
    by_contra hn
    obtain ⟨N, U, hN, hU, hfix⟩ := tw_fix_place_atEveryPrime hI T O
    obtain ⟨U', hU', him⟩ := T.img N hN
    refine hns c hm hn ⟨(U ⊓ U').comap (padicInertiaSubgroup p).subtype ⊓ X.H0,
      ((hU.inter hU').preimage continuous_subtype_val).inter X.hyp.1.2.1, inf_le_right, fun σ hσ => ?_⟩
    obtain ⟨e, he1, he2⟩ := him _ hσ.1.2
    have h2 := hfix e he1 (by rw [glAtEveryPrime, he2]; exact hσ.1.1)
    let O' : Place (Qb p) T.KK := ⟨O.1.comap (T.act e).toRingHom, fun s => by
      change T.act e _ ∈ O.1
      rw [T.semi]; exact O.2.1 _, fun h => O.2.2 (top_unique fun z _ => by
        have : (T.act e).symm z ∈ O.1.comap (T.act e).toRingHom := by rw [h]; exact ValuationSubring.mem_top _
        simpa using this)⟩
    obtain ⟨d, -, hd, hd'⟩ := (hg.2.2.2.2.2.2.1 O O').1 h2
    let e' : T.E := e * ⟨_, (hd : SemidirectProduct.inl d ∈ T.E)⟩
    have h3 : ∀ z, z ∈ O.1 ↔ T.act e' z ∈ O.1 := fun z => by
      rw [hd', tw_a_mem_atEveryPrime hd, map_mul]; rfl
    have h4 : ∀ z, z ∈ O.1 ↔ T.act e'⁻¹ z ∈ O.1 := fun z => by
      rw [h3 (T.act e'⁻¹ z), map_inv]; simp
    have h5 := hle e' h4
    have h6 := tw_cyc_map _ (continuous_semidirectConjHom₉_atEveryPrime (e' : ArithSemidirectProduct₂AtEveryPrime A)) (hle e'⁻¹ (by rw [inv_inv]; exact h3))
    rw [Subgroup.coe_inv, semidirectConjHom_apply_inv₇_atEveryPrime] at h6
    have hρ : A.ρ1 (e' : ArithSemidirectProduct₂AtEveryPrime A).right = X.ρ σ := A.res σ _ (Eq.trans (by simp [e']) he2)
    let θ : X.F →* X.F := (MulAut.conj (e' : ArithSemidirectProduct₂AtEveryPrime A).left⁻¹).toMonoidHom
    have hθ : Continuous θ := (continuous_const.mul continuous_id).mul continuous_const
    have h7 : θ (semidirectConjHomAtEveryPrime (e' : ArithSemidirectProduct₂AtEveryPrime A) c) = X.ρ σ c := by simp [θ, semidirectConjHomAtEveryPrime, hρ, mul_assoc]
    have h8 := tw_cyc_map θ hθ h5
    have h9 := tw_cyc_map θ hθ h6
    rw [h7] at h8 h9
    exact ⟨(e' : ArithSemidirectProduct₂AtEveryPrime A).left⁻¹, le_antisymm (tw_cyc_le h8) (tw_cyc_le h9)⟩
  obtain ⟨i, t, hi⟩ := hcu
  exact ⟨i, t, fun e a b => tw_cyc_le hi (tw_cyc_le hνc (hst e a b))⟩

end

end AbsoluteGrothendieck.LevelTower.Tw
