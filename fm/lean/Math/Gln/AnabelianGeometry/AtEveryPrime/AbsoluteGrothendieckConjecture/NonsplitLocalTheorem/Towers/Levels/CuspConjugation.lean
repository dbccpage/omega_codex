import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.CuspConjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses


section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_a_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (u : T.KK) :
    T.a d u = T.act ⟨_, (hd : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E)⟩ u := by
  simp only [Pre0AtEveryPrime.a, dif_pos (show CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E from hd)]

end

end AbsoluteGrothendieck.CrossedProductExtension.W77.Tw

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_fix_fin_atEveryPrime (T : Pre0AtEveryPrime A) (S : Set T.KK) (hS : S.Finite) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ N → glAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) ∈ U → ∀ z ∈ S, T.act e z = z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, ⊤, by simp, by simp, fun _ _ _ z hz => hz.elim⟩
  | @insert z S _ _ ih =>
    obtain ⟨N, U, hN, hU, h⟩ := ih
    obtain ⟨N', U', hN', hU', h'⟩ := T.cont z
    refine ⟨N ⊓ N', U ⊓ U', hN.inter hN', hU.inter hU', fun e h1 h2 w hw => ?_⟩
    rcases hw with rfl | hw
    · exact h' e h1.2 h2.2
    · exact h e h1.1 h2.1 w hw

theorem tw_fix_place_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ N → glAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) ∈ U → ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ T.act e z ∈ O.1 := by
  classical
  have hg := hI.gal X A T ⊤ (by simp)
  have := hg.1
  obtain ⟨t, htM, ht0, htv, -⟩ := (hg.2.2.2.2.2.1 O).1
  have hs : t⁻¹ ∉ O.1 := fun h => by
    have h1 := (O.1.valuation_le_one_iff _).2 h
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))] at h1
    exact absurd htv (not_lt.2 h1)
  let t' : T.M ⊤ := ⟨t, htM⟩
  have ht' : t' ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have hfin := AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.geo_fin_small (k := Qb p) (G := T.M ⊤)
    (fun _ hp hirr => finite_liesOver_thm (F := T.M ⊤) hp hirr) (finite_liesOverInfty_thm (F := T.M ⊤)) t' ht'
  let sep : Place (Qb p) (T.M ⊤) → T.KK := fun b =>
    if h : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) then (h.choose : T.M ⊤) else 0
  obtain ⟨N, U, hN, hU, h⟩ := tw_fix_fin_atEveryPrime T (insert t (sep '' _)) ((hfin.image sep).insert t)
  refine ⟨N, U, hN, hU, fun e h1 h2 => ?_⟩
  have het : T.act e t = t := h e h1 h2 t (Or.inl rfl)
  let V : ValuationSubring (T.M ⊤) := O.1.comap ((T.act e).toRingHom.comp (algebraMap (T.M ⊤) T.KK))
  have hV : ∀ z : T.M ⊤, z ∈ V ↔ T.act e z ∈ O.1 := fun z => Iff.rfl
  have hVt : t'⁻¹ ∉ V := by
    rw [hV]
    change T.act e t⁻¹ ∉ O.1
    rw [map_inv₀, het]; exact hs
  let b : Place (Qb p) (T.M ⊤) := ⟨V, fun c => by
    rw [hV]
    change T.act e (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [T.semi]; exact O.2.1 _, fun h => hVt (h ▸ trivial)⟩
  have hb : b.1.valuation t' < 1 := by
    refine not_le.1 fun h1 => hVt ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  by_contra hn
  have hex : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) := by
    by_contra hx
    exact hn fun z hz => not_not.1 fun h' => hx ⟨⟨z, hz⟩, h'⟩
  have h3 := h e h1 h2 (sep b) (Or.inr ⟨b, hb, rfl⟩)
  simp only [sep, dif_pos hex] at h3
  exact hex.choose_spec (by rw [show (hex.choose ∈ b.1) = (T.act e hex.choose ∈ O.1) from rfl, h3])

end

end AbsoluteGrothendieck.CrossedProductExtension.W77.Tw

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def semidirectConjHomAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) : X.F →* X.F := (MulAut.conj e.left).toMonoidHom.comp (A.ρ1 e.right).toMonoidHom

theorem inl_semidirectConjHom₉_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) (v : X.F) :
    (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (semidirectConjHomAtEveryPrime e v) : GroupCrossedProductAtEveryPrime A) = e * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * e⁻¹ := by
  rw [CrossedProductTowers.GroupCrossedProductAtEveryPrime.conj_inl]; rfl

theorem continuous_semidirectConjHom₁₀_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) : Continuous (semidirectConjHomAtEveryPrime e) := by
  have h : Continuous fun v : X.F => A.ρ1 e.right v := A.cont.comp (continuous_const.prodMk continuous_id)
  exact (continuous_const.mul h).mul continuous_const

theorem semidirectConjHom_apply_inv₈_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) (v : X.F) : semidirectConjHomAtEveryPrime e (semidirectConjHomAtEveryPrime e⁻¹ v) = v :=
  CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl_injective (A := A) (by rw [inl_semidirectConjHom₉_atEveryPrime, inl_semidirectConjHom₉_atEveryPrime]; group)

theorem semidirectConjHom_mem_stabiliser_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) (he : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1)
    {d : X.F} (hd : T.SendsPlaceTo d O O) : T.SendsPlaceTo (semidirectConjHomAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) d) O O := by
  have hE : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
  have hD : semidirectConjHomAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) d ∈ T.D := by
    change CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl _ ∈ T.E
    rw [inl_semidirectConjHom₉_atEveryPrime]; exact T.E.mul_mem (T.E.mul_mem e.2 hE) (T.E.inv_mem e.2)
  refine ⟨hD, fun z => ?_⟩
  have h1 : (⟨_, (hD : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl _ ∈ T.E)⟩ : T.E) = e * ⟨_, hE⟩ * e⁻¹ := Subtype.ext (inl_semidirectConjHom₉_atEveryPrime _ _)
  rw [tw_a_mem_atEveryPrime hD, h1, map_mul, map_mul]
  change _ ↔ T.act e (T.act ⟨_, hE⟩ (T.act e⁻¹ z)) ∈ O.1
  rw [← he, ← tw_a_mem_atEveryPrime hd.1, ← hd.2, he (T.act e⁻¹ z), map_inv]
  simp

end

end AbsoluteGrothendieck.CrossedProductExtension.W77.Tw

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tw_Cusp_atEveryPrime (hI : InAtEveryPrime p) : CuspConditionAtEveryPrime p := by
  intro X A hns T O
  have hg := hI.gal X A T ⊤ (by simp)
  obtain ⟨ν, ⟨hν, -⟩, -⟩ := (hg.2.2.2.2.2.1 O).2
  have hst : ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).right = 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) → (e : GroupCrossedProductAtEveryPrime A).left ∈ Cyc ν := by
    intro e h1 h2
    have he : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (e : GroupCrossedProductAtEveryPrime A).left = (e : GroupCrossedProductAtEveryPrime A) := by ext1 <;> simp [h1]
    have hD : (e : GroupCrossedProductAtEveryPrime A).left ∈ T.D := by
      change CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl _ ∈ T.E
      rw [he]; exact e.2
    refine (hν _).2 ⟨trivial, hD, fun z => ?_⟩
    rw [tw_a_mem_atEveryPrime hD, show (⟨_, (hD : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl _ ∈ T.E)⟩ : T.E) = e from Subtype.ext he]
    exact h2 z
  by_cases h1 : ν = 1
  · refine ⟨⟨0, X.hyp.2.1.1⟩, 1, fun e a b => ?_⟩
    have h2 := hst e a b
    rw [h1] at h2
    rw [tw_cyc_one h2]; exact Subgroup.one_mem _
  obtain ⟨-, c, hc, -, hmax⟩ := hI.gi X.F ⟨X.hyp.1.2.2.1, Or.inr ⟨_, _, _, _, _, X.hyp.2.1⟩⟩ ν h1
  have hνc : ν ∈ Cyc c := hc ▸ Subgroup.mem_centralizer_singleton_iff.2 rfl
  have hm : MaxCyc c := ⟨fun h => h1 (tw_cyc_one (h ▸ hνc)), fun c' h => hmax c' (h hνc)⟩
  have hle : ∀ e : T.E, (∀ z, z ∈ O.1 ↔ T.act e⁻¹ z ∈ O.1) → semidirectConjHomAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) c ∈ Cyc c := fun e he => by
    have h2 := (hν _).2 ⟨trivial, semidirectConjHom_mem_stabiliser_atEveryPrime T O e⁻¹ he ((hν ν).1 (tw_cyc_self ν)).2⟩
    have h3 := tw_cyc_map _ (continuous_semidirectConjHom₁₀_atEveryPrime (e : GroupCrossedProductAtEveryPrime A)) (tw_cyc_le hνc h2)
    rw [Subgroup.coe_inv, semidirectConjHom_apply_inv₈_atEveryPrime] at h3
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
    let e' : T.E := e * ⟨_, (hd : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E)⟩
    have h3 : ∀ z, z ∈ O.1 ↔ T.act e' z ∈ O.1 := fun z => by
      rw [hd', tw_a_mem_atEveryPrime hd, map_mul]; rfl
    have h4 : ∀ z, z ∈ O.1 ↔ T.act e'⁻¹ z ∈ O.1 := fun z => by
      rw [h3 (T.act e'⁻¹ z), map_inv]; simp
    have h5 := hle e' h4
    have h6 := tw_cyc_map _ (continuous_semidirectConjHom₁₀_atEveryPrime (e' : GroupCrossedProductAtEveryPrime A)) (hle e'⁻¹ (by rw [inv_inv]; exact h3))
    rw [Subgroup.coe_inv, semidirectConjHom_apply_inv₈_atEveryPrime] at h6
    have hρ : A.ρ1 (e' : GroupCrossedProductAtEveryPrime A).right = X.ρ σ := A.res σ _ (Eq.trans (by simp [e']) he2)
    let θ : X.F →* X.F := (MulAut.conj (e' : GroupCrossedProductAtEveryPrime A).left⁻¹).toMonoidHom
    have hθ : Continuous θ := (continuous_const.mul continuous_id).mul continuous_const
    have h7 : θ (semidirectConjHomAtEveryPrime (e' : GroupCrossedProductAtEveryPrime A) c) = X.ρ σ c := by simp [θ, semidirectConjHomAtEveryPrime, hρ, mul_assoc]
    have h8 := tw_cyc_map θ hθ h5
    have h9 := tw_cyc_map θ hθ h6
    rw [h7] at h8 h9
    exact ⟨(e' : GroupCrossedProductAtEveryPrime A).left⁻¹, le_antisymm (tw_cyc_le h8) (tw_cyc_le h9)⟩
  obtain ⟨i, t, hi⟩ := hcu
  exact ⟨i, t, fun e a b => tw_cyc_le hi (tw_cyc_le hνc (hst e a b))⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.W77.Tw

end
