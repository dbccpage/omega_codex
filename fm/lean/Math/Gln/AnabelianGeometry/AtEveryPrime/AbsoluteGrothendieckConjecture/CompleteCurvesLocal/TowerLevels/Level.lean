import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.Level
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.TowerLevels.RegularForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement


namespace AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem towerLevel_gV_atEveryPrime {X : BaseAtEveryPrime p} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) : 2 ≤ gVAtEveryPrime X V := by
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have h1 : 0 < V.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have h2 : 2 ≤ X.g := X.hyp.2.1.1
  have h3 : 0 < V.index * (X.g - 1) := Nat.mul_pos h1 (by omega)
  unfold gVAtEveryPrime
  omega

theorem coe_sum_smul₂_atEveryPrime {X : BaseAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) (V : Subgroup X.F) {n : ℕ} (c : Fin n → Qb p)
    (f : Fin n → T.M V) : ((∑ j, c j • f j : T.M V) : T.KK) = ∑ j, algebraMap (Qb p) T.KK (c j) * (f j : T.KK) := by
  rw [IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl

theorem levelGenusAndPoints_of_dim_atEveryPrime (hG : GaloisTheoryStatementAtEveryPrime p) (hO : DifferentialOfCharacterAtEveryPrime p) (hI : DifferentialInjectiveAtEveryPrime p) (hD : DimensionStatementAtEveryPrime p) : LevelStatementAtEveryPrime p := by
  intro X A T V _ m w Ω _ _ _ _ θ Y g hV hVD hKY hS hθ hY hg hz
  have := (hG X A T.toPre0AtEveryPrime V hV).2.1
  have hm := towerLevel_gV_atEveryPrime hV
  obtain ⟨u, hu, hui⟩ := hD X A V hV
  choose f1 hf1 using fun i => exists_om₃_atEveryPrime hG hO T hV (hu.1 i)
  choose f hf hfw using fun i => om_regular_atEveryPrime hG hO T hV (hu.1 i) (hf1 i)
  choose g0 hg0 hgw using fun j => om_regular_atEveryPrime hG hO T hV (hS.1 j) (hg j)
  have hfi : LinearIndependent (Qb p) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have a1 := congrArg Subtype.val hc
    rw [coe_sum_smul₂_atEveryPrime] at a1
    simp only [hf] at a1
    obtain ⟨a2, a3⟩ := om_sum₃_atEveryPrime hG hO T hV (hu.1 ⟨0, by omega⟩) hu.1 hf1 c Finset.univ
    rw [a1] at a3
    exact congrFun (hui c fun v hv => hI X A T V hV _ a2 a3 v ⟨hVD hv, hv⟩)
  have hsp : ∀ {n : ℕ} {w' : Fin n → X.F → ℂ_[p]} {g' : Fin n → T.M V}, SpnAtEveryPrime A V w' →
      (∀ j, T.IsDifferentialFormOf V (w' j) (g' j)) → ∀ z : T.M V, (z : T.KK) ∈ T.Frm V →
      z ∈ Submodule.span (Qb p) (Set.range g') := by
    rintro n w' g' h1 h2 z ⟨v, hv, hz⟩
    obtain ⟨c, hc⟩ := h1.2 v hv
    refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨c, Subtype.ext ?_⟩
    rw [coe_sum_smul₂_atEveryPrime]
    exact (form_eq_sum_of_class_eq_sum_atEveryPrime hG hO T hV h1.1 h2 hv hz hc).symm
  have hf2 : ∀ i, T.IsDifferentialFormOf V (u i) (f i) := fun i => (hf i).symm ▸ hf1 i
  have hg2 : ∀ j, T.IsDifferentialFormOf V (w j) (g0 j) := fun j => (hg0 j).symm ▸ hg j
  have hs : Submodule.span (Qb p) (Set.range f) = Submodule.span (Qb p) (Set.range g0) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact hsp hS hg2 _ ⟨_, hu.1 i, hf2 i⟩
    · rintro _ ⟨j, rfl⟩
      exact hsp hu hf2 _ ⟨_, hS.1 j, hg2 j⟩
  have hadj : IntermediateField.adjoin (Qb p) {z : T.M V | ∃ i j : Fin (gVAtEveryPrime X V), z = f i / f j} = ⊤ := by
    have a1 : T.KY V ≤ (IntermediateField.adjoin (Qb p) {z : T.M V | ∃ i j : Fin (gVAtEveryPrime X V), z = f i / f j}).map
        ((T.M V).val.restrictScalars (Qb p)) := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨a, ⟨v, hv, ha⟩, b, ⟨v', hv', hb⟩, rfl⟩
      obtain ⟨a0, rfl, -⟩ := om_regular_atEveryPrime hG hO T hV hv ha
      obtain ⟨b0, rfl, -⟩ := om_regular_atEveryPrime hG hO T hV hv' hb
      exact ⟨a0 / b0, div_mem_adjoin_ratios f ⟨0, by omega⟩ (hfi.ne_zero _) (hsp hu hf2 _ ⟨_, hv, ha⟩) (hsp hu hf2 _ ⟨_, hv', hb⟩),
        rfl⟩
    refine top_le_iff.mp fun z _ => ?_
    obtain ⟨z', h1, h2⟩ := a1 ((hKY z).mp z.2)
    obtain rfl : z' = z := Subtype.ext h2
    exact h1
  have hext : ∀ φ : T.M V →ₐ[Qb p] Ω, ∃ io : T.KK →ₐ[Qb p] Ω, ∀ j, io (g j) = φ (g0 j) := fun φ => by
    letI : Algebra (T.M V) Ω := (φ : T.M V →+* Ω).toAlgebra
    let j : T.KK →ₐ[T.M V] Ω := IsAlgClosed.lift
    refine ⟨⟨j, fun s => (j.commutes (algebraMap (Qb p) (T.M V) s)).trans (φ.commutes s)⟩, fun l => ?_⟩
    rw [← hg0]
    exact j.commutes (g0 l)
  have hne : g ≠ 0 := fun e => by
    have a1 : f ⟨0, by omega⟩ ∈ Submodule.span (Qb p) (Set.range g0) := hs ▸ Submodule.subset_span ⟨_, rfl⟩
    have a2 : Submodule.span (Qb p) (Set.range g0) = ⊥ := Submodule.span_eq_bot.mpr (by
      rintro _ ⟨j, rfl⟩
      exact Subtype.ext ((hg0 j).trans (congrFun e j)))
    rw [a2] at a1
    exact hfi.ne_zero _ a1
  obtain ⟨r1, r2, r3⟩ := towerLevel_ff (Qb p) (T.M V) Ω m _ g0 θ f Y hθ hm hfi hfw hs hadj hY fun φ hφ => by
    obtain ⟨io, hio⟩ := hext φ
    simp only [← hio]
    refine hz io hne ?_
    simp only [hio]
    exact hφ
  refine ⟨r1, r2, fun y hy => ?_⟩
  obtain ⟨φ, la, h1, h2⟩ := r3 y hy
  obtain ⟨io, hio⟩ := hext φ
  exact ⟨io, la, h1, fun j => (hio j).trans (h2 j)⟩

end

end AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms
