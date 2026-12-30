import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped MvPowerSeries.WithPiTopology

section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] (α : E →* MulAut Q) (O : Subgroup Q)

theorem k2_P {s : E} : (∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y) ↔
    ∃ m : ∀ y ∈ O, α s y ∈ O, ∀ (l : O →* Multiplicative ℤ_[p]), Continuous l → ∀ y : O, l ⟨α s y, m y y.2⟩ = l y := by
  constructor
  · rintro ⟨c, ⟨-, t⟩, e⟩
    refine ⟨fun y hy => e ⟨y, hy⟩ ▸ (c ⟨y, hy⟩).2, fun l cl y => ?_⟩
    rw [← t l cl y]
    exact congrArg l (Subtype.ext (e y).symm)
  · rintro ⟨m, t⟩
    exact ⟨fun y => ⟨α s y, m y y.2⟩, ⟨⟨_, rfl, fun _ => rfl⟩, t⟩, fun _ => rfl⟩

variable [IsTopologicalGroup Q] [CompactSpace Q]
variable (p) in
def k2N (o : IsOpen (O : Set Q)) : Subgroup E where
  carrier := {s | ∃ c ∈ HomologyTrivialStabilizer₂ p {⇑(α s)} O, ∀ y, (c y).1 = α s y}
  one_mem' := (k2_P α O).2 ⟨fun y hy => by simpa using hy, fun l _ y => by simp⟩
  mul_mem' {s t} a b := by
    obtain ⟨m, u⟩ := (k2_P α O).1 a
    obtain ⟨m', u'⟩ := (k2_P α O).1 b
    refine (k2_P α O).2 ⟨fun y hy => by rw [map_mul]; exact m _ (m' y hy), fun l cl y => ?_⟩
    rw [← u' l cl y, ← u l cl ⟨α t y, m' y y.2⟩]
    simp [map_mul]
  inv_mem' {s} a := by
    obtain ⟨m, u⟩ := (k2_P α O).1 a
    have le : O.map (α s).toMonoidHom ≤ O := by
      rintro _ ⟨y, hy, rfl⟩
      exact m y hy
    have := Subgroup.quotient_finite_of_isOpen O o
    have r := Subgroup.relIndex_mul_index le
    have i1 : (O.map (α s).toMonoidHom).index = O.index := Subgroup.index_map_equiv O (α s)
    rw [i1] at r
    have ge : O ≤ O.map (α s).toMonoidHom := Subgroup.relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (by rw [r, one_mul]))
    have iv : ∀ y, α s⁻¹ (α s y) = y := fun y => by rw [map_inv]; simp
    refine (k2_P α O).2 ⟨fun y hy => ?_, fun l cl y => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := ge hy
      exact (iv z).symm ▸ hz
    · obtain ⟨z, hz, e⟩ := ge y.2
      obtain rfl : y = ⟨α s z, m z hz⟩ := Subtype.ext e.symm
      rw [u l cl ⟨z, hz⟩]
      exact congrArg l (Subtype.ext (iv z))

variable {α O} {o : IsOpen (O : Set Q)}
def inducedActionHom (s : k2N p α O o) : O →* O := ((α s.1).toMonoidHom.comp O.subtype).codRestrict O fun y => ((k2_P α O).1 s.2).choose y y.2

theorem inducedActionHom_val (s : k2N p α O o) (y : O) : (inducedActionHom s y).1 = α s.1 y := rfl
theorem character_inducedActionHom (s : k2N p α O o) (l : O →* Multiplicative ℤ_[p]) (cl : Continuous l) (y : O) : l (inducedActionHom s y) = l y := ((k2_P α O).1 s.2).choose_spec l cl y
theorem eq_inducedActionHom_of_val (s : k2N p α O o) {c : O → O} (h : ∀ y, (c y).1 = α s.1 y) : c = inducedActionHom s := funext fun y => Subtype.ext (h y)
theorem inducedActionHom_mul (s t : k2N p α O o) : (inducedActionHom (s * t) : O → O) = inducedActionHom s ∘ inducedActionHom t := funext fun y => Subtype.ext (by simp [inducedActionHom_val, map_mul])
theorem inducedActionHom_one : (inducedActionHom (1 : k2N p α O o) : O → O) = id := funext fun y => Subtype.ext (by simp [inducedActionHom_val])
theorem continuous_inducedActionHom [TopologicalSpace E] (cα : Continuous fun z : E × Q => α z.1 z.2) (s : k2N p α O o) : Continuous (inducedActionHom s) :=
  Continuous.subtype_mk (cα.comp (continuous_const.prodMk continuous_subtype_val)) _

variable [T2Space Q] [TotallyDisconnectedSpace Q] {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} (p2 : p ≠ 2) (hQ : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (u : IsUniversalSurfaceCharacter x χ)
include p2 hQ u
theorem exists_powerSeries_ringHom_comp_character (ψ : O →* SurfacePowerSeriesRing p h) (c : Continuous ψ) (h1 : ∀ y, MvPowerSeries.constantCoeff (ψ y) = 1) : ∃ ev : SurfacePowerSeriesRing p h →+* SurfacePowerSeriesRing p h, Continuous ev ∧ ev.toMonoidHom.comp χ = ψ := by
  obtain ⟨ev, ⟨c, e⟩, -⟩ := (VirtuallySolubleAction.t_conj_range_of_uv foxVectorStatement_holds p2 hQ u).2.2.2 (Fin h ⊕ Fin h) (ψ.comp (Subgroup.subtype _)) (c.comp continuous_subtype_val) fun _ => h1 _
  exact ⟨ev, c, MonoidHom.ext fun y => DFunLike.congr_fun e ⟨y, trivial⟩⟩

theorem universal_character_inducedActionHom (s : k2N p α O o) (y : O) : χ (inducedActionHom s y) = χ y := universal_character_eq_of_padicInt_homs_eq u (exists_powerSeries_ringHom_comp_character p2 hQ u) fun l cl => character_inducedActionHom s l cl y

theorem stable_of_comp_inducedActionHom_mem (s : k2N p α O o) (W : Set (O → SurfacePowerSeriesRing p h)) (H : ∀ w ∈ W, w ∘ inducedActionHom s ∈ W) : Kw α χ W s.1 := fun σ c cσ hc w hw => by
  obtain rfl := eq_inducedActionHom_of_val s fun y => (hc y).1
  have e : σ = RingHom.id _ := VirtuallySolubleAction.ringHom_ext_of_character (VirtuallySolubleAction.ub_of_uv hQ u) cσ continuous_id fun y => by
    have := (hc y).2
    rwa [universal_character_inducedActionHom p2 hQ u] at this
  subst e
  exact H w hw
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
