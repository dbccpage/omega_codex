import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part14

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Multiplicative Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r l : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Group D] [TopologicalSpace D] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P}
def movedLeaf (Y : LeafData₃ S l D) (κ : AbsoluteGenusZero.CuspidalAut S) : LeafData₃ S l D where
  T := Y.T
  i := ⟨κ.1.1.toMonoidHom.comp Y.i.toMonoidHom, κ.2.1.comp Y.i.continuous_toFun⟩
  inj := κ.1.1.injective.comp Y.inj
  z := Y.z
  a := fun j => κ.1.2.2 (Y.a j)
  u := Y.u * κ.1.2.1⁻¹
theorem movedLeaf_at [Pf P] (H : AbsoluteGenusZero.AllLayersGenusZero S) {Y : LeafData₃ S l D} {O : Subgroup P} (h : Y.LeafInLayer O) {κ : AbsoluteGenusZero.CuspidalAut S} (kp : AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses κ O) : (movedLeaf Y κ).LeafInLayer O := by
  obtain ⟨⟨op, -⟩, L, -⟩ := H O h.1
  obtain ⟨c, o, co, oc, oo⟩ := h.2.2.2.2
  refine ⟨h.1, fun d => kp.1.le ⟨_, h.2.1 d, rfl⟩, fun j => ?_, fun j j' x => h.2.2.2.1 j j' ((kp.2 _).symm.trans (x.trans (kp.2 _))),
    c, o, co, fun j x => oc j (x.trans (kp.2 _)), fun j x => oo j (x.trans (kp.2 _))⟩
  obtain ⟨y, yO, e⟩ := kp.2 (Y.a j)
  obtain ⟨k, g, -, -⟩ := L.cusp (Y.a j)
  have ln : ∀ t : ℤ_[p], Y.i (Y.T.c (Y.z.succAbove j) (ofAdd (t * Y.u.1))) = (Y.a j).1 (t * p ^ k) := fun t =>
    PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => Y.i (Y.T.c (Y.z.succAbove j) (ofAdd (t * Y.u.1))) = (Y.a j).1 (t * p ^ k)) t
      (isClosed_eq (Y.i.continuous_toFun.comp ((Y.T.c _).continuous_toFun.comp (continuous_ofAdd.comp (continuous_mul_const _)))) ((AbsoluteGenusZero.cusp_continuous _).comp (continuous_mul_const _))) fun n => by
        rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, map_pow, ← h.2.2.1 j, g, AbsoluteGenusZero.l1_pow]
  show AbsoluteGenusZero.gn O (κ.1.2.2 (Y.a j)) = κ.1.1 (Y.i (Y.T.c (Y.z.succAbove j) (ofAdd (Y.u * κ.1.2.1⁻¹ : ℤ_[p]ˣ).1)))
  rw [Units.val_mul, mul_comm, ln, κ.2.2.2, ← mul_assoc, Units.mul_inv, one_mul]
  conv_lhs => rw [e, AbsoluteGenusZero.cuspGenerator_smul op _ yO, g]
  rw [e]
  rfl
end ProPGrothendieck.MotivicMarkedExtensions
