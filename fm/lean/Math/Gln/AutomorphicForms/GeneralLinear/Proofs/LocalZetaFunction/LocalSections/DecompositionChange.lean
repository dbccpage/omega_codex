import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Decompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.SlabLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSectionFactorization
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {i l n : ℕ}

def cell₃ (u : Blk (i + l) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin l) (v.adicCompletion k))
    (x : Blk (i + l) l → v.adicCompletion k) : GL (Fin (i + l)) (v.adicCompletion k) := uni u * bl a d * wb i l * uni x

def off (v : Pl k) (a : G k n) : G k n := a * finitePlaceEmbedding v (gv v a)⁻¹
def adeleAwayFromPlace (v : Pl k) (x : Ad k) : Ad k := x - ev v (pv v x)

theorem component_offPlace_self (hb : AdeleComponentProperties k) (x : Ad k) : pv v (adeleAwayFromPlace v x) = 0 := by rw [adeleAwayFromPlace, map_sub, (hb.ev v _).2.1, sub_self]
theorem component_offPlace_of_ne (hb : AdeleComponentProperties k) {w : Pl k} (h : w ≠ v) (x : Ad k) : pv w (adeleAwayFromPlace v x) = pv w x := by rw [adeleAwayFromPlace, map_sub, (hb.ev v _).2.2 w h, sub_zero]
theorem infinitePart_offPlace (hb : AdeleComponentProperties k) (x : Ad k) : pinf (adeleAwayFromPlace v x) = pinf x := by rw [adeleAwayFromPlace, map_sub, (hb.ev v _).1, sub_zero]
theorem off_v (hc : AdelicGLComponentProperties k n) (a : G k n) : gv v (off v a) = 1 := by rw [off, map_mul, (hc.jF v _).2.1, mul_inv_cancel]
theorem off_w (hc : AdelicGLComponentProperties k n) {w : Pl k} (h : w ≠ v) (a : G k n) : gv w (off v a) = gv w a := by rw [off, map_mul, (hc.jF v _).2.2 w h, mul_one]
theorem off_i (hc : AdelicGLComponentProperties k n) (a : G k n) : glInfiniteComponent (off v a) = glInfiniteComponent a := by rw [off, map_mul, (hc.jF v _).1, mul_one]

def repl (v : Pl k) (D : BigCellDecomposition₂ k i l) (u : Blk (i + l) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k)) (d : GL (Fin l) (v.adicCompletion k))
    (x : Blk (i + l) l → v.adicCompletion k) : BigCellDecomposition₂ k i l :=
  ⟨fun p => adeleAwayFromPlace v (D.u p) + ev v (u p), off v D.a * finitePlaceEmbedding v a, off v D.d * finitePlaceEmbedding v d, fun p => adeleAwayFromPlace v (D.x p) + ev v (x p), D.κ⟩

theorem map_decomposition_element {R' : Type} [CommRing R'] (f : Ad k →+* R') (D : BigCellDecomposition₂ k i l) : GeneralLinearGroup.map f D.el =
    uni (f ∘ D.u) * bl (GeneralLinearGroup.map f D.a) (GeneralLinearGroup.map f D.d) * wb i l * uni (f ∘ D.x) * GeneralLinearGroup.map f D.κ := by
  rw [BigCellDecomposition₂.el, map_mul, map_mul, map_mul, map_mul, map_uni, map_uni, map_blockDiag₂, map_blockWeyl]

theorem component_decomposition_element (D : BigCellDecomposition₂ k i l) (h : gv v D.κ = 1) : gv v D.el = cell₃ (pv v ∘ D.u) (gv v D.a) (gv v D.d) (pv v ∘ D.x) := by
  have := map_decomposition_element (pv v) D
  rw [show GeneralLinearGroup.map (pv v) D.κ = 1 from h, mul_one] at this
  exact this

theorem swap (hb : AdeleComponentProperties k) (hc : ∀ n, AdelicGLComponentProperties k n) (D : BigCellDecomposition₂ k i l) (h : gv v D.κ = 1) (u : Blk (i + l) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k))
    (d : GL (Fin l) (v.adicCompletion k)) (x : Blk (i + l) l → v.adicCompletion k) :
    (repl v D u a d x).el = D.el * finitePlaceEmbedding v ((gv v D.el)⁻¹ * cell₃ u a d x) := by
  apply (hc _).ext
  · rw [map_mul, ((hc _).jF v _).1, mul_one]
    show GeneralLinearGroup.map pinf _ = GeneralLinearGroup.map pinf _
    rw [map_decomposition_element, map_decomposition_element]
    have e1 : pinf ∘ (repl v D u a d x).u = pinf ∘ D.u := funext fun p => by
      show pinf (adeleAwayFromPlace v (D.u p) + ev v (u p)) = _
      rw [map_add, infinitePart_offPlace hb, (hb.ev v _).1, add_zero]; rfl
    have e2 : pinf ∘ (repl v D u a d x).x = pinf ∘ D.x := funext fun p => by
      show pinf (adeleAwayFromPlace v (D.x p) + ev v (x p)) = _
      rw [map_add, infinitePart_offPlace hb, (hb.ev v _).1, add_zero]; rfl
    have e3 : GeneralLinearGroup.map pinf (repl v D u a d x).a = GeneralLinearGroup.map pinf D.a := by
      show glInfiniteComponent (off v D.a * finitePlaceEmbedding v a) = glInfiniteComponent D.a
      rw [map_mul, off_i (hc _), ((hc _).jF v _).1, mul_one]
    have e4 : GeneralLinearGroup.map pinf (repl v D u a d x).d = GeneralLinearGroup.map pinf D.d := by
      show glInfiniteComponent (off v D.d * finitePlaceEmbedding v d) = glInfiniteComponent D.d
      rw [map_mul, off_i (hc _), ((hc _).jF v _).1, mul_one]
    rw [e1, e2, e3, e4]; rfl
  · intro w
    by_cases hw : w = v
    · subst hw
      rw [map_mul, ((hc _).jF w _).2.1, mul_inv_cancel_left, component_decomposition_element _ (show gv w (repl w D u a d x).κ = 1 from h)]
      have e1 : pv w ∘ (repl w D u a d x).u = u := funext fun p => by
        show pv w (adeleAwayFromPlace w (D.u p) + ev w (u p)) = _
        rw [map_add, component_offPlace_self hb, (hb.ev w _).2.1, zero_add]
      have e2 : pv w ∘ (repl w D u a d x).x = x := funext fun p => by
        show pv w (adeleAwayFromPlace w (D.x p) + ev w (x p)) = _
        rw [map_add, component_offPlace_self hb, (hb.ev w _).2.1, zero_add]
      have e3 : gv w (repl w D u a d x).a = a := by
        show gv w (off w D.a * finitePlaceEmbedding w a) = a
        rw [map_mul, off_v (hc _), ((hc _).jF w _).2.1, one_mul]
      have e4 : gv w (repl w D u a d x).d = d := by
        show gv w (off w D.d * finitePlaceEmbedding w d) = d
        rw [map_mul, off_v (hc _), ((hc _).jF w _).2.1, one_mul]
      rw [e1, e2, e3, e4]
    · rw [map_mul, ((hc _).jF v _).2.2 w hw, mul_one]
      show GeneralLinearGroup.map (pv w) _ = GeneralLinearGroup.map (pv w) _
      rw [map_decomposition_element, map_decomposition_element]
      have e1 : pv w ∘ (repl v D u a d x).u = pv w ∘ D.u := funext fun p => by
        show pv w (adeleAwayFromPlace v (D.u p) + ev v (u p)) = _
        rw [map_add, component_offPlace_of_ne hb hw, (hb.ev v _).2.2 w hw, add_zero]; rfl
      have e2 : pv w ∘ (repl v D u a d x).x = pv w ∘ D.x := funext fun p => by
        show pv w (adeleAwayFromPlace v (D.x p) + ev v (x p)) = _
        rw [map_add, component_offPlace_of_ne hb hw, (hb.ev v _).2.2 w hw, add_zero]; rfl
      have e3 : GeneralLinearGroup.map (pv w) (repl v D u a d x).a = GeneralLinearGroup.map (pv w) D.a := by
        show gv w (off v D.a * finitePlaceEmbedding v a) = gv w D.a
        rw [map_mul, off_w (hc _) hw, ((hc _).jF v _).2.2 w hw, mul_one]
      have e4 : GeneralLinearGroup.map (pv w) (repl v D u a d x).d = GeneralLinearGroup.map (pv w) D.d := by
        show gv w (off v D.d * finitePlaceEmbedding v d) = gv w D.d
        rw [map_mul, off_w (hc _) hw, ((hc _).jF v _).2.2 w hw, mul_one]
      rw [e1, e2, e3, e4]; rfl

theorem replace_admissible (hb : AdeleComponentProperties k) {S : Finset (Pl k)} (hv : v ∈ S) {D : BigCellDecomposition₂ k i l} (h : D.IsAdaptedToPlaces S) (u : Blk (i + l) i → v.adicCompletion k) (a : GL (Fin i) (v.adicCompletion k))
    (d : GL (Fin l) (v.adicCompletion k)) (x : Blk (i + l) l → v.adicCompletion k) : (repl v D u a d x).IsAdaptedToPlaces S := by
  refine ⟨fun w hw p => ?_, h.2⟩
  have hne : w ≠ v := fun e => hw (e ▸ hv)
  show pv w (adeleAwayFromPlace v (D.x p) + ev v (x p)) = 0
  rw [map_add, component_offPlace_of_ne hb hne, (hb.ev v _).2.2 w hne, add_zero, h.1 w hw p]
end GeneralLinearForms.Proofs₂.WhittakerSectionFactorization
