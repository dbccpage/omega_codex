import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.NoetherianBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Charts.BlowupSmoothness
import Gln.AlgebraicGeometry.Resolution.Charts.SNCBlowup
import Gln.AlgebraicGeometry.Resolution.Coordinates.ChartGeom
import Gln.AlgebraicGeometry.Resolution.Coordinates.SNC
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

theorem seq_lemma6 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData) (x₀ : X₀)
    (h : CoordinatesDef3 p E (e.hom.base x₀)) :
    CoordinatesDef3 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) x₀ := by
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h.exists_chart
  have hiso : IsIso (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  have hcet : AlgebraicGeometry.Etale c.map := c.isEtale
  have hAet : AlgebraicGeometry.Etale (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := inferInstance
  have hmem : x₀ ∈ e.hom ⁻¹ᵁ U := hxU
  refine coordinates_lemma21
    ⟨e.hom ⁻¹ᵁ U, hmem, m,
      ⟨e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map, ?_, inferInstance⟩, a, ?_, ?_, ?_⟩
  · rw [Category.assoc, c.comp_struct, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  · intro i hi j hj t hit hjt
    exact h1 i (by simpa using hi) j (by simpa using hj) t hit hjt
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    have hget : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [hget,
      restrictIdeal_comap_eq_comap_resLE_restrictIdeal e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
      h2 i hi' hnone]
    simp
  · intro i hi t hit
    have hi' : i < E.length := by simpa using hi
    have key : restrictIdeal ((E[i]'hi').comap e.hom) (e.hom ⁻¹ᵁ U)
        = (coordSubspaceIdeal k m {t}).comap
            (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map) := by
      rw [restrictIdeal_comap_eq_comap_resLE_restrictIdeal e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
        h3 i hi' t hit, EtaleChart.coordIdeal_eq, ← Scheme.IdealSheafData.comap_comp]
    have hget : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [hget]
    exact key

theorem seq_lemma11 {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData)
    (h : CoordinatesDef2 p E) :
    CoordinatesDef2 (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) := by
  obtain ⟨-, hpt⟩ := (coordinates_lemma28 p E).mp h
  refine (coordinates_lemma28 _ _).mpr
    ⟨?_, fun x₀ => seq_lemma6 p e E x₀ (hpt (e.hom.base x₀))⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine isSmoothDivisor_of_chartAt _ ?_
  intro x
  obtain ⟨U₀, hxU₀, n, c₀, a, k1, k2, k3⟩ :=
    (seq_lemma6 p e E x (hpt (e.hom.base x))).exists_chart
  refine ⟨U₀, hxU₀, n, c₀, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (k2 i hi hai)
  · exact Or.inr ⟨t, k3 i hi t hai⟩

namespace MarkedSeq

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

theorem structMapOver_zero (s : MarkedSeq p I E) :
    s.structMapOver 0 = s.toBlowupSeq.isoZero.hom ≫ p := by
  rw [structMapOver_def, BlowupSeq.structMap_zero]

theorem structMapOver_succ (s : MarkedSeq p I E) (i : ℕ) :
    s.structMapOver (i + 1) = s.toBlowupSeq.blowupMap i ≫ s.structMapOver i := by
  rw [structMapOver_def, structMapOver_def, BlowupSeq.blowupMap_eq_down, ← Category.assoc,
    BlowupSeq.structMap_down]

theorem smooth_structMapOver [AlgebraicGeometry.Smooth p] (s : MarkedSeq p I E) (i : ℕ)
    (hi : i ≤ s.toBlowupSeq.length) :
    AlgebraicGeometry.Smooth (s.structMapOver i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [structMapOver_zero]
    infer_instance
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSeq.length := hi
    have := ih (le_of_lt hn)
    rw [structMapOver_succ]
    exact smooth_comp_of_isBlowup (s.seq_lemma2 n hn)
      (s.toBlowupSeq.isBlowup_blowupMap n hn)

theorem seq_lemma7 [AlgebraicGeometry.Smooth p] (s : MarkedSeq p I E)
    (hE : CoordinatesDef2 p E)
    (hN : ∀ i, i ≤ s.toBlowupSeq.length → NoetherianSpace ↥(s.toBlowupSeq.obj i)) :
    ∀ i, i ≤ s.toBlowupSeq.length → CoordinatesDef2 (s.structMapOver i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.toBlowupSeq.isoZero.hom) := by
      rw [s.boundary_zero, BlowupSeq.structMap_zero]
    rw [hb, structMapOver_zero]
    exact seq_lemma11 p s.toBlowupSeq.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.toBlowupSeq.length := hi
    have : NoetherianSpace ↥(s.toBlowupSeq.obj (n + 1)) := hN (n + 1) hi
    have key := charts_lemma8 (s.structMapOver n)
      (s.toBlowupSeq.blowupMap n) (s.toBlowupSeq.center n) (s.boundary n)
      (s.toBlowupSeq.isBlowup_blowupMap n hn) (ih (le_of_lt hn))
      (s.seq_lemma2 n hn)
    rw [structMapOver_succ, s.boundary_succ_eq n hn]
    exact key

theorem isNoetherian_obj [AlgebraicGeometry.IsNoetherian X] (s : MarkedSeq p I E) (i : ℕ)
    (hi : i ≤ s.toBlowupSeq.length) :
    AlgebraicGeometry.IsNoetherian (s.toBlowupSeq.obj i) :=
  isNoetherian_blowupSeq_obj s.toBlowupSeq i hi

theorem seq_lemma9 [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.IsNoetherian X] (s : MarkedSeq p I E) (hE : CoordinatesDef2 p E) :
    ∀ i, i ≤ s.toBlowupSeq.length → CoordinatesDef2 (s.structMapOver i) (s.boundary i) := by
  refine seq_lemma7 s hE ?_
  intro i hi
  have := s.isNoetherian_obj i hi
  infer_instance

end MarkedSeq

end Hironaka

end
