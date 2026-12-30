import Mathlib
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertIso
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.StageData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

namespace StageData

variable {k : Type u} [Field k]

def memberLocus (D : StageData.{u} k) : Set ↥D.amb :=
  {x : ↥D.amb | ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.amb)}

theorem mem_memberLocus_iff (D : StageData.{u} k) (x : ↥D.amb) :
    x ∈ D.memberLocus ↔ ∃ J ∈ D.boundary, x ∈ (↑J.support : Set ↥D.amb) :=
  Iff.rfl

end StageData

theorem mem_comap_support_iff_base_mem_support {X Y : Scheme.{u}} (f : X ⟶ Y)
    (J : Y.IdealSheafData) (x : ↥X) :
    x ∈ (J.comap f).support ↔ f.base x ∈ J.support := by
  simp only [Scheme.IdealSheafData.support_comap]
  exact Iff.rfl

namespace StageData

variable {k : Type u} [Field k]

theorem memberLocus_transport (D : StageData.{u} k) {A : Scheme.{u}} (e : A ≅ D.amb) :
    (D.transport e).memberLocus = e.hom.base ⁻¹' D.memberLocus := by
  ext x
  constructor
  · rintro ⟨J, hJ, hx⟩
    obtain ⟨K, hK, rfl⟩ := List.mem_map.1 hJ
    exact ⟨K, hK, (mem_comap_support_iff_base_mem_support e.hom K x).1 hx⟩
  · rintro ⟨K, hK, hx⟩
    exact ⟨K.comap e.hom, List.mem_map.2 ⟨K, hK, rfl⟩,
      (mem_comap_support_iff_base_mem_support e.hom K x).2 hx⟩

end StageData

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem memberLocus_stage (s : MarkedBlowupData p I m E) (i : ℕ) :
    (s.stage i).memberLocus = s.toMarkedSeq.boundaryLocus i := by
  ext x
  refine Iff.trans (StageData.mem_memberLocus_iff (s.stage i) x) ?_
  exact (MarkedBlowupSeq.mem_boundaryLocus_iff s.toMarkedSeq i x).symm

end MarkedBlowupData

structure GoodStage {k : Type u} [Field k] (μ : ℕ) (D : StageData.{u} k) : Prop where
  center_nonempty : (↑D.center.support : Set ↥D.amb).Nonempty
  cert : PrincCert D.amb D.structMap D.ideal μ D.memberLocus D.center

theorem isoInvariantStage_goodStage {k : Type u} [Field k] (hT : MaxContactTransport.{u}) (μ : ℕ) :
    IsoInvariantStage (fun D : StageData.{u} k => GoodStage μ D) := by
  intro D A e hD
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.center_nonempty
    refine ⟨e.inv.base x, ?_⟩
    have key : e.hom.base (e.inv.base x) = x := by
      simp
    have hmem : e.hom.base (e.inv.base x) ∈ D.center.support := by
      rw [key]; exact hx
    exact (mem_comap_support_iff_base_mem_support e.hom D.center (e.inv.base x)).2 hmem
  · have hcert := PrincCert.comap_iso hT e hD.cert
    rw [StageData.memberLocus_transport]
    exact hcert

namespace MarkedBlowupData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem goodStage_stagewise (s : MarkedBlowupData p I m E) (μ : ℕ)
    (hs : ∀ i < s.toBlowupData.length, GoodStage μ (s.stage i)) :
    (∀ i < s.toMarkedSeq.length,
        (↑(s.toMarkedSeq.center i).support : Set ↥(s.toMarkedSeq.obj i)).Nonempty) ∧
      (∀ i < s.toMarkedSeq.length,
        PrincCert (s.toMarkedSeq.obj i) (s.toMarkedSeq.stageMap i) (s.toMarkedSeq.ideal i) μ
          (s.toMarkedSeq.boundaryLocus i) (s.toMarkedSeq.center i)) := by
  constructor
  · intro i hi
    have hi' : i < s.toBlowupData.length := by
      rw [← s.toMarkedSeq_length]; exact hi
    exact (hs i hi').center_nonempty
  · intro i hi
    have hi' : i < s.toBlowupData.length := by
      rw [← s.toMarkedSeq_length]; exact hi
    have h := (hs i hi').cert
    rw [s.memberLocus_stage i] at h
    rw [toMarkedSeq_stageMap]
    exact h

end MarkedBlowupData

end Hironaka

end
