import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.SeqRel
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Descent.SeqCalculus
import Gln.AlgebraicGeometry.Resolution.MaximalContact.Tuning
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.CertificateBasic
import Gln.AlgebraicGeometry.Resolution.Principalization.Certificates
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactCorrectA
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactFunctor
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactStep
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.StrictPullbackDatum
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.Concat
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.ControlledFamily
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem orderCert_congr_mult {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ μ' : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : μ = μ')
    (c : OrderCert W p N μ Mem Z) : OrderCert W p N μ' Mem Z := by
  subst h
  exact c

private theorem orderCert_congr_p {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : p = p')
    (c : OrderCert W p N μ Mem Z) : OrderCert W p' N μ Mem Z := by
  subst h
  exact c

private theorem boundaryLocus_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : MarkedBlowupSeq p I m E) (t : ℕ) :
    MarkedBlowupSeq.boundaryLocus s t
      = ⋃ D ∈ s.boundary t, (↑D.support : Set ↥(s.obj t)) := by
  ext x
  rw [MarkedBlowupSeq.mem_boundaryLocus_iff]
  constructor
  · rintro ⟨D, hD, hx⟩
    exact Set.mem_iUnion₂.2 ⟨D, hD, hx⟩
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hx⟩

private theorem pbMap_boundary_of_flat {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupData X}
    (hf : AlgebraicGeometry.Flat g)
    (s : MarkedBlowupData q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : StrictPullbackSeq g s.toMarkedSeq.toBlowupSeq d.toSeq)
    (hNd : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (hNt : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (i : ℕ) (hi : i ≤ s.length) :
    s.boundary i = List.map (fun A => A.comap (s.pbMap D i hi)) (d.bdry E i) := by
  have := hf
  exact MarkedBlowupData.pbMap_boundary s D hNd hNt i hi

private theorem surjective_pbMap_of_flat_of_surjective {k : Type u} [Field k] {X' X : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : BlowupData X}
    (hf : AlgebraicGeometry.Flat g) (hs : AlgebraicGeometry.Surjective g)
    (s : MarkedBlowupData q (I.comap g) m (List.map (fun A => A.comap g) E))
    (D : StrictPullbackSeq g s.toMarkedSeq.toBlowupSeq d.toSeq)
    (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Surjective (s.pbMap D i hi) := by
  have := hf
  have := hs
  exact MarkedBlowupData.surjective_pbMap s D i hi

theorem iUnion_support_comap_eq_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    (l : List Y.IdealSheafData) :
    (⋃ J ∈ l.map (fun D => D.comap f), (↑J.support : Set ↥X)) =
      (⇑f) ⁻¹' (⋃ J ∈ l, (↑J.support : Set ↥Y)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨J, hJ, hx⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hJ
    exact Set.mem_preimage.2 (Set.mem_iUnion₂.2
      ⟨D, hD, (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mp hx⟩)
  · intro hx
    obtain ⟨D, hD, hx⟩ := Set.mem_iUnion₂.1 (Set.mem_preimage.1 hx)
    exact Set.mem_iUnion₂.2
      ⟨D.comap f, List.mem_map.2 ⟨D, hD, rfl⟩,
        (AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap ..).mpr hx⟩

namespace MaxContactFunctor

private theorem bdry_mem_of_forall_mem {X : Scheme.{u}} (d : BlowupData X)
    (E E' : List X.IdealSheafData) (hEE : ∀ D ∈ E, D ∈ E') :
    ∀ (t : ℕ) (D : (d.obj t).IdealSheafData), D ∈ d.bdry E t → D ∈ d.bdry E' t := by
  intro t
  induction t with
  | zero =>
      intro D hD
      rw [BlowupData.bdry_zero] at hD ⊢
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hD
      exact List.mem_map.2 ⟨A, hEE A hA, rfl⟩
  | succ t ih =>
      intro D hD
      rw [BlowupData.bdry_succ] at hD ⊢
      rcases List.mem_append.1 hD with hmem | hmem
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hmem
        exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨A, ih A hA, rfl⟩))
      · exact List.mem_append.2 (Or.inr hmem)

theorem bdry_trim_mem (T : MarkedTriple.{u}) (d : BlowupData T.scheme) (t : ℕ)
    (D : (d.obj t).IdealSheafData)
    (hD : D ∈ d.bdry (MaxContactBody.trim T).boundary t) :
    D ∈ d.bdry T.boundary t := by
  refine bdry_mem_of_forall_mem d _ _ ?_ t D hD
  intro A hA
  rw [MaxContactBody.trim_boundary] at hA
  exact (List.mem_filter.1 hA).1

section

variable (hinv : IsoInvariance.{u}) (P : ℕ → Prop) (A : ℕ → Principalization.{u})
  (B : Principalization.{u})

theorem orderReduction_lemma2 (hstar : StarFacts hinv P A) (hd : DescentFacts hinv P A B)
    (T : MarkedTriple.{u}) (h : Hyp P T) (hone : T.mult = 1)
    (d : BlowupData T.scheme)
    (hmk : d.IsMarked T.structMap T.ideal T.mult T.boundary)
    (hpb : IsStrictPullbackSeq (MaxContactStep.coverMap T h.valid)
      (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toSeq d.toSeq)
    (t : ℕ) (ht : t < d.length) :
    OrderCert ((d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq.obj t)
      (MarkedBlowupSeq.stageMap
        (d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq t)
      ((d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq.ideal t)
      T.mult
      (MarkedBlowupSeq.boundaryLocus
        (d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq t)
      ((d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq.center t) := by
  classical
  have hflat := hd.flat_coverMap T h
  have hsurjc := hd.surjective_coverMap T h
  have htun : MaxContactStep.tunedIdeal T h.valid = T.ideal :=
    hd.tunedIdeal_of_mult_one T h.valid hone
  have hmul : MaxContactStep.tuneMult T = T.mult := by
    show tuneExp T.mult = T.mult
    rw [hone]
    exact tuneExp_one
  have hDat : StrictPullbackSeq (MaxContactStep.coverMap T h.valid)
      (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.toBlowupSeq
      d.toSeq := hpb.toStrictPullbackSeq
  have hlen : (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).length = d.length :=
    MarkedBlowupData.length_eq_of_pbData _ hDat
  have htu : t ≤ (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).length := by omega
  have htlt : t < (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).length := by omega
  have hN := hd.locallyNoetherian T h d hpb
  have hdiv : ∀ i < d.length, ∃ B',
      exceptionalIdeal (d.map i) (d.center i) ^ (MaxContactStep.tuneMult T) * B' =
        (d.ctrlIdeal (MaxContactStep.tunedIdeal T h.valid) (MaxContactStep.tuneMult T) i).comap
          (d.map i) := by
    rw [htun, hmul]
    exact hmk.1
  have hid := MarkedBlowupData.pbMap_ideal
    (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)) hDat hdiv t htu
  have hctr := MarkedBlowupData.pbMap_center
    (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)) hDat t htlt
  have hbd := pbMap_boundary_of_flat hflat
    (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)) hDat hN.1 hN.2 t htu
  have hstr := isPullback_structMap_of_isPullback_blowupMap (MaxContactStep.coverMap T h.valid)
    (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.toBlowupSeq d.toSeq
    (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.toBlowupSeq.length
    (fun i hi => hDat.comp i hi) hDat.comp_zero (fun i hi => hDat.pullback i hi) t
    (MarkedBlowupData.le_toBlowupSeq_length _ htu)
  have hw : (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.structMap t ≫
      MaxContactStep.coverMap T h.valid =
      hDat.comp t (MarkedBlowupData.le_toBlowupSeq_length _ htu) ≫ d.proj t := by
    rw [← BlowupData.toSeq_structMap]
    exact hstr.w.symm
  have hw' : (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.structMap t ≫
      MaxContactStep.coverMap T h.valid =
      ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).pbMap hDat t htu) ≫
        d.proj t := hw
  have hcs := MaxContactStep.coverTriple_structMap T h.valid
  have e1 : (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.structMap t ≫
      (MaxContactStep.coverTriple T h.valid).structMap =
      ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).pbMap hDat t htu) ≫
        (d.proj t ≫ T.structMap) :=
    (congrArg (fun φ =>
        (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.structMap t ≫ φ)
        hcs).trans
      (((Category.assoc _ _ _).symm).trans
        ((congrArg (fun φ => φ ≫ T.structMap) hw').trans (Category.assoc _ _ _)))
  have hci : d.ctrlIdeal (MaxContactStep.tunedIdeal T h.valid)
      (MaxContactStep.coverTriple T h.valid).mult t = d.ctrlIdeal T.ideal T.mult t := by
    rw [htun, MaxContactStep.coverTriple_mult, hmul]
  have e2 : (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.ideal t =
      (((d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq.ideal t).comap
        ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).pbMap hDat t htu)) := by
    simp only [MarkedBlowupData.toMarkedSeq_ideal, BlowupData.toMarkedData_ideal]
    exact hid.trans (congrArg (fun J => J.comap
      ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).pbMap hDat t htu)) hci)
  have e3 : (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.center t =
      (((d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq.center t).comap
        ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).pbMap hDat t htu)) := by
    simp only [MarkedBlowupData.toMarkedSeq_center, BlowupData.toMarkedData_center]
    exact hctr
  have e4 : MarkedBlowupSeq.boundaryLocus
      (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq t =
      ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).pbMap hDat t htu) ⁻¹'
        MarkedBlowupSeq.boundaryLocus
          (d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq t := by
    simp only [boundaryLocus_eq, MarkedBlowupData.toMarkedSeq_boundary,
      BlowupData.toMarkedData_boundary]
    rw [hbd]
    exact iUnion_support_comap_eq_preimage _ _
  have hp : MarkedBlowupSeq.stageMap
      (d.toMarkedData T.structMap T.ideal T.mult T.boundary hmk).toMarkedSeq t
      = d.proj t ≫ T.structMap := by
    simp only [MarkedBlowupSeq.stageMap_eq, MarkedBlowupData.toMarkedSeq_structMap,
      BlowupData.toMarkedData_proj]
    rfl
  refine orderCert_congr_p hp.symm ?_
  refine hd.orderReductionField2 T.base
      ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).obj t) _ _
      ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).pbMap hDat t htu) ?_ ?_
      _ _ _ _ ?_
  · exact hd.comp_openImmersion T h d hDat t htu
  · exact surjective_pbMap_of_flat_of_surjective hflat hsurjc
      (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)) hDat t htu
  · have hc : OrderCert
        ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.obj t)
        ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.structMap t ≫
          (MaxContactStep.coverTriple T h.valid).structMap)
        ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.ideal t) 1
        (MarkedBlowupSeq.boundaryLocus
          (MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq t)
        ((MaxContactStep.coverSeq T h.valid hinv (lowerFamily A T)).toMarkedSeq.center t) :=
      hstar.cert T h hone t htlt
    rw [e1, e2, e3, e4] at hc
    exact orderCert_congr_mult hone.symm hc

theorem mainFunctor_cert (hstar : StarFacts hinv P A) (hd : DescentFacts hinv P A B)
    (T : MarkedTriple.{u}) (hv : T.Valid) (hdim : P T.dim)
    (hord : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (t : ℕ) (ht : t < (mainFunctor hinv A T).length) :
    OrderCert ((mainFunctor hinv A T).obj t)
      (MarkedBlowupSeq.stageMap (mainFunctor hinv A T) t)
      ((mainFunctor hinv A T).ideal t)
      T.mult
      (MarkedBlowupSeq.boundaryLocus (mainFunctor hinv A T) t)
      ((mainFunctor hinv A T).center t) := by
  classical
  rcases Nat.lt_or_ge T.mult 2 with hm2 | hm2
  · have hone : T.mult = 1 := le_antisymm (by omega) hv.one_le_mult
    by_cases hemp : coSupport T.ideal T.mult = ∅
    · have h0 := mainFunctor_length_eq_zero hinv P A T hv hdim hord hemp
      omega
    · have hyp : Hyp P T := ⟨hdim, hord, Set.nonempty_iff_ne_empty.2 hemp, hv⟩
      obtain ⟨d, hm', hpb', heq⟩ := exists_blowupData_mainFunctor hinv P A B hstar hd T hyp
      have honeT : (MaxContactBody.trim T).mult = 1 := by
        rw [MaxContactBody.trim_mult]; exact hone
      have htrim : Hyp P (MaxContactBody.trim T) := hyp.trim hd
      have hmk0 := hd.isMarked (MaxContactBody.trim T) htrim d hpb'
      have htun : MaxContactStep.tunedIdeal (MaxContactBody.trim T) htrim.valid =
          (MaxContactBody.trim T).ideal :=
        hd.tunedIdeal_of_mult_one (MaxContactBody.trim T) htrim.valid honeT
      have hmul : MaxContactStep.tuneMult (MaxContactBody.trim T)
          = (MaxContactBody.trim T).mult := by
        show tuneExp (MaxContactBody.trim T).mult = (MaxContactBody.trim T).mult
        rw [honeT]
        exact tuneExp_one
      rw [htun, hmul] at hmk0
      have htlen : t < d.length := by
        rw [heq] at ht
        rw [MarkedBlowupData.toMarkedSeq_length, BlowupData.toMarkedData_length] at ht
        exact ht
      have hcert := orderReduction_lemma2 hinv P A B hstar hd (MaxContactBody.trim T) htrim honeT d
        hmk0 hpb' t htlen
      have hsub : MarkedBlowupSeq.boundaryLocus
          (d.toMarkedData (MaxContactBody.trim T).structMap (MaxContactBody.trim T).ideal
            (MaxContactBody.trim T).mult (MaxContactBody.trim T).boundary hmk0).toMarkedSeq t ⊆
          MarkedBlowupSeq.boundaryLocus
            (d.toMarkedData T.structMap T.ideal T.mult T.boundary hm').toMarkedSeq t := by
        simp only [boundaryLocus_eq, MarkedBlowupData.toMarkedSeq_boundary,
          BlowupData.toMarkedData_boundary]
        intro x hx
        obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
        exact Set.mem_iUnion₂.2 ⟨D, bdry_trim_mem T d t D hD, hxD⟩
      have hfin := orderCert_mono_memory hsub hcert
      rw [heq]
      exact orderCert_congr_mult (MaxContactBody.trim_mult T) hfin
  · exact OrderCert.of_two_le _ _ _ _ _ _ hm2

end

end MaxContactFunctor

end Hironaka
