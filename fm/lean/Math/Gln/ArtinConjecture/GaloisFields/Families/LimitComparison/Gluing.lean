import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LimitIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.InvertibleOperators
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RationalComparisonGluing
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem map_range {S L : Type} [CommRing S] [CommRing L] (h : S →+* L) {a b : Type} (M : Matrix a b S) :
    (M.map h.rangeRestrict).map h.range.subtype = M.map h := by
  ext; rfl

variable {B : Base}

theorem Rn_finite (D : Datum B) (n : ℕ) : (D.AuxiliaryPlaceSet₂ n).Finite := by
  unfold Datum.AuxiliaryPlaceSet₂
  split
  · exact Set.finite_empty
  · exact Set.finite_range _

theorem finite_P (D : Datum B) : Finite {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} :=
  (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub)).to_subtype

theorem finite_R (D : Datum B) (n : ℕ) : Finite {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w} :=
  (ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (Rn_finite D n)).to_subtype

theorem finite_iota (D : Datum B) (n : ℕ) : Finite (InvertibleOperatorIndex D n) := by
  have := finite_P D
  have := finite_R D n
  infer_instance

theorem finite_kap (D : Datum B) (n : ℕ) : Finite (NilpotentOperatorIndex D n) := by
  have := finite_R D n
  infer_instance

section p3
variable {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}
  {πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K}

theorem p3_eq (o : LevelOperatorChoice W0 f cc πU) (i : ℕ) :
    P3 o i = (⨅ j, unitPart (B := B) (Uop o i j)) ⊓ ⨅ k, nilPart (B := B) (Nop o i k) := by
  unfold P3
  simp only [iInf_sum, iInf_prod]
  rfl

theorem p3_of_conj {V : Type} [AddCommGroup V] [Module (Ql B.p) V] (o : LevelOperatorChoice W0 f cc πU) (i : ℕ)
    (e : V ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i) (uV : InvertibleOperatorIndex D n → Module.End (Ql B.p) V) (nV : NilpotentOperatorIndex D n → Module.End (Ql B.p) V)
    (hu : ∀ j z, e (uV j z) = Uop o i j (e z)) (hn : ∀ k z, e (nV k z) = Nop o i k (e z)) :
    ((⨅ j, unitPart (B := B) (uV j)) ⊓ ⨅ k, nilPart (B := B) (nV k)).map e.toLinearMap = P3 o i := by
  rw [p3_eq, ArtinGaloisProofs.FiniteModelConjugation.map_inf_equiv, ArtinGaloisProofs.FiniteModelConjugation.map_iInf_equiv, ArtinGaloisProofs.FiniteModelConjugation.map_iInf_equiv]
  congr 1
  · exact iInf_congr fun j => ArtinGaloisProofs.FiniteModelConjugation.unitPart_map e _ _ (hu j)
  · exact iInf_congr fun k => ArtinGaloisProofs.FiniteModelConjugation.nilPart_map e _ _ (hn k)
end p3

set_option maxHeartbeats 800000 in
theorem glue : ImageRingIsIntegral → PreimageIdealsOpen → FinModelO → LimIsoF → FibreComparisonOfOperators := by
  intro hAI hO hM hLI
  unfold FibreComparisonOfOperators
  intro hOps hGal hF51 hOF B D c W0 C hN hS hSp n χ f φ h1 h2 h3 h4 h5 h6
  obtain ⟨hA1, hAu, I, hI, hfin, hcomp⟩ := hAI B D c n χ f φ h1 h2 h3 h4 h5 h6
  have hop := hO B D c n χ f φ h1 h2 h3 h4 h5 h6 hA1 I hI
  obtain ⟨πU, hπ, c0, hc0⟩ := hM hOps hGal hF51 hOF B D c W0 C hN hS hSp n χ f φ h1 h2 h3 h4 h5 h6 hA1 hAu I hI
    hfin hcomp hop
  refine ⟨πU, hπ, c0, fun cc hcc o i _ => ?_⟩
  obtain ⟨rkZ, dZ, uZ, nZ, tZ, huZ, hnZ, htZ, hdd, ⟨m0, hm0⟩, hcomm, hfl, e, he⟩ := hc0 cc hcc o
  have := finite_iota D n
  have := finite_kap D n
  have htY : ∀ t : PlaceOutsideLevel D n × Fin D.N, IsCM (fun i => (C.d n i).map (chS f).rangeRestrict)
      (fun i => (C.d n i).map (chS f).rangeRestrict)
      (fun i => (C.opT n (T D c n t.1 (t.2.val + 1)) i).map (chS f).rangeRestrict) := fun t =>
    IsCM.map (d := C.d n) (d' := C.d n) (F := C.opT n (T D c n t.1 (t.2.val + 1)))
      (C.opT_isChain n _) (chS f).rangeRestrict
  have hddY : ∀ i, (C.d n (i + 1)).map (chS f).rangeRestrict * (C.d n i).map (chS f).rangeRestrict = 0 := by
    intro i; rw [← Matrix.map_mul, C.dd n i, Matrix.map_zero _ (map_zero _)]
  obtain ⟨mb, hmb⟩ := C.bnd
  have hbd : ∃ m0, ∀ i, m0 < i → C.rk n i = 0 ∧ rkZ i = 0 :=
    ⟨max mb m0, fun i hi => ⟨hmb n i (lt_of_le_of_lt (le_max_left _ _) hi),
      hm0 i (lt_of_le_of_lt (le_max_right _ _) hi)⟩⟩
  obtain ⟨g', hg1, hg2, hg3⟩ := hLI B (chS f).range I (C.rk n) rkZ (fun i => (C.d n i).map (chS f).rangeRestrict) dZ
    (InvertibleOperatorIndex D n) (NilpotentOperatorIndex D n) (PlaceOutsideLevel D n × Fin D.N) uZ nZ
    (fun t i => (C.opT n (T D c n t.1 (t.2.val + 1)) i).map (chS f).rangeRestrict) tZ
    huZ hnZ htY htZ hddY hdd hbd hA1 hAu hI hfin hcomp hcomm hfl i
  obtain ⟨hu, hn, hT⟩ := he i
  have hcy : baseChangeCycles C n (chS f) i = Cy (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i := by
    simp only [baseChangeCycles, Cy, map_range]
  have hbdy : baseChangedBoundaries C n (chS f) i =
      Bd (fun i => ((C.d n i).map (chS f).rangeRestrict).map (chS f).range.subtype) i := by
    cases i with
    | zero => rfl
    | succ i => simp only [baseChangedBoundaries, Bd, map_range]
  refine ⟨(e i).toLinearMap ∘ₗ g', ?_, ?_, ?_⟩
  · intro x hx
    rw [hcy] at hx
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, hg1 x hx, hbdy]
  · rw [Submodule.map_comp, hcy, hg2, p3_of_conj o i (e i) _ _ hu hn]
  · intro w j x hx
    rw [hcy] at hx
    have h3 := hg3 (w, j) x hx
    simp only [map_range] at h3
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h3, hT w j]

end ArtinGaloisProofs.RationalComparisonGluing

theorem ArtinGalois.Fam.fibreComparisonOfFiniteModel_holds : ArtinGalois.Fam.FibreComparisonOfFiniteModel := by
  unfold ArtinGalois.Fam.FibreComparisonOfFiniteModel
  exact ArtinGaloisProofs.RationalComparisonGluing.glue
