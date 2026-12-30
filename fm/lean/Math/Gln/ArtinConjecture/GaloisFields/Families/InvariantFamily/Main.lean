import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.IntegralityCongruence
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.InvariantCuspForm
import Gln.ArtinConjecture.GaloisFields.Parts.Part12
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.ComponentThroughPoint
set_option autoImplicit false
open Filter Topology NumberField
open scoped Classical
noncomputable section
open ArtinGalois.Fam ArtinGaloisProofs.f2_22
open DworkFamily.St (Ql Qb Zb Gal)

set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.nonAbelianPointTheoremReduction_holds : ArtinGalois.Fam.NonAbelianPointTheoremReduction := by
  unfold ArtinGalois.Fam.NonAbelianPointTheoremReduction
  intro h61 h64 h72 hL B D c H C hC _ hGal χ0 φ0 hA0 hS0 _ Z hF
  obtain ⟨hloc, hinj, hfin, hact, x0, ⟨hO0, hint0⟩, ⟨J, -, ⟨a0, ha0J, ha0⟩, hJgood, -⟩, hdense, -, hd⟩ := hF
  haveI := hloc
  haveI := hfin
  let κ : Type := {p : Arith D × (Z.A →+* Ql B.p) // Z.Cls C p.1 p.2}
  have hgen : C.OccursInDegree D.β ((algebraMap Z.A (FractionRing Z.A)).comp Z.π) := by
    refine ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C h61 hC D.β _ (κ := κ) (fun _ => Ql B.p) (fun q => q.1.2.comp Z.π)
      (fun q => q.2.1.2.1.1.2.1) fun t ht => ?_
    have : Z.π t ∈ sInf {P : Ideal Z.A | ∃ (χ : Arith D) (x : Z.A →+* Ql B.p), Z.Cls C χ x ∧ P = RingHom.ker x} :=
      Ideal.mem_sInf.2 fun {P} hP => by
        obtain ⟨χ, x, hx, rfl⟩ := hP
        exact ht ⟨(χ, x), hx⟩
    rw [hdense, Ideal.mem_bot] at this
    rw [RingHom.comp_apply, this, map_zero]
  refine ⟨fun χ x hμ hδ hS hNA => ?_, ?_⟩
  · have hocc : C.OccursInDegree D.β (x.comp Z.π) :=
      ArtinGaloisProofs.F8F_rec.occ_of_mem_closure C h61 hC D.β _ (κ := Unit) (fun _ => FractionRing Z.A) (fun _ => _) (fun _ => hgen)
        fun t ht => by
          have := ht ()
          rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective Z.A (FractionRing Z.A))] at this
          rw [RingHom.comp_apply, this, map_zero]
    have hint : ∀ a, ‖x a‖ ≤ 1 := fun a =>
      int_le x (fun r => evSr_le χ hμ hS r) (Algebra.IsIntegral.isIntegral (R := WeightDiamondIwasawaAlgebra D c) a)
    have hover : LiesOverCharacter χ (x.comp Z.π) := ⟨_, hS, fun s z hz => congrArg x (Z.compat s z hz)⟩
    obtain ⟨e0, he0⟩ := exists_evS hδ hS 0
    obtain ⟨hp1, -, hp3⟩ := h72 B D c H C hC χ _ hδ hμ hover hocc
    obtain ⟨φ, f, hform, hsph, hf, E0, hE, he⟩ :=
      exists_form C hC hL Z x χ hδ hμ hint hNA e0 he0 D.β (hp1 e0 he0 D.β hocc)
    have hsys := sysY_eq_esymm_satake hform hsph hf (x.comp Z.π) hE he
    have hSysF : IsEigensystemOfCuspForm φ (eigensystemAtPoint (x.comp Z.π)) := hsys.mono fun w ⟨_, a, ha, hj⟩ =>
      ⟨a, satR_of_sat hform.1 hsph ha, hj⟩
    obtain ⟨-, hlim, -, -, hgood⟩ := hp3 φ hform.1 hsph hSysF
    have hinv : IsInv φ := isInv_form Z hact x hform.1 hsph hE χ hf he
    have hna : NonAb B φ := ⟨Z.sys x, hsys.mono fun w ⟨hw, a, ha, hj⟩ =>
      ⟨a, ha, sys_eq_hp Z x hw a ha.1 hj⟩, hNA⟩
    obtain ⟨f0, hf0, he0'⟩ := exists_f0 Z hA0.2.2.2.1 x0 hO0.2
    have hc : ∀ a, ‖x a - x0 a‖ < 1 := congr_points ((algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A).comp (algebraMap c.O (WeightDiamondIwasawaAlgebra D c)))
      (fun o : c.O => (o : Ql B.p)) x x0 hint (fun o => hS.1 o)
      (fun o => ((congrArg x0 (Z.compat _ _ (isLimS_const o)).symm).trans (limOf_const hO0.2 o) : _))
      (fun a => ⟨⟨x0 a, hint0 a⟩, rfl⟩)
    have hold : IsOld χ φ := isOld_of_congruent C hC Z x x0 hc hμ hA0.2.2.1 hform hsph hA0.2.1 hS0 hf hf0 hE he he0'
    obtain ⟨fs, hfs⟩ := exists_fs hδ hS hf
    have hLim : LimOf χ (x.comp Z.π) fun _ => φ :=
      ⟨fs, hold.2.mono fun n hn => ⟨hn, hfs n⟩, hlim fs (Eventually.of_forall hfs)⟩
    have hG : C.Good (x.comp Z.π) := hgood hGal hinv hold hna
    have hev := hd χ x (fun _ => φ) ⟨hG, hμ, hS⟩ ⟨hLim, Eventually.of_forall fun _ => ⟨hsph, hinv⟩⟩
    obtain ⟨n, -, -, htor⟩ := hev.exists
    refine ⟨hG, ⟨φ, ⟨hinv, hold, hμ, hδ, hna, htor⟩, hsph, hold, hLim⟩, fun Z' hZ' ⟨x', hx'⟩ => ?_⟩
    exact comp_unique C hC h64 Z Z' hinj hgen hZ' x x' hx' hG
  · have hne : Ideal.span {a0} ≠ (⊥ : Ideal Z.A) := fun h =>
      ha0 (by rw [Ideal.span_singleton_eq_bot.1 h, map_zero])
    have : Nontrivial (WeightDiamondIwasawaAlgebra D c) := (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A).domain_nontrivial
    have hne' : (Ideal.span {a0}).comap (algebraMap (WeightDiamondIwasawaAlgebra D c) Z.A) ≠ ⊥ := fun h =>
      hne (Ideal.eq_bot_of_comap_eq_bot h)
    obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
    refine ⟨r, hr0, fun L _ y hy => (hJgood L y).2 ⟨a0, ha0J, fun h => hy ?_⟩⟩
    obtain ⟨d, hd'⟩ := Ideal.mem_span_singleton'.1 (Ideal.mem_comap.1 hr)
    rw [← hd', map_mul, h, mul_zero]
