import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ConjugateSelfDualDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.WeightDivisibility
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.AlgebraicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ResidueField
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.HeckeCharacterUnits
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.SmoothRestriction
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.FiniteOrderCharacter
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.RankOneCrystalline
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.UnramifiedDeterminant
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.CrystallineCharacter₂
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount ArtinAllFieldsProofs.DeterminantTwistingCharacter ArtinAllFieldsProofs.DeterminantTwistingCharacter.Char1
open ArtinAllFieldsProofs.DeterminantTwistingCharacter.FiniteOrderTwistCharacter (FiniteOrderCharacterData ψ)
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}
  {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {r : DworkFamily.St.Rep p C.N} {D : AlgebraicHeckeCharacterData.Data C k r w} (T : FiniteOrderCharacterData D)

def H (C : Const p) (k : DworkFamily.St.Fld) (h : GQ) : Subgroup (PadicHodge.Γ p) :=
  (DworkFamily.St.Gal k).comap (C.B.toZ.locHom h).toMonoidHom

theorem mem_H {h : GQ} {s : PadicHodge.Γ p} : s ∈ H C k h ↔ C.B.toZ.loc h s ∈ DworkFamily.St.Gal k := Iff.rfl

theorem open_H (h : GQ) : IsOpen (H C k h : Set (PadicHodge.Γ p)) :=
  DeterminantWeightDivisibility.open_k.preimage (C.B.toZ.locHom h).continuous

theorem localGaloisGroup_eq (g : 𝔾 p) : localGaloisGroupAt C k g = H C k (toAbsoluteGalois p g) := Subgroup.ext fun _ => DeterminantWeightDivisibility.mem_localGaloisGroup

theorem loc_conj (h : GQ) (s : PadicHodge.Γ p) : C.B.toZ.loc (h * Qb.conj) s = Qb.conj * C.B.toZ.loc h s * Qb.conj := by
  rw [Z.Base.loc_mul_left, inv_eq_of_mul_eq_one_right ConjugateSelfDualDeterminant.conj_sq]

theorem H_conj (h : GQ) : H C k (h * Qb.conj) = H C k h := by
  refine Subgroup.ext fun s => ?_
  rw [mem_H, mem_H, loc_conj]
  refine ⟨fun m => ?_, ConjugateSelfDualDeterminant.conj_mem⟩
  have := ConjugateSelfDualDeterminant.conj_mem (k := k) m
  rwa [← mul_assoc Qb.conj, ← mul_assoc Qb.conj, ConjugateSelfDualDeterminant.conj_sq, one_mul, mul_assoc, ConjugateSelfDualDeterminant.conj_sq, mul_one] at this

theorem loc_mem_inertia_of_deg_zero {h : GQ} {s : PadicHodge.Γ p} (hs : s ∈ H C k h) (hd : PadicHodge.Deg s 0 0) :
    C.B.toZ.loc h s ∈ WeilDeligneTheory.LocalInertiaGroup k (C.B.toZ.inducedPlace h).ideal :=
  ⟨(C.B.toZ.loc_mem_I h s).2 hd, hs⟩

def θu (g : GQ) : (PadicHodge.Qp p)ˣ := Units.map (AutomorphyLiftingStatement.Ol p).subtype.toMonoidHom (T.θ g)

def ψu (g : GQ) : (PadicHodge.Qp p)ˣ := θu T g / Matrix.GeneralLinearGroup.det (r g)

theorem unit_loc (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ) (hu : WeilDeligneTheory.E.F.od u = 0) : (D.η.mul T.φ).loc v u = 1 := by
  rw [FiniteOrderTwistCharacter.loc_mul, T.loc v u (FiniteOrderTwistCharacter.norm_eq_one_of_ord_eq_zero v u hu), mul_inv_cancel]

theorem crys_theta (h : GQ) : PadicHodge.Crys (H C k h) (d1 fun s => θu T (C.B.toZ.loc h s)) := by
  have hl := LocalCoefficients.rChar_at_l T.ch (C.B.toZ.inducedPlace h).ideal (C.B.toZ.inducedPlace h).isMaximal
    (LarsenPink.Ind.mem (C.B.toZ.ind_inducedPlace h))
  have c := (hl.2.2 fun u hu => ?_).2.2 _ (C.B.toZ.ind_inducedPlace h)
  · refine Loc.crys_congr c (open_H h) (fun s hs => ?_) fun s _ => Units.ext (Matrix.ext fun i j => ?_)
    · exact (LarsenPink.mem_localGaloisSubgroup_iff (C.B.toZ.ind_inducedPlace h)).2 (C.B.toZ.loc_eq_res h ▸ hs)
    · obtain rfl := Fin.fin_one_eq_zero i
      obtain rfl := Fin.fin_one_eq_zero j
      rw [PadicHodge.localPullbackRep, LocalCoefficients.Gal.gen_r1, d1_val, ← C.B.toZ.loc_eq_res]
      rfl
  · exact unit_loc T _ u hu

theorem d1_ext {μ ν : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ} {x : PadicHodge.Γ p} (e : μ x = ν x) : d1 μ x = d1 ν x := by
  rw [d1, d1, e]

theorem unitCharacter_val (g : GQ) : (ψu T g : PadicHodge.Qp p) = ψ T g := by
  rw [ψu, Units.val_div_eq_div_val]
  rfl

theorem unitCharacter_mul (hL : Linked C k w ι f r) {a b : GQ} (ha : a ∈ DworkFamily.St.Gal k) (hb : b ∈ DworkFamily.St.Gal k) :
    ψu T (a * b) = ψu T a * ψu T b := Units.ext (by
  rw [Units.val_mul, unitCharacter_val, unitCharacter_val, unitCharacter_val, FiniteOrderTwistCharacter.psi_mul T hL ha hb])

theorem unitCharacter_finite_order (hL : Linked C k w ι f r) : ∃ M : ℕ, 0 < M ∧ ∀ g ∈ DworkFamily.St.Gal k, ψu T g ^ M = 1 := by
  obtain ⟨M, M0, hM⟩ := FiniteOrderTwistCharacter.psi_fin T hL
  exact ⟨M, M0, fun g hg => Units.ext (by rw [Units.val_pow_eq_pow_val, unitCharacter_val, hM g hg, Units.val_one])⟩

theorem continuousOn_unitCharacter (hL : Linked C k w ι f r) : ContinuousOn (fun g => (ψu T g : PadicHodge.Qp p)) (DworkFamily.St.Gal k) :=
  (FiniteOrderTwistCharacter.cont_psi T hL).congr fun g _ => unitCharacter_val T g

theorem psi_mul_conj_eq_one_on_inertia (hL : Linked C k w ι f r) (h : GQ) {s : PadicHodge.Γ p} (hs : s ∈ H C k h) (hd : PadicHodge.Deg s 0 0) :
    ψu T (C.B.toZ.loc h s) * ψu T (Qb.conj * C.B.toZ.loc h s * Qb.conj) = 1 := by
  have c2 := crys_theta T (h * Qb.conj)
  rw [H_conj] at c2
  set ν : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ := fun s => ψu T (C.B.toZ.loc h s) * ψu T (Qb.conj * C.B.toZ.loc h s * Qb.conj)
  have lm : ∀ a b : PadicHodge.Γ p, C.B.toZ.loc h (a * b) = C.B.toZ.loc h a * C.B.toZ.loc h b := map_mul (C.B.toZ.locHom h)
  have cmj : ∀ a b : GQ, Qb.conj * (a * b) * Qb.conj = (Qb.conj * a * Qb.conj) * (Qb.conj * b * Qb.conj) := fun a b => by
    simp only [mul_assoc]
    rw [← mul_assoc Qb.conj Qb.conj, ConjugateSelfDualDeterminant.conj_sq, one_mul]
  have c : PadicHodge.Crys (H C k h) (d1 ν) := by
    refine Loc.crys_congr (crys_mul (crys_theta T h) c2) (open_H h) le_rfl fun x hx => d1_ext ?_
    refine Units.ext ?_
    have e := DeterminantWeightDivisibility.del_mul_del_conj_eq_one hL (g := C.B.toZ.loc h x) hx
    simp only [ν, Pi.mul_apply, Units.val_mul, unitCharacter_val, loc_conj, ψ]
    rw [div_mul_div_comm, e, div_one]
    rfl
  have nm : ∀ a ∈ H C k h, ∀ b ∈ H C k h, ν (a * b) = ν a * ν b := fun a ha b hb => by
    simp only [ν, lm, cmj]
    rw [unitCharacter_mul T hL (mem_H.1 ha) (mem_H.1 hb), unitCharacter_mul T hL (ConjugateSelfDualDeterminant.conj_mem (mem_H.1 ha)) (ConjugateSelfDualDeterminant.conj_mem (mem_H.1 hb)),
      mul_mul_mul_comm]
  obtain ⟨M, M0, hM⟩ := unitCharacter_finite_order T hL
  have nc : ContinuousOn (fun s => (ν s : PadicHodge.Qp p)) (H C k h) := by
    have cl : Continuous fun s => C.B.toZ.loc h s := (C.B.toZ.locHom h).continuous
    simp only [ν, Units.val_mul]
    exact ((continuousOn_unitCharacter T hL).comp cl.continuousOn fun _ => id).mul ((continuousOn_unitCharacter T hL).comp
      (((continuous_const.mul cl).mul continuous_const).continuousOn) fun x hx => ConjugateSelfDualDeterminant.conj_mem (mem_H.1 hx))
  have o := Loc.ker_open (open_H h) ν nm nc M0 fun a ha => by
    simp only [ν, mul_pow, hM _ (mem_H.1 ha), hM _ (ConjugateSelfDualDeterminant.conj_mem (mem_H.1 ha)), mul_one]
  exact crys_unr c o (Loc.ker_le ν nm) (fun _ q => q.2) hs hd

theorem psi_seven (hL : Linked C k w ι f r) {g : 𝔾 p} (hg : g ∈ C.B.LimitFieldOfE) (hs : C.sgn g ≠ 1) {s : PadicHodge.Γ p}
    (hm : s ∈ localGaloisGroupAt C k g) (hd : PadicHodge.Deg s 0 0) : ψu T (C.B.toZ.loc (toAbsoluteGalois p g) s) = 1 := by
  obtain ⟨hc, -⟩ := hL.ord g hg hs
  rw [localGaloisGroup_eq] at hc hm
  have c : PadicHodge.Crys (H C k (toAbsoluteGalois p g)) (d1 fun s => ψu T (C.B.toZ.loc (toAbsoluteGalois p g) s)) :=
    Loc.crys_congr (crys_mul (crys_theta T (toAbsoluteGalois p g)) (crys_inv (crys_det hc))) (open_H _) le_rfl fun x _ => d1_ext (by
      simp only [Pi.mul_apply, Pi.inv_apply, ψu, div_eq_mul_inv, dt, at', DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc])
  obtain ⟨M, M0, hM⟩ := unitCharacter_finite_order T hL
  have nm : ∀ a ∈ H C k (toAbsoluteGalois p g), ∀ b ∈ H C k (toAbsoluteGalois p g), (fun s => ψu T (C.B.toZ.loc (toAbsoluteGalois p g) s)) (a * b) =
      (fun s => ψu T (C.B.toZ.loc (toAbsoluteGalois p g) s)) a * (fun s => ψu T (C.B.toZ.loc (toAbsoluteGalois p g) s)) b := fun a ha b hb => by
    have lm : C.B.toZ.loc (toAbsoluteGalois p g) (a * b) = C.B.toZ.loc (toAbsoluteGalois p g) a * C.B.toZ.loc (toAbsoluteGalois p g) b :=
      map_mul (C.B.toZ.locHom (toAbsoluteGalois p g)) a b
    simp only [lm]
    exact unitCharacter_mul T hL (mem_H.1 ha) (mem_H.1 hb)
  have o := Loc.ker_open (open_H _) (fun s => ψu T (C.B.toZ.loc (toAbsoluteGalois p g) s)) nm
    ((continuousOn_unitCharacter T hL).comp (C.B.toZ.locHom (toAbsoluteGalois p g)).continuous.continuousOn fun _ => id) M0 fun a ha => hM _ ha
  exact crys_unr c o (Loc.ker_le _ nm) (fun _ q => q.2) hm hd

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.CrystallineCharacter₂
