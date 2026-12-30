import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.DecompositionGroup
import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallineLiftingRing.Quotients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineLiftingRing
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

theorem pts_iff {C : Const p} {w : ℕ} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] {k : DworkFamily.St.Fld} {P : Ideal DworkFamily.St.Zb}
    {j : DworkFamily.St.Qb →+* PadicAlgCl p} {h : LocalLiftingRing.HodgeTateWeightFamily p} (hp : Presents 𝒦 k P j)
    (hd : ∀ σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p), AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ →
      (PadicHodge.D.S k k P h σ ↔ IsCrys 𝒦 (hodge C w) (DworkFamily.St.pullbackToLocalGalois j (AutomorphyLiftingStatement.gen σ))))
    {E : PField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : AutomorphyLiftingStatement.Rep C.N R.R} {I : Ideal R.R} (hc : ArtinGalois.Loc.CrysRing E k P h R ρ I)
    (x : R.R →+* PadicAlgCl p) (hx : ∀ o : LocalLiftingRing.OE E, x (algebraMap (LocalLiftingRing.OE E) R.R o) = o) :
    I ≤ RingHom.ker x ↔ IsCrys 𝒦 (hodge C w)
      (toL (fun s : 𝒦.fixingSubgroup => ((ρ (DworkFamily.St.res j s.1) : Matrix (Fin C.N) (Fin C.N) R.R).map x : Mat (2 * C.b) (PadicAlgCl p)))) := by
  haveI := hc.fd
  have hJ : RingHom.ker x ≠ ⊤ := fun e => by
    have h1 : (1 : R.R) ∈ RingHom.ker x := e ▸ Submodule.mem_top
    simp [RingHom.mem_ker] at h1
  haveI : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
  letI := qAlg R (RingHom.ker x)
  haveI := quotient_isCNL R (RingHom.ker x) hJ
  haveI := q_loc R (RingHom.ker x) hJ
  haveI := q_fin R (RingHom.ker x) hJ
  haveI := q_mk_loc R (RingHom.ker x) hJ
  haveI : IsDomain (R.R ⧸ RingHom.ker x) := Ideal.Quotient.isDomain _
  haveI : CharZero (R.R ⧸ RingHom.ker x) := RingHom.charZero (RingHom.kerLift x)
  let D : Dom E := Dom.mk (R.R ⧸ RingHom.ker x)
  let fA : D.R →ₐ[IntegerSubring₂ E] PadicAlgCl p :=
    { toRingHom := RingHom.kerLift x
      commutes' := fun a => by
        show RingHom.kerLift x (Ideal.Quotient.mk _ (algebraMap (LocalLiftingRing.OE E) R.R (integersRingEquiv₂ E a))) = _
        rw [RingHom.kerLift_mk, hx]; rfl }
  let b := D.ptOf fA
  have hb : ∀ r, b.f (Ideal.Quotient.mk (RingHom.ker x) r) = x r := fun r => RingHom.kerLift_mk x r
  have hle : ∀ r, ‖x r‖ ≤ 1 := fun r => hb r ▸ b.le _
  let xO : R.R →+* AutomorphyLiftingStatement.Ol p := x.codRestrict (AutomorphyLiftingStatement.Ol p) fun r => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (hle r)
  let σ : AutomorphyLiftingStatement.Rep C.N (AutomorphyLiftingStatement.Ol p) := LocalLiftingRing.push xO ρ
  have hgen : ∀ g, AutomorphyLiftingStatement.gen σ g = LocalLiftingRing.push x ρ g := fun g => Units.ext (Matrix.ext fun i l => rfl)
  have hpt : LocalLiftingRing.IsPt (AutomorphyLiftingStatement.loc k P) ρ x σ := fun g _ => (hgen g).symm
  have hrep : AutomorphyLiftingStatement.IsRep (AutomorphyLiftingStatement.loc k P) σ := by
    refine ⟨fun a ha c hc' => ?_, ?_⟩
    · show LocalLiftingRing.push xO ρ (a * c) = LocalLiftingRing.push xO ρ a * LocalLiftingRing.push xO ρ c
      simp only [LocalLiftingRing.push, hc.univ.1.hom a ha c hc', map_mul]
    · have hl := isLift_res (n := 2 * C.b) (𝒦 := 𝒦) hp hc.univ.1 (S := D.R) (Ideal.Quotient.mk (RingHom.ker x))
      have hq := (IsLift.pt (B := D) hl b).cont
      refine contOn_res hp hq fun s => ?_
      rw [hgen]
      ext i l
      show x _ = b.f (Ideal.Quotient.mk (RingHom.ker x) _)
      rw [hb]
  let x' : R.R →ₐ[LocalLiftingRing.OE E] AutomorphyLiftingStatement.Ql p := { toRingHom := x, commutes' := hx }
  have key := hc.quot.pts x' σ hpt
  change I ≤ RingHom.ker x ↔ PadicHodge.D.S k k P h σ at key
  rw [key, hd σ hrep]
  refine isCrys_congr fun g hg => ?_
  show AutomorphyLiftingStatement.gen σ (DworkFamily.St.res j g) = _
  rw [hgen]
  have hu : IsUnit (((ρ (DworkFamily.St.res j g) : Matrix (Fin C.N) (Fin C.N) R.R).map x : Mat (2 * C.b) (PadicAlgCl p))).det := by
    have h0 := (Matrix.isUnits_det_units (ρ (DworkFamily.St.res j g))).map x
    rw [RingHom.map_det] at h0
    exact h0
  unfold toL
  rw [dif_pos hg, dif_pos hu]
  ext i l
  rfl

end ArtinAllFieldsProofs.CrystallineLiftingRing
