import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.Construction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FieldConditions

set_option autoImplicit false

open scoped Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IntermediateField

namespace ArtinGaloisProofs.B3setup

variable {p : ℕ} [Fact p.Prime]

theorem crys_push {E : LocalLiftingRing.Cf p} {D B : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} (f : D.R →ₐ[LocalLiftingRing.OE E] B.R) {k : Fld} {P : Ideal Zb}
    {n : ℕ} {ρ : AutomorphyLiftingStatement.Rep n D.R} (h : IsCrystallineArtinianQuotients E D.R k P ρ) :
    IsCrystallineArtinianQuotients E B.R k P (LocalLiftingRing.push (f : D.R →+* B.R) ρ) := by
  intro A _ _ _ g hg
  exact h A (g.comp (f : D.R →+* B.R)) fun o => by
    show g (f (algebraMap _ _ o)) = _
    rw [AlgHom.commutes]; exact hg o

end ArtinGaloisProofs.B3setup

open ArtinGaloisProofs.B3setup in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.AutomorphyLiftingGlobalData.n_setup_holds : ArtinGalois.AutomorphyLiftingGlobalData.N_setup := by
  intro hC hPF hPre h43 h54 h55 h61 h62 p _ d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨-, -, -, -, -, h9⟩ := hC.2.2.2.2 p d1 d2 d3 d4 d5 d6 d7 d8
  obtain ⟨d9₀, E, r₀, r₁, V, hL, hok₀, hpl, hVP, hu0, hu1, hloc⟩ := hPre p d1 d2 d3 d4 d5 d6 d7 d8
  set δ := ArtinGalois.Data.sq (-(d2.q1 : ℚ)) with hδ
  set s := ArtinGalois.Data.sq (d2.l1 : ℚ) with hs
  have fd := hL.fd
  have h7 := d3.ge7
  have := fd_F d9₀
  have := fd_k d2
  have := fd_k' d2
  have := finiteDimensional_Mt₃ d6
  have := ArtinGaloisProofs.InducedHodgeTateWeightStep.finiteDimensional_extensionField d7
  have : FiniteDimensional ℚ d1.L := d1.fdL
  obtain ⟨r, hlr, hur, hpr⟩ := pair fd hL.l0 hL.l1 hu0 hu1
  have hkeq : kF δ d9₀.F = d2.k ⊔ d9₀.F := kF_eq_sup d9₀
  have hkle : Gal (kF δ d9₀.F) ≤ Gal d9₀.F := fun g hg => ArtinGaloisProofs.EvenDegree.mem_gal_of_le_of_mem_gal le_sup_left hg
  have hs0 : SpansE (Gal (kF δ d9₀.F)) (LocalLiftingRing.push (p0 E) r) := by
    have h := hL.s0
    rw [← hkeq] at h
    unfold SpansE at h ⊢
    rw [projs_congr (fun g hg => (hpr g (hkle hg)).1)]
    exact h
  have hs1 : SpansE (Gal (kF δ d9₀.F)) (LocalLiftingRing.push (p1 E) r) := by
    have h := hL.s1
    rw [← hkeq] at h
    unfold SpansE at h ⊢
    rw [projs_congr (fun g hg => (hpr g (hkle hg)).2)]
    exact h
  obtain ⟨ν, -, hev, hsp⟩ := h43 p δ s d9₀.F E r h7 hok₀ fd hlr hs0 hs1
  have fdk : FiniteDimensional ℚ (kF δ d9₀.F : Fld) := by rw [hkeq]; infer_instance
  obtain ⟨D, x₀, x₁, ρl, hfam₀⟩ := h54 p p E (kF δ d9₀.F) V r₀ r₁ fd
    fun P hP => ⟨⟨fdk, (hpl.max P hP).1, (hpl.max P hP).2⟩, (hloc P hP).1, (hloc P hP).2⟩
  have hfam : Fam (kF δ d9₀.F) V (LocalLiftingRing.push (p0 E) r) (LocalLiftingRing.push (p1 E) r) D x₀ x₁ ρl :=
    ⟨hfam₀.dom, hfam₀.onto, hfam₀.hom, hfam₀.crys,
      fun P hP g hg => (hfam₀.at0 P hP g hg).trans (hpr g (hkle (Subgroup.mem_inf.1 hg).2)).1.symm,
      fun P hP g hg => (hfam₀.at1 P hP g hg).trans (hpr g (hkle (Subgroup.mem_inf.1 hg).2)).2.symm⟩
  obtain ⟨B, f, y₀, y₁, hdom, hy0, hy1, j₀, hj₀⟩ := h55 p E D x₀ x₁ fd hfam.dom
  set j := j₀ * (2 * ν + 1 + 2 * ν) + 1 with hj
  have hFs : FiniteDimensional ℚ (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9₀.F : Fld) := inferInstance
  have hk'Fs : compositumField δ s d9₀.F ≤ d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9₀.F :=
    k'F_le.trans (sup_le_sup_right ((le_sup_right.trans le_sup_left).trans le_sup_left) _)
  obtain ⟨m, t, r', ht, hok, hl', ha0, ha1, hu', hs', hfull⟩ := h61 p δ s d5.T d5.T'
    (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk ⊔ d9₀.F) d9₀.F V E r D x₀ x₁ ρl j h7 d5.pT
    (fun l hl => d5.prime l (Finset.mem_union_left _ hl)) hFs hk'Fs hok₀ fd hpl hlr hur hfam (by omega)
  obtain ⟨u, hu, hue⟩ := tower_concat d9₀.tower ht
  let d9 : I9 d8 := ⟨d9₀.m + m, u, hu, hue.symm ▸ (h9 d9₀).1.2.2 m t ht⟩
  refine ⟨d9, fun d10 => ?_⟩
  have hF : d9.F = t m := hue
  have hle : d9₀.F ≤ t m := (ArtinGaloisProofs.EvenDegree.tower_props ht (fd_F d9₀) m le_rfl).1
  have hW : AuxiliaryFieldConditions₂ p δ s (t m) (d1.L ⊔ d2.k ⊔ d10.Ω) := hF ▸ weightsAdmissible h7 d9 (h9 d9).1 d10
  obtain ⟨rB, hlB, huB, hsB, hmod, hb0, hb1⟩ := build hPF h62 h7 fd (fd_F d9₀) ht hok hlr hev hsp hfam f hy0 hy1
    hj₀ hj rfl rfl hl' ha0 ha1 hu' hs' hfull hW
  have hiso : Gal (d2.k ⊔ d9.F) ≤ Gal (d2.k ⊔ d9₀.F) := fun g hg => ArtinGaloisProofs.EvenDegree.mem_gal_of_le_of_mem_gal (sup_le_sup_left (hle.trans hF.ge) _) hg
  have hkm : Gal (t m) ≤ Gal d9₀.F := fun g hg => ArtinGaloisProofs.EvenDegree.mem_gal_of_le_of_mem_gal hle hg
  have hat : ∀ (y : B.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) (q q' : AutomorphyLiftingStatement.Rep p (LocalLiftingRing.OE E)), (∀ g ∈ Gal d9₀.F, q g = q' g) →
      AtPt (Gal (t m)) _ rB (y : B.R →+* LocalLiftingRing.OE E) q → AtPt (Gal (t m)) _ rB (y : B.R →+* LocalLiftingRing.OE E) q' :=
    fun y q q' he h g hg a b c hc => by rw [← he g (hkm hg)]; exact h g hg a b c hc
  have hlocB : ∀ P ∈ V, AutomorphyLiftingStatement.IsHom (AutomorphyLiftingStatement.loc (kF δ d9₀.F) P) (LocalLiftingRing.push (f : D.R →+* B.R) (ρl P)) ∧
      LocalLiftingRing.Cont (AutomorphyLiftingStatement.loc (kF δ d9₀.F) P) (Ring.jacobson B.R) (LocalLiftingRing.push (f : D.R →+* B.R) (ρl P)) := by
    intro P hP
    obtain ⟨hh, hc⟩ := hfam.hom P hP
    refine ⟨fun a ha b hb => ?_, fun N => ?_⟩
    · show Matrix.GeneralLinearGroup.map _ _ = Matrix.GeneralLinearGroup.map _ _ * Matrix.GeneralLinearGroup.map _ _
      rw [hh a ha b hb, map_mul]
    · obtain ⟨U, hU, hUg⟩ := hc N
      refine ⟨U, hU, fun g hg hgH i i' => ?_⟩
      have h2 := Ideal.mem_map_of_mem (f : D.R →+* B.R) (hUg g hg hgH i i')
      rw [Ideal.map_pow] at h2
      have h3 : (Ring.jacobson D.R).map (f : D.R →+* B.R) ≤ Ring.jacobson B.R :=
        Ideal.map_le_iff_le_comap.2 fun d hd => f_local fd hy0 d hd
      have h4 := Ideal.pow_right_mono h3 N h2
      simpa [LocalLiftingRing.push, Matrix.one_apply, apply_ite (f : D.R →+* B.R)] using h4
  refine ⟨⟨E, δ, s, d9₀.F, t m, d1.L ⊔ d2.k ⊔ d10.Ω, V, B, RingHom.ker y₀ ⊓ RingHom.ker y₁,
    fun P => LocalLiftingRing.push (f : D.R →+* B.R) (ρl P), ν, rB, fd, fd_F d9₀, hle, hpl, hlocB, hlB, huB, hsB, hmod⟩,
    y₀, y₁, r₀, r₁, ?_⟩
  refine ⟨rfl, rfl, hF.symm, rfl, hVP, ⟨hdom, rfl, fun a b hab => ?_,
      hat y₀ _ _ (fun g hg => (hpr g hg).1) hb0, hat y₁ _ _ (fun g hg => (hpr g hg).2) hb1⟩,
    ArtinGaloisProofs.LiftingTowerInduction.lift_res hL.l0 hle, ArtinGaloisProofs.LiftingTowerInduction.lift_res hL.l1 hle, ?_, ?_,
    fun P hP => crys_push f (hfam.crys P hP)⟩
  · obtain ⟨d, h0, h1⟩ := hfam.onto a b hab
    exact ⟨f d, (AlgHom.congr_fun hy0 d).trans h0, (AlgHom.congr_fun hy1 d).trans h1⟩
  · obtain ⟨X, hX⟩ := hL.i0
    exact ⟨X, fun g hg => hX g (hiso hg)⟩
  · obtain ⟨h, X, hX⟩ := hL.i1
    exact ⟨h, X, fun g hg => hX g (hiso hg)⟩
