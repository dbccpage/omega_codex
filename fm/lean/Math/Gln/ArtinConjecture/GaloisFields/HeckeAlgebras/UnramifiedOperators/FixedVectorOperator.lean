import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.LocalOperators.SupportAtOnePlace
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalHeckeFixedVectors
open ArtinGalois.Fam ArtinGaloisProofs.LocalHeckeFunction
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D}

def LR (w : RamanujanSelberg.Pl D.K) (h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O)
    (R : Finset (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  (∀ x ∈ R, h0 x ≠ 0) ∧ ∀ y, h0 y ≠ 0 → ∃! x, x ∈ R ∧ x⁻¹ * y ∈ Ucg (D := D) w

theorem fix_mem {w : RamanujanSelberg.Pl D.K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (v : σ.V) :
    v ∈ FixedVectorsOfSet σ (Ucg (D := D) w) ↔ ∀ k ∈ Ucg (D := D) w, σ.π k v = v := by
  simp [FixedVectorsOfSet, sub_eq_zero]

theorem pi_mul {w : RamanujanSelberg.Pl D.K} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) (g g' : GL (Fin D.N) (w.adicCompletion D.K)) (v : σ.V) :
    σ.π (g * g') v = σ.π g (σ.π g' v) := by
  rw [map_mul]; rfl

theorem sum_eq {w : RamanujanSelberg.Pl D.K} {h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O} (hH : IsLocalHeckeFunction D c w h0)
    {R R' : Finset (GL (Fin D.N) (w.adicCompletion D.K))} (hR : LR w h0 R) (hR' : LR w h0 R')
    (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) {v : σ.V} (hv : v ∈ FixedVectorsOfSet σ (Ucg (D := D) w))
    {k : GL (Fin D.N) (w.adicCompletion D.K)} (hk : k ∈ Ucg (D := D) w) :
    ∑ x ∈ R, B.iC ((h0 x : c.O) : Ql B.p) • σ.π (k * x) v =
      ∑ x ∈ R', B.iC ((h0 x : c.O) : Ql B.p) • σ.π x v := by
  have hv' := (fix_mem σ v).1 hv
  have hl : ∀ g, h0 (k * g) = h0 g := fun g => by
    simpa using hH.1 g k 1 hk ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup
  have hne : ∀ x ∈ R, h0 (k * x) ≠ 0 := fun x hx => by rw [hl]; exact hR.1 x hx
  let i : ∀ x ∈ R, GL (Fin D.N) (w.adicCompletion D.K) := fun x hx => (hR'.2 _ (hne x hx)).exists.choose
  have hi : ∀ x hx, i x hx ∈ R' ∧ (i x hx)⁻¹ * (k * x) ∈ Ucg (D := D) w := fun x hx =>
    (hR'.2 _ (hne x hx)).exists.choose_spec
  refine Finset.sum_bij i (fun x hx => (hi x hx).1) (fun x1 h1 x2 h2 he => ?_) (fun b hb => ?_) (fun x hx => ?_)
  · have e1 := (hi x1 h1).2
    have e2 := (hi x2 h2).2
    rw [he] at e1
    have hm : x1⁻¹ * x2 ∈ Ucg (D := D) w := by
      have := ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_mul_mem₂ (ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ e1) e2
      convert this using 1
      group
    have hm2 : x2⁻¹ * x2 ∈ Ucg (D := D) w := by rw [inv_mul_cancel]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup
    exact (hR.2 x2 (hR.1 x2 h2)).unique ⟨h1, hm⟩ ⟨h2, hm2⟩
  · have hb0 : h0 (k⁻¹ * b) ≠ 0 := by
      have := hH.1 b k⁻¹ 1 (ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ hk) ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup
      rw [mul_one] at this
      rw [this]; exact hR'.1 b hb
    obtain ⟨a, ⟨ha, hab⟩, -⟩ := hR.2 _ hb0
    refine ⟨a, ha, ?_⟩
    have hba : b⁻¹ * (k * a) ∈ Ucg (D := D) w := by
      have := ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ hab
      convert this using 1
      group
    exact (hR'.2 _ (hne a ha)).unique (hi a ha) ⟨hb, hba⟩
  · have e := (hi x hx).2
    set y := i x hx
    have hxy : k * x = y * (y⁻¹ * (k * x)) := by group
    have hc : h0 x = h0 y := by
      rw [← hl x, hxy]
      simpa using hH.1 y 1 _ ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup e
    rw [hc, hxy, pi_mul, hv' _ e]

theorem T_ex {w : RamanujanSelberg.Pl D.K} {h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O} (hH : IsLocalHeckeFunction D c w h0)
    {R : Finset (GL (Fin D.N) (w.adicCompletion D.K))} (hR : LR w h0 R) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) D.N) :
    ∃ T : Module.End ℂ (FixedVectorsOfSet σ (Ucg (D := D) w)), IsLocT w h0 σ T := by
  let L : σ.V →ₗ[ℂ] σ.V := ∑ x ∈ R, B.iC ((h0 x : c.O) : Ql B.p) • σ.π x
  have hL : ∀ v, L v = ∑ x ∈ R, B.iC ((h0 x : c.O) : Ql B.p) • σ.π x v := fun v => by
    simp [L, LinearMap.sum_apply]
  have hmap : ∀ v ∈ FixedVectorsOfSet σ (Ucg (D := D) w), L v ∈ FixedVectorsOfSet σ (Ucg (D := D) w) := by
    intro v hv
    refine (fix_mem σ _).2 fun k hk => ?_
    rw [hL, map_sum]
    have := sum_eq hH hR hR σ hv hk
    rw [← this]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, pi_mul]
  refine ⟨L.restrict hmap, fun Rs h1 h2 v => ?_⟩
  rw [LinearMap.restrict_apply]
  show L v = _
  rw [hL]
  have := sum_eq hH hR ⟨h1, h2⟩ σ v.2 ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup
  simpa using this

theorem lr_ex {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) (hh : RamifiedHeckeFunction D c W0) (hA : IsSupportedAtPlace₂ hh w) :
    ∃ R, LR w (h0f hh w) R := by
  obtain ⟨Rs, hRs1, hRs2⟩ := ArtinGaloisProofs.CosetRepsScalarAction.reps_exists 0 0 hh
  have hlift := isLift hw hh hA
  have hval : ∀ x ∈ Rs, hh.h x = h0f hh w (atW D w x) := fun x hx => by
    rw [hlift x, if_pos (cond_of hA (hRs1 x hx))]
  refine ⟨Rs.image (atW D w), fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hx
    rw [← hval x0 hx0]; exact hRs1 x0 hx0
  · obtain ⟨x0, ⟨hx0, hu⟩, huniq⟩ := hRs2 (ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y) hy
    refine ⟨atW D w x0, ⟨Finset.mem_image_of_mem _ hx0, ?_⟩, ?_⟩
    · have := (hu w).1 hw
      rwa [map_mul, map_inv, ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self] at this
    · rintro x ⟨hx, hxu⟩
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.1 hx
      have : x1⁻¹ * ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N y ∈ LocalLevelProductSet D :=
        inv_mul_mem_level_of_local_mem hw (cond_of hA (hRs1 x1 hx1)) (loc_cond w y) (by rwa [ArtinGaloisProofs.DoubleCosetLeftReps.localComponent_loc_self])
      rw [huniq x1 ⟨hx1, this⟩]

end ArtinGaloisProofs.LocalHeckeFixedVectors
