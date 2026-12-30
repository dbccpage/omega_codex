import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceSpherical.AdelicBounds
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitOutsideComparison
open ArtinGalois.PW ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.EllipticWhittakerLocal

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem act_one (g : GlobalChoices k) {N : ℕ} (s : RamanujanSelberg.G k N) : g.act s 1 = s := by
  unfold GlobalChoices.act GlobalChoices.bar
  rw [map_one, inv_one, one_mul, mul_one]

def blk {N r : ℕ} (u : RamanujanSelberg.G k r) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  Matrix.of fun a c => if h : (a : ℕ) < r ∧ (c : ℕ) < r then u.val ⟨a, h.1⟩ ⟨c, h.2⟩ else if a = c then 1 else 0

theorem cpt_blk {N r : ℕ} (u : RamanujanSelberg.G k r) (hM : IsUnit (blk (N := N) u)) (w : RamanujanSelberg.Pl k) :
    (cpt w (hM.unit : RamanujanSelberg.G k N)).val = upperLeftBlockEmbed (x := LocalCorrespondence.lf w) N (cpt w u).val := by
  refine Matrix.ext fun a c => ?_
  rw [ArtinGaloisProofs.ThetaSpectralExpansion.cpt_apply]
  show ((blk (N := N) u) a c).2 w = _
  unfold blk upperLeftBlockEmbed
  simp only [Matrix.of_apply]
  split_ifs
  · rfl
  · rfl
  · rfl

theorem ulG_io_block {N r : ℕ} (g : GlobalChoices k) (w : RamanujanSelberg.Pl k) (x : GL (Fin r) ((conjOf w).adicCompletion k)) :
    ((upperLeftBlockEmbed (x := LocalCorrespondence.lf (conjOf w)) N x.val).map (E g.c g.hc w)) = upperLeftBlockEmbed (x := LocalCorrespondence.lf w) N (io g w x).val := by
  refine Matrix.ext fun a c => ?_
  unfold upperLeftBlockEmbed
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · rfl
  · exact map_one _
  · exact map_zero _

theorem corner_cl (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (hw : conjOf v.1 ≠ v.1)
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (v.1.adicCompletion k) → ℂ) (r b : ℕ)
    (hC : CornerLoc (x := LocalCorrespondence.lf v.1) Φ0 r b) : CornerInv n g (fun s => Φ0 (cpt v.1 s).val) v r b := by
  have hq : (places k).q v = Ideal.absNorm v.1.asIdeal := rfl
  intro s u hs hu
  obtain ⟨hu1, hu2⟩ := hu _ (mem_ab v)
  obtain ⟨hu3, hu4⟩ := hu _ (mem_ab' v)
  rw [hq] at hu2 hu4
  show Φ0 (cpt v.1 (g.act s (GlobalChoices.un (blk u)))).val = Φ0 (cpt v.1 s).val
  unfold GlobalChoices.un
  split_ifs with hM
  · rw [act_w, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, cpt_blk u hM, io_val_eq_map, cpt_blk u hM, ulG_io_block]
    refine hC _ _ _ (cong_of _ _ hu1 b hu2) (cong_of _ _ (io_mem_KO g _ hu3) b fun i j => ?_)
    rw [conjGLEquiv_sub_one_apply, val_E, val_nat g]
    exact hu4 i j
  · rw [act_one]

theorem unit_cl (g : GlobalChoices k) (n : ℕ) (v : (places k).V)
    (Φν : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (v.1.adicCompletion k) → ℂ) :
    (∀ s, IsPrincipalCongruent (x := LocalCorrespondence.lf v.1) s 0 → Φν s = 1) → ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s →
      cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ → Φν (cpt v.1 s).val = 1 := fun h s _ hs => h _ (congO_of_mem_KO hs)

theorem trans_cl (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (hw : conjOf v.1 ≠ v.1) (t : RamanujanSelberg.G k (2 * n + 1))
    (Φ0 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (v.1.adicCompletion k) → ℂ)
    (hT : ∀ s (x₁ x₂ : GL (Fin (2 * n + 1)) (v.1.adicCompletion k)), x₁ ∈ RamanujanSelberg.KO v.1 _ → x₂ ∈ RamanujanSelberg.KO v.1 _ →
      Φ0 ((cpt v.1 t * x₁ * (cpt v.1 t)⁻¹).val⁻¹ * s *
        (io g v.1 (cpt (conjOf v.1) t) * x₂ * (io g v.1 (cpt (conjOf v.1) t))⁻¹).val) = Φ0 s) :
    ∀ s, g.InAdelicSymmetricSpace s → ∀ w ∈ above v, ∀ x ∈ RamanujanSelberg.KO w _,
      Φ0 (cpt v.1 (g.act s (t * RamanujanSelberg.finitePlaceEmbedding w x * t⁻¹))).val = Φ0 (cpt v.1 s).val := by
  have hw' : v.1 ≠ conjOf v.1 := fun e => hw e.symm
  intro s _ w hwv x hx
  rw [act_w]
  rcases Finset.mem_insert.1 hwv with rfl | hw2
  · have e1 : cpt v.1 (t * RamanujanSelberg.finitePlaceEmbedding v.1 x * t⁻¹) = cpt v.1 t * x * (cpt v.1 t)⁻¹ := by
      rw [map_mul, map_mul, map_inv, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self]
    have e2 : cpt (conjOf v.1) (t * RamanujanSelberg.finitePlaceEmbedding v.1 x * t⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw, mul_one, mul_inv_cancel]
    rw [e1, e2, map_one, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Units.val_one, mul_one]
    have := hT (cpt v.1 s).val x 1 hx (one_mem _)
    rwa [mul_one, mul_inv_cancel, Units.val_one, mul_one] at this
  · have hw3 : w = conjOf v.1 := Finset.mem_singleton.1 hw2
    subst hw3
    have e1 : cpt v.1 (t * RamanujanSelberg.finitePlaceEmbedding (conjOf v.1) x * t⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin' _ _ _ hw', mul_one, mul_inv_cancel]
    have e2 : cpt (conjOf v.1) (t * RamanujanSelberg.finitePlaceEmbedding (conjOf v.1) x * t⁻¹) =
        cpt (conjOf v.1) t * x * (cpt (conjOf v.1) t)⁻¹ := by
      rw [map_mul, map_mul, map_inv, ArtinGaloisProofs.ThetaSpectralExpansion.cpt_jFin_self]
    rw [e1, e2, inv_one, one_mul, map_mul, map_mul, map_inv]
    have := hT (cpt v.1 s).val 1 (io g v.1 x) (one_mem _) (io_mem_KO g _ hx)
    rwa [mul_one, mul_inv_cancel, Units.val_one, inv_one, one_mul] at this

end ArtinGaloisProofs.SplitOutsideComparison
