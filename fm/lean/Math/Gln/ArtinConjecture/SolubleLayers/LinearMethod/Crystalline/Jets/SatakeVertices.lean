import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.HeckeCrystallineEulerFactor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.InducedLimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Construction.BaseField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.UnramifiedCharacters
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
namespace ArtinSoluble.L.Crys.CrystallineJets
open Polynomial Multivectors
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G G' : Main.Ground Δ c} {B : Base J.p} (M : Model G B)

section
open Main.LayerFamilies Fam.Tr L.Construct
open DworkFamily.St (Gal)

theorem CrystallineEulerFactor.mem_iff (g : M.S.GK) : toAbsoluteGalois J.p g ∈ Gal (G.D.K ⊔ G.A.M) ↔ M.S.rot g = 0 := by
  have m := (M.fits.K g).1 g.2
  rw [Main.LayerFamilies.mem_sup, G.A.hM, M.fits.rot _ (M.S.K_le_F g.2)]
  exact ⟨(·.2.2), (⟨m, FrobeniusInertiaGalois₂.Gal_anti G.D.hFK m, ·⟩)⟩

theorem CrystallineEulerFactor.psi_eq (g : M.S.GK) (h : M.S.rot g = 0) : Main.CrystallineBoundaryPoints.toQ M.toMain (M.Y.ψ 0 g) = psiEta (G := G) 1 (toAbsoluteGalois J.p g) := by
  rw [(Main.CrystallineBoundaryPoints.psi_eq M.toMain g h).1, psiEta, Main.LayerFamilies.psi, G.initialFamilyOf.1]; exact (mul_one _).symm

theorem CrystallineEulerFactor.mem_dec {v : QPlace} {g} (h : g ∈ v.D) : g ∈ DworkFamily.St.DecompositionGroupAt v.ideal := by
  exact congrArg QPlace.ideal (MulAction.mem_stabilizer_iff.1 h)

theorem CrystallineEulerFactor.split (G : Main.Ground Δ c) {v : QPlace} (h : v.char = J.p) : v.D ⊓ Gal (G.D.K ⊔ G.A.M) = v.D ⊓ Gal G.D.K :=
  Subgroup.ext fun _ => and_congr_right fun d => Main.LayerFamilies.mem_sup.trans (and_iff_left_of_imp fun m => (G.A.hM _).2
    (((G.A.hMt _).1 (Main.LayerFamilies.mem_sup.1 (G.A.spl v.ideal ⟨v.isMaximal, h ▸ v.char_mem⟩ ⟨CrystallineEulerFactor.mem_dec d, FrobeniusInertiaGalois₂.Gal_anti G.D.hFK m⟩)).2).imp id (·.1)))

theorem CrystallineEulerFactor.vertex {α : Z.Form} (aG : α.G = Gal (G.D.K ⊔ G.A.M)) (av : α.IsPadicAvatar B.ι fun g => (psiEta (G := G) 1 g : ℂ_[J.p])) {g} (hg : g ∈ B.E₀) (j) :
    ∃ t ∈ Gal G.D.K, ∃ z, α.euler (α.pl (B.toZ.inducedPlace (toAbsoluteGalois J.p g * t))) = 1 - .C z * .X ∧
      B.ι z = algebraMap _ _ (M.seed.loc M.S.K g j (Par.ϖ (B.fld M.S.K g)) /
        ∏ σ : Emb J.p (B.fld M.S.K g), σ (Par.ϖ (B.fld M.S.K g)) ^ M.seed.w (B.place g) j (side σ)) := by
  obtain ⟨t, tω, r⟩ := M.S.rot_surj j
  have ht := M.S.Kω_le_K tω
  have e (s) : PadicHodge.res (B.toZ.emb (toAbsoluteGalois _ g * toAbsoluteGalois _ t)) s = toAbsoluteGalois _ (t⁻¹ * B.dec g s * t) := by
    rw [map_mul, map_mul, map_inv, toAbsoluteGalois_dec_eq_loc, ← B.toZ.loc_mul_left, B.toZ.loc_eq_res]
  have eq : PadicHodge.localGaloisComap (B.toZ.emb (toAbsoluteGalois _ g * toAbsoluteGalois _ t)) α.K (B.toZ.inducedPlace (toAbsoluteGalois _ g * toAbsoluteGalois _ t)).ideal = (B.fld M.S.K g).fixingSubgroup := by
    ext s
    have d := (B.toZ.mem_D_inducedPlace (toAbsoluteGalois _ g * toAbsoluteGalois _ t)).2 ⟨s, rfl⟩
    rw [B.toZ.loc_eq_res, e] at d
    have k := and_congr_right_iff.1 (SetLike.ext_iff.1 (CrystallineEulerFactor.split G (B.toZ.char_inducedPlace _)) _) d
    rw [← aG] at k
    rw [B.fixingSubgroup_fld]
    refine (and_iff_right (LarsenPink.res_dec (B.toZ.ind_inducedPlace _) s)).trans ?_
    rw [e]
    exact k.trans <| (M.fits.K _).symm.trans ((mul_mem_cancel_right ht).trans (mul_mem_cancel_left (inv_mem ht)))
  refine ⟨_, (M.fits.K t).1 ht, CrystallineEulerFactor.euler_p av (B.toZ.ind_inducedPlace _) eq (fun u => congrArg (algebraMap (PadicAlgCl J.p) ℂ_[J.p]) ?_) (M.seed.crys _ le_rfl g hg j)⟩
  have hx : B.dec g (art _ u) ∈ M.S.K := (B.loc M.S.K g (art _ u)).2
  have m := aG.le (eq.ge (art _ u).2).2
  change _ = (M.seed.ψ j (B.dec g (art _ u))).1
  rw [e] at m ⊢
  generalize B.dec g (art _ u) = x at hx m ⊢
  have hy := mul_mem (mul_mem (inv_mem ht) hx) ht
  have y0 : M.S.rot (t⁻¹ * x * t) = 0 := (CrystallineEulerFactor.mem_iff M ⟨_, hy⟩).1 m
  have a0 (x) : M.S.act x 0 = M.S.rot x := by simp [R.Setting.act]
  have k := M.Y.ψ_mul 0 _ (M.S.K_le_kF ht) _ (M.S.K_le_kF hy)
  rw [a0, y0, show t * (t⁻¹ * x * t) = x * t by group, M.Y.ψ_mul 0 _ (M.S.K_le_kF hx) _ (M.S.K_le_kF ht), a0, r, mul_comm, mul_right_inj] at k
  rw [M.seed_eq, k]
  exact (CrystallineEulerFactor.psi_eq M ⟨_, hy⟩ y0).symm

theorem CrystallineEulerFactor.eq_prod {I : Type} [Fintype I] {P : ℂ[X]} {z : I → ℂ} (inj : z.Injective) (ne : ∀ i, z i ≠ 0) (deg : P.natDegree ≤ Fintype.card I)
    (one : P.coeff 0 = 1) (h : ∀ i, 1 - C (z i) * X ∣ P) : P = ∏ i, (1 - C (z i) * X) := by
  have r {i} {Q : ℂ[X]} (h : 1 - C (z i) * X ∣ Q) : Q.eval (z i)⁻¹ = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero h (by simp [ne])
  refine eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun o : Option I => o.elim 0 z⁻¹) ?_ ?_
    ((max_le deg ((natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)))).trans_lt (by simp))
  · rintro (_ | a) (_ | b) <;> simp [ne, (ne _).symm, inj.eq_iff]
  · rintro (_ | i)
    · simp [eval_prod, ← P.coeff_zero_eq_eval_zero, one]
    · exact (r (h i)).trans (r (Finset.dvd_prod_of_mem (fun i => 1 - C (z i) * X) (Finset.mem_univ i))).symm
  · compute_degree
end

end ArtinSoluble.L.Crys.CrystallineJets
