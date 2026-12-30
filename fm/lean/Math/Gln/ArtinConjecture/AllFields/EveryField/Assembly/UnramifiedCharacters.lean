import Gln.ArtinConjecture.SolubleLayers.Main.Layers.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.KrasnerGlobalization.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SolvableTowerCompatibility.TensorFactor
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
noncomputable section
open NumberField
open scoped Matrix
namespace ArtinAllFields.EF.Top.Bd
open ArtinSoluble.Main.Wide ArtinGalois.Par ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL ArtinGaloisProofs ArtinGaloisProofs.e_l1c
open LocalCorrespondence (lf WD LF)
open LocalCorrespondence.LF (deg nrm)
variable {x y : LF} {n m : ℕ}

def Has (V : WD x n) (t : ℂ) : Prop := mult V (normQuasiCharacter t) ≠ 0
theorem has_iff {V : WD x n} {t} : Has V t ↔ ∃ a, (∀ w, V.ρ w *ᵥ a = nrm t w • a) ∧ a ≠ 0 := by
  rw [Has, mult_eq, Ne, Submodule.finrank_eq_zero, ← Ne, Submodule.ne_bot_iff]
  simp only [mem_eig, normQuasiCharacter_val]

theorem has_iff_linv_neg_eq_zero (V : WD x n) (N : V.N = 0) (t : ℂ) {Φ : x.W} (hΦ : deg Φ = -1) : Has V t ↔ V.WeilDeligneLFactorInv Φ (-t) = 0 := by
  have key (a) : (1 - (x.q : ℂ) ^ (- -t) • V.ρ Φ) *ᵥ a = 0 ↔ V.ρ Φ *ᵥ a = nrm t Φ • a := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero, ← inv_smul_eq_iff₀ (nrm_ne_zero t Φ), eq_comm]
    simp [nrm, hΦ, Complex.cpow_neg]
  have mem (a) : a ∈ V.inertiaInvariantsKerMonodromy ↔ ∀ w, deg w = 0 → V.ρ w *ᵥ a = nrm t w • a := by
    simp +contextual [WD.inertiaInvariantsKerMonodromy, WD.inv, N, nrm, sub_eq_zero]
  rw [has_iff, WD.WeilDeligneLFactorInv, LocalCorrespondence.detOn, dif_pos (one_sub_frobenius_maps_invN V Φ _)]
  refine ⟨fun ⟨a, h, a0⟩ => det_zero_of_ker _ ⟨a, (mem a).2 fun w _ => h w⟩ (by simpa) (Subtype.ext ((key a).2 (h Φ))), fun h => ?_⟩
  obtain ⟨⟨a, i⟩, a0, h⟩ := exists_ker_of_det_zero _ h
  let S : Subgroup x.W := ⟨⟨⟨{w | V.ρ w *ᵥ a = nrm t w • a}, fun {u v} (hu : _ = _) (hv : _ = _) => by
    simp [← Matrix.mulVec_mulVec, hu, hv, Matrix.mulVec_smul, nrm_mul, smul_smul, mul_comm]⟩, by simp [nrm_one]⟩, fun {u} (hu : _ = _) => by
    simpa [Matrix.mulVec_smul, ← map_mul, smul_smul, ← nrm_mul, nrm_one] using congrArg (fun b => nrm t u⁻¹ • V.ρ u⁻¹ *ᵥ b) hu.symm⟩
  refine ⟨a, fun w => (S.mul_mem_cancel_right (S.zpow_mem (x := Φ) ((key a).1 (congrArg Subtype.val h)) (deg w))).1 ((mem a).1 i _ ?_), by simpa using a0⟩
  change deg w + deg w • deg Φ = 0
  simp [hΦ]

theorem norm_nrm (t : ℂ) (w : x.W) : ‖nrm t w‖ = (x.q : ℝ) ^ (deg w * t.re) := by
  rw [nrm, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (q_ne_zero_nat x))]; simp

variable (I : Nodes)
include I
theorem wda : WDa := ArtinGalois.EL.weilRepFirstReduction_holds I.main.llc

theorem re_of_has {V : WD x n} {t} (b : Bdd V) (h : Has V t) : t.re = 0 := by
  obtain ⟨Φ, hΦ⟩ := (I.main.llc.2.1.1 x).2.2
  simpa using re_eq_zero_of_inverse_lFactor_zero (AbelianParameterLocalExtension.z0 V) b _ _ ((has_iff_linv_neg_eq_zero (AbelianParameterLocalExtension.z0 V) rfl t hΦ).1 h)

theorem has_ind {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {H : Fam K} {Z : Fam F} (h : Ind H Z)
    (v : RamanujanSelberg.Pl F) (t : ℂ) : Has (Z.fin v) t ↔ ∃ u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}, Has (H.fin u.1) t := by
  have S := I.main.llc.2.1
  choose Φ hΦ using fun x => (S.1 x).2.2
  have := e_e51.finite_over (F := F) (K := K) v
  have E := (Finite.equivFin {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}).symm
  have : ∀ u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}, ∃ e : LocalCorrespondence.Ext (lf v) (lf u.1), e.Over := by rintro ⟨u, rfl⟩; exact S.2.2 F K u
  choose e he using this
  refine (has_iff_linv_neg_eq_zero (AbelianParameterLocalExtension.z0 (Z.fin v)) rfl t (hΦ _)).trans ?_
  rw [(I.wdc _ _ _ _ _ _ _ _ (AbelianParameterLocalExtension.ind_z0 (h.1 v _ E (fun i => e (E i)) fun _ => he _))).2.2 _ (fun _ => Φ _) _ (hΦ _) fun _ => hΦ _,
    Finset.prod_eq_zero_iff]
  exact E.exists_congr fun i => (and_iff_right (Finset.mem_univ i)).trans (has_iff_linv_neg_eq_zero (AbelianParameterLocalExtension.z0 _) rfl t (hΦ _)).symm

theorem bdd_of_sum {k : ℕ} {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {V : WD x n} (h : V.tr = ∑ i, (U i).tr) (b : ∀ i, Bdd (U i)) : Bdd V := by
  obtain ⟨W, s⟩ := LocalParameterResInd.sum_ex U rfl
  obtain ⟨rfl, g, hg⟩ := (wda I x).1 _ _ V W (by simp [h, tr_isSum I.ranks _ _ _ s, nrm_zero_fun])
  exact bdd_conj _ _ _ _ (fun w => AbelianParameterLocalExtension.conj_eq g (hg w)) (((I.wdb x).2.2.2.2.2.2 _ _ _ _ _ s).2 b)

theorem has_of_sum {k : ℕ} {d : Fin k → ℕ} {U : ∀ i, WD x (d i)} {V : WD x n} (h : V.tr = ∑ i, (U i).tr) {t} (i) (b : Has (U i) t) : Has V t := by
  obtain ⟨c, -, hc⟩ := (I.wdb x).1 _ (isOpen_normQuasiCharacter_eq_one_or_deg_ne_zero t)
  rw [Has, (I.wdb x).2.1 _ _ c _ hc] at b ⊢
  have := (wda I x).2.2.2.1 1 k _ _ _ (fun _ => V) U c (by simpa)
  rw [Fin.sum_univ_one] at this
  exact fun z => b (Finset.sum_eq_zero_iff.1 (this.symm.trans z) i (Finset.mem_univ i))

theorem exists_subgroup (V : WD x n) : ∃ H : Subgroup x.W, IsOpen (H : Set x.W) ∧ H.FiniteIndex ∧ ∀ (y : LF) (e : LocalCorrespondence.Ext x y) (m) (R : WD y m),
    (∀ w' w, e.Im w' w → w ∈ H ∧ R.tr w' = V.tr w) → (∀ t, Has R t → t.re = 0) → Bdd V := by
  obtain ⟨k, d, U, irr, h⟩ := (wda I x).2.1 n V
  choose W _ fin z hz using fun i => ((I.wdb x).2.2.2.2.1 _ _ (irr i).1).2
  replace h : V.tr = ∑ i, (tw (W i) (z i)).tr := h.trans (Finset.sum_congr rfl fun i _ => by simp [tr_isSum I.ranks _ _ _ (hz i), tw_tr])
  refine ⟨⨅ i, (W i).ρ.ker, ?_, Subgroup.finiteIndex_iInf fun i => ?_, fun y e m R r u => bdd_of_sum I h fun i => ?_⟩
  · rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun i => (W i).smooth
  · have : Finite (W i).ρ.toHomUnits.range := (((fin i).preimage Units.val_injective.injOn).subset
      (t := ((W i).ρ.toHomUnits.range : Set _)) (by rintro _ ⟨w, rfl⟩; exact ⟨w, rfl⟩)).to_subtype
    rw [← MonoidHom.ker_toHomUnits]; infer_instance
  have (n : ℕ) : ∃ T : WD y n, T.ρ = 1 := ⟨⟨1, 0, by simp, .zero, by simp, fun _ => by simp⟩, rfl⟩
  choose T hT using this
  have : (z i).re = 0 := by
    refine u _ (has_of_sum I (U := fun i => tw (T (d i)) (z i)) (funext fun w' => ?_) i
      (has_iff.2 ⟨1, by simp [hT, Matrix.smul_mulVec], fun h => one_ne_zero (congrFun h ⟨0, (irr i).1.1⟩)⟩))
    obtain ⟨f, q, hf⟩ := KrasnerLocalFields.im_ex e
    obtain ⟨w, im, dg⟩ := hf w'
    have a : ∀ i, (W i).ρ w = 1 := by simpa using (r _ _ im).1
    have b (s) : nrm s w = nrm s w' := by rw [nrm, nrm, q, dg, Int.cast_mul, Int.cast_natCast, mul_assoc, Complex.natCast_cpow_natCast_mul, Nat.cast_pow]
    rw [(r _ _ im).2, h]; simp [WD.tr, a, b, hT]
  choose B hB using entry_bound (n := d i)
  obtain ⟨C, hC⟩ := ((fin i).image B).bddAbove
  exact ⟨C, fun w a b => by simpa [norm_nrm, this] using (hB _ a b).trans (hC ⟨_, ⟨w, rfl⟩, rfl⟩)⟩

end ArtinAllFields.EF.Top.Bd
