import Gln.ArtinConjecture.GaloisFields.Statements.PrincipalSeries.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalComponents
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Topology TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesLanglandsParameter
open ArtinGalois.PrincipalSeriesJacquet
variable {x : LocalCorrespondence.LF} {n : ℕ}

def dOne (k : Fin n) : x.Kˣ →* GL (Fin n) x.K :=
  Units.map ((Matrix.diagonalRingHom (Fin n) x.K).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => x.K) k))

theorem dOne_val (k : Fin n) (t : x.Kˣ) : (dOne k t).val = Matrix.diagonal (Pi.mulSingle k (t : x.K)) := rfl

theorem dOne_cont (k : Fin n) : Continuous (dOne (x := x) k) := by
  refine Continuous.units_map _ ?_
  show Continuous fun t : x.K => Matrix.diagonal (Pi.mulSingle k t)
  exact (continuous_mulSingle k).matrix_diagonal

theorem norm_nhds_one : ∀ᶠ t : x.Kˣ in 𝓝 1, ‖(t : x.K)‖ = 1 := by
  have h : Metric.ball (1 : x.K) 1 ∈ 𝓝 (1 : x.K) := Metric.ball_mem_nhds _ one_pos
  filter_upwards [(Units.continuous_val.tendsto' (1 : x.Kˣ) 1 rfl).eventually h] with t ht
  have hlt : ‖(t : x.K) - 1‖ < ‖(1 : x.K)‖ := by rw [norm_one]; exact mem_ball_iff_norm.1 ht
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, max_eq_right hlt.le, norm_one] at this
  exact this

theorem cont_of_ne (C : Fin n → (x.Kˣ →* ℂˣ)) (h : PS C ≠ ⊥) (k : Fin n) : Continuous (C k) := by
  obtain ⟨f, ⟨ho, hf⟩, f0⟩ : ∃ f : GL (Fin n) x.K → ℂ, (IsOpen {q : GL (Fin n) x.K | ∀ g, f (g * q) = f g} ∧
      ∀ b g : GL (Fin n) x.K, b.val.BlockTriangular id → f (b * g) = (∏ i : Fin n, cK (C i) (b.val i i) *
        (‖b.val i i‖ : ℂ) ^ (((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2)) * f g) ∧ f ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Submodule.span_eq_bot.2 fun f hf => hc f hf)
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 f0
  refine continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_)
  have hm : Continuous fun t : x.Kˣ => g0⁻¹ * dOne k t * g0 :=
    (continuous_const.mul (dOne_cont k)).mul continuous_const
  have h1 := (hm.tendsto' 1 1 (by simp)).eventually (ho.mem_nhds (by simp))
  filter_upwards [h1, norm_nhds_one] with t ht hn
  have e := hf (dOne k t) g0 (by rw [dOne_val]; exact Matrix.blockTriangular_diagonal _)
  have e' : f g0 = f (dOne k t * g0) := by
    have := ht g0
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at this
    exact this.symm
  rw [Finset.prod_eq_single k, dOne_val, Matrix.diagonal_apply_eq, Pi.mulSingle_eq_same, cK, dif_pos t.ne_zero,
    Units.mk0_val, hn] at e
  · rw [← e'] at e
    simp only [Complex.ofReal_one, Complex.one_cpow, mul_one] at e
    exact (Units.ext (mul_right_cancel₀ hg0 ((one_mul _).trans e)).symm).symm
  · intro i _ hi
    rw [dOne_val, Matrix.diagonal_apply_eq, Pi.mulSingle_eq_of_ne hi, cK, dif_pos one_ne_zero]
    simp
  · simp

theorem ne_of_con {C : Fin n → (x.Kˣ →* ℂˣ)} {σ : LocalCorrespondence.Irr x n} (hg : σ.rp.Good) (h : Con C σ) : PS C ≠ ⊥ := by
  obtain ⟨W1, W2, hW, -, -, -, T, hT, -, -⟩ := h
  intro e
  obtain ⟨y, y0⟩ := @exists_ne σ.V hg.2.1 0
  obtain ⟨f, hf, rfl⟩ : (y : σ.V) ∈ T '' (W2 : Set (GL (Fin n) x.K → ℂ)) := hT ▸ Set.mem_univ _
  have : f = 0 := by simpa [e] using hW hf
  exact y0 (by subst this; exact map_zero T)

variable {pt : WeilDeligneTheory.Pt}

def blk (c : Fin n → BaseChangeAndInduction.Chr pt) (i : Fin (AutomorphicRepresentationsGL.borel n).r) : AutomorphicComparison.Rp (AutomorphicComparison.GLv ((AutomorphicRepresentationsGL.borel n).B i) pt.v) :=
  AutomorphicRepresentationsGL.twC (AutomorphicRepresentationsGL.triv _) ((c i).comp GeneralLinearGroup.det)

theorem blk_cl (c : Fin n → BaseChangeAndInduction.Chr pt) (i : Fin (AutomorphicRepresentationsGL.borel n).r) : LocalHarmonicAnalysis.LinkedSegments.cl (x := pt) (blk c i) = BaseChangeAndInduction.ch (c i) := by
  let e : Fin 1 ≃ (AutomorphicRepresentationsGL.borel n).B i := (Fintype.equivFinOfCardEq (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i)).symm
  refine LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨e, LinearEquiv.refl ℂ ℂ, fun g y => ?_⟩
  show (c i _ : ℂ) • y = (c i _ : ℂ) • y
  congr 3
  exact Units.ext (Matrix.det_reindexAlgEquiv pt.K pt.K e g.val)

theorem borel_rho (i : Fin n) : (AutomorphicRepresentationsGL.borel n).rho i = ((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2 := by
  show ((((Finset.univ.filter fun a : Fin n => i < a).card : ℂ)) -
    (Finset.univ.filter fun a : Fin n => a < i).card) / 2 = _
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio,
    Nat.cast_sub (show i.val ≤ n - 1 by have := i.isLt; omega), Nat.cast_sub (show 1 ≤ n by have := i.isLt; omega)]
  push_cast
  ring

theorem map_smul_pi {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] (a : ι → ℂ) :
    (PiTensorProduct.map fun i => a i • (1 : Y i →ₗ[ℂ] Y i)) = (∏ i, a i) • LinearMap.id := by
  apply PiTensorProduct.ext
  refine MultilinearMap.ext fun y => ?_
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod]
  exact (PiTensorProduct.tprod ℂ).map_smul_univ a y

theorem subquotient_borelInduction_of_constituent (e : pt.K ≃+* x.K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e) {C : Fin n → (x.Kˣ →* ℂˣ)} {σ : LocalCorrespondence.Irr x n} (h : Con C σ) :
    AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (blk fun i => (C i).comp (Units.map e.toRingHom.toMonoidHom)) 0)
      (AutomorphicRepresentationsGL.Ld.pull e σ.rp) := by
  obtain ⟨W1, W2, hW, -, -, hS, T, hT, -, hE⟩ := h
  let π := blk (pt := pt) fun i => (C i).comp (Units.map e.toRingHom.toMonoidHom)
  let E : (⨂[ℂ] i, (π i).Y) ≃ₗ[ℂ] ℂ :=
    (PiTensorProduct.constantBaseRingEquiv (Fin n) ℂ).toLinearEquiv
  let Φ : (GL (Fin n) x.K → ℂ) →ₗ[ℂ] (AutomorphicComparison.GLv (Fin n) pt.v → ⨂[ℂ] i, (π i).Y) :=
    { toFun := fun f g => E.symm (f (AutomorphicRepresentationsGL.Ld.gm e g)),
      map_add' := fun f f' => funext fun g => map_add E.symm _ _,
      map_smul' := fun a f => funext fun g => E.symm.map_smul a _ }
  let Ψ : (AutomorphicComparison.GLv (Fin n) pt.v → ⨂[ℂ] i, (π i).Y) →ₗ[ℂ] (GL (Fin n) x.K → ℂ) :=
    { toFun := fun F y => E (F (AutomorphicRepresentationsGL.Ld.gm e.symm y)),
      map_add' := fun f f' => funext fun g => map_add E _ _,
      map_smul' := fun a f => funext fun g => E.map_smul a _ }
  have hΨ : ∀ f, Ψ (Φ f) = f := fun f => funext fun y => by
    show E (E.symm (f _)) = _
    rw [E.apply_symm_apply, AutomorphicRepresentationsGL.Ld.gm_gm]
  have hrt : ∀ g f, SymplecticTransfer.rt g (Φ f) = Φ (rr (AutomorphicRepresentationsGL.Ld.gm e g) f) := fun g f => funext fun y => by
    show E.symm (f (AutomorphicRepresentationsGL.Ld.gm e (y * g))) = E.symm (f (_ * _))
    rw [map_mul]
  refine ⟨W2.map Φ, ?_, ?_, T ∘ₗ Ψ, ?_, ?_⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine hW.trans (Submodule.span_le.2 fun f hf => AutomorphicComparison.mem_parabolicInducedSpace.2 ⟨?_, fun l p g hq => ?_⟩)
    · have : {h | SymplecticTransfer.rt h (Φ f) = Φ f} = AutomorphicRepresentationsGL.Ld.gm e ⁻¹' {k | ∀ g, f (g * k) = f g} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, hrt]
        exact ⟨fun a y => congrFun ((hΨ _).symm.trans ((congrArg Ψ a).trans (hΨ f))) y, fun a => congrArg Φ (funext a)⟩
      show IsOpen {h | SymplecticTransfer.rt h (Φ f) = Φ f}
      rw [this]
      exact hf.1.preimage tp.gcont
    · have hb : (AutomorphicRepresentationsGL.Ld.gm e p).val.BlockTriangular id := fun a b hab => by
        rw [AutomorphicRepresentationsGL.Ld.gm_val, hq.1 a b hab, map_zero]
      have hd : ∀ i : Fin (AutomorphicRepresentationsGL.borel n).r, (l i).val.det = p.val i i := fun i => by
        have : Subsingleton ((AutomorphicRepresentationsGL.borel n).B i) := Fintype.card_le_one_iff_subsingleton.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.card_borel i).le
        rw [Matrix.det_eq_elem_of_subsingleton _ (⟨i, rfl⟩ : (AutomorphicRepresentationsGL.borel n).B i)]
        exact (hq.2 i ⟨i, rfl⟩ ⟨i, rfl⟩).symm
      have hm : (PiTensorProduct.map fun i => (π i).π (l i)) =
          (∏ i : Fin (AutomorphicRepresentationsGL.borel n).r, ((C i (Units.map e.toRingHom.toMonoidHom (GeneralLinearGroup.det (l i))) : ℂˣ) : ℂ)) •
            LinearMap.id := map_smul_pi (Y := fun i => (π i).Y) _
      show E.symm (f (AutomorphicRepresentationsGL.Ld.gm e (p * g))) = _ • (PiTensorProduct.map _) (E.symm (f _))
      rw [map_mul, hf.2 _ _ hb, hm, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← smul_eq_mul, map_smul]
      congr 1
      rw [mul_comm (Finset.prod _ _) (Finset.prod _ _), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun (i : Fin (AutomorphicRepresentationsGL.borel n).r) _ => ?_
      have hne : (AutomorphicRepresentationsGL.Ld.gm e p).val i i ≠ 0 := by
        show e (p.val i i) ≠ 0
        exact (map_ne_zero e).2 fun h => (GeneralLinearGroup.det (l i)).ne_zero ((hd i).trans h)
      have e2 : Units.map e.toRingHom.toMonoidHom (GeneralLinearGroup.det (l i)) = Units.mk0 _ hne :=
        Units.ext (congrArg e (hd i))
      have e3 : ‖(AutomorphicRepresentationsGL.Ld.gm e p).val i i‖ = ‖(l i).val.det‖ := (tp.nrm _).trans (congrArg _ (hd i).symm)
      show _ = _ * (‖(l i).val.det‖ : ℂ) ^ ((0 : ℂ) + (AutomorphicRepresentationsGL.borel n).rho i)
      rw [cK, dif_pos hne, e3, zero_add]
      exact (congrArg₂ (fun (u : x.Kˣ) (z : ℂ) => ((C i u : ℂˣ) : ℂ) * (‖(l i).val.det‖ : ℂ) ^ z) e2 (borel_rho (n := n) i)).symm
  · rintro g _ ⟨f, hf, rfl⟩
    exact ⟨_, hS (AutomorphicRepresentationsGL.Ld.gm e g) f hf, (hrt g f).symm⟩
  · refine Submodule.eq_top_iff'.2 fun y => ?_
    obtain ⟨f, hf, rfl⟩ : (y : σ.V) ∈ T '' (W2 : Set (GL (Fin n) x.K → ℂ)) := hT ▸ Set.mem_univ _
    exact ⟨Φ f, ⟨f, hf, rfl⟩, congrArg T (hΨ f)⟩
  · rintro g _ ⟨f, hf, rfl⟩
    show T (Ψ _) = σ.π _ (T (Ψ _))
    rw [hrt, hΨ, hΨ]
    exact hE _ f hf

end ArtinGaloisProofs.PrincipalSeriesLanglandsParameter
