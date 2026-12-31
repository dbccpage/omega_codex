import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.GenericSphericalReduction
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.GenericUnlinked
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.IrreducibleMonodromyZero
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Matrix Filter Topology
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open ArtinGalois.PrincipalSeriesJacquet
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.GenericPrincipalSeriesReduction
variable {x : LocalCorrespondence.LF} {n : ℕ}

def mch (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) (i : Fin n) : M.pt.Kˣ →* ℂˣ :=
  (C i).comp (Units.map M.c.toRingHom.toMonoidHom)

theorem continuous_modelCharacter (M : LocalCorrespondence.LocalFieldModel x) {C : Fin n → (x.Kˣ →* ℂˣ)} (h : ∀ i, IsOpen {z | C i z = 1}) (i : Fin n) :
    Continuous (mch M C i) := by
  have hc : Continuous (C i) := continuous_of_continuousAt_one _ ((continuousAt_const (y := (1 : ℂˣ))).congr
    (Filter.eventuallyEq_of_mem ((h i).mem_nhds (map_one (C i))) fun z hz => ((hz : C i z = 1)).symm))
  exact hc.comp (M.tp.cont.units_map _)

theorem modelCharacter_eq_mul_norm_iff (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) (k l : Fin n) :
    (∀ z : M.pt.Kˣ, (mch M C k z : ℂ) = (mch M C l z : ℂ) * ((‖(z : M.pt.K)‖ : ℝ) : ℂ)) ↔
    ∀ z : x.Kˣ, (C k z : ℂ) = (C l z : ℂ) * ((‖(z : x.K)‖ : ℝ) : ℂ) := by
  constructor
  · intro h z
    obtain ⟨w, rfl⟩ : ∃ w, Units.map M.c.toRingHom.toMonoidHom w = z :=
      ⟨Units.map M.c.symm.toRingHom.toMonoidHom z, Units.ext (M.c.apply_symm_apply _)⟩
    refine (h w).trans ?_
    show _ = _ * ((‖M.c (w : M.pt.K)‖ : ℝ) : ℂ)
    rw [M.tp.nrm]; rfl
  · intro h z
    refine (h (Units.map M.c.toRingHom.toMonoidHom z)).trans ?_
    show _ * ((‖M.c (z : M.pt.K)‖ : ℝ) : ℂ) = _
    rw [M.tp.nrm]; rfl

theorem rho_borel (k : Fin n) : (AutomorphicRepresentationsGL.borel n).rho k = ((n : ℂ) - 1 - 2 * (k.val : ℂ)) / 2 := by
  show (((Finset.univ.filter fun a : Fin n => k < a).card : ℂ) - (Finset.univ.filter fun a : Fin n => a < k).card) / 2 = _
  rw [Finset.filter_lt_eq_Ioi, Finset.filter_gt_eq_Iio, Fin.card_Ioi, Fin.card_Iio, Nat.sub_sub,
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

theorem act_val (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) {l : ∀ i, GLv ((AutomorphicRepresentationsGL.borel n).B i) M.pt.v}
    {p : GLv (Fin n) M.pt.v} (h : (AutomorphicRepresentationsGL.borel n).HasLeviComponent l p) :
    (AutomorphicRepresentationsGL.Ld.gm M.c p).val.BlockTriangular id ∧
      ∀ y : ⨂[ℂ] i, (ModelPointCharacters.chR (mch M C) i).Y,
        ArtinGaloisProofs.PrincipalSeriesConstituent.lin n (AutomorphicRepresentationsGL.Lc.act (AutomorphicRepresentationsGL.borel n) (ModelPointCharacters.chR (mch M C)) 0 l y) =
          triangularMatrixWeight C (AutomorphicRepresentationsGL.Ld.gm M.c p) * ArtinGaloisProofs.PrincipalSeriesConstituent.lin n y := by
  refine ⟨fun a b hab => (congrArg M.c (h.1 a b hab)).trans (map_zero M.c), fun y => ?_⟩
  have e : ∀ i, (l i).val.det = p.val i i := fun i =>
    (Matrix.det_eq_elem_of_card_eq_one (A := (l i).val) (ModelPointCharacters.card_blk i) ⟨i, rfl⟩).trans (h.2 i ⟨i, rfl⟩ ⟨i, rfl⟩).symm
  have m : (PiTensorProduct.map fun i => (ModelPointCharacters.chR (mch M C) i).π (l i)) y =
      PiTensorProduct.map (fun i => (mch M C i (GeneralLinearGroup.det (l i)) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) y := rfl
  show ArtinGaloisProofs.PrincipalSeriesConstituent.lin n ((∏ i : Fin n, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin n → ℂ) i + (AutomorphicRepresentationsGL.borel n).rho i)) • (PiTensorProduct.map fun i => (ModelPointCharacters.chR (mch M C) i).π (l i)) y) = _
  rw [m, map_smul, ArtinGaloisProofs.PrincipalSeriesConstituent.lin_map, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have nz : (AutomorphicRepresentationsGL.Ld.gm M.c p).val i i ≠ 0 := by
    rw [AutomorphicRepresentationsGL.Ld.gm_val, ← e]
    exact fun q => (l i).det_ne_zero (M.c.injective (q.trans (map_zero M.c).symm))
  rw [Pi.zero_apply, zero_add, rho_borel, mul_comm, cK, dif_pos nz]
  congr 1
  · show (C i (Units.map M.c.toRingHom.toMonoidHom (GeneralLinearGroup.det (l i))) : ℂ) = _
    refine congrArg (fun u => ((C i u : ℂˣ) : ℂ)) (Units.ext ?_)
    show M.c (l i).val.det = (AutomorphicRepresentationsGL.Ld.gm M.c p).val i i
    rw [e, AutomorphicRepresentationsGL.Ld.gm_val]
  · rw [e, AutomorphicRepresentationsGL.Ld.gm_val, M.tp.nrm]

def toPt (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) :
    (GL (Fin n) x.K → ℂ) →ₗ[ℂ] (GLv (Fin n) M.pt.v → ⨂[ℂ] i, (ModelPointCharacters.chR (mch M C) i).Y) where
  toFun f g := (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm (f (AutomorphicRepresentationsGL.Ld.gm M.c g))
  map_add' f f' := funext fun g => map_add (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm _ _
  map_smul' a f := funext fun g => map_smul (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm a _

theorem toPt_inj (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) : Function.Injective (toPt M C) := fun f f' h =>
  funext fun g => by
    obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) g
    exact (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm.injective (congrFun h g)

theorem toPt_mem (M : LocalCorrespondence.LocalFieldModel x) (C : Fin n → (x.Kˣ →* ℂˣ)) : (PS C).map (toPt M C) ≤
    ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (ModelPointCharacters.chR (mch M C)) 0 := by
  rw [PS, Submodule.map_span_le]
  intro f hf
  refine AutomorphicRepresentationsGL.Lc.mem_I.2 ⟨SymplecticTransfer.smooth_of_eventually_rightTranslate_eq (Filter.mem_of_superset
    ((hf.1.preimage M.tp.gcont).mem_nhds (show ∀ a, f (a * AutomorphicRepresentationsGL.Ld.gm M.c 1) = f a by simp)) fun k hk => funext fun g => ?_),
    fun l p g h => ?_⟩
  · show (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm (f (AutomorphicRepresentationsGL.Ld.gm M.c (g * k))) = (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm (f (AutomorphicRepresentationsGL.Ld.gm M.c g))
    rw [map_mul]; exact congrArg _ (hk _)
  · apply (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).injective
    refine ((ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).apply_symm_apply _).trans ?_
    rw [(act_val M C h).2, map_mul]
    refine (hf.2 _ _ (act_val M C h).1).trans ?_
    exact congrArg (triangularMatrixWeight C (AutomorphicRepresentationsGL.Ld.gm M.c p) * ·) ((ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).apply_symm_apply _).symm

theorem unlinkedPrincipalSeriesIrreducible_holds : UnlinkedPrincipalSeriesIrreducible := by
  intro x n C h W hW hs
  by_cases h0 : PS C = ⊥
  · exact Or.inl (le_bot_iff.1 (h0 ▸ hW))
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have hc := continuous_modelCharacter M (fun i => ArtinGaloisProofs.PrincipalSeriesConstituent.ker_open h0 i)
  have hI := ModelPointCharacters.irr hc fun k l kl q => h k l kl ((modelCharacter_eq_mul_norm_iff M C k l).1 q)
  rcases hI.2 (W.map (toPt M C)) ((Submodule.map_mono hW).trans (toPt_mem M C)) (fun g f hf => by
    obtain ⟨w, hw, rfl⟩ := hf
    exact ⟨_, hs (AutomorphicRepresentationsGL.Ld.gm M.c g) w hw, funext fun u =>
      congrArg (fun t => (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm (w t)) (map_mul (AutomorphicRepresentationsGL.Ld.gm M.c) u g).symm⟩) with e | e
  · refine Or.inl (eq_bot_iff.2 fun w hw => ?_)
    have : toPt M C w ∈ (⊥ : Submodule ℂ _) := e ▸ Submodule.mem_map_of_mem hw
    exact toPt_inj M C (((Submodule.mem_bot ℂ).1 this).trans (map_zero _).symm)
  · refine Or.inr (le_antisymm hW fun f hf => ?_)
    obtain ⟨w, hw, q⟩ := e.ge (toPt_mem M C (Submodule.mem_map_of_mem hf))
    exact toPt_inj M C q ▸ hw

theorem genericEmbeddingUnlinked_holds : GenericEmbeddingUnlinked := by
  intro x n σ C L hσ hL hb ho
  obtain ⟨a, ha⟩ : ∃ a, L a ≠ 0 := by
    by_contra! q
    exact hL (LinearMap.ext q)
  have h0 : PS C ≠ ⊥ := fun e => by
    have hm : (fun g => L (σ.π g a)) ∈ PS C := by
      refine Submodule.subset_span ⟨Subgroup.isOpen_of_mem_nhds
        { carrier := {k : GL (Fin n) x.K | ∀ g, L (σ.π (g * k) a) = L (σ.π g a)}
          one_mem' := fun g => by rw [mul_one]
          mul_mem' := fun {p q} hp hq g => by rw [← mul_assoc, hq, hp]
          inv_mem' := fun {p} hp g => by have := hp (g * p⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm }
        (g := 1) (Filter.mem_of_superset ((σ.smooth a).mem_nhds (show σ.π 1 a = a by simp)) fun k hk g => ?_),
        fun b g hbt => ?_⟩
      · rw [map_mul]; exact congrArg (fun t => L (σ.π g t)) hk
      · show L (σ.π (b * g) a) = _
        rw [map_mul]; exact hb b _ hbt
    rw [e, Submodule.mem_bot] at hm
    exact ha (by simpa using congrFun hm 1)
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have hc := continuous_modelCharacter M (fun i => ArtinGaloisProofs.PrincipalSeriesConstituent.ker_open h0 i)
  have g := M.tp.good (LocalCorrespondence.GenericIrreducibleCharacters.good σ)
  obtain ⟨ψ, hψ⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ex_psi M.pt LocalCoefficients.wlf
  have he : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (ModelPointCharacters.chR (mch M C)) 0) (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) := by
    refine (AutomorphicRepresentationsGL.Lc.emb_fr g).2 ⟨(ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm.toLinearMap ∘ₗ L, fun q => ?_, fun l p y h => ?_⟩
    · have := LinearMap.congr_fun q a
      exact ha ((ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).symm.injective (this.trans (map_zero _).symm))
    · apply (ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).injective
      refine ((ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).apply_symm_apply _).trans ?_
      rw [(act_val M C h).2]
      refine (hb _ _ (act_val M C h).1).trans ?_
      exact congrArg (triangularMatrixWeight C (AutomorphicRepresentationsGL.Ld.gm M.c p) * ·) ((ArtinGaloisProofs.PrincipalSeriesConstituent.lin n).apply_symm_apply _).symm
  have hu := ModelPointCharacters.unl hc (fun k l kl q => ho k l kl ((modelCharacter_eq_mul_norm_iff M C k l).1 q)) g he hψ
    ((LocalCorrespondence.LocalGenericityComparison.generic_iff_generic_pull M σ ψ hψ).1 hσ)
  exact fun k l kl q => hu k l kl ((modelCharacter_eq_mul_norm_iff M C k l).2 q)

end ArtinGaloisProofs.GenericPrincipalSeriesReduction
