import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.GaloisClosure
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.IntegralTensorModel
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientLatticeFiniteness
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.LatticeIntegralStability

variable {B : Base} {D : Datum B}

def factorActionEquiv (c : Coef B) (s : Ql B.p ≃ₐ[c.Ep] Ql B.p) : Fac D ≃ Fac D where
  toFun := act c s
  invFun := act c s⁻¹
  left_inv i := by rw [← act_mul, mul_inv_cancel, act_one]
  right_inv i := by rw [← act_mul, inv_mul_cancel, act_one]

def rationalPureTensors (L : Type) [Field L] [CharZero L] (n m : ℕ) : Set (TensorPowerDetModel L n m) :=
  {x | ∃ f : ∀ j, TensorModelFactor L n m j, (∀ (q : Fin m) (r : Fin n), (show Fin n → L from f (.inl q)) r ∈ (algebraMap ℚ L).range) ∧
    (show L from f (.inr ())) ∈ (algebraMap ℚ L).range ∧ x = PiTensorProduct.tprod L f}

lemma sT_rat {L : Type} [Field L] [CharZero L] {n m : ℕ} (s : L →+* L) (f : ∀ j, TensorModelFactor L n m j)
    (h1 : ∀ (q : Fin m) (r : Fin n), (show Fin n → L from f (.inl q)) r ∈ (algebraMap ℚ L).range)
    (h2 : (show L from f (.inr ())) ∈ (algebraMap ℚ L).range) : sT s f = f := by
  funext j
  rcases j with q | u
  · funext r
    obtain ⟨a, ha⟩ := h1 q r
    show s ((show Fin n → L from f (.inl q)) r) = (show Fin n → L from f (.inl q)) r
    rw [← ha]; exact RingHom.map_rat_algebraMap s a
  · obtain ⟨a, ha⟩ := h2
    show s (show L from f (.inr ())) = (show L from f (.inr u))
    rw [← ha]; exact RingHom.map_rat_algebraMap s a

lemma tensorPowerLattice_le (L : Type) [Field L] [CharZero L] (n m : ℕ) :
    (TensorPowerLattice L n m (algebraMap ℚ L).range : Set (TensorPowerDetModel L n m)) ⊆ Submodule.span ℚ (rationalPureTensors L n m) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    obtain ⟨q, hq⟩ := a.2
    have : a • x = q • x := by
      rw [Subring.smul_def, ← hq, algebraMap_smul]
    rw [this]
    exact Submodule.smul_mem _ q hx

variable {c : Coef B} {W0 : BasicWeightData D}

lemma act_of {s : Ql B.p ≃ₐ[c.Ep] Ql B.p} (w : PlP D) (σ σ' : {σ : w.1.adicCompletion D.K →+* Ql B.p // Continuous σ})
    (h : (s : Ql B.p →+* Ql B.p).comp σ'.1 = σ.1) : act c s ⟨w, σ⟩ = ⟨w, σ'⟩ :=
  Sigma.ext rfl (heq_of_eq (Subtype.ext (RingHom.ext fun x => by
    show s.symm (σ.1 x) = σ'.1 x
    rw [← h]
    exact s.symm_apply_apply _)))

lemma gal_gen {s : Ql B.p ≃ₐ[c.Ep] Ql B.p} {f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)} (hf : IsGalV c W0 s f)
    (m : ∀ i : Fac D, ∀ j, TensorModelFactor (Ql B.p) D.N W0.m j)
    (h1 : ∀ i (q : Fin W0.m) (r : Fin D.N), (show Fin D.N → Ql B.p from m i (.inl q)) r ∈ (algebraMap ℚ (Ql B.p)).range)
    (h2 : ∀ i, (show Ql B.p from m i (.inr ())) ∈ (algebraMap ℚ (Ql B.p)).range) :
    f (PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m i)) =
      PiTensorProduct.tprod (Ql B.p) fun i => PiTensorProduct.tprod (Ql B.p) (m (act c s i)) :=
  hf.2 m (fun i => m (act c s i)) fun w σ σ' h => by
    show m (act c s ⟨w, σ⟩) = _
    rw [act_of w σ σ' h, sT_rat _ _ (h1 _) (h2 _)]

lemma gal_rat {s : Ql B.p ≃ₐ[c.Ep] Ql B.p} {f : AmbientWeightTensorSpace (WFb W0) →+ AmbientWeightTensorSpace (WFb W0)} (hf : IsGalV c W0 s f)
    (y : Fac D → TensorPowerDetModel (Ql B.p) D.N W0.m) (hy : ∀ i, y i ∈ Submodule.span ℚ (rationalPureTensors (Ql B.p) D.N W0.m)) :
    f (PiTensorProduct.tprod (Ql B.p) y) = PiTensorProduct.tprod (Ql B.p) fun i => y (act c s i) := by
  haveI := finite_Fac (D := D)
  let R' := Submodule.span ℚ (rationalPureTensors (Ql B.p) D.N W0.m)
  let F1 : MultilinearMap ℚ (fun _ : Fac D => R') (AmbientWeightTensorSpace (WFb W0)) :=
    ((PiTensorProduct.tprod (Ql B.p) (s := fun _ : Fac D => TensorPowerDetModel (Ql B.p) D.N W0.m)).restrictScalars ℚ).compLinearMap
      (fun _ => R'.subtype)
  let F := F1.prod (F1.domDomCongr (factorActionEquiv c s))
  let P : Submodule ℚ (AmbientWeightTensorSpace (WFb W0) × AmbientWeightTensorSpace (WFb W0)) :=
    { carrier := {x | f x.1 = x.2}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, map_add] at *
        rw [ha, hb]
      zero_mem' := by simp
      smul_mem' := fun q a ha => by
        simp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd] at *
        rw [← algebraMap_smul (Ql B.p) q a.1, hf.1, ha,
          show s (algebraMap ℚ (Ql B.p) q) = algebraMap ℚ (Ql B.p) q from
            RingHom.map_rat_algebraMap (s : Ql B.p →+* Ql B.p) q, algebraMap_smul] }
  have hP : ∀ v : Fac D → R', (∀ i, v i ∈ ((↑) : R' → TensorPowerDetModel (Ql B.p) D.N W0.m) ⁻¹' rationalPureTensors (Ql B.p) D.N W0.m) → F v ∈ P := by
    intro v hv
    choose m hm1 hm2 heq using hv
    show f (PiTensorProduct.tprod (Ql B.p) fun i => (v i : TensorPowerDetModel (Ql B.p) D.N W0.m)) =
      PiTensorProduct.tprod (Ql B.p) fun i => (v (act c s i) : TensorPowerDetModel (Ql B.p) D.N W0.m)
    rw [show (fun i => (v i : TensorPowerDetModel (Ql B.p) D.N W0.m)) = fun i => PiTensorProduct.tprod (Ql B.p) (m i) from funext heq,
      show (fun i => (v (act c s i) : TensorPowerDetModel (Ql B.p) D.N W0.m)) =
        fun i => PiTensorProduct.tprod (Ql B.p) (m (act c s i)) from funext fun i => heq _]
    exact gal_gen hf m hm1 hm2
  have key := commutingProductMultilinear_span F (fun _ => ((↑) : R' → TensorPowerDetModel (Ql B.p) D.N W0.m) ⁻¹' rationalPureTensors (Ql B.p) D.N W0.m)
    (fun _ => Submodule.span_span_coe_preimage) P hP (fun i => ⟨y i, hy i⟩)
  exact key

end ArtinGaloisProofs.CoefficientLatticeFiniteness
