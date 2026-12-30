import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LatticeIntegralStability
open ArtinGalois ArtinGalois.Fam

variable {L : Type} [Field L] {n m k : ℕ}

def pureTensorFactorAction (k : ℕ) (G : GL (Fin n) L) (f : ∀ j, TensorModelFactor L n m j) : ∀ j, TensorModelFactor L n m j
  | .inl q => (show Fin n → L from G.val *ᵥ (show Fin n → L from f (.inl q)))
  | .inr _ => (show L from ((Matrix.GeneralLinearGroup.det G ^ (-(k : ℤ)) : Lˣ) : L) * (show L from f (.inr ())))

lemma tensorPowerDetRep_tprod (G : GL (Fin n) L) (f : ∀ j, TensorModelFactor L n m j) :
    tensorPowerDetRep L n m k G (PiTensorProduct.tprod L f) = PiTensorProduct.tprod L (pureTensorFactorAction k G f) := by
  show PiTensorProduct.map _ (PiTensorProduct.tprod L f) = _
  rw [PiTensorProduct.map_tprod]
  congr 1
  funext j
  match j with
  | .inl q => rfl
  | .inr () => rfl

lemma mapFactors_pureTensorFactorAction (s : L →+* L) (G : GL (Fin n) L) (f : ∀ j, TensorModelFactor L n m j) :
    sT s (pureTensorFactorAction k G f) = pureTensorFactorAction k (Matrix.GeneralLinearGroup.map s G) (sT s f) := by
  funext j
  match j with
  | .inl q => exact funext fun r => RingHom.map_mulVec s G.val (show Fin n → L from f (.inl q)) r
  | .inr () =>
    show s (((Matrix.GeneralLinearGroup.det G ^ (-(k : ℤ)) : Lˣ) : L) * (show L from f (.inr ()))) =
      ((Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map s G) ^ (-(k : ℤ)) : Lˣ) : L) *
        s (show L from f (.inr ()))
    rw [map_mul, Matrix.GeneralLinearGroup.map_det, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      map_zpow₀]
    rfl

lemma thetaGL_map_ringHom (s : L →+* L) (G : GL (Fin n) L) :
    inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map s G) = Matrix.GeneralLinearGroup.map s (inverseTransposeHom₄ G) := by
  apply Units.ext
  show ((Matrix.GeneralLinearGroup.map s G)⁻¹).valᵀ = (G⁻¹).valᵀ.map s
  rw [← map_inv]
  rfl

def IsIntegralUnitOver (O : Subring L) (G : GL (Fin n) L) : Prop := (∀ i j, G.val i j ∈ O) ∧ ∀ i j, G⁻¹.val i j ∈ O

lemma IsIntegralUnitOver.th {O : Subring L} {G : GL (Fin n) L} (h : IsIntegralUnitOver O G) : IsIntegralUnitOver O (inverseTransposeHom₄ G) :=
  ⟨fun i j => h.2 j i, fun i j => h.1 j i⟩

lemma det_mem {O : Subring L} {A : Matrix (Fin n) (Fin n) L} (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  rw [Matrix.det_apply]
  exact O.sum_mem fun σ _ => zsmul_mem (O.prod_mem fun i _ => h _ _) _

lemma tensorPowerLattice_act {O : Subring L} {G : GL (Fin n) L} (hG : IsIntegralUnitOver O G) {x : TensorPowerDetModel L n m}
    (hx : x ∈ TensorPowerLattice L n m O) : tensorPowerDetRep L n m k G x ∈ TensorPowerLattice L n m O := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, hf', rfl⟩ := hx
    refine Submodule.subset_span ⟨pureTensorFactorAction k G f, fun q r => ?_, ?_, tensorPowerDetRep_tprod G f⟩
    · show (G.val *ᵥ (show Fin n → L from f (.inl q))) r ∈ O
      rw [Matrix.mulVec_apply_eq_sum]
      exact O.sum_mem fun j _ => O.mul_mem (hG.1 r j) (hf q j)
    · refine O.mul_mem ?_ hf'
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, ← map_inv]
      exact O.pow_mem (det_mem hG.2) k
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

lemma lat_act [CharZero L] {a : Fin n → ℤ} (W : WeylData L n a) {O : Subring L} {G : GL (Fin n) L} (hG : IsIntegralUnitOver O G)
    {x : TensorPowerDetModel L n W.m} (hx : x ∈ W.lat O) : W.ξ G x ∈ W.lat O := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨W.stab G x hx.1, tensorPowerLattice_act hG hx.2⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ a hx

lemma commutingProductMultilinear_span {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module L (M i)]
    {N : Type} [AddCommGroup N] [Module L N] (F : MultilinearMap L M N) (S : ∀ i, Set (M i))
    (hS : ∀ i, Submodule.span L (S i) = ⊤) (P : Submodule L N) (hP : ∀ v, (∀ i, v i ∈ S i) → F v ∈ P)
    (v : ∀ i, M i) : F v ∈ P := by
  haveI := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∀ v : ∀ i, M i, (∀ i ∉ s, v i ∈ S i) → F v ∈ P := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun v hv => hP v fun i => hv i (Finset.notMem_empty i)
    | insert a s ha ih =>
      intro v hv
      have : ∀ y, y ∈ Submodule.span L (S a) → F (Function.update v a y) ∈ P := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          refine ih _ fun i hi => ?_
          by_cases hia : i = a
          · subst hia; rw [Function.update_self]; exact hy
          · rw [Function.update_of_ne hia]; exact hv i (by simp [hia, hi])
        | zero => rw [F.map_update_zero]; exact P.zero_mem
        | add x y _ _ hx hy => rw [F.map_update_add]; exact P.add_mem hx hy
        | smul r x _ hx => rw [F.map_update_smul]; exact P.smul_mem r hx
      simpa using this (v a) (by rw [hS a]; trivial)
  exact key Finset.univ v fun i hi => absurd (Finset.mem_univ i) hi

end ArtinGaloisProofs.LatticeIntegralStability
