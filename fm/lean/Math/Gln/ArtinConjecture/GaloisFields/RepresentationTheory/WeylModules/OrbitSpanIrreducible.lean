import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModules.OrbitSpan
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightTensorModel
open ArtinGalois.Fam ArtinGaloisProofs.NormalizedDiagonalPreservesLattice ArtinGaloisProofs.CoefficientTransportOperators
variable {L : Type} [Field L] [CharZero L] {n m : ℕ} (c : L →+* L)

def conjugateTensorVector (x : TensorPowerDetModel L n m) : TensorPowerDetModel L n m := ∑ d, c (co d x) • StandardTensor d

lemma coord_conjTensor (x : TensorPowerDetModel L n m) (d : Fin m → Fin n) : co d (conjugateTensorVector c x) = c (co d x) := by
  simp [conjugateTensorVector, co_Et]

lemma conjTensor_smul (r : L) (x : TensorPowerDetModel L n m) : conjugateTensorVector c (r • x) = c r • conjugateTensorVector c x :=
  ext_co fun d => by rw [map_smul, smul_eq_mul, coord_conjTensor, coord_conjTensor, map_smul, smul_eq_mul, map_mul]

lemma tensorPowerDetRep_conjTensor (hc : ∀ x, c (c x) = x) (k : ℕ) (h : GL (Fin n) L) (x : TensorPowerDetModel L n m) :
    tensorPowerDetRep L n m k h (conjugateTensorVector c x) = conjugateTensorVector c (tensorPowerDetRep L n m k (Matrix.GeneralLinearGroup.map c h) x) := by
  refine ext_co fun d => ?_
  have hv : ∀ i j, (Matrix.GeneralLinearGroup.map c h).val i j = c (h.val i j) := fun i j => rfl
  have hdet : c (Matrix.GeneralLinearGroup.map c h).val.det = h.val.det := by
    rw [RingHom.map_det]; congr 1; ext i j; exact hc _
  rw [co_rep, coord_conjTensor, co_rep]
  simp only [map_mul, map_zpow₀, map_sum, map_prod, hdet, hv, hc, coord_conjTensor]

lemma map_transpose_apply_eq_zero_of_lt (u : GL (Fin n) L) (hu : ∀ i j, j < i → u.val i j = 0) :
    ∀ i j, i < j → (Matrix.GeneralLinearGroup.map c (gT u)).val i j = 0 := fun i j h => by
  show c (u.val j i) = 0
  rw [hu j i h, map_zero]

lemma tensorPowerDetRep_conjTensor_eq_prod_smul (hc : ∀ x, c (c x) = x) (A : TensorLowestWeightVector L n) (u : GL (Fin n) L) (hu : ∀ i j, j < i → u.val i j = 0) :
    tensorPowerDetRep L n A.m A.k (gT u) (conjugateTensorVector c A.v) = (∏ i, u.val i i ^ A.a i) • conjugateTensorVector c A.v := by
  rw [tensorPowerDetRep_conjTensor c hc, A.lw _ (map_transpose_apply_eq_zero_of_lt c u hu), conjTensor_smul]
  congr 1
  simp only [map_prod, map_zpow₀]
  refine Finset.prod_congr rfl fun i _ => ?_
  show c (c (u.val i i)) ^ A.a i = _
  rw [hc]

def psiL (A : TensorLowestWeightVector L n) : TensorPowerDetModel L n A.m →ₗ[L] L := bil (conjugateTensorVector c A.v)

lemma psi_up (hc : ∀ x, c (c x) = x) (A : TensorLowestWeightVector L n) (u : GL (Fin n) L) (hu : ∀ i j, j < i → u.val i j = 0) :
    psiL c A (tensorPowerDetRep L n A.m A.k u A.v) = (∏ i, u.val i i ^ A.a i) * psiL c A A.v := by
  rw [psiL, bil_rep, tensorPowerDetRep_conjTensor_eq_prod_smul c hc A u hu]
  simp only [bil_apply, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma psi_ne (hp : Pos c) (A : TensorLowestWeightVector L n) (hv : A.v ≠ 0) : psiL c A A.v ≠ 0 := by
  intro h
  simp only [psiL, bil_apply, coord_conjTensor] at h
  exact hv (ext_co fun d => by rw [hp _ (fun d => co d A.v) h d, map_zero])

lemma null (hc : ∀ x, c (c x) = x) (hp : Pos c) (k : ℕ) (x : TensorPowerDetModel L n m) (T : Submodule L (TensorPowerDetModel L n m))
    (hT : T ≤ GLOrbitSpan k x) (hst : ∀ g, ∀ y ∈ T, tensorPowerDetRep L n m k g y ∈ T) (h0 : ∀ y ∈ T, bil (conjugateTensorVector c x) y = 0) :
    ∀ y ∈ T, y = 0 := by
  intro y hy
  have hall : ∀ h : GL (Fin n) L, ∑ d, c (co d (tensorPowerDetRep L n m k h x)) * co d y = 0 := by
    intro h
    set g := gT (Matrix.GeneralLinearGroup.map c h)
    have e : Matrix.GeneralLinearGroup.map c (gT g) = h := by
      apply Units.ext; ext i j
      show c (c (h.val i j)) = h.val i j
      exact hc _
    have := h0 _ (hst g y hy)
    rw [bil_rep, tensorPowerDetRep_conjTensor c hc, e, bil_apply] at this
    simpa only [coord_conjTensor] using this
  have hz : ∀ z ∈ GLOrbitSpan k x, ∑ d, c (co d z) * co d y = 0 := by
    intro z hz
    refine Submodule.span_induction (p := fun z _ => ∑ d, c (co d z) * co d y = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨h, rfl⟩; exact hall h
    · simp
    · intro z1 z2 _ _ h1 h2
      simp only [map_add, add_mul, Finset.sum_add_distrib, h1, h2, add_zero]
    · intro r z _ h1
      simp only [map_smul, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, h1, mul_zero]
  have := hz y (hT hy)
  exact ext_co fun d => by rw [hp _ (fun d => co d y) this d, map_zero]

variable {a : Fin n → ℤ}

theorem eq_bot_or_eq_glOrbitSpan_of_stable (hc : ∀ x, c (c x) = x) (hp : Pos c) (W1 : WeylData L n a) (A2 : TensorLowestWeightVector L n) (ha : A2.a = a)
    (hv2 : A2.v ≠ 0) (S' : Submodule L (TensorPowerDetModel L n A2.m)) (hS' : S' ≤ GLOrbitSpan A2.k A2.v)
    (hst : ∀ g, ∀ y ∈ S', tensorPowerDetRep L n A2.m A2.k g y ∈ S') : S' = ⊥ ∨ S' = GLOrbitSpan A2.k A2.v := by
  set A1 : TensorLowestWeightVector L n := TensorLowestWeightVector.ofW W1 with hA1
  have hle : UpperTriangularPairOrbitSpan A1 A2 ≤ W1.S.prod (GLOrbitSpan A2.k A2.v) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, -, rfl⟩
    exact Submodule.mem_prod.2 ⟨W1.stab u _ W1.vS, tensorPowerDetRep_mem_OS _ _ u _ (self_mem_glOrbitSpan _ _)⟩
  have hkill : ∀ z ∈ UpperTriangularPairOrbitSpan A1 A2, psiL c A2 A2.v * psiL c A1 z.1 - psiL c A1 A1.v * psiL c A2 z.2 = 0 := by
    intro z hz
    refine Submodule.span_induction
      (p := fun z _ => psiL c A2 A2.v * psiL c A1 z.1 - psiL c A1 A1.v * psiL c A2 z.2 = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨u, hu, rfl⟩
      show psiL c A2 A2.v * psiL c A1 (tensorPowerDetRep L n A1.m A1.k u A1.v) -
        psiL c A1 A1.v * psiL c A2 (tensorPowerDetRep L n A2.m A2.k u A2.v) = 0
      rw [psi_up c hc A1 u hu, psi_up c hc A2 u hu, ha]
      ring
    · simp
    · intro y z _ _ hy hz
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      linear_combination hy + hz
    · intro r y _ hy
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      linear_combination r * hy
  have hv1 : psiL c A1 A1.v ≠ 0 := psi_ne c hp A1 W1.ne
  have k2 : ∀ y, ((0 : TensorPowerDetModel L n A1.m), y) ∈ UpperTriangularPairOrbitSpan A1 A2 → y = 0 := by
    intro y hy
    refine null c hc hp A2.k A2.v ((UpperTriangularPairOrbitSpan A1 A2).comap (LinearMap.inr L _ _)) (fun z hz => (hle hz).2) ?_ ?_ y hy
    · intro g z hz
      have := stab_all A1 A2 g _ hz
      simpa [Submodule.mem_comap, pr2] using this
    · intro z hz
      have := hkill _ hz
      simp only [LinearMap.inr_apply, map_zero, mul_zero, zero_sub, neg_eq_zero] at this
      exact (mul_eq_zero.1 this).resolve_left hv1
  have hsnd : GLOrbitSpan A2.k A2.v ≤ (UpperTriangularPairOrbitSpan A1 A2).map (LinearMap.snd L _ _) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, stab_all A1 A2 g _ (v_mem A1 A2), rfl⟩
  set T : Submodule L (TensorPowerDetModel L n A1.m) := ((UpperTriangularPairOrbitSpan A1 A2) ⊓ S'.comap (LinearMap.snd L _ _)).map (LinearMap.fst L _ _)
  have hTle : T ≤ W1.S := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hle hz.1).1
  have hTst : ∀ g, ∀ x ∈ T, tensorPowerDetRep L n W1.m W1.k g x ∈ T := by
    rintro g _ ⟨z, hz, rfl⟩
    refine ⟨pr2 A1 A2 g z, ⟨stab_all A1 A2 g z hz.1, ?_⟩, rfl⟩
    exact hst g _ hz.2
  rcases W1.irr T hTle hTst with h | h
  · left
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hsnd (hS' hy)
    have h1 : z.1 ∈ T := ⟨z, ⟨hz, hy⟩, rfl⟩
    rw [h] at h1
    have h1' : z.1 = 0 := (Submodule.mem_bot L).1 h1
    have : ((0 : TensorPowerDetModel L n A1.m), z.2) ∈ UpperTriangularPairOrbitSpan A1 A2 := by
      have e : z = ((0 : TensorPowerDetModel L n A1.m), z.2) := Prod.ext h1' rfl
      rw [← e]; exact hz
    exact (Submodule.mem_bot L).2 (k2 _ this)
  · right
    refine le_antisymm hS' (Submodule.span_le.2 ?_)
    have hx0 : A2.v ∈ S' := by
      have : W1.v ∈ T := by rw [h]; exact W1.vS
      obtain ⟨z, ⟨hz, hz2⟩, hz1⟩ := this
      have hd : (A1.v, A2.v) - z ∈ UpperTriangularPairOrbitSpan A1 A2 := sub_mem (v_mem A1 A2) hz
      have e : (A1.v, A2.v) - z = ((0 : TensorPowerDetModel L n A1.m), A2.v - z.2) := by
        refine Prod.ext ?_ rfl
        show A1.v - z.1 = 0
        rw [show z.1 = A1.v from hz1, sub_self]
      rw [e] at hd
      have := k2 _ hd
      rw [sub_eq_zero] at this
      rw [this]; exact hz2
    rintro _ ⟨g, rfl⟩
    exact hst g _ hx0

end ArtinGaloisProofs.LowestWeightTensorModel
