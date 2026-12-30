import Gln.ArtinConjecture.GaloisFields.Families.MinimalModels.ReductionOfComplexes
import Gln.ArtinConjecture.GaloisFields.Families.Statements.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam Matrix
open ArtinGaloisProofs.CochainHomotopyLifting
noncomputable section
namespace ArtinGaloisProofs.MinimalComplexReduction
variable {R' R : Type} [CommRing R'] [CommRing R]

theorem differential_matrixComplex_apply {rk : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (h : ∀ i, d (i + 1) * d i = 0)
    (i : ℕ) (x : (toCC rk d h).X i) : dd (toCC rk d h) i (i + 1) x = d i *ᵥ x := by
  simp only [dd, toCC, CochainComplex.of_d]
  rfl

theorem map_differential_mul_map_differential₂ {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R'} (q : R' →+* R)
    (h : ∀ i, d (i + 1) * d i = 0) : ∀ i, (d (i + 1)).map q * (d i).map q = 0 := fun i => by
  rw [← Matrix.map_mul, h, Matrix.map_zero _ (map_zero q)]

def matrixComplexReduction (q : R' →+* R) (hq : Function.Surjective q) (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R')
    (h : ∀ i, d (i + 1) * d i = 0) : Red q (toCC rk d h) (toCC rk (fun i => (d i).map q) (map_differential_mul_map_differential₂ q h)) where
  hq := hq
  π j := AddMonoidHom.mk' (fun (x : Fin (rk j) → R') => ((fun i => q (x i)) : Fin (rk j) → R))
    fun x y => funext fun i => map_add q (x i) (y i)
  smul j r x := funext fun i => map_mul q r _
  surj j y := ⟨fun i => Function.surjInv hq ((show Fin (rk j) → R from y) i),
    funext fun i => Function.surjInv_eq hq _⟩
  ker j x hx := by
    change Fin (rk j) → R' at x
    show x ∈ RingHom.ker q • (⊤ : Submodule R' (Fin (rk j) → R'))
    rw [pi_eq_sum_univ x]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (RingHom.mem_ker.2 (congrFun hx i)) Submodule.mem_top
  comm i j x := by
    by_cases hij : i + 1 = j
    · subst hij
      rw [differential_matrixComplex_apply, differential_matrixComplex_apply]
      funext a
      exact RingHom.map_mulVec q (d i) _ a
    · simp only [dd]
      rw [HomologicalComplex.shape _ _ _ (by simpa using hij), HomologicalComplex.shape _ _ _ (by simpa using hij)]
      exact funext fun a => map_zero q

theorem ev_toCCHom {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {h : ∀ i, d (i + 1) * d i = 0}
    (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) (ht : IsChain d t) (j : ℕ) (x : (toCC rk d h).X j) :
    ev (toCCHom rk d h t ht) j x = t j *ᵥ x := rfl

theorem isChain_map {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R'} (q : R' →+* R)
    {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R'} (ht : IsChain d t) :
    IsChain (fun i => (d i).map q) (fun i => (t i).map q) := fun i => by
  rw [← Matrix.map_mul, ← Matrix.map_mul, ht i]

theorem isReductionOfChainMap_matrixHom {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R'} (q : R' →+* R)
    (hq : Function.Surjective q) (h : ∀ i, d (i + 1) * d i = 0)
    (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R') (ht : IsChain d t) :
    IsReductionOfChainMap (matrixComplexReduction q hq rk d h) (matrixComplexReduction q hq rk d h) (toCCHom rk d h t ht)
      (toCCHom rk (fun i => (d i).map q) (map_differential_mul_map_differential₂ q h) (fun i => (t i).map q) (isChain_map q ht)) := fun j x => by
  rw [ev_toCCHom, ev_toCCHom]
  funext a
  exact RingHom.map_mulVec q (t j) _ a

theorem nice_matrixComplex_of_rank_eq_zero {rk : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (h : ∀ i, d (i + 1) * d i = 0)
    (m : ℕ) (hb : ∀ i, m < i → rk i = 0) : Nice (toCC rk d h) m := by
  refine ⟨fun j => ?_, fun j hj x => ?_⟩
  · show Module.Projective R (Fin (rk j) → R)
    infer_instance
  · change Fin (rk j) → R at x
    refine funext fun a => absurd a.isLt ?_
    simp [hb j hj]

section mat
variable {rk₁ rk₂ : ℕ → ℕ} {d₁ : ∀ i, Matrix (Fin (rk₁ (i + 1))) (Fin (rk₁ i)) R} {h₁ : ∀ i, d₁ (i + 1) * d₁ i = 0}
  {d₂ : ∀ i, Matrix (Fin (rk₂ (i + 1))) (Fin (rk₂ i)) R} {h₂ : ∀ i, d₂ (i + 1) * d₂ i = 0}

def mx (φ : toCC rk₁ d₁ h₁ ⟶ toCC rk₂ d₂ h₂) (i : ℕ) : Matrix (Fin (rk₂ i)) (Fin (rk₁ i)) R :=
  LinearMap.toMatrix' (show (Fin (rk₁ i) → R) →ₗ[R] (Fin (rk₂ i) → R) from ev φ i)

theorem ev_eq_mx_mulVec (φ : toCC rk₁ d₁ h₁ ⟶ toCC rk₂ d₂ h₂) (i : ℕ) (x : (toCC rk₁ d₁ h₁).X i) :
    ev φ i x = mx φ i *ᵥ x :=
  (LinearMap.toMatrix'_mulVec (show (Fin (rk₁ i) → R) →ₗ[R] (Fin (rk₂ i) → R) from ev φ i) x).symm

theorem differential_mul_chainMapMatrix (φ : toCC rk₁ d₁ h₁ ⟶ toCC rk₂ d₂ h₂) (i : ℕ) : d₂ i * mx φ i = mx φ (i + 1) * d₁ i := by
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (congrArg (d₂ i *ᵥ ·) (ev_eq_mx_mulVec φ i x).symm).trans ((differential_matrixComplex_apply d₂ h₂ i _).symm.trans
    ((ev_d φ i (i + 1) x).trans ((congrArg (ev φ (i + 1)) (differential_matrixComplex_apply d₁ h₁ i x)).trans (ev_eq_mx_mulVec φ (i + 1) _))))

def chainMapOfMatrices (G : ∀ i, Matrix (Fin (rk₂ i)) (Fin (rk₁ i)) R) (hG : ∀ i, d₂ i * G i = G (i + 1) * d₁ i) :
    toCC rk₁ d₁ h₁ ⟶ toCC rk₂ d₂ h₂ :=
  CochainComplex.ofHom (fun i => ModuleCat.ofHom (G i).mulVecLin)
    (fun i => by
      simp only [toCC, CochainComplex.of_d]
      rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, hG i])

theorem chainHomotopic_of_homotopic_of_eq_mulVec {t t' : ∀ i, Matrix (Fin (rk₁ i)) (Fin (rk₁ i)) R} {φ ψ : toCC rk₁ d₁ h₁ ⟶ toCC rk₁ d₁ h₁}
    (e : ∀ i x, ev φ i x = t i *ᵥ x) (e' : ∀ i x, ev ψ i x = t' i *ᵥ x) (H : Hq φ ψ) : ChainHomotopic d₁ t t' := by
  obtain ⟨k, hk⟩ := H
  let M : ∀ i, Matrix (Fin (rk₁ i)) (Fin (rk₁ (i + 1))) R := fun i =>
    LinearMap.toMatrix' (show (Fin (rk₁ (i + 1)) → R) →ₗ[R] (Fin (rk₁ i) → R) from k (i + 1))
  have hM : ∀ i x, k (i + 1) x = M i *ᵥ x := fun i x =>
    (LinearMap.toMatrix'_mulVec (show (Fin (rk₁ (i + 1)) → R) →ₗ[R] (Fin (rk₁ i) → R) from k (i + 1)) x).symm
  refine ⟨M, Matrix.ext_iff_mulVec.2 fun x => ?_, fun i => Matrix.ext_iff_mulVec.2 fun x => ?_⟩
  · have := (congrArg₂ (· - ·) (e 0 x) (e' 0 x)).symm.trans (hk 0 x)
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    refine this.trans ?_
    rw [show dd (toCC rk₁ d₁ h₁) (0 - 1) 0 (k 0 x) = 0 from d_self _ _, zero_add]
    exact (congrArg (k 1) (differential_matrixComplex_apply d₁ h₁ 0 x)).trans (hM 0 _)
  · have := (congrArg₂ (· - ·) (e (i + 1) x) (e' (i + 1) x)).symm.trans (hk (i + 1) x)
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine this.trans ?_
    congr 1
    · exact (differential_matrixComplex_apply d₁ h₁ i _).trans (congrArg (d₁ i *ᵥ ·) (hM i x))
    · exact (congrArg (k (i + 2)) (differential_matrixComplex_apply d₁ h₁ (i + 1) x)).trans (hM (i + 1) _)

theorem isUnit_of_chainHomotopic_one [IsLocalRing R] (hm : ∀ i a b, ¬ IsUnit (d₁ i a b))
    {t : ∀ i, Matrix (Fin (rk₁ i)) (Fin (rk₁ i)) R} (H : ChainHomotopic d₁ t (fun _ => 1)) (i : ℕ) : IsUnit (t i) := by
  obtain ⟨h, h0, hs⟩ := H
  let κ := IsLocalRing.residue R
  have hd : ∀ j, (d₁ j).map κ = 0 := fun j => by
    ext a b
    exact (IsLocalRing.residue_eq_zero_iff _).2 (hm j a b)
  have h1 : (t i - 1).map κ = 0 := by
    cases i with
    | zero => rw [h0, Matrix.map_mul, hd, Matrix.mul_zero]
    | succ j => rw [hs, Matrix.map_add _ (map_add κ), Matrix.map_mul, Matrix.map_mul, hd, hd, Matrix.mul_zero,
        Matrix.zero_mul, add_zero]
  have h2 : κ.mapMatrix (t i) = 1 := by
    have : κ.mapMatrix (t i - 1) = 0 := h1
    rwa [map_sub, map_one, sub_eq_zero] at this
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_of_map_unit κ _ ?_
  rw [RingHom.map_det, h2, Matrix.det_one]
  exact isUnit_one

theorem exists_iso (hloc : Subsingleton R ∨ IsLocalRing R) (hm₁ : ∀ i a b, ¬ IsUnit (d₁ i a b))
    (hm₂ : ∀ i a b, ¬ IsUnit (d₂ i a b)) (g : toCC rk₁ d₁ h₁ ⟶ toCC rk₂ d₂ h₂) (g' : toCC rk₂ d₂ h₂ ⟶ toCC rk₁ d₁ h₁)
    (e₁ : Hq (g ≫ g') (𝟙 _)) (e₂ : Hq (g' ≫ g) (𝟙 _)) :
    ∃ (G : ∀ i, Matrix (Fin (rk₂ i)) (Fin (rk₁ i)) R) (G' : ∀ i, Matrix (Fin (rk₁ i)) (Fin (rk₂ i)) R),
      (∀ i, G' i * G i = 1) ∧ (∀ i, G i * G' i = 1) ∧ (∀ i, d₂ i * G i = G (i + 1) * d₁ i) ∧
      ∀ (t₁ : ∀ i, Matrix (Fin (rk₁ i)) (Fin (rk₁ i)) R) (ht₁ : IsChain d₁ t₁)
        (t₂ : ∀ i, Matrix (Fin (rk₂ i)) (Fin (rk₂ i)) R) (ht₂ : IsChain d₂ t₂),
        Hq (g ≫ toCCHom rk₂ d₂ h₂ t₂ ht₂ ≫ g') (toCCHom rk₁ d₁ h₁ t₁ ht₁) →
          ChainHomotopic d₁ (fun i => G' i * t₂ i * G i) t₁ := by
  rcases hloc with hs | hl
  · have := hs
    exact ⟨fun _ => 0, fun _ => 0, fun i => Subsingleton.elim _ _, fun i => Subsingleton.elim _ _,
      fun i => Subsingleton.elim _ _, fun t₁ _ t₂ _ _ => ⟨fun _ => 0, Subsingleton.elim _ _, fun i => Subsingleton.elim _ _⟩⟩
  have k1 : ChainHomotopic d₁ (fun i => mx g' i * mx g i) (fun _ => 1) :=
    chainHomotopic_of_homotopic_of_eq_mulVec (fun i x => by rw [ev_comp, ev_eq_mx_mulVec, ev_eq_mx_mulVec]; exact Matrix.mulVec_mulVec _ _ _)
      (fun i x => (Matrix.one_mulVec _).symm) e₁
  have k2 : ChainHomotopic d₂ (fun i => mx g i * mx g' i) (fun _ => 1) :=
    chainHomotopic_of_homotopic_of_eq_mulVec (fun i x => by rw [ev_comp, ev_eq_mx_mulVec, ev_eq_mx_mulVec]; exact Matrix.mulVec_mulVec _ _ _)
      (fun i x => (Matrix.one_mulVec _).symm) e₂
  choose u hu using fun i => (isUnit_of_chainHomotopic_one hm₁ k1 i).exists_left_inv
  choose v hv using fun i => (isUnit_of_chainHomotopic_one hm₂ k2 i).exists_right_inv
  let G' := fun i => u i * mx g' i
  have l1 : ∀ i, G' i * mx g i = 1 := fun i => by rw [Matrix.mul_assoc]; exact hu i
  have l2 : ∀ i, mx g i * G' i = 1 := fun i => by
    have hR : mx g i * (mx g' i * v i) = 1 := by rw [← Matrix.mul_assoc]; exact hv i
    have : G' i = mx g' i * v i := by
      rw [← Matrix.mul_one (G' i), ← hR, ← Matrix.mul_assoc, l1, Matrix.one_mul]
    rw [this, hR]
  have hG' : ∀ i, d₁ i * G' i = G' (i + 1) * d₂ i := fun i => by
    calc d₁ i * G' i = (G' (i + 1) * mx g (i + 1)) * (d₁ i * G' i) := by rw [l1, Matrix.one_mul]
      _ = G' (i + 1) * ((mx g (i + 1) * d₁ i) * G' i) := by simp only [Matrix.mul_assoc]
      _ = G' (i + 1) * (d₂ i * (mx g i * G' i)) := by rw [← differential_mul_chainMapMatrix]; simp only [Matrix.mul_assoc]
      _ = G' (i + 1) * d₂ i := by rw [l2, Matrix.mul_one]
  refine ⟨mx g, G', l1, l2, differential_mul_chainMapMatrix g, fun t₁ ht₁ t₂ ht₂ H => ?_⟩
  let g₀ : toCC rk₂ d₂ h₂ ⟶ toCC rk₁ d₁ h₁ := chainMapOfMatrices G' hG'
  have hg₀ : g₀ ≫ g = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (ev_eq_mx_mulVec g i _).trans ((Matrix.mulVec_mulVec (show Fin (rk₂ i) → R from x) (mx g i) (G' i)).trans
      ((congrArg (fun M : Matrix (Fin (rk₂ i)) (Fin (rk₂ i)) R => M *ᵥ (show Fin (rk₂ i) → R from x)) (l2 i)).trans
        (Matrix.one_mulVec _)))
  have h0 : Hq g' g₀ := by
    have := e₁.whiskerL g₀
    rwa [← Category.assoc, hg₀, Category.id_comp, Category.comp_id] at this
  refine chainHomotopic_of_homotopic_of_eq_mulVec (φ := g ≫ toCCHom rk₂ d₂ h₂ t₂ ht₂ ≫ g₀) (fun i x => ?_) (ev_toCCHom t₁ ht₁)
    (((h0.symm.whiskerL _).whiskerL g).trans H)
  rw [ev_comp, ev_comp]
  change G' i *ᵥ (t₂ i *ᵥ ev g i x) = _
  exact (congrArg (fun y => G' i *ᵥ (t₂ i *ᵥ y)) (ev_eq_mx_mulVec g i x)).trans
    ((Matrix.mulVec_mulVec _ _ _).trans (Matrix.mulVec_mulVec _ _ _))

end mat

theorem not_isUnit_map [IsLocalRing R'] [Nontrivial R] (q : R' →+* R) (hq : Function.Surjective q) {x : R'}
    (hx : ¬ IsUnit x) : ¬ IsUnit (q x) := fun h => by
  obtain ⟨y, hy⟩ := hq ↑h.unit⁻¹
  have h1 : q (x * y - 1) = 0 := by rw [map_sub, map_mul, hy, map_one, h.mul_val_inv, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (x * y) with h2 | h2
  · exact hx (isUnit_of_mul_isUnit_left h2)
  · have h3 : IsUnit (q (-(x * y - 1))) := IsUnit.map q (by rwa [neg_sub])
    rw [map_neg, h1, neg_zero] at h3
    exact not_isUnit_zero h3

end ArtinGaloisProofs.MinimalComplexReduction
