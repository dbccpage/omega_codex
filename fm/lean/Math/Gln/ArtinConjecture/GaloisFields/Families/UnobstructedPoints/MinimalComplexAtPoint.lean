import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.CohomologyOperators
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnobstructedNeighbours
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] {H : Type} {R : Type} [CommRing R]

structure Chart (C : Cx D c H) (y : bT D c →+* L) (σ : bS D c →+* R) (yb : R →+* L) (r : ℕ → ℕ)
    (e : List (bT D c × R)) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (rD : ℕ → ℕ)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R) (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R)
    (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R) : Prop where
  hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp σ
  pat : C.HasRankPattern σ r
  hfd : ∀ i, C.baseChangedDifferential σ r i * f i = f (i + 1) * dD i
  hgd : ∀ i, dD i * g i = g (i + 1) * C.baseChangedDifferential σ r i
  hgf : ChainHomotopic dD (fun i => g i * f i) 1
  hfg : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => f i * g i) Ep
  chE : IsChain (C.baseChangedDifferential σ r) Ep
  idE : ∀ i, Ep i * Ep i = Ep i
  hE : ChainHomotopic (C.baseChangedDifferential σ r) Ep (C.opE σ r e)
  hT : ∀ t : bT D c, ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * C.tR σ r t i) (fun i => C.tR σ r t i * Ep i)
  hH : ∀ h : H, ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * C.hR σ r h i) (fun i => C.hR σ r h i * Ep i)
  hG : ∀ γ, GalK D γ → ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * C.gR σ r γ i) (fun i => C.gR σ r γ i * Ep i)
  ne : (e.map fun p => yb p.2 * y p.1).sum ≠ 0

namespace Chart
variable {C : Cx D c H} {y : bT D c →+* L} {σ : bS D c →+* R} {yb : R →+* L} {r : ℕ → ℕ}
  {e : List (bT D c × R)} {Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} {rD : ℕ → ℕ}
  {dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R} {f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R}
  {g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R}
variable (K : Chart C y σ yb r e Ep rD dD f g)
include K

theorem hrk (i : ℕ) : rankAtPoint y (fun n => C.rk n i) = r i := (rank_at C y σ yb r K.hσ K.pat i).2

theorem hR : RanksAttained y C := fun i => (rank_at C y σ yb r K.hσ K.pat i).1

def F (i : ℕ) : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rD i)) L :=
  ((f i).map yb).submatrix (finCongr (K.hrk i)) id

def G (i : ℕ) : Matrix (Fin (rD i)) (Fin (rankAtPoint y fun n => C.rk n i)) L :=
  ((g i).map yb).submatrix id (finCongr (K.hrk i))

def P {i j : ℕ} (X : Matrix (Fin (r i)) (Fin (r j)) R) := Phi C y yb K.hrk X

def E (i : ℕ) : DegreeSquareMatrix C y i := K.P (Ep i)

def Tr (i : ℕ) (T : DegreeSquareMatrix C y i) : Matrix (Fin (rD i)) (Fin (rD i)) L := K.G i * T * K.F i

theorem toPoint_specializedMatrix_eq_matrixAtPoint {i j : ℕ} (M : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n j)) (LevelWeightDiamondAlgebra D c n)) :
    K.P (matrixFamilyInAlgebra σ (r j) (r i) M) = matrixFamilyAtPoint y M := phi_matS_eq_matY C y σ yb K.hrk K.hσ M

theorem P_d (i : ℕ) : K.P (C.baseChangedDifferential σ r i) = matrixFamilyAtPoint y fun n => C.d n i := K.toPoint_specializedMatrix_eq_matrixAtPoint _

theorem P_mul {i j k : ℕ} (X : Matrix (Fin (r i)) (Fin (r j)) R) (Y : Matrix (Fin (r j)) (Fin (r k)) R) :
    K.P (X * Y) = K.P X * K.P Y := Phi_mul C y yb K.hrk X Y

theorem P_fg (i : ℕ) : K.P (f i * g i) = K.F i * K.G i := by
  ext a b
  show yb _ = _
  simp only [Matrix.mul_apply, map_sum, map_mul]
  rfl

theorem Tr_P (i : ℕ) (X : Matrix (Fin (r i)) (Fin (r i)) R) : K.Tr i (K.P X) = (g i * X * f i).map yb := by
  show _ * _ * _ = _
  simp only [P, Phi, F, G, Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem dF (i : ℕ) : (matrixFamilyAtPoint y fun n => C.d n i) * K.F i = K.F (i + 1) * (dD i).map yb := by
  have h1 : (matrixFamilyAtPoint y fun n => C.d n i) * K.F i = ((C.baseChangedDifferential σ r i * f i).map yb).submatrix (finCongr (K.hrk (i + 1))) id := by
    rw [← K.P_d i]
    simp only [P, Phi, F, Matrix.map_mul, Matrix.submatrix_mul_equiv]
  rw [h1, K.hfd i]
  ext a b
  simp [F, Matrix.mul_apply]

theorem dG (i : ℕ) : (dD i).map yb * K.G i = K.G (i + 1) * matrixFamilyAtPoint y fun n => C.d n i := by
  have h1 : (K.G (i + 1) * matrixFamilyAtPoint y fun n => C.d n i) =
      ((g (i + 1) * C.baseChangedDifferential σ r i).map yb).submatrix id (finCongr (K.hrk i)) := by
    rw [← K.P_d i]
    simp only [P, Phi, G, Matrix.map_mul, Matrix.submatrix_mul_equiv]
  rw [h1, ← K.hgd i]
  ext a b
  simp [G, Matrix.mul_apply]

theorem FZ {i : ℕ} {v : Fin (rD i) → L} (hv : (dD i).map yb *ᵥ v = 0) : K.F i *ᵥ v ∈ C.CyclesAtPoint y i := by
  show (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ _ = 0
  rw [mulVec_mulVec, K.dF, ← mulVec_mulVec, hv, mulVec_zero]

theorem proj_cycle_mem_ker {i : ℕ} {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    (dD i).map yb *ᵥ (K.G i *ᵥ x) = 0 := by
  have hx' : (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ x = 0 := hx
  rw [mulVec_mulVec, K.dG, ← mulVec_mulVec, hx', mulVec_zero]

variable {i : ℕ}

theorem proj_boundary_eq_zero (hB : ∀ j, j + 1 = i → (dD j).map yb = 0) {x : Fin (rankAtPoint y fun n => C.rk n i) → L}
    (hx : x ∈ C.Bc y i) : K.G i *ᵥ x = 0 := by
  cases i with
  | zero =>
    obtain rfl : x = 0 := hx
    exact mulVec_zero _
  | succ j =>
    obtain ⟨z, rfl⟩ := hx
    rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← K.dG, hB j rfl, Matrix.zero_mul, zero_mulVec]

theorem G_eqv (hB : ∀ j, j + 1 = i → (dD j).map yb = 0) {u v : Fin (rankAtPoint y fun n => C.rk n i) → L}
    (h : Eqv y C i u v) : K.G i *ᵥ u = K.G i *ᵥ v := by
  have := K.proj_boundary_eq_zero hB h
  rwa [mulVec_sub, sub_eq_zero] at this

theorem proj_incl_eq_self (hB : ∀ j, j + 1 = i → (dD j).map yb = 0) {v : Fin (rD i) → L} (hv : (dD i).map yb *ᵥ v = 0) :
    K.G i *ᵥ (K.F i *ᵥ v) = v := by
  have e1 : K.G i * K.F i = (g i * f i).map yb := by
    simp only [F, G, Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  obtain ⟨hh, h0, h1⟩ := K.hgf
  have key : ((g i * f i - 1).map yb) *ᵥ v = 0 := by
    cases i with
    | zero =>
      change g 0 * f 0 - 1 = _ at h0
      rw [h0, Matrix.map_mul, ← mulVec_mulVec, hv, mulVec_zero]
    | succ j =>
      have hj := h1 j
      change g (j + 1) * f (j + 1) - 1 = _ at hj
      rw [hj, Matrix.map_add yb (map_add yb), add_mulVec, Matrix.map_mul, Matrix.map_mul, hB j rfl, Matrix.zero_mul,
        zero_mulVec, zero_add, ← mulVec_mulVec, hv, mulVec_zero]
  rw [Matrix.map_sub yb (map_sub yb), Matrix.map_one yb (map_zero yb) (map_one yb), sub_mulVec, one_mulVec,
    sub_eq_zero, ← e1] at key
  rwa [mulVec_mulVec]

theorem eqv_P_mulVec_of_chainHomotopic {T U : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (h : ChainHomotopic (C.baseChangedDifferential σ r) T U)
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (K.P (T i) *ᵥ x) (K.P (U i) *ᵥ x) := by
  obtain ⟨hh, h0, h1⟩ := h
  have hx' : (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ x = 0 := hx
  unfold Eqv
  rw [← sub_mulVec, show K.P (T i) - K.P (U i) = K.P (T i - U i) from (Phi_sub C y yb K.hrk _ _).symm]
  cases i with
  | zero =>
    rw [h0, K.P_mul, K.P_d, ← mulVec_mulVec, hx', mulVec_zero]
    exact Submodule.zero_mem _
  | succ j =>
    rw [h1 j, show K.P (C.baseChangedDifferential σ r j * hh j + hh (j + 1) * C.baseChangedDifferential σ r (j + 1)) = _ from Phi_add C y yb K.hrk _ _,
      add_mulVec]
    change (K.P (C.baseChangedDifferential σ r j * hh j) *ᵥ x + K.P (hh (j + 1) * C.baseChangedDifferential σ r (j + 1)) *ᵥ x) ∈ _
    rw [K.P_mul, K.P_mul, K.P_d, K.P_d, ← mulVec_mulVec, ← mulVec_mulVec, hx', mulVec_zero, add_zero]
    exact ⟨_, rfl⟩

theorem incl_proj_equiv_idempotent {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (K.F i *ᵥ (K.G i *ᵥ x)) (K.E i *ᵥ x) := by
  rw [mulVec_mulVec, ← K.P_fg]
  exact K.eqv_P_mulVec_of_chainHomotopic K.hfg hx

theorem commuteOnCohomology_of_chainHomotopic (M : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n))
    (X : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) (hX : X i = matrixFamilyInAlgebra σ (r i) (r i) M)
    (h : ChainHomotopic (C.baseChangedDifferential σ r) (fun i => Ep i * X i) (fun i => X i * Ep i)) : CommuteOnCohomology C y i (K.E i) (matrixFamilyAtPoint y M) := by
  intro x hx
  have := K.eqv_P_mulVec_of_chainHomotopic h hx
  simp only [K.P_mul, hX, K.toPoint_specializedMatrix_eq_matrixAtPoint, ← mulVec_mulVec] at this
  exact this

theorem nice_E (i : ℕ) : Nice C y i (K.E i) := by
  have hc : ∀ j, (matrixFamilyAtPoint y fun n => C.d n j) * K.E j = K.E (j + 1) * matrixFamilyAtPoint y fun n => C.d n j := fun j => by
    rw [E, E, ← K.P_d, ← K.P_mul, ← K.P_mul, K.chE j]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ x = 0 := hx
    show (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ _ = 0
    rw [mulVec_mulVec, hc, ← mulVec_mulVec, hx', mulVec_zero]
  · cases i with
    | zero =>
      obtain rfl : x = 0 := hx
      rw [mulVec_zero]
      exact Submodule.zero_mem _
    | succ j =>
      obtain ⟨z, rfl⟩ := hx
      refine ⟨K.E j *ᵥ z, ?_⟩
      simp only [Matrix.mulVecLin_apply, mulVec_mulVec, hc]

theorem commuteOnCohomology_idempotent_heckeAlgebra (t : bT D c) : CommuteOnCohomology C y i (K.E i) (tY C y t i) :=
  K.commuteOnCohomology_of_chainHomotopic _ (fun i => C.tR σ r t i) rfl (K.hT t)

theorem commuteOnCohomology_idempotent_operator (h : H) : CommuteOnCohomology C y i (K.E i) (C.hY y h i) := K.commuteOnCohomology_of_chainHomotopic _ (fun i => C.hR σ r h i) rfl (K.hH h)

theorem commuteOnCohomology_idempotent_galois (γ : AbsGaloisRat) (hγ : GalK D γ) : CommuteOnCohomology C y i (K.E i) (C.galoisMatrixAtPoint y γ i) :=
  K.commuteOnCohomology_of_chainHomotopic _ (fun i => C.gR σ r γ i) rfl (K.hG γ hγ)

theorem fix {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.GeneralizedEigenvectorsAtPoint y i) : Eqv y C i x (K.E i *ᵥ x) := by
  refine ge_fix K.hR (K.nice_E i) (by rw [E, ← K.P_mul, K.idE]) (fun t => K.commuteOnCohomology_idempotent_heckeAlgebra t)
    (e.map fun p => (p.1, yb p.2)) (fun z hz => ?_) ?_ hx
  · have hsum : ∀ l : List (bT D c × R), K.P (C.opE σ r l i) = heckeListOperatorAtPoint C y (l.map fun p => (p.1, yb p.2)) i := by
      intro l
      induction l with
      | nil => simp [Cx.opE, heckeListOperatorAtPoint, P, Phi_zero]
      | cons p l ih =>
        rw [show C.opE σ r (p :: l) i = p.2 • matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (p.1.at n) i) + C.opE σ r l i from
          List.sum_cons]
        simp only [P, Phi_add, Phi_smul, phi_matS_eq_matY C y σ yb K.hrk K.hσ] at ih ⊢
        rw [ih]
        rfl
    rw [← hsum]
    exact K.eqv_P_mulVec_of_chainHomotopic K.hE hz
  · rw [List.map_map]
    exact K.ne

def Good (i : ℕ) (T : DegreeSquareMatrix C y i) : Prop := Nice C y i T ∧ CommuteOnCohomology C y i (K.E i) T

theorem key (hB : ∀ j, j + 1 = i → (dD j).map yb = 0) {T : DegreeSquareMatrix C y i} (hT : K.Good i T)
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    K.G i *ᵥ (T *ᵥ x) = K.Tr i T *ᵥ (K.G i *ᵥ x) := by
  have h1 : K.G i *ᵥ (T *ᵥ x) = K.G i *ᵥ (K.E i *ᵥ (T *ᵥ x)) := by
    conv_lhs => rw [← K.proj_incl_eq_self hB (K.proj_cycle_mem_ker (hT.1.1 x hx))]
    exact K.G_eqv hB (K.incl_proj_equiv_idempotent (hT.1.1 x hx))
  rw [h1, K.G_eqv hB (hT.2 x hx), K.G_eqv hB (hT.1.eqv (K.incl_proj_equiv_idempotent hx).symm)]
  simp only [Tr, mulVec_mulVec, Matrix.mul_assoc]

theorem mem_boundaries_of_fixed_of_mulVec_eq_zero {x : Fin (rankAtPoint y fun n => C.rk n i) → L}
    (hz : x ∈ C.CyclesAtPoint y i) (hf : Eqv y C i x (K.E i *ᵥ x)) (h0 : K.G i *ᵥ x = 0) : x ∈ C.Bc y i := by
  have h := hf.trans (K.incl_proj_equiv_idempotent hz).symm
  rwa [Eqv, h0, mulVec_zero, sub_zero] at h

theorem fix_map {T : DegreeSquareMatrix C y i} (hT : K.Good i T) {x : Fin (rankAtPoint y fun n => C.rk n i) → L}
    (hz : x ∈ C.CyclesAtPoint y i) (hf : Eqv y C i x (K.E i *ᵥ x)) : Eqv y C i (T *ᵥ x) (K.E i *ᵥ (T *ᵥ x)) :=
  (hT.1.eqv hf).trans (hT.2 x hz).symm

abbrev gen (C : Cx D c H) (y : bT D c →+* L) (i : ℕ) : H ⊕ {g : AbsGaloisRat // GalK D g} → DegreeSquareMatrix C y i :=
  Sum.elim (fun h => C.hY y h i) (fun g => C.galoisMatrixAtPoint y g.1 i)

theorem good_lift (Q : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g})) :
    K.Good i (FreeAlgebra.lift L (gen C y i) Q) := by
  induction Q using FreeAlgebra.induction with
  | grade0 a => rw [AlgHom.commutes]; exact ⟨nice_algebraMap a, commuteOnCohomology_algebraMap a⟩
  | grade1 x =>
    rw [FreeAlgebra.lift_ι_apply]
    cases x with
    | inl h => exact ⟨preservesCycles_of_chainMap K.hR (S := fun n i => C.opH n h i) (fun n => C.opHc n h) i, K.commuteOnCohomology_idempotent_operator h⟩
    | inr g => exact ⟨preservesCycles_of_chainMap K.hR (S := fun n i => C.opG n g.1 i) (fun n => C.opGc n g.1) i, K.commuteOnCohomology_idempotent_galois g.1 g.2⟩
  | mul a b ha hb => rw [map_mul]; exact ⟨ha.1.mul hb.1, CommuteOnCohomology.mul ha.1 hb.1 ha.2 hb.2⟩
  | add a b ha hb => rw [map_add]; exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩

theorem Tr_mul (hB : ∀ j, j + 1 = i → (dD j).map yb = 0) (hd : (dD i).map yb = 0) {T U : DegreeSquareMatrix C y i}
    (hT : K.Good i T) (hU : K.Good i U) : K.Tr i (T * U) = K.Tr i T * K.Tr i U := by
  refine Matrix.ext_of_mulVec_single fun a => ?_
  have hz : K.F i *ᵥ Pi.single a 1 ∈ C.CyclesAtPoint y i := K.FZ (by rw [hd, zero_mulVec])
  have h := K.key hB hT (hU.1.1 _ hz)
  simp only [Tr, mulVec_mulVec, Matrix.mul_assoc] at h ⊢
  exact h

theorem key_poly (hB : ∀ j, j + 1 = i → (dD j).map yb = 0) {T : DegreeSquareMatrix C y i} (hT : K.Good i T) (Q : Polynomial L)
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    K.G i *ᵥ (Polynomial.aeval T Q *ᵥ x) = Polynomial.aeval (K.Tr i T) Q *ᵥ (K.G i *ᵥ x) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mulVec, mulVec_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, smul_mulVec, mulVec_smul]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec, K.key hB hT ((hT.1.pow n).1 x hx), ih]
      simp only [mulVec_mulVec, Matrix.mul_assoc]

abbrev generatorMatricesOverBase (C : Cx D c H) (σ : bS D c →+* R) (r : ℕ → ℕ) (i : ℕ) :
    H ⊕ {g : AbsGaloisRat // GalK D g} → Matrix (Fin (r i)) (Fin (r i)) R :=
  Sum.elim (fun h => C.hR σ r h i) (fun g => C.gR σ r g.1 i)

theorem exists_lift (a : FreeAlgebra R (H ⊕ {g : AbsGaloisRat // GalK D g})) :
    ∃ Q : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g}),
      ∀ i, K.P (FreeAlgebra.lift R (generatorMatricesOverBase C σ r i) a) = FreeAlgebra.lift L (gen C y i) Q := by
  induction a using FreeAlgebra.induction with
  | grade0 s =>
    refine ⟨algebraMap L _ (yb s), fun i => ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      P, Phi_smul]
    simp [Phi, Matrix.map_one yb (map_zero yb) (map_one yb)]
  | grade1 x =>
    refine ⟨FreeAlgebra.ι L x, fun i => ?_⟩
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    cases x <;> exact K.toPoint_specializedMatrix_eq_matrixAtPoint _
  | mul a b ha hb =>
    obtain ⟨Q, hQ⟩ := ha
    obtain ⟨Q', hQ'⟩ := hb
    exact ⟨Q * Q', fun i => by rw [map_mul, map_mul, K.P_mul, hQ, hQ']⟩
  | add a b ha hb =>
    obtain ⟨Q, hQ⟩ := ha
    obtain ⟨Q', hQ'⟩ := hb
    exact ⟨Q + Q', fun i => by rw [map_add, map_add, ← hQ, ← hQ']; exact Phi_add C y yb K.hrk _ _⟩

end Chart
end ArtinGaloisProofs.UnobstructedNeighbours
end
