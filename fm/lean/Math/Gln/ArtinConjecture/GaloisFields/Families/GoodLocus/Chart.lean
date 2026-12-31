import Gln.ArtinConjecture.GaloisFields.Families.GoodLocus.PaddedMatrices
set_option autoImplicit false
open NumberField Filter Matrix Topology
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f7_74
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] {H : Type} (C : Cx D c H)

def Pred (h : H) (β : ℕ) (y : bT D c →+* L) : Prop := ∃ x ∈ C.GeneralizedEigenvectorsAtPoint y β, C.hY y h β *ᵥ x ∉ C.Bc y β

variable (y : bT D c →+* L) {A : Type} [CommRing A] (σ : bS D c →+* A) (yb : A →+* L) (r : ℕ → ℕ)

theorem levelwiseAlgebraMap_indS_eq_ind (X : Set ℕ) : levelwiseAlgebraMap D c (levelIndicator X) = ind X := by
  refine ext_at fun n => ?_
  rw [ind_at]
  show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (if n ∈ X then 1 else 0) = _
  split_ifs <;> simp

theorem rank_at (hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp σ) (hr : σ (levelIndicator {n | ∀ i, C.rk n i = r i}) = 1) (i : ℕ) :
    HasAttainedRank y (fun n => C.rk n i) ∧ rankAtPoint y (fun n => C.rk n i) = r i := by
  apply hasAttainedRank_of_ind_eq_one
  have h0 : y (ind {n | ∀ i, C.rk n i = r i}) = 1 := by
    rw [← levelwiseAlgebraMap_indS_eq_ind, show y (levelwiseAlgebraMap D c _) = yb (σ _) from RingHom.congr_fun hσ _, hr, map_one]
  rw [← h0]
  refine ev_congr y h0 fun n hn => ?_
  have hn' : ∀ i, C.rk n i = r i := hn
  rw [ind_at, ind_at, if_pos (show n ∈ {n | C.rk n i = r i} from hn' i), if_pos hn]

variable {r} (hrk : ∀ i, rankAtPoint y (fun n => C.rk n i) = r i)

def Phi {i j : ℕ} (X : Matrix (Fin (r i)) (Fin (r j)) A) :
    Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n j)) L :=
  (X.map yb).submatrix (finCongr (hrk i)) (finCongr (hrk j))

theorem phi_matS_eq_matY (hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp σ) {i j : ℕ}
    (M : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n j)) (LevelWeightDiamondAlgebra D c n)) :
    Phi C y yb hrk (matrixFamilyInAlgebra σ (r j) (r i) M) = matrixFamilyAtPoint y M := by
  ext a b
  rw [matY_apply]
  show yb (σ _) = _
  refine Eq.trans (RingHom.congr_fun hσ _).symm ?_
  show y (levelwiseAlgebraMap D c _) = _
  refine congrArg y (ext_at fun n => ?_)
  rw [pad_at]
  show algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (dite _ _ _) = _
  simp only [finCongr_apply, Fin.val_cast]
  split_ifs <;> first | rfl | exact map_zero _

theorem Phi_mul {i j k : ℕ} (X : Matrix (Fin (r i)) (Fin (r j)) A) (Y : Matrix (Fin (r j)) (Fin (r k)) A) :
    Phi C y yb hrk (X * Y) = Phi C y yb hrk X * Phi C y yb hrk Y := by
  simp only [Phi, Matrix.map_mul]
  exact (Matrix.submatrix_mul_equiv _ _ _ _ _).symm

theorem Phi_add {i j : ℕ} (X Y : Matrix (Fin (r i)) (Fin (r j)) A) :
    Phi C y yb hrk (X + Y) = Phi C y yb hrk X + Phi C y yb hrk Y := by
  ext a b
  exact map_add yb _ _

theorem Phi_sub {i j : ℕ} (X Y : Matrix (Fin (r i)) (Fin (r j)) A) :
    Phi C y yb hrk (X - Y) = Phi C y yb hrk X - Phi C y yb hrk Y := by
  ext a b
  exact map_sub yb _ _

theorem Phi_smul {i j : ℕ} (a : A) (X : Matrix (Fin (r i)) (Fin (r j)) A) :
    Phi C y yb hrk (a • X) = yb a • Phi C y yb hrk X := by
  ext u v
  exact map_mul yb _ _

theorem Phi_zero {i j : ℕ} : Phi C y yb hrk (0 : Matrix (Fin (r i)) (Fin (r j)) A) = 0 := by
  ext u v
  exact map_zero yb

theorem phi_opE_opT_comm_on_cohomology (hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp σ) (hR : RanksAttained y C) (e : List (bT D c × A)) (t : bT D c) {i : ℕ}
    {x : Fin (rankAtPoint y fun n => C.rk n i) → L} (hx : x ∈ C.CyclesAtPoint y i) :
    Eqv y C i (Phi C y yb hrk (C.opE σ r e i) *ᵥ (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) i) *ᵥ x))
      (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) i) *ᵥ (Phi C y yb hrk (C.opE σ r e i) *ᵥ x)) := by
  induction e with
  | nil =>
    simp only [Cx.opE, List.map_nil, List.sum_nil, Phi_zero, zero_mulVec, mulVec_zero]
    exact Eqv.refl _
  | cons p l ih =>
    have e1 : Phi C y yb hrk (C.opE σ r (p :: l) i) =
        yb p.2 • matrixFamilyAtPoint y (fun n => C.opT n (p.1.at n) i) + Phi C y yb hrk (C.opE σ r l i) := by
      rw [show C.opE σ r (p :: l) i = p.2 • matrixFamilyInAlgebra σ (r i) (r i) (fun n => C.opT n (p.1.at n) i) + C.opE σ r l i from
        List.sum_cons, Phi_add, Phi_smul, phi_matS_eq_matY C y σ yb hrk hσ]
    simp only [e1, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul]
    exact ((opT_comm_on_cohomology hR p.1 t hx).smul _).add ih

section main
variable {β : ℕ} {rD : ℕ → ℕ} (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) A)
  (f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) A) (g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) A) (e : List (bT D c × A))

def HeckeMatrixOnMinimalTerm (h : H) (β : ℕ) : Matrix (Fin (rD β)) (Fin (rD β)) A :=
  g β * matrixFamilyInAlgebra σ (r β) (r β) (fun n => C.opH n h β) * f β

theorem chart_main (hσ : y.comp (levelwiseAlgebraMap D c) = yb.comp σ) (hR : RanksAttained y C) (hrk : ∀ i, rankAtPoint y (fun n => C.rk n i) = r i)
    (hlow : ∀ i < β, rD i = 0)
    (hfd : matrixFamilyInAlgebra σ (r β) (r (β + 1)) (fun n => C.d n β) * f β = f (β + 1) * dD β)
    (hgd : ∀ i, dD i * g i = g (i + 1) * matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i))
    (hgf : ChainHomotopic dD (fun i => g i * f i) 1)
    (hfg : ChainHomotopic (fun i => matrixFamilyInAlgebra σ (r i) (r (i + 1)) (fun n => C.d n i)) (fun i => f i * g i) (C.opE σ r e))
    (hd0 : (dD β).map yb = 0)
    (hact : ∀ t : bT D c, (g β * matrixFamilyInAlgebra σ (r β) (r β) (fun n => C.opT n (t.at n) β) * f β).map yb =
      y t • (1 : Matrix (Fin (rD β)) (Fin (rD β)) L))
    (hdim : C.hdim y β = rD β) {h : H} {k : ℕ}
    (hh : ∀ n, ChainHomotopic (C.d n) (fun i => C.opH n h i * C.opH n h i) (fun i => ((B.p : LevelWeightDiamondAlgebra D c n) ^ k) • C.opH n h i)) :
    (Pred C h β y ↔ (HeckeMatrixOnMinimalTerm C σ f g h β).map yb ≠ 0) ∧
    (HeckeMatrixOnMinimalTerm C σ f g h β).map yb * (HeckeMatrixOnMinimalTerm C σ f g h β).map yb = (B.p : L) ^ k • (HeckeMatrixOnMinimalTerm C σ f g h β).map yb := by
  let F := ((f β).map yb).submatrix (finCongr (hrk β)) id
  let G := ((g β).map yb).submatrix id (finCongr (hrk β))
  have GF : G * F = 1 := by
    show _ * _ = _
    rw [Matrix.submatrix_mul_equiv, ← Matrix.map_mul, Matrix.submatrix_id_id]
    obtain ⟨hh', h0, h1⟩ := hgf
    have key : ((g β * f β - 1 : Matrix (Fin (rD β)) (Fin (rD β)) A)).map yb = 0 := by
      cases β with
      | zero =>
        change g 0 * f 0 - 1 = _ at h0
        rw [h0, Matrix.map_mul, hd0, Matrix.mul_zero]
      | succ j =>
        have hj := h1 j
        change g (j + 1) * f (j + 1) - 1 = _ at hj
        have : IsEmpty (Fin (rD j)) := by rw [hlow j (Nat.lt_succ_self j)]; infer_instance
        rw [hj, show dD j * hh' j = 0 from by ext a b; simp [Matrix.mul_apply],
          zero_add, Matrix.map_mul, hd0, Matrix.mul_zero]
    rw [Matrix.map_sub yb (map_sub yb), Matrix.map_one yb (map_zero yb) (map_one yb), sub_eq_zero] at key
    exact key
  have Gact : ∀ (M : ∀ n, Matrix (Fin (C.rk n β)) (Fin (C.rk n β)) (LevelWeightDiamondAlgebra D c n)),
      G * matrixFamilyAtPoint y M * F = (g β * matrixFamilyInAlgebra σ (r β) (r β) M * f β).map yb := by
    intro M
    rw [← phi_matS_eq_matY C y σ yb hrk hσ M]
    show _ * _ * _ = _
    simp only [Phi, F, G, Matrix.map_mul, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
  have FG : Phi C y yb hrk (f β * g β) = F * G := by
    ext a b
    show yb _ = _
    simp only [Matrix.mul_apply, map_sum, map_mul]
    rfl
  have GB : ∀ x ∈ C.Bc y β, G *ᵥ x = 0 := by
    cases β with
    | zero =>
      intro x hx
      obtain rfl : x = 0 := hx
      exact mulVec_zero _
    | succ j =>
      rintro x ⟨z, rfl⟩
      haveI : IsEmpty (Fin (rD j)) := by rw [hlow j (Nat.lt_succ_self j)]; infer_instance
      rw [Matrix.mulVecLin_apply, mulVec_mulVec, ← phi_matS_eq_matY C y σ yb hrk hσ]
      show (_ * _) *ᵥ z = 0
      rw [Phi, Matrix.submatrix_mul_equiv, ← Matrix.map_mul, ← hgd j]
      ext a
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have FZ : ∀ v, F *ᵥ v ∈ C.CyclesAtPoint y β := by
    intro v
    show matrixFamilyAtPoint y (fun n => C.d n β) *ᵥ (F *ᵥ v) = 0
    rw [mulVec_mulVec, ← phi_matS_eq_matY C y σ yb hrk hσ]
    show (_ * _) *ᵥ v = 0
    rw [Phi, Matrix.submatrix_mul_equiv, ← Matrix.map_mul, hfd, Matrix.map_mul, hd0, Matrix.mul_zero]
    ext a
    simp [Matrix.mulVec, dotProduct]
  have FGE : ∀ x ∈ C.CyclesAtPoint y β, Eqv y C β (F *ᵥ (G *ᵥ x)) (Phi C y yb hrk (C.opE σ r e β) *ᵥ x) := by
    intro x hx
    have hx' : matrixFamilyAtPoint y (fun n => C.d n β) *ᵥ x = 0 := hx
    obtain ⟨hh', h0, h1⟩ := hfg
    unfold Eqv
    rw [mulVec_mulVec, ← FG, ← sub_mulVec, ← Phi_sub]
    cases β with
    | zero =>
      rw [h0, Phi_mul, phi_matS_eq_matY C y σ yb hrk hσ, ← mulVec_mulVec, hx', mulVec_zero]
      exact Submodule.zero_mem _
    | succ j =>
      rw [h1 j, Phi_add, Phi_mul, Phi_mul, phi_matS_eq_matY C y σ yb hrk hσ, phi_matS_eq_matY C y σ yb hrk hσ, add_mulVec,
        ← mulVec_mulVec x (Phi C y yb hrk (hh' (j + 1))), hx', mulVec_zero, add_zero, ← mulVec_mulVec]
      exact ⟨_, rfl⟩
  have hEF : ∀ v, Eqv y C β (Phi C y yb hrk (C.opE σ r e β) *ᵥ (F *ᵥ v)) (F *ᵥ v) := by
    intro v
    have := FGE _ (FZ v)
    rw [mulVec_mulVec v G F, GF, one_mulVec] at this
    exact this.symm
  have TF : ∀ (t : bT D c) v, Eqv y C β (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) β) *ᵥ (F *ᵥ v)) (y t • (F *ᵥ v)) := by
    intro t v
    have hT : IsChainMapFamily (C := C) fun n i => C.opT n (t.at n) i := fun n => C.opT_isChain n _
    have h1 := FGE _ (chainMap_mulVec_mem_cocycles hR hT (FZ v))
    rw [mulVec_mulVec _ (matrixFamilyAtPoint y fun n => C.opT n (t.at n) β) F, mulVec_mulVec _ G, ← Matrix.mul_assoc, Gact, hact,
      smul_mulVec, one_mulVec, mulVec_smul] at h1
    have h3 := (phi_opE_opT_comm_on_cohomology C y σ yb hrk hσ hR e t (FZ v)).trans (chain_Eqv hR hT (hEF v))
    rw [mulVec_mulVec _ (matrixFamilyAtPoint y fun n => C.opT n (t.at n) β) F] at h3
    rw [mulVec_mulVec]
    exact (h1.trans h3).symm
  have hGE : ∀ x, x ∈ C.CyclesAtPoint y β → (∀ t, Eqv y C β (matrixFamilyAtPoint y (fun n => C.opT n (t.at n) β) *ᵥ x) (y t • x)) → x ∈ C.GeneralizedEigenvectorsAtPoint y β :=
    fun x hx hT => ⟨hx, fun t => ⟨1, by rw [pow_one, sub_mulVec, smul_mulVec, one_mulVec]; exact hT t⟩⟩
  have hBGE : ∀ x ∈ C.Bc y β, x ∈ C.GeneralizedEigenvectorsAtPoint y β :=
    fun x hx => ⟨mem_Zc_of_mem_Bc hR hx, fun t => ⟨0, by rw [pow_zero, one_mulVec]; exact hx⟩⟩
  have hspan : Submodule.span L (C.GeneralizedEigenvectorsAtPoint y β) = LinearMap.range F.mulVecLin ⊔ C.Bc y β := by
    have hle : LinearMap.range F.mulVecLin ⊔ C.Bc y β ≤ Submodule.span L (C.GeneralizedEigenvectorsAtPoint y β) := by
      refine sup_le ?_ fun x hx => Submodule.subset_span (hBGE x hx)
      rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span (hGE _ (FZ v) fun t => TF t v)
    have hinj : Function.Injective F.mulVecLin := by
      intro u v huv
      have := congrArg (G *ᵥ ·) huv
      simp only [Matrix.mulVecLin_apply, mulVec_mulVec, GF, one_mulVec] at this
      exact this
    have hinf : LinearMap.range F.mulVecLin ⊓ C.Bc y β = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨v, rfl⟩, hx⟩
      have := GB _ hx
      rw [Matrix.mulVecLin_apply, mulVec_mulVec, GF, one_mulVec] at this
      rw [this, map_zero]
      exact Submodule.zero_mem _
    have hr' : Module.finrank L (LinearMap.range F.mulVecLin) = rD β := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range F.mulVecLin) (C.Bc y β)
    rw [hinf, finrank_bot, hr'] at h2
    have h3 := Submodule.finrank_mono (le_sup_right.trans hle : C.Bc y β ≤ Submodule.span L (C.GeneralizedEigenvectorsAtPoint y β))
    unfold Cx.hdim at hdim
    exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm
  have hH : IsChainMapFamily (C := C) fun n i => C.opH n h i := fun n => C.opHc n h
  have HF : ∀ v, Eqv y C β (C.hY y h β *ᵥ (F *ᵥ v)) (F *ᵥ (G *ᵥ (C.hY y h β *ᵥ (F *ᵥ v)))) := by
    intro v
    have hz : C.hY y h β *ᵥ (F *ᵥ v) ∈ C.CyclesAtPoint y β := chainMap_mulVec_mem_cocycles hR hH (FZ v)
    have hmem : C.hY y h β *ᵥ (F *ᵥ v) ∈ LinearMap.range F.mulVecLin ⊔ C.Bc y β := by
      rw [← hspan]
      refine Submodule.subset_span (hGE _ hz fun t => ?_)
      have := (hY_opT_comm_on_cohomology hR h t (FZ v)).symm.trans (chain_Eqv hR hH (TF t v))
      rw [mulVec_smul] at this
      exact this
    obtain ⟨_, ⟨w, rfl⟩, b, hb, he⟩ := Submodule.mem_sup.1 hmem
    rw [← he, mulVec_add, GB _ hb, add_zero, Matrix.mulVecLin_apply, mulVec_mulVec w G F, GF, one_mulVec]
    simpa [Eqv] using hb
  have hM : ∀ v, (HeckeMatrixOnMinimalTerm C σ f g h β).map yb *ᵥ v = G *ᵥ (C.hY y h β *ᵥ (F *ᵥ v)) := by
    intro v
    rw [HeckeMatrixOnMinimalTerm, ← Gact, mulVec_mulVec, mulVec_mulVec]
    simp only [Matrix.mul_assoc, Cx.hY]
  refine ⟨⟨?_, fun hne => ?_⟩, ?_⟩
  · rintro ⟨x, hx, hxn⟩ h0
    apply hxn
    have hmem : x ∈ LinearMap.range F.mulVecLin ⊔ C.Bc y β := hspan ▸ Submodule.subset_span hx
    obtain ⟨_, ⟨u, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hmem
    have := HF u
    rw [← hM, h0, zero_mulVec, mulVec_zero, Eqv, sub_zero] at this
    rw [mulVec_add]
    exact (C.Bc y β).add_mem this (chainMap_mulVec_mem_coboundaries hR hH hb)
  · obtain ⟨v, hv⟩ : ∃ v, (HeckeMatrixOnMinimalTerm C σ f g h β).map yb *ᵥ v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Matrix.ext_of_mulVec_single fun a => by rw [hall, zero_mulVec])
    refine ⟨F *ᵥ v, hGE _ (FZ v) fun t => TF t v, fun hb => hv ?_⟩
    rw [hM, GB _ hb]
  · refine Matrix.ext_of_mulVec_single fun a => ?_
    rw [← mulVec_mulVec, smul_mulVec, hM (Pi.single a 1), hM]
    have h1 : Eqv y C β (C.hY y h β *ᵥ (F *ᵥ (G *ᵥ (C.hY y h β *ᵥ (F *ᵥ Pi.single a 1)))))
        ((B.p : L) ^ k • (C.hY y h β *ᵥ (F *ᵥ Pi.single a 1))) :=
      (chain_Eqv hR hH (HF _).symm).trans (hY_mul_self_eqv_pow_smul hR hh (FZ _))
    have := GB _ h1
    rw [mulVec_sub, sub_eq_zero] at this
    rw [this, mulVec_smul]

end main
end ArtinGaloisProofs.f7_74
end
