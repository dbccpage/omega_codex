import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.FiniteSystems
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
set_option autoImplicit false
open scoped Classical Matrix
open ArtinGaloisProofs.ComplexRankBound (dL aL Bd sub_mem_boundaries_of_chainHomotopic)
noncomputable section
namespace ArtinGaloisProofs.f7_71
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {L : Type} [Field L]

section
variable (C : Cx D c H) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) (i : ℕ)

def Zn : Submodule L (Fin (C.rk n i) → L) := LinearMap.ker (dL C n g i).mulVecLin

theorem bd_le : Bd (dL C n g) i ≤ Zn C n g i := by
  cases i with
  | zero => exact bot_le
  | succ i =>
    rintro x ⟨z, rfl⟩
    rw [Zn, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, dL, dL,
      ← Matrix.map_mul, C.dd, Matrix.map_zero _ (map_zero g), Matrix.zero_mulVec]

theorem chain_ker {u : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)} (h : IsChain (C.d n) u) {x}
    (hx : x ∈ Zn C n g i) : (u i).map g *ᵥ x ∈ Zn C n g i := by
  rw [Zn, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [Matrix.mulVec_mulVec, dL, ← Matrix.map_mul, h i, Matrix.map_mul, ← Matrix.mulVec_mulVec]
  rw [dL] at hx
  rw [hx, Matrix.mulVec_zero]

theorem chain_bd {u : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)} (h : IsChain (C.d n) u) {x}
    (hx : x ∈ Bd (dL C n g) i) : (u i).map g *ᵥ x ∈ Bd (dL C n g) i := by
  cases i with
  | zero => simp only [Bd, Submodule.mem_bot] at hx ⊢; rw [hx, Matrix.mulVec_zero]
  | succ i =>
    obtain ⟨z, rfl⟩ := hx
    exact ⟨(u i).map g *ᵥ z, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, dL, ← Matrix.map_mul, h i]⟩

def nT (t : AbstractLevelHeckeAlgebra D c n) (a : L) : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) L :=
  (C.opT n t i).map g - a • 1

theorem nT_mulVec (t : AbstractLevelHeckeAlgebra D c n) (a : L) (x : Fin (C.rk n i) → L) :
    nT C n g i t a *ᵥ x = (C.opT n t i).map g *ᵥ x - a • x := by
  rw [nT, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem pow_ker (t : AbstractLevelHeckeAlgebra D c n) (a : L) (k : ℕ) {x} (hx : x ∈ Zn C n g i) : nT C n g i t a ^ k *ᵥ x ∈ Zn C n g i := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, nT_mulVec]
    exact sub_mem (chain_ker C n g i (C.opT_isChain n t) ih) (Submodule.smul_mem _ _ ih)

theorem pow_bd (t : AbstractLevelHeckeAlgebra D c n) (a : L) (k : ℕ) {x} (hx : x ∈ Bd (dL C n g) i) :
    nT C n g i t a ^ k *ᵥ x ∈ Bd (dL C n g) i := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, nT_mulVec]
    exact sub_mem (chain_bd C n g i (C.opT_isChain n t) ih) (Submodule.smul_mem _ _ ih)

def GEn (φ : AbstractLevelHeckeAlgebra D c n → L) : Submodule L (Fin (C.rk n i) → L) where
  carrier := {x | x ∈ Zn C n g i ∧ ∀ t, ∃ k, nT C n g i t (φ t) ^ k *ᵥ x ∈ Bd (dL C n g) i}
  zero_mem' := ⟨zero_mem _, fun t => ⟨0, by simp⟩⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, fun t => by
    obtain ⟨k, hk⟩ := hx.2 t
    obtain ⟨l, hl⟩ := hy.2 t
    refine ⟨k + l, ?_⟩
    rw [Matrix.mulVec_add]
    refine add_mem ?_ ?_
    · rw [add_comm, pow_add, ← Matrix.mulVec_mulVec]; exact pow_bd C n g i t _ l hk
    · rw [pow_add, ← Matrix.mulVec_mulVec]; exact pow_bd C n g i t _ k hl⟩
  smul_mem' := fun a x hx => ⟨Submodule.smul_mem _ a hx.1, fun t => by
    obtain ⟨k, hk⟩ := hx.2 t
    exact ⟨k, by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hk⟩⟩

theorem bd_ge (φ : AbstractLevelHeckeAlgebra D c n → L) : Bd (dL C n g) i ≤ GEn C n g i φ := fun x hx =>
  ⟨bd_le C n g i hx, fun t => ⟨0, by simpa using hx⟩⟩

theorem transport (φ φ' : AbstractLevelHeckeAlgebra D c n → L) {u : ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)}
    (hu : IsChain (C.d n) u)
    (h : ∀ t', ∃ t, φ' t' = φ t ∧ ∀ x ∈ Zn C n g i,
      (C.opT n t' i).map g *ᵥ ((u i).map g *ᵥ x) - (u i).map g *ᵥ ((C.opT n t i).map g *ᵥ x) ∈ Bd (dL C n g) i)
    {x} (hx : x ∈ GEn C n g i φ) : (u i).map g *ᵥ x ∈ GEn C n g i φ' := by
  refine ⟨chain_ker C n g i hu hx.1, fun t' => ?_⟩
  obtain ⟨t, e, ht⟩ := h t'
  obtain ⟨k, hk⟩ := hx.2 t
  have key : ∀ j, nT C n g i t' (φ' t') ^ j *ᵥ ((u i).map g *ᵥ x) -
      (u i).map g *ᵥ (nT C n g i t (φ t) ^ j *ᵥ x) ∈ Bd (dL C n g) i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hz := pow_ker C n g i t (φ t) j hx.1
      have h1 := pow_bd C n g i t' (φ' t') 1 ih
      rw [pow_one, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← pow_succ'] at h1
      have h2 := ht _ hz
      rw [pow_succ' (nT C n g i t (φ t)), ← Matrix.mulVec_mulVec, nT_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul]
      rw [nT_mulVec, e] at h1
      rw [e]
      convert add_mem h1 h2 using 1
      abel
  refine ⟨k, ?_⟩
  have := add_mem (key k) (chain_bd C n g i hu hk)
  rwa [sub_add_cancel] at this

theorem opH_mulVec_mem_genEigenvectors (φ : AbstractLevelHeckeAlgebra D c n → L) (h : H) {x} (hx : x ∈ GEn C n g i φ) :
    (C.opH n h i).map g *ᵥ x ∈ GEn C n g i φ :=
  transport C n g i φ φ (C.opHc n h) (fun t => ⟨t, rfl, fun y hy => by
    have := sub_mem_boundaries_of_chainHomotopic C n g i (C.operatorsCommuteHomotopic n h t) y hy
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at this
    simpa using Submodule.neg_mem _ this⟩) hx

end

section galois
variable (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (n : ℕ) (g : LevelWeightDiamondAlgebra D c n →+* L) (i : ℕ)

include hC

theorem g_mul {a b : AbsGaloisRat} (ha : GalK D a) (hb : GalK D b) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n (a * b) i).map g *ᵥ x - (C.opG n a i).map g *ᵥ ((C.opG n b i).map g *ᵥ x) ∈ Bd (dL C n g) i := by
  have := sub_mem_boundaries_of_chainHomotopic C n g i (hC.gmul a b ha hb n) x hx
  simpa only [Matrix.map_mul, ← Matrix.mulVec_mulVec] using this

theorem g_one {a : AbsGaloisRat} (ha : a ∈ DworkFamily.St.Gal D.K) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a i).map g *ᵥ x - x ∈ Bd (dL C n g) i := by
  have := sub_mem_boundaries_of_chainHomotopic C n g i (hC.gK a ha n) x hx
  simpa [Matrix.map_one] using this

theorem g_inv {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a i).map g *ᵥ ((C.opG n a⁻¹ i).map g *ᵥ x) - x ∈ Bd (dL C n g) i := by
  have h1 := g_mul C hC n g i ha (galK_inv ha) hx
  rw [mul_inv_cancel] at h1
  have := sub_mem (g_one C hC n g i (one_mem _) hx) h1
  convert this using 1
  abel

theorem g_inv' {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a⁻¹ i).map g *ᵥ ((C.opG n a i).map g *ᵥ x) - x ∈ Bd (dL C n g) i := by
  simpa only [inv_inv] using g_inv C hC n g i (galK_inv ha) hx

theorem g_T {a : AbsGaloisRat} (ha : GalK D a) (t : AbstractLevelHeckeAlgebra D c n) {x} (hx : x ∈ Zn C n g i) :
    (C.opG n a i).map g *ᵥ ((C.opT n t i).map g *ᵥ x) -
      (C.opT n (heckeGaloisAction n ha t) i).map g *ᵥ ((C.opG n a i).map g *ᵥ x) ∈ Bd (dL C n g) i := by
  let τ : bT D c := show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t
  have e : τ.at n = t := Pi.single_eq_same n t
  have := sub_mem_boundaries_of_chainHomotopic C n g i (hC.gT a ha τ _ (actRel_heckeGaloisAction ha τ) n) x hx
  simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec] at this
  change _ - (C.opT n (heckeGaloisAction n ha (τ.at n)) i).map g *ᵥ _ ∈ _ at this
  rwa [e] at this

theorem g_ge (φ : AbstractLevelHeckeAlgebra D c n → L) {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ GEn C n g i φ) :
    (C.opG n a i).map g *ᵥ x ∈ GEn C n g i (fun t => φ (heckeGaloisAction n (galK_inv ha) t)) := by
  refine transport C n g i φ _ (C.opGc n a) (fun t' => ⟨_, rfl, fun y hy => ?_⟩) hx
  have hz := chain_ker C n g i (C.opT_isChain n (heckeGaloisAction n (galK_inv ha) t')) hy
  have hay := chain_ker C n g i (C.opGc n a) hy
  have hTay := chain_ker C n g i (C.opT_isChain n t') hay
  have h1 := g_inv C hC n g i ha hTay
  have h2 := chain_bd C n g i (C.opGc n a) (g_T C hC n g i (galK_inv ha) t' hay)
  have h3 := chain_bd C n g i (C.opGc n a) (chain_bd C n g i (C.opT_isChain n (heckeGaloisAction n (galK_inv ha) t'))
    (g_inv' C hC n g i ha hy))
  rw [Matrix.mulVec_sub] at h2
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub] at h3
  convert add_mem (sub_mem h2 h1) h3 using 1
  abel

theorem g_bd {a : AbsGaloisRat} (ha : GalK D a) {x} (hx : x ∈ Zn C n g i)
    (h : (C.opG n a i).map g *ᵥ x ∈ Bd (dL C n g) i) : x ∈ Bd (dL C n g) i := by
  have := sub_mem (chain_bd C n g i (C.opGc n a⁻¹) h) (g_inv' C hC n g i ha hx)
  simpa using this

end galois

section point
variable (C : Cx D c H) (n : ℕ) (f : AbstractLevelHeckeAlgebra D c n →+* L)

abbrev g0 : LevelWeightDiamondAlgebra D c n →+* L := f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))

def eP (i : ℕ) : (Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m i) → L) ≃ₗ[L] (Fin (C.rk n i) → L) :=
  LinearEquiv.funCongrLeft L L (finCongr (ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval n f (fun m => C.rk m i)).symm)

theorem eP_matY_mulVec {i j : ℕ} (M : ∀ m, Matrix (Fin (C.rk m i)) (Fin (C.rk m j)) (LevelWeightDiamondAlgebra D c m))
    (x : Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m j) → L) :
    eP C n f i (matrixFamilyAtPoint (f.comp (prT D c n)) M *ᵥ x) = (M n).map (g0 n f) *ᵥ eP C n f j x := by
  ext a
  simp only [eP, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (finCongr (ArtinGaloisProofs.ComplexRankBound.rankAtPoint_comp_eval n f (fun m => C.rk m j))) _ _ fun b => ?_
  congr 1
  exact ArtinGaloisProofs.ComplexRankBound.matrixAtPoint_comp_eval n f M _ b a _ rfl rfl

theorem mem_Bc_iff_eP_mem_Bd {i : ℕ} (x) : x ∈ C.Bc (f.comp (prT D c n)) i ↔ eP C n f i x ∈ Bd (dL C n (g0 n f)) i := by
  cases i with
  | zero =>
    show x ∈ (⊥ : Submodule L _) ↔ eP C n f 0 x ∈ (⊥ : Submodule L _)
    simp
  | succ i =>
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨eP C n f i z, (eP_matY_mulVec C n f (fun m => C.d m i) z).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨(eP C n f i).symm z, (eP C n f (i + 1)).injective ?_⟩
      rw [← hz]
      exact (eP_matY_mulVec C n f (fun m => C.d m i) _).trans (by simp [dL])

theorem mem_Zy_iff_eP_mem_Zn {i : ℕ} (x) : x ∈ CyclesAtPoint₂ (f.comp (prT D c n)) C.rk C.d i ↔ eP C n f i x ∈ Zn C n (g0 n f) i := by
  rw [CyclesAtPoint₂, Zn, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  rw [← (eP C n f (i + 1)).map_eq_zero_iff, eP_matY_mulVec C n f (fun m => C.d m i)]
  rfl

theorem mem_GE_iff_eP_mem_GEn {i : ℕ} (x) : x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) i ↔ eP C n f i x ∈ GEn C n (g0 n f) i f := by
  have hp : ∀ (t : bT D c) (k : ℕ) x, eP C n f i
      (((matrixFamilyAtPoint (f.comp (prT D c n)) fun m => C.opT m (t.at m) i) - (f.comp (prT D c n)) t • (1 : Matrix _ _ L)) ^ k *ᵥ x) =
      nT C n (g0 n f) i (t.at n) (f (t.at n)) ^ k *ᵥ eP C n f i x := by
    intro t k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih, nT_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, map_sub, map_smul, eP_matY_mulVec C n f (fun m => C.opT m (t.at m) i)]
      rfl
  constructor
  · refine fun hx => ⟨(mem_Zy_iff_eP_mem_Zn C n f x).1 hx.1, fun t => ?_⟩
    let τ : bT D c := show bT D c from Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t
    have e : τ.at n = t := Pi.single_eq_same n t
    obtain ⟨k, hk⟩ := hx.2 τ
    refine ⟨k, ?_⟩
    have := (mem_Bc_iff_eP_mem_Bd C n f _).1 hk
    rwa [hp, e] at this
  · refine fun hx => ⟨(mem_Zy_iff_eP_mem_Zn C n f x).2 hx.1, fun t => ?_⟩
    obtain ⟨k, hk⟩ := hx.2 (t.at n)
    refine ⟨k, (mem_Bc_iff_eP_mem_Bd C n f _).2 ?_⟩
    rwa [hp]

theorem occurs_level_iff_exists_genEigenvector {i : ℕ} : C.OccursInDegree i (f.comp (prT D c n)) ↔
    ∃ x ∈ GEn C n (g0 n f) i f, x ∉ Bd (dL C n (g0 n f)) i := by
  constructor
  · rintro ⟨x, hx, hxB⟩
    exact ⟨eP C n f i x, (mem_GE_iff_eP_mem_GEn C n f x).1 hx, fun h => hxB ((mem_Bc_iff_eP_mem_Bd C n f x).2 h)⟩
  · rintro ⟨x, hx, hxB⟩
    refine ⟨(eP C n f i).symm x, (mem_GE_iff_eP_mem_GEn C n f _).2 ?_, fun h => hxB ?_⟩
    · simpa using hx
    · simpa using (mem_Bc_iff_eP_mem_Bd C n f _).1 h

end point

theorem g0_act {n : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* L) {a : AbsGaloisRat} (ha : GalK D a) : g0 n (f.comp (heckeGaloisAction n ha)) = g0 n f :=
  RingHom.ext fun s => congrArg f (heckeGaloisAction_algebraMap ha s)

theorem occurs_comp_heckeGaloisAction (C : Cx D c H) (hC : C.FamilyComplexHypotheses) {n i : ℕ} (f : AbstractLevelHeckeAlgebra D c n →+* L) {a : AbsGaloisRat} (ha : GalK D a)
    (h : C.OccursInDegree i (f.comp (prT D c n))) : C.OccursInDegree i ((f.comp (heckeGaloisAction n (galK_inv ha))).comp (prT D c n)) := by
  obtain ⟨x, hx, hxB⟩ := (occurs_level_iff_exists_genEigenvector C n f).1 h
  refine (occurs_level_iff_exists_genEigenvector C n (f.comp (heckeGaloisAction n (galK_inv ha)))).2 ?_
  rw [g0_act]
  exact ⟨_, g_ge C hC n (g0 n f) i f ha hx, fun h => hxB (g_bd C hC n (g0 n f) i ha hx.1 h)⟩

end ArtinGaloisProofs.f7_71
