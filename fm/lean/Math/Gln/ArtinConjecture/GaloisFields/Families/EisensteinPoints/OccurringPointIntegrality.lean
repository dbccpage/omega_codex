import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8E_7c
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)

section lin
variable {L V : Type} [Field L] [AddCommGroup V] [Module L V]

theorem pow_mem_of_inv (A : Module.End L V) (Bs : Submodule L V) (hAB : ∀ b ∈ Bs, A b ∈ Bs) (k : ℕ) :
    ∀ b ∈ Bs, (A ^ k) b ∈ Bs := by
  induction k with
  | zero => intro b hb; simpa using hb
  | succ k ih => intro b hb; rw [pow_succ', Module.End.mul_apply]; exact hAB _ (ih b hb)

theorem eig_eq (A A' : Module.End L V) (Z Bs : Submodule L V) (hAZ : ∀ z ∈ Z, A z ∈ Z)
    (hAB : ∀ b ∈ Bs, A b ∈ Bs) (hA'B : ∀ b ∈ Bs, A' b ∈ Bs) (hd : ∀ z ∈ Z, A z - A' z ∈ Bs)
    (x : V) (hxZ : x ∈ Z) (hxB : x ∉ Bs) (l l' : L) (k k' : ℕ)
    (h1 : ((A - l • 1) ^ k) x ∈ Bs) (h2 : ((A' - l' • 1) ^ k') x ∈ Bs) : l = l' := by
  have hP : ∀ j : ℕ, ((A - l' • 1 : Module.End L V) ^ j) x ∈ Z ∧
      ((A' - l' • 1 : Module.End L V) ^ j) x - ((A - l' • 1 : Module.End L V) ^ j) x ∈ Bs := by
    intro j
    induction j with
    | zero => simpa using hxZ
    | succ j ih =>
      obtain ⟨hz, hb⟩ := ih
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      refine ⟨?_, ?_⟩
      · simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        exact Z.sub_mem (hAZ _ hz) (Z.smul_mem _ hz)
      · have e : (A' - l' • 1) (((A' - l' • 1) ^ j) x) - (A - l' • 1) (((A - l' • 1) ^ j) x) =
            (A' - l' • 1) (((A' - l' • 1) ^ j) x - ((A - l' • 1) ^ j) x) - (A (((A - l' • 1) ^ j) x) - A' (((A - l' • 1) ^ j) x)) := by
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub]; abel
        rw [e]
        refine Bs.sub_mem ?_ (hd _ hz)
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
        exact Bs.sub_mem (hA'B _ hb) (Bs.smul_mem _ hb)
  have h2' : ((A - l' • 1) ^ k') x ∈ Bs := by
    have := Bs.sub_mem h2 (hP k').2
    simpa only [sub_sub_cancel] using this
  by_contra hne
  let Ab : Module.End L (V ⧸ Bs) := Bs.mapQ Bs A hAB
  have hq : ∀ (m : L) (j : ℕ) (v : V), ((Ab - m • 1) ^ j) (Bs.mkQ v) = Bs.mkQ (((A - m • 1) ^ j) v) := by
    intro m j
    induction j with
    | zero => intro v; simp
    | succ j ih =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      simp [Ab]
  have hx1 : Bs.mkQ x ∈ Ab.genEigenspace l k := by
    rw [Module.End.mem_genEigenspace_nat]
    rw [LinearMap.mem_ker, hq, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero Bs).2 h1
  have hx2 : Bs.mkQ x ∈ Ab.genEigenspace l' k' := by
    rw [Module.End.mem_genEigenspace_nat]
    rw [LinearMap.mem_ker, hq, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero Bs).2 h2'
  have hd' := Module.End.disjoint_genEigenspace Ab hne k k'
  have h0 : Bs.mkQ x = 0 := Submodule.disjoint_def.1 hd' _ hx1 hx2
  exact hxB ((Submodule.Quotient.mk_eq_zero Bs).1 h0)

end lin

section mat
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {L : Type} [Field L]

theorem y_ind (f : AbstractLevelHeckeAlgebra D c n →+* L) (A : Set ℕ) :
    (f.comp (prT D c n)) (ind A) = if n ∈ A then 1 else 0 := by
  show f (if n ∈ A then 1 else 0) = _
  split_ifs <;> simp

theorem rankAtPoint_comp_levelProj₂ (f : AbstractLevelHeckeAlgebra D c n →+* L) (rk : ℕ → ℕ) : rankAtPoint (f.comp (prT D c n)) rk = rk n := by
  unfold rankAtPoint
  have h : ∃ r, (f.comp (prT D c n)) (ind {m | rk m = r}) = 1 := ⟨rk n, by rw [y_ind]; simp⟩
  rw [dif_pos h, Nat.find_eq_iff]
  refine ⟨by rw [y_ind]; simp, fun r hr => ?_⟩
  rw [y_ind]
  have : rk n ≠ r := by omega
  simp [this]

theorem matrixAtPoint_comp_levelProj (f : AbstractLevelHeckeAlgebra D c n →+* L) {rk rk' : ℕ → ℕ} (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (LevelWeightDiamondAlgebra D c n)) :
    matrixFamilyAtPoint (f.comp (prT D c n)) M = ((M n).map (fun s => f (algebraMap _ _ s))).submatrix
      (finCongr (rankAtPoint_comp_levelProj₂ f rk')) (finCongr (rankAtPoint_comp_levelProj₂ f rk)) := by
  ext a b
  have ha : a.val < rk' n := (rankAtPoint_comp_levelProj₂ f rk') ▸ a.2
  have hb : b.val < rk n := (rankAtPoint_comp_levelProj₂ f rk) ▸ b.2
  simp only [Matrix.submatrix_apply, Matrix.map_apply]
  show f (if h : a.val < rk' n ∧ b.val < rk n then algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) (M n ⟨a, h.1⟩ ⟨b, h.2⟩) else 0) = _
  rw [dif_pos ⟨ha, hb⟩]
  rfl

end mat

section occ
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {L : Type} [Field L] {H : Type}

def LevelBoundaries (g : LevelWeightDiamondAlgebra D c n →+* L) (C : Cx D c H) : ∀ i : ℕ, Submodule L (Fin (C.rk n i) → L)
  | 0 => ⊥
  | j + 1 => LinearMap.range ((C.d n j).map g).mulVecLin

theorem submatrix_pow_equiv {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι ι L) (e : κ ≃ ι) (k : ℕ) : (X.submatrix e e) ^ k = (X ^ k).submatrix e e := by
  have h := map_pow (Matrix.reindexAlgEquiv L L e.symm) X k
  simpa [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply] using h.symm

theorem by_iff (f : AbstractLevelHeckeAlgebra D c n →+* L) (C : Cx D c H) (i : ℕ) (v : Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m i) → L) :
    v ∈ BoundariesAtPoint₂ (f.comp (prT D c n)) C.rk C.d i ↔
      v ∘ (finCongr (rankAtPoint_comp_levelProj₂ f fun m => C.rk m i)).symm ∈ LevelBoundaries (f.comp (algebraMap _ _)) C i := by
  cases i with
  | zero =>
    simp only [BoundariesAtPoint₂, LevelBoundaries, Submodule.mem_bot]
    constructor
    · rintro rfl; rfl
    · intro h; funext a
      have := congrFun h (finCongr (rankAtPoint_comp_levelProj₂ f fun m => C.rk m 0) a)
      simpa using this
  | succ j =>
    simp only [BoundariesAtPoint₂, LevelBoundaries, LinearMap.mem_range, Matrix.mulVecLin_apply]
    rw [matrixAtPoint_comp_levelProj]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨u ∘ (finCongr (rankAtPoint_comp_levelProj₂ f fun m => C.rk m j)).symm, ?_⟩
      rw [Matrix.submatrix_mulVec_equiv]
      funext a; simp [Function.comp]; rfl
    · rintro ⟨u, hu⟩
      refine ⟨u ∘ (finCongr (rankAtPoint_comp_levelProj₂ f fun m => C.rk m j)), ?_⟩
      rw [Matrix.submatrix_mulVec_equiv]
      funext a
      have := congrFun hu (finCongr (rankAtPoint_comp_levelProj₂ f fun m => C.rk m (j + 1)) a)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this ⊢
      convert this using 2
      all_goals rfl

end occ

section occ2
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {L : Type} [Field L] {H : Type}

theorem exists_generalizedEigenvector_of_occurs (f : AbstractLevelHeckeAlgebra D c n →+* L) (C : Cx D c H) (i : ℕ) (hocc : C.OccursInDegree i (f.comp (prT D c n))) :
    ∃ x : Fin (C.rk n i) → L, (C.d n i).map (f.comp (algebraMap _ _)) *ᵥ x = 0 ∧
      x ∉ LevelBoundaries (f.comp (algebraMap _ _)) C i ∧ ∀ t0 : AbstractLevelHeckeAlgebra D c n, ∃ k : ℕ,
        ((C.opT n t0 i).map (f.comp (algebraMap _ _)) - f t0 • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈
          LevelBoundaries (f.comp (algebraMap _ _)) C i := by
  obtain ⟨x, ⟨hxZ, hxE⟩, hxB⟩ := hocc
  set e := finCongr (rankAtPoint_comp_levelProj₂ f fun m => C.rk m i) with he
  refine ⟨x ∘ e.symm, ?_, ?_, ?_⟩
  · have hz : (matrixFamilyAtPoint (f.comp (prT D c n)) fun n => C.d n i) *ᵥ x = 0 := hxZ
    rw [matrixAtPoint_comp_levelProj, Matrix.submatrix_mulVec_equiv] at hz
    funext a
    have := congrFun hz ((finCongr (rankAtPoint_comp_levelProj₂ f fun m => C.rk m (i + 1))).symm a)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact this
  · rwa [← by_iff]
  · intro t0
    obtain ⟨k, hk⟩ := hxE (Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t0)
    refine ⟨k, ?_⟩
    rw [by_iff] at hk
    have h1 : (f.comp (prT D c n)) (Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t0) = f t0 := by
      show f (Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t0 n) = f t0
      rw [Pi.single_eq_same]
    have h2 : (matrixFamilyAtPoint (f.comp (prT D c n)) fun m => C.opT m (bT.at (D := D) (c := c) (Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t0) m) i) =
        ((C.opT n t0 i).map fun s => f (algebraMap _ _ s)).submatrix e e := by
      rw [matrixAtPoint_comp_levelProj]
      congr 3
      show Pi.single (M := fun m => AbstractLevelHeckeAlgebra D c m) n t0 n = t0
      rw [Pi.single_eq_same]
    rw [h1, h2, ← Matrix.submatrix_one_equiv e] at hk
    have h3 : (((C.opT n t0 i).map fun s => f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)).submatrix e e -
        f t0 • (1 : Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) L).submatrix e e) =
        (((C.opT n t0 i).map fun s => f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)) - f t0 • 1).submatrix e e := by
      ext a b; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
    rw [h3, submatrix_pow_equiv, Matrix.submatrix_mulVec_equiv] at hk
    convert hk using 1
    funext a; simp; rfl

end occ2

section occ3
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {L : Type} [Field L] {H : Type}

theorem mulVec_pow_eq {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι L) (l : L) (k : ℕ) (x : ι → L) :
    (M - l • (1 : Matrix ι ι L)) ^ k *ᵥ x = ((Matrix.toLin' M - l • 1) ^ k) x := by
  have : Matrix.toLinAlgEquiv' ((M - l • (1 : Matrix ι ι L)) ^ k) = (Matrix.toLin' M - l • 1) ^ k := by
    rw [map_pow, map_sub, map_smul, map_one]; rfl
  rw [← this]; rfl

theorem chain_map (g : LevelWeightDiamondAlgebra D c n →+* L) (C : Cx D c H) (t : AbstractLevelHeckeAlgebra D c n) (i : ℕ) :
    (C.d n i).map g * (C.opT n t i).map g = (C.opT n t (i + 1)).map g * (C.d n i).map g := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, C.opT_isChain n t i]

theorem inv_Z (g : LevelWeightDiamondAlgebra D c n →+* L) (C : Cx D c H) (t : AbstractLevelHeckeAlgebra D c n) (i : ℕ) (z : Fin (C.rk n i) → L)
    (hz : (C.d n i).map g *ᵥ z = 0) : (C.d n i).map g *ᵥ ((C.opT n t i).map g *ᵥ z) = 0 := by
  rw [Matrix.mulVec_mulVec, chain_map, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

theorem inv_B (g : LevelWeightDiamondAlgebra D c n →+* L) (C : Cx D c H) (t : AbstractLevelHeckeAlgebra D c n) (i : ℕ) (b : Fin (C.rk n i) → L)
    (hb : b ∈ LevelBoundaries g C i) : (C.opT n t i).map g *ᵥ b ∈ LevelBoundaries g C i := by
  cases i with
  | zero => simp only [LevelBoundaries, Submodule.mem_bot] at hb ⊢; rw [hb, Matrix.mulVec_zero]
  | succ j =>
    simp only [LevelBoundaries, LinearMap.mem_range, Matrix.mulVecLin_apply] at hb ⊢
    obtain ⟨u, rfl⟩ := hb
    exact ⟨(C.opT n t j).map g *ᵥ u, by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, chain_map]⟩

theorem opT_sub_mem_Bn_of_chainHomotopic (g : LevelWeightDiamondAlgebra D c n →+* L) (C : Cx D c H) (t t' : AbstractLevelHeckeAlgebra D c n) (hh : ChainHomotopic (C.d n) (C.opT n t) (C.opT n t'))
    (i : ℕ) (z : Fin (C.rk n i) → L) (hz : (C.d n i).map g *ᵥ z = 0) :
    (C.opT n t i).map g *ᵥ z - (C.opT n t' i).map g *ᵥ z ∈ LevelBoundaries g C i := by
  obtain ⟨h, h0, hs⟩ := hh
  rw [← Matrix.sub_mulVec]
  cases i with
  | zero =>
    simp only [LevelBoundaries, Submodule.mem_bot]
    have e := congrArg g.mapMatrix h0
    rw [map_sub] at e
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at e
    rw [e, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  | succ j =>
    simp only [LevelBoundaries, LinearMap.mem_range, Matrix.mulVecLin_apply]
    refine ⟨(h j).map g *ᵥ z, ?_⟩
    have e := congrArg g.mapMatrix (hs j)
    rw [map_sub, map_add] at e
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at e
    rw [e, Matrix.add_mulVec, ← Matrix.mulVec_mulVec z ((h (j + 1)).map g), hz, Matrix.mulVec_zero, add_zero,
      Matrix.mulVec_mulVec]

theorem eq_of_occurs_of_chainHomotopic (f : AbstractLevelHeckeAlgebra D c n →+* L) (C : Cx D c H) (i : ℕ) (hocc : C.OccursInDegree i (f.comp (prT D c n)))
    (t t' : AbstractLevelHeckeAlgebra D c n) (hh : ChainHomotopic (C.d n) (C.opT n t) (C.opT n t')) : f t = f t' := by
  obtain ⟨x, hxZ, hxB, hxE⟩ := exists_generalizedEigenvector_of_occurs f C i hocc
  set g := f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))
  obtain ⟨k, hk⟩ := hxE t
  obtain ⟨k', hk'⟩ := hxE t'
  rw [mulVec_pow_eq] at hk hk'
  refine eig_eq (Matrix.toLin' ((C.opT n t i).map g)) (Matrix.toLin' ((C.opT n t' i).map g))
    (LinearMap.ker (Matrix.toLin' ((C.d n i).map g))) (LevelBoundaries g C i) ?_ ?_ ?_ ?_ x ?_ hxB (f t) (f t') k k' hk hk'
  · intro z hz
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hz ⊢
    rw [Matrix.toLin'_apply]; exact inv_Z g C t i z hz
  · intro b hb; rw [Matrix.toLin'_apply]; exact inv_B g C t i b hb
  · intro b hb; rw [Matrix.toLin'_apply]; exact inv_B g C t' i b hb
  · intro z hz
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hz
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact opT_sub_mem_Bn_of_chainHomotopic g C t t' hh i z hz
  · rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact hxZ

end occ3

section integ
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {H : Type}

theorem eig_charpoly {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K)
    (Bs : Submodule K (ι → K)) (hMB : ∀ b ∈ Bs, M *ᵥ b ∈ Bs) (x : ι → K) (hxB : x ∉ Bs) (l : K) (k : ℕ)
    (h : (M - l • (1 : Matrix ι ι K)) ^ k *ᵥ x ∈ Bs) : M.charpoly.eval l = 0 := by
  by_contra hne
  rw [Matrix.eval_charpoly] at hne
  set N := M - l • (1 : Matrix ι ι K)
  have hN : N = -(Matrix.scalar ι l - M) := by
    simp [N, Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]
  have hu : IsUnit N := by
    rw [Matrix.isUnit_iff_isUnit_det, hN, Matrix.det_neg]
    exact (isUnit_neg_one.pow _).mul (isUnit_iff_ne_zero.2 hne)
  have hku : IsUnit (N ^ k) := hu.pow k
  have hinj : Function.Injective (N ^ k).mulVec := Matrix.mulVec_injective_iff_isUnit.2 hku
  have hNB : ∀ b ∈ Bs, N *ᵥ b ∈ Bs := by
    intro b hb
    simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Bs.sub_mem (hMB b hb) (Bs.smul_mem l hb)
  have hkB' : ∀ j : ℕ, ∀ b ∈ Bs, (N ^ j) *ᵥ b ∈ Bs := by
    intro j
    induction j with
    | zero => intro b hb; simpa using hb
    | succ j ih => intro b hb; rw [pow_succ, ← Matrix.mulVec_mulVec]; exact ih _ (hNB b hb)
  have hkB := hkB' k
  let T : Bs →ₗ[K] Bs := (Matrix.toLin' (N ^ k)).restrict (p := Bs) (q := Bs) (fun b hb => by
    rw [Matrix.toLin'_apply]; exact hkB b hb)
  have hTi : Function.Injective T := by
    intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simp only [T, LinearMap.restrict_apply, Matrix.toLin'_apply] at this
    exact hinj this
  have hTs : Function.Surjective T := LinearMap.injective_iff_surjective.1 hTi
  obtain ⟨b, hb⟩ := hTs ⟨_, h⟩
  have := congrArg Subtype.val hb
  simp only [T, LinearMap.restrict_apply, Matrix.toLin'_apply] at this
  have hbx := hinj this
  exact hxB (hbx ▸ b.2)

end integ

section integ2
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {H : Type}

theorem norm_root_le {K : Type} [NormedField K] [IsUltrametricDist K] (p : K[X]) (hm : p.Monic)
    (hc : ∀ i, ‖p.coeff i‖ ≤ 1) (l : K) (hl : p.eval l = 0) : ‖l‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  set d := p.natDegree with hd
  have hp : p.eval l = l ^ d + ∑ i ∈ Finset.range d, p.coeff i * l ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_comm]
  rw [hp] at hl
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [h0] at hl; simp at hl
  · have hb : ‖∑ i ∈ Finset.range d, p.coeff i * l ^ i‖ ≤ ‖l‖ ^ (d - 1) := by
      apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro i hi
      rw [norm_mul, norm_pow]
      have hi' : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
      calc ‖p.coeff i‖ * ‖l‖ ^ i ≤ 1 * ‖l‖ ^ i := by gcongr; exact hc i
        _ = ‖l‖ ^ i := one_mul _
        _ ≤ ‖l‖ ^ (d - 1) := pow_le_pow_right₀ h.le hi'
    have he : l ^ d = -∑ i ∈ Finset.range d, p.coeff i * l ^ i := eq_neg_of_add_eq_zero_left hl
    have h1 : ‖l‖ ^ d ≤ ‖l‖ ^ (d - 1) := by rw [← norm_pow, he, norm_neg]; exact hb
    have h2 : ‖l‖ ^ (d - 1) < ‖l‖ ^ d := pow_lt_pow_right₀ h (by omega)
    linarith

theorem norm_le_one_of_occurs_of_integral (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (C : Cx D c H) (i : ℕ) (hocc : C.OccursInDegree i (f.comp (prT D c n)))
    (hS : ∀ s, ‖f (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n) s)‖ ≤ 1) (t : AbstractLevelHeckeAlgebra D c n) : ‖f t‖ ≤ 1 := by
  obtain ⟨x, -, hxB, hxE⟩ := exists_generalizedEigenvector_of_occurs f C i hocc
  obtain ⟨k, hk⟩ := hxE t
  have h0 := eig_charpoly ((C.opT n t i).map (f.comp (algebraMap _ _))) (LevelBoundaries (f.comp (algebraMap _ _)) C i)
    (fun b hb => inv_B _ C t i b hb) x hxB (f t) k hk
  rw [Matrix.charpoly_map] at h0
  refine norm_root_le _ ((Matrix.charpoly_monic _).map _) (fun j => ?_) _ h0
  rw [Polynomial.coeff_map]; exact hS _

end integ2
end ArtinGaloisProofs.F8E_7c
