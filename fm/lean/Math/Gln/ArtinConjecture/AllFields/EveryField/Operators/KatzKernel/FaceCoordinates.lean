import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.BlockMatrices
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.KroneckerLocalityDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.EF.Op.KatzKernel
open Ch ArtinAllFields.Cx KernelFaceDefs KernelFaces Bd.Loc
open Kron (sumVec directSumGL sumLinearVertex)
open Zeta (homSpaceRep homVertex)
open Zeta.RankOneMeasure (toMat mem_homVertex)
variable {K I : Type} {p a b N : ℕ} [Field K] [NumberField K] [Fintype I] [DecidableEq I] (X : Side p K) (f : I ≃ Fin a × Fin b)

variable (a b) in
abbrev Mid : Type := (Fin a × Fin a) ⊕ (Fin b × Fin b)

def idx : Mid a b ⊕ (I ⊕ I) ≃ Fin (a + b) × Fin (a + b) where
  toFun := Sum.elim (Sum.elim (Prod.map (.castAdd b) (.castAdd b)) (Prod.map (.natAdd a) (.natAdd a)))
    (Sum.elim (fun x => ((f x).1.castAdd b, (f x).2.natAdd a)) fun x => ((f x).2.natAdd a, (f x).1.castAdd b))
  invFun x := Fin.append (fun i => Fin.append (fun j => .inl (.inl (i, j))) (fun j => .inr (.inl (f.symm (i, j)))) x.2)
    (fun i => Fin.append (fun j => .inr (.inr (f.symm (j, i)))) (fun j => .inl (.inr (i, j))) x.2) x.1
  left_inv := by rintro ((x | x) | x | x) <;> simp
  right_inv := fun (i, j) => by induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp

variable (I) in
def low : Set (I ⊕ I) := {x | x.isLeft}

def toVec : Mat K N N ≃ₜ (Fin N × Fin N → Af K) := Homeomorph.piCurry.symm
@[simp] theorem toVec_apply (y : Mat K N N) (i) : toVec y i = y i.1 i.2 := rfl
theorem toVec_mv (γ) (y : Mat K N N) : toVec (X.mvMat γ y) = Kron.act X.P (homSpaceRep γ) (toVec y) := (congrArg toVec (Zeta.RankOneMeasure.toMat_act X γ (toVec y))).symm

def leviVector (y : LeviMatrix₄ K a b) : Mid a b → Af K := sumVec (.refl _) (toVec y.1, toVec y.2)
theorem isHomeomorph_leviVector : IsHomeomorph (leviVector (K := K) (a := a) (b := b)) := ((toVec.prodCongr toVec).trans Homeomorph.sumArrowHomeomorphProdArrow.symm).isHomeomorph
theorem leviVector_smul (r : Af K) (y : LeviMatrix₄ K a b) : leviVector (r • y) = r • leviVector y := funext (Sum.rec (fun _ => rfl) fun _ => rfl)

def radicalVector : Rad K a b →ₗ[Af K] I ⊕ I → Af K where
  toFun z := Sum.elim (fun x => idem X.Pᶜ * z (f x).1 (f x).2) fun x => idem X.P * z (f x).1 (f x).2
  map_add' _ _ := funext fun x => by cases x <;> exact mul_add ..
  map_smul' r _ := funext fun x => by cases x <;> exact mul_left_comm _ r _

theorem isEmbedding_radicalVector_and_range : Topology.IsEmbedding (radicalVector X f) ∧ Set.range (radicalVector X f) = fibre X.P (low I) := by
  let g (x : I ⊕ I → Af K) : Rad K a b := of fun i j => x (.inr (f.symm (i, j))) + x (.inl (f.symm (i, j)))
  refine ⟨.of_leftInverse (f := g) (fun z => Matrix.ext (by simp [g, radicalVector, ← add_mul]))
    (continuous_matrix fun _ _ => (continuous_apply _).add (continuous_apply _))
    (continuous_pi fun x => by cases x <;> exact continuous_const.mul (continuous_id.matrix_elem _ _)),
    (Set.range_subset_iff.2 fun z => ?_).antisymm fun x h => ⟨g x, funext ?_⟩⟩
  · constructor <;> simp [radicalVector, low, ← mul_assoc]
  · rintro (i | i) <;> apply Kron.ext_idem X.P <;> simp [radicalVector, g, mul_add, ← mul_assoc, h.1 (.inl i) rfl, h.2 (.inr i) (by simp [low])]

theorem sumVec_idx (y z) : sumVec (idx f) (leviVector y, radicalVector X f z) = toVec (blockMat X y z) := funext fun (i, j) => by
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [sumVec, idx, leviVector, radicalVector, blockMat]

def middleLeviGL (γ : GeneralLinearOver K (a + b) × GeneralLinearOver K (a + b)) : GL (Mid a b) K := directSumGL (.refl _) (homSpaceRep (lv₁ γ)) (homSpaceRep (lv₂ γ))
def middleLeviVertex (v : Kx a a K × Kx b b K) : Kron.LVx K (Mid a b) := sumLinearVertex (.refl _) (homVertex v.1, homVertex v.2)
abbrev translatePairVertex (γ : GeneralLinearOver K N × GeneralLinearOver K N) : Kx N N K → Kx N N K := Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2))

theorem act_leviVector (γ) (y : LeviMatrix₄ K a b) : Kron.act X.P (middleLeviGL γ) (leviVector y) = leviVector (mvL X γ y) := by
  rw [middleLeviGL, leviVector, Kron.AffineCocycles.act_sum, ← toVec_mv, ← toVec_mv]; rfl

theorem val_of_par {γ} (h : γ ∈ par (std K a b)) : (∃ w, γ.val = tri ((parts γ).2.1.val, (parts γ).2.2.val) w) ∧
    ∃ w, γ⁻¹.val = tri ((parts γ).2.1⁻¹.val, (parts γ).2.2⁻¹.val) w := by
  obtain ⟨w, g, rfl⟩ := mem_par_std.1 h
  rw [parts_eq, val_par, _root_.mul_inv_rev, ← map_inv, KernelFaces.rad_inv, Units.val_mul, KernelFaces.val_levi, KernelFaces.val_rad, tri_mul, mul_one]
  exact ⟨⟨_, rfl⟩, _, rfl⟩

theorem homGL_apply (γ : GeneralLinearOver K N × GeneralLinearOver K N) (i j) : (homSpaceRep γ).val i j = γ.2.val i.1 j.1 * γ.1⁻¹.val j.2 i.2 := rfl
theorem wt_idx (x) : wt (idx f) (low I) (idx f x) = Sum.elim (γ := ℕ) 1 (Sum.elim 0 2) x := by rcases x with x | x | x <;> simp [wt, sumVec, low]

theorem isTri {γ} (h : γ ∈ PP K a b) : IsTri (idx f) (low I) (homSpaceRep γ) (middleLeviGL γ) := by
  obtain ⟨w, e⟩ := (val_of_par h.1).2
  obtain ⟨w', e'⟩ := (val_of_par h.2).1
  refine ⟨(idx f).surjective.forall₂.2 ?_, ?_⟩ <;> simp only [homGL_apply, e, e', wt_idx]
  · rintro ((x | x) | x | x) ((y | y) | y | y) <;> simp [idx]
  · rintro (x | x) (y | y) <;> simp [idx, middleLeviGL, Kron.AffineCocycles.directSumGL_val, homGL_apply, lv₁, lv₂]

theorem isUni (m : Matrix (Fin a) (Fin b) K) : IsUni (idx f) (low I) (homSpaceRep (Op.rad m, 1)) := (idx f).surjective.forall₂.2 <| by
  simp only [homGL_apply, wt_idx, KernelFaces.rad_inv, KernelFaces.val_rad, Units.val_one, ← tri_one, (idx f).apply_eq_iff_eq]
  have k (x y) : x = y ↔ (f x).1 = (f y).1 ∧ (f x).2 = (f y).2 := f.apply_eq_iff_eq.symm.trans Prod.ext_iff
  rintro ((x | x) | x | x) ((y | y) | y | y) <;> simp [idx, one_apply, Prod.ext_iff, k] <;> grind

variable {l : SquareMatrix₁₃ a K × SquareMatrix₁₃ b K} {w : Matrix (Fin a) (Fin b) K} {F : CoordSubspace K (a + b) × CoordSubspace K (a + b)}

theorem mem_parab_proj_of_tri_mem (h : tri l w ∈ parab F) : l.1 ∈ parab (pr₁ F.1, pr₁ F.2) ∧ l.2 ∈ parab (pr₂ F.1, pr₂ F.2) := by
  constructor <;> rintro _ ⟨x, m, rfl⟩
  · exact ⟨_, ⟨h x m.1, mem_parab_std.2 ⟨l, w, rfl⟩ x m.2⟩, (tri_mulVec ..).1.trans (by rw [mem_std.1 m.2, mulVec_zero, add_zero]; rfl)⟩
  · exact ⟨_, h x m, (tri_mulVec ..).2⟩

theorem parab_of (c : F ≤ (std K a b, std K a b) ∨ (std K a b, std K a b) ≤ F) (h : l.1 ∈ parab (pr₁ F.1, pr₁ F.2)) (k : l.2 ∈ parab (pr₂ F.1, pr₂ F.2)) :
    tri l w ∈ parab F := fun x m => by
  have t := tri_mulVec l w x
  obtain c | c := c
  · obtain ⟨y, n, e⟩ := h _ ⟨x, ⟨m, c.1 m⟩, rfl⟩
    simp only [mem_std.1 (c.1 m), mulVec_zero, add_zero] at t
    rw [show tri l w *ᵥ x = y from funext (Fin.addCases (congrFun (t.1.trans e.symm)) (congrFun (t.2.trans (mem_std.1 n.2).symm)))]
    exact n.1
  · obtain ⟨y, n, e⟩ := k _ ⟨x, m, rfl⟩
    exact (F.2.sub_mem_iff_left n).1 (c.2 (LinearMap.sub_mem_ker_iff.2 (t.2.trans e.symm)))

theorem proj_move₂ {γ} (h : γ ∈ par (std K a b)) (F) :
    pr₁ (CoordSubspace.move γ F) = CoordSubspace.move (parts γ).2.1 (pr₁ F) ∧ pr₂ (CoordSubspace.move γ F) = CoordSubspace.move (parts γ).2.2 (pr₂ F) := by
  have k {N} {g : GeneralLinearOver K N} {F G} (h : g.val ∈ parab (F, G)) (k : g⁻¹.val ∈ parab (G, F)) : G = CoordSubspace.move g F :=
    le_antisymm (fun x m => (Kron.mem_map_gl ..).2 (k x m)) (Submodule.map_le_iff_le_comap.2 h)
  obtain ⟨⟨w, e⟩, w', e'⟩ := val_of_par h
  have x : γ.val ∈ parab (F, CoordSubspace.move γ F) := fun x m => ⟨x, m, rfl⟩
  have y : γ⁻¹.val ∈ parab (CoordSubspace.move γ F, F) := fun x => (Kron.mem_map_gl ..).1
  rw [e] at x; rw [e'] at y
  exact ⟨k (mem_parab_proj_of_tri_mem x).1 (mem_parab_proj_of_tri_mem y).1, k (mem_parab_proj_of_tri_mem x).2 (mem_parab_proj_of_tri_mem y).2⟩

theorem leviKx_mvx_eq_map {γ} (h : γ ∈ PP K a b) (v) : faceLeviKernelPair (translatePairVertex γ v) = (faceLeviKernelPair v).map (translatePairVertex (lv₁ γ)) (translatePairVertex (lv₂ γ)) := by
  refine Prod.ext (Vx.ext ?_ ?_) (Vx.ext ?_ ?_) <;>
    simp [faceLeviKernelPair, frame_mul h.1, frame_mul h.2, lv₁, lv₂, Set.image_image, Prod.map, proj_move₂ h.1, proj_move₂ h.2, -CoordSubspace.move_coe]

theorem middleLeviVertex_mvx_eq_actVx {γ} (h : γ ∈ PP K a b) (v) : middleLeviVertex (faceLeviKernelPair (translatePairVertex γ v)) = Kron.actVx (middleLeviGL γ) (middleLeviVertex (faceLeviKernelPair v)) := by
  simp only [leviKx_mvx_eq_map h, middleLeviVertex, middleLeviGL, Kron.AffineCocycles.actVx_sum, Prod.map, Zeta.RankOneMeasure.homVertex_map]

theorem infl_middleLeviVertex {v : Kx (a + b) (a + b) K} (h : (std K a b, std K a b) ∈ v.fl) : infl (idx f) (low I) (middleLeviVertex (faceLeviKernelPair v)).2 = (homVertex v).2 := by
  refine le_antisymm (fun y m => mem_homVertex.2 fun F k => ?_) fun y m => ?_
  · rw [eq_tri (y := toMat y) fun i j => by simpa [idx, toMat] using mem_vanish.1 m.2 (.inr (f.symm (i, j))) (by simp [low])]
    exact parab_of (v.chain.total k h) (mem_homVertex.1 m.1.1 _ ⟨F, k, rfl⟩) (mem_homVertex.1 m.1.2 _ ⟨F, k, rfl⟩)
  · rw [mem_homVertex] at m
    obtain ⟨l, w, e⟩ := mem_parab_std.1 (m _ h)
    have z (i j) : toMat y (.natAdd a j) (.castAdd b i) = 0 := by rw [e, tri_natAdd_castAdd]
    rw [eq_tri z] at m
    exact ⟨⟨mem_homVertex.2 (Set.forall_mem_image.2 fun F k => (mem_parab_proj_of_tri_mem (m F k)).1), mem_homVertex.2 (Set.forall_mem_image.2 fun F k => (mem_parab_proj_of_tri_mem (m F k)).2)⟩,
      Sum.rec (fun _ h => (h rfl).elim) fun _ _ => z _ _⟩

theorem mem_supp {s : List (Kx (a + b) (a + b) K)} (h : Shares s (std K a b, std K a b)) {y}
    (m : y ∈ Kron.stable X.P (s.map fun v => infl (idx f) (low I) (middleLeviVertex (faceLeviKernelPair v)).2)) (F) : Shares s F → X.Stable .univ F (toMat y) :=
  Zeta.RankOneMeasure.stable_of X (by rwa [List.map_congr_left fun v m => infl_middleLeviVertex f (h v m)] at m)

variable {V J J₁ J₂ : Type} [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂] {P : Set (Pl K)} {s : List V}
open Kron AffineCocycles

theorem sum_stable (e : J₁ ⊕ J₂ ≃ J) {F G x y} (h : x ∈ stable P (s.map F)) (k : y ∈ stable P (s.map G)) :
    sumVec e (x, y) ∈ stable P (s.map fun v => sumSub e (F v) (G v)) := by
  simp only [stable, Set.mem_setOf, List.forall_mem_map] at h k ⊢
  constructor <;> intro z m <;> obtain ⟨u, w, rfl⟩ := exists_sumVec e z <;> rw [pair_sum, split_sumVec, mul_add]
  · rw [h.1 u fun v a => ((mem_sumSub e).1 (m v a)).1, k.1 w fun v a => ((mem_sumSub e).1 (m v a)).2, add_zero]
  · rw [h.2 u fun v a f b => by simpa [dot_sum] using m v a _ ((mem_sumSub e).2 ⟨b, zero_mem _⟩),
      k.2 w fun v a f b => by simpa [dot_sum] using m v a _ ((mem_sumSub e).2 ⟨zero_mem _, b⟩), add_zero]

theorem fibre_stable (ne : s ≠ []) {lo : Set J} {y} (h : y ∈ fibre P lo) : y ∈ stable P (s.map fun _ => vanish K K loᶜ) := by
  constructor <;> intro z m <;> specialize m (vanish K K loᶜ) (by simpa) <;> rw [Kron.pair, Finset.mul_sum] <;>
    refine Finset.sum_eq_zero fun i _ => (mul_left_comm ..).trans ?_ <;> by_cases k : i ∈ lo
  · simp [h.1 i k]
  · simp [mem_vanish.1 m i k]
  · simp [show z i = 0 by simpa using m (Pi.single i 1) (mem_vanish.2 fun j n => Pi.single_eq_of_ne (by grind) _)]
  · simp [h.2 i k]

end ArtinAllFields.EF.Op.KatzKernel
