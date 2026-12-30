import Gln.ArtinConjecture.AllFields.Complexes.Boundary.KroneckerLocalityDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd.Loc
open Matrix Kron
open Kron.AffineCocycles (sumRat)
open Ch (vanish)
open Cx (Af Pl idem)
attribute [-simp] coe_units_inv
set_option linter.unusedSectionVars false
variable {K B J J₂ J' : Type} [Field K] [NumberField K] [CommRing B] [Fintype J] [DecidableEq J] [Fintype J₂] [DecidableEq J₂] [Fintype J']
  [DecidableEq J'] (P : Set (Pl K)) {e : J₂ ⊕ J' ≃ J} {lo : Set J'} {M N : Matrix J J K}

@[simp] theorem sumVec_inl {A : Type} (y : (J₂ → A) × (J' → A)) (i) : sumVec e y (e (.inl i)) = y.1 i := by simp [sumVec]
@[simp] theorem sumVec_inr {A : Type} (y : (J₂ → A) × (J' → A)) (i) : sumVec e y (e (.inr i)) = y.2 i := by simp [sumVec]
@[simp] theorem wt_inl (i) : wt e lo (e (.inl i)) = 1 := by simp [wt]
@[simp] theorem wt_inr (i) : wt e lo (e (.inr i)) = if i ∈ lo then 0 else 2 := by simp [wt]

variable (e) in
theorem sum_ext {A : Type} {x y : J → A} (l : ∀ i, x (e (.inl i)) = y (e (.inl i))) (r : ∀ i, x (e (.inr i)) = y (e (.inr i))) : x = y :=
  funext (e.surjective.forall.2 (Sum.forall.2 ⟨l, r⟩))

def cut (v : J → ℕ) : Matrix J J K →ₗ[K] Matrix J J K where
  toFun M := of fun i j => if v i = v j then M i j else 0
  map_add' _ _ := by ext; simp [ite_add_zero]
  map_smul' _ _ := by ext; simp

theorem cut_apply (v : J → ℕ) (i j) : cut v M i j = if v i = v j then M i j else 0 := rfl

@[simp] theorem cut_one (v : J → ℕ) : cut v (1 : Matrix J J K) = 1 := by ext i j; simp only [cut_apply, one_apply]; grind

theorem cut_mul {v : J → ℕ} (a : M.BlockTriangular v) (b : N.BlockTriangular v) : cut v (M * N) = cut v M * cut v N := by
  ext i j
  simp only [cut_apply, mul_apply, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl fun k _ => by have := @a i k; have := @b k j; grind

variable (e) in
def middleBlock (M : Matrix J J K) : Matrix J₂ J₂ K := of fun i j => M (e (.inl i)) (e (.inl j))
variable (e lo) in
def outerBlocks (M : Matrix J J K) : Matrix J' J' K := of fun i j => cut (wt e lo) M (e (.inr i)) (e (.inr j))
variable (e) in
def offDiagonalBlock (M : Matrix J J K) : Matrix J' J₂ K := of fun i j => M (e (.inr i)) (e (.inl j))

theorem outerBlocks_apply (i j) : outerBlocks e lo M i j = if i ∈ lo ↔ j ∈ lo then M (e (.inr i)) (e (.inr j)) else 0 := by
  by_cases i ∈ lo <;> by_cases j ∈ lo <;> simp [outerBlocks, cut_apply, *]

theorem tri_transpose (h : M.BlockTriangular (wt e lo)) : Mᵀ.BlockTriangular (wt e loᶜ) := fun i j l => h <| by
  have k (i) : wt e lo i + wt e loᶜ i = 2 := by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp; grind
  have := k i; have := k j; omega

theorem outerBlocks_transpose : outerBlocks e loᶜ Mᵀ = (outerBlocks e lo M)ᵀ := by ext; simp [outerBlocks_apply]; grind

section
variable (f : K →+* B) {q : J' → B}

theorem outerBlocks_mulVec (hq : ∀ j ∉ lo, q j = 0) : ∀ i ∉ lo, ((outerBlocks e lo M).map f *ᵥ q) i = 0 := fun i hi =>
  Finset.sum_eq_zero fun j _ => by by_cases j ∈ lo <;> simp [outerBlocks_apply, *]

theorem vecMul_outerBlocks (hq : ∀ j ∈ lo, q j = 0) : ∀ i ∈ lo, (q ᵥ* (outerBlocks e lo M).map f) i = 0 := fun i hi =>
  Finset.sum_eq_zero fun j _ => by by_cases j ∈ lo <;> simp [outerBlocks_apply, *]

theorem offDiagonalBlock_mulVec (h : M.BlockTriangular (wt e lo)) (y) : ∀ i ∉ lo, ((offDiagonalBlock e M).map f *ᵥ y) i = 0 := fun i hi =>
  Finset.sum_eq_zero fun j _ => by simp [offDiagonalBlock, @h (e (.inr i)) (e (.inl j)) (by simp [hi])]

theorem tri_mulVec (h : M.BlockTriangular (wt e lo)) (y) (hq : ∀ j ∉ lo, q j = 0) :
    M.map f *ᵥ sumVec e (y, q) = sumVec e ((middleBlock e M).map f *ᵥ y, (offDiagonalBlock e M).map f *ᵥ y + (outerBlocks e lo M).map f *ᵥ q) := by
  refine sum_ext e (fun i => ?_) fun i => ?_ <;>
    simp only [sumVec_inl, sumVec_inr, Pi.add_apply, mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type, map_apply, middleBlock, offDiagonalBlock, of_apply]
  · refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
    have := @h (e (.inl i)) (e (.inr j))
    by_cases j ∈ lo <;> simp_all
  · refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    have := @h (e (.inr i)) (e (.inr j))
    by_cases i ∈ lo <;> by_cases j ∈ lo <;> simp_all [outerBlocks_apply]

theorem vecMul_tri (h : M.BlockTriangular (wt e lo)) (y) (hq : ∀ j ∈ lo, q j = 0) :
    sumVec e (y, q) ᵥ* M.map f = sumVec e (y ᵥ* (middleBlock e M).map f, (offDiagonalBlock e Mᵀ).map f *ᵥ y + q ᵥ* (outerBlocks e lo M).map f) := by
  simp only [← mulVec_transpose, ← transpose_map]
  rw [tri_mulVec f (tri_transpose h) y (by simpa), outerBlocks_transpose]; rfl
end

variable (K e lo) in
def Par : Subgroup (GL J K) where
  carrier := {γ | γ.val.BlockTriangular (wt e lo)}
  one_mem' := blockTriangular_one
  mul_mem' := BlockTriangular.mul
  inv_mem' {γ} h := by
    have := γ.invertible
    rw [Set.mem_setOf, coe_units_inv]; exact blockTriangular_inv_of_blockTriangular h

theorem Par.tri (γ : Par K e lo) : γ.1.val.BlockTriangular (wt e lo) := γ.2

def mid : Par K e lo →* GL J₂ K := MonoidHom.toHomUnits ⟨⟨fun γ => middleBlock e γ.1.val, by ext; simp [middleBlock, one_apply]⟩, fun γ δ => by
  ext i j
  simp only [middleBlock, Subgroup.coe_mul, Units.val_mul, mul_apply, of_apply, ← e.sum_comp, Fintype.sum_sum_type, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => mul_eq_zero.2 ((em (k ∈ lo)).imp (fun h => Par.tri γ ?_) fun h => Par.tri δ ?_) <;> simp [h]⟩

def out : Par K e lo →* GL J' K := MonoidHom.toHomUnits ⟨⟨fun γ => outerBlocks e lo γ.1.val, by ext; simp [outerBlocks, one_apply]⟩, fun γ δ => by
  ext i j
  simp only [outerBlocks, Subgroup.coe_mul, Units.val_mul, cut_mul (Par.tri γ) (Par.tri δ), mul_apply, of_apply, ← e.sum_comp, Fintype.sum_sum_type, add_eq_right]
  by_cases h : i ∈ lo <;> simp [cut_apply, h]⟩

variable (γ : Par K e lo)

theorem val_mid : (mid γ).val = middleBlock e γ.1.val := rfl
theorem val_out : (out γ).val = outerBlocks e lo γ.1.val := rfl
theorem inv_mid : (mid γ)⁻¹.val = middleBlock e γ.1⁻¹.val := rfl
theorem inv_out : (out γ)⁻¹.val = outerBlocks e lo γ.1⁻¹.val := rfl

theorem IsTri.exists {γ : GL J K} {γ₂} (h : IsTri e lo γ γ₂) : ∃ δ : Par K e lo, δ.1 = γ ∧ Loc.mid δ = γ₂ :=
  ⟨⟨γ, h.tri⟩, rfl, Units.ext (Matrix.ext h.mid)⟩

def shear (y : J₂ → Af K) : J' → Af K :=
  idem P • ((offDiagonalBlock e γ.1⁻¹.valᵀ).map (algebraMap K (Af K)) *ᵥ y) + idem Pᶜ • ((offDiagonalBlock e γ.1.val).map (algebraMap K (Af K)) *ᵥ y)

theorem continuous_shear : Continuous (shear P γ) := by unfold shear; fun_prop

theorem shear_smul (a : Af K) (y) : shear P γ (a • y) = a • shear P γ y := by simp only [shear, mulVec_smul]; module

theorem shear_mem (y) : shear P γ y ∈ fibre P lo := by
  refine ⟨fun j m => ?_, fun j m => ?_⟩
  · simp [shear, ← mul_assoc, offDiagonalBlock_mulVec _ (tri_transpose (M := γ.1⁻¹.val) (Par.tri γ⁻¹)) y j (by simpa)]
  · simp [shear, ← mul_assoc, offDiagonalBlock_mulVec _ (Par.tri γ) y j m]

theorem act_tri (y) {q} (m : q ∈ fibre P lo) : act P γ (sumVec e (y, q)) = sumVec e (act P (mid γ) y, shear P γ y + act P (out γ) q) := by
  have s (a : Af K) : a • sumVec e (y, q) = sumVec e (a • y, a • q) := sum_ext e (by simp) (by simp)
  rw [act, ← smul_vecMul, ← mulVec_smul, s, s, tri_mulVec (q := idem Pᶜ • q) _ (Par.tri γ) _ m.2,
    vecMul_tri (q := idem P • q) (M := γ.1⁻¹.val) _ (Par.tri γ⁻¹) _ m.1]
  refine sum_ext e (fun i => ?_) fun i => ?_ <;>
    simp only [Pi.add_apply, sumVec_inl, sumVec_inr, act, shear, smul_vecMul, mulVec_smul, val_mid, val_out, inv_mid, inv_out]
  abel

theorem out_mem {q} (m : q ∈ fibre P lo) : act P (out γ) q ∈ fibre P lo := by
  refine ⟨fun j k => ?_, fun j k => ?_⟩
  · simpa [act, mul_add, ← mul_assoc, smul_vecMul, inv_out] using vecMul_outerBlocks (e := e) (M := γ.1⁻¹.val) (q := idem P • q) (algebraMap K _) m.1 j k
  · simpa [act, mul_add, ← mul_assoc, mulVec_smul, val_out] using outerBlocks_mulVec (e := e) (M := γ.1.val) (q := idem Pᶜ • q) (algebraMap K _) m.2 j k

theorem mem_along {t : Rat K J'} : t ∈ along (vanish K K loᶜ) ↔ (∀ j ∈ lo, t.1 j = 0) ∧ ∀ j ∉ lo, t.2 j = 0 := by
  refine and_congr_left' ⟨fun h j m => ?_, fun h f k => Finset.sum_eq_zero fun j _ => mul_eq_zero.2 ((em (j ∈ lo)).imp (h j) (k j))⟩
  simpa using h (Pi.single j 1) fun i k => Pi.single_eq_of_ne (M := fun _ => K) (by grind) _

theorem map_lo : (vanish K K loᶜ).map (out γ).val.mulVecLin = vanish K K loᶜ :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => outerBlocks_mulVec (.id K) m) fun _ m => (mem_map_gl ..).2 (outerBlocks_mulVec (.id K) m)

theorem map_infl (F) : (infl e lo F).map γ.1.val.mulVecLin = infl e lo (F.map (mid γ).val.mulVecLin) := by
  have le (γ : Par K e lo) {F F' : Submodule K _} (h : ∀ y ∈ F, (mid γ).val *ᵥ y ∈ F') (z) (m : z ∈ infl e lo F) : γ.1.val *ᵥ z ∈ infl e lo F' := by
    obtain ⟨y, q, rfl⟩ := AffineCocycles.exists_sumVec e z
    obtain ⟨a, b⟩ := (AffineCocycles.mem_sumSub e).1 m
    refine Set.mem_of_eq_of_mem (tri_mulVec (.id K) (Par.tri γ) y b) ((AffineCocycles.mem_sumSub e).2 ⟨h y a, add_mem ?_ ?_⟩)
    exacts [offDiagonalBlock_mulVec _ (Par.tri γ) y, outerBlocks_mulVec _ b]
  exact le_antisymm (Submodule.map_le_iff_le_comap.2 (le γ fun y m => ⟨y, m, rfl⟩)) fun z m =>
    (mem_map_gl ..).2 (le γ⁻¹ (fun y m => (mem_map_gl (mid γ) ..).1 m) z m)

theorem actRat_tri {t : Rat K J'} (m : t ∈ along (vanish K K loᶜ)) : actRat γ.1 (sumRat e 0 t) = sumRat e 0 (actRat (out γ) t) :=
  Prod.ext ((vecMul_tri (.id K) (Par.tri γ⁻¹) 0 (mem_along.1 m).1).trans (by simp; rfl))
    ((tri_mulVec (.id K) (Par.tri γ) 0 (mem_along.1 m).2).trans (by simp; rfl))

theorem mem_fibre_of_stable {𝓕 : List (Submodule K (J' → K))} (h : ∀ F ∈ 𝓕, F = vanish K K loᶜ) {q} (m : q ∈ stable P 𝓕) : q ∈ fibre P lo := by
  refine ⟨fun j k => ?_, fun j k => ?_⟩
  · simpa using m.1 (Pi.single j 1) fun F f => h F f ▸ fun i l => Pi.single_eq_of_ne (M := fun _ => K) (by grind) _
  · simpa using m.2 (Pi.single j 1) fun F f => h F f ▸ fun x l => by simpa using (show x j = 0 from l j k)

theorem pt_mem {t : Rat K J'} (m : t ∈ along (vanish K K loᶜ)) : pt P t ∈ fibre P lo :=
  mem_fibre_of_stable P (fun _ => List.mem_singleton.1) (pt_mem_stable P (List.mem_singleton_self _) m)

theorem sum_mem_stable {V : Type} {s : List V} (ne : s ≠ []) (F : V → Submodule K (J₂ → K)) {y q} (h : y ∈ stable P (s.map F)) (m : q ∈ fibre P lo) :
    sumVec e (y, q) ∈ stable P (s.map fun v => infl e lo (F v)) := by
  have z (a : Af K) (f : J' → K) (h : ∀ j, f j = 0 ∨ a * q j = 0) : a * pair f q = 0 := by
    rw [pair, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by rcases h j with h | h <;> simp [mul_left_comm a, h]
  refine ⟨fun f k => ?_, fun f k => ?_⟩ <;> obtain ⟨a, b, rfl⟩ := AffineCocycles.exists_sumVec e f <;>
    rw [AffineCocycles.pair_sum, AffineCocycles.split_sumVec, mul_add] <;> rw [List.forall_mem_map] at k
  · simp only [infl, AffineCocycles.mem_sumSub] at k
    rw [h.1 a (List.forall_mem_map.2 fun v m => (k v m).1), z _ b fun j => (em' (j ∈ lo)).imp ((k _ (s.head_mem ne)).2 j) (m.1 j), add_zero]
  · replace k (v m x y hx hy) := (AffineCocycles.dot_sum e _ _).symm.trans (k v m (sumVec e (x, y)) ((AffineCocycles.mem_sumSub e).2 ⟨hx, hy⟩))
    have := (mem_along (lo := lo) (t := (b, 0))).1 ⟨fun x m => by simpa using k _ (s.head_mem ne) 0 x (zero_mem _) m, zero_mem _⟩
    rw [h.2 a (List.forall_mem_map.2 fun v m x hx => by simpa using k v m x 0 hx (zero_mem _)),
      z _ b fun j => (em (j ∈ lo)).imp (this.1 j) (m.2 j), add_zero]

theorem mem_fibre {q} : q ∈ fibre P lo ↔ ∀ j, idem (if j ∈ lo then Pᶜ else P) * q j = q j := by
  refine forall_and.symm.trans (forall_congr' fun j => ?_)
  have : idem P * q j + idem Pᶜ * q j = q j := by simp [← add_mul]
  by_cases h : j ∈ lo <;> simp [h] <;> constructor <;> intro k <;> linear_combination this - k

theorem fibre_le_closure {q} (m : q ∈ fibre P lo) : q ∈ closure (pt P '' along (vanish K K loᶜ)) := by
  rw [← show (fun j => _) = q from funext ((mem_fibre P).1 m)]
  refine map_mem_closure (f := fun (q : J' → Af K) j => idem (if j ∈ lo then Pᶜ else P) * q j) (by fun_prop) (ArtinSoluble.Z.K.Ad.dense_diag q) ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨(loᶜ.indicator a, lo.indicator a), mem_along.2 (by simp +contextual), funext fun j => ?_⟩
  show _ = _ * algebraMap K (Af K) (a j)
  by_cases h : j ∈ lo <;> simp [pt, h]

variable (e lo) in
def half (k : ℕ) (i : J) : ℕ := if wt e lo i < k then 0 else 1

theorem tri_half (k) : γ.1.val.BlockTriangular (half e lo k) := fun i j h => Par.tri γ (by unfold half at h; grind)

def cutHom (k : ℕ) : Par K e lo →* Par K e lo :=
  (MonoidHom.toHomUnits ⟨⟨fun γ : Par K e lo => cut (half e lo k) γ.1.val, cut_one _⟩, fun γ δ => cut_mul (tri_half γ k) (tri_half δ k)⟩).codRestrict _
    fun γ _ _ h => ite_eq_right_iff.2 fun _ => Par.tri γ h

theorem val_cutHom (k) : (cutHom k γ).1.val = cut (half e lo k) γ.1.val := rfl

theorem mid_cutHom (k) : mid (cutHom k γ) = mid γ := by ext; simp [val_mid, val_cutHom, middleBlock, cut_apply, half]

theorem out_cutHom (k) : out (cutHom k γ) = out γ := by
  ext i j; by_cases i ∈ lo <;> by_cases j ∈ lo <;> simp [val_out, val_cutHom, outerBlocks_apply, cut_apply, half, *]

variable (K e lo) in
@[ext] structure AffPar where
  t : Rat K J'
  mem : t ∈ alongSub (vanish K K loᶜ)
  g : Par K e lo

namespace AffPar

theorem act_mem {t : Rat K J'} (m : t ∈ alongSub (vanish K K loᶜ)) : actRat (out γ) t ∈ alongSub (vanish K K loᶜ) := by
  have := (actRat_mem_along (out γ) _ t).2 m
  rwa [map_lo] at this

@[simps] instance instMul : Mul (AffPar K e lo) := ⟨fun a b => ⟨a.t + actRat (out a.g) b.t, add_mem a.mem (act_mem _ b.mem), a.g * b.g⟩⟩
@[simps] instance instOne : One (AffPar K e lo) := ⟨0, zero_mem _, 1⟩
@[simps] instance instInv : Inv (AffPar K e lo) := ⟨fun a => ⟨-actRat (out a.g⁻¹) a.t, neg_mem (act_mem _ a.mem), a.g⁻¹⟩⟩

instance instGroup : Group (AffPar K e lo) := .ofLeftAxioms (fun _ _ _ => by ext1 <;> simp [actRat_mul, actRat_add, add_assoc, mul_assoc])
  (fun _ => by ext1 <;> simp) fun _ => by ext1 <;> simp

instance : MulAction (AffPar K e lo) (LVx K J₂) where
  smul a := actVx (mid a.g)
  one_smul v := (congrArg (actVx · v) mid.map_one).trans (actVx_one v)
  mul_smul a b v := (congrArg (actVx · v) (mid.map_mul a.g b.g)).trans (actVx_mul _ _ v)

theorem smul_eq (a : AffPar K e lo) (v : LVx K J₂) : a • v = actVx (mid a.g) v := rfl

@[simps] def linear : AffPar K e lo →* Par K e lo := ⟨⟨g, rfl⟩, fun _ _ => rfl⟩
@[simps] def ofPar : Par K e lo →* AffPar K e lo := ⟨⟨fun γ => ⟨0, zero_mem _, γ⟩, rfl⟩, fun _ _ => by ext1 <;> simp⟩

def kill (k : ℕ) : AffPar K e lo →* AffPar K e lo := ofPar.comp ((cutHom k).comp linear)

variable (K e lo) in
def lev (S : Set ℕ) : Subgroup (AffPar K e lo) := ⨅ k ∈ S, ((cutHom k).comp linear).eqLocus linear

theorem mem_lev {S} {a : AffPar K e lo} : a ∈ lev K e lo S ↔ ∀ k ∈ S, cut (half e lo k) a.g.1.val = a.g.1.val := by
  simp only [lev, Subgroup.mem_iInf]
  exact forall₂_congr fun _ _ => Subtype.ext_iff.trans Units.ext_iff

theorem kill_spec {S} (k) {a : AffPar K e lo} (m : a ∈ lev K e lo S) : kill k a ∈ lev K e lo (insert k S) ∧ kill k (kill k a) = kill k a := by
  have i (v) (M : Matrix J J K) : cut v (cut v M) = cut v M := by ext; simp +contextual [cut_apply]
  have c (v w) (M : Matrix J J K) : cut v (cut w M) = cut w (cut v M) := by ext; simp only [cut_apply]; grind
  exact ⟨mem_lev.2 (Set.forall_mem_insert.2 ⟨i _ _, fun l h => (c _ _ _).trans (congrArg _ (mem_lev.1 m l h))⟩),
    AffPar.ext rfl (Subtype.ext (Units.ext (i _ _)))⟩

theorem eq_sumGL {S} {a : AffPar K e lo} (m : a ∈ lev K e lo S) (h₁ : 1 ∈ S) (h₂ : 2 ∈ S) : a.g.1 = directSumGL e (mid a.g) (out a.g) := by
  ext i j
  have x := congrFun₂ (mem_lev.1 m 1 h₁) i j
  have y := congrFun₂ (mem_lev.1 m 2 h₂) i j
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;>
    simp only [cut_apply, half, wt_inl, wt_inr] at x y <;> simp [AffineCocycles.directSumGL_val, val_mid, val_out, middleBlock, outerBlocks_apply] <;> grind

def log (a : AffPar K e lo) : Rat K J' × Matrix J J K := (a.t, a.g.1.val - 1)

theorem log_inj {a b : AffPar K e lo} (h : log a = log b) : a = b :=
  AffPar.ext (congrArg Prod.fst h) (Subtype.ext (Units.ext (sub_left_injective (congrArg Prod.snd h))))

variable {k : ℕ} {a b : AffPar K e lo}

theorem kill_eq_one : kill k a = 1 ↔ cut (half e lo k) a.g.1.val = 1 :=
  ⟨fun h => congrArg (·.g.1.val) h, fun h => AffPar.ext rfl (Subtype.ext (Units.ext h))⟩

theorem log_sq (ha : kill k a = 1) (hb : kill k b = 1) : (a.g.1.val - 1) * (b.g.1.val - 1) = 0 := by
  have z {a : AffPar K e lo} (h : kill k a = 1) (i j) (l : k ≤ wt e lo i ∨ wt e lo j < k) : (a.g.1.val - 1) i j = 0 := by
    have := fun h : wt e lo j < wt e lo i => Par.tri a.g h
    rw [← kill_eq_one.1 h, Matrix.sub_apply, cut_apply, half, half]; grind
  exact Matrix.ext fun i j => Finset.sum_eq_zero fun l _ =>
    mul_eq_zero.2 ((lt_or_ge (wt e lo l) k).imp (fun h => z ha i l (.inr h)) fun h => z hb l j (.inl h))

theorem log_mul (ha : kill k a = 1) (hb : kill k b = 1) : log (a * b) = log a + log b := by
  have : out a.g = 1 := by rw [← out_cutHom _ k, show cutHom k a.g = 1 from congrArg g ha, map_one]
  refine Prod.ext (by simp [log, this]) (sub_eq_zero.1 (.trans ?_ (log_sq ha hb)))
  simp [log]; noncomm_ring

theorem log_pow (ha : kill k a = 1) (n : ℕ) : log (a ^ n) = (n : K) • log a := by
  induction n with
  | zero => simp [log]
  | succ n ih => rw [pow_succ, log_mul (by simp [ha]) ha, ih]; simp [add_smul]

theorem exists_root {S} {n : ℕ} (hn : n ≠ 0) (m : a ∈ lev K e lo S) (ha : kill k a = 1) : ∃ b ∈ lev K e lo S, kill k b = 1 ∧ b ^ n = a := by
  obtain ⟨u, hu⟩ : IsUnit (1 + (n : K)⁻¹ • (a.g.1.val - 1)) := (IsNilpotent.smul ⟨2, (sq _).trans (log_sq ha ha)⟩ _).isUnit_one_add
  let b : AffPar K e lo := ⟨(n : K)⁻¹ • a.t, Submodule.smul_mem _ _ a.mem, u, fun i j h => by
    simp [hu, Par.tri a.g h, blockTriangular_one (R := K) h]⟩
  have hb : kill k b = 1 := kill_eq_one.2 (by simp [b, hu, kill_eq_one.1 ha])
  exact ⟨b, mem_lev.2 fun l h => by simp [b, hu, mem_lev.1 m l h], hb, log_inj (by rw [log_pow hb]; simp [log, b, hu, hn])⟩

end AffPar
end ArtinAllFields.Bd.Loc
