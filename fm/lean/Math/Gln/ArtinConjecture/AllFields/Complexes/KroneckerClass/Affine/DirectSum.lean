import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Cochains
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Matrix
open ArtinSoluble.Z.K (Af Pl idem)
variable {E J J₁ J₂ A R : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
  [CommRing A] [CommRing R] {P : Set (Pl E)} {χ : Eˣ →* A} (e : J₁ ⊕ J₂ ≃ J) (γ γ' : GL J₁ E) (δ δ' : GL J₂ E)

theorem good_lin : Good (lin J P χ) :=
  ⟨fun _ _ => trivial, fun _ b _ => stable_mono P (List.map_subset _ b), Set.forall_mem_range.2 fun γ => ⟨(actHomeo P γ).isHomeomorph, fun y => (act_mem_punct P γ y).1⟩⟩

theorem along_zero {F : Submodule E (J → E)} : 0 ∈ along F := (alongSub F).zero_mem
theorem along_sub {F : Submodule E (J → E)} {t d} : t ∈ along F → d ∈ along F → t - d ∈ along F := (alongSub F).sub_mem
theorem stable_add {F : List (Submodule E (J → E))} {y z} : y ∈ stable P F → z ∈ stable P F → y + z ∈ stable P F := (stableGrp P F).add_mem

theorem good_aff : Good (aff J P χ) := ⟨fun a b u x v y => a u (b x) v (b y), fun a b n _ m v x => by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ n
  rw [← sub_add_sub_cancel _ (pt P w.2), ← pt_sub]
  exact stable_add (stable_mono P (List.map_subset _ b) (m w hw)) (pt_mem_stable P (List.mem_map_of_mem x) (a w (b hw) v x)), by
  rintro _ (⟨γ, rfl⟩ | ⟨t, rfl⟩)
  exacts [⟨(actHomeo P γ).isHomeomorph, le_rfl⟩, ⟨(Homeomorph.addLeft (pt P t)).isHomeomorph, le_rfl⟩]⟩

theorem along_all {s u v} (a : (aff J P χ).allowed s) (hu : u ∈ s) (hv : v ∈ s) (w) (hw : w ∈ s) : u.2 - v.2 ∈ along w.1.2 := by
  rw [← sub_sub_sub_cancel_right _ _ w.2]; exact along_sub (a u hu w hw) (a v hv w hw)

def split : (J → R) ≃ (J₁ → R) × (J₂ → R) :=
  ⟨fun y => (fun i => y (e (.inl i)), fun i => y (e (.inr i))), sumVec e, fun y => funext (e.surjective.forall.2 (by simp [sumVec])), fun y => by simp [sumVec]⟩

@[simp] theorem split_sumVec (y : (J₁ → R) × _) : split e (sumVec e y) = y := (split e).right_inv y
theorem exists_sumVec (z : J → R) : ∃ x y, sumVec e (x, y) = z := ⟨_, _, (split e).left_inv z⟩
theorem split_add (y z : J → R) : split e (y + z) = split e y + split e z := rfl
theorem split_sub (y z : J → R) : split e (y - z) = split e y - split e z := rfl
theorem split_smul (a : R) (z : J → R) : split e (a • z) = a • split e z := rfl

theorem homeo_split : IsHomeomorph (split (R := Af E) e) := Homeomorph.isHomeomorph ⟨split e, by dsimp [split]; fun_prop,
  continuous_pi fun j => by dsimp [split, sumVec]; cases e.symm j <;> dsimp <;> fun_prop⟩

theorem dot_sum (x y : (J₁ → R) × _) : sumVec e x ⬝ᵥ sumVec e y = x.1 ⬝ᵥ y.1 + x.2 ⬝ᵥ y.2 := by simp [dotProduct, ← e.sum_comp, sumVec]
theorem pair_sum (f : (J₁ → E) × _) (z) : pair (sumVec e f) z = pair f.1 (split e z).1 + pair f.2 (split e z).2 := by simp [pair, ← e.sum_comp, sumVec, split]

theorem directSumGL_val : (directSumGL e γ δ).val = (fromBlocks γ.val 0 0 δ.val).submatrix e.symm e.symm := rfl
theorem inv_directSumGL : (directSumGL e γ δ)⁻¹ = directSumGL e γ⁻¹ δ⁻¹ := rfl
theorem mul_directSumGL : directSumGL e γ δ * directSumGL e γ' δ' = directSumGL e (γ * γ') (δ * δ') := Units.ext (by simp [directSumGL_val, fromBlocks_multiply])
theorem det_sum : (directSumGL e γ δ).det = γ.det * δ.det := Units.ext (by simp [directSumGL_val])

theorem mulVec_sumVec (φ : E →+* R) (x y) : (directSumGL e γ δ).val.map φ *ᵥ sumVec e (x, y) = sumVec e (γ.val.map φ *ᵥ x, δ.val.map φ *ᵥ y) :=
  funext (e.surjective.forall.2 (by simp [directSumGL_val, mulVec, dotProduct, ← e.sum_comp, sumVec]))
theorem vecMul_sumVec (φ : E →+* R) (x y) : sumVec e (x, y) ᵥ* (directSumGL e γ δ).val.map φ = sumVec e (x ᵥ* γ.val.map φ, y ᵥ* δ.val.map φ) :=
  funext (e.surjective.forall.2 (by simp [directSumGL_val, vecMul, dotProduct, ← e.sum_comp, sumVec]))

theorem act_sum (x y) : act P (directSumGL e γ δ) (sumVec e (x, y)) = sumVec e (act P γ x, act P δ y) := (split e).injective <| by
  simp only [act, inv_directSumGL, mulVec_sumVec, vecMul_sumVec, split_add, split_smul, split_sumVec]; rfl

theorem split_act (z) : split e (act P (directSumGL e γ δ) z) = (act P γ (split e z).1, act P δ (split e z).2) := by
  obtain ⟨x, y, rfl⟩ := exists_sumVec e z; simp [act_sum]

def sumRat (t : Rat E J₁) (t' : Rat E J₂) : Rat E J := (sumVec e (t.1, t'.1), sumVec e (t.2, t'.2))
def sumSub (F : Submodule E (J₁ → E)) (F' : Submodule E (J₂ → E)) : Submodule E (J → E) :=
  F.comap (LinearMap.funLeft E E (e ∘ .inl)) ⊓ F'.comap (LinearMap.funLeft E E (e ∘ .inr))

theorem sumVertex_eq (v : Vx E J₁ × Vx E J₂) : sumVertex e v = (sumLinearVertex e (v.1.1, v.2.1), sumRat e v.1.2 v.2.2) := rfl

variable {t d : Rat E J₁} {t' d' : Rat E J₂} {F : Submodule E (J₁ → E)} {F' : Submodule E (J₂ → E)}
theorem add_sumRat : sumRat e t t' + sumRat e d d' = sumRat e (t + d) (t' + d') := by ext1 <;> apply (split e).injective <;> simp [sumRat, split_add]
theorem sub_sumRat : sumRat e t t' - sumRat e d d' = sumRat e (t - d) (t' - d') := by simp [sub_eq_iff_eq_add, add_sumRat]
@[simp] theorem sumRat_zero : sumRat e (0 : Rat E J₁) 0 = 0 := by simp [sumRat, sumVec]
theorem split_pt : split e (pt P (sumRat e t t')) = (pt P t, pt P t') := by simp [split, funext_iff, pt, sumRat, sumVec]
theorem actRat_sum : actRat (directSumGL e γ δ) (sumRat e t t') = sumRat e (actRat γ t) (actRat δ t') :=
  Prod.ext (vecMul_sumVec e γ⁻¹ δ⁻¹ (.id E) _ _) (mulVec_sumVec e γ δ (.id E) _ _)

theorem mem_sumSub {x y} : sumVec e (x, y) ∈ sumSub e F F' ↔ x ∈ F ∧ y ∈ F' :=
  iff_of_eq (congrArg (fun z : _ × _ => z.1 ∈ F ∧ z.2 ∈ F') (split_sumVec e (x, y)))

theorem map_sumSub : (sumSub e F F').map (directSumGL e γ δ).val.mulVecLin = sumSub e (F.map γ.val.mulVecLin) (F'.map δ.val.mulVecLin) := by
  ext z; obtain ⟨x, y, rfl⟩ := exists_sumVec e z
  simp only [mem_sumSub, mem_map_gl]
  exact (iff_of_eq (congrArg (· ∈ sumSub e F F') (mulVec_sumVec e γ⁻¹ δ⁻¹ (.id E) x y))).trans (mem_sumSub e)

theorem actVx_sum (v w) : actVx (directSumGL e γ δ) (sumLinearVertex e (v, w)) = sumLinearVertex e (actVx γ v, actVx δ w) := Prod.ext (mul_directSumGL ..) (map_sumSub e γ δ)

theorem kills_sum {ξ ξ'} (h : ∀ f ∈ F, ξ ⬝ᵥ f = 0) (h' : ∀ f ∈ F', ξ' ⬝ᵥ f = 0) (f) (m : f ∈ sumSub e F F') : sumVec e (ξ, ξ') ⬝ᵥ f = 0 := by
  obtain ⟨x, y, rfl⟩ := exists_sumVec e f
  rw [mem_sumSub] at m; rw [dot_sum, h _ m.1, h' _ m.2, add_zero]

theorem along_sum (h : t ∈ along F) (h' : t' ∈ along F') : sumRat e t t' ∈ along (sumSub e F F') := ⟨kills_sum e h.1 h'.1, (mem_sumSub e).2 ⟨h.2, h'.2⟩⟩

theorem stable_sum {V : Type} (s : List V) (F : V → Submodule E (J₁ → E)) (F' : V → Submodule E (J₂ → E)) {z}
    (h : z ∈ stable P (s.map fun v => sumSub e (F v) (F' v))) : (split e z).1 ∈ stable P (s.map F) ∧ (split e z).2 ∈ stable P (s.map F') := by
  simp only [stable, List.forall_mem_map, Set.mem_setOf] at h ⊢
  refine ⟨⟨fun f a => ?_, fun f a => ?_⟩, fun f a => ?_, fun f a => ?_⟩
  · simpa [pair_sum] using h.1 (sumVec e (f, 0)) (by simpa [mem_sumSub])
  · simpa [pair_sum] using h.2 (sumVec e (f, 0)) fun v m => kills_sum e (a v m) (by simp)
  · simpa [pair_sum] using h.1 (sumVec e (0, f)) (by simpa [mem_sumSub])
  · simpa [pair_sum] using h.2 (sumVec e (0, f)) fun v m => kills_sum e (by simp) (a v m)

variable (P χ) in
theorem mor_sum : Mor ((aff J₁ P χ).prod (aff J₂ P χ)) (aff J P χ) (sumVertex e) (split e) where
  homeo := homeo_split e
  dom _ _ := trivial
  allowed a := List.forall_mem_map.2 fun u x => List.forall_mem_map.2 fun v y => by
    simp only [sumVertex_eq, sub_sumRat]
    exact along_sum e (a.1 _ (List.mem_map_of_mem x) _ (List.mem_map_of_mem y)) (a.2 _ (List.mem_map_of_mem x) _ (List.mem_map_of_mem y))
  supp {s} _ _ z m := by
    simp only [Site.prod, aff, List.forall_mem_map, List.map_map] at m ⊢
    have k (v) (h : v ∈ s) := stable_sum e s (·.1.1.2) (·.2.1.2) (m v h)
    simp only [split_sub, sumVertex_eq, split_pt] at k
    exact ⟨fun v h => (k v h).1, fun v h => (k v h).2⟩
  sym := by
    rintro _ (⟨_, ⟨γ, rfl⟩ | ⟨t, rfl⟩, rfl⟩ | ⟨_, ⟨γ, rfl⟩ | ⟨t, rfl⟩, rfl⟩) <;>
      [refine ⟨_, .inl ⟨directSumGL e γ 1, rfl⟩, ?_⟩; refine ⟨_, .inr ⟨sumRat e t 0, rfl⟩, ?_⟩; refine ⟨_, .inl ⟨directSumGL e 1 γ, rfl⟩, ?_⟩; refine ⟨_, .inr ⟨sumRat e 0 t, rfl⟩, ?_⟩] <;>
      exact ⟨by simp [det_sum], fun _ => by simp [split_act, split_add, split_pt, Prod.ext_iff], fun _ => by simp [sumVertex_eq, actVx_sum, actRat_sum, add_sumRat]⟩

def rev : J₂ ⊕ J₁ ≃ J := (Equiv.sumComm _ _).trans e

theorem sumVertex_rev (v : Vx E J₂ × Vx E J₁) : sumVertex (rev e) v = sumVertex e v.swap := by
  refine Prod.ext (Prod.ext ?_ (inf_comm _ _)) ?_
  · ext i j; simp only [sumVertex, sumLinearVertex, directSumGL_val, rev, submatrix_apply, Equiv.symm_trans_apply]; cases e.symm i <;> cases e.symm j <;> rfl
  · simp [sumVertex, sumVec, rev, ← Function.comp_assoc]

end ArtinAllFields.Kron.AffineCocycles
