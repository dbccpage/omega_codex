import Gln.GaussianModel.Cohomology.Formula.Defs
import Gln.GaussianModel.Cohomology.Rank.Main

namespace GaussianCohomology.Formula
open Submodule
variable {N : Type} [Ring N] {A A' C C' U V W : Submodule N N} {f g e v : N}

@[simp] theorem mem_img : v ∈ img U f ↔ ∃ u ∈ U, u * f = v := Iff.rfl
theorem mul_mem_img (h : v ∈ U) : v * f ∈ img U f := ⟨v, h, rfl⟩
theorem img_le : img U f ≤ V ↔ ∀ u ∈ U, u * f ∈ V := map_le_iff_le_comap

def pre (U : Submodule N N) (f : N) : Submodule N N := U.comap (LinearMap.toSpanSingleton N N f)

@[simp] theorem mem_pre : v ∈ pre U f ↔ v * f ∈ U := Iff.rfl
theorem img_le_iff_le_pre : img U f ≤ V ↔ U ≤ pre V f := map_le_iff_le_comap
@[gcongr] theorem img_mono (h : U ≤ V) : img U f ≤ img V f := map_mono h
@[simp] theorem img_one : img U 1 = U := by ext; simp
@[simp] theorem img_zero : img U 0 = ⊥ := bot_unique (img_le.2 (by simp))
@[simp] theorem img_bot : img ⊥ f = ⊥ := map_bot _
@[simp] theorem img_img : img (img U f) g = img U (f * g) := by ext; simp [mul_assoc]
theorem img_sup : img (U ⊔ V) f = img U f ⊔ img V f := map_sup ..
theorem img_iSup {ι : Sort*} (U : ι → Submodule N N) : img (⨆ i, U i) f = ⨆ i, img (U i) f := map_iSup ..
theorem img_top : img ⊤ f = N ∙ f := by ext; simp only [mem_img, mem_span_singleton, mem_top, true_and, smul_eq_mul]
theorem img_span : img (N ∙ v) f = N ∙ (v * f) := by simp only [← img_top, img_img]
theorem img_add_le : img U (f + g) ≤ img U f ⊔ img U g := img_le.2 fun u h => mul_add u f g ▸ add_mem_sup (mul_mem_img h) (mul_mem_img h)
theorem img_sum_le {ι : Type*} (s : Finset ι) (f : ι → N) : img U (∑ i ∈ s, f i) ≤ ⨆ i, img U (f i) :=
  img_le.2 fun u h => s.mul_sum f u ▸ sum_mem fun i _ => mem_iSup_of_mem i (mul_mem_img h)

def keeping (U : Submodule N N) : Subring N where
  carrier := {f | ∀ u ∈ U, u * f ∈ U}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' a b u h := by rw [mul_add]; exact add_mem (a u h) (b u h)
  mul_mem' a b u h := by rw [← mul_assoc]; exact b _ (a u h)
  neg_mem' a u h := by simpa using a u h

theorem mem_keeping : f ∈ keeping U ↔ img U f ≤ U := img_le.symm
theorem keeping_sup (a : f ∈ keeping U) (b : f ∈ keeping V) : f ∈ keeping (U ⊔ V) := by
  rw [mem_keeping] at *; exact img_sup.trans_le (sup_le_sup a b)
theorem keeping_inf (a : f ∈ keeping U) (b : f ∈ keeping V) : f ∈ keeping (U ⊓ V) := fun u h => ⟨a u h.1, b u h.2⟩
theorem keeping_img (a : f ∈ keeping U) (c : Commute f g) : f ∈ keeping (img U g) := by
  rw [mem_keeping] at *; rw [img_img, ← c.eq, ← img_img]; gcongr

variable [Norm N] [Neumann N]

theorem dim_mono {M : Type} [AddCommGroup M] [Module N M] [FinDim N M] {A C : Submodule N M} (h : A ≤ C) : rdim N A ≤ rdim N C :=
  realDim_le_of_injective _ (inclusion_injective h)

theorem dim_map {M L : Type} [AddCommGroup M] [Module N M] [FinDim N M] [AddCommGroup L] [Module N L] (f : M →ₗ[N] L) (A : Submodule N M) :
    rdim N (A.map f) = rdim N A - rdim N ↥(A ⊓ f.ker) := by
  rw [← realDim_ker_add_lrank (f ∘ₗ A.subtype), linearMapRealRank, LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ← map_comap_subtype,
    realModuleDim_congr (equivMapOfInjective _ A.injective_subtype _)]
  ring

theorem dim_modular {M : Type} [AddCommGroup M] [Module N M] [FinDim N M] (A C : Submodule N M) : rdim N ↥(A ⊔ C) + rdim N ↥(A ⊓ C) = rdim N A + rdim N C := by
  have := dim_map C.mkQ (A ⊔ C)
  rw [Submodule.map_sup, mkQ_map_self, sup_bot_eq, dim_map, ker_mkQ, inf_eq_right.2 (le_sup_right : C ≤ A ⊔ C)] at this
  linarith

theorem relDim_eq_sub_inf : exc A C = rdim N A - rdim N ↥(A ⊓ C) := by unfold exc; linarith [dim_modular A C]
theorem relDim_of_ge (h : C ≤ A) : exc A C = rdim N A - rdim N C := by rw [exc, sup_eq_left.2 h]
theorem relDim_of_le (h : A ≤ C) : exc A C = 0 := by rw [exc, sup_eq_right.2 h, sub_self]
@[simp] theorem relDim_self : exc A A = 0 := relDim_of_le le_rfl
@[simp] theorem relDim_bot_left : exc ⊥ A = 0 := relDim_of_le bot_le
@[simp] theorem relDim_bot : exc A ⊥ = rdim N A := by simp [relDim_of_ge]
@[simp] theorem relDim_nonneg₃ (A C : Submodule N N) : 0 ≤ exc A C := sub_nonneg.2 (dim_mono le_sup_right)
theorem relDim_le_realDim (A C : Submodule N N) : exc A C ≤ rdim N A := by simp [relDim_eq_sub_inf]
theorem relDim_le_one (A C : Submodule N N) : exc A C ≤ 1 := (relDim_le_realDim ..).trans ((realDim_le_of_injective _ A.injective_subtype).trans_eq realDim_self)
@[simp] theorem relDim_sup_self : exc (A ⊔ C) C = exc A C := relDim_of_ge le_sup_right
@[simp] theorem relDim_inf_self : exc A (A ⊓ C) = exc A C := (relDim_of_ge inf_le_left).trans relDim_eq_sub_inf.symm

@[gcongr] theorem relDim_mono (a : A ≤ A') (c : C' ≤ C) : exc A C ≤ exc A' C' := by
  refine (sub_le_sub_right (dim_mono (sup_le_sup_right a C)) _).trans (?_ : exc A' C ≤ _)
  rw [relDim_eq_sub_inf, relDim_eq_sub_inf]; exact sub_le_sub_left (dim_mono (inf_le_inf_left _ c)) _

theorem relDim_add (a : V ≤ W) (b : W ≤ U) : exc U V = exc U W + exc W V := by rw [relDim_of_ge a, relDim_of_ge b, relDim_of_ge (a.trans b)]; ring
theorem relDim_sup (A A' C : Submodule N N) : exc (A ⊔ A') C = exc A (A' ⊔ C) + exc A' C := by unfold exc; rw [sup_assoc]; ring
theorem relDim_sup_le (A A' C : Submodule N N) : exc (A ⊔ A') C ≤ exc A C + exc A' C := by rw [relDim_sup]; gcongr; exact le_sup_right
theorem relDim_triangle₃ (A W C : Submodule N N) : exc A C ≤ exc A W + exc W C := by
  refine (relDim_mono (le_sup_left (b := W)) le_rfl).trans ?_
  rw [relDim_sup]; gcongr; exact le_sup_left
theorem relDim_inf (A C C' : Submodule N N) : exc A (C ⊓ C') = exc A C + exc (A ⊓ C) C' := by simp only [relDim_eq_sub_inf]; rw [inf_assoc]; ring

theorem relDim_img_eq_relDim_pre : exc (img A f) C = exc A (pre C f) := by
  have := dim_map (C.mkQ ∘ₗ LinearMap.toSpanSingleton N N f) A
  rwa [map_comp, dim_map, LinearMap.ker_comp, ker_mkQ, ← relDim_eq_sub_inf, ← relDim_eq_sub_inf] at this

theorem relDim_img_le (A C : Submodule N N) (f : N) : exc (img A f) (img C f) ≤ exc A C := relDim_img_eq_relDim_pre.trans_le (relDim_mono le_rfl (img_le_iff_le_pre.1 le_rfl))
theorem dim_img_le (A : Submodule N N) (f : N) : rdim N (img A f) ≤ ‖f‖ := (dim_mono ((img_mono le_top).trans_eq img_top)).trans_eq (realDim_span_singleton f)

theorem relDim_img_img_le_norm_sub (A : Submodule N N) (f g : N) : exc (img A f) (img A g) ≤ ‖f - g‖ :=
  (relDim_mono (by simpa using img_add_le (U := A) (f := f - g) (g := g)) le_rfl).trans (relDim_sup_self.trans_le ((relDim_le_realDim ..).trans (dim_img_le ..)))

theorem relDim_self_img_le (A : Submodule N N) (f : N) : exc A (img A f) ≤ exc (img A f) A + (1 - ‖f‖) := by
  have a := relDim_img_eq_relDim_pre (A := ⊤) (f := f) (C := ⊥)
  rw [relDim_bot, img_top, realDim_span_singleton, relDim_of_ge le_top, realModuleDim_congr topEquiv, realDim_self] at a
  have b := relDim_triangle₃ A (pre ⊥ f) ⊥
  simp only [← relDim_img_eq_relDim_pre, relDim_bot] at b
  unfold exc; rw [sup_comm]; linarith

theorem add_le_rank (a : V ≤ W) (b : W ≤ U) (k : f ∈ keeping W) : exc (img U f) W + exc (img W f) V ≤ exc (img U f) V := by
  conv_rhs => rw [← inf_eq_right.2 a, relDim_inf]
  gcongr; exact le_inf (img_mono b) (mem_keeping.1 k)

theorem rank_add_of_idem (a : V ≤ W) (b : W ≤ U) (k : e ∈ keeping W) (i : e * e = e) : exc (img U e) V = exc (img U e) W + exc (img W e) V := by
  refine le_antisymm ?_ (add_le_rank a b k)
  conv_lhs => rw [← inf_eq_right.2 a, relDim_inf]
  gcongr; rintro v ⟨⟨u, -, rfl⟩, m⟩; exact ⟨_, m, show u * e * e = u * e by rw [mul_assoc, i]⟩

theorem relDim_split_idempotent (i : e * e = e) (a : e ∈ keeping A) (c : e ∈ keeping C) : exc A C = exc (img A e) C + exc (img A (1 - e)) C := by
  have l : C ≤ pre C e := c
  conv_lhs => rw [← inf_eq_right.2 l, relDim_inf, ← relDim_img_eq_relDim_pre]
  rw [← relDim_sup_self (A := _ ⊓ _), ← relDim_sup_self (A := img A (1 - e))]
  congr 2
  refine le_antisymm (sup_le (fun v m => mem_sup.2 ⟨_, mul_mem_img m.1, v * e, m.2, by noncomm_ring⟩) le_sup_right) (sup_le_sup_right (img_le.2 fun u m => ?_) _)
  exact ⟨sub_mem (one_mem (keeping A)) a u m, by simp [mul_assoc, sub_mul, i]⟩

theorem relDim_img_img_of_idempotent (i : e * e = e) (c : e ∈ keeping C) : exc (img A e) (img C e) = exc (img A e) C := by
  rw [relDim_img_eq_relDim_pre, relDim_img_eq_relDim_pre]; congr 1
  exact le_antisymm (fun v m => mem_keeping.1 c m) fun v m => ⟨_, m, show v * e * e = v * e by rw [mul_assoc, i]⟩

end GaussianCohomology.Formula
