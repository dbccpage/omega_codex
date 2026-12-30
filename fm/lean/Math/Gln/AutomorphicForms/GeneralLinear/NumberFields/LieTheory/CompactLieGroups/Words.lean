import Gln.AutomorphicForms.GeneralLinear.NumberFields.LieTheory.CompactLieGroups.SimpleRoots

open Matrix Function Complex Module
open scoped Classical ComplexOrder

noncomputable section
namespace GeneralLinearForms.Unique.WordsP
attribute [local instance 100] LieRing.ofAssociativeRing
open CompactLieGroupWeights SimpleP
variable {d d' r l : ℕ} {T : RealCoordinateSpace₂ r → Mat d} {T' : RealCoordinateSpace₂ r → Mat d'} {a : Fin l → RealWeightSpace r} {h : Fin l → RealCoordinateSpace₂ r} {e : Fin l → Mat d} {e' : Fin l → Mat d'}
  {μ c : RealWeightSpace r} {v : Fin d → ℂ} {v' : Fin d' → ℂ}

theorem word_nil : word e v [] = v := by simp [word]
theorem word_cons (i w) : word e v (i :: w) = (e i)ᴴ *ᵥ word e v w := by simp [word]
theorem lie_mulVec (x y : Mat d) (v) : x *ᵥ y *ᵥ v = y *ᵥ x *ᵥ v + ⁅x, y⁆ *ᵥ v := by simp [Ring.lie_def, sub_mulVec]
theorem shift {x : Mat d} (k : HasWt T c x) (m : v ∈ sp T μ) : x *ᵥ v ∈ sp T (μ + c) := mem_weightSpace_iff_forall.2 fun Z => by
  rw [lie_mulVec, k, mem_weightSpace_iff_forall.1 m, mulVec_smul, smul_mulVec, LinearMap.add_apply, ofReal_add, add_smul, coe_smul (c Z)]
theorem word_wt (L : Ladder T a h e) (m : v ∈ sp T μ) (w) : word e v w ∈ sp T (μ - (w.map a).sum) := by
  induction w with
  | nil => simpa [word_nil] using m
  | cons i w ih =>
    rw [word_cons]
    convert shift (wt_adj L.1 (L.2.1 i)) ih using 2
    rw [List.map_cons, List.sum_cons]; abel
theorem e_cons (L : Ladder T a h e) (m : v ∈ sp T μ) (i k w) : e i *ᵥ word e v (k :: w) =
    (e k)ᴴ *ᵥ e i *ᵥ word e v w + (if i = k then ((μ - (w.map a).sum) (h i) : ℂ) else 0) • word e v w := by
  rw [word_cons, lie_mulVec, L.2.2]
  split_ifs
  · rw [mem_weightSpace_iff_forall.1 (word_wt L m w)]
  · simp

variable (e e' v v') in
def both : Submodule ℂ ((Fin d → ℂ) × (Fin d' → ℂ)) := .span ℂ (Set.range fun w => (word e v w, word e' v' w))
theorem word_mem (w) : (word e v w, word e' v' w) ∈ both e e' v v' := Submodule.subset_span ⟨w, rfl⟩
theorem mem_gen {x} : x ∈ gen e v ↔ ∃ y, (x, y) ∈ both e e' v v' := by
  have : gen e v = (both e e' v v').map (.fst ℂ _ _) := by rw [both, Submodule.map_span, ← Set.range_comp]; rfl
  rw [this]; simp
variable (e e' v v') in
def Inv (M : Mat d) (M' : Mat d') : Prop := ∀ x y, (x, y) ∈ both e e' v v' → (M *ᵥ x, M' *ᵥ y) ∈ both e e' v v'
theorem inv_of {M M'} (k : ∀ w, (M *ᵥ word e v w, M' *ᵥ word e' v' w) ∈ both e e' v v') : Inv e e' v v' M M' := fun _ _ m =>
  (Submodule.span_le (p := (both e e' v v').comap ((toLin' M).prodMap (toLin' M')))).2 (by rintro _ ⟨w, rfl⟩; exact k w) m
theorem inv_f (i) : Inv e e' v v' (e i)ᴴ (e' i)ᴴ := inv_of fun w => by rw [← word_cons, ← word_cons]; exact word_mem _
variable (L : Ladder T a h e) (L' : Ladder T' a h e') (H : High T e μ v) (H' : High T' e' μ v')
include L L' H H'
theorem inv_T (Z) : Inv e e' v v' (T Z) (T' Z) := inv_of fun w => by
  rw [mem_weightSpace_iff_forall.1 (word_wt L H.2.1 w), mem_weightSpace_iff_forall.1 (word_wt L' H'.2.1 w)]
  exact Submodule.smul_mem _ _ (word_mem w)
theorem inv_e (i) : Inv e e' v v' (e i) (e' i) := inv_of fun w => by
  induction w with
  | nil => rw [word_nil, word_nil, H.2.2, H'.2.2]; exact zero_mem _
  | cons k w ih =>
    rw [e_cons L H.2.1, e_cons L' H'.2.1]
    exact add_mem (inv_f k _ _ ih) (Submodule.smul_mem _ _ (word_mem w))
theorem gram (n : star v ⬝ᵥ v = star v' ⬝ᵥ v') {p} (hp : p ∈ both e e' v v') : ∀ q ∈ both e e' v v', star p.1 ⬝ᵥ q.1 = star p.2 ⬝ᵥ q.2 := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ a b => intro q m; simp [add_dotProduct, a q m, b q m]
  | smul _ _ _ a => intro q m; simp [a q m]
  | mem _ k =>
    obtain ⟨w, rfl⟩ := k
    induction w with
    | cons i w ih =>
      intro q m
      simp only [word_cons, dot_adj, conjTranspose_conjTranspose]
      exact ih _ (inv_e L L' H H' i _ _ m)
    | nil =>
      intro q m
      simp only [word_nil]
      induction m using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ a b => simp [a, b]
      | smul _ _ _ a => simp [a]
      | mem _ k =>
        obtain ⟨_ | ⟨i, w⟩, rfl⟩ := k
        · simpa only [word_nil] using n
        · simp [word_cons, ← dot_adj, H.2.2, H'.2.2]
theorem iso (n : star v ⬝ᵥ v = star v' ⬝ᵥ v') (g : gen e v = ⊤) :
    ∃ B : Matrix (Fin d') (Fin d) ℂ, Bᴴ * B = 1 ∧ ∀ M M', Inv e e' v v' M M' → B * M = M' * B := by
  obtain ⟨s, hs⟩ := ((LinearMap.fst ℂ _ _).domRestrict (both e e' v v')).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 fun x => by
    obtain ⟨y, m⟩ := (mem_gen (e' := e') (v' := v')).1 (g ▸ Submodule.mem_top : x ∈ gen e v); exact ⟨⟨_, m⟩, rfl⟩)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d') (Fin d) ℂ, ∀ x, (x, B *ᵥ x) ∈ both e e' v v' :=
    ⟨LinearMap.toMatrix' ((LinearMap.snd ℂ _ _).domRestrict _ ∘ₗ s), fun x => by
      rw [LinearMap.toMatrix'_mulVec]
      convert (s x).2 using 1
      exact Prod.ext (LinearMap.congr_fun hs x).symm rfl⟩
  refine ⟨B, toLin'.injective (LinearMap.ext fun y => sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 ?_)), fun M M' k => toLin'.injective (LinearMap.ext fun x => ?_)⟩
  · generalize hx : toLin' (Bᴴ * B) y - toLin' 1 y = x
    nth_rw 2 [← hx]
    rw [toLin'_apply, toLin'_apply, one_mulVec, dotProduct_sub, ← mulVec_mulVec, ← dot_adj]
    exact sub_eq_zero.2 (gram L L' H H' n (hB x) _ (hB y)).symm
  · have m := sub_mem (hB (M *ᵥ x)) (k _ _ (hB x))
    have := gram L L' H H' n m _ m
    rw [Prod.mk_sub_mk, sub_self, dotProduct_zero] at this
    simpa using sub_eq_zero.1 (dotProduct_star_self_eq_zero.1 this.symm)

end WordsP
open CompactLieGroupWeights WordsP
theorem s_words : St_words := by
  intro d r l T a h e μ v L H
  refine ⟨word_wt L H.2.1, fun x m => ?_, fun i => ?_, fun d' T' e' v' L' H' g => ?_⟩
  · obtain ⟨y, m⟩ := (mem_gen (e' := e) (v' := v)).1 m
    exact ⟨fun Z => mem_gen.2 ⟨_, inv_T L L H H Z _ _ m⟩, fun i => ⟨mem_gen.2 ⟨_, inv_e L L H H i _ _ m⟩, mem_gen.2 ⟨_, inv_f i _ _ m⟩⟩⟩
  · rw [← dotProduct_star_self_eq_zero]
    nth_rw 1 [word_cons]
    rw [dot_adj, conjTranspose_conjTranspose, e_cons L H.2.1]
    simp [word_nil, H.2.2, H.1]
  · have p := dotProduct_star_self_pos_iff.2 H.1
    have p' := dotProduct_star_self_pos_iff.2 H'.1
    obtain ⟨s, hs⟩ : ∃ s : ℝ, (s : ℂ) * s = star v ⬝ᵥ v / star v' ⬝ᵥ v' := by
      obtain ⟨t, t0, k⟩ := RCLike.pos_iff_exists_ofReal.1 (div_pos p p')
      exact ⟨√t, by rw [← ofReal_mul, Real.mul_self_sqrt t0.le]; exact k⟩
    have n : star v ⬝ᵥ v = star ((s : ℂ) • v') ⬝ᵥ (s : ℂ) • v' := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_def, conj_ofReal, hs, smul_eq_mul, div_mul_cancel₀ _ p'.ne']
    have H2 : High T' e' μ ((s : ℂ) • v') := ⟨fun z => p.ne' (by rw [n, z, dotProduct_zero]), Submodule.smul_mem _ _ H'.2.1, fun i => by rw [mulVec_smul, H'.2.2, smul_zero]⟩
    obtain ⟨B, u, k⟩ := iso L L' H H2 n g
    exact ⟨B, u, fun Z => k _ _ (inv_T L L' H H2 Z), fun i => ⟨k _ _ (inv_e L L' H H2 i), k _ _ (inv_f i)⟩⟩

end GeneralLinearForms.Unique
