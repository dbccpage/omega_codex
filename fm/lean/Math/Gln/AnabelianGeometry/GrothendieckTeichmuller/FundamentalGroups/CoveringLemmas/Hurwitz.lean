import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Classical

private noncomputable def ConjugateGenerator {I : Type} (x : I) (c : FreeGroup I) : FreeGroup I →* FreeGroup I :=
  FreeGroup.lift fun i => if i = x then c * .of x * c⁻¹ else .of i

private theorem conjugateGenerator_self {I : Type} (x : I) (c : FreeGroup I) :
    ConjugateGenerator x c (.of x) = c * .of x * c⁻¹ := by simp [ConjugateGenerator]

private theorem conjugateGenerator_of_ne {I : Type} {x i : I} (c : FreeGroup I) (h : i ≠ x) :
    ConjugateGenerator x c (.of i) = .of i := by simp [ConjugateGenerator, h]

private theorem exists_freeGroup_aut_conj_generator {I : Type} {x y : I} (h : y ≠ x) : ∃ θ : FreeGroup I ≃* FreeGroup I,
    θ (.of x) = .of y * .of x * (.of y)⁻¹ ∧ ∀ i, i ≠ x → θ (.of i) = .of i := by
  refine ⟨MonoidHom.toMulEquiv (ConjugateGenerator x (.of y)) (ConjugateGenerator x (.of y)⁻¹) ?_ ?_, conjugateGenerator_self _ _,
    fun i hi => conjugateGenerator_of_ne _ hi⟩
  all_goals
    refine FreeGroup.ext_hom _ _ fun i => ?_
    by_cases hi : i = x
    · subst hi
      simp only [MonoidHom.comp_apply, conjugateGenerator_self, map_mul, map_inv, conjugateGenerator_of_ne _ h, MonoidHom.id_apply]
      group
    · simp only [MonoidHom.comp_apply, conjugateGenerator_of_ne _ hi, MonoidHom.id_apply]

private theorem exists_hurwitz_aut_of_perm {I : Type} {L L' : List I} (h : L.Perm L') : L.Nodup →
    ∃ θ : FreeGroup I ≃* FreeGroup I, (∀ i, IsConj (FreeGroup.of i) (θ (FreeGroup.of i))) ∧
    (∀ i, i ∉ L → θ (.of i) = .of i) ∧
    θ (L'.map FreeGroup.of).prod = (L.map FreeGroup.of).prod := by
  induction h with
  | nil => exact fun _ => ⟨MulEquiv.refl _, fun _ => IsConj.refl _, fun _ _ => rfl, rfl⟩
  | cons x _ ih =>
    intro hn
    obtain ⟨hx, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨θ, a, b, c⟩ := ih hn
    refine ⟨θ, a, fun i hi => b i fun k => hi (List.mem_cons_of_mem _ k), ?_⟩
    simp only [List.map_cons, List.prod_cons, map_mul, c, b x hx]
  | swap x y l =>
    intro hn
    obtain ⟨hy, hn⟩ := List.nodup_cons.1 hn
    obtain ⟨hx, -⟩ := List.nodup_cons.1 hn
    have hyx : y ≠ x := fun k => hy (k ▸ List.mem_cons_self)
    obtain ⟨θ, a, b⟩ := exists_freeGroup_aut_conj_generator hyx
    refine ⟨θ, fun i => ?_, fun i hi => b i fun k => hi (by simp [k]), ?_⟩
    · by_cases hi : i = x
      · subst hi
        exact isConj_iff.2 ⟨_, a.symm⟩
      · rw [b i hi]
    · have : θ (l.map FreeGroup.of).prod = (l.map FreeGroup.of).prod := by
        rw [map_list_prod, List.map_map]
        congr 1
        exact List.map_congr_left fun i hi => b i fun k => hx (k ▸ hi)
      simp only [List.map_cons, List.prod_cons, map_mul, this, a, b y hyx]
      group
  | trans p _ ih ih' =>
    intro hn
    obtain ⟨θ, a, b, c⟩ := ih hn
    obtain ⟨θ', a', b', c'⟩ := ih' (p.nodup_iff.1 hn)
    refine ⟨θ'.trans θ, fun i => (a i).trans (θ.toMonoidHom.map_isConj (a' i)), fun i hi => ?_, ?_⟩
    · rw [MulEquiv.trans_apply, b' i fun k => hi (p.mem_iff.2 k), b i hi]
    · rw [MulEquiv.trans_apply, c', c]

theorem hurwitz_move_holds  :
    Hur := by
  intro I L L' hn h
  obtain ⟨θ, a, -, c⟩ := exists_hurwitz_aut_of_perm h hn
  exact ⟨θ, a, c⟩

end PadicSections.GrothendieckTeichmullerTheory.T
