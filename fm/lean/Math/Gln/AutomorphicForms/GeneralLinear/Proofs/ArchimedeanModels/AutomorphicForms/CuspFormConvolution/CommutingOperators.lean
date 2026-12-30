import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness

namespace GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors
open Module.End

theorem prod_eig {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} (A : ι → Module.End ℂ V) (c : ι → ℂ) (w : V) (h : ∀ i, A i w = c i • w) (l : List ι) :
    (l.map A).prod w = (l.map c).prod • w := by
  induction l with
  | nil => simp
  | cons i l ih => rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, h i, smul_smul, mul_comm]

theorem pure (hje : ConverseTheoremPreliminaries.JointEigenvectorsSpan) {V : Type} [AddCommGroup V] [Module ℂ V] (b : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hb : ∀ x, b x x = 0 → x = 0)
    {ι : Type} (l : List ι) (hl : ∀ i, i ∈ l) (A : ι → Module.End ℂ V) (hc : ∀ i j, Commute (A i) (A j)) (hs : ∀ i x y, b (A i x) y = b x (A i y))
    (T : Module.End ℂ V) (hT : T = (l.map A).prod) (hfd : ∀ c ≠ 0, FiniteDimensional ℂ (eigenspace T c))
    (hsp : ∀ φ, (∀ c ≠ 0, ∀ e ∈ eigenspace T c, b φ e = 0) → T (T φ) = 0) (v : V) (hv : T (T v) ≠ 0) :
    ∃ c : ι → ℂ, (∀ i, c i ≠ 0) ∧ (∃ φ, φ ≠ 0 ∧ ∀ i, A i φ = c i • φ) ∧ ∃ d, d ≠ 0 ∧ ∀ w, (∀ i, A i w = c i • w) → w ∈ eigenspace T d := by
  obtain ⟨d, hd, e, he, hve⟩ : ∃ d, d ≠ 0 ∧ ∃ e ∈ eigenspace T d, b v e ≠ 0 := by
    by_contra hn
    refine hv (hsp v fun c hc e he => ?_)
    by_contra h
    exact hn ⟨c, hc, e, he, h⟩
  have he0 : e ≠ 0 := fun h => hve (by rw [h, map_zero])
  have := hfd d hd
  have hAT : ∀ i, Commute (A i) T := fun i => by
    rw [hT]
    refine Commute.list_prod_right _ _ fun x hx => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact hc i j
  have hk : ∀ i, ∀ x ∈ eigenspace T d, A i x ∈ eigenspace T d := fun i x hx => by
    rw [mem_eigenspace_iff] at hx ⊢
    have := congrArg (fun S : Module.End ℂ V => S x) (hAT i).eq
    simp only [Module.End.mul_apply] at this
    rw [← this, hx, map_smul]
  let A' : ι → Module.End ℂ (eigenspace T d) := fun i => (A i).restrict (hk i)
  have hA' : ∀ i x, ((A' i x : eigenspace T d) : V) = A i x.1 := fun i x => rfl
  have H := hje (eigenspace T d) (b.domRestrict₁₂ (eigenspace T d) (eigenspace T d)) (insert 1 (Set.range A'))
    (fun x hx => Subtype.ext (hb x.1 hx))
    (by
      rintro S (rfl | ⟨i, rfl⟩) S' (rfl | ⟨j, rfl⟩)
      · exact Commute.refl _
      · exact Commute.one_left _
      · exact Commute.one_right _
      · refine LinearMap.ext fun x => Subtype.ext ?_
        have := congrArg (fun S : Module.End ℂ V => S x.1) (hc i j).eq
        simp only [Module.End.mul_apply] at this
        exact this)
    (by
      rintro S (rfl | ⟨i, rfl⟩)
      · exact ⟨1, Set.mem_insert _ _, 1, Set.mem_insert _ _, fun x y => rfl⟩
      · exact ⟨A' i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, 1, Set.mem_insert _ _, fun x y => hs i x.1 y.1⟩)
  obtain ⟨φ, hφ, hφ0⟩ : ∃ φ : eigenspace T d, (∀ S ∈ insert 1 (Set.range A'), ∃ c : ℂ, S φ = c • φ) ∧ φ ≠ 0 := by
    by_contra hn
    have h0 : Submodule.span ℂ {x : eigenspace T d | ∀ S ∈ insert 1 (Set.range A'), ∃ c : ℂ, S x = c • x} = ⊥ :=
      Submodule.span_eq_bot.2 fun x hx => by
        by_contra h
        exact hn ⟨x, hx, h⟩
    rw [h0] at H
    have : (⟨e, he⟩ : eigenspace T d) ∈ (⊥ : Submodule ℂ (eigenspace T d)) := H ▸ Submodule.mem_top
    exact he0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 this))
  choose c hcc using fun i => hφ (A' i) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hc1 : ∀ i, A i φ.1 = c i • φ.1 := fun i => congrArg Subtype.val (hcc i)
  have hφ1 : φ.1 ≠ 0 := fun h => hφ0 (Subtype.ext h)
  have hp : (l.map c).prod = d := by
    have h1 := prod_eig A c φ.1 hc1 l
    rw [← hT, mem_eigenspace_iff.1 φ.2] at h1
    exact (smul_left_injective ℂ hφ1 h1).symm
  refine ⟨c, fun i hi => hd ?_, ⟨φ.1, hφ1, hc1⟩, d, hd, fun w hw => ?_⟩
  · rw [← hp]
    exact List.prod_eq_zero (List.mem_map.2 ⟨i, hl i, hi⟩)
  · rw [mem_eigenspace_iff, hT, prod_eig A c w hw l, hp]

end GeneralLinearForms.Proofs₂.CuspFormJointEigenvectors
