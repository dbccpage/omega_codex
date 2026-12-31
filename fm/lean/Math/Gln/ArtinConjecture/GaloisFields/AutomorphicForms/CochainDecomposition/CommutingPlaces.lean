import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CochainDecomposition.IsotypicRepresentations
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
open scoped TensorProduct Classical
noncomputable section
namespace ArtinGaloisProofs.IsotypicCochainTensor
variable {ι : Type} {G σ : ι → Type} [∀ i, Group (G i)] [∀ i, AddCommGroup (σ i)] [∀ i, Module ℂ (σ i)]
  {π : ∀ i, Representation ℂ (G i) (σ i)}

def Vals (π : ∀ i, Representation ℂ (G i) (σ i)) (U : ∀ i, Subgroup (G i)) (s : Finset ι) {V : Type} [AddCommGroup V]
    [Module ℂ V] (ρ : ∀ i, Representation ℂ (G i) V) (C : Set (Module.End ℂ V)) : Set V :=
  {z | ∃ φ : MultilinearMap ℂ (fun i : s => σ i) V,
    (∀ (i : s) g x, φ (Function.update x i (π i g (x i))) = ρ i g (φ x)) ∧ (∀ c ∈ C, ∀ x, c (φ x) = 0) ∧
    ∃ x, (∀ i : s, x i ∈ SubgroupFixedVectors₄ (π i) (U i)) ∧ φ x = z}

theorem surj (hg : ∀ i, Good (π i)) (U : ∀ i, Subgroup (G i)) (s : Finset ι) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : ∀ i, Representation ℂ (G i) V) (C : Set (Module.End ℂ V)),
      (∀ i ∈ s, Iso (π i) (ρ i)) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g h, Commute (ρ i g) (ρ j h)) →
      (∀ c ∈ C, ∀ i ∈ s, ∀ g, Commute c (ρ i g)) →
      ∀ y, (∀ i ∈ s, ∀ u ∈ U i, ρ i u y = y) → (∀ c ∈ C, c y = 0) → y ∈ Submodule.span ℂ (Vals π U s ρ C) := by
  induction s using Finset.induction_on with
  | empty =>
    intro V _ _ ρ C _ _ _ y _ hy
    have : IsEmpty (↥(∅ : Finset ι)) := ⟨fun i => (Finset.notMem_empty _ i.2)⟩
    exact Submodule.subset_span ⟨MultilinearMap.constOfIsEmpty ℂ _ y, fun i => isEmptyElim i, fun c hc x => hy c hc,
      fun i => isEmptyElim i, fun i => isEmptyElim i, rfl⟩
  | insert a s ha ih =>
    intro V _ _ ρ C hI hcm hC y hy hy'
    have ne : ∀ i ∈ s, i ≠ a := fun i hi e => ha (e ▸ hi)
    have ms : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have ma : a ∈ insert a s := Finset.mem_insert_self a s
    have cma : ∀ i ∈ s, ∀ g h, Commute (ρ i g) (ρ a h) := fun i hi => hcm i (ms i hi) a ma (ne i hi)
    let C' : Set (Module.End ℂ V) := C ∪ {c | ∃ i ∈ s, ∃ u ∈ U i, c = ρ i u - 1}
    have hC' : ∀ c ∈ C', ∀ g, Commute c (ρ a g) := by
      rintro c (hc | ⟨i, hi, u, hu, rfl⟩) g
      · exact hC c hc a ma g
      · exact (cma i hi u g).sub_left (Commute.one_left _)
    have h1 := split (hg a) (hI a ma) (U a) C' hC' (hy a ma) (by
      rintro c (hc | ⟨i, hi, u, hu, rfl⟩)
      · exact hy' c hc
      · simp [hy i (ms i hi) u hu])
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨f, hf, x0, hx0, rfl⟩
    let A := Intertwiners₃ (π a) (ρ a)
    let ρ' : ∀ i, Representation ℂ (G i) A := fun i => if hi : i ∈ s then
      { toFun := fun g => post (ρ i g) (cma i hi g)
        map_one' := LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => by simp [post])
        map_mul' := fun g h => LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => by simp [post]) } else 1
    have hρ' : ∀ i ∈ s, ∀ g (f : A) x, (ρ' i g f).1 x = ρ i g (f.1 x) := fun i hi g f x => by
      simp only [ρ', dif_pos hi]; rfl
    let C'' : Set (Module.End ℂ A) := {d | ∃ (c : Module.End ℂ V) (hc : c ∈ C), d = post c (hC c hc a ma)}
    have hI' : ∀ i ∈ s, Iso (π i) (ρ' i) := fun i hi => by
      obtain ⟨lam, hlam⟩ : ∃ lam : σ a →ₗ[ℂ] ℂ, ∃ x, lam x = 1 := by
        have := (hg a).1.1
        obtain ⟨x, hx⟩ := exists_ne (0 : σ a)
        obtain ⟨lam, hl⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
        exact ⟨(lam x)⁻¹ • lam, x, by simp [hl]⟩
      obtain ⟨x1, hx1⟩ := hlam
      let E := LinearEquiv.ofBijective (evL (π a) (ρ a)) ⟨intertwinerEval_injective (hg a), intertwinerEval_surjective (hI a ma)⟩
      let T : V →ₗ[ℂ] A := ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ lam.lTensor A) ∘ₗ E.symm.toLinearMap
      have hTE : ∀ t, T (evL (π a) (ρ a) t) = TensorProduct.rid ℂ A (lam.lTensor A t) := fun t =>
        congrArg (fun t => TensorProduct.rid ℂ A (lam.lTensor A t)) (E.symm_apply_apply t)
      have hT : ∀ g v, T (ρ i g v) = ρ' i g (T v) := fun g v => by
        obtain ⟨t, rfl⟩ := intertwinerEval_surjective (hI a ma) v
        rw [← intertwinerEval_post_rTensor (ρ i g) (cma i hi g) t, hTE, hTE]
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul f x => simp [ρ', dif_pos hi]
        | add p q hp hq => simp only [map_add, hp, hq]
      refine fun f _ => ?_
      have hf : T (evL (π a) (ρ a) (f ⊗ₜ x1)) = f := by simp [hTE, hx1]
      have hm : evL (π a) (ρ a) (f ⊗ₜ x1) ∈ ⨆ k : Intertwiners₃ (π i) (ρ i), LinearMap.range k.1 := hI i (ms i hi) Submodule.mem_top
      have := Submodule.mem_map_of_mem (f := T) hm
      rw [hf, Submodule.map_iSup] at this
      exact SetLike.le_def.1 (iSup_le fun k => le_iSup_of_le ⟨T ∘ₗ k.1, fun g x => (congrArg T (k.2 g x)).trans (hT g _)⟩
        (le_of_eq (LinearMap.range_comp k.1 T).symm)) this
    have hcm' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ g h, Commute (ρ' i g) (ρ' j h) := fun i hi j hj e g h =>
      LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => by
        simp only [Module.End.mul_apply, hρ' i hi, hρ' j hj]
        exact LinearMap.congr_fun (hcm i (ms i hi) j (ms j hj) e g h) (f.1 x))
    have hC'' : ∀ d ∈ C'', ∀ i ∈ s, ∀ g, Commute d (ρ' i g) := by
      rintro d ⟨c, hc, rfl⟩ i hi g
      refine LinearMap.ext fun f => Subtype.ext (LinearMap.ext fun x => ?_)
      simp only [Module.End.mul_apply, hρ' i hi]
      show c ((ρ' i g f).1 x) = ρ i g (c (f.1 x))
      rw [hρ' i hi]
      exact LinearMap.congr_fun (hC c hc i (ms i hi) g) (f.1 x)
    have h2 := ih A ρ' C'' hI' hcm' hC'' f (fun i hi u hu => Subtype.ext (LinearMap.ext fun x => by
        rw [hρ' i hi]
        exact sub_eq_zero.1 (LinearMap.congr_fun (hf (ρ i u - 1) (Or.inr ⟨i, hi, u, hu, rfl⟩)) x)))
      (by
        rintro d ⟨c, hc, rfl⟩
        exact Subtype.ext (hf c (Or.inl hc)))
    have h3 : f.1 x0 ∈ (Submodule.span ℂ (Vals π U s ρ' C'')).map
        ((LinearMap.applyₗ x0).comp A.subtype) := ⟨f, h2, rfl⟩
    rw [Submodule.map_span] at h3
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨_, ⟨ψ, hψ, hψC, x, hx, rfl⟩, rfl⟩
    let a' : ↥(insert a s) := ⟨a, ma⟩
    let r : (∀ i : ↥(insert a s), σ i) → ∀ i : s, σ i := fun z i => z ⟨i, ms i i.2⟩
    have r_self : ∀ z v, r (Function.update z a' v) = r z := fun z v => funext fun i =>
      Function.update_of_ne (fun e => ne i i.2 (congrArg Subtype.val e)) _ _
    have r_ne : ∀ (z : ∀ i : ↥(insert a s), σ i) (i : s) (v : σ i), r (Function.update z ⟨i, ms i i.2⟩ v) = Function.update (r z) i v := fun z i v => by
      funext j
      by_cases e : j = i
      · subst e; simp [r]
      · refine Eq.trans ?_ (Function.update_of_ne (β := fun k : s => σ k) e v (r z)).symm
        exact Function.update_of_ne (β := fun k : ↥(insert a s) => σ k) 
          (a := ⟨j, ms j j.2⟩) (a' := ⟨i, ms i i.2⟩) (fun h => e (Subtype.ext (congrArg Subtype.val h :))) v z
    have a_ne : ∀ (z : ∀ i : ↥(insert a s), σ i) (i : s) (v : σ i),
        Function.update (β := fun i : ↥(insert a s) => σ i) z ⟨i, ms i i.2⟩ v a' = z a' := fun z i v =>
      Function.update_of_ne (fun e => ne i i.2 (congrArg Subtype.val e).symm) _ _
    have cases' : ∀ i : ↥(insert a s), i = a' ∨ ∃ j : s, i = ⟨j, ms j j.2⟩ := fun i => by
      rcases Finset.mem_insert.1 i.2 with e | e
      · exact .inl (Subtype.ext e)
      · exact .inr ⟨⟨i, e⟩, rfl⟩
    let φ : MultilinearMap ℂ (fun i : ↥(insert a s) => σ i) V :=
      MultilinearMap.mk' (fun z => (ψ (r z)).1 (z a'))
        (fun z i p q => by
          rcases cases' i with rfl | ⟨j, rfl⟩
          · simp [r_self]
          · simp [r_ne, a_ne])
        (fun z i c p => by
          rcases cases' i with rfl | ⟨j, rfl⟩
          · simp [r_self]
          · simp [r_ne, a_ne])
    refine ⟨φ, fun i g z => ?_, fun c hc z => ?_, Function.update (fun i => if h : (i : ι) ∈ s then x ⟨i, h⟩ else 0) a' x0,
      fun i => ?_, ?_⟩
    · rcases cases' i with rfl | ⟨j, rfl⟩
      · simpa [φ, r_self] using (ψ (r z)).2 g (z a')
      · show (ψ (r _)).1 _ = ρ j g ((ψ (r z)).1 (z a'))
        rw [r_ne, a_ne, ← hρ' j j.2]
        exact congrArg (fun q : A => q.1 (z a')) (hψ j g (r z))
    · exact LinearMap.congr_fun (congrArg Subtype.val (hψC _ ⟨c, hc, rfl⟩ (r z))) (z a')
    · rcases cases' i with rfl | ⟨j, rfl⟩
      · simpa using hx0
      · rw [Function.update_of_ne fun e => ne j j.2 (congrArg Subtype.val e :)]
        simpa [j.2] using hx j
    · show (ψ (r _)).1 _ = (ψ x).1 x0
      rw [r_self, Function.update_self]
      exact congrArg (fun q => (ψ q).1 x0) (funext fun i => by simp [r, i.2])

end ArtinGaloisProofs.IsotypicCochainTensor
