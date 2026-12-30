import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

section Symplectic

variable {L : Type} [AddCommGroup L] {E : LinearMap.BilinForm ℤ L}

private lemma linearIndependent_sum_elim_of_symplectic (hE : E.IsAlt) {g : ℕ}
    {u v : Fin g → L}
    (h : ∀ i j, E (u i) (u j) = 0 ∧ E (v i) (v j) = 0 ∧ E (u i) (v j) = if i = j then 1 else 0) :
    LinearIndependent ℤ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have key : ∀ y : L, ∑ k, c k * E y (Sum.elim u v k) = 0 := by
    intro y
    have := congrArg (E y) hc
    simpa [map_sum] using this
  have hv : ∀ j, c (.inr j) = 0 := by
    intro j
    have := key (u j)
    simpa [Fintype.sum_sum_type, (h _ _).1, (h _ _).2.2] using this
  have hu : ∀ j, c (.inl j) = 0 := by
    intro j
    have := key (v j)
    have hvu : ∀ i, E (v j) (u i) = if i = j then -1 else 0 := by
      intro i
      rw [← LinearMap.IsAlt.neg hE, (h i j).2.2]
      split_ifs <;> simp
    simpa [Fintype.sum_sum_type, hvu, (h _ _).2.1] using this
  rintro (j | j)
  · exact hu j
  · exact hv j


private lemma exists_symplectic_spanning (n : ℕ) :
    ∀ (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      (E : LinearMap.BilinForm ℤ L), Module.finrank ℤ L = n → E.IsAlt → Function.Bijective E →
      ∃ (g : ℕ) (u v : Fin g → L), (∀ i j, E (u i) (u j) = 0 ∧ E (v i) (v j) = 0 ∧
        E (u i) (v j) = if i = j then 1 else 0) ∧
        Submodule.span ℤ (Set.range (Sum.elim u v)) = ⊤ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L _ _ _ E hn hE hbij
  rcases subsingleton_or_nontrivial L with hL | hL
  · exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, Subsingleton.elim _ _⟩
  obtain ⟨e, f, hef⟩ : ∃ e f : L, E e f = 1 := by
    let b := Module.Free.chooseBasis ℤ L
    obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ L) := b.index_nonempty
    obtain ⟨e, he⟩ := hbij.2 (b.coord i)
    exact ⟨e, b i, by rw [he]; simp⟩
  have hfe : E f e = -1 := by rw [← LinearMap.IsAlt.neg hE, hef]
  have hee : E e e = 0 := hE.self_eq_zero e
  have hff : E f f = 0 := hE.self_eq_zero f
  let M : Submodule ℤ L := LinearMap.ker (E e) ⊓ LinearMap.ker (E f)
  have memM : ∀ y, y ∈ M ↔ E e y = 0 ∧ E f y = 0 := fun y => by simp [M]
  have heM : ∀ y : M, E e y = 0 := fun y => ((memM y).1 y.2).1
  have hfM : ∀ y : M, E f y = 0 := fun y => ((memM y).1 y.2).2
  have hMe : ∀ y : M, E y e = 0 := fun y => by
    rw [← LinearMap.IsAlt.neg hE, heM, neg_zero]
  have hMf : ∀ y : M, E y f = 0 := fun y => by
    rw [← LinearMap.IsAlt.neg hE, hfM, neg_zero]
  let p : L →ₗ[ℤ] L := LinearMap.id + (E f).smulRight e - (E e).smulRight f
  have hp : ∀ x, p x = x + E f x • e - E e x • f := fun x => by simp [p]
  have hpM : ∀ x, p x ∈ M := by
    intro x
    rw [memM, hp]
    simp [hef, hfe, hee, hff]
  have hpid : ∀ y : M, p y = y := fun y => by simp [hp, heM, hfM]
  have hx : ∀ x, x = p x - E f x • e + E e x • f := fun x => by rw [hp]; abel
  let P : L →ₗ[ℤ] M := LinearMap.codRestrict M p hpM
  let EM : LinearMap.BilinForm ℤ M := E.restrict M
  have hEM : ∀ y z : M, EM y z = E y z := fun _ _ => rfl
  have hEMalt : EM.IsAlt := fun y => hE.self_eq_zero (y : L)
  have hEMbij : Function.Bijective EM := by
    constructor
    · refine (injective_iff_map_eq_zero EM).2 fun y hy => ?_
      have hyL : E y = 0 := by
        ext x
        rw [hx x]
        have h1 : E y (p x) = 0 := by
          have := congrArg (fun φ => φ (P x)) hy
          simpa [hEM, P] using this
        simp [h1, hMe, hMf]
      exact Subtype.ext (hbij.1 (hyL.trans (map_zero E).symm))
    · intro ψ
      obtain ⟨x, hxψ⟩ := hbij.2 (ψ ∘ₗ P)
      refine ⟨P x, LinearMap.ext fun z => ?_⟩
      have hPz : P z = z := Subtype.ext (hpid z)
      have := congrArg (fun φ => φ (z : L)) hxψ
      simp only [LinearMap.comp_apply, hPz] at this
      rw [hEM]
      simp [P, hp, heM, hfM, this]
  let Φ : M × (ℤ × ℤ) →ₗ[ℤ] L := M.subtype.coprod
    ((LinearMap.toSpanSingleton ℤ L e).coprod (LinearMap.toSpanSingleton ℤ L f))
  have hΦ : ∀ m a c, Φ (m, a, c) = (m : L) + a • e + c • f := fun m a c => by
    simp [Φ, add_assoc]
  have hΦbij : Function.Bijective Φ := by
    constructor
    · refine (injective_iff_map_eq_zero Φ).2 ?_
      rintro ⟨m, a, c⟩ h
      rw [hΦ] at h
      have hc : c = 0 := by simpa [heM, hee, hef] using congrArg (E e) h
      have ha : a = 0 := by simpa [hfM, hff, hfe] using congrArg (E f) h
      subst hc ha
      simp only [zero_smul, add_zero] at h
      have hm : m = 0 := Subtype.ext h
      simp [hm]
    · intro x
      refine ⟨(P x, -E f x, E e x), ?_⟩
      rw [hΦ]
      conv_rhs => rw [hx x]
      simp [P, sub_eq_add_neg]
  have hrank : Module.finrank ℤ M + 2 = n := by
    rw [← hn, ← (LinearEquiv.ofBijective Φ hΦbij).finrank_eq, Module.finrank_prod,
      Module.finrank_prod, Module.finrank_self]
  obtain ⟨g, u', v', hrel, hspan⟩ := ih _ (by omega) M EM rfl hEMalt hEMbij
  let u : Fin (g + 1) → L := Fin.cons e fun i => (u' i : L)
  let v : Fin (g + 1) → L := Fin.cons f fun i => (v' i : L)
  refine ⟨g + 1, u, v, fun i j => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [u, v, hee, hff, hef]
    · simp [u, v, heM, hfM, (Fin.succ_ne_zero j).symm]
    · simp [u, v, hMe, hMf, Fin.succ_ne_zero i]
    · simpa [u, v, hEM] using hrel i j
  · refine eq_top_iff.2 fun x _ => ?_
    set S := Submodule.span ℤ (Set.range (Sum.elim u v))
    have hS : ∀ y : M, (y : L) ∈ S := by
      intro y
      have hy : y ∈ Submodule.span ℤ (Set.range (Sum.elim u' v')) := by rw [hspan]; trivial
      have := Submodule.mem_map_of_mem (f := M.subtype) hy
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rcases k with k | k
      · exact ⟨.inl k.succ, by simp [u]⟩
      · exact ⟨.inr k.succ, by simp [v]⟩
    have he : e ∈ S := Submodule.subset_span ⟨.inl 0, by simp [u]⟩
    have hf : f ∈ S := Submodule.subset_span ⟨.inr 0, by simp [v]⟩
    rw [hx x]
    exact S.add_mem (S.sub_mem (hS (P x)) (S.smul_mem _ he)) (S.smul_mem _ hf)

end Symplectic

theorem Theta.frobenius_proof [UptoEnergy] : Frobenius := by
  intro L _ _ _ E hE hbij
  obtain ⟨g, u, v, hrel, hspan⟩ := exists_symplectic_spanning _ L E rfl hE hbij
  refine ⟨g, Module.Basis.mk (linearIndependent_sum_elim_of_symplectic hE hrel) hspan.ge,
    fun i j => ?_⟩
  simpa using hrel i j

end AbcNumberFields.Torelli
