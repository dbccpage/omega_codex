import Mathlib

open Function

namespace ArtinSoluble.Lovasz

variable {Λ : Type} [Ring Λ] {P Y Y' : Type} [AddCommGroup Y] [Module Λ Y] [AddCommGroup Y'] [Module Λ Y']
  [AddCommGroup P] [Module Λ P]

scoped instance finiteHom [Finite Y] [Finite Y'] : Finite (Y →ₗ[Λ] Y') := DFunLike.finite _

scoped instance finiteQuot [Finite Y] (N : Submodule Λ Y) : Finite (Y ⧸ N) :=
  Finite.of_surjective _ N.mkQ_surjective

theorem card_hom_eq_sum [Finite Y] [Finite P] [Fintype (Submodule Λ P)] [DecidableLT (Submodule Λ P)]
    (N : Submodule Λ P) :
    Nat.card (Y →ₗ[Λ] N) = Nat.card {f : Y →ₗ[Λ] P // LinearMap.range f = N} +
      ∑ N' with N' < N, Nat.card {f : Y →ₗ[Λ] P // LinearMap.range f = N'} := by
  classical
  have := Fintype.ofFinite (Y →ₗ[Λ] P)
  let e : (Y →ₗ[Λ] N) ≃ {f : Y →ₗ[Λ] P // LinearMap.range f ≤ N} :=
    ⟨fun f => ⟨N.subtype ∘ₗ f, by rintro _ ⟨y, rfl⟩; exact (f y).2⟩,
      fun f => f.1.codRestrict N fun y => f.2 ⟨y, rfl⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e,
    ← Finset.sum_insert (f := fun N' => Nat.card {f : Y →ₗ[Λ] P // LinearMap.range f = N'}) (by simp)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1; ext; simp [le_iff_eq_or_lt]

theorem exists_surjective_of_card_eq [Finite Y] [Finite Y']
    (h : ∀ N : Submodule Λ Y', Nat.card (Y →ₗ[Λ] N) = Nat.card (Y' →ₗ[Λ] N)) : ∃ f : Y →ₗ[Λ] Y', Surjective f := by
  classical
  have := Fintype.ofFinite (Submodule Λ Y')
  have key : ∀ N, Nat.card {f : Y →ₗ[Λ] Y' // LinearMap.range f = N} =
      Nat.card {f : Y' →ₗ[Λ] Y' // LinearMap.range f = N} := fun N => by
    induction N using WellFoundedLT.induction with | _ N ih => ?_
    have := h N
    rw [card_hom_eq_sum, card_hom_eq_sum, Finset.sum_congr rfl fun N' hN' => ih N' (Finset.mem_filter.1 hN').2] at this
    exact Nat.add_right_cancel this
  obtain ⟨e⟩ := Finite.card_eq.1 (key ⊤)
  exact ⟨_, LinearMap.range_eq_top.1 (e.symm ⟨LinearMap.id, LinearMap.range_id⟩).2⟩

theorem nonempty_equiv [Finite Y] [Finite Y']
    (h : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M], Nat.card (Y →ₗ[Λ] M) = Nat.card (Y' →ₗ[Λ] M)) :
    Nonempty (Y ≃ₗ[Λ] Y') := by
  obtain ⟨f, hf⟩ := exists_surjective_of_card_eq (Y := Y) (Y' := Y') fun N => h N
  obtain ⟨g, hg⟩ := exists_surjective_of_card_eq (Y := Y') (Y' := Y) fun N => (h N).symm
  exact ⟨.ofBijective f (hf.bijective_of_nat_card_le (Nat.card_le_card_of_surjective _ hg))⟩

theorem exists_surjective [Finite Y] [Finite P] [Module.Projective Λ P]
    (h : ∀ (T : Type) [AddCommGroup T] [Module Λ T] [Finite T] [IsSimpleModule Λ T],
      Nat.card (Y →ₗ[Λ] T) ≤ Nat.card (P →ₗ[Λ] T)) : ∃ f : P →ₗ[Λ] Y, Surjective f := by
  induction hn : Nat.card Y using Nat.strong_induction_on generalizing Y with | _ n ih => ?_
  rcases subsingleton_or_nontrivial Y with hY | hY
  · exact ⟨0, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨T, hT⟩ := IsAtomic.exists_atom (Submodule Λ Y)
  have hs : IsSimpleModule Λ T := isSimpleModule_iff_isAtom.2 hT
  have : Nontrivial T := hs.nontrivial
  obtain ⟨f', hf'⟩ := ih (Nat.card (Y ⧸ T)) (by
      rw [← hn, T.card_eq_card_quotient_mul_card]
      exact lt_mul_left Nat.card_pos Finite.one_lt_card) (Y := Y ⧸ T)
    (fun T' _ _ _ _ => (Nat.card_le_card_of_injective (· ∘ₗ T.mkQ) fun _ _ => T.linearMap_qext (f := _) (g := _)).trans (h T')) rfl
  obtain ⟨f, rfl⟩ := Module.projective_lifting_property T.mkQ f' T.mkQ_surjective
  by_contra! H
  have hc : ∀ g : P →ₗ[Λ] Y, T.mkQ ∘ₗ g = T.mkQ ∘ₗ f → IsCompl T (LinearMap.range g) := fun g hg => by
    have : T ⊔ LinearMap.range g = ⊤ := by
      rw [← Submodule.map_mkQ_eq_top, ← LinearMap.range_comp, hg, LinearMap.range_eq_top.2 hf']
    refine ⟨hT.not_le_iff_disjoint.1 fun hle => H g (LinearMap.range_eq_top.1 ?_), codisjoint_iff.2 this⟩
    rwa [sup_eq_right.2 hle] at this
  have hp : ∀ g : P →ₗ[Λ] T, ∃ q : Y →ₗ[Λ] T, q ∘ₗ f = g ∧ ∀ t : T, q t = t := fun g => by
    have c := hc (f - T.subtype ∘ₗ g) (by ext; simp)
    refine ⟨T.projectionOnto _ c, LinearMap.ext fun x => ?_, by simp⟩
    have := Submodule.projectionOnto_apply_right c ⟨_, x, rfl⟩
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply, map_sub,
      Submodule.projectionOnto_apply_left, sub_eq_zero] using this
  have hb := Surjective.bijective_of_nat_card_le (f := fun q : Y →ₗ[Λ] T => q ∘ₗ f)
    (fun g => (hp g).imp fun _ h => h.1) (h T)
  obtain ⟨q, hq, hq'⟩ := hp 0
  obtain rfl : q = 0 := hb.1 (by simpa using hq)
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  exact ht (hq' t).symm

theorem exists_efface [Finite P] (K : Submodule Λ P) (T : Type) [AddCommGroup T] [Module Λ T] [Finite T] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module Λ M) (_ : Finite M) (i : T →ₗ[Λ] M), Injective i ∧
      ∀ g : K →ₗ[Λ] T, ∃ f : P →ₗ[Λ] M, ∀ x : K, f x = i (g x) := by
  classical
  have := Fintype.ofFinite (K →ₗ[Λ] T)
  let a : ((K →ₗ[Λ] T) → K) →ₗ[Λ] T × ((K →ₗ[Λ] T) → P) :=
    (-∑ g : K →ₗ[Λ] T, g ∘ₗ LinearMap.proj g).prod (K.subtype.compLeft _)
  refine ⟨_ ⧸ LinearMap.range a, inferInstance, inferInstance, inferInstance,
    Submodule.mkQ _ ∘ₗ LinearMap.inl _ _ _, (injective_iff_map_eq_zero _).2 fun t ht => ?_, fun g =>
    ⟨Submodule.mkQ _ ∘ₗ LinearMap.inr _ _ _ ∘ₗ LinearMap.single Λ (fun _ => P) g, fun x => ?_⟩⟩
  · obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 ht
    obtain rfl : x = 0 := funext fun g => Subtype.ext (congrFun (congrArg Prod.snd hx) g)
    simpa using (congrArg Prod.fst hx).symm
  · refine (Submodule.Quotient.eq _).2 ⟨Pi.single g x, Prod.ext ?_ (funext fun g' => ?_)⟩
    · simp [a, Pi.single_apply, apply_ite]
    · by_cases h : g' = g <;> simp [a, h]

theorem exists_exact {Q : Type} [AddCommGroup Q] [Module Λ Q] [Finite Q] [Module.Projective Λ Q]
    [Finite P] (π : P →ₗ[Λ] Y) (hπ : Surjective π)
    (h : ∀ (M : Type) [AddCommGroup M] [Module Λ M] [Finite M] (T : Submodule Λ M),
      Nat.card (Y →ₗ[Λ] M ⧸ T) * Nat.card (P →ₗ[Λ] T) ≤ Nat.card (Y →ₗ[Λ] M) * Nat.card (Q →ₗ[Λ] T)) :
    ∃ r : Q →ₗ[Λ] P, Exact r π := by
  have := Finite.of_surjective _ hπ
  suffices ∃ r : Q →ₗ[Λ] LinearMap.ker π, Surjective r by
    obtain ⟨r, hr⟩ := this
    refine ⟨Submodule.subtype _ ∘ₗ r, LinearMap.exact_iff.2 ?_⟩
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hr]; simp
  refine exists_surjective fun T _ _ _ _ => ?_
  obtain ⟨M, _, _, _, i, hi, hf⟩ := exists_efface (LinearMap.ker π) T
  choose f hf using hf
  let N := LinearMap.range i
  let F : (Y →ₗ[Λ] M) × (LinearMap.ker π →ₗ[Λ] T) → P →ₗ[Λ] M := fun x => x.1 ∘ₗ π + f x.2
  have hF : ∀ x (k : LinearMap.ker π), F x k = i (x.2 k) := fun x k => by simp [F, hf]
  have hFi : Injective F := fun x y e => by
    have h2 : x.2 = y.2 := LinearMap.ext fun k => hi (by rw [← hF, e, hF])
    exact Prod.ext ((LinearMap.cancel_right hπ).1 (by simpa [F, h2] using e)) h2
  have hG : ∀ x, ∃ G : Y →ₗ[Λ] M ⧸ N, ∀ p, G (π p) = N.mkQ (F x p) := fun x =>
    ⟨(LinearMap.ker π).liftQ (N.mkQ ∘ₗ F x) (fun k hk => by simp [hF x ⟨k, hk⟩, N]) ∘ₗ
      (π.quotKerEquivOfSurjective hπ).symm.toLinearMap, fun p => by simp⟩
  choose G hG using hG
  have := Nat.card_le_card_of_injective (fun x => (G x, (F x - F (invFun G (G x))).codRestrict N fun p =>
    (Submodule.Quotient.eq N).1 ((hG x p).symm.trans (by
      rw [← Submodule.mkQ_apply, ← hG, invFun_eq (f := G) ⟨x, rfl⟩])))) fun x y e => hFi (by
    have h1 : G x = G y := congrArg Prod.fst e
    ext p
    simpa [h1] using congrArg (fun z => (z.2 p).1) e)
  rw [Nat.card_prod, Nat.card_prod] at this
  rw [Nat.card_congr ((LinearEquiv.refl Λ Q).arrowCongrAddEquiv (LinearEquiv.ofInjective i hi)).toEquiv]
  exact Nat.le_of_mul_le_mul_left (this.trans (h M N)) Nat.card_pos

end ArtinSoluble.Lovasz
