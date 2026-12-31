import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Domain
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinSoluble.L.Rep.WideToriPoints
open Iwasawa Polynomial
variable {p : ℕ} [Fact p.Prime] {G R ι : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (Λ : Type) [CommRing Λ] [CommRing R]

include p in
theorem linearIndependent_of : LinearIndependent Λ (of Λ : G → _) := linearIndependent_iff'.2 fun s c h g hg => by
  classical
  obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup (p := p) (((s.erase g).finite_toSet.image (·⁻¹ * g)).isClosed.compl_mem_nhds
    fun ⟨a, m, e⟩ => Finset.ne_of_mem_erase m (inv_mul_eq_one.1 e))
  have : ∑ a ∈ s, (if (a : G ⧸ U.toSubgroup) = g then c a else 0) = 0 := by
    simpa [Finsupp.single_apply] using congrArg (fun x => (proj U x).coeff (g : G ⧸ U.toSubgroup)) h
  rwa [Finset.sum_eq_single_of_mem g hg fun a m n => if_neg fun e => hU (QuotientGroup.eq.1 e) ⟨a, Finset.mem_erase.2 ⟨n, m⟩, rfl⟩,
    if_pos rfl] at this

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] {E : Edge p G}

theorem ker_map {ε} (h : E.IsHom E ε) (e : ∀ g, ε (ε g) = ε g) :
    RingHom.ker (Edge.map h (.id Λ)) = (RingHom.ker (push Λ ε)).map (algebraMap _ (E.𝔸 Λ)) := by
  refine le_antisymm (fun r hr => ?_) (Ideal.map_le_iff_le_comap.2 fun a ha => by simp [RingHom.mem_ker.1 ha])
  set J := (RingHom.ker (push Λ ε)).map (algebraMap _ (E.𝔸 Λ))
  have : IsHausdorff ((E.𝕀 Λ).map (algebraMap _ (_ ⧸ J))) (_ ⧸ J) :=
    IsHausdorff.map_algebraMap_iff.2 (.of_le_jacobson _ _ (IsAdicComplete.le_jacobson_bot _))
  rw [← Ideal.Quotient.eq_zero_iff_mem, Bdry.hom_ext ((E.𝕀 Λ).map (algebraMap _ (_ ⧸ J))) (F := Ideal.Quotient.mk J)
    (F' := (Ideal.Quotient.mk J).comp (Edge.map h (.id Λ))) (fun _ m => Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ m))
    fun a => Ideal.Quotient.eq.2 ?_, RingHom.comp_apply, RingHom.mem_ker.1 hr, map_zero]
  have m : a - push Λ ε a ∈ RingHom.ker (push Λ ε) := by
    rw [RingHom.mem_ker, map_sub, push_push, show ε.comp ε = ε from DFunLike.ext _ _ e, sub_self]
  simpa using Ideal.mem_map_of_mem (algebraMap _ (E.𝔸 Λ)) m

theorem exists_retract [Finite ι] (D : Subgroup G) (g : ι → G)
    (h : ∀ i, ∃ a : G →ₜ* Multiplicative ℤ_[p], D ≤ a.toMonoidHom.ker ∧ a (g i) = .ofAdd 1 ∧ ∀ j ≠ i, a (g j) = 1) :
    ∃ ε : G →ₜ* G, (∀ t, ε (ε t) = ε t) ∧ (∀ d ∈ D, ε d = d) ∧ {t | ε t = 1} = (Subgroup.closure (.range g)).topologicalClosure := by
  classical
  choose a a0 a1 a2 using h
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) g
  obtain ⟨q, hq⟩ : ∃ q : G →* Multiplicative (ι → ℤ_[p]), ∀ t, q t = .ofAdd fun i => (a i t).toAdd :=
    ⟨.mk' (fun t => .ofAdd fun i => (a i t).toAdd) fun _ _ => funext fun i => map_mul (a i) _ _, fun _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : G →ₜ* G, ∀ t, ε t = t / f (q t) :=
    ⟨⟨MonoidHom.id G / f.toMonoidHom.comp q, IsFiniteZpModule.continuous (p := p) _⟩, fun _ => rfl⟩
  have m := IsFiniteZpModule.apply_mem f (Subgroup.closure (.range g)).topologicalClosure isClosed_closure
    fun i => subset_closure (Subgroup.subset_closure ⟨i, (hf i).symm⟩)
  have k : (Subgroup.closure (.range g)).topologicalClosure ≤ ε.toMonoidHom.ker := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => ?_))
      (isClosed_singleton.preimage ε.continuous)
    refine (hε _).trans (div_eq_one.2 ((hf i).symm.trans ?_))
    rw [hq]; congr 2; funext j
    obtain rfl | n := eq_or_ne i j
    · simp [a1]
    · simp [a2 j i n, n]
  refine ⟨ε, fun t => ?_, fun d hd => ?_, Set.Subset.antisymm (fun t ht => ?_) k⟩
  · nth_rw 1 [hε t]; rw [_root_.map_div, div_eq_self]; exact k (m _)
  · rw [hε, show q d = 1 from (hq d).trans (funext fun i => a0 i hd), map_one, div_one]
  · rw [div_eq_one.1 ((hε t).symm.trans ht)]; exact m _

variable {Λ}
theorem aeval_ne_zero [IsDomain R] (x : E.𝔸 Λ →+* R) (s : Set G) (hs : ∀ g ∈ s, E.ℓ g = 1)
    (hx : RingHom.ker x = (augIdeal Λ s).map (algebraMap _ _)) {g} (hg : x (E.univ Λ g) ≠ 1) {P : Λ[X]} (hP : P ≠ 0) :
    x (aeval (E.univ Λ g).1 P) ≠ 0 := by
  obtain ⟨H, _, _, _, q, sur, k⟩ : ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (q : G →ₜ* H),
      Function.Surjective q ∧ {t | q t = 1} = (Subgroup.closure s).topologicalClosure :=
    have := (Subgroup.closure s).isClosed_topologicalClosure
    ⟨G ⧸ (Subgroup.closure s).topologicalClosure, inferInstance, inferInstance, inferInstance, ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩,
      QuotientGroup.mk_surjective, Set.ext QuotientGroup.eq_one_iff⟩
  rw [← augIdeal_topologicalClosure (p := p), ← k, ← ker_push (p := p)] at hx
  obtain ⟨l, hl⟩ := BaseAux.descend q sur E.ℓ fun t ht => Subgroup.topologicalClosure_minimal (t := E.ℓ.toMonoidHom.ker) _
    ((Subgroup.closure_le _).2 hs) ((isClosed_singleton (x := (0 : ℚ_[p]))).preimage (continuous_toAdd.comp E.ℓ.continuous)) (k.le ht)
  have h : E.IsHom (.of l ⊤ (.subgroup _ isClosed_univ) ⟨q E.γ, trivial, hl _ ▸ E.ℓ_γ⟩) q :=
    ⟨fun _ _ => trivial, fun d _ => by rw [← hl d]; rfl⟩
  have key (a) : x (algebraMap (Iwasawa Λ G) _ a) = 0 ↔ push Λ q a = 0 := by
    refine ⟨fun e => ?_, fun e => hx.ge (Ideal.mem_map_of_mem _ e)⟩
    have : RingHom.ker x ≤ RingHom.ker (Edge.map h (.id Λ)) :=
      hx ▸ Ideal.map_le_iff_le_comap.2 fun a ha => by simp [RingHom.mem_ker.1 ha]
    simpa [map_eq_zero_iff _ (Edge.algebraMap_injective _)] using this e
  have li := linearIndependent_of (p := p) (G := H) Λ
  have inf : ¬ IsOfFinOrder (q g) := fun o => by
    have := (key (of Λ g ^ orderOf (q g) - 1)).2 (by rw [map_sub, map_pow, push_of, ← map_pow, pow_orderOf_eq_one]; simp)
    rw [← geom_sum_mul, map_mul, map_mul] at this
    have := (key _).1 ((mul_eq_zero.1 this).resolve_right (by simpa [sub_eq_zero] using hg))
    exact one_ne_zero (Fintype.linearIndependent_iff.1 (li.comp (fun i : Fin (orderOf (q g)) => q g ^ i.1)
      fun i j e => Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 e)) (fun _ => 1) (by simpa [Finset.sum_range] using this) ⟨0, o.orderOf_pos⟩)
  rw [Edge.coe_univ, aeval_algebraMap_apply, Ne, key, aeval_eq_sum_range]
  exact fun e => hP (leadingCoeff_eq_zero.1 (linearIndependent_iff'.1 (li.comp _ (injective_pow_iff_not_isOfFinOrder.2 inf))
    (.range (P.natDegree + 1)) P.coeff (by simpa using e) _ (Finset.self_mem_range_succ _)))

end ArtinSoluble.L.Rep.WideToriPoints
