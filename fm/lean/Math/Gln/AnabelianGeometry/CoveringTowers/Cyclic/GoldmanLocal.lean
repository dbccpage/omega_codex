import Gln.AnabelianGeometry.CoveringTowers.Algebra.Serre
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.GoldmanBasic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Goldman

open Module IsLocalRing Function

theorem exists_surjective_or_of_isSimpleRing (A M N : Type) [Ring A] [IsSimpleRing A] [IsArtinianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [AddCommGroup N] [Module A N]
    [Module.Finite A N] : (∃ f : M →ₗ[A] N, Surjective f) ∨ ∃ f : N →ₗ[A] M, Surjective f := by
  obtain _ | _ := subsingleton_or_nontrivial N
  · exact .inl ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨V, _⟩ := IsSemisimpleModule.exists_simple_submodule A (M × N)
  have h := IsSimpleRing.isIsotypic A (M × N) V
  obtain ⟨m, ⟨e⟩⟩ := (h.of_injective (LinearMap.inl A M N) LinearMap.inl_injective).linearEquiv_fun
  obtain ⟨n, ⟨f⟩⟩ := (h.of_injective (LinearMap.inr A M N) LinearMap.inr_injective).linearEquiv_fun
  refine (le_total n m).imp (fun h => ?_) fun h => ?_
  all_goals have hs := LinearMap.funLeft_surjective_of_injective A V _ (Fin.castLE_injective h)
  · exact ⟨f.symm ∘ₗ LinearMap.funLeft A V (Fin.castLE h) ∘ₗ e.toLinearMap,
      f.symm.surjective.comp (hs.comp e.surjective)⟩
  · exact ⟨e.symm ∘ₗ LinearMap.funLeft A V (Fin.castLE h) ∘ₗ f.toLinearMap,
      e.symm.surjective.comp (hs.comp f.surjective)⟩

variable {S O : Type} [CommRing S] [Ring O] [Algebra S O] [Module.Finite S O] {tr : O →ₗ[S] S}
  (hc : ∀ a b, tr (a * b) = tr (b * a)) (h : 1 ∈ goldmanIdeal tr)

variable (S O) in
def HasFreeModule (n : ℕ) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Module S P) (_ : Module O P), IsScalarTower S O P ∧
    Module.Finite S P ∧ Free S P ∧ finrank S P = n

include hc h

theorem exists_isSimpleRing [IsLocalRing S] [Nontrivial O] : ∃ (I : Ideal O) (_ : I.IsTwoSided),
    I.restrictScalars S ≤ maximalIdeal S • ⊤ ∧ IsSimpleRing (O ⧸ I) ∧ IsArtinianRing (O ⧸ I) := by
  let I : Ideal O :=
    { carrier := {w | ∀ y, tr (y * w) ∈ maximalIdeal S}
      zero_mem' := by simp
      add_mem' ha hb y := by rw [mul_add, map_add]; exact add_mem (ha y) (hb y)
      smul_mem' a w hw y := by rw [smul_eq_mul, ← mul_assoc]; exact hw _ }
  have two : I.IsTwoSided := ⟨fun b hw y => by rw [← mul_assoc, hc, ← mul_assoc]; exact hw _⟩
  have le : I.restrictScalars S ≤ maximalIdeal S • ⊤ := fun w hw => by
    simpa using smul_mem_of_forall_mem h hw
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun e =>
    top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal S) (⊤ : Submodule S O)
      Module.Finite.fg_top (by simpa only [e, Submodule.restrictScalars_top] using le)
        (maximalIdeal_le_jacobson _))
  refine ⟨I, two, le, .of_eq_bot_or_eq_top fun J => or_iff_not_imp_right.2 fun hJ => ?_, ?_⟩
  · refine eq_bot_iff.2 fun w hw => ?_
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    refine (TwoSidedIdeal.mem_bot _).2 (Ideal.Quotient.eq_zero_iff_mem.2 fun y hy => hJ ?_)
    obtain ⟨ι, _, z, z', hz⟩ := h
    obtain ⟨a, ha⟩ := hy.exists_left_inv
    have : ∑ i, z i * (a • y * w) * z' i = 1 := by rw [(hz _).1]; simp [ha]
    rw [← TwoSidedIdeal.one_mem_iff, ← map_one (Ideal.Quotient.mk I), ← this, map_sum]
    exact sum_mem fun i _ => by
      simp only [map_mul]
      exact J.mul_mem_right _ _ (J.mul_mem_left _ _ (J.mul_mem_left _ _ hw))
  · have tors : IsTorsionBySet S (O ⧸ I) (maximalIdeal S) := by
      rintro ⟨w⟩ a
      exact Ideal.Quotient.eq_zero_iff_mem.2 fun y => by
        rw [mul_smul_comm, map_smul]
        exact Ideal.mul_mem_right _ _ a.2
    let := tors.module
    let := Ideal.Quotient.field (maximalIdeal S)
    have : IsSemisimpleModule S (O ⧸ I) := tors.isSemisimpleModule_iff.1 inferInstance
    exact isArtinian_of_tower S inferInstance

section Modules

variable [IsLocalRing S] (M N : Type) [AddCommGroup M] [Module S M] [Module O M] [IsScalarTower S O M]
  [AddCommGroup N] [Module S N] [Module O N] [IsScalarTower S O N] [Free S M] [Module.Finite S N]

variable {M N} in
theorem exists_surjective {I : Ideal O} [I.IsTwoSided] (hI : I.restrictScalars S ≤ maximalIdeal S • ⊤)
    (f : M ⧸ I • (⊤ : Submodule O M) →ₗ[O ⧸ I] N ⧸ I • (⊤ : Submodule O N)) (hf : Surjective f) :
    ∃ g : M →ₗ[O] N, Surjective g := by
  have := projective_module hc h M
  obtain ⟨g, hg⟩ := projective_lifting_property (I • (⊤ : Submodule O N)).mkQ
    (f.restrictScalars O ∘ₗ Submodule.mkQ _) (Submodule.mkQ_surjective _)
  refine ⟨g, (LinearMap.range_eq_top (f := g.restrictScalars S)).1 (top_le_iff.1 ?_)⟩
  refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top (maximalIdeal_le_jacobson _)
    fun w _ => ?_
  obtain ⟨v, hv⟩ := hf.comp (Submodule.mkQ_surjective _) (Submodule.mkQ _ w)
  have := (Submodule.Quotient.eq _).1 ((LinearMap.congr_fun hg v).trans hv).symm
  refine Submodule.mem_sup.2 ⟨g v, ⟨v, rfl⟩, w - g v, ?_, add_sub_cancel _ _⟩
  refine Submodule.smul_induction_on this (fun a ha x _ => ?_) fun _ _ => add_mem
  exact Submodule.smul_top_le_comap_smul_top _ ((LinearMap.toSpanSingleton O N x).restrictScalars S) (hI ha)

theorem exists_surjective_or [Nontrivial O] [Module.Finite S M] [Free S N] :
    (∃ f : M →ₗ[O] N, Surjective f) ∨ ∃ f : N →ₗ[O] M, Surjective f := by
  obtain ⟨I, _, hI, _, _⟩ := exists_isSimpleRing hc h
  have := Module.Finite.of_restrictScalars_finite S O M
  have := Module.Finite.of_restrictScalars_finite S O N
  have := Module.Finite.of_restrictScalars_finite O (O ⧸ I) (M ⧸ I • (⊤ : Submodule O M))
  have := Module.Finite.of_restrictScalars_finite O (O ⧸ I) (N ⧸ I • (⊤ : Submodule O N))
  exact (exists_surjective_or_of_isSimpleRing (O ⧸ I) (M ⧸ I • (⊤ : Submodule O M))
    (N ⧸ I • (⊤ : Submodule O N))).imp (fun ⟨f, hf⟩ => exists_surjective hc h hI f hf)
      fun ⟨f, hf⟩ => exists_surjective hc h hI f hf

omit hc h [Module.Finite S O] [IsLocalRing S] [Free S M] [Module.Finite S N] in
variable (S) {M N} in
theorem finrank_add_finrank_ker [IsDomain S] [Module.Finite S M] {f : M →ₗ[O] N} (hf : Surjective f) :
    finrank S N + finrank S (LinearMap.ker f) = finrank S M := by
  rw [← ((f.restrictScalars S).quotKerEquivOfSurjective hf).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker (f.restrictScalars S))

end Modules

variable [IsDomain S] [IsRegularLocalRing S] [Nontrivial O]

theorem HasFreeModule.sub {m n : ℕ} (hm : HasFreeModule S O m) (hn : HasFreeModule S O n) :
    HasFreeModule S O (m - n) := by
  obtain ⟨M, _, _, _, _, _, _, rfl⟩ := hm
  obtain ⟨N, _, _, _, _, _, _, rfl⟩ := hn
  obtain ⟨f, hf⟩ | ⟨f, hf⟩ := exists_surjective_or hc h M N
  all_goals have rank := finrank_add_finrank_ker S hf
  · have fin : Module.Finite S (LinearMap.ker f) :=
      inferInstanceAs (Module.Finite S (LinearMap.ker (f.restrictScalars S)))
    obtain ⟨g, hg⟩ := projective_lifting_property (f.restrictScalars S) .id hf
    have : Projective S (LinearMap.ker (f.restrictScalars S)) := .of_split (Submodule.subtype _)
      ((LinearMap.id - g ∘ₗ f.restrictScalars S : M →ₗ[S] M).codRestrict _ fun v => by
        simpa [sub_eq_zero] using (LinearMap.congr_fun hg (f v)).symm)
      (LinearMap.ext fun v => Subtype.ext <| by
        change v.1 - g (f v) = v
        rw [show f v = 0 from v.2, map_zero, sub_zero])
    exact ⟨LinearMap.ker f, inferInstance, inferInstance, inferInstance, inferInstance, fin,
      free_of_flat_of_isLocalRing (R := S) (P := LinearMap.ker (f.restrictScalars S)), by omega⟩
  · exact ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      by rw [finrank_zero_of_subsingleton]; omega⟩

theorem hasFreeModule (M : Type) [AddCommGroup M] [Module S M] [Module O M] [IsScalarTower S O M]
    [Module.Finite S M] : HasFreeModule S O (finrank S M) := by
  have := projective h
  have : Free S O := free_of_flat_of_isLocalRing
  obtain ⟨n, hn⟩ := RegularLocal.exists_projectiveDimensionLE S M
  induction n generalizing M with
  | zero => exact ⟨M, _, _, ‹_›, ‹_›, ‹_›, ProjectiveDimensionLE.zero_iff_free.1 hn, rfl⟩
  | succ n ih =>
    have := Module.Finite.of_restrictScalars_finite S O M
    obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' O M
    have : Module.Finite S (LinearMap.ker f) :=
      inferInstanceAs (Module.Finite S (LinearMap.ker (f.restrictScalars S)))
    rw [Nat.eq_sub_of_add_eq (finrank_add_finrank_ker S hf)]
    exact HasFreeModule.sub hc h
      ⟨Fin k → O, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, rfl⟩
      (ih (LinearMap.ker f) ((ProjectiveDimensionLE.succ_iff_ker (g := f.restrictScalars S) hf).1 hn))

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Goldman
