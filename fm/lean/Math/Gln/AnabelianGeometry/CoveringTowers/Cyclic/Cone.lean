import Gln.AnabelianGeometry.CoveringTowers.Crowell.Basic
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.ConeAlgebra
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Heights
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.MinimalModel
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Order

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Iwasawa Coresolution

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C] [IsFree p T] [IsFree p T₀] {D : Data p r T T₀ C}
  {M : Type} [AddCommGroup M] [Module (Iwasawa p T) M]

def Reduction.comparisonIdeal (R : Reduction D M) (F : Coresolution (Iwasawa p T) M) :
    Ideal (Iwasawa p T) where
  carrier := {s | (∃ h : (Fin F.n₀ → Iwasawa p T) →ₗ[Iwasawa p T] M, ∀ m, h (F.ι m) = s • m) ∧
    (∀ m₀, ∃ m, R.hom m = map p D.j s • m₀) ∧
    ∀ m, R.hom m = 0 → s • m ∈ RingHom.ker (map p D.j) • (⊤ : Submodule (Iwasawa p T) M)}
  zero_mem' := ⟨⟨0, by simp⟩, fun _ => ⟨0, by simp⟩, by simp⟩
  add_mem' := by
    rintro s t ⟨⟨h, hh⟩, o, k⟩ ⟨⟨h', hh'⟩, o', k'⟩
    choose l hl using o
    choose l' hl' using o'
    exact ⟨⟨h + h', by simp [hh, hh', add_smul]⟩, fun m => ⟨l m + l' m, by simp [hl, hl', add_smul]⟩,
      fun m hm => by rw [add_smul]; exact add_mem (k m hm) (k' m hm)⟩
  smul_mem' := by
    rintro t s ⟨⟨h, hh⟩, o, k⟩
    choose l hl using o
    exact ⟨⟨t • h, by simp [hh, mul_smul]⟩, fun m => ⟨t • l m, by simp [R.hom_smul, hl, mul_smul]⟩,
      fun m hm => by rw [smul_assoc]; exact Submodule.smul_mem _ t (k m hm)⟩

omit [IsFree p T₀] in
theorem Reduction.not_comparisonIdeal_le (R : Reduction D M) (F : Coresolution (Iwasawa p T) M)
    {q : Ideal (Iwasawa p T)} (hq : IsGoodPrime D.j q) : ¬ R.comparisonIdeal F ≤ q := by
  have := hq.isPrime
  have := R.finite
  have := R.reflexive
  have := R.free q hq
  obtain ⟨t, ht, n, z, φ, hφ⟩ := Order.exists_dual_basis (M := M) q
  obtain ⟨h, hh⟩ := F.dual.exists_comp (LinearMap.pi φ) (by simp)
  obtain ⟨s, hs, o, k⟩ := R.hom_local q hq
  choose l hl using o
  exact fun le => hq.isPrime.mul_notMem ht hs <| le
    ⟨⟨s • Fintype.linearCombination _ z ∘ₗ h,
        by simp [hh, Fintype.linearCombination_apply, hφ, mul_smul, smul_comm s]⟩,
      fun m => ⟨t • l m, by simp [R.hom_smul, hl, mul_smul]⟩,
      fun m hm => by rw [mul_smul]; exact Submodule.smul_mem _ t (k m hm)⟩

theorem Reduction.nonempty_cone_and_exists_cocycle (R : Reduction D M)
    (F : Coresolution (Iwasawa p T) M) :
    Nonempty (F.Cone p (augmentationIdeal p T) (RingHom.ker (map p D.j)) (p * r + 2)) ∧
      ∀ m₀ : D.base.module, ∃ u, F.d₀ u ∈ RingHom.ker (map p D.j) • (⊤ : Submodule (Iwasawa p T) _) ∧
        ∀ (s : Iwasawa p T) m, F.ι m - s • u ∈ RingHom.ker (map p D.j) • (⊤ : Submodule (Iwasawa p T) _) →
          R.hom m = map p D.j s • m₀ := by
  obtain ⟨f, hI, hf⟩ := D.cover.exists_isRegularFamily_quotient
    (I := augmentationIdeal p T ⊓ R.comparisonIdeal F) fun q hq le => (hq.isPrime.inf_le.1 le).elim
      (D.cover.not_augmentationIdeal_le D.two_le hq) (R.not_comparisonIdeal_le F hq)
  obtain ⟨A, _, _, q, _, hq, hJ, alg, hf⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A)
      (q : Iwasawa p T →+* A) (_ : Algebra A (Iwasawa p T₀)), Function.Surjective q ∧
      RingHom.ker q = RingHom.ker (map p D.j) ∧ (∀ s, algebraMap A _ (q s) = map p D.j s) ∧
      IsRegularFamily A fun o : Option _ => o.elim (q p) fun i => q (f i) := by
    have := D.cover.isRegularLocalRing_quotient
    refine ⟨Iwasawa p T ⧸ RingHom.ker (map p D.j), inferInstance, inferInstance, Ideal.Quotient.mk _,
      (Ideal.kerLiftAlg (map p D.j)).toRingHom.toAlgebra, Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      fun _ => rfl, ?_⟩
    convert (isRegularFamily_algebraMap_iff (S := Iwasawa p T ⧸ RingHom.ker (map p D.j))).2 hf
      using 1
    ext (_ | _) <;> rfl
  have inj : Function.Injective (algebraMap A (Iwasawa p T₀)) :=
    (injective_iff_map_eq_zero _).2 (hq.forall.2 fun s hs => hJ.ge ((alg s).symm.trans hs))
  let _ : Module A D.base.module := .compHom _ (algebraMap A (Iwasawa p T₀))
  have : IsScalarTower A (Iwasawa p T₀) D.base.module := .of_algebraMap_smul fun _ _ => rfl
  have smul (s) (m : D.base.module) : q s • m = map p D.j s • m := by rw [← alg]; rfl
  have hf' : IsRegularFamily A fun i => q (f i) := by
    simpa only [Function.comp_def, Option.elim_some] using hf.comp (Option.some_injective (Fin 4))
  have hf₀ : map p D.j (f 0) ≠ 0 := fun h =>
    (hf'.isSMulRegular 0).isLeftRegular.ne_zero (hJ.ge h)
  obtain ⟨e, e_inj, e_hom : ∀ m, e (R.hom m) = _, e_d⟩ := F.exists_embedding hq (M₀ := D.base.module)
    ⟨R.hom.toAddHom, fun s m => (R.hom_smul s m).trans (smul _ _).symm⟩ hf' (hI 0).2.1
    (fun i m => smul (f i) m ▸ (hI i).2.2.1 m) (hJ ▸ (hI 0).2.2.2) (by simp [smul, hf₀])
  rw [← hJ]
  refine ⟨?_, fun m₀ => ?_⟩
  swap
  · obtain ⟨u, hu⟩ := red_surjective hq (e m₀)
    refine ⟨u, by rw [mem_iff_red, ← redMap_red, hu, e_d], fun s m h => e_inj ?_⟩
    rw [mem_iff_red, map_sub, sub_eq_zero, map_smulₛₗ, hu] at h
    rw [e_hom, h, ← smul, map_smul]
  obtain ⟨x, hx⟩ := D.cover.exists_basis inj (by rw [← hq.range_comp]; exact congrArg _ (funext alg))
  obtain ⟨a, b, i, ha, hb, i_b, i_onto, i_a⟩ := exists_minimalModel (r := r) (Fact.out : p.Prime).pos
    (by simp [D.base.rank_eq_card D.cover.isBasis_down, add_comm]) x hx
    (fun h => by
      have := x.injective (a₁ := ⟨0, by linarith [D.seven_le]⟩) (a₂ := ⟨1, by linarith [D.seven_le]⟩)
        (by rw [hx, hx, h, one_pow, one_pow])
      simp at this)
    ((alg _).trans D.cover.map_radicand) (of_sub_one_mem _) D.base.span_relation D.base.span_param
    D.base.relation_dotProduct
  have aug : ((augmentationIdeal p T₀).comap (algebraMap A _)).comap q = augmentationIdeal p T := by
    ext; simp [alg, mem_augmentationIdeal, augmentation_map]
  have cycle {c} : i c ∈ D.base.cycles ↔ c ⬝ᵥ b = 0 := by
    rw [Crowell.mem_cycles, i_b, map_eq_zero_iff _ inj]
  have rel : D.base.relation ∈ D.base.cycles := D.base.sum_relation
  let π : LinearMap.ker (Fintype.linearCombination A b) →ₗ[A] D.base.module :=
    D.base.mkQ.restrictScalars A ∘ₗ
      ⟨⟨fun c => ⟨i c, cycle.2 c.2⟩, fun _ _ => Subtype.ext (i.map_add _ _)⟩,
        fun _ _ => Subtype.ext (i.map_smul _ _)⟩
  refine F.nonempty_cone hq hf (fun k => (hI k).1) (fun k => (hI k).2.1) (a := a) (b := b)
    (by rw [ha, aug]) (by rw [hb, aug]) (cycle.1 ?_) (e ∘ₗ π)
    (fun c => (map_eq_zero_iff e e_inj).trans ((D.base.mkQ_eq_zero_iff _).trans (i_a c)))
    (fun c => e_d _) fun m => ?_
  · obtain ⟨s, hs⟩ := (i_a a).2 ⟨1, by simp⟩
    exact hs ▸ Submodule.smul_mem _ s rel
  · obtain ⟨v, hv⟩ := D.base.mkQ_surjective (R.hom m)
    obtain ⟨c, s, hc⟩ := i_onto v v.2
    refine ⟨⟨c, cycle.1 (hc ▸ add_mem v.2 (Submodule.smul_mem _ s rel))⟩, ?_⟩
    rw [← e_hom, ← hv]
    exact congrArg e ((D.base.mkQ_eq_mkQ_iff _ _).2 ⟨s, hc⟩)

theorem Reduction.nonempty_cone (R : Reduction D M) (F : Coresolution (Iwasawa p T) M) :
    Nonempty (F.Cone p (Iwasawa.augmentationIdeal p T) (RingHom.ker (Iwasawa.map p D.j))
      (p * r + 2)) :=
  (R.nonempty_cone_and_exists_cocycle F).1

theorem Reduction.exists_cocycle (R : Reduction D M) (F : Coresolution (Iwasawa p T) M)
    (m₀ : D.base.module) :
    ∃ u, F.d₀ u ∈ RingHom.ker (Iwasawa.map p D.j) • (⊤ : Submodule (Iwasawa p T) _) ∧
      ∀ (s : Iwasawa p T) m,
        F.ι m - s • u ∈ RingHom.ker (Iwasawa.map p D.j) • (⊤ : Submodule (Iwasawa p T) _) →
          R.hom m = Iwasawa.map p D.j s • m₀ :=
  (R.nonempty_cone_and_exists_cocycle F).2 m₀

end MainClauses.AnabelianReciprocity.Tower.Cyclic
