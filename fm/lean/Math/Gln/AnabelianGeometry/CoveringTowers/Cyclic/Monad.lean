import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transport
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Cone
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Horrocks

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic

open Iwasawa

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {T T₀ C : Type} [CommGroup T] [TopologicalSpace T]
  [CommGroup T₀] [TopologicalSpace T₀] [Group C]

theorem geom_sum₂_ne_zero (hp : Odd p) {α : ℤ_[p]} (hα : IsUnit α) (β : ℤ_[p]) :
    ∑ i ∈ .range p, α ^ i * β ^ (p - 1 - i) ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ : (p : ℤ_[p]) ∣ α - β := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simpa [h] using (congrArg PadicInt.toZMod (geom_sum₂_mul α β p)).symm
  obtain rfl := eq_add_of_sub_eq' hc
  have := odd_sq_dvd_geom_sum₂_sub β c hp
  rw [h, zero_sub, dvd_neg, sq, mul_dvd_mul_iff_left PadicInt.prime_p.ne_zero] at this
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_unit
    (dvd_add (PadicInt.prime_p.dvd_of_dvd_pow this) (dvd_mul_right _ _)) hα)

theorem Data.isFixedLocus (D : Data p r T T₀ C) :
    IsFixedLocus (.ofBijective (map p D.σ) D.cover.map_deck_bijective) p (augmentationIdeal p T)
      (RingHom.ker (map p D.j)) where
  ne_top := D.cover.isPrime_ker.ne_top
  exists_family := ⟨_, inferInstance, ⟨⟨0, two_pos.trans_le D.two_le⟩, 1, one_ne_zero⟩, _,
    D.cover.isRegularFamily_normal, D.cover.span_normal⟩
  augmentation_ne_top := RingHom.ker_ne_top _
  sub_mem a := D.cover.span_deck_sub.le (Ideal.subset_span ⟨a, rfl⟩)
  sum_mem t ht := by simpa only [AlgHom.coe_pow, RingEquiv.coe_ofBijective] using D.cover.sum_deck_mem_sq ht
  nakayama _ := D.cover.eq_augmentationIdeal
  no_root α β hα := by
    obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (geom_sum₂_ne_zero (Nat.Prime.odd_of_ne_two Fact.out (by have := D.seven_le; omega))
        (hα.map (augmentation p T)) (augmentation p T β)) PadicInt.irreducible_p
    exact ⟨k, algebraMap ℤ_[p] _ u, by simp [mem_augmentationIdeal, ← hu, mul_comm (u : ℤ_[p])]⟩

theorem Data.finite_quotient (D : Data p r T T₀ C) (N : Submodule ℤ_[p] D.base.module)
    (h : ∀ s ∈ augmentationIdeal p T, ∀ m : D.base.module, map p D.j s • m ∈ N) :
    Module.Finite ℤ_[p] (D.base.module ⧸ N) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := Iwasawa p T₀) (M := D.base.module)
  refine ⟨Submodule.fg_def.2 ⟨_, Set.finite_range fun k : Fin p × Fin n =>
    N.mkQ (D.cover.root ^ (k.1 : ℕ) • v k.2), eq_top_iff.2 fun m _ => ?_⟩⟩
  obtain ⟨m, rfl⟩ := N.mkQ_surjective m
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hv.ge (x := m) trivial)
  choose a ha using fun k => D.cover.exists_sum_root (c k)
  have e (s : Iwasawa p T) (m : D.base.module) :
      N.mkQ (map p D.j s • m) = augmentation p T s • N.mkQ m :=
    (Submodule.Quotient.eq N).2 (by
      simpa [sub_smul] using h (s - algebraMap _ _ (augmentation p T s))
        (by simp [mem_augmentationIdeal]) m)
  simp only [← ha, Finset.sum_smul, map_sum, mul_smul, e]
  exact sum_mem fun k _ => sum_mem fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, k), rfl⟩)

variable [IsFree p T] [IsFree p T₀] {D : Data p r T T₀ C} {M : Type} [AddCommGroup M]
  [Module (Iwasawa p T) M]

theorem Reduction.isCrowell (R : Reduction D M) : R.IsCrowell := by
  have := R.finite
  have := R.reflexive
  obtain ⟨F⟩ : Nonempty (Coresolution (Iwasawa p T) M) := inferInstance
  obtain ⟨K₁⟩ := R.nonempty_cone F
  have hb := D.cover.isBasis_up.reindex
    (Fintype.equivFinOfCardEq (n := p * r + 2) (by simp [mul_comm, add_comm])).symm
  obtain ⟨⟨x, H, h₁, h₂⟩, hI⟩ := K₁.exists_monad D.isFixedLocus R.deck R.deck_smul
    fun _ _ h h' => Crowell.isUnit_det_of_span hb h h'
  obtain ⟨π, hπ, hker⟩ := H.exists_surjective
  obtain ⟨K, -, -, ⟨e⟩⟩ := Crowell.exists_of_homology (by nlinarith [D.seven_le, D.two_le]) hb
    (Fintype.card_fin _) H.a_b h₁ h₂ π hπ hker
  have hf : Crowell.IsSemilinear D.j fun v => R.hom (e.symm v) := ⟨by simp, by simp [R.hom_smul]⟩
  refine ⟨K, e, ⟨hf.toLinearMap, hf.map_smul, D.finite_quotient _ fun s hs m₀ => ?_⟩,
    fun v => congrArg R.hom (e.symm_apply_apply v)⟩
  obtain ⟨u, hu, hm⟩ := R.exists_cocycle F m₀
  obtain ⟨m, h⟩ := hI s hs u hu
  exact ⟨e m, (congrArg R.hom (e.symm_apply_apply m)).trans (hm s m h)⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic
