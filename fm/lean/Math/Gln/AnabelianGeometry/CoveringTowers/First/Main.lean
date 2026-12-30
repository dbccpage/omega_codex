import Gln.AnabelianGeometry.CoveringTowers.First.Conductor
import Gln.AnabelianGeometry.CoveringTowers.First.Connection
import Gln.AnabelianGeometry.CoveringTowers.First.Inseparable
import Gln.AnabelianGeometry.CoveringTowers.First.Irreducible
import Gln.AnabelianGeometry.CoveringTowers.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

namespace First

open Matrix

variable {p g : ℕ} [Fact p.Prime] {E : ProfiniteGrp.{0}} {T : Type} [CommGroup T] [TopologicalSpace T]
  {ρ : FullRepresentation p g E} {b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])}
  {α : E → T →ₜ* T} {K : Crowell p T} (A : K.Action α) (C : Subgroup E)

def linearMonoid : Submonoid (Module.End (Iwasawa p T) K.module) where
  carrier := linearMaps A C
  one_mem' := ⟨1, C.one_mem, by simp⟩
  mul_mem' := fun ⟨e, he, h⟩ ⟨e', he', h'⟩ => ⟨e * e', C.mul_mem he he', by simp [h, h']⟩

theorem exists_conj [hC : C.Normal] (e : E) :
    ∃ u : Module.End (Iwasawa p T) K.module ≃+* Module.End (Iwasawa p T) K.module,
      (∀ f, K.trace (u f) = Iwasawa.map p (α e) (K.trace f)) ∧
      (∀ (a : Iwasawa p T) f, u (a • f) = Iwasawa.map p (α e) a • u f) ∧
      Set.MapsTo u (linearMaps A C) (linearMaps A C) := by
  have hs := A.isSemilinear e
  have hj := A.base_bijective e
  have hb := A.rep.apply_bijective e
  refine ⟨hs.conj hj hb, fun f => hs.trace_eq hj hb fun v => (hs.conj_apply hj hb f v).symm,
    hs.conj_smul hj hb, fun f ⟨n, hn, h⟩ => ⟨_, hC.conj_mem n hn e, hb.2.forall.2 fun v => ?_⟩⟩
  rw [hs.conj_apply, h]
  simp

variable [IsFree p T] {L : Type} [Field L] [Algebra (Reduced p T) L] [IsFractionRing (Reduced p T) L]

variable (p T L) in
include T in
theorem exists_finite_closure_eq_top :
    ∃ B : Set L, B.Finite ∧ Subfield.closure (B ∪ Set.range fun a : L => a ^ p) = ⊤ := by
  obtain ⟨κ, _, B, hB⟩ := exists_sum_pow_mul p T 1
  refine ⟨_, Set.finite_range fun i => genericPoint p T L (B i), ?_⟩
  rw [eq_top_iff, ← IsFractionRing.closure_range_algebraMap (Reduced p T) L, Subfield.closure_le]
  refine Set.range_subset_iff.2 (Ideal.Quotient.mk_surjective.forall.2 fun a => ?_)
  obtain ⟨c, hc⟩ := hB a
  simp only [hc, map_sum, map_mul, map_pow, pow_one, SetLike.mem_coe]
  exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (.inr ⟨_, rfl⟩))
    (Subfield.subset_closure (.inl ⟨i, rfl⟩))

theorem closure_linearMaps_eq_top [IsTopologicalGroup T] [C.Normal]
    (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd) (hp : K.rank + 3 ≤ p)
    (F : K.Fibre (genericPoint p T L)) (h : Submodule.span L (F.matrix '' linearMaps A C) = ⊤) (j : ℕ) :
    AddSubgroup.closure {x | ∃ a : L, ∃ y ∈ F.matrix '' linearMaps A C, x = a ^ p ^ j • y} = ⊤ := by
  have : CharP L p := IsFractionRing.charP_of_isFractionRing (Reduced p T) p
  have h4 := K.four_le
  obtain ⟨B, hB, hL⟩ := exists_finite_closure_eq_top p T L
  refine closure_pow_smul_eq_top ?_ hB hL ((linearMonoid A C).map F.matrix) h (fun D hD hS => ?_) j
  · rw [Ne, CharP.cast_eq_zero_iff L p, Fintype.card_fin]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  by_contra h0
  obtain ⟨c, hc, hcD⟩ := exists_relation_of_derivation b hD h0
  obtain ⟨D', ⟨a, ha⟩, hD'⟩ := exists_derivation_of_relation ρ hα (S := K.trace '' linearMaps A C)
    (fun e => Set.forall_mem_image.2 fun f hf =>
      let ⟨u, hu, _, huS⟩ := exists_conj A C e; ⟨u f, huS hf, hu f⟩) hc
    (Set.forall_mem_image.2 fun f hf =>
      hcD _ ((congrArg D (F.trace_matrix f)).symm.trans (hS _ ⟨f, hf, rfl⟩)))
  refine not_isUnit_derivation K hp (linearMonoid A C)
    (exists_pow_smul_add_mem_span (S := linearMaps A C) fun q _ hpq hq => ?_) D'
    (fun f hf τ hτ => hD' τ ⟨f, hf, K.hasTrace_iff.1 hτ⟩) a ha
  simpa only [pow_zero, pow_one] using exists_conductor_notMem F (j := 0) hα
    (fun e => (exists_conj A C e).imp fun _ => And.right) (eq_top_iff.2 fun Y _ => by
      obtain ⟨m, a, y, rfl⟩ := Submodule.mem_span_set'.1 (h.ge (Submodule.mem_top (x := Y)))
      exact sum_mem fun i _ => AddSubgroup.subset_closure ⟨a i, _, (y i).2, by simp⟩) hpq hq

end First

open First in
theorem firstLayerStep : FirstLayerStep := by
  intro p g _ E ρ T _ _ _ b α K A hg hp hα s hs
  have := K.isFree
  have hrank : K.rank = g + g := by simpa using K.rank_eq_card (IsBasis.of_equiv b)
  obtain ⟨C, _, -, hC, hCs⟩ := Large.exists_subgroup hs
  obtain ⟨F⟩ : Nonempty (K.Fibre (genericPoint p T (FractionRing (Reduced p T)))) := by
    refine K.nonempty_fibre ⟨_, K.param_mem ⟨0, by omega⟩, Ne.isUnit fun h => ?_⟩
    refine K.isBasis.notMem_span_insert_image K.span_param (Set.notMem_empty ⟨0, by omega⟩) ?_
    exact Ideal.mem_of_dvd _ (genericPoint_eq_zero.1 h) (Ideal.subset_span (Set.mem_insert _ _))
  refine Crowell.IsGood.mono (S := linearMaps A C) (fun q _ hpq hq j f => ?_)
    fun f ⟨n, hn, h⟩ => ⟨n, hCs hn, h⟩
  obtain ⟨a, ha, h⟩ := exists_conductor_notMem F hα (fun e => (exists_conj A C e).imp fun _ => And.right)
    (closure_linearMaps_eq_top A C hα (by omega) F
      (span_linearMaps_eq_top A hα hg (by omega) hC (fun _ => genericPoint_eq_zero.1) F) j) hpq fun hm => by
      rw [IsLocalRing.eq_maximalIdeal hm, K.isBasis.height_maximalIdeal, Nat.card_fin] at hq
      have : K.rank + 1 ≤ 4 := by exact_mod_cast hq
      omega
  exact ⟨a, ha, h f⟩

end MainClauses.AnabelianReciprocity.Tower
