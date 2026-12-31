import Gln.AnabelianGeometry.CoveringTowers.Crowell.Hopf
import Gln.AnabelianGeometry.CoveringTowers.First.MonadConnection

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First

open Matrix IsLocalRing

variable {p : ℕ} [Fact p.Prime] {T : Type} [CommGroup T] [TopologicalSpace T]

namespace Horrocks

theorem mem_span_comap {R A B : Type} [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    {Φ : A →ₐ[R] B} (hΦ : Function.Surjective Φ) {S : Submonoid B} {f : A}
    (hf : Φ f ∈ Submodule.span R (S : Set B)) : f ∈ Submodule.span R (S.comap Φ : Set A) :=
  (Submodule.span_preimage_eq (f := Φ.toLinearMap) ⟨1, S.one_mem⟩ fun g _ => hΦ g).ge hf

variable (K : Crowell p T)

theorem exists_algHom : ∃ Φ : chainMaps K.param K.relation →ₐ[Iwasawa p T] Module.End (Iwasawa p T) K.module,
    Function.Surjective Φ ∧ ∀ f, K.trace (Φ f) = hopfTrace _ _ f := by
  let c (f : chainMaps K.param K.relation) : Crowell.ChainMap K K (.id T) :=
    ⟨f.1.1, f.1.2.1, f.1.2.2, by simpa [Iwasawa.map_id] using f.2.1, by simpa [Iwasawa.map_id] using f.2.2⟩
  choose Φ hΦ using fun f => (c f).isSemilinear.exists_linearMap fun _ => rfl
  have hc (f v) : ((c f).onCycles v).1 = f.1.2.1 *ᵥ v.1 :=
    congrArg (f.1.2.1 *ᵥ ·) (funext fun i => by simp [Iwasawa.map_id])
  have hmk (f v) : Φ f (K.mkQ v) = K.mkQ ((c f).onCycles v) := by rw [hΦ, Crowell.ChainMap.hom_mkQ]
  refine ⟨.ofLinearMap ⟨⟨Φ, fun f g => ?_⟩, fun a f => ?_⟩ ?_ fun f g => ?_, fun g => ?onto,
    fun f => (c f).trace_eq (fun _ => rfl) (congrFun (hΦ f).symm)⟩
  case onto =>
    obtain ⟨f, hf⟩ := (Crowell.isSemilinear_linearMap g).exists_chainMap
      (Crowell.isOpen_range_of_surjective Function.surjective_id)
    exact ⟨⟨(f.bottom, f.middle, f.top), by simpa [Iwasawa.map_id] using f.param_vecMul,
      by simpa [Iwasawa.map_id] using f.mulVec_relation⟩, DFunLike.ext' ((hΦ _).trans hf)⟩
  all_goals
    refine LinearMap.ext (K.mkQ_surjective.forall.2 fun v => ?_)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.mul_apply, hmk, ← K.mkQ.map_add, ← K.mkQ.map_smul]
    exact congrArg K.mkQ (Subtype.ext (by simp [hc, add_mulVec, smul_mulVec]))

theorem isRegularSystem_quotient [IsFree p T] {y : Fin K.rank → Iwasawa p T}
    (hy : Ideal.span (Set.range y) = Iwasawa.augmentationIdeal p T) :
    IsRegularSystem (Ideal.Quotient.mk (Ideal.span {(p : Iwasawa p T)}) ∘ y) where
  span_eq := by
    rw [Set.range_comp, ← Ideal.map_span, hy,
      ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, Iwasawa.maximalIdeal_eq_span_sup,
      Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  ringKrullDim_eq := by simpa using K.isBasis.ringKrullDim_quotient

end Horrocks

open Horrocks in
theorem not_isUnit_derivation [IsTopologicalGroup T] (K : Crowell p T) (hp : K.rank + 3 ≤ p)
    (S : Submonoid (Module.End (Iwasawa p T) K.module))
    (hS : ∀ s ∈ Iwasawa.augmentationIdeal p T, ∃ N : ℕ, ∀ f : Module.End (Iwasawa p T) K.module,
      ∃ f' : Module.End (Iwasawa p T) K.module,
        s ^ N • f + p • f' ∈ Submodule.span (Iwasawa p T) (S : Set (Module.End (Iwasawa p T) K.module)))
    (D : Derivation ℤ_[p] (Iwasawa p T) (Iwasawa p T))
    (hD : ∀ f ∈ S, ∀ τ, HasTrace f τ → (p : Iwasawa p T) ∣ D τ) (a : Iwasawa p T) :
    ¬IsUnit (D a) := by
  intro ha
  have := K.isFree
  have hrank := K.four_le
  obtain ⟨Φ, hΦ, htrace⟩ := exists_algHom K
  let O := Iwasawa p T ⧸ Ideal.span {(p : Iwasawa p T)}
  let π : Iwasawa p T →+* O := Ideal.Quotient.mk _
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  obtain ⟨D', hD'⟩ : ∃ D' : Derivation ℤ_[p] O O, ∀ b, D' (π b) = π (D b) :=
    ⟨_, Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective ℤ_[p] _) (d := D) fun b hb => by
      obtain ⟨b, rfl⟩ := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hb
      simp⟩
  refine Horrocks.not_isUnit_derivation D' (isRegularSystem_quotient K K.span_param)
    (isRegularSystem_quotient K K.span_relation) ?_ (S := (S.comap Φ).map (Horrocks.map _ _ π))
    (fun i k X => ?_) (by simpa) (Fact.out : p.Prime) (by omega) ?_
    (a := π (a - algebraMap ℤ_[p] _ (Iwasawa.augmentation p T a))) ?_ ?_
  · rw [← RingHom.map_dotProduct, dotProduct_comm, K.relation_dotProduct, map_zero]
  · obtain ⟨X, rfl⟩ : ∃ Y : Matrix _ _ (Iwasawa p T), Y.map π = X := hπ.comp_left.comp_left X
    obtain ⟨N, hN⟩ := hS _ (K.param_mem i)
    obtain ⟨g, hg⟩ := hΦ.exists.1 (hN (Φ (ofMatrix _ _ i k X)))
    rw [← Nat.cast_smul_eq_nsmul (Iwasawa p T), ← map_smul, ← map_smul, ← map_add] at hg
    have := map_mem_span π (mem_span_comap hΦ hg)
    rw [map_add, map_smul_eq, map_smul_eq, map_natCast, CharP.cast_eq_zero O, zero_smul, add_zero,
      map_ofMatrix, map_pow] at this
    exact ⟨N, this⟩
  · rintro _ ⟨f, hf, rfl⟩
    rw [hopfTrace_map, hD']
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (hD _ hf _ (K.hasTrace_iff.2 (htrace f)))
  · rw [← map_maximalIdeal_of_surjective π hπ]
    exact Ideal.mem_map_of_mem _
      ((Iwasawa.augmentationIdeal_lt_maximalIdeal p T).le (Iwasawa.sub_augmentation_mem a))
  · rw [hD', map_sub, D.map_algebraMap, sub_zero]
    exact ha.map π

end MainClauses.AnabelianReciprocity.Tower.First
