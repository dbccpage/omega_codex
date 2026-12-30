import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.ZetaFunction
import Gln.ArtinConjecture.AllFields.PatchedComplexes.SpecialPoints.DerivationMoments
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev Iwasawa IsLocalRing ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinContinuation₃.Sh ArtinAllFields.PointAux ArtinAllFields.CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S : F.Lev} {n : ℕ} {R : Type} [CommRing R] [PComplete p R]

theorem taylor_aug {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (μ : Iwasawa R Γ) :
    Pt.taylor ((aug R Γ).toRingHom : Pt R Γ R) μ = μ := by
  apply taylor_aug'

theorem der_dε (μ : Iwasawa R S.LevelClassGroup) (f : S.LevelClassGroup →* Multiplicative ℤ_[p]) :
    measureIntegral (S.int ((Pt.univ R S.LevelClassGroup).taylor μ) F.dε) (fun a => (f a).toAdd) = S.int μ fun t => F.dε t * cls f t := by
  obtain ⟨⟨a, ha⟩, e⟩ : S.IsFn F.dε := isFn_dε
  rw [show (fun t => F.dε t * cls f t) = (fun s => a s * (f s).toAdd) ∘ S.toCl from funext fun t => by simp [e, cls], int_comp,
    show S.int ((Pt.univ R S.LevelClassGroup).taylor μ) F.dε = measureIntegral ((Pt.univ R S.LevelClassGroup).taylor μ) a by rw [e, int_comp]; rfl]
  have := moment_moment_taylor₂ (μ := μ) ha (Sheet.continuous_hom f) ((aug R S.LevelClassGroup).toRingHom : Pt R S.LevelClassGroup R)
  rwa [taylor_aug, taylor_aug] at this

variable {j : Fin (n + 1)}

theorem isFibreTaylorCondition_of_good (σ : Spot Th S j) (hU : S.HasSplitArtinAndInjectiveUnits) {K : Type} [Field K] [PComplete p K] (φ : σ.Λ →+* K) (h : σ.eis.Good (RingHom.ker φ)) :
    IsFibreTaylorCondition S (mapCoeff _ (φ.comp σ.π) (specialPointMeasure σ)) := by
  have hp : (p : K) = 0 := by
    rw [← map_natCast φ]
    exact h.le (Ideal.subset_span (by simp [σ.p_eq]))
  have : CharP K p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  have := (spot_near σ).pComplete
  set μ := mapCoeff _ (φ.comp σ.π) (specialPointMeasure σ) with hμ
  have z : φ σ.eis.L = 0 := h.le (Ideal.subset_span (by simp))
  have z' : φ σ.eis.L' = 0 := h.le (Ideal.subset_span (by simp))
  rw [σ.L_eq] at z
  rw [σ.L'_eq] at z'
  have zero : S.int μ 1 = 0 := by
    rw [int_one, hμ, aug_mapCoeff]; exact z
  have key (b : S.U₀) : ∃ f : S.LevelClassGroup →* Multiplicative ℤ_[p],
      φ (σ.eis.dL b) = S.int μ (cls f) ∧ φ (σ.eis.der b σ.eis.L') = S.int μ fun t => F.dε t * cls f t := by
    obtain ⟨f, hf⟩ := exists_hom hU b
    have fk : S.IsFn fun t => ((S.kummerClass b t).val : ℤ_[p]) := by
      rw [hf]; exact isFn_val ⟨fun u v => by simp [(cls_mem f).1], fun u hu => by simp [(cls_mem f).2 u hu]⟩
    refine ⟨f, ?_, ?_⟩
    · have e := map_dvd φ (p_dvd_dL_sub_der_kummerClass_of_hypU σ hU b)
      have e' := map_dvd (φ.comp σ.π) (der_toZMod (specialPointMeasure σ) (cls_mem f))
      rw [map_natCast, hp, zero_dvd_iff, RingHom.map_sub, sub_eq_zero] at e e'
      rw [e, hf]; exact e'.trans (map_int _ (isFn_of_mem (cls_mem f)) _)
    · have e := map_dvd φ (spot_int σ hU b (φ := F.dε) isFn_dε)
      have e' := map_dvd (φ.comp σ.π) ((isFn_dε.mul fk).p_dvd_int_sub (specialPointMeasure σ) (isFn_dε.mul (isFn_of_mem (cls_mem f)))
        fun t => by simp [hf, -ZMod.natCast_val, ZMod.natCast_zmod_val] <;> exact .inl rfl)
      rw [map_natCast, hp, zero_dvd_iff, RingHom.map_sub, sub_eq_zero] at e e'
      rw [σ.L'_eq, e]; exact e'.trans (map_int _ (isFn_dε.mul (isFn_of_mem (cls_mem f))) _)
  obtain ⟨a, b, ab⟩ := h.indep
  rw [RingHom.mem_ker, map_sub, map_mul, map_mul] at ab
  refine ⟨zero, by rw [hμ, ← map_int _ isFn_dε]; exact z', ?_, fun m => ?_⟩
  · by_contra! w
    obtain ⟨f, e, -⟩ := key a
    obtain ⟨f', e', -⟩ := key b
    rw [e, e', w _ (cls_mem f), w _ (cls_mem f')] at ab
    simp at ab
  · obtain ⟨_, hx, t, ht, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton.1 hx
    have rel (f : S.LevelClassGroup →* Multiplicative ℤ_[p]) : (S.int μ fun t => F.dε t * cls f t) = S.int μ (cls f) * aug K _ x := by
      have d := isDer_mom_toAdd (R := K) f
      have dt : measureIntegral t (fun a => (f a).toAdd) = 0 := by
        have le : tors K S.LevelClassGroup ≤ firstOrderComap d ⊥ := augIdeal_le.2 fun g hg => by
          obtain ⟨k, hk⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) hg
          have f0 : (f g).toAdd = 0 := by
            have := congrArg (fun a => (f a).toAdd) hk
            simpa [NeZero.ne] using this
          refine ⟨by simp, ?_⟩
          simp [d.sub, measureIntegral_of (Sheet.continuous_hom f), f0, d.one]
        exact (le ht).2
      rw [← der_dε, ← e, d.add, d.mul, dt, add_zero, show cls f = (fun a => (f a).toAdd) ∘ S.toCl from rfl, int_comp]
      rw [int_one] at zero
      simp [zero, mul_comm]
    obtain ⟨f, e₁, e₂⟩ := key a
    obtain ⟨f', e₃, e₄⟩ := key b
    rw [e₁, e₂, e₃, e₄, rel, rel] at ab
    exact ab (by ring)

end ArtinAllFields.CyclicPatchedModules.S1
