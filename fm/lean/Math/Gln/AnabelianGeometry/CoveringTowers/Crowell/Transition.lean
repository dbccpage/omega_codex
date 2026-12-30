import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transport

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' T'' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] [CommGroup T''] [TopologicalSpace T'']
  {K : Crowell p T} {K' : Crowell p T'} {K'' : Crowell p T''} {j : T →ₜ* T'} {j' : T' →ₜ* T''}

theorem finite_cokernel_comp {R M N P : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] {g : N →ₗ[R] P} {f : M →ₗ[R] N}
    (hg : Module.Finite R (P ⧸ LinearMap.range g)) (hf : Module.Finite R (N ⧸ LinearMap.range f)) :
    Module.Finite R (P ⧸ LinearMap.range (g ∘ₗ f)) := by
  refine .of_exact (f := (LinearMap.range f).mapQ _ g (Submodule.map_le_iff_le_comap.1 (f.range_comp g).ge))
    (LinearMap.exact_iff.2 ?_) (Submodule.factor_surjective (f.range_comp_le_range g))
  rw [Submodule.range_mapQ, Submodule.ker_mapQ, Submodule.comap_id]

namespace Transition

def ofSurjective {f : K.module → K'.module} (hf : IsSemilinear j f) (h : Function.Surjective f) :
    K.Transition K' j := ⟨hf.toLinearMap, hf.map_smul, by
  rw [(LinearMap.range_eq_top (f := hf.toLinearMap)).2 h]
  infer_instance⟩

@[simp]
theorem ofSurjective_hom {f : K.module → K'.module} (hf : IsSemilinear j f) (h : Function.Surjective f) :
    ⇑(ofSurjective hf h).hom = f := rfl

@[simps]
def copy (f : K.Transition K' j) (j₁ : T →ₜ* T') (h : ∀ x, j x = j₁ x) : K.Transition K' j₁ :=
  ⟨f.hom, ContinuousMonoidHom.ext h ▸ f.semilinear, f.finite⟩

@[simps]
def comp (g : K'.Transition K'' j') (f : K.Transition K' j) : K.Transition K'' (j'.comp j) :=
  ⟨g.hom ∘ₗ f.hom, (g.isSemilinear.comp f.isSemilinear).map_smul, finite_cokernel_comp g.finite f.finite⟩

def congr {L : Crowell p T} {L' : Crowell p T'} (f : K.Transition K' j)
    (e : L.module ≃ₗ[Iwasawa p T] K.module) (e' : K'.module ≃ₗ[Iwasawa p T'] L'.module) :
    L.Transition L' j :=
  ((ofSurjective (isSemilinear_linearMap e'.toLinearMap) e'.surjective).comp
    (f.comp (ofSurjective (isSemilinear_linearMap e.toLinearMap) e.surjective))).copy j fun _ => rfl

@[simp]
theorem congr_hom {L : Crowell p T} {L' : Crowell p T'} (f : K.Transition K' j)
    (e : L.module ≃ₗ[Iwasawa p T] K.module) (e' : K'.module ≃ₗ[Iwasawa p T'] L'.module) (v : L.module) :
    (f.congr e e').hom v = e' (f.hom (e v)) := rfl

def smul (f : K.Transition K' j) (u : (Iwasawa p T')ˣ) : K.Transition K' j :=
  f.congr (.refl _ _) (.smulOfUnit u)

@[simp]
theorem smul_hom (f : K.Transition K' j) (u : (Iwasawa p T')ˣ) (v : K.module) :
    (f.smul u).hom v = (u : Iwasawa p T') • f.hom v := rfl

variable (f : K.Transition K' j)

theorem exists_monic (a : Iwasawa p T') : ∃ P : Polynomial ℤ_[p], P.Monic ∧
    ∀ w : K'.module, P.aeval a • w ∈ Submodule.span (Iwasawa p T') (Set.range f.hom) := by
  set N := Submodule.span (Iwasawa p T') (Set.range f.hom)
  have := f.finite
  have : Module.Finite ℤ_[p] (K'.module ⧸ N) := .of_surjective _ (Submodule.factor_surjective
    (show LinearMap.range f.hom ≤ N.restrictScalars ℤ_[p] from Submodule.subset_span))
  obtain ⟨P, hP, h⟩ :=
    LinearMap.exists_monic_and_aeval_eq_zero ℤ_[p] (Algebra.lsmul ℤ_[p] ℤ_[p] (K'.module ⧸ N) a)
  rw [Polynomial.aeval_algHom_apply] at h
  exact ⟨P, hP, fun w => (Submodule.Quotient.mk_eq_zero N).1 (LinearMap.congr_fun h (N.mkQ w))⟩

theorem exists_not_dvd {a : Iwasawa p T'} (ha : ¬ IsUnit a) :
    ∃ s, ¬ a ∣ s ∧ ∀ w : K'.module, s • w ∈ Submodule.span (Iwasawa p T') (Set.range f.hom) := by
  have := K'.isFree
  by_contra! h
  have hle : Ideal.span {a, (p : Iwasawa p T')} ≤ IsLocalRing.maximalIdeal _ :=
    Ideal.span_le.2 (Set.pair_subset ha (Iwasawa.p_mem_maximalIdeal p T'))
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le hle
  have := hq.1.1
  obtain ⟨haq, hpq⟩ := Set.pair_subset_iff.1 (Ideal.span_le.1 hq.1.2)
  have hint : (algebraMap ℤ_[p] (Iwasawa p T' ⧸ q)).IsIntegral := by
    refine Ideal.Quotient.mk_surjective.forall.2 fun b => ?_
    obtain ⟨P, hP, hb⟩ := f.exists_monic b
    refine ⟨P, hP, (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ_[p] q) b P).trans ?_⟩
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (q.mem_of_dvd (not_not.1 fun hd => (h _ hd).elim fun w hw => hw (hb w)) haq)
  have hmax : q.IsMaximal := by
    refine q.bot_quotient_isMaximal_iff.1 (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hint _
      (Ideal.IsPrime.isMaximal inferInstance ((Submodule.ne_bot_iff _).2 ⟨(p : ℤ_[p]), ?_, NeZero.ne _⟩)))
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 hpq
  classical
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (p := q) (s := {a, (p : Iwasawa p T')})
    (by rwa [Finset.coe_pair])
  rw [IsLocalRing.eq_maximalIdeal hmax, K'.isBasis.height_maximalIdeal, Nat.cast_le, Nat.card_fin] at hh
  have := hh.trans Finset.card_le_two
  have := K'.four_le
  omega

theorem isUnit_of_forall_eq_smul {a : Iwasawa p T'} (h : ∀ v, ∃ w, f.hom v = a • w) : IsUnit a := by
  have := K'.isFree
  by_contra ha
  obtain ⟨π, hπ, b, rfl⟩ : ∃ π, Prime π ∧ π ∣ a := by
    obtain rfl | h₀ := eq_or_ne a 0
    · exact ⟨p, Iwasawa.prime_p p T', dvd_zero _⟩
    · exact (WfDvdMonoid.exists_irreducible_factor ha h₀).imp fun _ h => ⟨h.1.prime, h.2⟩
  obtain ⟨s, hs, hspan⟩ := f.exists_not_dvd hπ.not_isUnit
  obtain ⟨v, hv⟩ := exists_ne (0 : K'.module)
  obtain ⟨-, k, -, hk⟩ := ReflexiveModule.exists_primitive (R := Iwasawa p T') hv
  have hle : Submodule.span _ (Set.range f.hom) ≤ LinearMap.range (LinearMap.lsmul _ K'.module π) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun v =>
      (h v).elim fun w hw => ⟨b • w, (hw.trans (mul_smul _ _ _)).symm⟩
  obtain ⟨w, hw⟩ := hle (hspan k)
  exact (ReflexiveModule.exists_eq_smul_of_prime hπ hs hw.symm).elim (hk π hπ)

theorem exists_ne_zero : ∃ v, f.hom v ≠ 0 := by
  by_contra! h
  exact not_isUnit_zero (f.isUnit_of_forall_eq_smul fun v => ⟨0, by rw [h, smul_zero]⟩)

theorem exists_unit (g : K.Transition K' j) {a b : Iwasawa p T'} (ha : a ≠ 0)
    (h : ∀ v, a • g.hom v = b • f.hom v) :
    ∃ u : (Iwasawa p T')ˣ, ∀ v, g.hom v = (u : Iwasawa p T') • f.hom v := by
  have := K'.isFree
  obtain ⟨a, b, c, hab, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha b
  simp only [mul_smul, smul_right_inj (left_ne_zero_of_mul ha)] at h
  choose k hg hf using fun v => ReflexiveModule.exists_eq_smul hab (h v)
  obtain ⟨u, rfl⟩ := f.isUnit_of_forall_eq_smul fun v => ⟨_, hf v⟩
  obtain ⟨w, rfl⟩ := g.isUnit_of_forall_eq_smul fun v => ⟨_, hg v⟩
  exact ⟨w * u⁻¹, fun v => by rw [hf, hg, smul_smul, Units.val_mul, Units.inv_mul_cancel_right]⟩

theorem eq_of_comp_eq {g g' : K'.module → K''.module} (hg : IsSemilinear j' g) (hg' : IsSemilinear j' g')
    (hj' : IsOpen (Set.range j')) (h : ∀ v, g (f.hom v) = g' (f.hom v)) : g = g' := by
  have := K''.isFree
  obtain ⟨_, _, _⟩ := K''.isFree.profinite
  have := K''.isFree.isMulTorsionFree
  obtain ⟨t, ht⟩ : ∃ t, j' t ≠ 1 := by
    obtain ⟨n, hn⟩ := (IsFree.eventually_pow_mem (p := p) (hj'.mem_nhds ⟨1, map_one j'⟩)).exists
    obtain ⟨t, ht⟩ := hn (K''.basis ⟨3, K''.four_le⟩)
    exact ⟨t, ht ▸ (pow_eq_one_iff_left (NeZero.ne _)).not.2 (K''.isBasis.ne_one _)⟩
  obtain ⟨P, hP, hspan⟩ := f.exists_monic (Iwasawa.of p t - 1)
  have hne : Iwasawa.map p j' (P.aeval (Iwasawa.of p t - 1)) ≠ 0 := fun h₀ => by
    rw [← Polynomial.aeval_algHom_apply, map_sub, map_one, Iwasawa.map_of] at h₀
    obtain ⟨r, hr, hd⟩ := IsAlgebraic.exists_nonzero_dvd ⟨P, hP.ne_zero, h₀⟩
      (mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 ((map_ne_one_iff _ Iwasawa.of_injective).2 ht)))
    exact hr (by simpa using map_dvd (Iwasawa.augmentation p T'') hd)
  refine funext fun w => smul_right_injective _ hne ?_
  beta_reduce
  rw [← hg.map_smul, ← hg'.map_smul]
  exact LinearMap.eqOn_span (σ₁₂ := (Iwasawa.map p j').toRingHom) (f := ⟨⟨g, hg.map_add⟩, hg.map_smul⟩)
    (g := ⟨⟨g', hg'.map_add⟩, hg'.map_smul⟩) (Set.forall_mem_range.2 h) (hspan w)

theorem bijective (hj : Function.Bijective j) : Function.Bijective f.hom := by
  have := K'.isFree
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  obtain ⟨g, hg⟩ := (f.isSemilinear.comp (K.isSemilinear_mapEquiv e).symm).exists_linearMap
    e.apply_symm_apply
  rw [← Function.Bijective.of_comp_iff _ (K.mapEquiv e).symm.bijective, ← hg]
  have key {a : Iwasawa p T'} (ha : ¬ IsUnit a) : ∃ s, ¬ a ∣ s ∧ ∀ w, s • w ∈ LinearMap.range g := by
    rw [← (LinearMap.range g).span_eq, LinearMap.coe_range, hg, EquivLike.range_comp]
    exact f.exists_not_dvd ha
  obtain ⟨s, hs, hs'⟩ := key not_isUnit_zero
  rw [zero_dvd_iff] at hs
  have hinj : Function.Injective g := by
    have h₁ := LinearMap.finrank_le_finrank_of_injective
      (f := (LinearMap.lsmul _ _ s).codRestrict (LinearMap.range g) hs')
      fun _ _ h => smul_right_injective _ hs (congrArg Subtype.val h)
    have h₂ := (LinearMap.ker g).finrank_quotient_add_finrank
    rw [g.quotKerEquivRange.finrank_eq, finrank_module, (K.map e).rank_eq K', ← finrank_module] at h₂
    exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
  refine ⟨hinj, fun w => (ReflexiveModule.hull_range hinj).le ?_⟩
  exact ReflexiveModule.mem_hull_iff_prime.2
    ⟨⟨s, hs, hs' w⟩, fun π hπ => (key hπ.not_isUnit).imp fun _ h => ⟨h.1, h.2 w⟩⟩

end Transition

end MainClauses.AnabelianReciprocity.Tower.Crowell
