import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ChartRingDefs

noncomputable section
namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem finsum_quotient_out_eq_finsum {G Q A : Type} [Group G] [AddCommMonoid A] (N : Subgroup G) (π : G → Q) (h : Function.Surjective π)
    (e : ∀ a b, π a = π b ↔ a⁻¹ * b ∈ N) (f : Q → A) : ∑ᶠ q : G ⧸ N, f (π q.out) = ∑ᶠ q, f q := by
  refine finsum_eq_of_bijective (fun q : G ⧸ N => π q.out) ⟨fun a b k => ?_, fun q => ?_⟩ fun _ => rfl
  · rw [← a.out_eq, ← b.out_eq]; exact QuotientGroup.eq.2 ((e _ _).1 k)
  · obtain ⟨g, rfl⟩ := h q
    exact ⟨g, (e _ _).2 (QuotientGroup.eq.1 (Quotient.out_eq _))⟩

theorem traceOne_map_iff {G G' E E' : Type} [Group G] [Group G'] [Ring E] [Ring E'] [MulSemiringAction G E] [MulSemiringAction G' E']
    (φ : G →* G') (ι : E' →+* E) (hι : Function.Injective ι) (ha : ∀ s x, ι (φ s • x) = s • ι x) {H N : Subgroup G} {H' N' : Subgroup G'}
    (hH : ∀ t, t ∈ H' ↔ ∃ s ∈ H, φ s = t) (hN : ∀ s, φ s ∈ N' ↔ s ∈ N) (x : E') : T1 H N (ι x) ↔ T1 H' N' x := by
  have h1 : (∀ s ∈ H ⊓ N, s • ι x = ι x) ↔ ∀ s ∈ H' ⊓ N', s • x = x := by
    refine ⟨fun h t ht => ?_, fun h s hs => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := (hH t).1 ht.1
      exact hι (by rw [ha, h s ⟨hs, (hN s).1 ht.2⟩])
    · rw [← ha, h _ ⟨(hH _).2 ⟨s, hs.1, rfl⟩, (hN s).2 hs.2⟩]
  unfold T1
  rw [h1]
  refine and_congr_right fun h => ?_
  have k := finsum_quotient_out_eq_finsum (N.subgroupOf H) (fun s : H => ((⟨φ s, (hH _).2 ⟨s, s.2, rfl⟩⟩ : H') : H' ⧸ N'.subgroupOf H'))
    (fun q => by
      obtain ⟨⟨t, ht⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨s, hs, rfl⟩ := (hH t).1 ht
      exact ⟨⟨s, hs⟩, rfl⟩)
    (fun a b => by
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, ← hN]; simp)
    (fun q => (q.out : G') • x)
  rw [← k, ← hι.eq_iff, map_one, show ι (finsum _) = ι.toAddMonoidHom _ from rfl, ι.toAddMonoidHom.map_finsum_of_injective hι]
  refine Eq.congr_left (finsum_congr fun q => ?_)
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (N'.subgroupOf H') (⟨φ q.out, (hH _).2 ⟨_, q.out.2, rfl⟩⟩ : H')
  rw [hn, Subgroup.coe_mul, mul_smul, h n.1.1 ⟨n.1.2, n.2⟩]
  exact (ha _ _).symm

section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (M : IntermediateField F E) [FiniteDimensional F M]

theorem valuation_le_one_and_mul_lt_of_inertia (du : TraceDualSize) (li : InertiaLifting) {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) (I : Subgroup (E ≃ₐ[F] E)) (y : M)
    (hI : ∀ s, s ∈ I ↔ ∀ x, v x ≤ 1 → v (s x - x) < 1)
    (hy : ∀ b : M, (∀ s : E ≃ₐ[F] E, v (s b) ≤ 1) → v (algebraMap F E (Algebra.trace F M (b * y))) ≤ 1) (x : E) :
    (I ≤ M.fixingSubgroup → v y ≤ 1) ∧ ∀ ϖ : F, T1 I M.fixingSubgroup x → v (algebraMap F E ϖ) < 1 → v y * v (algebraMap F E ϖ) < v x := by
  have : FiniteDimensional F F⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  obtain ⟨L, hM, hx, _, _⟩ : ∃ L : IntermediateField F E, M ≤ L ∧ x ∈ L ∧ FiniteDimensional F L ∧ IsGalois F L :=
    ⟨normalClosure F (M ⊔ F⟮x⟯ :) E, le_sup_left.trans (le_normalClosure _),
      (le_sup_right.trans (le_normalClosure (M ⊔ F⟮x⟯)) :) (mem_adjoin_simple_self F x), inferInstance, inferInstance⟩
  let φ := AlgEquiv.restrictNormalHom (F := F) (K₁ := E) L
  have ha : ∀ s (z : L), (φ s z : E) = s z := fun s z => AlgEquiv.restrictNormalHom_apply L s z
  have q := v.isEquiv_valuation_valuationSubring
  have hN : ∀ s, φ s ∈ (restrict hM).fixingSubgroup ↔ s ∈ M.fixingSubgroup := fun s => by
    simp only [IntermediateField.mem_fixingSubgroup_iff, mem_restrict, Subtype.ext_iff, ha]
    exact ⟨fun h z hz => h ⟨z, hM hz⟩ hz, fun h z hz => h _ hz⟩
  have k := du F L Γ (v.comap (algebraMap L E)) (I.map φ) (restrict hM) (restrictAlgEquiv hM y) (fun t => ?_) fun b hb => ?_
  · refine ⟨fun h => k.1 ?_, fun ϖ h1 h2 => k.2 ⟨x, hx⟩ ϖ ?_ h2⟩
    · rintro _ ⟨s, hs, rfl⟩; exact (hN s).2 (h hs)
    · exact (traceOne_map_iff φ (algebraMap L E) (algebraMap L E).injective ha (fun _ => Iff.rfl) hN ⟨x, hx⟩).1 h1
  · constructor
    · rintro ⟨s, hs, rfl⟩ z hz
      have := (hI s).1 hs z hz
      rwa [← ha] at this
    · intro h
      obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) E t
      obtain ⟨u, u1, u2⟩ := li F E v.valuationSubring L s fun z hz hv => by
        have := h ⟨z, hz⟩ hv
        rw [← q.lt_one_iff_lt_one, ← ha s ⟨z, hz⟩]; exact this
      refine ⟨u, (hI u).2 fun z hz => q.lt_one_iff_lt_one.2 (u1 z hz), AlgEquiv.ext fun z => Subtype.ext ?_⟩
      rw [ha, u2 _ z.2]; exact (ha s z).symm
  · obtain ⟨b, rfl⟩ := (restrictAlgEquiv hM).surjective b
    rw [← map_mul, Algebra.trace_eq_of_algEquiv]
    exact hy b fun s => by have := hb (φ s); rwa [Valuation.comap_apply, IntermediateField.algebraMap_apply, ha] at this

variable [IsAlgClosed E]
theorem placeModelReduction_of_trace_eq_one {x : M} (h : Algebra.trace F M x = 1) : T1 ⊤ M.fixingSubgroup (x : E) := by
  refine ⟨fun s hs => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs.2 _ x.2, ?_⟩
  have k := finsum_quotient_out_eq_finsum (M.fixingSubgroup.subgroupOf ⊤) (fun s : (⊤ : Subgroup (E ≃ₐ[F] E)) => s.1.toAlgHom.comp M.val)
    (fun σ => by
      obtain ⟨s, hs⟩ := exists_algEquiv_extending_algHom M.val σ
      exact ⟨⟨s, trivial⟩, AlgHom.ext hs⟩)
    (fun a b => by
      rw [Subgroup.mem_subgroupOf, IntermediateField.mem_fixingSubgroup_iff, AlgHom.ext_iff, Subtype.forall]
      exact forall₂_congr fun z _ => eq_comm.trans a.1.symm_apply_eq.symm)
    (fun σ => σ x)
  rw [finsum_eq_sum_of_fintype fun σ : M →ₐ[F] E => σ x, ← trace_eq_sum_embeddings, h, map_one] at k
  exact k

theorem sum_dualBasis_mul_apply_fixingSubgroup {n : ℕ} {a b : Fin n → M} (h : ∀ y, y = ∑ i, Algebra.trace F M (y * a i) • b i) (s : E ≃ₐ[F] E) :
    (s ∈ M.fixingSubgroup → ∑ i, (b i : E) * s (a i) = 1) ∧ (s ∉ M.fixingSubgroup → ∑ i, (b i : E) * s (a i) = 0) := by
  classical
  have k := Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap F M E)
    (fun σ => ∑ i, (b i : E) * σ (a i) - if σ = M.val then 1 else 0) (LinearMap.ext fun y => by
      have := congrArg M.val (h y)
      simp only [map_sum, Algebra.smul_def, trace_eq_sum_embeddings E, map_mul, Finset.sum_mul, AlgHom.commutes] at this
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, AlgHom.toLinearMap_apply, LinearMap.zero_apply, Finset.sum_mul]
      rw [this, Finset.sum_comm, sub_eq_zero]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by rw [coe_val]; ring) (s.toAlgHom.comp M.val)
  have e : s.toAlgHom.comp M.val = M.val ↔ s ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff, AlgHom.ext_iff, Subtype.forall]; rfl
  rw [sub_eq_zero] at k
  exact ⟨fun m => k.trans (if_pos (e.2 m)), fun m => k.trans (if_neg fun c => m (e.1 c))⟩

theorem exists_traceOne_valuation_bound (fr : IntegralClosureProjective) (du : TraceDualSize) (li : InertiaLifting) (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] [Algebra R F] [IsFractionRing R F]
    [Algebra R E] [IsScalarTower R F E] (hm : ∀ m : Ideal R, m.IsMaximal → ∃ w ∈ m, Prime w ∧ IsPrincipalIdealRing (R ⧸ Ideal.span {w})) :
    ∃ (n : ℕ) (a b : Fin n → E) (x : E), T1 ⊤ M.fixingSubgroup x ∧ (∀ i, a i ∈ M ∧ b i ∈ M ∧ IsIntegral R (b i)) ∧
      (∀ s : E ≃ₐ[F] E, (s ∈ M.fixingSubgroup → ∑ i, b i * s (a i) = 1) ∧ (s ∉ M.fixingSubgroup → ∑ i, b i * s (a i) = 0)) ∧
      ∀ y, (y = x ∨ ∃ i, y = a i) → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) (I : Subgroup (E ≃ₐ[F] E)),
        (∀ s, s ∈ I ↔ ∀ x, v x ≤ 1 → v (s x - x) < 1) → (∀ r, v (algebraMap R E r) ≤ 1) →
        (∀ z, (∀ s : E ≃ₐ[F] E, v (s z) ≤ 1) → ∃ r, v (algebraMap R E r) = 1 ∧ IsIntegral R (algebraMap R E r * z)) →
        (I ≤ M.fixingSubgroup → v y ≤ 1) ∧ ∀ (z : E) (ϖ : F), T1 I M.fixingSubgroup z → v (algebraMap F E ϖ) < 1 → v y * v (algebraMap F E ϖ) < v z := by
  obtain ⟨n, b, a, x, h1, h2, h3, h4⟩ := fr R F M hm
  have hi : ∀ z : M, IsIntegral R (z : E) ↔ IsIntegral R z := fun z => isIntegral_algHom_iff (M.val.restrictScalars R) Subtype.val_injective
  refine ⟨n, fun i => a i, fun i => b i, x, placeModelReduction_of_trace_eq_one M h3, fun i => ⟨(a i).2, (b i).2, (hi _).2 (h1 i)⟩, sum_dualBasis_mul_apply_fixingSubgroup M h4, fun y hy Γ _ v I hI hR hd => ?_⟩
  obtain ⟨y, rfl, hy'⟩ : ∃ y' : M, y = y' ∧ (y' = x ∨ ∃ i, y' = a i) := by
    rcases hy with rfl | ⟨i, rfl⟩
    exacts [⟨x, rfl, .inl rfl⟩, ⟨a i, rfl, .inr ⟨i, rfl⟩⟩]
  have k := valuation_le_one_and_mul_lt_of_inertia M du li v I y hI fun z hz => by
    obtain ⟨r, r1, r2⟩ := hd z hz
    obtain ⟨u, hu⟩ := h2 (algebraMap R F r • z) ((hi _).1 (by
      rwa [IntermediateField.coe_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply])) y hy'
    have := hR u
    rwa [IsScalarTower.algebraMap_apply R F E, hu, smul_mul_assoc, map_smul, smul_eq_mul, map_mul, map_mul, ← IsScalarTower.algebraMap_apply, r1, one_mul] at this
  exact ⟨(k 0).1, fun z => (k z).2⟩
end

theorem valuation_apply_le_one_iff_of_inertia {F E Γ : Type} [Field F] [Field E] [Algebra F E] [LinearOrderedCommGroupWithZero Γ] {v : Valuation E Γ} {s : E ≃ₐ[F] E}
    (h : ∀ x, v x ≤ 1 → v (s x - x) < 1) (x : E) : v (s x) ≤ 1 ↔ v x ≤ 1 := by
  refine ⟨fun k => by_contra fun c => ?_, fun k => by simpa using v.map_add_le (h x k).le k⟩
  rw [not_le] at c
  have h0 : x ≠ 0 := fun e => by simp [e] at c
  have h1 : v x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ c
  have h2 := v.map_add_lt (h _ h1.le) h1
  rw [sub_add_cancel, map_inv₀, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using h0))] at h2
  exact absurd k (not_le.2 h2)

theorem exists_inertia_subgroup_valuation (F : Type) {E Γ : Type} [Field F] [Field E] [Algebra F E] [LinearOrderedCommGroupWithZero Γ] (v : Valuation E Γ) :
    ∃ I : Subgroup (E ≃ₐ[F] E), ∀ s, s ∈ I ↔ ∀ x, v x ≤ 1 → v (s x - x) < 1 := by
  refine ⟨⟨⟨⟨{s | ∀ x, v x ≤ 1 → v (s x - x) < 1}, fun {s t} hs ht x hx => ?_⟩, fun x _ => by simp⟩, fun {s} hs x hx => ?_⟩, fun _ => Iff.rfl⟩
  · simpa using v.map_add_lt (hs _ ((valuation_apply_le_one_iff_of_inertia ht x).2 hx)) (ht x hx)
  · have := hs (s⁻¹ x) ((valuation_apply_le_one_iff_of_inertia hs _).1 (by simpa using hx))
    rw [v.map_sub_swap]; simpa using this

theorem tameCover_almostPurity : PlaceValuesAndConjugacy → CyclotomicTowerNorms → KummerTowerGroup → MaximumPrinciple₂ → ChartRingProperties → IntegralClosureProjective → TraceDualSize → InertiaLifting → APa := by
  intro ev cy _ gm rr fr du li p _ X hp c S M G hG hS hY hE
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := rr p X hp c
  rw [← Fx_adjoin_eq] at hG r5
  have ht : c.τ 0 ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ := subset_adjoin _ _ (by simp)
  have hz : X.c (X.ζ c.a - 1) ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ := by
    rw [map_sub, map_one]; exact sub_mem (subset_adjoin _ _ (by simp)) (one_mem _)
  generalize ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ = F at hG r1 r5 ht hz
  subst hG
  have := isGalois_intermediateField_of_mem ev hp c.tr ht
  have := finiteDimensional_adjoin_of_finite ev hp c.tr ht hS.1
  let : Algebra R F := (R.subtype.codRestrict F fun r => ((r1 r).1 r.2).1).toAlgebra
  have : IsScalarTower R F X.Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Function.Injective (algebraMap R F) := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  have : FaithfulSMul R F := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have : IsFractionRing R F := IsFractionRing.of_field R F fun z => by
    obtain ⟨r, a, b, d⟩ := r5 ⊤ (.inl rfl) z fun _ _ => trivial
    have h0 : r ≠ 0 := fun e => by simp [e] at b
    exact ⟨⟨r * z, (r1 _).2 ⟨mul_mem ((r1 r).1 a).1 z.2, d⟩⟩, ⟨r, a⟩, Subtype.ext (mul_div_cancel_left₀ _ h0).symm⟩
  have : IsIntegrallyClosed R := (isIntegrallyClosed_iff F).2 fun {z} h =>
    ⟨⟨z, (r1 _).2 ⟨z.2, (r3 _).1 (h.map (IsScalarTower.toAlgHom R F X.Ω))⟩⟩, rfl⟩
  obtain ⟨n, a, b, x, k1, k2, k3, k4⟩ := exists_traceOne_valuation_bound (adjoin F S) fr du li R r4
  let φ := (X.PointwiseFixingSubgroup F).subtype.comp (galEquivFixingSubgroup F).toMonoidHom
  have hN : ∀ s, φ s ∈ X.PointwiseFixingSubgroup S ↔ s ∈ (adjoin F S).fixingSubgroup := fun s => mem_pointwiseFixer_iff.trans (mem_fixingSubgroup_adjoin_iff S s).symm
  have hF : ∀ s, φ s ∈ X.PointwiseFixingSubgroup F := fun s => (galEquivFixingSubgroup F s).2
  have hs : ∀ t ∈ X.PointwiseFixingSubgroup F, ∃ s, φ s = t := fun t h => ⟨(galEquivFixingSubgroup F).symm ⟨t, h⟩, rfl⟩
  have hT := fun H H' h => traceOne_map_iff φ (RingHom.id X.Ω) Function.injective_id (fun _ _ => rfl) (H := H) (H' := H') h hN
  have hB : ∀ y, (y = x ∨ ∃ i, y = a i) → c.Bd y M := fun y hy => by
    refine ((gm p X hp c).1 y M).1.2 ⟨fun V hV => ?_, fun w hw => ?_⟩
    · obtain ⟨I, hI⟩ := exists_inertia_subgroup_valuation F V.valuation
      refine (V.valuation_le_one_iff _).1 ((k4 y hy _ _ I hI (fun r => (V.valuation_le_one_iff _).2 (((r1 r).1 r.2).2 V hV).1) fun z h => ?_).1 fun s m => ?_)
      · obtain ⟨r, a, b, d⟩ := r5 V (.inr (.inl hV)) z fun t m => by
          obtain ⟨s, rfl⟩ := hs t m
          exact (V.valuation_le_one_iff _).1 (h s)
        exact ⟨⟨r, a⟩, b, (r3 _).2 d⟩
      · refine (hN s).1 (hY V hV _ ⟨hF s, mem_Fx_Cs_iff.2 fun u => ?_⟩ (smul_valuationSubring_eq_iff₂.2 fun f => ?_))
        · have : V.valuation (φ s (X.c u) - X.c u) < 1 := (hI s).1 m _ ((V.valuation_le_one_iff _).2 (c_mem_valuationSubring hV.1 u))
          rw [← c_res_eq_apply_c, ← map_sub, valuation_c_lt_one_iff hV.1, sub_eq_zero] at this
          rw [← c_res_eq_apply_c, this]
        · rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff]; exact valuation_apply_le_one_iff_of_inertia ((hI s).1 m) f
    · obtain ⟨I, hI⟩ := exists_inertia_subgroup_valuation F w
      obtain ⟨z, z1, z2⟩ := hE w hw (I.map φ) fun t => ⟨fun ⟨s, m, e⟩ => e ▸ ⟨hF s, (hI s).1 m⟩, fun h => by
        obtain ⟨s, rfl⟩ := hs t h.1
        exact ⟨s, (hI s).2 h.2, rfl⟩⟩
      have l : ‖X.ζ c.a - 1‖₊ < 1 := by
        have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
        refine NNReal.coe_lt_coe.1 (lt_of_not_ge fun h => ?_)
        have := one_le_pow₀ (n := p ^ (c.a - 1) * (p - 1)) (show 1 ≤ ‖X.ζ c.a - 1‖ from h)
        rw [(cy p X hp c.a c.pos).1] at this
        exact absurd (inv_lt_one_of_one_lt₀ h1) (not_lt.2 this)
      have k := (k4 y hy _ w I hI (fun r => (((gm p X hp c).1 r 1).1.1 ((r1 r).1 r.2).2).2 w hw) fun z h => ?_).2 z ⟨_, hz⟩
        ((hT _ _ (fun _ => Iff.rfl) z).2 z1) ((hw.1 _).trans_lt l)
      · have e : w (algebraMap F X.Ω ⟨_, hz⟩) = _ := hw.1 _
        rw [e] at k
        exact (lt_of_mul_lt_mul_right (k.trans_le z2) zero_le).le
      · obtain ⟨r, a, b, d⟩ := r5 _ (.inr (.inr ⟨w, hw, rfl⟩)) z fun t m => by
          obtain ⟨s, rfl⟩ := hs t m
          exact h s
        exact ⟨⟨r, a⟩, w.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.2 b, (r3 _).2 d⟩
  refine ⟨n, a, b, x, (hT ⊤ _ (fun t => ⟨fun m => (hs t m).imp fun _ e => ⟨trivial, e⟩, fun ⟨s, _, e⟩ => e ▸ hF s⟩) x).1 k1, hB x (.inl rfl),
    fun i => ⟨hB _ (.inr ⟨i, rfl⟩), (r3 _).1 (k2 i).2.2, fun t m => ?_⟩, fun t m => ?_⟩
  · obtain ⟨s, rfl⟩ := hs t m.1
    have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 ((hN s).1 m.2)
    exact ⟨this _ (k2 i).1, this _ (k2 i).2.1⟩
  · obtain ⟨s, rfl⟩ := hs t m
    rw [hN]; exact k3 s
end ProPGrothendieck.SenTheoryCharts
