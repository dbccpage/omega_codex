import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open IntermediateField ProPGrothendieck.FinitelyGeneratedFields
theorem exists_sum_mul_monoidHom_ne_zero {G B R : Type} [Fintype G] [Monoid B] [Field R] (hR : ∀ m : ℕ, m ≠ 0 → (m : R) ≠ 0) (c : G → B →* R) (k : G → R) (o : G)
    (h : ∀ g, c g = c o → k g = 1) : ∃ x, ∑ g, k g * c g x ≠ 0 := by
  classical
  by_contra hn
  have e := linearIndependent_iff.1 (linearIndependent_monoidHom B R) (∑ g, Finsupp.single (c g) (k g))
    (funext fun x => by simpa [map_sum] using not_not.1 (not_exists.1 hn x))
  have e1 := DFunLike.congr_fun e (c o)
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finsupp.zero_apply, ← Finset.sum_filter] at e1
  rw [Finset.sum_congr rfl fun g hg => h g (Finset.mem_filter.1 hg).2, Finset.sum_const, nsmul_one] at e1
  exact hR _ (Finset.card_ne_zero.2 ⟨o, by simp⟩) e1

theorem exists_valuation_eq_of_inertia_fixed_finite {F N : Type} [Field F] [Field N] [Algebra F N] [FiniteDimensional F N] [IsGalois F N] (V : ValuationSubring N) (r : N) (r0 : r ≠ 0)
    (hm : ∀ m : ℕ, m ≠ 0 → V.valuation m = 1) (hv : ∀ g : N ≃ₐ[F] N, V.valuation (g r) = V.valuation r)
    (h : ∀ s : N ≃ₐ[F] N, (∀ x ∈ V, V.valuation (s x - x) < 1) → s r = r) : ∃ y, V.valuation r = V.valuation (algebraMap F N y) := by
  classical
  let B := cjB N (V.comap (algebraMap F N))
  have mB : ∀ (g : N ≃ₐ[F] N) (x : B), g x ∈ V := fun g x => mem_iInf_valuationSubring_over_iff.1 (map_mem_iInf_valuationSubring_over g x.2) V rfl
  obtain ⟨c, hc⟩ : ∃ c : (N ≃ₐ[F] N) → B →* IsLocalRing.ResidueField V, ∀ g x, c g x = IsLocalRing.residue V ⟨_, mB g x⟩ :=
    ⟨fun g => ((IsLocalRing.residue V).comp (((g : N →+* N).comp B.subtype).codRestrict V (mB g))).toMonoidHom, fun _ _ => rfl⟩
  have z0 : ∀ x : V, IsLocalRing.residue V x = 0 ↔ V.valuation x < 1 := fun x => (IsLocalRing.residue_eq_zero_iff x).trans (V.valuation_lt_one_iff x)
  have v0 : V.valuation r ≠ 0 := (map_ne_zero _).2 r0
  let k : (N ≃ₐ[F] N) → V := fun g => ⟨g r / r, (V.valuation_le_one_iff _).1 (by rw [map_div₀, hv, div_self v0])⟩
  have k1 : ∀ g, c g = c 1 → k g = 1 := fun g e => Subtype.ext ((div_eq_one_iff_eq r0).2 (h g fun x hx => by
    have a : ∀ b : B, V.valuation (g b - b) < 1 := fun b => (z0 (⟨_, mB g b⟩ - ⟨_, mB 1 b⟩)).1 (by
      rw [map_sub, ← hc, ← hc, e, sub_self])
    obtain ⟨s, hs, h1, h2⟩ := exists_denom_mul_mem_iInf_valuationSubring_over (A := V.comap (algebraMap F N)) V x hx
    have h3 : V.valuation (g s) = 1 := le_antisymm ((V.valuation_le_one_iff _).2 (mB g ⟨s, hs⟩)) (not_lt.1 fun e => h1 (by
      simpa using V.valuation.map_sub_lt e (a ⟨s, hs⟩)))
    rw [← one_mul (V.valuation _), ← h3, ← map_mul, show g s * (g x - x) = (g (s * x) - s * x) - (g s - s) * x by rw [map_mul]; ring, h3]
    refine V.valuation.map_sub_lt (a ⟨_, h2⟩) ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.valuation_le_one_iff x).2 hx)) (a ⟨s, hs⟩)))
  obtain ⟨x, hx⟩ := exists_sum_mul_monoidHom_ne_zero (fun m m0 e => (hm m m0).not_lt ((z0 m).1 ((map_natCast _ m).trans e))) c
    (fun g => IsLocalRing.residue V (k g)) 1 fun g e => by rw [k1 g e, map_one]
  let u : V := ∑ g, k g * ⟨_, mB g x⟩
  have u1 : V.valuation u = 1 := le_antisymm (V.valuation_le_one u) (not_lt.1 fun e => hx (by
    rw [← (z0 u).2 e, map_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [map_mul, hc]))
  have u2 : (u : N) = ∑ g : N ≃ₐ[F] N, g r / r * g x := map_sum V.subtype _ _
  refine ⟨Algebra.trace F N (r * x), ?_⟩
  rw [trace_eq_sum_automorphisms, ← mul_one (V.valuation r), ← u1, ← map_mul, u2, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun g _ => by rw [map_mul]; field_simp)

theorem valuation_comap_isEquiv₂ {B Ω : Type} [Field B] [Field Ω] (θ : B →+* Ω) (V : ValuationSubring Ω) :
    (V.comap θ).valuation.IsEquiv (V.valuation.comap θ) :=
  Valuation.isEquiv_iff_val_le_one.2 fun {x} => by simp [ValuationSubring.valuation_le_one_iff]

theorem inertiaFixedRootHasValueBelow_holds : InertiaFixedRootHasValueBelow := by
  classical
  rintro F Ω _ _ _ _ V r n hm n0 ⟨a, ha⟩ h
  by_cases r0 : r = 0
  · exact ⟨0, by simp [r0]⟩
  have lc : ∀ (x : Ω) (P : Ω → Prop), IsClosed {s : Ω ≃ₐ[F] Ω | P (s x)} := fun x P => ⟨isOpen_iff_mem_nhds.2 fun s hs =>
    Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul s⁻¹)).mem_nhds (by simp))
      fun t ht => by
        have e : t x = s x := s.symm_apply_eq.1 ht
        simpa [e] using hs⟩
  obtain ⟨T, hT⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed ((lc r (· ≠ r)).isCompact) (fun x : V => {s : Ω ≃ₐ[F] Ω | V.valuation (s x - x) < 1})
    (fun x => lc x fun y => V.valuation (y - x) < 1) (Set.eq_empty_of_forall_notMem fun s hs => hs.1 (h s fun x hx => Set.mem_iInter.1 hs.2 ⟨x, hx⟩))
  let N := FiniteGaloisIntermediateField.adjoin F (insert r (T.image Subtype.val : Finset Ω) : Set Ω)
  have mN := FiniteGaloisIntermediateField.subset_adjoin F (insert r (T.image Subtype.val : Finset Ω) : Set Ω)
  have E := valuation_comap_isEquiv₂ (algebraMap N Ω) V
  obtain ⟨y, hy⟩ := exists_valuation_eq_of_inertia_fixed_finite (F := F) (V.comap (algebraMap N Ω)) ⟨r, mN (Set.mem_insert _ _)⟩ (fun e => r0 (congrArg Subtype.val e))
    (fun m m0 => E.eq_one_iff_eq_one.2 (by simpa using hm m m0)) (fun g => (pow_left_inj₀ zero_le zero_le n0).1 (by
      rw [← map_pow, ← map_pow, ← map_pow, show (_ : N) ^ n = algebraMap F N a from Subtype.ext ha.symm, g.commutes])) fun g hg => by
    obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := N) Ω g
    have e : ∀ x : N, (AlgEquiv.restrictNormalHom N s x : Ω) = s x := fun x => AlgEquiv.restrictNormal_commutes s N x
    refine Subtype.ext ((e _).trans (not_not.1 fun c => Set.eq_empty_iff_forall_notMem.1 hT s ⟨c, Set.mem_iInter₂.2 fun x hx => ?_⟩))
    have := E.lt_one_iff_lt_one.1 (hg ⟨x, mN (Set.mem_insert_of_mem _ (Finset.mem_image_of_mem _ hx))⟩ x.2)
    rw [Valuation.comap_apply, map_sub] at this
    exact (congrArg (fun y => V.valuation (y - x)) (e _)).symm.trans_lt this
  exact ⟨y, E.eq_iff.1 hy⟩
end ProPGrothendieck.ProSigmaSurfaceGroups
