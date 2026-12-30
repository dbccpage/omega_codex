import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers.TowerLevelForms (div_mem_adjoin_ratios)
section
variable {k K Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field K] [Algebra k K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra k Ω]
section
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
variable {M : Type} [Field M] [Algebra k M] {n m : ℕ}
theorem genus_add_two_le_of_not_hyperelliptic [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M] (y : ¬ IsHyperelliptic₂ k M) (D : Dv k M) (hm : 5 ≤ m) (d : deg D + 1 = 2 * m)
    (h1 : m ≤ dm k (LL D)) : gen k M + 2 ≤ 2 * m := by
  by_contra o
  have := two_mul_lt_dim_riemannRochSpace_add_self hm (fun A b e => by_contra fun x => by
    have ⟨a1, a2⟩ := And.intro (riemann_roch₂ A) (cliffordInequality_holds₂ k M A)
    obtain ⟨g, g0, g1⟩ | ⟨g, g0, g1⟩ | g := cliffordEqualityCase_holds₂ k M A (by omega) (by omega) (by omega)
    · have := deg_principal_divisor_eq_zero₂ (k := k) g
      rw [show dv k g = -A from Finsupp.ext g1, deg_neg] at this
      omega
    · have := deg_form_divisor_eq_two_genus_sub_two (k := k) g0
      rw [show dw k g = A from Finsupp.ext g1] at this
      omega
    exact y g) d h1
  have ⟨a1, a2⟩ := And.intro (riemann_roch₂ (D + D)) (cliffordInequality_holds₂ k M (D + D))
  rw [deg_add] at a1 a2
  omega
theorem genus_le_of_sysDeg_add_one_eq (f : Fin m → M) (hn : IsFunctionFieldOfGenus k M n) (hm : 5 ≤ m) (hf : LinearIndependent k f) (a : adjoin k {z : M | ∃ i j, z = f i / f j} = ⊤) (d : sysDeg k f + 1 = 2 * m) : n ≤ m + 4 := by
  obtain ⟨_, _, _, rfl⟩ := hn
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have ⟨h1, h2⟩ := And.intro (succ_le_dim_baseDivisor_of_linearIndependent f hf) (deg_linearSystemDivisor (k := k) f)
  have ⟨h3, h4⟩ := And.intro (riemann_roch₂ (linearSystemDivisor k f)) (cliffordInequality_holds₂ k M (linearSystemDivisor k f))
  by_contra o
  obtain ⟨u, hu, v⟩ := (dim_riemannRoch_pos_iff _).1 ((cl_i (linearSystemDivisor k f)).subst (motive := (0 < ·)) (by omega))
  have w : ∀ i, f i * u ∈ WW (0 : Dv k M) := fun i => .inr fun V => by
    have ⟨a1, a2⟩ := And.intro (v V) (iInf_ord_le_ord V f i)
    rw [Finsupp.sub_apply, form_divisor_apply_eq_formOrder, baseDivisor_apply_eq_neg_iInf_ord] at a1
    rw [ordw_mul_eq_ord_add_ordw V (hf.ne_zero i) hu, ordw_eq_ord_add_ordw_one V hu, Finsupp.zero_apply]
    omega
  have y := (canonicalMapDegree_holds k M (by omega)).2.1 (top_unique (a.ge.trans (IntermediateField.adjoin.mono _ _ _ fun z ⟨i, j, e⟩ => ⟨_, w i, _, w j, e.trans (mul_div_mul_right _ _ hu).symm⟩)))
  have := genus_add_two_le_of_not_hyperelliptic y _ hm (h2 ▸ d) h1
  have := genus_add_two_le_of_not_hyperelliptic (m := gen k M - (r + 1)) y (dw k 1 - linearSystemDivisor k f) (by omega) (by rw [deg_sub, deg_canonical_eq_two_genus_sub_two]; omega) (by rw [← cl_i]; omega)
  omega
end
theorem two_mul_genus_le_add_eight {n m n0 b : ℕ} (g : Fin n → K) (θ : Fin n → Ω) (f : Fin m → K) (Y : Finset (Fin n → Ω))
    (E : IntermediateField k K) [Algebra.IsAlgebraic E K] (hθ : AlgebraicIndependent k θ) (hm : 5 ≤ m) (hf : LinearIndependent k f)
    (hs : Submodule.span k (Set.range f) = Submodule.span k (Set.range g))
    (hE : E = adjoin k {z : K | ∃ i j : Fin m, z = f i / f j}) (hY : Y.card < b) (hG : IsFunctionFieldOfGenus k E n0)
    (hz : ∀ φ : K →ₐ[k] Ω, ∑ j, θ j * φ (g j) = 0 → ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) :
    b ≤ 2 * m → 2 * n0 ≤ b + 8 := by
  let i0 : Fin m := ⟨0, by omega⟩
  have h0 := hf.ne_zero i0
  have hm' : ∀ u ∈ Submodule.span k (Set.range f), u / f i0 ∈ E := fun u hu =>
    hE ▸ div_mem_adjoin_ratios f i0 h0 hu (Submodule.subset_span ⟨i0, rfl⟩)
  let F : Fin m → E := fun i => ⟨_, hm' (f i) (Submodule.subset_span ⟨i, rfl⟩)⟩
  let G : Fin n → E := fun j => ⟨_, hm' (g j) (hs ▸ Submodule.subset_span ⟨j, rfl⟩)⟩
  let L : E →ₗ[k] K := (LinearMap.mulRight k (f i0)).comp E.val.toLinearMap
  have hL : Function.Injective L := fun a b e => Subtype.ext (mul_right_cancel₀ h0 e)
  have e1 : L ∘ F = f := funext fun i => div_mul_cancel₀ _ h0
  have e2 : L ∘ G = g := funext fun i => div_mul_cancel₀ _ h0
  have hF : LinearIndependent k F := LinearIndependent.of_comp L (e1.symm ▸ hf)
  have hS : Submodule.span k (Set.range F) = Submodule.span k (Set.range G) := Submodule.map_injective_of_injective hL (by
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp, e1, e2, hs])
  have hadj : adjoin k {z : E | ∃ i j : Fin m, z = F i / F j} = ⊤ := by
    have a1 : adjoin k {z : K | ∃ i j : Fin m, z = f i / f j} ≤ (adjoin k {z : E | ∃ i j : Fin m, z = F i / F j}).map E.val := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨i, j, rfl⟩
      exact ⟨F i / F j, subset_adjoin _ _ ⟨i, j, rfl⟩, div_div_div_cancel_right₀ h0 _ _⟩
    refine top_le_iff.1 fun z _ => ?_
    obtain ⟨z', h1, h2⟩ := a1 (hE.le z.2)
    obtain rfl : z' = z := Subtype.ext h2
    exact h1
  have ⟨q1, q2⟩ := And.intro (cliffordRefinedBound_holds k E n0 m F hG hm hF hadj).1 (genus_le_of_sysDeg_add_one_eq F hG hm hF hadj)
  obtain ⟨i1, i2, i3, -⟩ := hG
  have := sysDeg_le_card k E Ω n m G θ F Y hθ (by omega) hF hS hadj fun φ hφ => by
    obtain ⟨io, hio⟩ : ∃ io : K →ₐ[k] Ω, ∀ z : E, io z = φ z := by
      let _ : Algebra E Ω := (φ : E →+* Ω).toAlgebra
      let j : K →ₐ[E] Ω := IsAlgClosed.lift
      exact ⟨⟨j, fun s => (j.commutes (algebraMap k E s)).trans (φ.commutes s)⟩, fun z => j.commutes z⟩
    have h3 : ∀ j, φ (G j) = io (g j) / io (f i0) := fun j => by rw [← hio, ← map_div₀]
    have h4 : io (f i0) ≠ 0 := (map_ne_zero io).2 h0
    obtain ⟨y, hy, la, h5⟩ := hz io (by
      have h6 : ∑ j, θ j * φ (G j) = 0 := hφ
      simp only [h3, ← mul_div_assoc, ← Finset.sum_div] at h6
      exact (div_eq_zero_iff.1 h6).resolve_right h4)
    exact ⟨y, hy, la / io (f i0), fun j => by rw [h3, h5]; ring⟩
  omega

theorem exists_genus_ratioField_two_mul_le_add_eight (ht : Algebra.trdeg k K = 1) {n w n1 b : ℕ} (M : IntermediateField k K) (hM : IsFunctionFieldOfGenus k M n1) (S : Set K)
    (hSM : ratioField k S ≤ M) (g : Fin n → K) (θ : Fin n → Ω) (u : Fin w → K) (Y : Finset (Fin n → Ω)) (hθ : AlgebraicIndependent k θ)
    (hw : 5 ≤ w) (hu : LinearIndependent k u) (hu' : ∀ i, u i ∈ S) (hg : ∀ j, g j ∈ S)
    (hS : ∀ z ∈ S, z ∈ Submodule.span k (Set.range g)) (hY : Y.card < b)
    (hz : ∀ φ : K →ₐ[k] Ω, ∑ j, θ j * φ (g j) = 0 → ∃ y ∈ Y, ∃ la : Ω, ∀ j, φ (g j) = la * y j) :
    ∃ n0, IsFunctionFieldOfGenus k (ratioField k S) n0 ∧ (b ≤ 2 * w → 2 * n0 ≤ b + 8) := by
  have : Module.Finite k (Submodule.span k (Set.range g)) := FiniteDimensional.span_of_finite k (Set.finite_range g)
  obtain ⟨f, hf1, hs, hfi⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range g)
  have hm : w ≤ Module.finrank k (Submodule.span k (Set.range g)) := by
    have a : LinearIndependent k fun i => (⟨u i, hS _ (hu' i)⟩ : Submodule.span k (Set.range g)) :=
      LinearIndependent.of_comp (Submodule.subtype _) hu
    simpa using a.fintype_card_le_finrank
  generalize Module.finrank k (Submodule.span k (Set.range g)) = m at f hm hf1 hs hfi
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h0 := hfi.ne_zero i0
  have hE : ratioField k S = adjoin k {z | ∃ i j, z = f i / f j} := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ ?_)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact div_mem_adjoin_ratios f i0 h0 (hs ▸ hS _ ha) (hs ▸ hS _ hb)
    · rintro _ ⟨i, j, rfl⟩
      obtain ⟨a, ha⟩ := hf1 i
      obtain ⟨c, hc⟩ := hf1 j
      exact ⟨_, ha ▸ hg a, _, hc ▸ hg c, rfl⟩
  have hy : f i1 / f i0 ∈ ratioField k S := hE.ge (subset_adjoin _ _ ⟨i1, i0, rfl⟩)
  have hc : ∀ c, algebraMap k K c ≠ f i1 / f i0 := fun c e => by
    have h1 : (1 : k) • f i1 = c • f i0 := by rw [one_smul, Algebra.smul_def, e, div_mul_cancel₀ _ h0]
    have h2 := hfi.eq_of_smul_apply_eq_smul_apply 1 c i1 i0 one_ne_zero h1
    exact one_ne_zero (congrArg Fin.val h2)
  have ht' : Transcendental k (f i1 / f i0) := fun h => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))
    exact hc c e
  have : Algebra.IsAlgebraic (ratioField k S) K := ⟨isAlgebraic_of_trdeg_one_of_transcendental_mem ht _ ht' hy⟩
  obtain ⟨n0, -, hn, -⟩ := (gn_holds₂ k M (ratioField k S) _ hM).2 (inclusion hSM) fun e => by
    obtain ⟨c, e1⟩ := IntermediateField.mem_bot.1 (e.le ⟨⟨_, hy⟩, rfl⟩)
    exact hc c (congrArg Subtype.val e1)
  have := two_mul_genus_le_add_eight g θ f Y _ hθ (by omega) hfi hs hE hY hn hz
  exact ⟨n0, hn, by omega⟩
end
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {T : BranchedGaloisCover (Qb p) G} {δ : Subgroup G → (G → ℂ_[p]) → T.KK}
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem family_ratioField_levelForms_add_eight {r : ℕ} (hK : FreeTowerWeightOneDimension p G r) (hD : DeterminantWeightExists p G r) (hF : Fr p G r) (hS : T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p)) (hδ : Del p T δ)
    (h : HoldsForCofinalOpenNormal fun V => ∃ w, rk V r ≤ 2 * w ∧ Dim p T V w) :
    Fam T (fun V n => 2 * n ≤ rk V r + 8) fun V => ratioField (Qb p) (levelForms δ V.toSubgroup) := by
  have hA := ga_holds₂ (Qb p) G T
  refine ⟨fun N V hle => adjoin.mono _ _ _ ?_, fun V d z hz => ⟨action_mem_ratioField_levelForms_of_normal hδ V.isOpen' V.isNormal' d z hz,
    fun hd => (hA.1 _ z).1 (ratioField_levelForms_le_fixedField hδ V.isOpen' hz) d hd⟩, ?_⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, levelForms_antitone hδ V.isOpen' N.isOpen' hle ha, b, levelForms_antitone hδ V.isOpen' N.isOpen' hle hb, rfl⟩
  obtain ⟨V0, -, o0, n0, w0, a0, d0⟩ := h ⊤ isOpen_univ
  obtain ⟨u0, b0, c0⟩ := exists_weightOne_linearIndependent_forms hδ o0 d0
  have i0 : Fin w0 := ⟨0, by unfold rk at a0; omega⟩
  have g0 : δ V0 (u0 i0) ≠ 0 := c0.ne_zero i0
  obtain ⟨v, hv, h0⟩ : ∃ v ∈ V0, u0 i0 v ≠ 0 := by
    simpa using mt ((hδ V0 o0).1 _ (b0 i0)).2.1.2 g0
  obtain ⟨N1, o1, h1⟩ := exists_open_nine_le_index (b0 i0) hv h0
  refine ⟨⟨⟨V0, o0⟩, n0⟩, fun N => ?_⟩
  obtain ⟨V, hle, o, n, w, a, dm⟩ := h (N.toSubgroup ⊓ (V0 ⊓ N1)) (N.isOpen'.inter (o0.inter o1))
  have h9 := h1 V (fun x hx => (hle hx).2.2) o n
  have hr : 1 ≤ r - 1 := by have := hF.2.2.1; omega
  have h5 : 5 ≤ w := by
    have : 9 * 1 ≤ V.index * (r - 1) := Nat.mul_le_mul h9 hr
    unfold rk at a; omega
  refine ⟨⟨⟨V, o⟩, n⟩, fun x hx => (hle hx).1, fun d hd hz => ?_, ?_⟩
  · have e0 : T.af d (δ V0 (u0 i0)) = δ V0 (u0 i0) := (hA.1 _ _).1 ((hδ V0 o0).1 _ (b0 i0)).1 d hd
    have e1 := dim_zpowers_sup_of_fixes_forms hδ o n (d := d) (fun z hz' => by
      have := hz _ (subset_adjoin _ _ ⟨z, hz', _, levelForms_antitone hδ o0 o (fun x hx => (hle hx).2.1) ⟨_, b0 i0, rfl⟩, rfl⟩)
      rwa [map_div₀, e0, div_left_inj' g0] at this) dm
    have hW : V ≤ Subgroup.zpowers d ⊔ V := le_sup_right
    obtain ⟨m, m1, m2, -⟩ := hD hF T _ hS (Subgroup.isOpen_mono hW o)
    have e2 := Subgroup.relIndex_mul_index hW
    obtain ⟨k, hk⟩ := hF.2.1 V o n
    have e3 := eq_one_of_mul_eq_odd_prime_pow_of_bounds Fact.out hF.1 (e2.trans hk) (e2 ▸ h9) hr (e2 ▸ a) (((m2 w).1 e1).trans m1)
    exact Subgroup.relIndex_eq_one.1 e3 (Subgroup.mem_sup_left (Subgroup.mem_zpowers d))
  · obtain ⟨m, m1, m2, -⟩ := hD hF T V hS o
    obtain ⟨l, g, Ω, _, _, _, _, θ, Y, k1, k2, k3, k4, k5⟩ := hK hF T δ V hS hδ o ((m2 1).2 (by have := (m2 w).1 dm; omega))
    obtain ⟨u, b, c⟩ := exists_weightOne_linearIndependent_forms hδ o dm
    obtain ⟨n1, hn1⟩ := (hA.2.1 V o).1
    obtain ⟨n2, x1, x2⟩ := exists_genus_ratioField_two_mul_le_add_eight (branchedGaloisCover_trdeg_eq_one T) _ hn1 _ (ratioField_levelForms_le_fixedField hδ o) _ θ _ Y k3 h5 c (fun i => ⟨_, b i, rfl⟩)
      (fun j => ⟨_, k1 j, rfl⟩) (fun _ ⟨y, hy, e⟩ => e ▸ k2 y hy) k4 k5
    exact ⟨n2, x2 a, x1⟩

end ProPGrothendieck.FreeGroupTowers
