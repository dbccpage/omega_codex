import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.FiniteIndexSubgroup.Part02

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Matrix IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.F ProPGrothendieck.SO.S
theorem g1_of (au : S.CompactAutomorphismMultiplier) (lg : ∀ (p : ℕ) [Fact p.Prime], ∃ f : ℤ_[p]ˣ →* Multiplicative ℤ_[p], Continuous f ∧ ∀ u, f u = 1 ↔ IsOfFinOrder u) (wr : QuotientUnramifiedProP) : GeometricGroupStatement (· = 1) := by
  rintro p hp Y k _ _ _ T ck tb Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj ij hπ ho hk hu φ κ hκ d1 ⟨S₀, ar⟩
  let K := adjoin ℚ T
  have pt : IsFiniteOverPurelyTranscendental₂ K := g1_pt ck tb.1
  have : Algebra.IsAlgebraic K k := by have := tb.isAlgebraic_field; rwa [Subtype.range_coe] at this
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := f1_alg (K := K) (k := k) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have td : Algebra.trdeg K Ω = 1 := by rw [← trdeg_add_eq K k, trdeg_eq_zero, zero_add, ← re_deg (adjoin k (A : Set Ω)), d1]
  have : MeasureValuedCocycles.Pf (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) := {}
  obtain ⟨r, r3⟩ := re_res (k := K) (L := k) (A : Set Ω)
  obtain ⟨tor, C, _, _, _, L, J, η, U, li, lift, LJ, cJ, cη, hη, into, iJ, hU⟩ := au p Y
  have kc := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding (j := j.comp φ.toMonoidHom) (hj.comp φ.continuous_toFun) (ij.comp φ.injective) hκ
  choose a ha using fun e => lift (κ e) (kc.comp (.prodMk_right e))
  let δ := (MonoidHom.mk' a fun x y => li (by simp [ha])).prod (r.toMonoidHom.comp π)
  have ca : Continuous a := into E a fun x => by simp only [ha]; exact kc.comp (.prodMk_left x)
  have cΔ : IsClosed (δ.range : Set (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω))) := (isCompact_range (ca.prodMk (r.continuous.comp hπ))).isClosed
  have kj : ∀ q, κ (j (φ q)) = MulAut.conj q := fun q => MulEquiv.ext fun y => φ.injective (ij (by rw [hκ]; simp))
  have dj : ∀ q, δ (j (φ q)) = (J q, 1) := fun q => Prod.ext (li ((ha _).trans ((kj q).trans (LJ q).symm))) ((congrArg r (hk.ge ⟨_, rfl⟩)).trans (map_one r))
  have c0 : IsClosed {x | ∀ d ∈ δ.range, x * d * x⁻¹ ∈ δ.range} := by
    simp only [Set.ofPred_forall]; exact isClosed_biInter fun d _ => cΔ.preimage (by fun_prop)
  let N₀ : Submonoid (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := ⟨⟨{x | ∀ d ∈ δ.range, x * d * x⁻¹ ∈ δ.range}, fun u v d m => by simpa only [_root_.mul_inv_rev, mul_assoc] using u _ (v d m)⟩, fun d m => by simpa only [one_mul, inv_one, mul_one] using m⟩
  let N : Subgroup (C × (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := ⟨N₀, fun {x} u => closure_minimal (by rintro _ ⟨n, rfl⟩; exact pow_mem (S := N₀) u n) c0 ((closure_range_zpow_eq_pow x).le (subset_closure ⟨-1, zpow_neg_one x⟩))⟩
  have o1 : IsOpen (N.map (.snd C _) : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := Subgroup.isOpen_of_mem_nhds (g := 1) _ ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S₀, fun s m => by
    obtain ⟨c, u, w⟩ := ar s.toRingEquiv m fun z o => (s.restrictScalars K).commutes ⟨z, subset_adjoin ℚ T o⟩
    obtain ⟨x, hx⟩ := lift (MulAut.congr φ.toMulEquiv.symm c) (φ.continuous_invFun.comp (u.comp φ.continuous_toFun))
    have e : ∀ y, φ (L x y) = c (φ y) := fun y => by rw [hx]; exact φ.apply_symm_apply _
    refine ⟨(x, s), ?_, rfl⟩
    rintro _ ⟨g, rfl⟩
    refine (w g).imp fun g' t => eq_mul_inv_of_mul_eq (Prod.ext (li (MulEquiv.ext fun y => φ.injective (ij ?_))) (AlgEquiv.ext fun z => (r3 _ _).trans ((t.1 z).trans (congrArg s (r3 _ _).symm))))
    change j (φ (L (a g' * x) y)) = j (φ (L (x * a g) y))
    rw [map_mul, map_mul, ha, ha, MulAut.mul_apply, MulAut.mul_apply, hκ, e, e, t.2 _ _ (hκ g y)]⟩)
  have fx : ∀ e c, r (π e) (algebraMap k Ω c) = algebraMap k Ω c := fun e c => (r3 _ _).trans (((π e).restrictScalars k).commutes c)
  have ge : δ.range.map (.snd C _) = Ge _ := le_antisymm (by rintro _ ⟨_, ⟨e, rfl⟩, rfl⟩; exact (mem_Ge_iff_fixes_algebraic _ _).2 fun x o => (f1_cst (k := k) x o).elim fun c t => t ▸ fx e c) fun s m => by
    obtain ⟨t, ht⟩ := re_up (L := k) _ s fun x => (mem_Ge_iff_fixes_algebraic _ _).1 m _ (f1_int x).isAlgebraic
    obtain ⟨e, rfl⟩ := ho t
    exact ⟨_, ⟨e, rfl⟩, AlgEquiv.ext fun z => (r3 _ _).trans (ht z)⟩
  have ie : ∀ d ∈ δ.range, S.IsInertiaAtClosedPoint A d.2 → ∃ q, J q = d.1 := by
    rintro _ ⟨e, rfl⟩ ⟨m, hm, h⟩
    obtain ⟨m', m1, m2⟩ := exists_maximal_sub_mem_of_ne_top (fun z => (mem_integralClosure_adjoin_iff (K := K) (k := k) (A : Set Ω) z).2) _ m hm.ne_top h
    obtain ⟨x, u, w⟩ := hu m' m1 (π e) fun y z t => m2 y z (t.trans (r3 _ _).symm)
    obtain ⟨q, t⟩ := hk.le (show π (e * x⁻¹) = 1 by simp [u])
    obtain ⟨q, rfl⟩ := φ.surjective q
    exact ⟨q, li (by rw [LJ, ← kj, t, map_mul, map_inv, show κ x = 1 from MulEquiv.ext fun y => φ.injective (ij (by rw [hκ, w]; simp)), inv_one, mul_one]; exact (ha e).symm)⟩
  exact g1_c lg wr pt td tor li LJ cJ cη hη iJ hU δ cΔ (fun q => ⟨_, dj q⟩) N c0 (fun _ => .rfl) o1 ge ie (by rw [MonoidHom.map_range]; exact congrArg _ (MonoidHom.ext fun e => (ha e).symm))
end ProPGrothendieck.SO.A.U
