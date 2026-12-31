import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.HullUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.RationalPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.Transvections

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Finset Function ProPGrothendieck.IR ProPGrothendieck.SurfaceGroupOuterActions.A AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
theorem deckMapsPreserveForm_holds : DeckMapsPreserveForm := by
  intro p hp Y U g x oU sf u k hk l hl m hm
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p (isProPSurfaceGroup_surfaceSystem_top Y.sf)
  obtain ⟨v, nv, ev⟩ := form_eq_unit_mul_index (fun N o _ => Y.pro ⟨N, o⟩) (isProPSurfaceGroup_surfaceSystem_top Y.sf) hl0 hm0 h1 oU (SurfaceActionWeightCriterion.surfSys_of_sf sf)
  let K : U →* U := .mk' k fun a b => Subtype.ext (by simp [hk])
  obtain ⟨z, z1, z2⟩ := symplecticForm_family_eq_mul oU sf (K ∘ x) (surface_relation_map_eq_one₂ _ sf.2.1)
  have e := z1 _ _ (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)
  rw [show SecondMomentModules.om p ((K ∘ x) ∘ .inl) ((K ∘ x) ∘ .inr) l0 m0 = SecondMomentModules.om p (x ∘ .inl) (x ∘ .inr) l0 m0 by simp [SecondMomentModules.om, K, hk, additive_on_subgroup_conj_eq hl0.2, additive_on_subgroup_conj_eq hm0.2], ev] at e
  obtain rfl : z = 1 := (mul_eq_right₀ (mul_ne_zero (norm_ne_zero_iff.1 (by simp [nv])) (Nat.cast_ne_zero.2 ((Y.pro ⟨U, oU⟩).choose_spec.trans_ne (pow_ne_zero _ hp.1.ne_zero))))).1 e.symm
  have t : ∀ l ∈ ContinuousTwistedCocycles (1 : U →* ℂ_[p]), isContinuousAdditiveOn₂ U fun y => if h : y ∈ U then l ⟨y, h⟩ else 0 := fun l o => ⟨continuousOn_iff_continuous_domRestrict.2 ((mem_continuousTwistedCocycles_iff₂.1 o).1.congr fun y => by simp),
    fun a r b s => by simpa [r, s, mul_mem r s] using (mem_continuousTwistedCocycles_iff₂.1 o).2 ⟨a, r⟩ ⟨b, s⟩⟩
  simpa [K, Function.comp_def] using z2 _ _ (t l hl) (t m hm)
theorem sh_holds : FormPartsFromBelow := by
  intro p hp V _ _ _ _ N _ oN cN
  have := N.quotient_finite_of_isOpen oN
  have := Fintype.ofFinite (V ⧸ N)
  have := QuotientGroup.discreteTopology oN
  let _ : CommGroup (V ⧸ N) := {mul_comm := fun a b => a.inductionOn₂' b fun a b => QuotientGroup.eq_iff_div_mem.2 (cN (by simpa [div_eq_mul_inv, commutatorElement_def, mul_assoc] using Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)))}
  obtain ⟨S, s1, -, s2⟩ := VirtuallySolubleAction.exists_character_sum_eq_index (p := p) (⊥ : Subgroup (V ⧸ N)) Subgroup.index_ne_zero_of_finite 1
  have e : {ψ : V →* ℂ_[p] | N ≤ ψ.ker} = (fun φ : V ⧸ N →* ℂ_[p] => φ.comp (QuotientGroup.mk' N)) '' S := Set.ext fun ψ => ⟨fun o => ⟨QuotientGroup.lift N ψ o, (s1 _).2 bot_le, rfl⟩, by
    rintro ⟨φ, -, rfl⟩ y o; exact (congrArg φ ((QuotientGroup.eq_one_iff y).2 o)).trans φ.map_one⟩
  refine ⟨e ▸ S.finite_toSet.image _, fun l hl => ?_⟩
  obtain ⟨cl, al⟩ := mem_continuousTwistedCocycles_iff₂.1 hl
  have m : ∀ (q : V ⧸ N) (u : V), q.out * u * (q * u).out⁻¹ ∈ N := fun q u => (QuotientGroup.eq_one_iff _).1 (by simp)
  have i0 : (N.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have k : ∀ (q : V ⧸ N) (y : N), (⟨_, m q y⟩ : N) = MulAut.conjNormal q.out y := fun q y => Subtype.ext (by simp [(QuotientGroup.eq_one_iff _).2 y.2])
  refine ⟨fun ψ u => (N.index : ℂ_[p])⁻¹ * ∑ q : V ⧸ N, ψ q.out⁻¹ * l ⟨_, m q u⟩, fun ψ o => ⟨mem_continuousTwistedCocycles_iff₂.2 ⟨continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_const.mul (cl.comp (((continuous_const.mul continuous_id).mul
    ((continuous_of_discreteTopology (f := fun r : V ⧸ N => (q * r).out⁻¹)).comp QuotientGroup.continuous_mk)).subtype_mk _))), fun a b => ?_⟩, fun y => by simp only [mul_inv_cancel_left₀ i0, k, finsum_eq_sum_of_fintype]⟩, fun y => ?_⟩
  · rw [mul_left_comm, ← mul_add, ← Equiv.sum_comp (Equiv.mulRight (a : V ⧸ N)) fun q => ψ q.out⁻¹ * l ⟨_, m q b⟩, mul_sum _ _ (ψ a), ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun q _ => ?_)
    rw [← mul_assoc (ψ a), ← map_mul ψ, show a * (Equiv.mulRight (a : V ⧸ N) q).out⁻¹ = q.out⁻¹ * (q.out * a * (q * a).out⁻¹) by simp [mul_assoc], map_mul ψ, o (m q a), mul_one, ← mul_add]
    exact congrArg _ ((congrArg l (Subtype.ext (by simp [mul_assoc]))).trans ((al ⟨_, m q a⟩ ⟨_, m (q * a) b⟩).trans (by rw [MonoidHom.one_apply, one_mul]; rfl)))
  rw [e, finsum_mem_image fun a _ b _ => (MonoidHom.cancel_right (QuotientGroup.mk'_surjective N)).1, finsum_mem_coe_finset, ← mul_sum, sum_comm, eq_inv_mul_iff_mul_eq₀ i0, sum_eq_single 1 (fun q _ n => by simp [← sum_mul, s2, n, -map_inv]) (by simp)]
  have := twistedCocycle_conj₂ hl ⟨_, (QuotientGroup.eq_one_iff _).1 (1 : V ⧸ N).out_eq⟩ y
  simp only [← sum_mul, k, MonoidHom.comp_apply, s2]
  rw [MonoidHom.one_apply, MonoidHom.one_apply, sub_self, mul_zero, add_zero, one_mul] at this
  rw [show l (MulAut.conjNormal (1 : V ⧸ N).out y) = l y from this]; simp [N.index_eq_card]
set_option maxHeartbeats 400000 in
theorem discFormAuxiliaryStatement_of (ta : TA) (iv : DeckMapsPreserveForm) (sh : FormPartsFromBelow) : DiscFormAuxiliaryStatement := by
  intro p hp Y U g x oU sf e S c ⟨ce, _⟩
  refine ⟨0, fun n O g' h x' τ ⟨le, hO, cτ, sτ, kτ⟩ sf' l tl ol => ?_⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  let N := O.subgroupOf U
  replace hO : ∀ y, y ∈ N ↔ _ := hO
  have : N.Normal := ⟨fun y o u => (hO _).2 (by simpa using (hO y).1 o)⟩
  have oN : IsOpen (N : Set U) := by
    rw [show (N : Set U) = ⋂ k, {y | ‖(e y).toAdd k‖ < (p : ℝ) ^ (-n + 1 : ℤ)} from Set.ext fun y => (hO y).trans (by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← PadicInt.norm_le_pow_iff_norm_lt_pow_add_one, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton])]
    exact isOpen_iInter_of_finite fun k => isOpen_lt ((continuous_apply k).comp (continuous_toAdd.comp ce)).norm continuous_const
  have oO : IsOpen (O : Set Y.Q) := Subgroup.map_subgroupOf_eq_of_le le ▸ oU.isOpenMap_subtype_val _ oN
  obtain ⟨fin, sh⟩ := sh p U N oN (Subgroup.commutator_le.2 fun a _ b _ => (hO _).2 (by simp [commutatorElement_def]))
  let ι := Subgroup.inclusion le
  have := N.quotient_finite_of_isOpen oN
  have := Fintype.ofFinite (U ⧸ N)
  have i0 : (N.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have cj : ∀ {ψ : U →* ℂ_[p]} {d}, N ≤ ψ.ker → d ∈ ContinuousTwistedCocycles ψ → ∀ u, ∀ y ∈ N, d (u * y * u⁻¹) = ψ u * d y := fun o m u y r => by simp [twistedCocycle_conj₂ m, show _ = _ from o r]
  have rs : ∀ {ψ : U →* ℂ_[p]} {d}, N ≤ ψ.ker → d ∈ ContinuousTwistedCocycles ψ → d ∘ ι ∈ ContinuousTwistedCocycles (1 : O →* ℂ_[p]) := fun o m => mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp (continuous_inclusion le), fun a b => by simp [(mem_continuousTwistedCocycles_iff₂.1 m).2, show _ = _ from o (x := ι a) a.2]⟩
  replace sh : ∀ l ∈ ContinuousTwistedCocycles (1 : O →* ℂ_[p]), ∃ d : (U →* ℂ_[p]) → U → ℂ_[p], (∀ ψ : U →* ℂ_[p], N ≤ ψ.ker → d ψ ∈ ContinuousTwistedCocycles ψ ∧ (IsTangentFormToDisc τ l → IsTangentFormToDisc τ (d ψ ∘ ι))) ∧ l ∘ x' = ∑ ψ ∈ fin.toFinset, d ψ ∘ ι ∘ x' := fun l o =>
    (sh (fun y => l ⟨y, y.2⟩) (mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 o).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun a b => (mem_continuousTwistedCocycles_iff₂.1 o).2 ⟨a, a.2⟩ ⟨b, b.2⟩⟩)).imp fun d r => ⟨fun ψ s => ⟨(r.1 ψ s).1, fun t => ⟨rs s (r.1 ψ s).1, fun y z =>
      (mul_eq_zero.1 (((r.1 ψ s).2 ⟨ι y, y.2⟩).trans (finsum_eq_zero_of_forall_eq_zero fun q => mul_eq_zero_of_right _ (t.2 _ ((kτ _ (q.out * ι y * q.out⁻¹) rfl).2 fun φ a b d w => by
        rw [cj a w _ _ y.2, (kτ y _ rfl).1 z φ a b d w, mul_zero]))))).resolve_left i0⟩⟩, funext fun i => (r.2 ⟨ι (x' i), (x' i).2⟩).trans (by rw [finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_apply]; rfl)⟩
  have bad : ∀ {ψ : U →* ℂ_[p]} {d}, N ≤ ψ.ker → d ∈ ContinuousTwistedCocycles ψ → IsTangentFormToDisc τ (d ∘ ι) → ¬ Gd S c ψ → ∀ y, d (ι y) = 0 := fun {ψ d} o m t b y => by
    let Λ : AddSubgroup ((U →* ℂ_[p]) → ℂ_[p]) := ⟨⟨⟨{a | ∃ z, ∀ φ : U →* ℂ_[p], N ≤ φ.ker → ∀ d ∈ ContinuousTwistedCocycles φ, d (ι z) = a φ * d (ι y)}, fun ⟨z, a⟩ ⟨w, b⟩ => ⟨z * w, fun φ o d m => by
      simpa [a φ o d m, b φ o d m, add_mul, -map_mul] using (mem_continuousTwistedCocycles_iff₂.1 (rs o m)).2 z w⟩⟩, 1, fun φ o d m => by simpa using (mem_continuousTwistedCocycles_iff₂.1 m).2 1 1⟩, fun ⟨z, a⟩ => ⟨z⁻¹, fun φ o d m => by
      simpa [a φ o d m, show d 1 = 0 by simpa using (mem_continuousTwistedCocycles_iff₂.1 m).2 1 1, eq_neg_iff_add_eq_zero, -map_inv] using ((mem_continuousTwistedCocycles_iff₂.1 (rs o m)).2 z⁻¹ z).symm⟩⟩
    have v : ∀ u, (· u) ∈ Λ := fun u => ⟨⟨_, ‹N.Normal›.conj_mem (ι y) y.2 u⟩, fun φ o d m => cj o m u _ y.2⟩
    suffices ∃ a ∈ Λ, a ψ ≠ 0 ∧ ∀ φ : U →* ℂ_[p], N ≤ φ.ker → Gd S c φ → a φ = 0 by
      obtain ⟨a, ⟨z, a1⟩, a2, a3⟩ := this
      exact (mul_eq_zero.1 ((a1 ψ o d m).symm.trans (t.2 z ((kτ z (ι z) rfl).2 fun φ r s d w => by rw [a1 φ r d w, a3 φ r s, zero_mul])))).resolve_left a2
    by_cases o : ψ = 1
    · refine ⟨_, sum_mem fun (q : U ⧸ N) (_ : q ∈ univ) => v q.out, by simp [o], fun φ r s => (Finset.sum_apply ..).trans (.trans (sum_congr rfl fun q _ => ?_) (sum_hom_units_eq_zero (QuotientGroup.lift N φ r) fun t => s.1 (MonoidHom.ext fun y => DFunLike.congr_fun t (y : U ⧸ N))))⟩
      exact congrArg (QuotientGroup.lift N φ r) q.out_eq
    obtain ⟨a, a1, a2, a3⟩ : ∃ a ∈ S, ψ a ^ p ^ c = 1 ∧ ψ a ≠ 1 := by simpa [Gd, o] using b
    refine ⟨_, sum_mem fun i (_ : i ∈ range (p ^ n)) => sub_mem (v ((a ^ p ^ c) ^ i * a)) (v ((a ^ p ^ c) ^ i)), by simp [a2, sub_eq_zero, a3, hp.1.ne_zero, -sum_sub_distrib], fun φ r s => ?_⟩
    simp only [Finset.sum_apply, Pi.sub_apply, map_mul, map_pow, ← mul_sub_one, ← sum_mul]
    refine mul_eq_zero.2 ((mul_eq_zero.1 ((geom_sum_mul _ _).trans ?_)).imp_right fun t => sub_eq_zero.2 (s.2 a a1 (sub_eq_zero.1 t)))
    rw [pow_right_comm, ← map_pow, r ((hO _).2 (by simp)), one_pow, sub_self]
  obtain ⟨B, hB⟩ : ∃ B : (_ → ℂ_[p]) →+ (Fin g' ⊕ Fin g' → ℂ_[p]) →+ ℂ_[p], ∀ a b, B a b = mu a b := ⟨.mk' (fun y => .mk' (mu y) fun a b => sz_mu_add_right a b y) fun a b => AddMonoidHom.ext (sz_mu_add_left a b), fun _ _ => rfl⟩
  obtain ⟨bj, -⟩ := (ta p Y O g' x' oO sf').2.2.1 1 continuous_const
  obtain ⟨d, d1, d2⟩ := sh l tl.1
  have z : ∀ w, B (l ∘ x') w = 0 := fun w => by
    obtain ⟨m, hm, rfl⟩ := bj.surjOn (a := w) (by simp [mu])
    obtain ⟨d', d3, d4⟩ := sh m hm
    rw [show (fun m => m ∘ x') m = _ from d4, map_sum]
    refine sum_eq_zero fun φ o => ?_
    rw [fin.mem_toFinset] at o
    by_cases b : Gd S c φ
    · exact (hB ..).trans (ol (d' φ ∘ ι) ⟨rs o (d3 φ o).1, fun y t => (kτ y (ι y) rfl).1 t φ o b _ (d3 φ o).1⟩)
    rw [d2, map_sum B, AddMonoidHom.finsetSum_apply]
    refine sum_eq_zero fun ψ r => ?_
    rw [fin.mem_toFinset] at r
    by_cases b' : Gd S c ψ
    · obtain ⟨u, t⟩ : ∃ u, ψ u * φ u ≠ 1 := by
        by_contra! t
        exact b ⟨fun q => b'.1 (MonoidHom.ext fun u => by simpa [q] using t u), fun a s q => by simpa [b'.2 a s (by simpa [mul_pow, q] using congrArg (· ^ p ^ c) (t a))] using t a⟩
      obtain ⟨k, hk⟩ : ∃ k : O → O, ∀ y, ι (k y) = u * ι y * u⁻¹ := ⟨fun y => ⟨_, ‹N.Normal›.conj_mem (ι y) y.2 u⟩, fun _ => rfl⟩
      have w : ∀ {ψ : U →* ℂ_[p]} {d}, N ≤ ψ.ker → d ∈ ContinuousTwistedCocycles ψ → (d ∘ ι) ∘ k ∘ x' = ψ u • (d ∘ ι) ∘ x' := fun {_ d} a b => funext fun i => (congrArg d (hk _)).trans (cj a b u _ (x' i).2)
      have := iv p Y O g' x' oO sf' u k (fun y => congrArg Subtype.val (hk y)) _ (rs r (d1 ψ r).1) _ (rs o (d3 φ o).1)
      rw [w r (d1 ψ r).1, w o (d3 φ o).1, sz_mu_smul_left, sz_mu_smul_right, ← mul_assoc] at this
      exact (hB ..).trans (by_contra fun q => t ((mul_eq_right₀ q).1 this))
    rw [show d ψ ∘ ι ∘ x' = 0 from funext fun i => bad r (d1 ψ r).1 ((d1 ψ r).2 tl) b' _, map_zero]; rfl
  refine bj.injOn tl.1 (zero_mem _) (funext fun i => ?_)
  have := z (Pi.single i.swap 1)
  cases i <;> simpa [hB, mu, Pi.single_apply] using this
end ProPGrothendieck.MonodromyTensorLemmas.P
