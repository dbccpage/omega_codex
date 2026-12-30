import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Divisors.Main

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C MvPowerSeries Module Submodule Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Classical
theorem g1_sat {A V I : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Fintype I] (x : I → V) (α : V → I → A) {W : Submodule A (V → A)} (h : ∀ c ∈ W, ∀ f, c f = ∑ i, α f i * c (x i)) (F : Set V) :
    ∃ a : A, a ≠ 0 ∧ ∀ c, (∃ r : A, r ≠ 0 ∧ r • c ∈ W ⊔ LinearMap.ker (LinearMap.funLeft A A (Subtype.val : F → V))) → a • c ∈ W ⊔ LinearMap.ker (LinearMap.funLeft A A (Subtype.val : F → V)) := by
  simp only [← comap_map_eq, mem_comap, map_smul]
  let N := (torsion A _).comap (W.map (LinearMap.funLeft A A (Subtype.val : F → V))).mkQ
  have mN : ∀ c, c ∈ N ↔ ∃ r : A, r ≠ 0 ∧ r • c ∈ W.map (LinearMap.funLeft A A (Subtype.val : F → V)) := fun c => ⟨fun ⟨r, b⟩ => ⟨r, nonZeroDivisors.ne_zero r.2, (Quotient.mk_eq_zero _).1 b⟩,
    fun ⟨r, a, b⟩ => ⟨⟨r, mem_nonZeroDivisors_of_ne_zero a⟩, (Quotient.mk_eq_zero _).2 b⟩⟩
  obtain ⟨T, t, e⟩ := (fg_span_iff_fg_span_finset_subset _).1 (IsNoetherian.noetherian (span A (Set.range fun f : F => α f)))
  choose j hj using fun i : T => t i.2
  have : Module.Finite A N := finite_of_comp_eq_zero_imp j fun s a b => funext fun f => by
    obtain ⟨r, r0, c, m, q⟩ := (mN s).1 a
    have w : ∀ f : F, α f ⬝ᵥ c ∘ x = r * s f := fun f => (h c m f).symm.trans (congrFun q f)
    exact (mul_eq_zero.1 ((w f).symm.trans ((span_le (p := LinearMap.ker ((dotProductBilin A A).flip (c ∘ x)))).2 (fun i o => (congrArg (· ⬝ᵥ _) (hj ⟨i, o⟩).symm).trans ((w _).trans (mul_eq_zero_of_right _ (congrFun b _))))
      (e.le (subset_span ⟨f, rfl⟩))))).resolve_left r0
  obtain ⟨T, hT⟩ := Module.Finite.iff_fg.1 this
  choose! a a0 a1 using fun s => (mN s).1
  refine ⟨∏ s ∈ T, a s, Finset.prod_ne_zero_iff.2 fun s m => a0 s (hT.le (subset_span m)), fun c o => (span_le (p := comap (LinearMap.lsmul _ _ (∏ s ∈ T, a s)) (W.map (LinearMap.funLeft A A (Subtype.val : F → V))))).2 (fun s m => ?_) (hT.ge ((mN _).2 o))⟩
  obtain ⟨t, q⟩ := Finset.dvd_prod_of_mem a m
  rw [q, mul_comm]
  exact mem_comap.2 (by rw [LinearMap.lsmul_apply, mul_smul]; exact smul_mem _ _ (a1 s (hT.le (subset_span m))))
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U F : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ χ' : U →* SurfacePowerSeriesRing p h} {y : U}
variable (u : IsUniversalSurfaceCharacter x χ)
include u
theorem g1_t {I} (pa : IsIntersectionPairingFamily I) (k : ∀ s, χ' s * χ s = 1) {a : U} (a1 : χ a = 1) (n : χ y ≠ 1) {D : U → (U → SurfacePowerSeriesRing p h) →ₗ[SurfacePowerSeriesRing p h] SurfacePowerSeriesRing p h}
    (D1 : ∀ W ≤ U, IsOpen (W : Set Y.Q) → a.1 ∈ W → ∀ g : U, g.1 ∈ W → D g (fun s => if s.1 ∈ W then 1 else 0) = C (I W a g)) (D2 : ∀ g r (J : Ideal (SurfacePowerSeriesRing p h)), IsClosed (J : Set (SurfacePowerSeriesRing p h)) → (∀ s, r s ∈ J) → D g r ∈ J)
    (D4 : ∀ r, Continuous r → (∀ s, r (s * a) = r s) → ∀ g g', D (g * g') r = D g r + D g' (r ∘ (g * ·))) (z : ∀ s, (χ y - 1) * D s χ = (χ s - 1) * D y χ) {v} (m : v ∈ ContinuousTwistedCocycles χ') : v a = 0 := by
  have ub := ub_of_uv (proP_surfaceGroup Y) u
  have := ub.1
  refine (mul_eq_zero.1 (MvPowerSeries.ext fun j => zC_injective (.trans (by simp) ((seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => (χ y - 1) * v a) 1 ?_ j).trans (by simp))))).resolve_left (sub_ne_zero.2 n)
  rintro ev c ⟨N, t⟩
  rw [Fintype.sum_unique, Pi.one_apply, one_mul, map_mul, mul_eq_zero, or_iff_not_imp_left]
  intro n
  obtain ⟨ψ, e⟩ : ∃ ψ : Pt p U, ∀ s, ψ s = ev (χ s) := ⟨ev.toMonoidHom.comp χ, fun _ => rfl⟩
  have cψ : Continuous ψ := (c.comp u.2.2.1).congr fun s => (e s).symm
  have lc := mem_finiteOrderCharacters_of_pow_eq_one cψ (pow_pos (Fact.out : p.Prime).pos N) (mem_closed_subgroup_of_generators_mem₄ ub ((powMonoidHom (p ^ N)).comp ψ).ker (isClosed_eq (cψ.pow _) continuous_const) fun i => show ψ _ ^ _ = 1 by simpa [e, u.2.2.2] using t i)
  have oo : IsOpen (ψ.ker : Set U) := lc.isOpen_fiber 1
  have := @Fintype.ofFinite _ (ψ.ker.quotient_finite_of_isOpen oo)
  have := QuotientGroup.discreteTopology oo
  obtain ⟨O, mO, le, o⟩ : ∃ O : Subgroup Y.Q, (∀ s : U, s.1 ∈ O ↔ s ∈ ψ.ker) ∧ O ≤ U ∧ IsOpen (O : Set Y.Q) := ⟨_, fun _ => Subgroup.mem_map_iff_mem Subtype.val_injective, Subgroup.map_subtype_le _, u.1.isOpenMap_subtype_val _ oo⟩
  have aO : a ∈ ψ.ker := (e a).trans (by rw [a1, map_one])
  have ke : ∀ q : U, IsOpenInvariant (conj q.1) O := fun q => ⟨o, fun s => ⟨fun w => by simpa [mul_assoc] using (mO _).2 (ψ.normal_ker.conj_mem' ⟨_, le w⟩ ((mO _).1 w) q), fun w => (mO _).2 (ψ.normal_ker.conj_mem ⟨s, le w⟩ ((mO _).1 w) q)⟩⟩
  have s1 : ∀ s ∈ O, ∑ q : U ⧸ ψ.ker, ψ q.out * zC p (I O s (q.out * a * q.out⁻¹)) = 0 := fun s w => by
    lift s to U using le w
    let r := fun (q : U ⧸ ψ.ker) (t : U) => if (t : U ⧸ ψ.ker) = q then (1 : SurfacePowerSeriesRing p h) else 0
    have s0 := (QuotientGroup.eq_one_iff s).2 ((mO s).1 w)
    have r1 : ∀ q, D s (r q) = -C (I O s (q.out * a * q.out⁻¹)) := fun q => by
      have f := D4 (r q) ((continuous_of_discreteTopology (f := fun t => if t = q then (1 : SurfacePowerSeriesRing p h) else 0)).comp QuotientGroup.continuous_mk) fun t => by simp [r, (QuotientGroup.eq_one_iff a).2 aO]
      have := (f s q.out).symm.trans ((congrArg (D · _) (by group)).trans (f q.out (q.out⁻¹ * s * q.out)))
      rw [show r q ∘ (s * ·) = r q from funext fun t => by simp [r, s0], show r q ∘ (q.out * ·) = fun t => if t.1 ∈ O then 1 else 0 from funext fun t => by simp [r, mO, -MonoidHom.mem_ker], add_comm, add_right_inj,
        D1 O le o ((mO a).2 aO) _ ((mO _).2 (ψ.normal_ker.conj_mem' _ ((mO s).1 w) _))] at this
      rw [this, ← map_neg, ← (pa O o).2.1]
      simpa [mul_assoc] using ((pa O o).2.2.1 _ 1 (hasMultiplier_conj_one q.out.1) (ke _) a (q.out⁻¹ * s * q.out)).symm
    have := D2 s (χ - ∑ q, χ q.out • r q) (RingHom.ker ev) (isClosed_eq c continuous_const) fun t => by
      obtain ⟨b, f⟩ := QuotientGroup.mk_out_eq_mul ψ.ker t
      simp [r, Finset.sum_apply, ← e, f, show ψ b = 1 from b.2]
    have z0 := congrArg ev (z s)
    rw [map_mul, map_mul, map_sub ev (χ s), ← e, (mO s).1 w, map_one, sub_self, zero_mul] at z0
    simpa [(mul_eq_zero.1 z0).resolve_left n, r1, continuous_ringHom_apply_C c, ← e] using this
  have k1 : ∀ s, ψ s * ev (χ' s) = 1 := fun s => by rw [e, ← map_mul, mul_comm, k, map_one]
  obtain ⟨v1, v2⟩ := mem_Zc_iff_continuous_cocycle.1 m
  obtain ⟨l, l1, l2⟩ := IR.exists_extension_of_continuous_additive₂ o (f := fun s => ev (v (Subgroup.inclusion le s))) (c.comp (v1.comp (continuous_inclusion le))) fun s t => by
    rw [map_mul, v2, map_add, map_mul, ← one_mul (ev (χ' _)), ← show ψ _ = 1 from (mO (Subgroup.inclusion le s)).1 s.2, k1, one_mul]
  obtain ⟨g, w, L, -, b⟩ := exists_surface_generators_dual_basis Y o
  have : ∑ q : U ⧸ ψ.ker, ψ q.out * l (q.out * a * q.out⁻¹) = 0 := by
    simp only [b.2 l l1 (_ * _), Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => let ⟨s, t, f⟩ := ((pa O o).1 _).1 (b.1 i).1; by rw [← Finset.sum_mul, ← f, s1 s t, zero_mul]
  rw [Finset.sum_congr rfl (g := fun _ => ev (v a)) fun q _ => by
    rw [show l _ = ev (v (q.out * a * q.out⁻¹)) from l2 ⟨↑q.out * ↑a * ↑q.out⁻¹, ((ke q.out).2 _).2 ((mO a).2 aO)⟩, twisted_cocycle_conj v2 q.out a, ← mul_one (χ' a), ← a1, k, a1, sub_self, zero_mul, sub_zero, map_mul, ← mul_assoc, k1, one_mul]] at this
  simpa using this
theorem g1_m {ψ ψ' : Pt p U} {ev : SurfacePowerSeriesRing p h →+* ℂ_[p]} (cv : Continuous ev) (iv : Function.Injective ev) (v3 : ∀ r, ψ r = ev (χ r)) (v4 : ∀ r, ψ' r = ev (χ' r)) (k : χ' * χ = 1) (nd : pq ψ (ContinuousTwistedCocycles ψ') = TwistedCoboundaries ψ) (z2 : ContinuousTwistedCocycles ψ' ≤ vs ev (ContinuousTwistedCocycles χ'))
    {W} (wZ : W ≤ ContinuousTwistedCocycles χ) (b0 : ⇑χ - 1 ∈ W) (m : y.1 ∈ F) (n : χ y ≠ 1) (H : ∀ t : U, t.1 ∈ F → χ t = 1 → ∃ c₀ ∈ W, (∀ c ∈ ContinuousTwistedCocycles χ', c t = 0 → ∃ b : U → SurfacePowerSeriesRing p h, Continuous b ∧ ∀ r j, b (r * j) = b r + b j + c r * χ r * c₀ j) ∧
      ((∀ s, (χ y - 1) * c₀ s = (χ s - 1) * c₀ y) → ∀ v ∈ ContinuousTwistedCocycles χ', v t = 0)) : pq ψ (Kf F U ψ') ≤ vs ev W := by
  have k' : ∀ s, χ' s * χ s = 1 := DFunLike.congr_fun k
  have k1 : ∀ s, ψ' s * ψ s = 1 := fun s => by rw [v3, v4, ← map_mul, k', map_one]
  have k2 : ψ' * ψ = 1 := MonoidHom.ext k1
  have v1 : ψ = ev.toMonoidHom.comp χ := MonoidHom.ext v3
  have y1 : ∀ c ∈ ContinuousTwistedCocycles χ, ev ∘ c ∈ ContinuousTwistedCocycles ψ := fun c b => mem_Zc_iff_continuous_cocycle.2 ⟨cv.comp (mem_Zc_iff_continuous_cocycle.1 b).1, by simp [(mem_Zc_iff_continuous_cocycle.1 b).2, v3]⟩
  have y2 : ∀ c ∈ ContinuousTwistedCocycles χ', ev ∘ c ∈ ContinuousTwistedCocycles ψ' := fun c b => mem_Zc_iff_continuous_cocycle.2 ⟨cv.comp (mem_Zc_iff_continuous_cocycle.1 b).1, by simp [(mem_Zc_iff_continuous_cocycle.1 b).2, v4]⟩
  obtain ⟨β, pr⟩ : ∃ β : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ r ∈ ContinuousTwistedCocycles ψ', ∀ c ∈ ContinuousTwistedCocycles ψ, (∃ b, VirtuallySolubleAction.IsCupProductPrimitive₂ ψ' ψ r c b) ↔ β r c = 0 := by
    obtain ⟨κ, w⟩ := pairing_integral_series_eq_zero_iff u k
    refine ⟨matrixBilinForm (fun i j => ev (κ i j)) x, fun r a c b => ?_⟩
    have t := w ev cv _ _ v1 (MonoidHom.ext v4) r a c b (matrixBilinForm (fun i j => ev (κ i j)) x r c) (by simp [matrixBilinForm])
    exact ⟨fun ⟨b, q⟩ => t.2 b q, fun q => (t.1 q).imp fun _ => And.left⟩
  have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ) := finite_of_comp_eq_zero_imp x fun c a b => funext fun r => let ⟨α, w, _⟩ := exists_foxVector Y.odd (proP_surfaceGroup Y) u r; (w _ ev cv c ((congrArg ContinuousTwistedCocycles v1).le a)).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun b i))
  have dd : pq ψ (pq ψ' (vs ev W)) = vs ev W := by
    obtain rfl := eq_invCharacter_of_mul_eq_one k2
    exact pq_pq_eq_self pr nd (span_le.2 (by rintro _ rfl; exact Set.mem_of_eq_of_mem (funext fun _ => by simp [v3]) (comp_mem_valueSpan ev b0))) (span_le.2 (by rintro _ ⟨c, w, rfl⟩; exact y1 c (wZ w)))
  have sp : ∀ f : (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], (∀ c ∈ ContinuousTwistedCocycles χ', f (ev ∘ c) = 0) → ∀ r ∈ ContinuousTwistedCocycles ψ', f r = 0 := fun f w r a => (span_le (p := LinearMap.ker f)).2 (by rintro _ ⟨c, b, rfl⟩; exact w c b) (z2 a)
  refine fun c w => dd.le ((mem_pq_iff k2).2 ⟨((mem_pq_iff k2).1 w).1, fun r b => ((mem_pq_iff k2).1 w).2 r ?_⟩)
  obtain ⟨b1, b2⟩ := (mem_pq_iff ((mul_comm _ _).trans k2)).1 b
  have : ∀ t : U, t.1 ∈ F → χ t = 1 → r t = 0 := fun t i q => by_contra fun r0 => by
    obtain ⟨c₀, c0, c2, c3⟩ := H t i q
    have c1 := y1 _ (wZ c0)
    have f0 := fun r a => pr r a _ c1
    have f1 := (f0 r b1).1 ((b2 _ (comp_mem_valueSpan ev c0)).elim fun _ w => ⟨_, pr_swap₂ c1 b1 w⟩)
    have f2 := sp (β.flip (ev ∘ c₀)) fun c w => by
      have := sp (ev (c t) • β.flip (ev ∘ c₀) - β (ev ∘ c) (ev ∘ c₀) • .proj t) (fun c' w' => by
        have i := sub_mem (smul_mem _ (c t) w') (smul_mem _ (c' t) w)
        obtain ⟨b, b3, b4⟩ := c2 _ i (by simp [mul_comm])
        have := (f0 _ (y2 _ i)).1 ⟨ev ∘ b, cv.comp b3, fun r j => by rw [k1, v3]; simp only [Function.comp_apply, b4, map_add, map_mul, one_mul]⟩
        rw [show ev ∘ (c t • c' - c' t • c) = ev (c t) • ev ∘ c' - ev (c' t) • ev ∘ c from funext fun _ => by simp] at this
        simpa [mul_comm] using this) r b1
      simpa [f1, r0] using this
    obtain ⟨j, f⟩ := mem_span_singleton.1 (nd.le ((mem_pq_iff k2).2 ⟨c1, fun r' a => (f0 r' a).2 (f2 r' a)⟩))
    exact r0 (sp (.proj t) (fun c w => (congrArg ev (c3 (fun r => iv (by
      simp only [map_mul, map_sub, map_one, ← v3, show ∀ r, ev (c₀ r) = j * (ψ r - 1) from fun r => (congrFun f r).symm]; ring)) c w)).trans (map_zero _)) r b1)
  refine (g2_kf m fun z => n (iv (by rw [← v3, map_one, ← k1 y, z, one_mul]))).ge ⟨b1, g2_t.2 fun f i => ?_⟩
  have q : χ (y * f * (f * y)⁻¹) = 1 := by rw [map_mul, map_mul, mul_comm (χ y), ← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have t := (mem_Zc_iff_continuous_cocycle.1 b1).2 (y * f * (f * y)⁻¹) (f * y)
  rw [inv_mul_cancel_right, this _ (mul_mem (mul_mem m i) (inv_mem (mul_mem i m))) q, v4 (_ * _), ← mul_one (χ' _), ← q, k', map_one, (mem_Zc_iff_continuous_cocycle.1 b1).2, (mem_Zc_iff_continuous_cocycle.1 b1).2] at t
  linear_combination t
end ProPGrothendieck.SO.U
