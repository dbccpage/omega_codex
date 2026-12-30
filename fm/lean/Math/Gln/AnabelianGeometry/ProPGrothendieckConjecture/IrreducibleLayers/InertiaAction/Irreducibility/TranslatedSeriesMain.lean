import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.TranslatedSeries

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Module MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.IR.J2 ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceGroupOuterActions.C in
theorem s1_of (uv : LogKillsPowerClasses.UV) (fx : LogKillsPowerClasses.FX) (jm : LogKillsPowerClasses.FreeFoxMatrixStatement) (kb : LogKillsPowerClasses.FreeFoxMatrixProducts) (ta : LogKillsPowerClasses.TA) (fk : LogKillsPowerClasses.LayerFreeFaithfulOnHomology) (r1 : LogKillsPowerClasses.R1) (ni : LogKillsPowerClasses.FreeTranslateGramDetStatement) : LogKillsPowerClasses.S1 := by
  intro p _ g n Y D O p2 g2 gm sb n0 ir
  classical
  obtain ⟨g₀, a, fe⟩ := (fk p g n Y D O p2 g2 gm sb).1 n0
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.F := fun N o _ => Y.M.S.pro ⟨N, o⟩
  obtain ⟨G, eG⟩ : ∃ G, G = D.map (KernelConj Y.M) := ⟨_, rfl⟩
  have kG : kernelConjSet Y D = cs G := by rw [eG, cs, Subgroup.coe_map, Set.image_image]
  have inn : MulAut.conj.range ≤ G := by
    rintro _ ⟨q, rfl⟩
    exact eG ▸ ⟨_, gm.2.2.1 q, kernelConj_j_eq_conj _ q⟩
  have hG : ∀ k ∈ G, Continuous k := by
    rw [eG]
    rintro _ ⟨e, -, rfl⟩
    exact continuous_kernelConj_apply _ continuous_const continuous_id
  have st : IsOpenAndStable (cs G) O := ⟨sb.1, by rw [← kG]; rintro _ ⟨e, -, rfl⟩; exact sb.2 e⟩
  rw [kG] at ir ⊢
  obtain ⟨h, x, χ, u⟩ := uv p _ g₀ a G p2 pp fe inn hG O sb.1
  obtain ⟨f1, -, f3, f4⟩ := fx p _ g₀ a G p2 pp fe inn hG O h x χ st u
  obtain ⟨h2, k1, -⟩ := kb p _ g₀ a G p2 pp fe inn hG O h x χ st u
  replace jm := jm p _ g₀ a G p2 pp fe inn hG O h x χ st u
  have mo : ∀ {A B : Subgroup (MulAut Y.F)}, A ≤ B → HomologyTrivialStabilizer₂ p (cs A) O ⊆ HomologyTrivialStabilizer₂ p (cs B) O := fun l k ⟨⟨c, m, e⟩, r⟩ => ⟨⟨c, Set.image_mono l m, e⟩, r⟩
  have eM : ∀ H : Subgroup (MulAut Y.F), ∃ M ≤ H, ∀ k, k ∈ M ↔ k ∈ H ∧ ∀ l : Y.F → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l := fun H => ⟨H ⊓
    { carrier := {k | ∀ l : Y.F → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l}
      one_mem' := fun _ _ => rfl
      mul_mem' := fun {a b} s t l o => funext fun y => (congrFun (s l o) (b y)).trans (congrFun (t l o) y)
      inv_mem' := fun {a} s l o => funext fun y => (congrFun (s l o) (a⁻¹ y)).symm.trans (congrArg l (a.apply_symm_apply y)) }, inf_le_left, fun _ => Iff.rfl⟩
  have x0 : ∀ j, (X j : FreePowerSeriesRing p h) ≠ 0 := fun j z => by simpa using congrArg (coeff (R := ℤ_[p]) (Finsupp.single j 1)) z
  have pk : ∀ (e : FreePowerSeriesRing p h →+* ℂ_[p]) ψ, Continuous e → ψ = e.toMonoidHom.comp χ → e (X 0) ≠ 0 → (Module.Finite ℂ_[p] (TwistedFirstCohomology ψ) ∧ finrank ℂ_[p] (TwistedFirstCohomology ψ) = h) ∧ ∀ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, (∃ A, IsActionOnCohomology ψ k A) ∧
      ∀ J t δ A, IsFreeFoxMatrix x χ k J t δ → IsActionOnCohomology ψ k A → LinearMap.trace _ _ A = e t := fun e ψ c o w => by
    refine ⟨?_, fun k m => ⟨?_, fun J t δ A j s => ?_⟩⟩
    · obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm id gi_id
      obtain ⟨β⟩ := (r J t δ j _ e ψ c o ⟨0, w.isUnit⟩).1
      exact ⟨.of_basis β, by rw [finrank_eq_card_basis β, Fintype.card_fin]⟩
    · obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm k m
      exact (r J t δ j _ e ψ c o ⟨0, w.isUnit⟩).2.imp fun _ s => s.1
    · obtain ⟨B, o', s', -⟩ := ((jm k m).2 J t δ j _ e ψ c o ⟨0, w.isUnit⟩).2
      rwa [gi_uniq s o']
  refine ⟨fun E _ _ _ _ κ e τ Z cτ cκ eκ hZ => ?_, fun nt m U τ I _ ψ c r M cτ eM' inj hψ c0 => ?_⟩
  · obtain rfl : G = κ.range := SetLike.coe_injective ((Set.image_injective.2 DFunLike.coe_injective) eκ)
    obtain ⟨M, le, hM⟩ := eM (τ.ker.map κ)
    obtain ⟨⟨k, t, q1, q2, q3⟩, -⟩ := r1 p _ g₀ a _ p2 pp fe inn hG E κ e τ M O O h x χ cτ cκ rfl st st le_rfl u hM ir
    have lG := mo (τ.ker.map_le_range κ)
    have iw : ∀ ev : FreePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ev (X 0 * t.det) ≠ 0 → IsIrreducibleAlongCharacter p (cs (τ.ker.map κ)) O (ev.toMonoidHom.comp χ) := fun ev c w => by
      rw [map_mul, mul_ne_zero_iff] at w
      obtain ⟨⟨_, d⟩, on⟩ := pk ev _ c rfl w.1
      refine ⟨d.symm ▸ h2, (gi_sub (twistedCoboundaries_le_cocycles (c.comp u.2.2.1)) fun k m => (on k (lG m)).1).2 ?_⟩
      choose A o using fun i => (on _ (lG (mo le (q1 i)))).1
      refine irreducible_of_span_end_eq_top ((span_top_iff_trace_gram_det_ne_zero d).2 ⟨A, fun i => ⟨_, mo le (q1 i), o i⟩, fun z => w.2 ?_⟩)
      rw [← z, RingHom.map_det]
      congr 1
      ext i j
      obtain ⟨J, δ, s⟩ := q2 i j
      exact ((on _ (lG (mo le (gi_comp (q1 i) (q1 j))))).2 J _ δ _ s (gi_mul (o i) (o j))).symm
    have cc : ∀ y, constantCoeff (χ y) = 1 := fun y => by
      obtain ⟨α, -, w⟩ := f1 y
      simp [sub_eq_iff_eq_add.1 w.symm]
    obtain ⟨ι, ⟨i1, i2⟩, -⟩ := f4 _ ⟨⟨fun y => χ y⁻¹, by simp⟩, fun y z => by simp [mul_comm]⟩ (u.2.2.1.comp continuous_inv) fun y => cc _
    replace i2 : ∀ y, ι (χ y) = χ y⁻¹ := DFunLike.congr_fun i2
    have i3 : ι.comp ι = .id _ := (f4 _ χ u.2.2.1 cc).unique ⟨i1.comp i1, MonoidHom.ext fun y => show ι (ι (χ y)) = _ by rw [i2, i2, inv_inv]⟩ ⟨continuous_id, rfl⟩
    have w := mul_ne_zero (x0 0) q3
    replace w : X 0 * t.det * ι (X 0 * t.det) * ∏ y ∈ Z, (χ y - 1) ≠ 0 := mul_ne_zero (mul_ne_zero w fun z => w ((DFunLike.congr_fun i3 _).symm.trans ((congrArg ι z).trans (map_zero _))))
      (Finset.prod_ne_zero_iff.2 fun y m => sub_ne_zero.2 fun z => by
        obtain ⟨l, l1, l2⟩ := hZ y m
        have := (k1 y).2.2.1 z (zC p ∘ l) ⟨continuous_padicInt_to_padicComplex₃.comp l1.1, fun y o => by simp [l1.2.1 y o], fun y o y' o' => by simp [l1.2.2 y o y' o']⟩
        exact l2 (norm_eq_zero.1 ((SenTheoryCharts.norm_zC₂ _).symm.trans (norm_eq_zero.2 this))))
    generalize X 0 * t.det = f at iw w
    obtain ⟨ev, c, n⟩ : ∃ ev : FreePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ev (f * ι f * ∏ y ∈ Z, (χ y - 1)) ≠ 0 := by
      by_contra! v
      refine w (MvPowerSeries.ext fun d => ?_)
      have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => f * ι f * ∏ y ∈ Z, (χ y - 1)) (fun _ => 1) (fun ev c _ => by simp only [v ev c, mul_zero, Finset.sum_const_zero]) d
      rw [Fintype.sum_unique, one_mul] at this
      exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at n
    exact ⟨ev.toMonoidHom.comp χ, (ev.comp ι).toMonoidHom.comp χ, c.comp u.2.2.1, MonoidHom.ext fun y => show ev (χ y) * ev (ι (χ y)) = 1 by rw [i2, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one],
      fun y m z => n.2 y m (by rw [map_sub, map_one]; exact sub_eq_zero.2 z), iw ev c n.1.1, iw (ev.comp ι) (c.comp i1) n.1.2⟩
  have pt : ∀ φ : O →* ℂ_[p], Continuous φ → ∃ e : FreePowerSeriesRing p h →+* ℂ_[p], Continuous e ∧ φ = e.toMonoidHom.comp χ := fun φ c => by
    obtain ⟨e, c', k⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp φ) (TrivSqZeroExt.continuous_inl.comp c)
    exact ⟨(TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp e, TrivSqZeroExt.continuous_fst.comp c', MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun k y).symm⟩
  have dn : ∀ φ φ' : O →* ℂ_[p], Continuous φ → Continuous φ' → (∀ j, φ (x j) = φ' (x j)) → φ = φ' := fun φ φ' b b' o => by
    obtain ⟨e, d, rfl⟩ := pt φ b
    obtain ⟨e', d', rfl⟩ := pt φ' b'
    rw [continuous_eval_mvPowerSeries_ext d d' fun j => by simpa [u.2.2.2] using o j]
  obtain ⟨e, σ, cσ, kσ⟩ := ta p Y.E U m τ cτ
  have : CompactSpace D := isCompact_iff_compactSpace.1 gm.2.1.isCompact
  obtain ⟨N, le, hN⟩ := eM ((σ.comp D.subtype).ker.map ((KernelConj Y.M).comp D.subtype))
  have lM : N ≤ M.map (KernelConj Y.M) := le.trans (by
    rintro _ ⟨d, o, rfl⟩
    exact ⟨d, eM' ▸ ⟨d.2, kσ o⟩, rfl⟩)
  have lG : ⁅N, N⁆ ≤ G := (Subgroup.commutator_le_self N).trans (lM.trans (eG ▸ Subgroup.map_mono (eM' ▸ inf_le_left)))
  obtain ⟨A, _, ι, E, e1, e2⟩ := s1_pt (n := r) (fun (i : Option I) j => i.elim 1 (ψ · (x j))) (by
    rintro (_ | i) j
    exacts [one_pow _, DFunLike.congr_fun (hψ i).2 (x j)])
  obtain ⟨k, t, q1, q2, q3⟩ := ni p _ g₀ a G p2 pp fe inn hG D ((KernelConj Y.M).comp D.subtype) e (σ.comp D.subtype) N O O h x χ (cσ.comp continuous_subtype_val)
    (continuous_kernelConj_apply _ (continuous_subtype_val.comp continuous_fst) continuous_snd) (by rw [MonoidHom.range_comp, Subgroup.range_subtype, eG]) st st le_rfl u hN ir nt I ψ (fun i => ι.comp (E i)) r inj
    fun i => ⟨(hψ i).2, (hψ i).1, e1 i⟩
  have md : ∀ {R : Type} [CommRing R] (F : A →+* R), F (∑ i : I, t.map (E i)).det = (∑ i : I, t.map (F.comp (E i))).det := fun F => by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [Matrix.sum_apply]
  obtain ⟨F, b, l, b1, b2, b3⟩ := e2 ((∑ i : I, t.map (E i)).det * ∏ i : I, E i (X 0)) (by
    rw [map_mul, md, map_prod]
    refine mul_ne_zero q3 (Finset.prod_ne_zero_iff.2 fun i _ z => ?_)
    have := (e1 i).2 0
    rw [map_add, map_add, z, map_one, map_one] at this
    exact ((Group.isUnit (x 0)).map (ψ i)).ne_zero (by simpa [coeff_one] using (congrArg (coeff (Finsupp.single 0 1)) this).symm))
  rw [map_mul, md, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at b2
  let θ := (F.comp (E none)).toMonoidHom.comp χ
  have cθ : Continuous θ := (b3 none).1.comp u.2.2.1
  have tx : ∀ j, θ (x j) = b j := fun j => (congrArg (F.comp (E none)) (u.2.2.2 j)).trans (((b3 none).2 j).trans (one_mul _))
  have eθ : ∀ i, θ * ψ i = (F.comp (E i)).toMonoidHom.comp χ := fun i => dn _ _ (cθ.mul (hψ i).1) ((b3 i).1.comp u.2.2.1) fun j => by
    rw [MonoidHom.mul_apply, tx, mul_comm]
    exact ((congrArg (F.comp (E i)) (u.2.2.2 j)).trans ((b3 i).2 j)).symm
  have P := fun i => pk _ _ (b3 (some i)).1 (eθ i) (b2.2 i (Finset.mem_univ _))
  have := fun i => (P i).1.1
  choose B o using fun s i => ((P i).2 _ (mo lG (q1 s))).1
  obtain ⟨s, s', w⟩ : ∃ s s', ∑ i, c i * LinearMap.trace _ _ (B s' i * B s i) ≠ 0 := by
    by_contra! w
    refine b2.1 (Eq.trans (congrArg det (Matrix.ext fun s s' => ?_)) (s1_rk (by omega) (fun i => (P i).1.2) B c0 w))
    obtain ⟨J, δ, j⟩ := q2 s s'
    rw [Matrix.sum_apply, of_apply]
    exact Finset.sum_congr rfl fun i _ => (((P i).2 _ (mo lG (gi_comp (q1 s) (q1 s')))).2 J _ δ _ j (gi_mul (o s i) (o s' i))).symm
  obtain ⟨⟨_, ⟨v, v1, rfl⟩, v2⟩, v3⟩ := gi_comp (q1 s) (q1 s')
  obtain ⟨v, v4, rfl⟩ := (Subgroup.map_commutator M M _).ge (Subgroup.commutator_mono lM lM v1)
  refine ⟨v, v4, _, θ, l, fun i => B s' i * B s i, fun y => ⟨v2 y, fun φ d => ?_⟩, cθ, dn _ _ ((cθ.pow _).congr fun y => (MonoidHom.pow_apply ..).symm) continuous_const fun j => by
    rw [MonoidHom.pow_apply, tx, b1]; rfl, fun i => ⟨fun z => b2.2 i (Finset.mem_univ _) ?_, gi_mul (o s i) (o s' i)⟩, w⟩
  · obtain ⟨e, -, rfl⟩ := pt φ d
    refine congrArg e ?_
    rw [← inv_mul_cancel_right ((k s ∘ k s') y) y, map_mul, (k1 _).2.1.2 fun l o => by rw [map_mul, v3 l o, ← map_mul, mul_inv_cancel, map_one], one_mul]
  · have : F (E i (χ (x 0))) = 1 := DFunLike.congr_fun ((eθ i).symm.trans z) (x 0)
    rwa [u.2.2.2, map_add, map_add, map_one, map_one, add_eq_left] at this
end ProPGrothendieck.IR.LogKillsPowerClasses
