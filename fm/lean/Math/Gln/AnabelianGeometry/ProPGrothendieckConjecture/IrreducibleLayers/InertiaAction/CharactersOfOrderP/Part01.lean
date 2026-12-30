import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.CharactersOfOrderP.Coordinates

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Module MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem gi_of (fx : FX) (jm : FreeFoxMatrixStatement) (tp : ProPGrothendieck.IR.SeriesVanishingAtTorsionPoints) : FreeIrreducibleIffGram := by
  intro p _ Q _ _ _ _ _ _ g a G h1 h2 h3 h4 h5 O h x χ hO hx
  obtain ⟨f1, -, f3, -⟩ := fx p Q g a G h1 h2 h3 h4 h5 O h x χ hO hx
  replace jm := jm p Q g a G h1 h2 h3 h4 h5 O h x χ hO hx
  set T := HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O
  have core : ∀ (ev : FreePowerSeriesRing p h →+* ℂ_[p]) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → (∃ i, IsUnit (ev (X i))) →
      ((∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ T, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ) ↔
      ∃ (k : Fin (h ^ 2) → O → O) (t : Matrix _ _ (FreePowerSeriesRing p h)), (∀ i, k i ∈ T) ∧ (∀ i j, ∃ J δ, IsFreeFoxMatrix x χ (k i ∘ k j) J (t i j) δ) ∧ ev t.det ≠ 0) := by
    intro ev ψ c e u
    have on : ∀ k ∈ T, ∃ A, IsActionOnCohomology ψ k A := fun k hk => by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm k hk
      exact (r J t δ j _ ev ψ c e u).2.imp fun _ s => s.1
    have tr : ∀ k ∈ T, ∀ J t δ A, IsFreeFoxMatrix x χ k J t δ → IsActionOnCohomology ψ k A → LinearMap.trace _ _ A = ev t := fun k hk J t δ A j o => by
      obtain ⟨B, o', s, -⟩ := ((jm k hk).2 J t δ j _ ev ψ c e u).2
      rwa [gi_uniq o o']
    obtain ⟨β⟩ : Nonempty (Basis (Fin h) ℂ_[p] (TwistedFirstCohomology ψ)) := by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm id gi_id
      exact (r J t δ j _ ev ψ c e u).1
    have := Module.Finite.of_basis β
    have d : finrank ℂ_[p] (TwistedFirstCohomology ψ) = h := by rw [finrank_eq_card_basis β, Fintype.card_fin]
    have m : ∀ (k : Fin (h ^ 2) → O → O) (t : Matrix _ _ (FreePowerSeriesRing p h)) (A : _ → End ℂ_[p] (TwistedFirstCohomology ψ)), (∀ i, k i ∈ T) → (∀ i j, ∃ J δ, IsFreeFoxMatrix x χ (k i ∘ k j) J (t i j) δ) →
        (∀ i, IsActionOnCohomology ψ (k i) (A i)) → (of fun i j => LinearMap.trace _ _ (A j * A i)).det = ev t.det := fun k t A hk ht o => by
      rw [RingHom.map_det]
      congr 1
      ext i j
      obtain ⟨J, δ, s⟩ := ht i j
      exact tr _ (gi_comp (hk i) (hk j)) J _ δ _ s (gi_mul (o i) (o j))
    rw [gi_sub (twistedCoboundaries_le_cocycles (e ▸ c.comp hx.2.2.1)) on]
    constructor
    · intro s
      obtain ⟨A, hA, h0⟩ := (span_top_iff_trace_gram_det_ne_zero d).1 (span_eq_top_of_irreducible_monoid (S := {A | ∃ k ∈ T, IsActionOnCohomology ψ k A}) ⟨id, gi_id, gi_one⟩ (by
        rintro A ⟨k, hk, o⟩ B ⟨k', hk', o'⟩
        exact ⟨_, gi_comp hk' hk, gi_mul o' o⟩) s)
      choose k hk o using hA
      choose J t δ j using fun i j => (jm _ (gi_comp (hk i) (hk j))).1
      exact ⟨k, of t, hk, fun i i' => ⟨_, _, j i i'⟩, m k (of t) A hk (fun i i' => ⟨_, _, j i i'⟩) o ▸ h0⟩
    · rintro ⟨k, t, hk, ht, h0⟩
      choose A o using fun i => on _ (hk i)
      exact irreducible_of_span_end_eq_top ((span_top_iff_trace_gram_det_ne_zero d).2 ⟨A, fun i => ⟨_, hk i, o i⟩, (m k t A hk ht o).symm ▸ h0⟩)
  constructor
  · rintro ⟨ψ, c, n, s⟩
    obtain ⟨ev, c', e⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ) (TrivSqZeroExt.continuous_inl.comp c)
    have e' : ∀ y, ψ y = ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) (χ y) := fun y =>
      congrArg TrivSqZeroExt.fst (DFunLike.congr_fun e y).symm
    obtain ⟨k, t, hk, ht, h0⟩ := (core ((TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev) ψ (TrivSqZeroExt.continuous_fst.comp c') (MonoidHom.ext e') (by
      by_contra! u
      simp only [isUnit_iff_ne_zero, not_not] at u
      refine n (MonoidHom.ext fun y => ?_)
      obtain ⟨α, -, w⟩ := f1 y
      rw [e', sub_eq_iff_eq_add.1 w.symm, map_add, map_sum, map_one]
      simp only [map_mul, u, mul_zero, Finset.sum_const_zero, zero_add, MonoidHom.one_apply])).1 s
    exact ⟨k, t, hk, ht, fun z => h0 (by rw [z, map_zero])⟩
  · rintro ⟨k, t, hk, ht, h0⟩
    let i : FreeGeneratorIndex h := 0
    obtain ⟨ev, c, n⟩ : ∃ ev : FreePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ev (X i * t.det) ≠ 0 := by
      by_contra! u
      refine mul_ne_zero (a := X i) (fun z => by simpa using congrArg (coeff (R := ℤ_[p]) (Finsupp.single i 1)) z) h0 (MvPowerSeries.ext fun d => ?_)
      have := tp p _ Unit (fun _ => X i * t.det) (fun _ => 1) (fun ev c _ => by simp only [u ev c, mul_zero, Finset.sum_const_zero]) d
      rw [Fintype.sum_unique, one_mul] at this
      exact Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective (this.trans (map_zero _).symm))
    rw [map_mul, mul_ne_zero_iff] at n
    refine ⟨_, c.comp hx.2.2.1, fun z => n.1 ?_, (core ev _ c rfl ⟨i, n.1.isUnit⟩).2 ⟨k, t, hk, ht, n.2⟩⟩
    have : ev (χ (x i)) = 1 := DFunLike.congr_fun z (x i)
    rwa [hx.2.2.2, map_add, map_one, add_eq_left] at this
end ProPGrothendieck.IR.LogKillsPowerClasses
end
noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open MvPowerSeries TrivSqZeroExt
open scoped MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [Fact p.Prime]
variable {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h : ℕ} {x : FreeGeneratorIndex h → O} {χ : O →* FreePowerSeriesRing p h}
theorem isUnit_of_isFreeFoxMatrix {k J t δ} (j : IsFreeFoxMatrix x χ k J t δ) : IsUnit δ := by
  obtain ⟨-, j1, -, m2⟩ := j
  have := congrArg constantCoeff m2
  rw [RingHom.map_det, RingHom.mapMatrix_apply, j1, Matrix.det_one] at this
  rw [isUnit_iff_constantCoeff, this]
  exact isUnit_one
theorem kl_one {R : Type} [CommRing R] (f1 : ∀ y, ∃ α, IsFreeFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1) (ev : FreePowerSeriesRing p h →+* R) (e : ∀ i, ev (X i) = 0) (y) : ev (χ y) = 1 := by
  obtain ⟨α, -, a⟩ := f1 y
  have := congrArg ev a
  simp only [map_sum, map_mul, e, mul_zero, Finset.sum_const_zero, map_sub, map_one] at this
  exact (sub_eq_zero.1 this.symm)
theorem snd_eval_eq_sum_onePlusXMulPderiv_free (hx : IsUniversalFreeCharacter x χ) {ev : FreePowerSeriesRing p h →+* DualNumber ℂ_[p]} (hev : Continuous ev) {l : Q → ℂ_[p]} (s : ∀ y, (ev (χ y)).snd = (ev (χ y)).fst * l y) (f) :
    (ev f).snd = ∑ i, l (x i) * klF ev (onePlusXMulPderiv i f) := by
  rw [snd_eval_eq_sum_pderiv ev hev]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := s (x i)
  rw [hx.2.2.2, ← kl_F, map_add ev, snd_add, map_one, snd_one, zero_add] at this
  rw [this, onePlusXMulPderiv, map_mul]
  ring
end
theorem kl_of (fx : FX) (jm : FreeFoxMatrixStatement) (tp : SeriesVanishingAtTorsionPoints) : FreeDirectionsInSeriesRing := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG O h x χ hO hx y l hy hl
  obtain ⟨f1, -, f3, -⟩ := fx p Q g a G hp pp sf inn hG O h x χ hO hx
  have j := jm p Q g a G hp pp sf inn hG O h x χ hO hx
  have key : ∀ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O, ∀ J t δ, IsFreeFoxMatrix x χ k J t δ → ∀ ev : FreePowerSeriesRing p h →+* DualNumber ℂ_[p], Continuous ev → (∃ y, (ev (χ y)).fst ≠ 1) →
      ∃ A, IsActionOnCohomology (ev.toMonoidHom.comp χ) k A ∧ LinearMap.det A = ev δ ∧
        LinearMap.trace _ _ A ^ Module.finrank (DualNumber ℂ_[p]) (TwistedFirstCohomology (ev.toMonoidHom.comp χ)) = ev (t ^ h) := by
    rintro k hk J t δ hJ ev hev ⟨v, hv⟩
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (j k hk).2 J t δ hJ _ ev _ hev rfl (by
      by_contra! n
      exact hv (kl_one f1 (klF ev) (fun i => by simpa [isUnit_iff_isUnit_fst, kl_F] using n i) v))
    exact ⟨A, A1, A3, by rw [A2, Module.finrank_eq_card_basis B, Fintype.card_fin, map_pow]⟩
  simp only [← kl_co]
  have s1 : IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (fun _ => True) l → IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (IsFiniteOrderCharNontrivialAt p y) l :=
    fun H ψ c n _ => H ψ c n trivial
  have s2 : (∀ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O, ∀ J t δ γ d, IsFreeFoxMatrix x χ k J t δ → γ * δ = t ^ h → ∑ i, l (x i) * zC p (coeff d (onePlusXMulPderiv i γ)) = 0) →
      IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (fun _ => True) l := by
    intro H ψ c n _ s k hk A γ hA e
    obtain ⟨ev, hev, rfl⟩ := f3 ψ c
    obtain ⟨J, t, δ, hJ⟩ := (j k hk).1
    obtain ⟨A', A1, A2, A3⟩ := key k hk J t δ hJ ev hev n
    obtain rfl : A = A' := induced_cohomology_map_unique hA A1
    obtain ⟨u, hu⟩ := (isUnit_of_isFreeFoxMatrix hJ).exists_left_inv
    have e' : t ^ h * u * δ = t ^ h := by rw [mul_assoc, hu, mul_one]
    rw [A2, A3, ← e', map_mul, ((isUnit_of_isFreeFoxMatrix hJ).map ev).mul_left_inj] at e
    rw [e, snd_eval_eq_sum_onePlusXMulPderiv_free hx hev s]
    exact kl_val _ _ (fun d => H k hk J t δ _ d hJ e') _ (continuous_fst_eval hev)
  have s3 : IsTraceRatioConstantAlong p ((↑) '' (G : Set (MulAut Q))) O (IsFiniteOrderCharNontrivialAt p y) l →
      ∀ k ∈ HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O, ∀ J t δ γ d, IsFreeFoxMatrix x χ k J t δ → γ * δ = t ^ h → ∑ i, l (x i) * zC p (coeff d (onePlusXMulPderiv i γ)) = 0 := by
    intro H k hk J t δ γ d hJ e
    refine kl_div _ (sub_ne_zero.2 hy) _ _ (tp p _ _ _ _ fun e0 c0 ⟨n, hn⟩ => ?_) d
    by_cases y1 : e0 (χ y) = 1
    · simp [y1]
    have li (v : O) : Set.indicator (O : Set Q) l v = l v := Set.indicator_of_mem v.2 l
    have la (u v : O) : l (u * v : O) = l u + l v := by
      rw [← li, ← li, ← li]; exact hl.2.2 _ u.2 _ v.2
    have l1 : l (1 : O) = 0 := by simpa using la 1 1
    have lc : Continuous fun v : O => l v := (hl.1.comp continuous_subtype_val).congr li
    have cc : Continuous fun v => e0 (χ v) := c0.comp hx.2.2.1
    let ψ : O →* DualNumber ℂ_[p] :=
      { toFun := fun v => inl (e0 (χ v)) + inr (e0 (χ v) * l v)
        map_one' := by rw [l1]; ext <;> simp
        map_mul' := fun u v => by
          rw [la]
          ext
          · simp
          · simp; ring }
    have cψ : Continuous ψ := (TrivSqZeroExt.continuous_inl.comp cc).add (TrivSqZeroExt.continuous_inr.comp (cc.mul lc))
    have p1 v : (ψ v).fst = e0 (χ v) := by simp [ψ]
    have p2 v : (ψ v).snd = (ψ v).fst * l v := by simp [ψ]
    have p3 v : (ψ v).fst ^ p ^ n = 1 := by
      obtain ⟨ev, -, he⟩ := f3 ((powMonoidHom (p ^ n)).comp ψ) (cψ.pow _)
      have he' v : klF ev (χ v) = (ψ v).fst ^ p ^ n := by
        rw [← fst_pow]; exact congrArg fst (DFunLike.congr_fun he v)
      rw [← he']
      refine kl_one f1 _ (fun i => ?_) v
      have := he' (x i)
      rwa [p1, hx.2.2.2, map_add, map_add, map_one, map_one, hn, add_eq_left] at this
    have y2 : (ψ y).fst ≠ 1 := by rwa [p1]
    clear_value ψ
    obtain ⟨ev, hev, rfl⟩ := f3 ψ cψ
    obtain rfl : klF ev = e0 := continuous_eval_mvPowerSeries_ext (continuous_fst_eval hev) c0 fun i => by
      have : klF ev (χ (x i)) = _ := p1 (x i)
      rwa [hx.2.2.2, map_add, map_add, map_one, map_one, add_right_inj] at this
    obtain ⟨A, A1, A2, A3⟩ := key k hk J t δ hJ ev hev ⟨y, y2⟩
    have := H _ cψ ⟨y, y2⟩ ⟨y2, n, p3⟩ p2 k hk A (ev γ) A1 (by rw [A2, A3, ← map_mul, e])
    rw [snd_eval_eq_sum_onePlusXMulPderiv_free hx hev p2] at this
    simp only [map_mul, mul_left_comm (l _), ← Finset.mul_sum, this, mul_zero]
  refine ⟨⟨fun H => s2 (s3 H), s1⟩, ⟨fun H => s3 (s1 H), s2⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ H ψ cψ ⟨v, hv⟩ - s k ⟨⟨_, ⟨c', hc', rfl⟩, k1⟩, k2⟩ A γ hA e
  have c1 := (hG c hc)
  have c2 := hG c⁻¹ (G.inv_mem hc)
  let σ : O ≃* O :=
    { toFun := fun v => ⟨c v, hO.2 _ ⟨_, hc, rfl⟩ _ v.2⟩
      invFun := fun v => ⟨c⁻¹ v, hO.2 _ ⟨_, inv_mem hc, rfl⟩ _ v.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      map_mul' := fun u v => Subtype.ext (by simp) }
  have σ1 : Continuous σ := (c1.comp continuous_subtype_val).subtype_mk _
  have σ2 : Continuous σ.symm := (c2.comp continuous_subtype_val).subtype_mk _
  obtain ⟨A', hE, E1, E2⟩ := kl_cj' (ψ' := ψ.comp σ.symm.toMonoidHom) σ σ1 σ2 (fun _ => rfl) hA
  refine H (ψ.comp σ.symm.toMonoidHom) (cψ.comp σ2) ⟨σ v, by simpa using hv⟩ trivial (fun u => (s (σ.symm u)).trans ?_) (σ ∘ k ∘ σ.symm)
    ⟨⟨_, ⟨c * c' * c⁻¹, G.mul_mem (G.mul_mem hc hc') (G.inv_mem hc), rfl⟩, fun u => congrArg c (k1 _)⟩, fun m cm u => ?_⟩ _ γ hE ?_
  · exact congrArg (fun z => (ψ (σ.symm u)).fst * l z) (congrArg Subtype.val (σ.apply_symm_apply u))
  · exact (k2 (m.comp σ.toMonoidHom) (cm.comp σ1) (σ.symm u)).trans (congrArg m (σ.apply_symm_apply u))
  · exact (congrArg (γ * ·) E1).trans (e.trans E2.symm)
theorem rk_holds : FreeRankInPowerSeriesRing := by
  intro p _ Q _ _ _ _ _ _ g a G hp pp sf inn hG O h x χ hO hx G' sub
  classical
  obtain ⟨f1, -, f3, -⟩ := foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ hO hx
  have j := fun k (m : k ∈ HomologyTrivialStabilizer₂ p G' O) => foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a G hp pp sf inn hG O h x χ hO hx k ⟨m.1.imp fun _ c => ⟨sub c.1, c.2⟩, m.2⟩
  have key : ∀ k ∈ HomologyTrivialStabilizer₂ p G' O, ∀ J t δ u, IsFreeFoxMatrix x χ k J t δ → u * δ = t ^ h → ∀ ev : FreePowerSeriesRing p h →+* DualNumber ℂ_[p], Continuous ev → (∃ y, (ev (χ y)).fst ≠ 1) →
      ∀ γ, IsTracePowerOverDet (ev.toMonoidHom.comp χ) k γ ↔ γ = ev u := by
    rintro k hk J t δ u hJ e ev hev ⟨v, hv⟩ γ
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (j k hk).2 J t δ hJ _ ev _ hev rfl (by
      by_contra! n
      exact hv (kl_one f1 (klF ev) (fun i => by simpa [isUnit_iff_isUnit_fst, kl_F] using n i) v))
    rw [← ((isUnit_of_isFreeFoxMatrix hJ).map ev).mul_left_inj, ← map_mul, e, map_pow, ← A2, ← A3, show ∀ a : DualNumber ℂ_[p], a ^ h = a ^ Module.finrank _ _ from fun a => by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]]
    exact ⟨fun ⟨A', s, t⟩ => (induced_cohomology_map_unique s A1 : A' = A) ▸ t, fun t => ⟨A, A1, t⟩⟩
  constructor
  · rintro ⟨ψ, k, γ, h1, h2, ⟨y, h3⟩, h4⟩
    choose ev c e using fun i => f3 (ψ i) (h1 i).1
    obtain rfl := funext e
    choose J t δ hJ using fun i => (j _ (h1 i).2.1).1
    choose u hu using fun i => (isUnit_of_isFreeFoxMatrix (hJ i)).exists_left_inv
    have e' i : t i ^ h * u i * δ i = t i ^ h := by rw [mul_assoc, hu, mul_one]
    generalize hw : (fun i => t i ^ h * u i) = w
    replace e' i : w i * δ i = t i ^ h := hw ▸ e' i
    have q : klF (ev 1) = klF (ev 0) := continuous_eval_mvPowerSeries_ext (continuous_fst_eval (c 1)) (continuous_fst_eval (c 0)) fun i => by
      have : klF (ev 1) (χ (x i)) = klF (ev 0) (χ (x i)) := (h2 (x i)).symm
      rwa [hx.2.2.2, map_add, map_add, map_one, map_one, add_right_inj] at this
    have v i l : γ i l = ev i (w l) := (key _ (h1 l).2.1 _ _ _ _ (hJ l) (e' l) _ (c i) ⟨y, by
      fin_cases i
      exacts [h3, (h2 y).symm.trans_ne h3]⟩ _).1 ((h1 i).2.2 l)
    by_contra! n
    apply h4
    simp only [Matrix.det_fin_two, Matrix.map_apply, v, snd_eval_eq_sum_pderiv _ (c 0) (w _), snd_eval_eq_sum_pderiv _ (c 1) (w _), q, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
    have := congrArg (klF (ev 0)) (n k w ![r, s] fun l => ⟨(h1 l).2.1, _, _, _, hJ l, e' l⟩)
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_mul, map_zero] at this
    linear_combination (ev 0 (X r)).snd * (ev 1 (X s)).snd * this
  · rintro ⟨k, γ, i, h1, h2⟩
    obtain ⟨e, c, ⟨n, hn⟩, z⟩ : ∃ e : FreePowerSeriesRing p h →+* ℂ_[p], Continuous e ∧ (∃ n : ℕ, ∀ i, (1 + e (X i)) ^ p ^ n = 1) ∧
        e (X (i 0) * (Matrix.of fun a b => pderiv (R := ℤ_[p]) (i a) (γ b)).det) ≠ 0 := by
      by_contra! n
      refine mul_ne_zero (a := X (i 0)) (fun z => by simpa using congrArg (coeff (.single (i 0) 1)) z) h2 (MvPowerSeries.ext fun d => ?_)
      have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => _) (fun _ => 1) (fun e c t => by rw [Fintype.sum_unique, n e c t, mul_zero]) d
      rwa [Fintype.sum_unique, one_mul, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at this
    rw [map_mul, mul_ne_zero_iff] at z
    choose ev d s using fun r => exists_continuous_eval_dualNumber (fun l => inl (e (X l)) + inr (if l = i r then 1 else 0)) fun l => by
      simpa [-DualNumber.inr_eq_smul_eps] using HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (show ‖(1 + e (X l)) ^ p ^ n - 1‖ < 1 by simp [hn])
    have q r : klF (ev r) = e := continuous_eval_mvPowerSeries_ext (continuous_fst_eval (d r)) c fun l => by simp [kl_F, s, -DualNumber.inr_eq_smul_eps]
    have q' r y : (ev r (χ y)).fst = e (χ y) := by rw [← kl_F, q]
    have y1 r : ∃ y, (ev r (χ y)).fst ≠ 1 := ⟨x (i 0), by rw [q']; simpa [hx.2.2.2] using z.1⟩
    refine ⟨fun r => (ev r).toMonoidHom.comp χ, k, .of fun r l => ev r (γ l), fun r => ⟨(d r).comp hx.2.2.1, (h1 r).1, fun l => ?_⟩, fun y => (q' 0 y).trans (q' 1 y).symm, y1 0, ?_⟩
    · obtain ⟨m, J, t, δ, hJ, u⟩ := h1 l
      exact (key _ m _ _ _ _ hJ u _ (d r) (y1 r) _).2 rfl
    · rw [RingHom.map_det] at z
      convert z.2 using 2
      ext r l
      simp [snd_eval_eq_sum_pderiv _ (d r) (γ l), q, s, -DualNumber.inr_eq_smul_eps]
end ProPGrothendieck.IR.LogKillsPowerClasses
