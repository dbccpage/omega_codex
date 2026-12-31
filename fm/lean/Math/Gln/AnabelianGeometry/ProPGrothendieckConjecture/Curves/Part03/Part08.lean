import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers
open MvPowerSeries Matrix ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
theorem l0_core (rl : IR.NormalSubgroupsSpanEqually) (b1 : IR.B1) (t3 : IR.T3) {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q)
    (cκ : Continuous fun z : E × Y.Q => κ z.1 z.2) (inn : MulAut.conj.range ≤ κ.range) (tv : ∀ e (l : Y.Q →* Multiplicative ℤ_[p]), Continuous l → ∀ y, l (κ e y) = l y)
    (O : Subgroup Y.Q) (tp : ∀ y, y ∈ O) (ir : ActsIrreduciblyOnLayer p (cs κ.range) O) (nt : DetectsOrderPTranslations p (cs κ.range) O) : ∃ (I : Type) (_ : Finite I) (x : I → O) (L : O → I → ℤ_[p]), (∀ i, Continuous (L · i)) ∧
      ∀ m ≠ 0, ∀ (s : MulAut O) (P : Subgroup E), P = Subgroup.closure (Set.range (· ^ m)) → Continuous s → Continuous s.symm → (∀ j i, (p : ℤ_[p]) ^ 2 ∣ L (s (x j)) i - L (x j) i) →
      (∀ n ∈ ⁅P, P⁆, ∀ ψ : O →* ℂ_[p], Continuous ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator O, c (s ⟨κ n y, tp _⟩) = c ⟨κ n (s y), tp _⟩) → ∀ c ∈ ContinuousTwistedCocycles (1 : O →* ℂ_[p]), ∀ y, c (s y) = c y := by
  classical
  have hp := Y.odd
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  have sf := Y.sf
  have hG : ∀ k ∈ κ.range, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨e, rfl⟩
    exact ⟨cκ.comp (Continuous.prodMk_right e), fun l m a b => by simp only [om, Function.comp_apply, tv e l a, tv e m b]⟩
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O := ⟨by rw [Set.eq_univ_of_forall tp]; exact isOpen_univ, fun _ _ _ _ => tp _⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p _ _ _ _ _ hp pp sf inn hG O cr.1
  refine ⟨_, inferInstance, x, homologyClassCoord χ, l0_mc u, fun m m0 s P eP cs cs' hs H => ?_⟩
  obtain ⟨f1, f2, -, f4⟩ := foxVectorStatement_holds p _ _ _ _ _ hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p _ _ _ _ _ hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p _ _ _ _ _ hp pp sf inn hG O h x χ cr u
  have kl := kl_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p _ _ _ _ _ hp pp sf inn hG O h x χ cr u
  obtain ⟨kk, tt, g1, g2, g3⟩ := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p _ _ _ _ _ hp pp sf inn hG O h x χ cr u).1 ir
  replace t3 := t3 p _ _ _ _ _ hp pp sf inn hG E κ (κ.range ⊓
    { carrier := {k | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l}
      mul_mem' := fun {k k'} a b l o => (congrArg (· ∘ k') (a l o)).trans (b l o)
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {k} a l o => funext fun y => (congrFun (a l o) _).symm.trans (congrArg l (k.apply_symm_apply y)) }) O O h x χ cκ rfl cr cr le_rfl u (fun _ => .rfl) ir nt
  obtain ⟨g, cg, eg⟩ := r1_res κ cκ cr
  have tI (n : E) : ⇑(g n) ∈ HomologyTrivialStabilizer₂ p (IR.cs κ.range) O := ⟨⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, eg n⟩, fun l o y =>
    (congrArg l (Subtype.ext (eg n y))).trans (tv n (l.comp ((MonoidHom.id _).codRestrict O tp)) (o.comp (continuous_id.subtype_mk _)) y)⟩
  have tO k (m : k ∈ HomologyTrivialStabilizer₂ p (IR.cs κ.range) O) : ∃ n, k = g n := by
    obtain ⟨⟨_, ⟨_, ⟨e, rfl⟩, rfl⟩, c2⟩, -⟩ := m
    exact ⟨e, funext fun y => Subtype.ext ((c2 y).trans (eg e y).symm)⟩
  have gχ n v : χ (g n v) = χ v := by rw [← inv_mul_cancel_right (g n v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [(tI n).2 l o], one_mul]
  let R := MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  have : CharZero R := algebraRat.charZero R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let φ : SurfacePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  have cφ : Continuous φ := continuous_pi fun d => continuous_subtype_val.comp (WithPiTopology.continuous_coeff ℤ_[p] d)
  let ev := (algebraMap R K).comp φ
  have inj : Function.Injective ev := (IsFractionRing.injective R K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  choose J t δ j using fun n => (jm _ (tI n)).1
  let i0 : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have x0 : (X i0 : SurfacePowerSeriesRing p h) ≠ 0 := fun o => by simpa using congrArg (coeff (.single i0 1)) o
  obtain ⟨ρ, d, a, d0, ha, ca, tr⟩ := r1_rep K u i0 cφ rfl (f2 R φ cφ) g cg gχ fun n => ⟨_, _, _, j n⟩
  replace tr : ∀ n J t δ, IsSurfaceCohomologyMatrix x χ (g n) J t δ → (ρ n).trace = ev t ∧ (ρ n).det = ev δ := tr
  choose k hk using fun i => tO _ (g1 i)
  obtain rfl : kk = fun i => ⇑(g (k i)) := funext hk
  have sp := span_eq_top_of_trace_gram_det_ne_zero ρ k (by
    refine ne_of_eq_of_ne ?_ ((map_ne_zero_iff _ inj).2 g3)
    rw [RingHom.map_det]
    congr 1
    ext i l
    obtain ⟨_, _, c⟩ := g2 i l
    rw [of_apply, ← map_mul]
    exact (tr _ _ _ _ (by rw [map_mul]; exact c)).1)
  have : P.Normal := eP ▸ ⟨fun n o z => (Subgroup.closure_le (Subgroup.comap (MulAut.conj z).toMonoidHom (Subgroup.closure (Set.range (· ^ m))))).2 (by
    rintro _ ⟨y, rfl⟩
    exact Subgroup.subset_closure ⟨z * y * z⁻¹, conj_pow⟩) o⟩
  have s1 := span_image_eq_top_of_pow_mem ρ a d0 ha ca sp P m0 fun y => eP ▸ Subgroup.subset_closure ⟨y, rfl⟩
  have s2 : Submodule.span K (ρ '' (⁅P, P⁆ : Subgroup E)) = ⊤ := by
    rw [← rl p _ K P _ (ρ.comp P.subtype) d (fun n => a n) _ hp d0 (fun n => ha n) (by rw [← s1, Set.image_eq_range]; rfl) (.inl rfl), ← Subgroup.map_subtype_commutator, Subgroup.coe_map, Set.image_image]
    rfl
  have r0 : 2 * h - 2 ≠ 0 := by omega
  have ct n : constantCoeff (t n) = (2 * h - 2 : ℕ) := by
    obtain ⟨-, j1, w, w1, -, w2, -⟩ := j n
    rw [w2, map_sub, map_sub, AddMonoidHom.map_trace, j1, w1, Nat.cast_sub (by omega)]
    simp; ring
  choose γ hγ using fun n => exists_eq_mul_left_of_dvd ((isUnit_of_isSurfaceCohomologyMatrix (j n)).dvd (a := t n ^ (2 * h - 2)))
  obtain ⟨σ, cσ, eσ⟩ := (f4 _ (χ.comp s.toMonoidHom) (u.2.2.1.comp cs) fun y => r1_c1 f1 _).exists
  replace eσ : ∀ y, σ (χ y) = χ (s y) := DFunLike.congr_fun eσ
  have key n (e : SurfacePowerSeriesRing p h →+* ℂ_[p]) (ce : Continuous e) v (hv : e (χ v) ≠ 1) : ∃ A, IsActionOnCohomology (e.toMonoidHom.comp χ) (g n) A ∧ ∀ c, c * LinearMap.det A = LinearMap.trace _ _ A ^ Module.finrank ℂ_[p] (IR.TwistedFirstCohomology (e.toMonoidHom.comp χ)) ↔ c = e (γ n) := by
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (jm _ (tI n)).2 _ _ _ (j n) _ e _ ce rfl (by
      by_contra! o
      exact hv (kl_one f1 e (fun i => by simpa using o i) v))
    exact ⟨A, A1, fun c => by rw [A2, A3, Module.finrank_eq_card_basis B, Fintype.card_fin, ← map_pow, hγ, map_mul, ((isUnit_of_isSurfaceCohomologyMatrix (j n)).map e).mul_left_inj]⟩
  have fx n (o : n ∈ ⁅P, P⁆) : σ (γ n) = γ n := mul_left_cancel₀ x0 (sub_eq_zero.1 (eq_zero_of_finiteOrderPoint_vanishing fun e ⟨ce, _⟩ => by
    rw [← mul_sub, map_mul, mul_eq_zero, or_iff_not_imp_left, map_sub, sub_eq_zero]
    intro z
    replace z : e (χ (x i0)) ≠ 1 := by simpa [u.2.2.2] using z
    obtain ⟨B, B1, B2⟩ := key n (e.comp σ) (ce.comp cσ) (s.symm (x i0)) (by simpa [eσ] using z)
    obtain ⟨D, D1, D2, D3⟩ := kl_cj' (ψ' := e.toMonoidHom.comp χ) s cs cs' (fun v => by simp [eσ]) B1
    obtain ⟨A, A1, A2⟩ := key n e ce _ z
    obtain rfl := l0_on z D1 A1 fun c b y w => by
      have := H n o _ (ce.comp u.2.2.1) c b _ (l0_cm s.symm.toMonoidHom w)
      simpa [← eg] using this
    exact (A2 _).1 (by rw [D2, D3]; exact (B2 _).2 rfl)))
  have pd a f : pderiv (R := ℚ_[p]) a (φ f) = φ (pderiv (R := ℤ_[p]) a f) := MvPowerSeries.ext fun d => by
    rw [coeff_pderiv, coeff_map, coeff_map, coeff_pderiv, map_mul, map_add, map_natCast, map_one]
  have ge {n : E} {J t δ γ} (j : IsSurfaceCohomologyMatrix x χ (g n) J t δ) (e : γ * δ = t ^ (2 * h - 2)) : ev γ * (ρ n).det = (ρ n).trace ^ (2 * h - 2) := by
    rw [(tr _ _ _ _ j).1, (tr _ _ _ _ j).2, ← map_mul, e, map_pow]
  have z i y : homologyClassCoord χ (s y) i = homologyClassCoord χ y i := by
    obtain ⟨D, hD⟩ := l0_D fun j => φ (C (homologyClassCoord χ (s (x j)) i - homologyClassCoord χ (x j) i) * (1 + X j))
    obtain ⟨Φ, p1, p2⟩ := r1_lift K D
    replace p2 f : (Φ (ev f)).snd = ev (∑ j, C (homologyClassCoord χ (s (x j)) i - homologyClassCoord χ (x j) i) * onePlusXMulPderiv j f) := by
      have := p2 (φ f)
      simp only [hD, pd, ← map_mul φ, ← map_sum φ, mul_assoc] at this
      exact this
    let ι := (MonoidHom.id _).codRestrict O tp
    have cι : Continuous ι := continuous_id.subtype_mk _
    have ho : IsZeroExtendedHom O fun y => zC p (homologyClassCoord χ (s (ι y)) i - homologyClassCoord χ (ι y) i) := ⟨continuous_padicInt_to_padicComplex₂.comp ((((l0_mc u i).comp cs).sub (l0_mc u i)).comp cι), fun y o => absurd (tp y) o, fun v _ w _ => by
      simp only [map_mul, homologyClassCoord_mul f1, ← map_add]
      congr 1
      ring⟩
    have := congrFun (t3 _ ho ((kl (x i0) _ (by simpa [u.2.2.2] using x0) (by rwa [Set.eq_univ_of_forall tp, Set.indicator_univ])).2.1.2 fun k hk J' t' δ' γ' d hJ e => by
      obtain ⟨n, rfl⟩ := tO k hk
      have := r1_der p1 b1 r0 ρ _ s2 (fun n m => ⟨(tr _ _ _ _ (j n)).1 ▸ (map_ne_zero_iff _ inj).2 fun o => r0 (by simpa [o] using (ct n).symm), _, ge (j n) (hγ n).symm,
        by rw [p2, l0_dir u f1 (f4 _) s cs hs cσ eσ (fx n m), map_zero]⟩) n _ (ge hJ e)
      rw [p2, map_eq_zero_iff _ inj] at this
      have := congrArg (fun f => zC p (coeff d f)) this
      simp only [map_sum, coeff_C_mul, map_mul (zC p), map_zero, kl_co] at this
      exact this)) y
    exact sub_eq_zero.1 ((map_eq_zero_iff _ padicInt_to_padicComplex_injective).1 this)
  intro c o y
  obtain ⟨a, b⟩ := mem_continuousTwistedCocycles_iff₂.1 o
  have := r1_add f1 _ continuous_padicInt_to_padicComplex₂ a fun v w => by rw [b, MonoidHom.one_apply, one_mul]
  rw [this, this y]
  exact Finset.sum_congr rfl fun i _ => congrArg (zC p · * _) (z i y)
theorem l0_of (rl : IR.NormalSubgroupsSpanEqually) (b1 : IR.B1) (t3 : IR.T3) (sm : SmoothCharacterLemma) : L0 := by
  intro p _ Y A D _ _ _ _ _ _ _ ρ ρ' i cρ cρ' ci e inn ir nt bl
  obtain ⟨m, m0, H⟩ := sm p Y A D ρ ρ' i cρ cρ' ci e inn bl
  have cd : Continuous fun z : D × Y.Q => ρ (i z.1) z.2 := cρ.comp (ci.prodMap continuous_id)
  let N : Subgroup D :=
    { carrier := {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (ρ.comp i d y) = l y}
      one_mem' l _ y := by rw [map_one]; rfl
      mul_mem' a b l o y := by rw [map_mul]; exact (a l o _).trans (b l o y)
      inv_mem' {d} a l o y := (a l o _).symm.trans (by rw [map_inv, MulAut.apply_inv_self]) }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (ρ.comp i d y) = l y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun o => isClosed_iInter fun y => isClosed_eq (o.comp (cd.comp (Continuous.prodMk_left y))) continuous_const))
  let κ := (ρ.comp i).comp N.subtype
  have eT : HomologyTrivialStabilizer₂ p (cs κ.range) ⊤ = HomologyTrivialStabilizer₂ p (cs (ρ.comp i).range) ⊤ := Set.ext fun k => and_congr_left fun o => ⟨by
    rintro ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, c⟩
    exact ⟨_, ⟨_, ⟨d.1, rfl⟩, rfl⟩, c⟩, by
    rintro ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, c⟩
    exact ⟨_, ⟨_, ⟨⟨d, fun l cl y => (congrArg l (c ⟨y, trivial⟩).symm).trans (o (l.comp (⊤ : Subgroup Y.Q).subtype) (cl.comp continuous_subtype_val) ⟨y, trivial⟩)⟩, rfl⟩, rfl⟩, c⟩⟩
  obtain ⟨I, _, x, L, cL, K⟩ := l0_core rl b1 t3 Y κ (cd.comp (continuous_subtype_val.prodMap continuous_id)) (by
    rintro _ ⟨q, rfl⟩
    obtain ⟨d, o⟩ := inn ⟨q, rfl⟩
    exact ⟨⟨d, fun l _ y => by rw [o, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩, o⟩) (fun d => d.2) ⊤ (fun _ => trivial)
    (by unfold ActsIrreduciblyOnLayer at ir ⊢; rwa [eT]) (by unfold DetectsOrderPTranslations CommutatorTracesDetectTranslation at nt ⊢; rwa [eT])
  let s (a : A) : MulAut (⊤ : Subgroup Y.Q) := (Subgroup.topEquiv.trans (ρ a * ρ' a⁻¹ : MulAut Y.Q)).trans Subgroup.topEquiv.symm
  have ck : Continuous fun z : A × Y.Q => ρ z.1 (ρ' z.1⁻¹ z.2) := cρ.comp (continuous_fst.prodMk (cρ'.comp (continuous_inv.prodMap continuous_id)))
  have cs : Continuous fun z : A × (⊤ : Subgroup Y.Q) => s z.1 z.2 := (ck.comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _
  have s1 y : s 1 y = y := Subtype.ext (show (ρ 1 * ρ' 1⁻¹) y.1 = y by simp)
  have ev j l : ∀ᶠ a in 𝓝 (1 : A), ‖L (s a (x j)) l - L (x j) l‖ < (p : ℝ) ^ (-(2 : ℕ) : ℤ) :=
    ((((cL l).comp (cs.comp (Continuous.prodMk_left (x j)))).sub continuous_const).norm.tendsto 1).eventually (gt_mem_nhds (by
      show ‖L (s 1 (x j)) l - L (x j) l‖ < _
      rw [s1, sub_self, norm_zero]
      exact zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _))
  refine (eventually_all.2 fun j => eventually_all.2 (ev j)).mono fun a o c b y z z' e1 e2 _ => ?_
  rw [show z = s a z' from Subtype.ext (show z.1 = (ρ a * ρ' a⁻¹) z'.1 by simp [e1, e2])]
  have c1 : Continuous (s a) := by
    have := cs.comp (Continuous.prodMk_right a)
    exact this
  have : CompactSpace (⊤ : Subgroup Y.Q) := isCompact_iff_compactSpace.1 isCompact_univ
  have c2 : Continuous (s a).symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := (s a).toEquiv) c1
  refine K m m0 (s a) _ rfl c1 c2 (fun j l => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ 2).1 (o j l).le)) (fun n w ψ cψ c b y v => ?_) c b z'
  have := Subgroup.mem_map_of_mem κ w
  rw [Subgroup.map_commutator, MonoidHom.map_closure] at this
  have le := Subgroup.closure_mono (show κ '' Set.range (· ^ m) ⊆ (· ^ m) '' {k ∈ (ρ.comp i).range | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (k y) = l y} by
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨κ d, ⟨⟨d.1, rfl⟩, d.2⟩, (map_pow κ d m).symm⟩)
  let ι := (MonoidHom.id Y.Q).codRestrict ⊤ fun _ => Subgroup.mem_top _
  have cι : Continuous ι := continuous_id.subtype_mk _
  have := H _ rfl _ (Subgroup.commutator_mono le le this) a (ρ a * ρ' a⁻¹) (by rw [map_inv]) (ψ.comp ι) (cψ.comp cι) (c ∘ ι)
    (mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 b).1.comp cι, fun u v => (mem_continuousTwistedCocycles_iff₂.1 b).2 (ι u) (ι v)⟩) y (l0_cm (⊤ : Subgroup Y.Q).subtype v)
  exact this
end ProPGrothendieck.CurveTowers
