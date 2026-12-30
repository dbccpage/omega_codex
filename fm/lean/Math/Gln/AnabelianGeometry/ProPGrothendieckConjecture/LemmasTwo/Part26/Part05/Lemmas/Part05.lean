import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1
open MvPowerSeries Matrix ProPGrothendieck.IR ProPGrothendieck.CurveTowers Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
theorem cocycle_invariant_of_trivial_on_homology (rl : IR.NormalSubgroupsSpanEqually) (b1 : IR.B1) (t3 : IR.T3) {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q)
    (cκ : Continuous fun z : E × Y.Q => κ z.1 z.2) (inn : MulAut.conj.range ≤ κ.range) (tv : ∀ e (l : Y.Q →* Multiplicative ℤ_[p]), Continuous l → ∀ y, l (κ e y) = l y)
    (O : Subgroup Y.Q) (tp : ∀ y, y ∈ O) (ir : ActsIrreduciblyOnLayer p (cs κ.range) O) (nt : DetectsOrderPTranslations p (cs κ.range) O) (M : Subgroup E) [M.Normal] (cM : IsClosed (M : Set E)) {m' m q r : ℕ} (m'0 : m' ≠ 0) (oM : ∀ g, g ^ m' ∈ M)
    (m0 : m ≠ 0) (q0 : q ≠ 0) (τ : M →* Matrix (Fin r) (Fin r) ℤ_[p]) (cτ : Continuous τ) (s : MulAut O) (P : Subgroup M) (eP : P = Subgroup.closure ((· ^ m) '' (τ.ker : Set M)))
    (cs : Continuous s) (cs' : Continuous s.symm) (hl : ∀ l : O →* Multiplicative ℤ_[p], Continuous l → ∀ y, (p : ℤ_[p]) ^ 2 ∣ (l (s y)).toAdd - (l y).toAdd)
    (H : ∀ n ∈ ⁅P, P⁆, ∀ ψ : O →* ℂ_[p], Continuous ψ → ψ ^ q ≠ 1 → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator O, c (s ⟨κ n.1 y, tp _⟩) = c ⟨κ n.1 (s y), tp _⟩) :
    ∀ c ∈ ContinuousTwistedCocycles (1 : O →* ℂ_[p]), ∀ y, c (s y) = c y := by
  classical
  have hp := Y.odd
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  have sf := Y.sf
  have hG : ∀ k ∈ κ.range, Continuous k ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ Y.a) (k ∘ Y.b) l m = om p Y.a Y.b l m := by
    rintro _ ⟨e, rfl⟩
    exact ⟨cκ.comp (Continuous.prodMk_right e), fun l m a b => by simp only [om, Function.comp_apply, tv e l a, tv e m b]⟩
  have cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O := ⟨by rw [Set.eq_univ_of_forall tp]; exact isOpen_univ, fun _ _ _ _ => tp _⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p _ _ _ _ _ hp pp sf inn hG O cr.1
  obtain ⟨f1, f2, -, f4⟩ := foxVectorStatement_holds p _ _ _ _ _ hp pp sf inn hG O h x χ cr u
  have hs : ∀ j i, (p : ℤ_[p]) ^ 2 ∣ homologyClassCoord χ (s (x j)) i - homologyClassCoord χ (x j) i := fun j i =>
    hl (MonoidHom.mk' (fun y => Multiplicative.ofAdd (homologyClassCoord χ y i)) fun v w => congrArg Multiplicative.ofAdd (homologyClassCoord_mul f1 i v w)) (continuous_ofAdd.comp (l0_mc u i)) (x j)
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
  have : P.Normal := eP ▸ ⟨fun n o z => (Subgroup.closure_le (Subgroup.comap (MulAut.conj z).toMonoidHom (Subgroup.closure ((· ^ m) '' (τ.ker : Set M))))).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact Subgroup.subset_closure ⟨z * y * z⁻¹, τ.normal_ker.conj_mem y hy z, conj_pow⟩) o⟩
  have : CompactSpace M := isCompact_iff_compactSpace.1 cM.isCompact
  have s1 := span_image_eq_top_of_pow_mem ρ a d0 ha ca sp M m'0 oM
  have s2 : Submodule.span K (ρ.comp M.subtype '' (τ.ker : Set M)) = ⊤ :=
    rl p _ K M _ (ρ.comp M.subtype) d (fun n => a n.1) τ.ker hp d0 (fun n => ha n.1) (by rw [← s1, Set.image_eq_range]; rfl)
      (.inr ⟨inferInstance, inferInstance, inferInstance, r, τ, cτ, rfl, fun k => (ca k).comp continuous_subtype_val⟩)
  have s3 : Submodule.span K (ρ.comp M.subtype '' (P : Set M)) = ⊤ := top_le_iff.1 ((span_image_eq_top_of_pow_mem ((ρ.comp M.subtype).comp τ.ker.subtype) (fun n => a n.1.1) d0 (fun n => ha n.1.1)
    (fun k => (ca k).comp (continuous_subtype_val.comp continuous_subtype_val)) (by rw [← s2, Set.image_eq_range]; rfl) (P.subgroupOf τ.ker) m0
    fun g => Subgroup.mem_subgroupOf.2 (by rw [eP]; exact Subgroup.subset_closure ⟨g.1, g.2, rfl⟩)).ge.trans (Submodule.span_mono (by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨g.1, hg, rfl⟩)))
  have s4 : Submodule.span K (ρ.comp M.subtype '' (⁅P, P⁆ : Subgroup M)) = ⊤ := by
    rw [← rl p _ K P _ ((ρ.comp M.subtype).comp P.subtype) d (fun n => a n.1.1) _ hp d0 (fun n => ha n.1.1) (by rw [← s3, Set.image_eq_range]; rfl) (.inl rfl), ← Subgroup.map_subtype_commutator, Subgroup.coe_map, Set.image_image]
    rfl
  have r0 : 2 * h - 2 ≠ 0 := by omega
  have ct n : constantCoeff (t n) = (2 * h - 2 : ℕ) := by
    obtain ⟨-, j1, w, w1, -, w2, -⟩ := j n
    rw [w2, map_sub, map_sub, AddMonoidHom.map_trace, j1, w1, Nat.cast_sub (by omega)]
    simp; ring
  have tn n : (ρ n).trace ≠ 0 := (tr _ _ _ _ (j n)).1 ▸ (map_ne_zero_iff _ inj).2 fun o => r0 (by simpa [o] using (ct n).symm)
  choose γ hγ using fun n => exists_eq_mul_left_of_dvd ((isUnit_of_isSurfaceCohomologyMatrix (j n)).dvd (a := t n ^ (2 * h - 2)))
  obtain ⟨σ, cσ, eσ⟩ := (f4 _ (χ.comp s.toMonoidHom) (u.2.2.1.comp cs) fun y => r1_c1 f1 _).exists
  replace eσ : ∀ y, σ (χ y) = χ (s y) := DFunLike.congr_fun eσ
  have key n (e : SurfacePowerSeriesRing p h →+* ℂ_[p]) (ce : Continuous e) v (hv : e (χ v) ≠ 1) : ∃ A, IsActionOnCohomology (e.toMonoidHom.comp χ) (g n) A ∧ ∀ c, c * LinearMap.det A = LinearMap.trace _ _ A ^ Module.finrank ℂ_[p] (IR.TwistedFirstCohomology (e.toMonoidHom.comp χ)) ↔ c = e (γ n) := by
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (jm _ (tI n)).2 _ _ _ (j n) _ e _ ce rfl (by
      by_contra! o
      exact hv (kl_one f1 e (fun i => by simpa using o i) v))
    exact ⟨A, A1, fun c => by rw [A2, A3, Module.finrank_eq_card_basis B, Fintype.card_fin, ← map_pow, hγ, map_mul, ((isUnit_of_isSurfaceCohomologyMatrix (j n)).map e).mul_left_inj]⟩
  have xq : (χ (x i0) ^ q - 1 : SurfacePowerSeriesRing p h) ≠ 0 := fun o => q0 (by
    have := congrArg (fun f => constantCoeff (pderiv (R := ℤ_[p]) i0 f)) o
    simpa [u.2.2.2, Derivation.leibniz_pow, pderiv_X] using this)
  have fx (n : M) (o : n ∈ ⁅P, P⁆) : σ (γ n.1) = γ n.1 := mul_left_cancel₀ xq (sub_eq_zero.1 (eq_zero_of_finiteOrderPoint_vanishing fun e ⟨ce, _⟩ => by
    rw [← mul_sub, map_mul, mul_eq_zero, or_iff_not_imp_left]
    intro z
    rw [map_sub, sub_eq_zero]
    have zq : e (χ (x i0)) ^ q ≠ 1 := fun o => z (by rw [map_sub, map_pow, o, map_one, sub_self])
    replace z : e (χ (x i0)) ≠ 1 := fun o => zq (by rw [o, one_pow])
    obtain ⟨B, B1, B2⟩ := key n.1 (e.comp σ) (ce.comp cσ) (s.symm (x i0)) (by simpa [eσ] using z)
    obtain ⟨D, D1, D2, D3⟩ := kl_cj' (ψ' := e.toMonoidHom.comp χ) s cs cs' (fun v => by simp [eσ]) B1
    obtain ⟨A, A1, A2⟩ := key n.1 e ce _ z
    obtain rfl := l0_on z D1 A1 fun c b y w => by
      have := H n o (e.toMonoidHom.comp χ) (ce.comp u.2.2.1) (fun o => zq (by simpa using DFunLike.congr_fun o (x i0))) c b _ (l0_cm s.symm.toMonoidHom w)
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
      have g1 (n : M) : (Φ (ev (γ n.1))).snd = 0 := r1_der p1 b1 r0 (ρ.comp M.subtype) ⁅P, P⁆ s4 (fun n m => ⟨tn n.1, _, ge (j n.1) (hγ n.1).symm,
        by rw [p2, l0_dir u f1 (f4 _) s cs hs cσ eσ (fx n m), map_zero]⟩) n _ (ge (j n.1) (hγ n.1).symm)
      have := r1_der p1 b1 r0 ρ M s1 (fun n m => ⟨tn n, _, ge (j n) (hγ n).symm, g1 ⟨n, m⟩⟩) n _ (ge hJ e)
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
theorem analyticQuotientKernelDetects_of (rl : IR.NormalSubgroupsSpanEqually) (b1 : IR.B1) (t3 : IR.T3) : AnalyticQuotientKernelDetects := by
  intro p _ Y D _ _ _ _ κ U e m n τ s P cκ inn ir nt cτ m0 n0 cs eP hl H
  let N : Subgroup D :=
    { carrier := {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ d y) = l y}
      one_mem' l _ y := by rw [map_one]; rfl
      mul_mem' a b l o y := by rw [map_mul]; exact (a l o _).trans (b l o y)
      inv_mem' {d} a l o y := (a l o _).symm.trans (by rw [map_inv, MulAut.apply_inv_self]) }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {d | ∀ l : Y.Q →* Multiplicative ℤ_[p], Continuous l → ∀ y, l (κ d y) = l y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun o => isClosed_iInter fun y => isClosed_eq (o.comp (cκ.comp (Continuous.prodMk_left y))) continuous_const))
  let κ' := κ.comp N.subtype
  have eT : HomologyTrivialStabilizer₂ p (IR.cs κ'.range) ⊤ = HomologyTrivialStabilizer₂ p (IR.cs κ.range) ⊤ := Set.ext fun k => and_congr_left fun o => ⟨by
    rintro ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, c⟩
    exact ⟨_, ⟨_, ⟨d.1, rfl⟩, rfl⟩, c⟩, by
    rintro ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, c⟩
    exact ⟨_, ⟨_, ⟨⟨d, fun l cl y => (congrArg l (c ⟨y, trivial⟩).symm).trans (o (l.comp (⊤ : Subgroup Y.Q).subtype) (cl.comp continuous_subtype_val) ⟨y, trivial⟩)⟩, rfl⟩, rfl⟩, c⟩⟩
  have : Finite (D ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let C : Subgroup D := U.toSubgroup.normalCore
  have cC : IsClosed (C : Set D) := by
    change IsClosed {a : D | ∀ b : D, b * a * b⁻¹ ∈ U.toSubgroup}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => U.isClosed.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  let M : Subgroup N := C.subgroupOf N
  let f : M →* U.toSubgroup := (N.subtype.comp M.subtype).codRestrict _ fun x => Subgroup.normalCore_le _ x.2
  have cf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let s' : MulAut (⊤ : Subgroup Y.Q) := (Subgroup.topEquiv.trans s).trans Subgroup.topEquiv.symm
  have c1 : Continuous s' := (cs.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace (⊤ : Subgroup Y.Q) := isCompact_iff_compactSpace.1 isCompact_univ
  have c2 : Continuous s'.symm := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := s'.toEquiv) c1
  let ι := (MonoidHom.id Y.Q).codRestrict ⊤ fun _ => Subgroup.mem_top _
  have cι : Continuous ι := continuous_id.subtype_mk _
  have K := cocycle_invariant_of_trivial_on_homology rl b1 t3 Y κ' (cκ.comp (continuous_subtype_val.prodMap continuous_id)) (by
    rintro _ ⟨q, rfl⟩
    obtain ⟨d, o⟩ := inn ⟨q, rfl⟩
    exact ⟨⟨d, fun l _ y => by rw [o, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_cancel_comm]⟩, o⟩) (fun d => d.2) ⊤ (fun _ => trivial)
    (by unfold ActsIrreduciblyOnLayer at ir ⊢; rwa [eT]) (by unfold DetectsOrderPTranslations CommutatorTracesDetectTranslation at nt ⊢; rwa [eT]) M (cC.preimage continuous_subtype_val) (m' := C.index) Subgroup.FiniteIndex.index_ne_zero
    (fun g => Subgroup.mem_subgroupOf.2 (Subgroup.pow_index_mem C g.1)) m0 n0 (τ.comp f) (cτ.comp cf) s' _ rfl c1 c2 (fun l cl y => hl (l.comp ι) (cl.comp cι) y.1) fun u w ψ cψ hψ c b y v => by
      have := Subgroup.mem_map_of_mem f w
      rw [Subgroup.map_commutator, MonoidHom.map_closure] at this
      have le : Subgroup.closure (f '' ((· ^ m) '' ((τ.comp f).ker : Set M))) ≤ P := by
        rw [eP]
        refine Subgroup.closure_mono ?_
        rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨f d, hd, (map_pow f d m).symm⟩
      exact H (f u) (Subgroup.commutator_mono le le this) (ψ.comp ι) (cψ.comp cι) (fun o => hψ (MonoidHom.ext fun y => DFunLike.congr_fun o y.1)) (c ∘ ι)
        (mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 b).1.comp cι, fun u v => (mem_continuousTwistedCocycles_iff₂.1 b).2 (ι u) (ι v)⟩) y (l0_cm (⊤ : Subgroup Y.Q).subtype v)
  intro c b y
  exact K (c ∘ Subtype.val) (mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 b).1.comp continuous_subtype_val, fun u v => (mem_continuousTwistedCocycles_iff₂.1 b).2 u.1 v.1⟩) ⟨y, trivial⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1
