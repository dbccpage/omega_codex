import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Irreducibility.ClassesWithoutResidues

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
theorem exists_continuous_mvPowerSeries_substitution₂ {p : ℕ} [Fact p.Prime] {I J : Type} [Finite I] (ζ : I → ℂ_[p]) (l : ∀ i, ‖ζ i - 1‖ < 1) (a : I → MvPowerSeries J ℤ_[p]) (ha : ∀ i, constantCoeff (a i) = 0) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* MvPowerSeries J ℂ_[p], Continuous ev ∧ ∀ i, ev (X i) = C (ζ i) * (1 + map (zC p) (a i)) - 1 := by
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  let φ : ℤ_[p] →+* S := (zC p).codRestrict S fun z => mem_closedBall_zero_iff.2 ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2)
  let z : I → S := fun i => ⟨ζ i - 1, mem_closedBall_zero_iff.2 (l i).le⟩
  have he : HasEval fun i => C (z i + 1) * (1 + map φ (a i)) - 1 := ⟨fun k => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    simpa [ha] using l k)), by simp [Filter.cofinite_eq_bot]⟩
  have c' : Continuous ((C : S →+* MvPowerSeries J S).comp φ) := continuous_C.comp (continuous_padicInt_to_padicComplex₃.subtype_mk _)
  refine ⟨(map S.subtype).comp (eval₂Hom c' he), (continuous_map_of_continuous_ringHom (f := S.subtype) continuous_subtype_val).comp (coe_eval₂Hom c' he ▸ continuous_eval₂ c' he), fun k => ?_⟩
  rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_X, show zC p = S.subtype.comp φ from rfl, map_comp]
  simp [z]
set_option maxHeartbeats 800000 in
theorem condition_of_hypotheses (fx : FX) (jm : FreeFoxMatrixStatement) (kb : FreeFoxMatrixProducts) (f3 : F3) (pb : DualModulesReduction) : IC := by
  intro p _ Q _ _ _ _ _ _ g a₀ G hp pp sf inn hG O h x χ cr u W N J _ _ _ _ _ Z ψ ψ' aT k g1 g2 ⟨m, hm, v₀, n1, n2⟩
  classical
  obtain ⟨f1, f2, fd, -⟩ := fx p Q g a₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨-, k1, kb⟩ := kb p Q g a₀ G hp pp sf inn hG O h x χ cr u
  replace f3 := f3 p Q g a₀ G hp pp sf inn hG O h x χ cr u
  choose A t δ j using fun n => (jm p Q g a₀ G hp pp sf inn hG O h x χ cr u _ (aT n)).1
  replace kb := fun n n' => (kb _ (aT n) _ (aT n')).2 _ _ _ _ _ _ _ _ _ (j n) (j n') (by simpa using j (n * n'))
  have aχ : ∀ n y, χ (Z.a n y) = χ y := fun n y => by rw [← inv_mul_cancel_right (Z.a n y) y, map_mul, (k1 _).2.1.2 fun l o => by simp [(aT n).2 l o], one_mul]
  have ac : ∀ n, Continuous (Z.a n) := fun n => let ⟨_, ⟨c, c1, c3⟩, c2⟩ := (aT n).1; continuous_induced_rng.2 (((hG c c1).comp continuous_subtype_val).congr fun v => (congrFun c3 _).trans (c2 v).symm)
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen u.1).isCompact
  have dn : ∀ {R : Type} [Monoid R] [TopologicalSpace R] [T2Space R] (θ θ' : O →* R), Continuous θ → Continuous θ' → (∀ i, θ (x i) = θ' (x i)) → θ = θ' := fun θ θ' c c' e =>
    DFunLike.coe_injective (c.ext_on (HyperbolicCurves.dense_closure_range_of_proP u.2.1.2 (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ (proP_of_isOpen_subgroup₅ pp u.1))) c' ((Subgroup.closure_le (θ.eqLocus θ')).2 (Set.range_subset_iff.2 e)))
  have fr : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (e : FreePowerSeriesRing p h →+* R) θ o r, Continuous e → e.toMonoidHom.comp χ = θ → r * e (X o) = 1 → ∃ ρ,
      Fr Z.a θ (iP (e ∘ X) o r ∘ₗ LinearMap.funLeft R R x) ρ ∧ ∀ n, ρ n = iQ (e ∘ X) o r ((A n⁻¹).map e) ∧ (ρ n).trace = e (t n⁻¹) := by
    rintro R _ _ _ _ e _ o r c rfl er
    have q := fun n => quotientMatrix_intertwines_and_trace_eq_sub_one (ξ := e ∘ X) er (J := (A n).map e) (funext fun i => (RingHom.map_mulVec e _ _ i).symm.trans (congrArg e (congrFun (kb n n).1 i)))
    have s : ∀ v, ∃ b ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), iP (e ∘ X) o r (b ∘ x) = v := fun v => let ⟨b, w1, w2⟩ := f2 R e c (o.insertNth 0 v); ⟨b, w1, w2 ▸ quotientProjection_insertNth_zero _ o r v⟩
    have w : ∀ n, ∀ b ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), iP (e ∘ X) o r ((b ∘ Z.a n) ∘ x) = _ := fun n b o => (congrArg _ (funext fun i => (j n).1 i R e c b o)).trans ((q n).1 (b ∘ x))
    have mb := character_sub_one_mem_Zc (ψ := e.toMonoidHom.comp χ) (c.comp u.2.2.1)
    have vx : (fun y => e.toMonoidHom.comp χ y - 1) ∘ x = e ∘ X := funext fun i => by simp [u.2.2.2]
    refine ⟨⟨⟨fun n => iQ (e ∘ X) o r ((A n⁻¹).map e), toLin'.injective (LinearMap.ext fun v => ?_)⟩, fun n n' => toLin'.injective (LinearMap.ext fun v => ?_)⟩,
      ⟨c.comp u.2.2.1, s, fun b o => (quotientProjection_eq_zero_iff_smul er _).trans (Submodule.mem_span_singleton.trans (exists_congr fun y => ⟨fun z => vx ▸ congrArg (· ∘ x) z, fun z => funext fun v => ?_⟩)).symm,
        fun n => ⟨fun y => congrArg e (aχ n y), fun b o => ⟨comp_mem_continuousTwistedCocycles₂ (ac n) (map_mul _) (fun y => congrArg e (aχ n y)) o, (w n b o).trans (by simp; rfl)⟩⟩⟩,
      fun n => ⟨rfl, (q _).2.trans (by rw [(j _).2.2.1, map_sub, map_one, AddMonoidHom.map_trace e])⟩⟩
    · obtain ⟨b, o, rfl⟩ := s v
      simpa using (w 1 b o).symm
    · obtain ⟨b, -, rfl⟩ := s v
      simp only [toLin'_apply, ← mulVec_mulVec, ← (q _).1]
      rw [_root_.mul_inv_rev, (kb _ _).2, Matrix.map_mul, mulVec_mulVec]
    · obtain ⟨α, w, -⟩ := f1 v
      rw [w R e c b o, w R e c _ (Submodule.smul_mem _ y mb)]
      exact Finset.sum_congr rfl fun i _ => congrArg _ ((congrArg (y * ·) (congrFun vx i)).trans (congrFun z i))
  obtain ⟨l, cl, hl⟩ := Z.dir
  obtain ⟨f, cf, ef⟩ := exists_padic_power_one_add_X (p := p) ()
  have kf : ∀ v, constantCoeff (f v) = 1 := fun v => by simpa [sub_eq_zero] using X_dvd_iff.1 (tt_pow cf ef v.toAdd).2.1 0 rfl
  have : IsDomain (MvPowerSeries Unit ℂ_[p]) := NoZeroDivisors.to_isDomain _
  let Ψ : Bool → O →* ℂ_[p] := fun s => (bif s then ψ else ψ').comp Z.φ
  let L : Bool → O →* _ := fun s => f.comp (bif s then l else l⁻¹)
  have cΨ : ∀ s, Continuous (Ψ s) ∧ Continuous (L s) := Bool.forall_bool.2 ⟨⟨g2.1.comp Z.con.1, cf.comp cl.inv⟩, g1.1.comp Z.con.1, cf.comp cl⟩
  have nm : ∀ s i, ‖Ψ s (x i) - 1‖ < 1 := fun s i => by
    obtain ⟨e, c, o⟩ := fd ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp (Ψ s)) (TrivSqZeroExt.continuous_inl.comp (cΨ s).1)
    rw [show Ψ s (x i) = klF e (χ (x i)) from congrArg TrivSqZeroExt.fst (DFunLike.congr_fun o _).symm]
    simpa [u.2.2.2] using tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (IsTopologicallyNilpotent.map (φ := klF e) (continuous_fst_eval c) (isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_X i)))
  choose e ce he using fun s => exists_continuous_mvPowerSeries_substitution₂ (J := Unit) _ (nm s) (fun i => L s (x i) - 1) fun i => by simp [L, kf]
  have pe : ∀ s : Bool, ∃ E : _ →+* (MvPowerSeries Unit ℂ_[p]), Continuous E ∧ ∀ i, E (X (i, true)) = e s (X i) ∧ E (X (i, false)) = e (!s) (X i) := fun s =>
    (exists_continuous_mvPowerSeries_substitution₂ (J := Unit) _ (fun q : FreeGeneratorIndex h × Bool => nm (bif q.2 then s else !s) q.1) (fun q => L (bif q.2 then s else !s) (x q.1) - 1) fun i => by simp [L, kf]).imp fun _ w =>
      ⟨w.1, fun i => ⟨(w.2 _).trans (he _ i).symm, (w.2 _).trans (he _ i).symm⟩⟩
  let θ : Bool → O →* (MvPowerSeries Unit ℂ_[p]) := fun s => (C : ℂ_[p] →+* (MvPowerSeries Unit ℂ_[p])).toMonoidHom.comp (Ψ s) * (MvPowerSeries.map (zC p)).toMonoidHom.comp (L s)
  have eθ : ∀ s, (e s).toMonoidHom.comp χ = θ s := fun s => dn _ _ ((ce s).comp u.2.2.1) ((continuous_C.comp (cΨ s).1).mul ((continuous_map_of_continuous_ringHom continuous_padicInt_to_padicComplex₃).comp (cΨ s).2)) fun i => by simp [u.2.2.2, he, θ]
  let c₀ : (MvPowerSeries Unit ℂ_[p]) →+* ℂ_[p] := constantCoeff
  have cc : Continuous c₀ := continuous_constantCoeff _
  have θ0 : ∀ s y, c₀ (θ s y) = Ψ s y := fun s y => by simp [c₀, θ, L, kf]
  have e0 : ∀ s, (c₀.comp (e s)).toMonoidHom.comp χ = Ψ s := fun s => MonoidHom.ext fun y => (congrArg c₀ (DFunLike.congr_fun (eθ s) y)).trans (θ0 s y)
  have kθ : θ true * θ false = 1 := MonoidHom.ext fun y => by
    have a : Ψ true y * Ψ false y = 1 := DFunLike.congr_fun k _
    have b : L true y * L false y = 1 := (map_mul f _ _).symm.trans (by simp)
    simp only [θ, MonoidHom.mul_apply, MonoidHom.comp_apply]
    rw [mul_mul_mul_comm, ← map_mul, ← map_mul, a, b]
    simp
  have pr : ∀ (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] (κ : (MvPowerSeries Unit ℂ_[p]) →+* S) s, Continuous κ → ∀ v ∈ ContinuousTwistedCocycles ((κ.comp (e (!s))).toMonoidHom.comp χ),
      ∀ c ∈ ContinuousTwistedCocycles ((κ.comp (e s)).toMonoidHom.comp χ), ∃ b, IsCupProductPrimitive ((κ.comp (e s)).toMonoidHom.comp χ) v c b := fun S _ _ _ _ κ s cκ v o c o' => by
    obtain ⟨E, c1, c2⟩ := pe s
    refine (f3 S (κ.comp E) _ _ v c 0 (cκ.comp c1) (cκ.comp (ce s)) (cκ.comp (ce _)) (fun i => ⟨congrArg κ (c2 i).1, congrArg κ (c2 i).2⟩) o' o).imp fun b w y z => (w.2.1 y z).trans ?_
    have : e true (χ y) * e false (χ y) = 1 := DFunLike.congr_fun (eθ true ▸ eθ false ▸ kθ :) y
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, show e (!s) (χ y) * e s (χ y) = 1 by cases s; exacts [this, (mul_comm _ _).trans this], map_one, one_mul]
    rfl
  have p0 := fun s => pr _ c₀ s cc
  replace pr := pr _ (.id _) true continuous_id
  simp only [e0] at p0
  simp only [RingHom.id_comp, eθ] at pr
  have : ∀ s, ∃ o r, r * e s (X o) = 1 := fun s => by
    obtain ⟨o, w⟩ := not_forall.1 (mt (dn (Ψ s) 1 (cΨ s).1 continuous_const) fun w => by
      cases s
      exacts [g2.2.1 (MonoidHom.ext (Z.con.2.1.forall.2 (DFunLike.congr_fun w))), g1.2.1 (MonoidHom.ext (Z.con.2.1.forall.2 (DFunLike.congr_fun w)))])
    exact ⟨o, (isUnit_iff_constantCoeff.2 (Ne.isUnit (by simpa [he, L, kf, sub_eq_zero] using w))).exists_left_inv⟩
  choose o r hr using this
  choose ρ F q using fun s => fr (MvPowerSeries Unit ℂ_[p]) _ _ _ _ (ce s) (eθ s) (hr s)
  choose ρ₀ F₀ q₀ using fun s => fr _ _ _ (o s) (c₀ (r s)) (cc.comp (ce s)) (e0 s) ((map_mul c₀ _ _).symm.trans ((congrArg c₀ (hr s)).trans c₀.map_one))
  have rd : ∀ s, (fun n => (ρ s n).map c₀) = ρ₀ s := fun s => funext fun n => by rw [(q s n).1, (q₀ s n).1]; ext; simp [iQ]
  have dz : ∀ s, ∀ c ∈ ContinuousTwistedCocycles (θ s), c₀ ∘ c ∈ ContinuousTwistedCocycles (Ψ s) := fun s c w => mem_Zc_iff_continuous_cocycle.2 ⟨cc.comp (mem_Zc_iff_continuous_cocycle.1 w).1, fun _ _ => by simp [(mem_Zc_iff_continuous_cocycle.1 w).2, θ0]⟩
  have lf : ∀ s, ∀ z ∈ ContinuousTwistedCocycles (Ψ s), ∀ v, c₀ ∘ v = iP _ (o s) (c₀ (r s)) (z ∘ x) → ∃ c ∈ ContinuousTwistedCocycles (θ s), iP _ (o s) (r s) (c ∘ x) = v ∧ c₀ ∘ c = z := fun s z w v y => by
    obtain ⟨c, c1, rfl⟩ := (F s).2.1 v
    obtain ⟨b, c2⟩ := Submodule.mem_span_singleton.1 (((F₀ s).2.2.1 _ (sub_mem w (dz s c c1))).1 (by rw [map_sub, sub_eq_zero]; exact y.symm.trans (funext fun i => by simp [iP])))
    have := Submodule.smul_mem _ (C b) (character_sub_one_mem_Zc (F s).1)
    exact ⟨_, add_mem c1 this, (map_add (_ ∘ₗ LinearMap.funLeft (MvPowerSeries Unit ℂ_[p]) (MvPowerSeries Unit ℂ_[p]) x) _ _).trans (add_eq_left.2 (((F s).2.2.1 _ this).2 (Submodule.mem_span_singleton.2 ⟨_, rfl⟩))),
      funext fun y => by simpa [θ0, eq_sub_iff_add_eq', show c₀ (C b) = b from rfl] using congrFun c2 y⟩
  have : ∀ i, ∃ n : (MvPowerSeries Unit ℂ_[p]), n * (θ true (Z.y i) - 1) = X () ∧ (Z.φ (Z.y i) = 1 ∨ ∃ n', n = X () * n' ∧ n' * (θ true (Z.y i) - 1) = 1) := fun i => by
    by_cases w : Z.φ (Z.y i) = 1
    · obtain ⟨d1, ⟨d, d2⟩, -⟩ := tt_pow cf ef (l (Z.y i)).toAdd
      rw [ofAdd_toAdd] at d1 d2
      have : constantCoeff d = (l (Z.y i)).toAdd := by simpa [sub_eq_iff_eq_add.1 d2, pderiv_X] using congrArg constantCoeff d1
      obtain ⟨n, hn⟩ := (isUnit_iff_constantCoeff (φ := MvPowerSeries.map (zC p) d).2 (Ne.isUnit fun z => hl i w (by
        rwa [constantCoeff_map, this, ← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at z))).exists_left_inv
      exact ⟨n, by simp [θ, Ψ, L, w, sub_eq_iff_eq_add.1 d2, mul_left_comm n, hn], .inl w⟩
    · obtain ⟨n, hn⟩ := (isUnit_iff_constantCoeff (φ := θ true (Z.y i) - 1).2 (Ne.isUnit fun z => w ((g1.2.2.2.2 i).1 ((θ0 true _).symm.trans (by simpa [sub_eq_zero] using z))))).exists_left_inv
      exact ⟨_, by rw [mul_assoc, hn, mul_one], .inr ⟨n, rfl, hn⟩⟩
  choose n hn hn' using this
  have x0 : (X () : (MvPowerSeries Unit ℂ_[p])) ≠ 0 := PowerSeries.X_ne_zero
  obtain ⟨B, B1, B2⟩ := exists_invariant_bilinear_form_matrix (Z.sum (MvPowerSeries Unit ℂ_[p])) Z.per kθ (F true) (F false) pr x0 hn
  obtain ⟨z', z1, z2⟩ := exists_mem_Zc_not_mem_Bc_of_Ge Z g2
  obtain ⟨y, y1, y2⟩ := sum_residues_ne_zero_of_cupProductPrimitive_key Z k g1 g2 (p0 true) hm (fun w => let ⟨d, d1, d2⟩ := Z.des ψ m hm w; n2 (by rw [d2, Function.comp_apply, n1, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 d1).2])) z1 z2
  replace y1 := y1 m hm
  obtain ⟨z, z3, z4⟩ := Z.des ψ _ (sub_mem (((F₀ true).2.2.2 y).2 m hm).1 hm) y1
  rw [z4] at y1 y2
  let K := FractionRing (MvPowerSeries Unit ℂ_[p])
  have top := pb ℂ_[p] K N h (ρ true) (ρ false) B _ _ B1 (fun w => ⟨(rd true).symm ▸ vecMulVec_mem_span_range_no_residues Z k g1 g2 (p0 true) (F₀ true) z3 w, (rd false).symm ▸ vecMulVec_mem_span_range_no_residues Z ((mul_comm _ _).trans k) g2 g1 (p0 false) (F₀ false) z1 w⟩)
    fun v v' w w' b0 => by
      obtain ⟨c, c1, rfl, c2⟩ := lf true _ (comp_mem_continuousTwistedCocycles Z z3) v w
      obtain ⟨d, d1, rfl, d2⟩ := lf false _ (comp_mem_continuousTwistedCocycles Z z1) v' w'
      obtain ⟨b, hb⟩ := pr d d1 c c1
      have : ∀ i, ∃ s, n i * iT (θ true) d c b (Z.y i) = X () * s ∧ c₀ s = i0 (Ψ true) (c₀ ∘ d) (c₀ ∘ c) (c₀ ∘ b) (Z.y i) := fun i => by
        rcases hn' i with w | ⟨s, s1, s2⟩
        · obtain ⟨s, hs⟩ := PowerSeries.X_dvd_iff.2 ((congrFun d2 (Z.y i)).trans (by rw [Function.comp_apply, w, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 z1).2]))
          replace hs : d (Z.y i) = X () * s := hs
          refine ⟨b (Z.y i) - n i * s * θ true (Z.y i) * c (Z.y i), by rw [iT, hs]; linear_combination b (Z.y i) * hn i, ?_⟩
          simp [i0, show c₀ (c (Z.y i)) = 0 from (congrFun c2 _).trans (y1 i w)]
        · replace s2 := congrArg c₀ s2
          simp only [map_mul, map_sub, map_one, θ0] at s2
          refine ⟨s * iT (θ true) d c b (Z.y i), by rw [s1, mul_assoc], ?_⟩
          simp only [i0, iT, map_mul, map_sub, map_one, θ0, Function.comp_apply, ← eq_inv_of_mul_eq_one_left s2]
          linear_combination c₀ (b (Z.y i)) * s2
      choose s s1 s2 using this
      rw [← c2, ← d2] at y2
      refine y2 (c₀ ∘ b) (fun a a' => by simp only [Function.comp_apply, hb a a', map_add, map_mul c₀, θ0]; rfl) ((Finset.sum_congr rfl fun i _ => (s2 i).symm).trans ?_)
      rw [← map_sum, (mul_eq_zero.1 ((Finset.mul_sum _ _ _).trans ((Finset.sum_congr rfl fun i _ => (s1 i).symm).trans ((B2 d d1 c c1 b hb).symm.trans b0)))).resolve_left x0, map_zero]
  let ι := algebraMap (MvPowerSeries Unit ℂ_[p]) K
  obtain ⟨T, T1, T2⟩ := (span_top_iff_trace_gram_det_ne_zero (S := Set.range fun n => toLin' ((ρ true n).map ι)) (Module.finrank_fin_fun K)).1 (by
    have := congrArg (Submodule.map (toLin' (R := K) (m := Fin h) (n := Fin h)).toLinearMap) top
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this)
  choose κ hκ using T1
  refine ⟨fun i => Z.a (κ i)⁻¹, .of fun i i' => t (κ i' * κ i)⁻¹, fun i => aT _, fun i i' => ⟨_, _, by simpa using j (κ i' * κ i)⁻¹⟩, fun w => T2 ?_⟩
  rw [← map_zero (ι.comp (e true)), ← w, RingHom.map_det]
  congr 1
  ext i i'
  rw [of_apply, ← hκ, ← hκ, Module.End.mul_eq_comp, ← toLin'_mul, trace_toLin'_eq, ← Matrix.map_mul, ← map_mul, ← AddMonoidHom.map_trace ι, (q true _).2]
  rfl
end ProPGrothendieck.IR.LogKillsPowerClasses
