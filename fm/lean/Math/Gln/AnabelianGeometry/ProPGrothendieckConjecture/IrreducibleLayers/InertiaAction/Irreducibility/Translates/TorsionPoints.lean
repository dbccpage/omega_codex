import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Invariants.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.AbelianQuotient.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.CyclotomicIntegers

noncomputable section
namespace ProPGrothendieck.IR.LogKillsPowerClasses
open Matrix Module MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem padicInt_to_padicComplex_injective₂ {p : ℕ} [Fact p.Prime] : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem sum_translates_ne_zero_at_torsion_point {p : ℕ} [Fact p.Prime] {I J : Type} [Finite I] [Fintype J] {n : ℕ} (z : J → I → ℂ_[p]) (hz : ∀ j i, z j i ^ p ^ n = 1) (ev : J → MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℂ_[p])
    (ce : ∀ j, Continuous (ev j)) (he : ∀ j i, ev j (1 + X i) = C (z j i) * (1 + X i)) (c : J → ℂ_[p]) {t g : MvPowerSeries I ℤ_[p]} (g0 : g ≠ 0) (h : ∑ j, C (c j) * ev j t ≠ 0) :
    ∃ e : MvPowerSeries I ℤ_[p] →+* ℂ_[p], Continuous e ∧ (∃ m : ℕ, ∀ i, (1 + e (X i)) ^ p ^ m = 1) ∧ e g ≠ 0 ∧ ∀ e' : J → MvPowerSeries I ℤ_[p] →+* ℂ_[p], (∀ j, Continuous (e' j)) →
      (∀ j i, e' j (1 + X i) = z j i * e (1 + X i)) → ∑ j, c j * e' j t ≠ 0 := by
  classical
  have := NeZero.mk (pow_ne_zero n (NeZero.ne p))
  have := Fintype.ofFinite (rootsOfUnity (p ^ n) ℂ_[p])
  choose f hf using fun j => t2_dec (fun i => rootsOfUnity.mkOfPowEq _ (hz j i)) t
  let ι : rootsOfUnity (p ^ n) ℂ_[p] →* ℂ_[p] := (Units.coeHom _).comp (Subgroup.subtype _)
  by_contra! u
  have k := seriesVanishingAtTorsionPoints_holds p I (J × rootsOfUnity (p ^ n) ℂ_[p]) (fun w => f w.1 w.2 * g) (fun w => c w.1 * ι w.2) fun e a b => by
    by_cases o : e g = 0
    · simp [o]
    obtain ⟨e', a', b', s⟩ := u e a b o
    simp only [fun j => hf j _ e (e' j) ι a (a' j) (b' j)] at s
    rw [← zero_mul (e g), ← s, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
  have cz : Continuous (map (σ := I) (zC p)) := continuous_pi fun d => SurfaceActionWeightCriterion.continuous_zC.comp (continuous_coeff ℤ_[p] d)
  refine mul_ne_zero h (fun o => g0 (ext fun d => padicInt_to_padicComplex_injective₂ ((congrArg (coeff d) o).trans (by simp))) : map (zC p) g ≠ 0) (ext fun d => ?_)
  simp only [fun j => hf j _ (map (zC p)) (ev j) (C.toMonoidHom.comp ι) cz (ce j) fun i => by rw [he, map_add, map_one, map_X]; rfl]
  rw [map_zero, ← k d, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, ← map_mul (map (zC p)), map_sum, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, coeff_C_mul, coeff_map]
theorem s0_r1 : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Q) e (τ : E →* Matrix (Fin e) (Fin e) ℤ_[p]) (O : Subgroup Q) h (x : _ → O) (χ : O →* SurfacePowerSeriesRing p h),
    Continuous τ → (Continuous fun z : E × Q => κ z.1 z.2) → G = κ.range → IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → ActsIrreduciblyOnLayer p (cs G) O → SurfaceGramDetNeZero (cs (τ.ker.map κ)) x χ ∧ SurfaceGramDetNeZero (cs ⁅τ.ker.map κ, τ.ker.map κ⁆) x χ := by
  intro p _ Q _ _ _ _ _ _ g₀ a₀ b₀ G hp pp sf inn hG E _ _ _ _ κ _ τ O h x χ cτ cκ eG cr u ir
  classical
  obtain ⟨-, f2, -⟩ := foxVectorStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u
  have jm := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u
  obtain ⟨kk, tt, g1, g2, g3⟩ := (gi_of foxVectorStatement_holds (foxMatrixStatement_of_foxVector foxVectorStatement_holds) seriesVanishingAtTorsionPoints_holds p Q g₀ a₀ b₀ G hp pp sf inn hG O h x χ cr u).1 ir
  obtain ⟨g, cg, eg⟩ := r1_res κ cκ cr
  have kG e : κ e ∈ G := eG ▸ ⟨e, rfl⟩
  let N : Subgroup E :=
    { carrier := {e | ∀ y, χ (g e y) = χ y}
      one_mem' y := by rw [map_one]; rfl
      mul_mem' a b y := by rw [map_mul]; exact (a _).trans (b y)
      inv_mem' {e} a y := (a _).symm.trans (congrArg χ (Subtype.ext (by simp [eg]))) }
  have : CompactSpace N := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    change IsClosed {e | ∀ y, χ (g e y) = χ y}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (u.2.2.1.comp (cg.comp (Continuous.prodMk_left y))) continuous_const))
  have tI (n : N) (G' : Subgroup (MulAut Q)) (m : κ n ∈ G') : ⇑(g n) ∈ HomologyTrivialStabilizer₂ p (cs G') O := ⟨⟨_, ⟨_, m, rfl⟩, eg n⟩, fun l o y => by
    have := (k1 (g n y * y⁻¹)).2.1.1 (by rw [map_mul, n.2, ← map_mul, mul_inv_cancel, map_one]) l o
    rwa [map_mul, map_inv, mul_inv_eq_one] at this⟩
  have tO k (m : k ∈ HomologyTrivialStabilizer₂ p (cs G) O) : ∃ n : N, k = g n := by
    obtain ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ := m
    obtain ⟨e, rfl⟩ := eG.le c1
    obtain rfl : k = g e := funext fun y => Subtype.ext ((c2 y).trans (eg e y).symm)
    refine ⟨⟨e, fun v => ?_⟩, rfl⟩
    rw [← inv_mul_cancel_right (g e v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  let R := MvPowerSeries (Fin h ⊕ Fin h) ℚ_[p]
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  let K := FractionRing R
  let φ : SurfacePowerSeriesRing p h →+* R := MvPowerSeries.map PadicInt.Coe.ringHom
  have cφ : Continuous φ := continuous_pi fun d => continuous_subtype_val.comp (continuous_coeff ℤ_[p] d)
  let ev := (algebraMap R K).comp φ
  have inj : Function.Injective ev := (IsFractionRing.injective R K).comp fun f f' e => MvPowerSeries.ext fun d => Subtype.ext (congrArg (coeff d) e)
  choose J t δ j using fun n : N => (jm _ (tI n G (kG n))).1
  obtain ⟨ρ, d, a, d0, ha, ca, tr⟩ := r1_rep K u (.inl ⟨0, by omega⟩) cφ rfl (f2 R φ cφ) (g.comp N.subtype) (cg.comp (continuous_subtype_val.prodMap continuous_id)) (fun n => n.2)
    fun n => ⟨_, _, _, j n⟩
  replace tr : ∀ (n : N) J t δ, IsSurfaceCohomologyMatrix x χ (g n) J t δ → (ρ n).trace = ev t ∧ (ρ n).det = ev δ := tr
  have gm (n m : N) : ⇑(g n) ∘ g m = g (n * m : N) := by rw [Subgroup.coe_mul, map_mul]; rfl
  have gr {k : Fin ((2 * h - 2) ^ 2) → N} {t : Matrix _ _ (SurfacePowerSeriesRing p h)} (j : ∀ i l, ∃ J δ, IsSurfaceCohomologyMatrix x χ (g (k i) ∘ g (k l)) J (t i l) δ) : (of fun i l => (ρ (k i) * ρ (k l)).trace).det = ev t.det := by
    rw [RingHom.map_det]
    congr 1
    ext i l
    obtain ⟨_, _, c⟩ := j i l
    rw [of_apply, ← map_mul]
    exact (tr _ _ _ _ (gm _ _ ▸ c)).1
  choose k hk using fun i => tO _ (g1 i)
  obtain rfl : kk = fun i => ⇑(g (k i)) := funext hk
  have g4 := (gr g2).trans_ne ((map_ne_zero_iff _ inj).2 g3)
  have gs (S : Subgroup N) (G' : Subgroup (MulAut Q)) (m : ∀ n ∈ S, κ n ∈ G') (sp : Submodule.span K (ρ '' S) = ⊤) : SurfaceGramDetNeZero (cs G') x χ := by
    obtain ⟨B, c, e⟩ := exists_gram_det_ne_zero_of_mem_span ((LinearMap.mul K _).compr₂ (traceLinearMap _ K K)) (ρ '' S) ⟨_, 1, S.one_mem, rfl⟩ (by simp [Module.finrank_matrix, sq]) (fun i => ρ (k i)) (fun _ => sp.ge trivial) g4
    choose k' c c' using c
    obtain rfl : B = fun i => ρ (k' i) := (funext c').symm
    have j' i l : ∃ J δ, IsSurfaceCohomologyMatrix x χ (g (k' i) ∘ g (k' l)) J ((of fun i l => t (k' i * k' l)) i l) δ := ⟨_, _, gm _ _ ▸ j _⟩
    exact ⟨fun i => g (k' i), _, fun i => tI _ _ (m _ (c i)), j', fun z => e ((gr j').trans ((congrArg ev z).trans (map_zero _)))⟩
  let S := (τ.comp N.subtype).ker
  have sM n (m : n ∈ S) : κ n ∈ τ.ker.map κ := ⟨_, m, rfl⟩
  have s1 := normalSubgroupsSpanEqually_holds p _ K N _ ρ d a S hp d0 ha (span_eq_top_of_trace_gram_det_ne_zero ρ k g4) (.inr ⟨_, inferInstance, inferInstance, _, _, cτ.comp continuous_subtype_val, rfl, ca⟩)
  have s2 := normalSubgroupsSpanEqually_holds p _ K S _ (ρ.comp S.subtype) d (fun n => a n) _ hp d0 (fun n => ha n) (by rw [← s1, Set.image_eq_range]; rfl) (.inl rfl)
  refine ⟨gs S _ sM s1, gs ((commutator S).map S.subtype) _ (fun n m => ?_) (by rw [← s2, Subgroup.coe_map, Set.image_image]; rfl)⟩
  · rw [Subgroup.map_subtype_commutator] at m
    have := Subgroup.mem_map_of_mem (κ.comp N.subtype) m
    rw [Subgroup.map_commutator] at this
    have le : S.map (κ.comp N.subtype) ≤ τ.ker.map κ := Subgroup.map_le_iff_le_comap.2 sM
    exact Subgroup.commutator_mono le le this
theorem stable_eq_twistedCoboundaries_or_cocycles : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ H ≤ G, ∀ (O : Subgroup Q) h (x : _ → O) (χ : O →* SurfacePowerSeriesRing p h) (Y : Finset O), IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → SurfaceGramDetNeZero (cs H) x χ → (∀ y ∈ Y, ∃ l : Q → ℤ_[p], IsZeroExtendedHom O l ∧ l y ≠ 0) →
    ∃ ψ ψ' : O →* ℂ_[p], Continuous ψ ∧ ψ * ψ' = 1 ∧ (∀ y ∈ Y, ψ y ≠ 1) ∧ ∀ φ, φ = ψ ∨ φ = ψ' → 2 ≤ finrank ℂ_[p] (TwistedFirstCohomology φ) ∧ ∀ W, TwistedCoboundaries φ ≤ W → W ≤ ContinuousTwistedCocycles φ → (∀ k ∈ HomologyTrivialStabilizer₂ p (cs H) O, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries φ ∨ W = ContinuousTwistedCocycles φ := by
  rintro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG H le O h x χ Y cr u ⟨k, t, hk, ht, h0⟩ hY
  classical
  obtain ⟨f1, -, -, f4⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  have jm := fun k (m : k ∈ HomologyTrivialStabilizer₂ p (cs H) O) => foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u k ⟨m.1.imp fun _ o => ⟨Set.image_mono le o.1, o.2⟩, m.2⟩
  let i : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have iw : ∀ (ev : SurfacePowerSeriesRing p h →+* ℂ_[p]) ψ, Continuous ev → ψ = ev.toMonoidHom.comp χ → ev (X i * t.det) ≠ 0 → 2 ≤ finrank ℂ_[p] (TwistedFirstCohomology ψ) ∧
      ∀ W, TwistedCoboundaries ψ ≤ W → W ≤ ContinuousTwistedCocycles ψ → (∀ k ∈ HomologyTrivialStabilizer₂ p (cs H) O, ∀ c ∈ W, c ∘ k ∈ W) → W = TwistedCoboundaries ψ ∨ W = ContinuousTwistedCocycles ψ := by
    intro ev ψ c e n
    rw [map_mul, mul_ne_zero_iff] at n
    have w : ∃ i, IsUnit (ev (X i)) := ⟨i, n.1.isUnit⟩
    have on : ∀ k ∈ HomologyTrivialStabilizer₂ p (cs H) O, ∃ A, IsActionOnCohomology ψ k A := fun k hk => by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm k hk
      exact (r J t δ j _ ev ψ c e w).2.imp fun _ s => s.1
    obtain ⟨β⟩ : Nonempty (Basis (Fin (2 * h - 2)) ℂ_[p] (TwistedFirstCohomology ψ)) := by
      obtain ⟨⟨J, t, δ, j⟩, r⟩ := jm id gi_id
      exact (r J t δ j _ ev ψ c e w).1
    have := Module.Finite.of_basis β
    have d : finrank ℂ_[p] (TwistedFirstCohomology ψ) = 2 * h - 2 := by rw [finrank_eq_card_basis β, Fintype.card_fin]
    rw [gi_sub (twistedCoboundaries_le_cocycles (e ▸ c.comp u.2.2.1)) on]
    choose A o using fun i => on _ (hk i)
    refine ⟨by omega, irreducible_of_span_end_eq_top ((span_top_iff_trace_gram_det_ne_zero d).2 ⟨A, fun i => ⟨_, hk i, o i⟩, ?_⟩)⟩
    convert n.2
    rw [RingHom.map_det]
    congr 1
    ext i j
    obtain ⟨J, δ, s⟩ := ht i j
    obtain ⟨B, o', s, -⟩ := ((jm _ (gi_comp (hk i) (hk j))).2 J _ δ s _ ev ψ c e w).2
    rwa [gi_uniq o' (gi_mul (o i) (o j))] at s
  obtain ⟨ι, ⟨cι, eι⟩, -⟩ := f4 _ ⟨⟨fun y => χ y⁻¹, by simp⟩, fun y z => by simp [mul_comm]⟩ (u.2.2.1.comp continuous_inv) fun y => r1_c1 f1 _
  replace eι : ∀ y, ι (χ y) = χ y⁻¹ := DFunLike.congr_fun eι
  have ii : ι.comp ι = .id _ := continuous_eval_mvPowerSeries_ext (cι.comp cι) continuous_id fun j => by
    rw [← add_sub_cancel_left 1 (X j), ← u.2.2.2]
    simp [eι]
  have n0 : X i * t.det ≠ 0 := mul_ne_zero (fun z => by simpa using congrArg (coeff (R := ℤ_[p]) (Finsupp.single i 1)) z) h0
  obtain ⟨e, c, n⟩ : ∃ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e ∧ e (X i * t.det * ι (X i * t.det) * ∏ y ∈ Y, (χ y - 1)) ≠ 0 := by
    by_contra! w
    refine mul_ne_zero (mul_ne_zero n0 fun o => n0 ((DFunLike.congr_fun ii _).symm.trans ((congrArg ι o).trans (map_zero ι)))) (Finset.prod_ne_zero_iff (s := Y) (f := fun y => χ y - 1) |>.2 fun y m o => ?_) (ext fun d => padicInt_to_padicComplex_injective₂ ?_)
    · obtain ⟨l, l1, l2⟩ := hY y m
      exact l2 (padicInt_to_padicComplex_injective₂ (((k1 y).2.2.1 (sub_eq_zero.1 o) (zC p ∘ l) ⟨SurfaceActionWeightCriterion.continuous_zC.comp l1.1, fun y s => by simp [l1.2.1 y s], fun y s z s' => by simp [l1.2.2 y s z s']⟩).trans (map_zero _).symm))
    · have := seriesVanishingAtTorsionPoints_holds p _ Unit (fun _ => X i * t.det * ι (X i * t.det) * ∏ y ∈ Y, (χ y - 1)) (fun _ => 1) (fun ev c _ => by rw [Fintype.sum_unique, w ev c, mul_zero]) d
      rw [Fintype.sum_unique, one_mul] at this
      exact this.trans (by simp)
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at n
  refine ⟨e.toMonoidHom.comp χ, (e.comp ι).toMonoidHom.comp χ, c.comp u.2.2.1, MonoidHom.ext fun y => ?_, fun y m o => n.2 y m (by rw [map_sub, map_one, sub_eq_zero]; exact o), ?_⟩
  · change e (χ y) * e (ι (χ y)) = 1
    rw [eι, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  · rintro _ (rfl | rfl)
    exacts [iw e _ c rfl n.1.1, iw (e.comp ι) _ (c.comp cι) rfl n.1.2]
end ProPGrothendieck.IR.LogKillsPowerClasses
