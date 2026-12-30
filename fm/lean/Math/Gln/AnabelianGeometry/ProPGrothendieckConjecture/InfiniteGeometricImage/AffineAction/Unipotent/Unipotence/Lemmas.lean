import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Unipotence.CongruenceMatrices
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Unipotence.SecondJet
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.RootsOnCover.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.LogarithmConvergence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.SO.A.U.W
open Filter Topology Matrix Module Polynomial Submodule ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.F ProPGrothendieck.SO.C
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) (U : Subgroup Y.Q)
def UnipotenceGeneratorWeights (c : ℕ) (T : ℂ_[p] → Prop) : Prop := ∃ L : List ℂ_[p], (∀ κ ∈ L, T κ) ∧ ∀ k ∈ G, ∃ (a : G × G →₀ ℂ_[p]) (b : U →₀ ℂ_[p]), ∀ f : Y.Q → ℂ_[p], Continuous f → (∀ y ∉ U, f y = 0) → (∀ l : List Y.Q, l.length = c → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l f = 0) →
  L.foldr (fun κ A => br A (lg s) - κ • A) (lg k) f = (a.sum fun z c => c • br (lg z.1.1) (lg z.2.1) f) + b.sum fun q c => c • lg (MulAut.conj q.1) f
set_option maxHeartbeats 400000 in
theorem rw_c (cp : IsCompactOverInner G) (vu : IsVirtuallyUnipotentOnLayers G) (sm : ∀ k ∈ G, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (ss : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) (nm : s ∈ Subgroup.normalizer (G : Set _)) (cr : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup U) (rh : ∀ D ≤ G, ∀ B, IsSaturatedLatticePreimage U B → B ≠ U → (∀ k ∈ D, Kb U k B ∧ ∃ N, IsUnipotentLogarithm U k N) →
      ∃ (r n : ℕ) (c : D → Fin r → U), n ≠ 0 ∧ ∀ k, SO.U.HasRootsOnCharacters U k.1 B (c k) ∧ (∀ k' i, ((c k i * c k' i)⁻¹ * c (k * k') i).1 ∈ B) ∧
        ∀ σ ∈ Subgroup.normalizer (D : Set (MulAut Y.Q)), Continuous σ → (∀ y, σ y ∈ B ↔ y ∈ B) → ∀ (k' : D) i, k' = σ ^ n * k * (σ ^ n)⁻¹ → ((σ ^ n) (c k i))⁻¹ * c k' i ∈ B)
    (T y l γ) (g : UnipotenceGeneratorWeights G s U 3 T) (rd : IsRootDifference G U y) (hl : IsZeroExtendedHom U l) (l0 : ∀ t ∈ G, lg t l = 0) (w : HasGeneralizedWeight s γ l) (ly : l y ≠ 0) : T γ := by
  classical
  obtain ⟨L, tL, g⟩ := g
  obtain ⟨t, tG, r₀, c₀, i₀, j₀, -, kt, rt, rfl⟩ := rd
  obtain ⟨i0, E, _, _, _, _, ι, ct, rfl⟩ := cp
  have st := rk_st (D := ι.range) (U := U)
  have sB : ∀ σ ∈ Subgroup.normalizer (ι.range : Set (MulAut Y.Q)), Continuous σ → ∀ y ∈ SaturatedLogarithmImage ι.range U, σ y ∈ SaturatedLogarithmImage ι.range U := fun σ n c y m => mem_saturatedLogarithmImage_iff.2 ⟨cr.2 _ c _ (mem_saturatedLogarithmImage_iff.1 m).1, fun l a b => (mem_saturatedLogarithmImage_iff.1 m).2 _ (isForm_comp_of_isOpenInvariant a c (Ke_of_Cr cr c)) fun t u =>
    _root_.funext fun z => Eq.trans (by simp [lg, conj_pow]) (congrFun (b _ ((n t).1 u)) (σ z))⟩
  have kb := fun k (m : k ∈ ι.range) => trivialMod_saturatedLogarithmImage m (sm k m).1 (Ke_of_Cr cr (sm k m).1)
  replace l0 := fun y (m : y ∈ SaturatedLogarithmImage ι.range U) => (mem_saturatedLogarithmImage_iff.1 m).2 l hl l0
  generalize SaturatedLogarithmImage ι.range U = B at *
  obtain ⟨_, x, b, -, bs⟩ := exists_surface_generators_dual_basis Y cr.1
  let μ : continuousAutSubgroup Y →* _ := (PadicInt.toZModPow 2).mapMatrix.toMonoidHom.comp ⟨⟨fun e => mx b _ e.1, bs.one⟩, fun e _ => bs.mul e.2 (Ke_of_Cr cr e.2) _⟩
  let j : E →* continuousAutSubgroup Y := ι.codRestrict _ fun e => (sm _ ⟨e, rfl⟩).1
  let P := (μ.comp j).ker
  have oP : IsOpen (P : Set E) := (isOpen_discrete {1}).preimage (continuous_matrix fun u v => (MeasureValuedCocycles.isLocallyConstant_toZModPow₉ 2).continuous.comp ((bs.1 u).1.1.comp (ct.comp (.prodMk_left _))))
  have : CompactSpace P := isCompact_iff_compactSpace.1 (P.isClosed_of_isOpen oP).isCompact
  have := P.quotient_finite_of_isOpen oP
  have N0 := P.index_ne_zero_of_finite
  have un : ∀ e ∈ P, ∃ N, IsUnipotentLogarithm U (ι e) N := fun e m => (vu _ ⟨e, rfl⟩ U cr).elim fun n h => (SO.U.exists_lg_iff_isNilpotent_mx_sub_one bs cr (j e).2).2 (isNilpotent_sub_one_of_pow_of_congr_one_sq m h.1 (bs.pow (j e).2 (Ke_of_Cr cr (j e).2) n ▸ (SO.U.exists_lg_iff_isNilpotent_mx_sub_one bs cr (j e ^ n).2).1 h.2))
  replace kb := fun e m => kb _ ⟨e, rfl⟩ (un e m)
  have yB : (c₀ i₀ * (c₀ j₀)⁻¹).1 ∉ B := mt (l0 _) ly
  obtain ⟨r, n, c, n0, h⟩ := rh (P.map ι) (P.map_le_range ι) B st (fun e => yB (e.ge (Subtype.prop _))) (by rintro _ ⟨e, m, rfl⟩; exact ⟨kb e m, un e m⟩)
  let f : P →* P.map ι := ι.subgroupMap P
  obtain ⟨t, rfl⟩ := tG
  let π : E → P := fun e => ⟨_, P.pow_index_mem e⟩
  have m₀ := exists_mul_inv_mem_of_liesOverRationalPointOutside cr.1 st (kb _ (π t).2) (by simpa [π] using liesOverRationalPointOutside_pow_mul_conj cr.1 kt rt P.index 1) (h (f (π t))).1 yB
  obtain ⟨i, hi⟩ := m₀ i₀
  obtain ⟨i', hj⟩ := m₀ j₀
  let W := {l : Y.Q → ℂ_[p] | IsZeroExtendedHom U l ∧ ∀ y ∈ B, l y = 0}
  have w1 : ∀ l ∈ W, ∀ u v : U, (u * v⁻¹).1 ∈ B → l u = l v := fun l m u v o => sub_eq_zero.1 (by rw [← m.2 _ o, Subgroup.coe_mul, m.1.2.2 _ u.2 _ v⁻¹.2, Subgroup.coe_inv, form_apply_inv m.1 v.2, sub_eq_add_neg])
  have w2 : ∀ l ∈ W, ∀ u ∈ U, ∀ v : U, u⁻¹ * v ∈ B → l v = l u := fun l m u a v o => by rw [← mul_inv_cancel_left u v, m.1.2.2 _ a _ (mul_mem (inv_mem a) v.2), m.2 _ o, add_zero]
  obtain ⟨d, ρ, F, f1, f2, f3⟩ := rw_rep cr
  let β := (algebraMap ℚ_[p] ℂ_[p]).mapMatrix.toMonoidHom.comp ρ
  have t1 : ∀ e : continuousAutSubgroup Y, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ e.1 → Tendsto (fun k : ℕ => ρ e⁻¹ ^ p ^ k) atTop (𝓝 1) := fun e o => by simpa only [map_pow, map_one] using f2 atTop (fun k => e⁻¹ ^ p ^ k) 1 (by simpa using tendsto_aut_pow_apply (proP_surfaceGroup Y) Y.sf o)
  have cv : ∀ e : continuousAutSubgroup Y, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ e.1 → logarithmConverges (β e⁻¹) := fun e o => (exists_tendsto_baseChange_logarithm (t1 e o)).elim fun A a => by rwa [← hasPrimePowerDerivative.lm a] at a
  have ac : ∀ e : continuousAutSubgroup Y, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ e.1 → ∀ x, F (lm p (β e⁻¹) *ᵥ x) = lg e.1 (F x) := fun e o x => _root_.funext fun y => (Tendsto.limUnder_eq ((((LinearMap.proj y ∘ₗ F ∘ₗ (mulVecBilin ℂ_[p] ℂ_[p]).flip x).continuous_of_finiteDimensional.tendsto _).comp
    (cv e o)).congr fun k => by
      rw [Function.comp, map_smul, map_sub, ← map_pow, inv_pow]
      exact congrArg (_ * ·) (congrArg₂ (· - ·) (congrFun ((f1 x).2.2.2 (e ^ p ^ k)) y) (congrArg (F · y) (one_mulVec x))))).symm
  have cj : ∀ e, logarithmConverges (β (j e)) := fun e => inv_inv (j e) ▸ cv (j e)⁻¹ (sm _ (inv_mem ⟨e, rfl⟩))
  have := fun l : Y.Q → ℂ_[p] => FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range fun u => l (x u))
  choose! Λ hΛ using fun l (m : l ∈ W) => (isCompact_univ.exists_bound_of_continuousOn m.1.1.continuousOn).elim fun C o => rw_lc (ρ := ρ.comp (j.comp P.subtype)) (continuous_iff_continuousAt.2 fun e => f2 _ _ _ fun y =>
      ((ct.comp (continuous_subtype_val.inv.prodMk (continuous_const (y := y)))).congr fun e => DFunLike.congr_fun (map_inv ι e.1) y).tendsto e) (fun e => by simpa using t1 (j e)⁻¹ (sm _ (inv_mem ⟨e, rfl⟩))) (δ := fun e => l (c (f e) i) - l (c (f e) i'))
    (fun e e' => by simp only [map_mul, fun i => w2 l m _ (Subtype.prop _) _ ((h (f e)).2.1 (f e') i), Subgroup.coe_mul, m.1.2.2 _ (Subtype.prop _) _ (Subtype.prop _)]; ring)
    (fun e o => have := fun i => m.2 _ (rw_k cr.1 st (kb _ e.2) (h (f e)).1 (fun φ a y _ => (f3 φ a).elim fun x u => by
      rw [← u, ← u]; exact (congrFun ((f1 x).2.2.2 (j e)) y).symm.trans (by rw [show ρ (j e)⁻¹ = 1 from ρ.ker.inv_mem o]; simp [bc])) i)
      (congrArg₂ (· - ·) (this i) (this i')).trans (sub_self 0))
    (fun e => (norm_sub_le _ _).trans (add_le_add (o _ trivial) (o _ trivial))) (span ℚ_[p] (Set.range fun u => l (x u))) fun e =>
      have : ∀ y, l y ∈ span ℚ_[p] (Set.range fun u => l (x u)) := fun y => bs.2 l m.1 y ▸ sum_mem fun u _ => Set.mem_of_eq_of_mem (Algebra.smul_def (b u y : ℚ_[p]) _).symm (smul_mem _ _ (subset_span ⟨u, rfl⟩))
      sub_mem (this _) (this _)
  replace hΛ : ∀ l ∈ W, ∀ e : P, Λ l (lm p (β (j e))) = l (c (f e) i) - l (c (f e) i') ∧ ∀ e' : P, Λ l ⁅lm p (β (j e)), lm p (β (j e'))⁆ = 0 := hΛ
  have pw : ∀ e, lm p (β (j e)) = (P.index : ℂ_[p])⁻¹ • lm p (β (j (π e))) := fun e => (eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 N0)).2 ((hasPrimePowerDerivative.pw (cj e) _).lm.symm.trans (by simp only [π, map_pow]))
  have mV : ∀ e : P, lm p (β (j e)) ∈ span ℂ_[p] (Set.range fun e : P => lm p (β (j e))) := fun e => subset_span ⟨e, rfl⟩
  let σ : continuousAutSubgroup Y := ⟨s, ss.1⟩
  let V := span ℂ_[p] (Set.range fun e : P => lm p (β (j e)))
  have c2 := cv σ ss
  have c1 : logarithmConverges (β σ) := (exists_tendsto_baseChange_logarithm (x := ρ σ) (by
    simpa [Function.comp_def, ← map_pow, fun e => inv_eq_left_inv (show ρ e * ρ e⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])] using
      (continuousAt_matrix_inv 1 (det_one (n := Fin d) (R := ℚ_[p]) ▸ NormedRing.inverse_continuousAt 1)).tendsto.comp (t1 σ ss))).elim fun A a => by rwa [← hasPrimePowerDerivative.lm a] at a
  have nP : ∀ τ : continuousAutSubgroup Y, τ.1 ∈ Subgroup.normalizer (ι.range : Set (MulAut Y.Q)) → ∀ e : P, ∃ e' : P, j e' = τ * j e * τ⁻¹ := fun τ o e => ((o _).1 ⟨e, rfl⟩).elim fun e' u =>
    have v : j e' = τ * j e * τ⁻¹ := Subtype.ext u
    ⟨⟨e', show j e' ∈ μ.ker from v ▸ μ.normal_ker.1 (j e) e.2 τ⟩, v⟩
  have ad : ∀ X ∈ V, ⁅lm p (β σ), X⁆ ∈ V ∧ ∀ l ∈ W, lg s l - γ • l ∈ W ∧ Λ l ⁅lm p (β σ), X⁆ = Λ (lg s l - γ • l) X + γ * Λ l X := fun X m => by
    have a : ∀ l ∈ W, lg s l - γ • l ∈ W := fun l m => ⟨(formSubmodule U).sub_mem (log_form_isForm ss cr.1 m.1) (smul_mem _ _ m.1), fun y o => by simp [lg, tendsto_const_nhds.limUnder_eq, m.2 y o, fun k => m.2 _ (sB _ (pow_mem nm k) (σ ^ k).2 y o)]⟩
    refine (span_le (p := V.comap (LieModule.toEnd ℂ_[p] _ _ (lm p (β σ))) ⊓ ⨅ l ∈ W, LinearMap.eqLocus (Λ l ∘ₗ LieModule.toEnd ℂ_[p] _ _ (lm p (β σ))) (Λ (lg s l - γ • l) + γ • Λ l)).2 ?_ m).imp_right
      fun o l m => ⟨a l m, (mem_iInf _).1 ((mem_iInf _).1 o l) m⟩
    rintro _ ⟨e, rfl⟩
    have cn : ∀ τ, logarithmConverges (β τ) → logarithmConverges (β (τ ^ n)) := fun τ o => by rw [map_pow, logarithmConverges, (hasPrimePowerDerivative.pw o n).lm]; exact hasPrimePowerDerivative.pw o n
    have t := wp_ad β (cn _ c1) (inv_pow σ n ▸ cn _ c2) (lm p (β (j e)))
    choose e' u using fun k => nP ((σ ^ n) ^ p ^ k) (pow_mem (pow_mem nm n) _) e
    simp only [← log_conj_of_logarithmConverges β (cj e), ← u] at t
    rw [map_pow, (hasPrimePowerDerivative.pw c1 n).lm, smul_lie] at t
    refine ⟨(V.smul_mem_iff (Nat.cast_ne_zero.2 n0)).1 (V.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => smul_mem _ _ (sub_mem (mV (e' k)) (mV e)))),
      (mem_iInf _).2 fun l => (mem_iInf _).2 fun m => mul_left_cancel₀ (Nat.cast_ne_zero.2 n0 : (n : ℂ_[p]) ≠ 0) ?_⟩
    obtain ⟨_, v⟩ := tendsto_lg_pow_and_comp_pow_eq_of_lg_eq_zero ss cr 2
    replace v := (v l (matrixLog_ho m.1)).2.1 n
    refine (map_smul (Λ l) _ _).symm.trans ((tendsto_nhds_unique (((Λ l).continuous_of_finiteDimensional.tendsto _).comp t) (((v (c (f e) i)).sub (v (c (f e) i'))).congr fun k => ?_)).trans (by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, (hΛ _ m e).1, (hΛ _ (a l m) e).1, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring))
    have z := fun i => w2 l m _ (cr.2 _ ((σ ^ p ^ k) ^ n).2 _ (Subtype.prop _)) _ ((h (f e)).2.2 (s ^ p ^ k) (fun q => ⟨by
      rintro ⟨e, o, rfl⟩; exact (nP (σ ^ p ^ k) (pow_mem nm _) ⟨e, o⟩).elim fun e u => ⟨e, e.2, congrArg Subtype.val u⟩, fun ⟨e, o, u⟩ => (nP (σ ^ p ^ k)⁻¹ (inv_mem (pow_mem nm _)) ⟨e, o⟩).elim fun e v =>
        ⟨e, e.2, (congrArg Subtype.val v).trans (show (s ^ p ^ k)⁻¹ * ι _ * (s ^ p ^ k)⁻¹⁻¹ = q by rw [u]; group)⟩⟩) (σ ^ p ^ k).2 (fun y => ⟨fun o => by simpa using sB _ (inv_mem (pow_mem nm _)) (σ ^ p ^ k)⁻¹.2 _ o, sB _ (pow_mem nm _) (σ ^ p ^ k).2 y⟩)
      (f (e' k)) i (pow_right_comm s n _ ▸ congrArg Subtype.val (u k)))
    rw [Function.comp, map_smul, map_sub, (hΛ l m _).1, (hΛ l m _).1, z, z, pow_right_comm s n]
    simp only [σ, Subgroup.coe_pow, smul_eq_mul]; ring
  refine tL γ (by_contra fun o => ly ?_)
  have key : ∀ L : List ℂ_[p], γ ∉ L → ∀ X ∈ V, (∀ l ∈ W, HasGeneralizedWeight s γ l → Λ l (aeval (LieModule.toEnd ℂ_[p] _ _ (lm p (β σ))) (prodXSubC₄ L) X) = 0) → ∀ l ∈ W, HasGeneralizedWeight s γ l → Λ l X = 0 := fun L => by
    induction L with
    | nil => exact fun _ X _ a => by simpa [prodXSubC₄] using a
    | cons κ L ih =>
      intro o X m a l u ⟨k, v⟩
      replace a := ih (fun z => o (.tail _ z)) _ (sub_mem (ad X m).1 (smul_mem _ κ m)) fun l u v => Eq.trans (by rw [show prodXSubC₄ (κ :: L) = prodXSubC₄ L * (.X - C κ) from mul_comm _ _, map_mul, End.mul_apply]; simp) (a l u v)
      induction k generalizing l with
      | zero => exact LinearMap.eqOn_span (g := 0) (by rintro _ ⟨e, rfl⟩; rw [(hΛ l u e).1, show l = 0 from v]; simp) m
      | succ k t =>
        have := a l u ⟨_, v⟩
        rw [map_sub, ((ad X m).2 l u).2, t _ ((ad X m).2 l u).1 v, zero_add, map_smul, smul_eq_mul, ← sub_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun z => o (z ▸ .head _))
  obtain ⟨a, a', g⟩ := g _ (inv_mem ⟨π t, rfl⟩)
  choose e he using fun k : ι.range => k⁻¹.2
  replace ac : (∀ k x, F (lm p (β (j (e k))) *ᵥ x) = lg k.1 (F x)) ∧ _ := ⟨fun k => (show j (e k) = (⟨k, (sm _ k.2).1⟩ : continuousAutSubgroup Y)⁻¹ from Subtype.ext (he k)) ▸ ac _ (sm _ k.2), ac⟩
  have := ((hΛ l ⟨hl, l0⟩ (π t)).1).symm.trans (key L o _ (mV (π t)) (fun l m _ => by
    rw [show aeval (LieModule.toEnd ℂ_[p] _ _ (lm p (β σ))) (prodXSubC₄ L) (lm p (β (j (π t)))) = (a.sum fun z c => c • ⁅lm p (β (j (e z.1))), lm p (β (j (e z.2)))⁆) + a'.sum fun q c => c • lm p (β (j (e ⟨_, i0 ⟨q.1, rfl⟩⟩))) from toLin'.injective (LinearMap.ext fun x => sub_eq_zero.1 ((f1 _).1 (by
      rw [map_sub, toLin'_apply, toLin'_apply, ← foldr_bracket_sub_smul_apply_eq_aeval F (A := lm p (β (j (π t)))) (S := lm p (β σ)) (by simpa only [inv_inv] using ac.2 (j (π t))⁻¹ (sm _ (inv_mem ⟨_, rfl⟩))) (wp_inv β c1 c2 ▸ ac.2 σ ss), sub_eq_zero]
      refine (g _ (f1 x).2.1.1 (f1 x).2.2.1 (f1 x).2.1.2).trans ?_
      simp only [Finsupp.sum, add_mulVec, sum_mulVec, smul_mulVec, map_add, map_sum, map_smul, Ring.lie_def, sub_mulVec, map_sub, ← mulVec_mulVec, ac.1, br]))), map_add, map_finsuppSum, map_finsuppSum]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun z _ => ?_) (Finset.sum_eq_zero fun q _ => ?_)).trans (add_zero 0)
    · beta_reduce
      rw [pw, pw (e z.2), smul_lie, lie_smul, map_smul, map_smul, map_smul, (hΛ l m _).2]; simp
    have v := fun i => (exists_mul_inv_mem_of_liesOverRationalPointOutside cr.1 st (kb _ (π (e ⟨_, i0 ⟨q.1, rfl⟩⟩)).2) (h (f (π _))).1 (by simpa [π, he] using liesOverRationalPointOutside_pow_mul_conj cr.1 kt rt 0 (q⁻¹ ^ P.index)) yB i).elim fun _ => w1 l m _ _
    beta_reduce
    rw [pw, map_smul, map_smul, (hΛ l m _).1, ← v, ← v]; simp) l ⟨hl, l0⟩ w)
  rw [w1 l ⟨hl, l0⟩ _ _ hi, w1 l ⟨hl, l0⟩ _ _ hj, Subgroup.coe_pow, Subgroup.coe_pow, SO.U.u_n hl (Subtype.prop _), SO.U.u_n hl (Subtype.prop _), ← smul_sub, smul_eq_zero_iff_right N0] at this
  rwa [hl.2.2 _ (Subtype.prop _) _ (Subtype.prop _), Subgroup.coe_inv, form_apply_inv hl (Subtype.prop _), ← sub_eq_add_neg]
end ProPGrothendieck.SO.A.U.W
