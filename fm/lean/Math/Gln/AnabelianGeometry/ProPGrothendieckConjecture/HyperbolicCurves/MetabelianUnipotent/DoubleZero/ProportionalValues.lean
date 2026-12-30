import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Pointwise
theorem eq_zero_of_symplectic_adjugate_relation {K : Type} [Field K] {h : ℕ} {N : Matrix (Ix h) (Ix h) K} (n : N.det ≠ 0) {d d' ρ : Ix h → K} {i} (o : d i ≠ 0) (o' : d' i ≠ 0) (h1 : ∀ w, sy d w = 0 → sy d' (N *ᵥ w) = 0)
    (h2 : ∀ j, sy (kv i j d') (N *ᵥ d) = 0) (r1 : ρ i = 0) (r2 : sy ρ d = 0) {a b : K} (H : ∀ w, sy (a • standardSymplecticMatrix₃ i + b • d') w = sy ρ (N.adjugate *ᵥ w)) : ρ = 0 := by
  have k : ∀ w, sy d w = 0 → N.det * sy ρ w = -(a * (N *ᵥ w) i) := fun w s => by
    have := H (N *ᵥ w)
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, symplecticForm_smul_right₂, symplectic_antisymm, symplecticForm_add_right₂, symplecticForm_smul_right₂, symplecticForm_smul_right₂, symplecticForm_dualVector, symplectic_antisymm _ d', h1 w s] at this
    simpa using this.symm
  have a0 : a = 0 := by_contra fun a0 => o (congrFun (Matrix.eq_zero_of_mulVec_eq_zero n (funext fun j => by
    have := h2 j
    rw [symplectic_antisymm, symplecticForm_koszulVector, show (N *ᵥ d) i = 0 by simpa [r2, a0] using k d (symplecticForm_self₃ d)] at this
    simpa [o'] using this)) i)
  funext j
  simpa [a0, n, symplecticForm_koszulVector, r1, o] using k (kv i j d) (by rw [symplecticForm_koszulVector]; ring)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {h : ℕ} {x : Ix h → Y.Q} (fr : Y.IsSurfaceSystemOf ⊤ x) (ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q)) {X : ClosedCurveField p} {A : Cu X Y.Q} {G : X.Ω} {l : Y.Q → ℂ_[p]} {t : ℂ_[p]}
theorem vanishingOrder_of_iterate_derivation_eq_zero (lg : ChartFunctionCondition A.t A.B A.J G) (hl : ∀ V, A.bz 1 l V = t * X.ev V G) {D : Derivation (Qb p) X.Ω X.Ω} (d : D A.t = 1) (V : A.P) (e : ℕ) (o : ∀ j < e, X.ev V (D^[j] G) = 0) : A.HasZeroOfOrderAtLeast ⊤ l V e := by
  obtain ⟨ρ, b, sh, bd⟩ := orderOfZeroOfForms_holds p X Y.odd _ _ _ Y.Q _ A.mp 1 (fun _ => G) (fun _ => t) D e d (fun _ => lg) V V.2 fun j hj => by simp [jt, o j hj]
  exact ⟨ρ, b, (show (A.J : Set X.Au) = A.LayerAutomorphismSet ⊤ from Set.ext fun s => (and_iff_left trivial).symm) ▸ sh, fun W o => by simpa [jt, hl] using bd W o⟩
include S fr ch in
theorem f9_key (cd : SubdiscAnalyticVanishing) (tg : A.IsProPGroupOfCurve₂) (cs : ∀ V, ¬ A.IsCuspPlace V) (fo : A.HasCommonWeightOneKernel l) (zo : ∀ W : A.P, X.ev W G = 0 → A.HasZeroOfOrderAtLeast ⊤ (-l) W 1) (hl : ∀ V, A.bz 1 (-l) V = t * X.ev V G) (t0 : t ≠ 0)
    (bb : ∀ {ψ c c' : Y.Q → ℂ_[p]} {z : ℂ_[p]}, z ≠ 0 → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c → NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c' → (∀ V, A.bz ψ (ψ - 1) V = z * X.ev V G) → (∀ V : A.P, X.ev V G = 0 → A.bz ψ c V = 0 ∧ A.bz ψ c' V = 0) →
      ∃ α α' : ℂ_[p], ¬ (α = 0 ∧ α' = 0) ∧ CharacterCochainCondition ⊤ ψ (α • c + (α' • c' + 0))) (B : Fin 2 → Cu X Y.Q) (V : ∀ k, (B k).P) (z1 : ∀ k, (B k).bz 1 l (V k) = 0) (z2 : ∀ k, (B k).HasZeroOfOrderAtLeast ⊤ l (V k) 2)
    (ek : ∀ k ζ, IsNontrivialFiniteOrder ζ → A.KillsWeightOneKernel ζ → A.HaveEqualCocycleKernels ⊤ (B k) ζ.1) {ζ c c'} (tn : IsNontrivialFiniteOrder ζ) (dz : A.KillsWeightOneKernel ζ) (zc : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c) (zc' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c') :
    (B 0).bz ζ.1 c (V 0) * (B 1).bz ζ.1 c' (V 1) = (B 0).bz ζ.1 c' (V 0) * (B 1).bz ζ.1 c (V 1) := by
  classical
  have hp := Y.odd
  have mp := mp_holds
  have hb := fo.1
  obtain ⟨⟨μ, tζ⟩, u₀, -, hu⟩ := id tn
  obtain ⟨i, x0⟩ : ∃ i, ζ.1 (x i) ≠ 1 := by
    by_contra! o
    exact hu (sub_eq_zero.1 (twisted_cocycle_eqOn_of_comp_eq fr (twistedCocycle_character_sub_one zc) ζ.2.1 (funext fun i => sub_eq_zero.2 (o i)) trivial))
  have R := fun B => koszulCocycleRows_holds p Y S ⊤ h x fr ch X B i
  have kk := fun ψ : CharacterSpace₂ p ⊤ => kc_cocycle_and_comp_eq_kv characterDiscOfFreeGroup_holds S fr ch ψ.2.1 i
  have tz : ∀ (B : Cu X Y.Q) (ξ : CharacterSpace₂ p ⊤), Tr ξ → ∀ W, B.bz ξ.1 (ξ.1 - 1) W = 0 := fun B ξ ⟨m, t⟩ W => by
    rw [((R B i).2.2.2 0 ⟨duality_isCocycle_aux, by simp⟩).1 m 0 ξ ⟨by simp, fun u o => by rw [pow_add, pow_mul, t u o]; simp⟩, zero_smul]; rfl
  have r0 : ∀ (B : Cu X Y.Q) (ψ : CharacterSpace₂ p ⊤), B.bz ψ.1 (kc ⊤ x i ψ.1 i) = 0 := fun B ψ =>
    have C := (co_holds p X hp _ _ _ Y.Q _ B.mp ⊤).2
    ((C _ _ (kk ψ i).1).1 _ _ (fun _ _ => rfl) (twisted_cocycle_eqOn_of_comp_eq fr (kk ψ i).1 ψ.2.1 ((kk ψ i).2.trans (sub_self _)))).trans (by simpa using (C _ _ ψ.2.1).2.1 1 _ ψ.2.1)
  obtain ⟨N, hN⟩ := pairingMatrixExists_holds p Y S ⊤ h x fr ch
  let ev : CharacterSpace₂ p ⊤ → AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Y.Q) →+* ℂ_[p] := fun ψ => (Pi.evalRingHom _ ψ).comp (AnalyticFunctionAlgebra₂ p ⊤).val.toRingHom
  have ad : ∀ ψ, N.adjugate.map (·.1 ψ) = (N.map (·.1 ψ)).adjugate := fun ψ => (ev ψ).map_adjugate N
  have dt : ∀ ψ, N.det.1 ψ = (N.map (·.1 ψ)).det := fun ψ => (ev ψ).map_det N
  obtain ⟨v, hv⟩ := exists_character_inversion (p := p) (O := (⊤ : Subgroup Y.Q))
  have vt : ∀ {ξ : CharacterSpace₂ p ⊤} {m}, (∀ u ∈ (⊤ : Subgroup Y.Q), ξ.1 u ^ p ^ m = 1) → ∀ u ∈ (⊤ : Subgroup Y.Q), (v ξ).1 u ^ p ^ m = 1 := fun t u _ => (hv _).2 u ▸ t _ trivial
  have : ∀ z : ℂ_[p], ∃ ψ : CharacterSpace₂ p ⊤, (z = 0 → ψ = ζ) ∧ (‖z‖ < (p : ℝ)⁻¹ → ∀ u ∈ (⊤ : Subgroup Y.Q), ψ.1 u = ζ.1 u * exp (z * l u)) := fun z => by
    by_cases o : ‖z‖ < (p : ℝ)⁻¹ ∧ z ≠ 0
    · exact (k2_pt hp hb ζ o.1).imp fun _ a => ⟨fun e => (o.2 e).elim, fun _ => a⟩
    · exact ⟨ζ, fun _ => rfl, fun a => by simp [not_not.1 (not_and.1 o a)]⟩
  choose Ψ Ψ0 e using this
  have hb' : IsBoundedHom ⊤ (-l) := ⟨by simpa using d1_lin (-1) hb.1 duality_isCocycle_aux, fun u hu => by simpa using hb.2 u hu⟩
  have ow := fun z o => isExponentialOnLine_and_eq_one hp hb ζ o tζ (Ψ z) (e z o)
  have ow' := fun z o => isExponentialOnLine_and_eq_one hp hb' (v ζ) o (vt tζ) (v (Ψ z)) fun u m => by rw [(hv _).2, (hv _).2, e z o _ trivial, additive_cocycle_inv hb.1 m]; rfl
  obtain ⟨w1, w2⟩ := (properRingLawsAndGerms_holds p Y S ⊤ h x fr ch).2 l hb
  let P : Ix h → Ix h → AnalyticFunctionAlgebra₂ p (⊤ : Subgroup Y.Q) := fun k j => Sum.elim (fun k => N.adjugate (.inr k) j) (fun k => -N.adjugate (.inl k) j) k
  have pe : ∀ ψ (a b : Ix h → ℂ_[p]), sy a ((N.map (·.1 ψ)).adjugate *ᵥ b) = ∑ k, a k * ∑ j, (P k j).1 ψ * b j := fun ψ a b => by
    rw [← ad, sy_mulVec_eq_sum]
    exact Finset.sum_congr rfl fun k _ => by cases k <;> rfl
  have su : ∀ θ (f : Ix h → CharacterSpace₂ p ⊤ → ℂ_[p]), (∀ j, IsAnalyticAlongLineWithGrowth l θ (f j)) → IsAnalyticAlongLineWithGrowth l θ (∑ j, f j) := fun θ f H =>
    Finset.sum_induction_nonempty _ _ (fun z z' a b => ((w2 _ _ a).1 _ _ b).2 le_rfl) ⟨i, Finset.mem_univ i⟩ fun j _ => H j
  have mu : ∀ {θ φ φ'}, φ ∈ AnalyticFunctionAlgebra₂ p ⊤ → IsAnalyticAlongLineWithGrowth l θ φ' → IsAnalyticAlongLineWithGrowth l θ (φ * φ') := fun a b => by simpa only [zero_add] using ((w2 _ _ (w1 _ a)).1 _ _ b).1
  have wr := fun k j => (((R (B k) j).2.2.2 _ hb).2 (V k) 2 _ two_pos (z2 k) rfl).1
  let r := fun k (ψ : CharacterSpace₂ p ⊤) j => (B k).bz ψ.1 (kc ⊤ x i ψ.1 j) (V k)
  have van : ∀ k (W : A.P), X.ev W G = 0 → ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → N.det.1 (Ψ z) ≠ 0 →
      sy (r k (Ψ z)) ((N.map (·.1 (Ψ z))).adjugate *ᵥ fun j => A.bz (v (Ψ z)).1 (kc ⊤ x i (v (Ψ z)).1 j) W) = 0 := fun k W o z hz n => by
    have u := fun j => neg_neg l ▸ (((properRingLawsAndGerms_holds p Y S ⊤ h x fr ch).2 _ hb').2 _ _ (((R A j).2.2.2 _ hb').2 W 1 _ one_pos (zo W o) rfl).1).2.1 v fun ψ => (hv ψ).2
    have := vanishingOnSubdisc_holds p Y S ⊤ h x fr ch _ l _ _ hb (by norm_num) (mu N.det.2 (su _ _ fun j => ((w2 _ _ (wr k j)).1 _ _ (su _ _ fun m => mu (P j m).2 (u m))).1)) (fun u m => (fo.2 u).2 m) (fun ξ ⟨m, tr⟩ o => by
      simp only [Finset.sum_apply, Pi.mul_apply, Function.comp, ← pe]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => symplectic_eq_zero_on_span ?_ _ (adjugate_mulVec_mem_span_of_symplectic_orthogonal (N.map (·.1 ξ)) ((dt ξ).symm.trans_ne n) (kernelValuesFinrank_holds p Y S ⊤ h x fr ch X A tg cs ξ ⟨m, tr⟩) (kernelValuesFinrank_holds p Y S ⊤ h x fr ch X A tg cs (v ξ) ⟨m, vt tr⟩) ?_ ?_))
      · rintro _ ⟨c, a, rfl, b⟩
        rw [← (R (B k) i).2.1 _ c _ a (tz _ ξ ⟨m, tr⟩ _)]
        exact mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => congrFun ((ek k ξ ⟨⟨m, tr⟩, _, trivial, sub_ne_zero.1 n⟩ o c a).1 b) _)
      · rintro _ ⟨c, z, rfl, a⟩ _ ⟨c', z', rfl, a'⟩
        rw [(hv ξ).1] at z' a'
        exact ((kernelIsotropy_holds p Y S ⊤ h x fr ch X A tg cs).1 ξ c c' ⟨m, tr⟩ z z' a a').elim ((hN ξ).2.2 c c')
      · rintro _ ⟨c, z, rfl, a⟩
        rw [← (R A i).2.1 _ c W z (tz _ _ ⟨m, vt tr⟩ _), a]
        exact mul_zero _) μ z (Ψ z) (ow z hz).1 fun u hu => by simp [e z hz u trivial, (fo.2 u).2 hu, dz u hu]
    simp only [Finset.sum_apply, Pi.mul_apply, Function.comp, ← pe] at this
    exact (mul_eq_zero.1 this).resolve_left n
  have par : ∀ z : ℂ_[p], ‖z‖ < (p : ℝ)⁻¹ → z ≠ 0 → N.det.1 (Ψ z) ≠ 0 → ∃ α α' : ℂ_[p], ¬ (α = 0 ∧ α' = 0) ∧ α • r 0 (Ψ z) + α' • r 1 (Ψ z) = 0 := fun z hz z0 n => by
    have d : (Ψ z).1 (x i) - 1 ≠ 0 := fun o => x0 ((ow z hz).2 _ trivial (sub_eq_zero.1 o))
    have d' : (v (Ψ z)).1 (x i) - 1 ≠ 0 := fun o => d (by rwa [(hv _).1, sub_eq_zero, Pi.inv_apply, inv_eq_one, ← sub_eq_zero] at o)
    choose W hW using fun k => exists_sy_eq_of_linear (fun b => sy (r k (Ψ z)) ((N.map (·.1 (Ψ z))).adjugate *ᵥ b)) fun u a b => by rw [Matrix.mulVec_add, Matrix.mulVec_smul, symplecticForm_add_right₂, symplecticForm_smul_right₂]
    generalize hψ : v (Ψ z) = ψ at d'
    choose c c1 c2 _ using fun k => ((characterDiscOfFreeGroup_holds p Y S ⊤ h x fr ch).2.2 ψ.1 (W k - (sy (ψ.1 ∘ x - 1) (W k) / (ψ.1 (x i) - 1)) • standardSymplecticMatrix₃ i) ψ.2.1).2 (by
      rw [symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_dualVector]; exact sub_eq_zero.2 (div_mul_cancel₀ _ d').symm)
    have q : ∀ U, A.bz ψ.1 (ψ.1 - 1) U = z * t * X.ev U G := fun U => by rw [((R A i).2.2.2 _ hb').1 _ z ψ (hψ ▸ (ow' z hz).1), mul_assoc, ← hl]; rfl
    have q' : ∀ k (U : A.P), X.ev U G = 0 → A.bz ψ.1 (c k) U = 0 := fun k U o => mul_left_cancel₀ d' (by
      rw [(R A i).2.1 _ _ U (c1 k) (by simp [q, o]), c2, symplecticForm_sub_right, symplecticForm_smul_right₂, symplecticForm_dualVector, symplectic_antisymm, hW, r0, ← hψ, van k U o z hz n]; simp)
    obtain ⟨α, α', a0, b, hb⟩ := bb (mul_ne_zero z0 t0) (c1 0) (c1 1) q fun U o => ⟨q' 0 U o, q' 1 U o⟩
    have iv : ψ.1 = (Ψ z).1⁻¹ := hψ ▸ (hv _).1
    have zb := twistedCocycle_character_sub_one (Ψ z).2.1
    have sb : ∀ k, sy ((Ψ z).1 ∘ x - 1) (r k (Ψ z)) = 0 := fun k => by
      have : (B k).bz (Ψ z).1 ((Ψ z).1 - 1) (V k) = 0 := by rw [((R (B k) i).2.2.2 _ fo.1).1 _ z _ (ow z hz).1, Pi.smul_apply, z1, smul_zero]
      rw [symplectic_antisymm, neg_eq_zero]
      exact ((R (B k) i).2.1 _ _ _ zb this).symm.trans (by rw [this, mul_zero])
    refine ⟨α, α', a0, eq_zero_of_symplectic_adjugate_relation (d := (Ψ z).1 ∘ x - 1) (d' := ψ.1 ∘ x - 1) (i := i) ((dt (Ψ z)).symm.trans_ne n) d d' (fun w => by rw [iv]; exact ((hN (Ψ z)).2.1 w).2) (fun j => ?_) (by simp [r, r0])
      (by rw [symplectic_antisymm, symplecticForm_add_right₂, symplecticForm_smul_right₂, symplecticForm_smul_right₂, sb, sb]; simp) (a := α * (sy (ψ.1 ∘ x - 1) (W 0) / (ψ.1 (x i) - 1)) + α' * (sy (ψ.1 ∘ x - 1) (W 1) / (ψ.1 (x i) - 1))) (b := b) fun w => ?_⟩
    · obtain ⟨a1, a2⟩ := kk ψ j
      rw [← a2]
      generalize kc ⊤ x i ψ.1 j = c at a1
      refine (hN (Ψ z)).2.2 ((Ψ z).1 - 1) c (c * (Ψ z).1) ⟨zb, by rwa [← iv], a1.2.1.mul zb.1, fun u m u' m' => ?_⟩
      have := right_ne_zero_of_mul_eq_one (cocycle_inv₂ zb m).1
      simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, (a1.2.2.2 u m u' m').2, (zb.2.2.2 u m u' m').1, iv, Pi.inv_apply]
      field_simp; ring
    · rw [symplectic_antisymm (_ • r 0 _ + _), symplecticForm_add_right₂, symplecticForm_smul_right₂, symplecticForm_smul_right₂, symplectic_antisymm _ (r 0 _), symplectic_antisymm _ (r 1 _), ← hW, ← hW, ← symplectic_antisymm, ← symplectic_antisymm, ← symplecticForm_smul_right₂, ← symplecticForm_smul_right₂, ← symplecticForm_add_right₂, ← symplectic_antisymm]
      congr 1
      funext j
      have := hb (x j) trivial
      have e0 := congrFun (c2 0) j
      have e1 := congrFun (c2 1) j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.comp, smul_eq_mul, Pi.one_apply, Pi.zero_apply] at this e0 e1 ⊢
      linear_combination α * e0 + α' * e1 - this
  have an : ∀ θ φ, IsAnalyticAlongLineWithGrowth l θ φ → ∃ f, IsGermAt l ζ φ f ∧ HasSeriesValuesNearZero f fun z => φ (Ψ z) := fun θ φ m => ((w2 _ _ m).2.2 ζ tn.1).1.exists.imp fun f a => ⟨a, a.1, fun z hz => (a.2 z _ hz (e z hz)).symm⟩
  choose f _ hf using fun k j => an _ _ (wr k j)
  obtain ⟨a, a1, a2⟩ := an _ _ (w1 _ N.det.2)
  have s := fun k (c : Y.Q → ℂ_[p]) => hasSeriesValuesNearZero_symplecticForm mp hp (hf k) fun j => rw_C (c (x j))
  have F := ((s 0 c).mul mp hp (s 1 c')).sub mp hp ((s 0 c').mul mp hp (s 1 c))
  have := (rw_X.mul mp hp (a2.mul mp hp F)).eq mp hp (rw_C 0) fun z hz => mul_eq_zero.2 (or_iff_not_imp_left.2 fun z0 => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
    obtain ⟨α, α', a0, q⟩ := par z hz z0 n
    have q' : ∀ w, α * sy (r 0 (Ψ z)) w + α' * sy (r 1 (Ψ z)) w = 0 := fun w => by
      have := congrArg (sy w) q
      rw [symplecticForm_add_right₂, symplecticForm_smul_right₂, symplecticForm_smul_right₂, symplectic_antisymm w, symplectic_antisymm w (r 1 _), show sy w 0 = 0 by simp [sy]] at this
      linear_combination -this
    change sy (r 0 _) (c ∘ x) * sy (r 1 _) (c' ∘ x) - sy (r 0 _) (c' ∘ x) * sy (r 1 _) (c ∘ x) = 0
    exact by_contra fun o => a0 ⟨mul_right_cancel₀ o (by linear_combination sy (r 1 (Ψ z)) (c' ∘ x) * q' (c ∘ x) - sy (r 1 (Ψ z)) (c ∘ x) * q' (c' ∘ x)),
      mul_right_cancel₀ o (by linear_combination sy (r 0 (Ψ z)) (c ∘ x) * q' (c' ∘ x) - sy (r 0 (Ψ z)) (c' ∘ x) * q' (c ∘ x))⟩))
  rw [map_zero, mul_eq_zero, mul_eq_zero, or_iff_right X_ne_zero] at this
  have q := F.zero
  let ι : CharacterSpace₂ p (⊤ : Subgroup Y.Q) := ⟨1, duality_isCocycle_aux, fun _ m => (m trivial).elim⟩
  rw [this.resolve_left fun o => one_ne_zero (by
    rw [← (cd p Y S ⊤ h x fr ch X A tg cs rfl _ N.det.2).1 l ζ fo tn.1 dz (o ▸ a1) ι fun _ _ => rfl, dt ι, (hN ι).1 fun _ _ => rfl, Matrix.det_one]), map_zero, Ψ0 0 rfl] at q
  have y := fun k c z => (R (B k) i).2.1 _ c (V k) z (tz _ ζ tn.1 _)
  refine mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.2 x0)) ?_
  change 0 = sy (r 0 _) (c ∘ x) * sy (r 1 _) (c' ∘ x) - sy (r 0 _) (c' ∘ x) * sy (r 1 _) (c ∘ x) at q
  rw [← y 0 c zc, ← y 0 c' zc', ← y 1 c zc, ← y 1 c' zc'] at q
  linear_combination -q
end ProPGrothendieck.HyperbolicCurves
