import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {l : Q → ℂ_[p]} {z : ℂ_[p]} (hp : p ≠ 2)
theorem kummerCocycle_mul {r : ℕ → X.Ω} {s t : X.Au} {a b : ℤ_[p]} (h : X.Km r s a) (k : X.Km r t b) : X.Km r (s * t) (a + X.χ s * b) := km_iff_apply_eq_rootOfUnityPadicPow_mul.2 fun m => by
  rw [AlgEquiv.mul_apply, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 k, map_mul, km_iff_apply_eq_rootOfUnityPadicPow_mul.1 h, ← c_res_eq_apply_c, ← mul_assoc, ← map_mul, ← rootOfUnityPadicPow_add_cyclotomicChar_mul]; rfl
theorem eq_zero_of_dotProduct_eq_zero_of_succ {C : Type} [Field C] {r : ℕ} {y b : Fin (r + 1) → C} (h : y ⬝ᵥ b = 0) (b0 : b 0 ≠ 0) (k : ∀ i : Fin r, y i.succ = 0) : y = 0 := by
  simp only [dotProduct, Fin.sum_univ_succ, k, zero_mul, Finset.sum_const_zero, add_zero] at h
  exact funext (Fin.cases ((mul_eq_zero.1 h).resolve_right b0) k)
theorem series_eq_zero_of_vanishing_on_punctured_disc {x} (a : x ∈ k2T p) (h : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → z ≠ 0 → x.2 z = 0) : x.1 = 0 := by
  have := seriesOnDisc_fst_eq (mul_mem (sub_mem (exp_mem_seriesOnDisc norm_one.le) (one_mem _)) a) (zero_mem _) fun z o => by
    rcases eq_or_ne z 0 with rfl | n
    · simp
    · simp [h z o n]
  refine (mul_eq_zero.1 this).resolve_left fun e => one_ne_zero (expSeries_injective (p := p) ?_)
  rw [expSeries_zero₃]; exact sub_eq_zero.1 e
def lineCharacter (l : Q → ℂ_[p]) (z : ℂ_[p]) : Q → ℂ_[p] := fun u => NormedSpace.exp (z * l u)
variable (p) in
def lineSeriesFunctionPairs (L : Set ℂ_[p]) : Subring (ℂ_[p]⟦X⟧ × (ℂ_[p] → ℂ_[p])) := k2T p ⊓ (ExponentialSumRing L).comap (RingHom.fst _ _)
omit [Group Q] [TopologicalSpace Q] in
theorem lineCharacter_galois_apply (σ : padicAbsGaloisGroup p) {κ : Q → Q} (h : ∀ u, l (κ u) = cyclotomicScalar σ * σ • l u) (z : ℂ_[p]) (u : Q) : lineCharacter l z (κ u) = σ • lineCharacter l (σ⁻¹ • (cyclotomicScalar σ * z)) u := by
  rw [lineCharacter, lineCharacter, k2_exp, h]
include hp
theorem exists_character_eq_lineCharacter (hl : IsBoundedHom ⊤ l) (hz : ‖z‖ < (p : ℝ)⁻¹) : ∃ ψ : CharacterSpace₂ p (⊤ : Subgroup Q), ψ.1 = lineCharacter l z ∧ IsExponentialOnLine l 0 z ψ := by
  let o : CharacterSpace₂ p (⊤ : Subgroup Q) := ⟨1, d1_zero _, fun _ h => (h trivial).elim⟩
  obtain ⟨ψ, h⟩ := k2_pt hp hl o hz
  exact ⟨ψ, funext fun u => (h u trivial).trans (one_mul _), (isExponentialOnLine_and_eq_one hp hl o hz (m := 0) (fun _ _ => one_pow _) ψ h).1⟩
theorem cocycle_zero_lineCharacter (hl : IsBoundedHom ⊤ l) (hz : ‖z‖ < (p : ℝ)⁻¹) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (lineCharacter l z) 0 := (exists_character_eq_lineCharacter hp hl hz).elim fun ψ h => h.1 ▸ ψ.2.1
theorem lineCharacter_sub_one_ne_zero (hl : IsBoundedHom ⊤ l) (hz : ‖z‖ < (p : ℝ)⁻¹) (z0 : z ≠ 0) {u} (n : l u ≠ 0) : lineCharacter l z u - 1 ≠ 0 := fun e => by
  have y := ((ex_holds₂ p ℂ_[p] hp norm_one.le).1 _ 0 (norm_mul_line_le_inv hl hz (u := u) trivial) (by simp)).2.1
  rw [NormedSpace.exp_zero, show NormedSpace.exp (z * l u) - 1 = 0 from e, norm_zero, sub_zero, eq_comm, norm_eq_zero] at y
  exact mul_ne_zero z0 n y
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (A : Cu X Q)
omit [T2Space Q] in
theorem galois_action_on_inertia_cyclotomic {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) {γ : X.Au} (m : γ ∈ A.J) (e : γ • V = V) : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → l (κ (A.π γ)) = zC p (X.χ s) * l (A.π γ) := by
  by_cases c : V ∈ X.PP A.t A.Bᶜ
  · exact ⟨∅, Set.finite_empty, fun s _ κ _ l h => by rw [A.mp.ur V c γ m e, map_one, trivial_cocycle_map_one h, mul_zero]⟩
  obtain ⟨w, w', pm⟩ := exists_pm_iff_pl_and_notMem_PP.2 ⟨v, c⟩
  obtain ⟨r, rfl, rr⟩ := exists_rootTower w
  obtain ⟨tr, -, -, q, -⟩ := transcendental_and_mem_adjoin_and_pm_smul A.mp.rc.1 pm
  have r0 : r 0 ≠ 0 := fun e => tr (e ▸ isAlgebraic_zero)
  have fx : ∀ g ∈ A.J, g ∈ X.PointwiseFixingSubgroup (insert (r 0) X.ConstantField₃) := fun g o => q.ge (mem_Fx_insert_Cs_iff.2 ⟨mem_Fx_iff_forall_apply_eq.1 (A.mp.ft o) _ rfl, fun a => mem_Fx_iff_forall_apply_eq.1 (A.mp.rc.2.2.1 o) _ ⟨a, rfl⟩⟩)
  refine nearOne_mono (nearOne_and (nearOne_smul_place_eq v (homomorphismSpace_gm_of_rc A.mp.rc)) (show HoldsNearIdentity₃ X fun s => s (r 0) = r 0 from ⟨{r 0}, Set.finite_singleton _, fun s => mem_Fx_singleton_iff.1⟩)) fun s ⟨⟨g, g1, g2⟩, sr⟩ κ G l h => ?_
  obtain ⟨k, a, H, -, -, h3⟩ := hv_holds₂ p X hp A.t A.B _ (l ∘ A.π) (affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ h) (fun _ o => A.mp.ft o.1) A.mp.ne
  have m1 := (G.2 γ m).1
  have m2 := mul_mem (mul_mem (inv_mem g1) m1) g1
  obtain ⟨y, hy, -⟩ := existsUnique_km_of_fixed rr r0 (mem_Fx_insert_Cs_iff.1 (fx _ m)).1
  obtain ⟨y', hy', -⟩ := existsUnique_km_of_fixed rr r0 (mem_Fx_insert_Cs_iff.1 (fx _ m2)).1
  have f : (g⁻¹ * s) (r 0) = r 0 := by rw [AlgEquiv.mul_apply, sr, (mem_Fx_insert_Cs_iff.1 (fx _ (inv_mem g1))).1]
  obtain ⟨b, hb, -⟩ := existsUnique_km_of_fixed rr r0 f
  have k1 := kummerCocycle_mul hb hy
  have k2 := km_mul_add (mem_Fx_insert_Cs_iff.1 (fx _ m2)).2 hy' hb
  rw [show g⁻¹ * (s * γ * s⁻¹) * g * (g⁻¹ * s) = g⁻¹ * s * γ by group] at k2
  have k3 := (existsUnique_km_of_fixed rr r0 (s := g⁻¹ * s * γ) (by rw [AlgEquiv.mul_apply, (mem_Fx_insert_Cs_iff.1 (fx _ m)).1, f])).unique k1 k2
  rw [add_comm, add_left_inj, map_mul, chi_eq_one_of_mem_fixing (A.mp.rc.2.2.1 (inv_mem g1)), one_mul] at k3
  have e1 := h3 V r w' pm rr γ ⟨m, trivial⟩ y e hy
  have e2 := h3 V r w' pm rr _ ⟨m2, trivial⟩ y' (by rw [mul_smul, ← g2, mul_smul, mul_smul, inv_smul_smul, mul_smul, e, g2, inv_smul_smul]) hy'
  rw [← k3, map_mul, mul_assoc (zC p _), ← e1, Function.comp_apply, A.mp.mul _ (mul_mem (inv_mem g1) m1) _ g1, A.mp.mul _ (inv_mem g1) _ m1, co_inv A.mp g1, (G.2 γ m).2.2, (cocycle_conj_eq₂ h trivial trivial).2.2] at e2
  simpa using e2
theorem galois_acts_on_homs_by_cyclotomic_on_line (tg : A.IsProPGroupOfCurve₂) (inj : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → l = 0) {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (mc : A.IsCuspMarking ⊤ a b y) :
    HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ u, l (κ u) = zC p (X.χ s) * l u := by
  have is := (is_of j_P weightsZeroAndOne_holds p X hp Q A ⊤ g n a b y tg inferInstance mc).2
  obtain ⟨L, -, hL, cL, -⟩ := is_fld hp A ⊤
  obtain ⟨-, -, V, s, hV, -⟩ := mc
  have sm : ∀ k, s k ∈ co_sub A.mp (⊤ : OpenSubgroup Q).toSubgroup := fun k => hL ▸ cL ▸ (hV k).2.1.1
  refine nearOne_mono (nearOne_forall fun k => galois_action_on_inertia_cyclotomic hp A (hV k).1.1 (sm k).1 (hV k).2.1.2.1) fun σ o κ G l h u => ?_
  have z := d1_lin (-zC p (X.χ σ)) h (cocycle_comp_mulAut h κ G.1 fun _ => Iff.rfl)
  have := congrFun (inj _ z ((is _ z).2 ⟨funext fun k => by simp [← (hV k).2.2, o k κ G l h], fun l' c d => by simp [inj l' c d]⟩)) u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply] at this
  linear_combination this
variable {r : ℕ} {x : Fin (r + 1) → Q} (r1 : 1 ≤ r) (fr : Fr p ⊤ x)
include r1 fr
theorem exists_lineSeriesFunctionPair (hl : IsBoundedHom ⊤ l) {θ} (φ : (Q → ℂ_[p]) → ℂ_[p]) (h : IsAnalyticAlongLineWithGrowth l θ fun ψ : CharacterSpace₂ p ⊤ => φ ψ.1) : ∃ f : lineSeriesFunctionPairs p (Set.range l), ∀ z, f.1.2 z = φ (lineCharacter l z) := by
  obtain ⟨⟨f, a, -⟩, b⟩ := (((ringLawsAndGerms_holds p Q ⊤ r x hp r1 fr).2 l hl).2 θ _ h).2.2 ⟨1, d1_zero _, fun _ h => (h trivial).elim⟩ ⟨0, fun _ _ => one_pow _⟩
  refine ⟨⟨(f, fun z => φ (lineCharacter l z)), ⟨a.1, fun z o => ?_⟩, by simpa using (b f a).1⟩, fun _ => rfl⟩
  obtain ⟨ψ, e, -⟩ := exists_character_eq_lineCharacter hp hl o
  exact (a.2 z ψ o fun u _ => by rw [e]; exact (one_mul _).symm).symm.trans (congrArg φ e)
theorem cocycle_eq_sum_generators {ψ c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (u : Q) : c u = ∑ k, c (x k) * ec ⊤ x ψ (Pi.single k 1) u := by
  have ec' := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1
  have z0 := twistedCocycle_zero h
  have k := (ec' ψ (c ∘ x) z0).2.2.2
  exact ((k ψ c h rfl rfl).2 trivial).trans ((k ψ _ (cocycle_linear_combination Finset.univ (c ∘ x) z0 fun j => (ec' ψ (Pi.single j 1) z0).1) rfl (funext fun i => by
    have : ∀ j, ec ⊤ x ψ (Pi.single j 1) (x i) = (Pi.single j 1 : _ → ℂ_[p]) i := fun j => congrFun (ec' ψ (Pi.single j 1) z0).2.1 i
    simp [this, Pi.single_apply])).2 trivial).symm
theorem exists_rows_good_line_det_ne_zero (tg : A.IsProPGroupOfCurve₂) (hl : IsBoundedHom ⊤ l) (x0 : l (x 0) ≠ 0) {G : X.Ω} {m : ℕ} {V : Fin m → A.P} (zs : A.IsZeroSetRepresentatives ⊤ G V) {t : ℂ_[p]} (t0 : t ≠ 0) (hb : ∀ W, A.bz 1 l W = t * X.ev W G) :
    (∀ j z, ‖z‖ < (p : ℝ)⁻¹ → A.bz (lineCharacter l z) (lineCharacter l z - 1) (V j) = 0) ∧ ∃ (Y : Fin m → Fin (r + 1) → lineSeriesFunctionPairs p (Set.range l)) (ι : Fin r → Fin m), (∀ j k z, (Y j k).1.2 z = A.yv ⊤ x (lineCharacter l z) (V j) k) ∧
      (Matrix.of fun i k : Fin r => Y (ι i) k.succ).det.1.1 ≠ 0 := by
  have ec4 := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1
  obtain ⟨-, ri2, -, ri4⟩ := rowsStatement_holds p X hp Q A ⊤ r x r1 fr
  obtain ⟨ri4, ri5⟩ := ri4 l hl
  have v0 : ∀ j, X.ev (V j) G = 0 := fun j => (zs.2.2 _).2 ⟨j, 1, ⟨one_mem _, trivial⟩, one_smul _ _⟩
  have e4 : ∀ z, ‖z‖ < (p : ℝ)⁻¹ → ∀ W, A.bz (lineCharacter l z) (lineCharacter l z - 1) W = z * t * X.ev W G := fun z o W => by
    obtain ⟨ψ, e, ow⟩ := exists_character_eq_lineCharacter hp hl o
    rw [← e, ri4 0 z ψ ow, mul_assoc, ← hb]; rfl
  have zo : ∀ j, A.HasZeroOfOrderAtLeast ⊤ l (V j) 1 := fun j => by
    obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
    have ej : (A.J : Set X.Au) = A.LayerAutomorphismSet ⊤ := Set.ext fun _ => (and_iff_left trivial).symm
    have e : ∀ W : A.P, jt D (fun _ : Fin 1 => G) (fun _ => t) W 0 = A.bz 1 l W := fun W => by simp [jt, hb]
    obtain ⟨ρ, b, sh, bd⟩ := orderOfZeroOfForms_holds p X hp _ _ _ Q _ A.mp 1 (fun _ => G) (fun _ => t) D 1 hD
      (fun _ => ⟨fun s o => zs.1.1.1 s ⟨o, trivial⟩, fun W o => zs.1.1.2.1 ⟨W, o⟩, fun W w w' o => (zs.1.1.2.2 W w w' o).1⟩) (V j) (V j).2 fun i hi => by
        obtain rfl : i = 0 := by omega
        simp [e, hb, v0]
    exact ⟨ρ, b, ej ▸ sh, fun W o => e W ▸ bd W o⟩
  refine ⟨fun j z o => by simp [e4 z o, v0], ?_⟩
  choose Y hY using fun j k => exists_lineSeriesFunctionPair hp r1 fr hl (fun ψ => A.yv ⊤ x ψ (V j) k) (ri5 (V j) 1 k one_pos (zo j))
  obtain ⟨z0, z1, z2⟩ := NormedField.exists_norm_lt ℂ_[p] (k2_p0 (p := p))
  obtain ⟨ι, hι⟩ := k2_rows (Matrix.of fun i (j : Fin r) => A.yv ⊤ x (lineCharacter l z0) (V i) j.succ) fun w o => by
    have a := ec4 _ (Fin.cons 0 w) (cocycle_zero_lineCharacter hp hl z2)
    obtain ⟨b, e⟩ := unramifiedParameter_statement_holds p X hp Q A ⊤ G _ _ _ tg zs.1 (mul_ne_zero (norm_pos_iff.1 z1) t0) a.1 (e4 z0 z2) fun W v => by
      obtain ⟨i, cj⟩ := (zs.2.2 W).1 v
      refine form_zero_at_conjugate_place hp co_holds ⊤ a.1 cj ?_ (by simp [e4 z0 z2, v])
      rw [ri2 _ _ _ a.1, a.2.1, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add]
      exact congrFun o i
    have b0 : b = 0 := (mul_eq_zero.1 ((e _ trivial).symm.trans (congrFun a.2.1 0))).resolve_right (lineCharacter_sub_one_ne_zero hp hl z2 (norm_pos_iff.1 z1) x0)
    funext j
    exact (congrFun a.2.1 j.succ).symm.trans ((e _ trivial).trans (by rw [b0, zero_mul]; rfl))
  refine ⟨Y, ι, hY, fun d => hι ?_⟩
  have b := ((Pi.evalRingHom _ z0).comp ((RingHom.snd _ _).comp (lineSeriesFunctionPairs p (Set.range l)).subtype)).map_det (Matrix.of fun i k : Fin r => Y (ι i) k.succ)
  refine Eq.trans (congrArg _ (Matrix.ext fun i k => (hY _ _ _).symm)) (b.symm.trans ?_)
  exact ((Matrix.of fun i k : Fin r => Y (ι i) k.succ).det.2.1.2 z0 z2).symm.trans (by rw [d, mp_zero])
end ProPGrothendieck.HyperbolicCurves
