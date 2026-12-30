import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.PrescribedLocalComponents

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Pairs.Global
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN LocalTorusSeries FactorsOverPlaces cu IsTrivialAtInfinityAndOn₂ iteratedLocalOperators)
open GeneralLinearForms.Proofs₂.ZetaIntegralOneSide (mv LocalFactorRemainder ph)

variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {S : Finset (Pl K)}
theorem unipotent_iff_zs_zero {R : Type} [CommRing R] {y : GL (Fin n) R} : Uni y ↔ IsUnipotentTrivialColumns₂ 0 y := ((reductionTheory_matrix_holds R n).z0 y).2.1
theorem unipotent_archComponent {y : G K n} (h : Uni y) : Uni (glInfiniteComponent y) := unipotent_iff_zs_zero.2 ((((reductionTheory_matrix_holds _ n).map _ pinf).2.2.2 y).2.2.2 0 (unipotent_iff_zs_zero.1 h))
theorem unipotent_archEmbedding {y : GL (Fin n) (EE K)} (h : Uni y) : Uni (jE y : G K n) := fun a b ab => (adelic_analysis_basis_statement K).ext _ _
  ((congrArg (fun g : GL (Fin n) (EE K) => g.val a b) ((adelicAnalysis_aux_three_holds K n).jE y).1).trans (by rw [h a b ab]; split_ifs <;> simp)) fun v =>
  (congrArg (fun g : GLv v n => g.val a b) (((adelicAnalysis_aux_three_holds K n).jE y).2 v)).trans (by rw [uni_one a b ab]; split_ifs <;> simp)
theorem map_up {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (le : m ≤ n) (h : GL (Fin m) R) : GeneralLinearGroup.map f (up le h) = up le (GeneralLinearGroup.map f h) :=
  ((reductionTheory_matrix_holds R n).map _ f).2.1 m le h
theorem lastRow_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (h : GL (Fin m) R) : lastRow₄ (GeneralLinearGroup.map f h) = f ∘ lastRow₄ h :=
  (((reductionTheory_matrix_holds R m).map _ f).2.2.2 h).1
theorem exists_unipotent_mul_isIntegralOffPlaces {h : G K m} (hh : ∀ u ∉ S, NK u h) : ∃ y, Uni y ∧ glInfiniteComponent y = 1 ∧ (∀ u ∈ S, gv u y = 1) ∧ IsIntegralOffPlaces S (y * h) := by
  obtain ⟨y, x, k, y1, y2, y3, hx, -, -, hk, e⟩ := s_GammaMultiplicativity_adelicIwasawaSplitting K m S h hh
  exact ⟨y, y1, y2, y3, fun u hu => by simpa [e, hx.2 u hu, ((adelicAnalysis_aux_three_holds K m).jE _).2] using hk u⟩

section
variable {Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ} (hΦ : ∀ u ∈ S, IsLocallyConstant (Φ u) ∧ HasCompactSupport (Φ u))
theorem fin_off (Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ) {u} (hu : u ∉ S) (x : Fin m → Ad K) :
    finitePart S Φ x = if ‖pv u ∘ x‖ ≤ 1 then finitePart S Φ (x - ev u ∘ pv u ∘ x) else 0 := by
  have B := (adelic_analysis_basis_statement K).ev u
  have e : ∀ w ≠ u, pv w ∘ (x - ev u ∘ pv u ∘ x) = pv w ∘ x := fun w hw => funext fun i => by simp [(B _).2.2 w hw]
  have e0 : pv u ∘ (x - ev u ∘ pv u ∘ x) = 0 := funext fun i => by simp [(B _).2.1]
  unfold finitePart
  by_cases h : ‖pv u ∘ x‖ ≤ 1
  · rw [ite_eq_left h]
    refine if_congr (forall₂_congr fun w _ => ?_) (Finset.prod_congr rfl fun w hw => by rw [e w fun h => hu (h ▸ hw)]) rfl
    by_cases hw : w = u
    · subst hw; simp [e0, h]
    · rw [e w hw]
  · rw [ite_eq_right h, ite_eq_right fun H => h (H u hu)]
include hΦ
theorem fin_cont : Continuous (finitePart S Φ) := by
  have B := adelic_analysis_basis_statement K
  obtain ⟨e, -, he⟩ := B.ex 0 (fun u => if u ∈ S then 0 else 1) (.of_forall fun u => by split_ifs <;> simp)
  have : IsClopen {x : Fin m → Ad K | ∀ u ∉ S, ‖pv u ∘ x‖ ≤ 1} := by
    convert isClopen_iInter_of_finite fun i : Fin m => B.opn.preimage (f := fun x : Fin m → Ad K => e * x i) (by fun_prop)
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, IsIntegralAdele₂, map_mul, he, pi_norm_le_iff_of_nonneg zero_le_one, Function.comp]
    exact ⟨fun h i u => by split_ifs with hu; exacts [by rw [zero_mul, norm_zero]; exact zero_le_one, by rw [one_mul]; exact h u hu i], fun h u hu i => by have := h i u; rwa [ite_eq_right hu, one_mul] at this⟩
  refine Continuous.if (by rw [this.frontier_eq]; simp) (continuous_finsetProd _ fun u hu => (hΦ u hu).1.continuous.comp ?_) continuous_const
  exact continuous_pi fun i => (B.cont.2.2 u).1.comp (continuous_apply i)
theorem fin_bound : ∃ (M : (Ad K)ˣ) (C : ℝ), ∀ x, ‖finitePart S Φ x‖ ≤ C ∧ (finitePart S Φ x ≠ 0 → ∀ i, IsIntegralAdele₂ (M.val * x i)) := by
  have : ∀ u : Pl K, ∃ (t : kv u) (C : ℝ), t ≠ 0 ∧ (u ∈ S → ∀ x, ‖Φ u x‖ ≤ C ∧ (Φ u x ≠ 0 → ‖t‖ * ‖x‖ ≤ 1)) := fun u => by
    by_cases hu : u ∈ S
    swap; · exact ⟨1, 0, one_ne_zero, fun h => (hu h).elim⟩
    obtain ⟨C, hC⟩ := (hΦ u hu).1.continuous.bounded_above_of_compact_support (hΦ u hu).2
    obtain ⟨B, B0, hB⟩ := (hΦ u hu).2.isCompact.isBounded.exists_pos_norm_le
    obtain ⟨L, -⟩ := exists_standard' K
    obtain ⟨_, t, -, ht⟩ := (L u).exists_scale (inv_pos.2 B0)
    exact ⟨t, C, t.ne_zero, fun _ x => ⟨hC x, fun h => (mul_le_mul ht (hB x (subset_tsupport _ h)) (norm_nonneg _) (inv_pos.2 B0).le).trans (inv_mul_cancel₀ B0.ne').le⟩⟩
  choose t C t0 h using this
  obtain ⟨M, hM, ht⟩ := s_GammaMultiplicativity_existsSmallModulus K S t t0
  refine ⟨M, ∏ u ∈ S, C u, fun x => ?_⟩
  have p : ‖∏ u ∈ S, Φ u (pv u ∘ x)‖ ≤ ∏ u ∈ S, C u := by rw [norm_prod]; exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun u hu => (h u hu _).1
  unfold finitePart
  split_ifs with hx
  swap; · exact ⟨by rw [norm_zero]; exact (norm_nonneg _).trans p, fun h => (h rfl).elim⟩
  refine ⟨p, fun ne i u => ?_⟩
  rw [map_mul, norm_mul]
  have := norm_le_pi_norm (pv u ∘ x) i
  by_cases hu : u ∈ S
  · exact (mul_le_mul (ht u hu) this (norm_nonneg _) (norm_nonneg _)).trans ((h u hu _).2 (Finset.prod_ne_zero_iff.1 ne u hu))
  · rw [hM.2.2 u hu, one_mul]; exact this.trans (hx u hu)
end

theorem smoothUnipotentInvariant_left {v : Pl K} {ψ : AddChar (kv v) ℂ} {d : Datum v n m} (h : d ∈ rankinSelbergData {W | IsWhittaker ψ W} {W | IsWhittaker ψ⁻¹ W}) (le : m ≤ n) : SmN v (d.left le) := by
  obtain ⟨⟨l, t, t0, ht⟩, ⟨l', t', t0', ht'⟩, h1, h2⟩ := h
  obtain ⟨r, r0, hr⟩ := levelInvariant_row h1 h2
  obtain ⟨s, s0, -, s1, s2⟩ := exists_small t0 t0'
  obtain ⟨x, x0, -, x1, x2⟩ := exists_small s0 r0
  refine ⟨fun y g hy => ?_, x, x0, smoothOfLevel_iff.2 fun k hk g => ?_⟩
  · have : ψ (sup 0 y) * ψ⁻¹ (sup 0 y) = 1 := by rw [← AddChar.mul_apply, mul_inv_cancel, AddChar.one_apply]
    simp only [Datum.left, map_mul, l _ _ (uni_up le hy).1, (uni_up le hy).2, l' _ _ hy, lastRow_unipotent_mul₄ hy]
    rw [mul_mul_mul_comm, this, one_mul]
  · simp only [Datum.left, map_mul, smoothOfLevel_iff.1 ht _ (Kl_up le (Kl_mono (x1.trans s1) hk)), smoothOfLevel_iff.1 ht' _ (Kl_mono (x1.trans s2) hk), lastRow_mul₂, hr _ (Kl_mono x2 hk)]

variable [AdeleTopologyProperties K]
open TestFunctionZetaNonvanishing in
theorem integral_split {H : G K m → ℂ} {f : ∀ u : Pl K, GLv u m → ℂ} {α : GL (Fin m) (EE K) → ℂ} (ϖ : ∀ u : Pl K, (kv u)ˣ) (hϖ : ∀ u, Unif u (ϖ u)) (c : Continuous H) (z : IsInvariantUnipotentTrivialColumns 0 H) (i : Integrable H (qm K m 0))
    (hf : ∀ u ∈ S, SmN u (f u)) (e : ∀ h, IsIntegralOffPlaces S h → H h = (∏ u ∈ S, f u (gv u h)) * α (glInfiniteComponent h)) :
    ∫ h in {h | ∀ u ∉ S, NK u h}, H h ∂qm K m 0 = (∏ u ∈ S, LocalTorusSeries u (ϖ u) (f u)) * ∫ h in {h | ∀ u, NK u h}, α (glInfiniteComponent h) ∂qm K m 0 := by
  have C := adelicAnalysis_aux_three_holds K m
  have D := (isClosed_Dm (m := m) reduction_theory_first_euler_statement S).measurableSet
  have e' : ∀ h ∈ ZetaIntegrationDomain K m S, H h = (∏ u ∈ S, f u (gv u h)) * α (glInfiniteComponent h) := fun h hh => by
    obtain ⟨y, y1, y2, y3, hy⟩ := exists_unipotent_mul_isIntegralOffPlaces hh
    rw [← z y h (unipotent_iff_zs_zero.1 y1), e _ hy, map_mul, y2, one_mul, Finset.prod_congr rfl fun u hu => by rw [map_mul, y3 u hu, one_mul]]
  by_cases h0 : ∀ u ∈ S, ∃ x, f u x ≠ 0
  swap
  · push Not at h0
    obtain ⟨u, hu, h0⟩ := h0
    rw [Finset.prod_eq_zero hu (by simp [LocalTorusSeries, GammaMultiplicativity.mK, h0]), zero_mul]
    exact setIntegral_eq_zero_of_forall_eq_zero fun h hh => by rw [e' h hh, Finset.prod_eq_zero hu (h0 _), zero_mul]
  choose! x hx using h0
  obtain ⟨y, y1, y2, y3, -⟩ := mv adelicAnalysis_aux_three_holds S (1 : G K m) x
  have a : α = fun g => H (jE g * y) / ∏ u ∈ S, f u (x u) := funext fun g => by
    rw [e _ fun u hu => by simp [y2 u hu, (C.jE _).2], Finset.prod_congr rfl fun u hu => by rw [map_mul, (C.jE _).2, ← map_one (gv u), ← map_mul, y1 u hu],
      mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 hx), map_mul, y3, mul_one, (C.jE _).1]
  have ca : Continuous fun h : G K m => α (glInfiniteComponent h) := by have := C.cont.1; have := C.cont.2.1; rw [a]; fun_prop
  have := s_GammaMultiplicativity_St_facP K m S ϖ ((ZetaIntegrationDomain K m S).indicator H) ((ZetaIntegrationDomain K m S).indicator fun h => α (glInfiniteComponent h)) f hϖ ⟨fun h => ?_, fun u hu x h => ?_⟩ hf
    (c.measurable.indicator D) (ca.measurable.indicator D) (fun y g hy => ?_) (i.indicator D)
  · rw [integral_indicator D, setIntegral_indicator D] at this
    refine this.trans ?_
    congr 3; symm
    ext h; exact ⟨fun H => ⟨fun u _ => H u, fun u _ => H u⟩, fun H u => if hu : u ∈ S then H.1 u hu else H.2 u hu⟩
  · by_cases hh : h ∈ ZetaIntegrationDomain K m S <;> simp [hh, e' h]
  · have : h * finitePlaceEmbedding u x ∈ ZetaIntegrationDomain K m S ↔ h ∈ ZetaIntegrationDomain K m S := forall₂_congr fun w hw => by
      simp only [NK, map_mul, (C.jF u x).2.2 w fun h => hw (h ▸ hu), mul_one]
    simp only [Set.indicator, this, map_mul, (C.jF u x).1, mul_one]
  · simp only [Set.indicator, mul_mem_Dm_iff_of_zs reductionTheory_matrix_holds S y g hy, a, map_mul, mul_assoc, z _ _ (unipotent_iff_zs_zero.1 (unipotent_archEmbedding (unipotent_archComponent (unipotent_iff_zs_zero.2 hy))))]

theorem unfolded_reg (le : m ≤ n) (m0 : 0 < m) (c : K) {Φ : (Fin m → Ad K) → AdelicBoundedContinuous K n} {φ' : AdelicBoundedContinuous K m} (h : Continuous Φ) (h1 : ∀ x, IsInvariantRationalUnipotentFromRow n (Φ x)) (h2 : IsInvariantRationalUnipotentFromRow m φ') (s : ℂ) :
    Continuous (unfolded le c Φ φ' s) ∧ IsInvariantUnipotentTrivialColumns 0 (unfolded le c Φ φ' s) := by
  have H := s_Rw_St_half K m n le c Φ h h1
  have l := (reduction_theory_aux_two K m).lnd.1
  refine ⟨((H.cont 0 m0).mul (co_cont _ 0 _)).mul (by fun_prop), fun y g hy => ?_⟩
  have z := ((reductionTheory_matrix_holds _ m).z0 y).2.2.1.1 (unipotent_iff_zs_zero.2 hy)
  have := H.unipotentEquivariant 0 m0 y g z
  unfold unfolded
  rw [this, (s_Rw_St_co2 K m _ φ' h2 0).2.1 y g z, TestFunctionZetaNonvanishing.logNormDet_unipotent_mul₄ reductionTheory_matrix_holds reduction_theory_aux_two y g (unipotent_iff_zs_zero.2 hy), mul_mul_mul_comm,
    ZetaIntegralOneSide.psi_cancel adelic_analysis_additive_character, one_mul]

def fam (S : Finset (Pl K)) (Φ : ∀ u : Pl K, (Fin m → kv u) → ℂ) (F : (Fin m → EE K) → AdelicBoundedContinuous K n) (x : Fin m → Ad K) : AdelicBoundedContinuous K n := (if m = n then finitePart S Φ x else 1) • F (pinf ∘ x)
def arch (le : m ≤ n) (β : (Fin m → EE K) → GL (Fin n) (EE K) → ℂ) (β' : GL (Fin m) (EE K) → ℂ) (s : ℂ) (y : GL (Fin m) (EE K)) : ℂ :=
  β (lastRow₄ y) (up le y) * β' y * exp ((s - (n - m) / 2) * lnd (jE y : G K m))
structure Side (c : K) (S : Finset (Pl K)) (a b : Sys K) (d : ∀ u : Pl K, Datum u n m) (F : (Fin m → EE K) → AdelicBoundedContinuous K n) (φ' : AdelicBoundedContinuous K m)
    (β : (Fin m → EE K) → GL (Fin n) (EE K) → ℂ) (β' : GL (Fin m) (EE K) → ℂ) : Prop where
  cont : Continuous F
  first y : Good c S a (fun u => (d u).W) (F y) (β y)
  second : Good (-c) S b (fun u => (d u).W') φ' β'
  nice : Nice φ'
  lt : m < n → (∀ y, F y = F 0) ∧ Nice (F 0)
  eq : m = n → ∀ N : ℕ, ∃ C, ∀ y, (1 + ‖y‖) ^ N * ‖F y‖ ≤ C
  loc : ∀ u ∈ S, ∃ ψ, d u ∈ rankinSelbergData {W | IsWhittaker ψ W} {W | IsWhittaker ψ⁻¹ W}
  unit : ∀ u ∉ S, ∀ z ∈ a u + b u, ‖z‖ = 1
variable {a b : Sys K} {d : ∀ u : Pl K, Datum u n m} {F : (Fin m → EE K) → AdelicBoundedContinuous K n} {φ' : AdelicBoundedContinuous K m} {β : (Fin m → EE K) → GL (Fin n) (EE K) → ℂ} {β' : GL (Fin m) (EE K) → ℂ}
theorem Side.family {c : K} (h : Side c S a b d F φ' β β') : IsFamily (fam S (fun u => (d u).Φ) F) φ' := by
  have t : ∀ u ∈ S, IsLocallyConstant (d u).Φ ∧ HasCompactSupport (d u).Φ := fun u hu => let ⟨_, h⟩ := h.loc u hu; h.2.2
  refine ⟨⟨?_, fun x => ⟨fun γ g hγ => ?_, fun i i0 hi g => ?_⟩⟩, ⟨h.second.cu, h.nice.1, h.nice.2.ex⟩, fun lt => ?_, fun e N => ?_⟩
  · refine Continuous.smul (M := ℂ) ?_ (h.cont.comp (continuous_pi fun i => (adelic_analysis_basis_statement K).cont.1.comp (continuous_apply i)))
    split_ifs; exacts [fin_cont t, continuous_const]
  · simp only [fam, BoundedContinuousFunction.smul_apply, (h.first _).cu.1 γ g hγ]
  · have := (h.first (pinf ∘ x)).cu.2 i i0 hi g
    simp only [fam, BoundedContinuousFunction.smul_apply, smul_eq_mul, avg, integral_const_mul] at this ⊢
    rw [this, mul_zero]
  · have : ∀ x, fam S (fun u => (d u).Φ) F x = F 0 := fun x => by rw [fam, ite_eq_right lt.ne, one_smul, (h.lt lt).1]
    simp only [this]
    exact ⟨fun _ => trivial, (h.lt lt).2.1, (h.lt lt).2.2.ex⟩
  · obtain ⟨M, C, hC⟩ := fin_bound t
    obtain ⟨B, hB⟩ := h.eq e (N * m)
    have C0 := (norm_nonneg _).trans (hC 0).1
    have B0 : 0 ≤ B := le_trans (by positivity) (hB 0)
    refine ⟨M, C * B, fun x => ?_⟩
    rw [fam, ite_eq_left e, norm_smul]
    by_cases h0 : finitePart S (fun u => (d u).Φ) x = 0
    · rw [h0, norm_zero, zero_mul]; exact mul_nonneg (mul_nonneg C0 B0) (Finset.prod_nonneg fun i _ => TorusIntegralRootProduct.decayWeight_nonneg_adele _ _ _)
    simp only [gz, (hC x).2 h0, ite_true, Finset.prod_inv_distrib]
    rw [mul_assoc, ← div_eq_mul_inv]
    refine mul_le_mul (hC x).1 ((le_div_iff₀' (by positivity)).2 (le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hB _))) (norm_nonneg _) C0
    refine (Finset.prod_le_prod₀ (g := fun _ => (1 + ‖pinf ∘ x‖) ^ N) (fun _ _ => by positivity) fun i _ => ?_).trans (by simp [pow_mul])
    gcongr; exact norm_le_pi_norm (pinf ∘ x) i

theorem Side.integral (c : ℤˣ) {c' : K} (hc : c.val = c') (h : Side c' S a b d F φ' β β') (h1 : St_cells K) (h13 : St_unfold K) (h14 : St_euler K) (L : ∀ u : Pl K, Place u) (le : m ≤ n) (m0 : 0 < m)
    (U : IsUnramifiedCharacterOff (1 : K) S) {s : ℂ} (hs : n + 1 ≤ s.re) : ∫ g, unfolded le c' (fam S (fun u => (d u).Φ) F) φ' s g ∂qm K m 0 =
      (∫ g in {g | ∀ u, NK u g}, arch le β β' s (glInfiniteComponent g) ∂qm K m 0) * partialL S (fun u => ten (a u) (b u)) s * ∏ u ∈ S, zeta (L u).μ (L u).ϖ n ((d u).left le) s := by
  subst hc
  have f := h.family
  have r := unfolded_reg le m0 (c.val : K) f.first.1 (fun x => (f.first.2 x).1) f.second.1.1 s
  have sm : ∀ u ∈ S, SmN u (power n ((d u).left le) s) := fun u hu => let ⟨_, h⟩ := h.loc u hu; smoothUnipotentInvariant_power n (smoothUnipotentInvariant_left h le) s
  rw [h14 n m le _ φ' S a b c s m0 f U hs fun u hu => ⟨fun x => ?_, h.second.sat u hu, h.unit u hu, fun e x => ?_⟩,
    integral_split (α := arch le β β' s) (fun u => (L u).ϖ) (fun u => (L u).unif) r.1 r.2 ((h13 n m le _ _ m0 f).1 c s hs) sm fun g hg => ?_,
    Finset.prod_congr rfl (g := fun u => zeta (L u).μ (L u).ϖ n ((d u).left le) s) fun u hu => ?_]
  · ring
  · obtain ⟨t, t0, ht⟩ := (sm u hu).2
    exact tsum_congr fun l => ((h1 u (L u) m).1 _ t l t0 ht).symm
  · obtain ⟨T, -, hT⟩ := (s_Rw_St_co1 K n (c.val : K)).clm 0
    have p := character_mul_exp_split_places (χ := 1) ⟨continuous_const, by simp, by simp⟩ (fun u _ => ⟨1, fun _ _ _ => by simp⟩) (s - (n - m) / 2) hg
    have e : finitePart S (fun u => (d u).Φ) (lastRow₄ g) = ∏ u ∈ S, (d u).Φ (lastRow₄ (gv u g)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
      rw [finitePart, ite_eq_left fun u hu => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by rw [lastRow_succ]; exact (mem_integralGL_iff_norm_det_eq_one.1 (hg u hu)).1 _ i]
      exact Finset.prod_congr rfl fun u _ => congrArg _ (lastRow_map _ g).symm
    have gu : ∀ u, gv u (up le g) = up le (gv u g) := fun u => map_up _ le g
    simp only [cu, MonoidHom.one_apply, one_mul] at p
    rw [unfolded, ← hT, fam, map_smul, BoundedContinuousFunction.smul_apply, hT, (h.first _).fac _ fun u hu => gu u ▸ up_mem_KO le (hg u hu), h.second.fac _ hg, p, e, arch,
      show glInfiniteComponent (up le g) = up le (glInfiniteComponent g) from map_up _ le g, show lastRow₄ (glInfiniteComponent g) = pinf ∘ lastRow₄ g from lastRow_map _ g]
    simp only [power, Datum.left, gu, Finset.prod_mul_distrib, smul_eq_mul]
    split_ifs
    · ring
    · rw [Finset.prod_const_one]; ring
  · exact GodementJacquet.ConvolutionCommutation.sat_smul symmetric_functions_aux_one u _ _ _ ((h.first _).sat u hu)
  · have : pinf ∘ (x - ev u ∘ pv u ∘ x) = pinf ∘ x := funext fun i => by simp [((adelic_analysis_basis_statement K).ev u _).1]
    simp only [fam, ite_eq_left e, this]
    rw [fin_off _ hu x, ite_smul, zero_smul]

end GeneralLinearForms.Pairs.Global
