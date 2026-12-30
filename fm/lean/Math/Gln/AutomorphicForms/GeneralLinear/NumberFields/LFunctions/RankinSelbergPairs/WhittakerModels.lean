import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.TwistFactors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.LocalLevelBoundStatements

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (cu IsCongruenceRightInvariant)
open GeneralLinearForms.AdaptedFunctions (UniformTorusBound bd lw)
namespace Models
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {ψ : AddChar (kv v) ℂ}

section
variable {π : Representation ℂ (GLv v n) V} {Λ : Module.Dual ℂ V}
def Functional (π : Representation ℂ (GLv v n) V) (ψ : AddChar (kv v) ℂ) (Λ : Module.Dual ℂ V) : Prop := ∀ u y, Uni u → Λ (π u y) = ψ (sup 0 u) * Λ y
theorem sup_torus (a : (kv v)ˣ) (u : GLv v n) : sup 0 (torus n a * u * (torus n a)⁻¹) = a * sup 0 u := by
  rw [torus, diagonal_units_inv₂, sup, sup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · have : n - 1 - i.val = n - 1 - k.val + 1 := by omega
    simp [dg, this, pow_succ]; field_simp
  · simp
theorem Functional.shift (h : Functional π ψ Λ) (a : (kv v)ˣ) : Functional π (ψ.mulShift a) (Λ ∘ₗ π (torus n a)) := fun u y hu => by
  have := h _ (π (torus n a) y) (unipotent_diag_conj hu fun i => a ^ (n - 1 - i.val))
  rw [← torus, sup_torus, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul] at this
  exact this
theorem Functional.left (h : Functional π ψ Λ) (x : V) : Left ψ (WeightedShifting.coef π Λ x) := fun u g hu => by rw [WeightedShifting.coef, map_mul]; exact h u _ hu
theorem act_coef (ν : GLv v n →₀ ℂ) (x : V) : act ν (WeightedShifting.coef π Λ x) = WeightedShifting.coef π Λ (ν.sum fun y a => a • π y x) := by
  funext g; simp [act, WeightedShifting.coef, Finsupp.sum, map_sum]
theorem smoothOfLevel_coef {x : V} {t} (h : ∀ k ∈ PrincipalCongruenceSubgroup₉ v n t, π k x = x) : IsCongruenceRightInvariant v t (WeightedShifting.coef π Λ x) := smoothOfLevel_iff.2 fun k hk g => by simp [WeightedShifting.coef, h k hk]
theorem model_equiv {V' : Type} [AddCommGroup V'] [Module ℂ V'] {π' : Representation ℂ (GLv v n) V'} (e : π.Equiv π') : whittakerModel π' ψ ⊆ whittakerModel π ψ := by
  rintro _ ⟨Λ, x, h, rfl⟩
  obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective x
  have := e.toIntertwiningMap.isIntertwining
  exact ⟨Λ ∘ₗ e.toLinearMap, x, fun u y hu => (congrArg Λ (this u y)).trans (h u _ hu), funext fun g => congrArg Λ (this g x).symm⟩
end

theorem unique (L : Place v) (h2 : L.Howe) (h3 : L.Mirabolic) {π : Representation ℂ (GLv v (m + 1)) V} (sm : ∀ x, ∃ t ≠ 0, ∀ k ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t, π k x = x) {Λ₀ Λ : Module.Dual ℂ V}
    (h₀ : Functional π L.ψ Λ₀) (inj : ∀ x, (∀ h, Λ₀ (π (up m.le_succ h) x) = 0) → x = 0) (h : Functional π L.ψ Λ) : ∃ a : ℂ, Λ = a • Λ₀ := by
  have key : ∀ x, Λ₀ x = 0 → Λ x = 0 := fun x hx => by
    obtain ⟨t, t0, ht⟩ := sm x
    obtain ⟨ε, ε0, H⟩ := h2 (m + 1) t t0
    obtain ⟨c, e, S, le⟩ := L.exists_scale ε0
    obtain ⟨ν, H⟩ := H c e S le
    obtain ⟨a1, a2⟩ := H _ (h₀.left x) (smoothOfLevel_coef ht)
    have b1 := (H _ (h.left x) (smoothOfLevel_coef ht)).1
    rw [act_coef, inj (ν.sum _) fun g => ?_] at b1
    · simpa [WeightedShifting.coef] using b1.symm
    obtain ⟨d, hd⟩ : ∃ d, torus (m + 1) c = up m.le_succ d := ⟨dg fun i => c ^ (m - i.val), by
      rw [embed_diagonal_eq_diagonal_dite, torus]; congr 1; funext i; split_ifs with h
      · rfl
      · rw [show m + 1 - 1 - i.val = 0 by omega, pow_zero]⟩
    have e1 : act ν (WeightedShifting.coef π Λ₀ x) (torus (m + 1) c * up m.le_succ (d⁻¹ * g * d) * (torus (m + 1) c)⁻¹) = 0 := by
      by_contra ne
      obtain ⟨u, hu, k, hk, e2⟩ := (h3 _ c e _ S a2).1 _ (.inl fun a b ha _ => by rw [up_apply, dite_eq_right (by omega)]) ne
      have r := a2.right (u * 1) k hk
      have l := a2.left u 1 hu
      beta_reduce at l
      rw [← e2, l, mul_one, mul_inv_cancel, a1] at r
      exact ne (by simpa [WeightedShifting.coef, hx] using r)
    rwa [hd, ← map_inv, ← map_mul, ← map_mul, show d * (d⁻¹ * g * d) * d⁻¹ = g by group, act_coef] at e1
  by_cases z : Λ₀ = 0
  · exact ⟨0, LinearMap.ext fun x => by simp [key x (by simp [z])]⟩
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 z
  refine ⟨Λ y / Λ₀ y, LinearMap.ext fun x => ?_⟩
  have := key (Λ₀ y • x - Λ₀ x • y) (by simp [mul_comm])
  have hy : Λ₀ y ≠ 0 := hy
  simp at this ⊢; field_simp; linear_combination this

theorem tempered (L : Place v) {W : GLv v (m + 1) → ℂ} (hz : ∀ z g, ‖W (blockScalarDiagonal (m + 1) z * g)‖ = ‖W g‖) (h : ∀ σ > (0 : ℝ), UniformTorusBound 1 σ fun _ : Unit => W) : L.Tempered W := fun σ σ0 Ω hΩ => by
  obtain ⟨C, hC⟩ := h (σ / (2 * (m + 1))) (by positivity) Ω hΩ
  refine ⟨|C|, fun l o ho => ?_⟩
  have q1 := one_lt_q (v := v)
  have q0 := one_pos.trans q1
  have := hC () (fun i => L.ϖ ^ (l i.castSucc - l (Fin.last m))) o ho
  rw [← hz (L.ϖ ^ l (Fin.last m)), ← mul_assoc, embed_diagonal_eq_diagonal_dite, scalarUnit_eq_diagonal_const, diag_mul_diag₂, show (_ * _ : Fin (m + 1) → (kv v)ˣ) = fun i => L.ϖ ^ l i from funext fun i => by
    induction i using Fin.lastCases <;> simp [← _root_.zpow_add]] at this
  have e : bd 1 (σ / (2 * (m + 1))) (fun i : Fin m => L.ϖ ^ (l i.castSucc - l (Fin.last m))) =
      q v ^ ∑ i : Fin (m + 1), -((l i : ℝ) - l (Fin.last m)) * ((m : ℝ) / 2 - i.val - σ / (2 * (m + 1))) := by
    rw [Fin.sum_univ_castSucc, sub_self, neg_zero, zero_mul, add_zero, Real.rpow_sum_of_pos q0, bd]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_zpow_eq_zpow_val, _root_.norm_zpow, norm_unif L.unif, _root_.inv_zpow', ← Real.rpow_intCast, ← Real.rpow_mul q0.le]
    simp
  refine this.trans (mul_le_mul (le_abs_self C) ?_ (by rw [e]; positivity) (abs_nonneg C))
  rw [e]
  refine Real.rpow_le_rpow_of_exponent_le q1.le ?_
  have s1 : ∑ i : Fin (m + 1), (i.val : ℝ) = m * (m + 1) / 2 := by
    clear * -
    induction m with
    | zero => simp
    | succ m ih => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, ih]; simp; ring
  have s2 : ∀ i, |(l i : ℝ)| ≤ ∑ i, |(l i : ℝ)| := fun i => Finset.single_le_sum (f := fun i => |(l i : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have s3 : ∑ i : Fin (m + 1), ((l i : ℝ) - l (Fin.last m)) ≤ 2 * (m + 1) * ∑ i, |(l i : ℝ)| :=
    (Finset.sum_le_card_nsmul _ _ (2 * ∑ i, |(l i : ℝ)|) fun i _ => by linarith [s2 i, s2 (Fin.last m), le_abs_self (l i : ℝ), neg_abs_le (l (Fin.last m) : ℝ)]).trans_eq (by simp; ring)
  have s4 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ σ / (2 * (m + 1)) by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity), Finset.mul_sum] at s4
  have s5 : ∑ i : Fin (m + 1), (l (Fin.last m) : ℝ) * (m / 2 - i.val) = 0 := by rw [← Finset.mul_sum, Finset.sum_sub_distrib, s1]; simp; right; ring
  refine le_trans (le_of_eq ?_) (sub_le_sub_right s4 _)
  rw [twoRhoPairing, Int.cast_sum, Finset.sum_div, ← add_zero (_ - _), ← s5, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

variable [AdeleTopologyProperties K]
section
variable {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i)
include c
theorem smooth (x : V) : ∃ t ≠ 0, ∀ k ∈ PrincipalCongruenceSubgroup₉ v f.n t, π k x = x := by
  by_cases x0 : x = 0
  · exact ⟨1, one_ne_zero, by simp [x0]⟩
  obtain ⟨t, t0, ht⟩ := EpsilonFactors₂.DeepTwists.level v (c.cl x x0)
  exact ⟨t, t0, fun k hk => Model.inj c (funext fun g => (c.comm k x g).trans (ht k hk g))⟩
theorem global (hψ : ∀ x, ψ x = psi (ev v x)) : ∃ Λ : G K f.n → Module.Dual ℂ V, (∀ y x, WeightedShifting.coef π (Λ y) x = lw v 1 (i x) y) ∧ ∀ y, gv v y = 1 → Functional π ψ (Λ y) := by
  have bc x : ∃ φ : AdelicBoundedContinuous K f.n, ⇑φ = i x := by
    by_cases h : x = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨h, -⟩ := c.cl x h
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨.ofNormedAddCommGroup _ h.cont C hC, rfl⟩
  choose b hb using bc
  have cu x (h : x ≠ 0) : IsCuspidalFunction₂ (b x) := hb x ▸ (adelicAnalysis_cusp_holds K _ _).1 (c.cl x h).1
  have C := s_Rw_St_co1 K f.n 1
  obtain ⟨L, -, hL⟩ := C.clm 0
  let Λ (g : G K f.n) : Module.Dual ℂ V := ⟨⟨fun x => L (b x) g, fun x y => by rw [show b (x + y) = b x + b y by ext; simp [hb]]; simp⟩,
    fun a x => by dsimp only; rw [show b (a • x) = a • b x by ext; simp [hb]]; simp⟩
  have hΛ g h x : Λ g (π h x) = co 1 0 (b x) (g * finitePlaceEmbedding v h) := by
    rw [← C.rt, hb, ← funext (c.comm h x), ← hb, ← hL]; rfl
  refine ⟨Λ, fun y x => funext fun h => (hΛ y h x).trans (by rw [hb]; rfl), fun g hg u x un => ?_⟩
  by_cases x0 : x = 0
  · simp [x0]
  obtain ⟨u1, u2⟩ := Proofs₂.LocalZetaIntegral.unipotent_localEmbedding₂ (adelic_analysis_basis_statement K) v un
  rw [hΛ, Comp.comm hg, ((s_Rw_St_co2 K f.n 1 (b x) (cu x x0).1 0).2.1) _ _ ⟨u1, fun a b h e => (u1 a b (by omega)).trans (ite_eq_right e)⟩, u2, map_one, one_mul, hψ, ← hL]
  rfl
end

theorem basic (L : Place v) (h2 : L.Howe) (h3 : L.Mirabolic) (hL : IsStandard L.μ L.ψ) {f : Form K} {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) :
    ∃ Λ₀ ≠ 0, Functional π L.ψ Λ₀ ∧ (∀ Λ, Functional π L.ψ Λ → ∃ a : ℂ, Λ = a • Λ₀) ∧ (WPr K → WhittakerExponentBound.T1F K → Main.Unramified K → ∀ x, L.Tempered (WeightedShifting.coef π Λ₀ x)) := by
  obtain ⟨Λ, h1, hΛ⟩ := global c hL.1
  obtain ⟨hf, A⟩ := s_model K f v V π i c
  obtain ⟨x₀, x0⟩ := Model.exists_ne c.irr
  obtain ⟨-, M, -, -, M1, -, sm⟩ := A.level x₀ 1 x0 one_ne_zero
  obtain ⟨w, κ, F1, F2⟩ := s_LocalZetaFunction_St_fk1 K v f _ M (c.cl _ x0) M1.le sm
  have val y h (hy : gv v y = 1) : Λ y (π h x₀) = w h * κ y := (congrFun (h1 y x₀) h).trans (by rw [AdaptedFunctions.lw, F1, F2, map_mul, hy, one_mul, ((adelicAnalysis_aux_three_holds K f.n).jF v _).2.1])
  have pr y y' (hy : gv v y = 1) (hy' : gv v y' = 1) : κ y' • Λ y = κ y • Λ y' := LinearMap.ext_on_range (Model.span_top c.irr x0) fun h => by simp [val, hy, hy']; ring
  obtain ⟨η, hη⟩ := Twists.exists_centre f
  have ce x z : π (blockScalarDiagonal f.n z) x = cu η v z • x := by
    by_cases x0 : x = 0
    · simp [x0]
    exact A.inj (funext fun g => by rw [c.comm, Twists.centre hη (c.cl x x0), map_smul]; rfl)
  have sm := smooth c
  obtain ⟨n, hn, φ, hφ⟩ := f
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have inj x (h : ∀ y g, gv v y = 1 → Λ y (π (up m.le_succ g) x) = 0) : x = 0 := by_contra fun x0 => (c.cl x x0).1.ne
    (Growth.LocalLevelBoundSteps.inj K v m 1 hn φ hφ _ one_ne_zero (c.cl x x0) _ (Model.self_mem _) fun y g hy => by
      rw [Proofs₂.NewformTheorem.blockEmbedding_localEmbedding reductionTheory_matrix_holds (adelicAnalysis_aux_three_holds K _) (adelicAnalysis_aux_three_holds K _)]
      exact (congrFun (h1 y x) _).symm.trans (h y g hy))
  obtain ⟨y, g, hy, ne⟩ : ∃ y g, gv v y = 1 ∧ Λ y (π (up m.le_succ g) x₀) ≠ 0 := by
    by_contra! h; exact x0 (inj _ h)
  have κ0 : κ y ≠ 0 := right_ne_zero_of_mul (val y _ hy ▸ ne)
  refine ⟨Λ y, fun e => ne (by simp [e]), hΛ y hy, fun l hl => unique L h2 h3 sm (hΛ y hy) (fun x hx => inj x fun y' g hy' => ?_) hl, fun hw t1 un x => ?_⟩
  · have := DFunLike.congr_fun (pr y' y hy' hy) (π (up m.le_succ g) x)
    rw [LinearMap.smul_apply, LinearMap.smul_apply, hx, smul_zero] at this
    exact (smul_eq_zero.1 this).resolve_left κ0
  by_cases x0 : x = 0
  · exact fun σ _ Ω _ => ⟨0, by simp [x0, WeightedShifting.coef]⟩
  refine tempered L (fun z g => ?_) fun σ σ0 => ?_
  · rw [WeightedShifting.coef, map_mul, Module.End.mul_apply, ce, map_smul, norm_smul, cu, hη.1.abs, one_mul, WeightedShifting.coef]
  rw [h1]
  exact s_FiniteTemperedness_St_ptF K v m φ hφ (fun m0 φ' w κ μ => s_FiniteTemperedness_St_good K v m φ hφ φ' w κ μ m0 hw
    (fun f u α hf hr => t1 u f 0 α (hf.mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) hr) (s_TemperedEverywhere_flatTypesOfWeakProducts K m hw t1)
    (hf.mono fun u ⟨a, ha⟩ => ⟨a, ha, un _ u a ha⟩)) _ y (c.cl x x0) hy σ σ0
end Models
open Models

theorem s_models (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h2 : St_howe K) (h3 : St_mirabolic K) : St_models K := fun v L hL f hf c => by
  obtain ⟨a, ha⟩ : ∃ a : (kv v)ˣ, (c.val : kv v) = a := ⟨Units.map (Int.castRingHom (kv v)).toMonoidHom c, rfl⟩
  rw [ha]
  intro ψ
  have C := (free K).1
  have eq : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GLv v f.n) V) i, IsComponent f π i → whittakerModel π ψ = model f ψ := fun V _ _ π i h => by
    obtain ⟨φ, hφ⟩ := C.ne f hf
    obtain ⟨V', -, π', h'⟩ := C.ex f v φ hφ
    exact Set.Subset.antisymm (fun W m => ⟨V', π', h', model_equiv (C.uniq f v _ _ _ _ _ _ h' h).some m⟩) fun W ⟨_, _, h', m⟩ => model_equiv (C.uniq f v _ _ _ _ _ _ h h').some m
  obtain ⟨φ, hφ⟩ := C.ne f hf
  obtain ⟨V, -, π, h⟩ := C.ex f v φ hφ
  obtain ⟨Λ₀, ne, h₀, un, te⟩ := basic L (h2 v L) (h3 v L) hL h
  have all : ∀ W ∈ whittakerModel π ψ, ∃ x, W = WeightedShifting.coef π (Λ₀ ∘ₗ π (torus f.n a)) x := by
    rintro _ ⟨Λ, x, hΛ, rfl⟩
    have := Functional.shift hΛ a⁻¹
    rw [show ψ.mulShift _ = L.ψ from AddChar.ext _ _ fun x => by simp [ψ]] at this
    obtain ⟨b, hb⟩ := un _ this
    refine ⟨b • x, funext fun g => ?_⟩
    have := DFunLike.congr_fun hb (π (torus f.n a) (π g x))
    rw [LinearMap.comp_apply, ← Module.End.mul_apply (π _), ← map_mul, show torus f.n a⁻¹ = (torus f.n a)⁻¹ by rw [torus, torus, diagonal_units_inv₂]; congr 1, inv_mul_cancel] at this
    simpa [WeightedShifting.coef] using this
  refine ⟨?_, eq, ?_⟩ <;> rw [← eq _ π _ h]
  · obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ne
    exact ⟨_, ⟨_, x, h₀.shift a, rfl⟩, Function.ne_iff.2 ⟨(torus f.n a)⁻¹, by simpa [WeightedShifting.coef] using hx⟩⟩
  intro W hW
  obtain ⟨x, rfl⟩ := all W hW
  refine ⟨⟨(h₀.shift a).left x, (smooth h x).imp fun t ht => ⟨ht.1, smoothOfLevel_coef ht.2⟩⟩, fun W0 => Set.Subset.antisymm ?_ fun W' hW' => ?_, fun hw t1 u σ σ0 Ω hΩ => ?_⟩
  · rintro _ ⟨ν, rfl⟩
    exact ⟨_, _, h₀.shift a, act_coef ν x⟩
  · obtain ⟨y, rfl⟩ := all W' hW'
    obtain ⟨ν, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (Model.span_top h.irr (x := x) (by rintro rfl; exact W0 (funext fun g => by simp [WeightedShifting.coef])) ▸ Submodule.mem_top (x := y))
    exact ⟨ν, act_coef ν x⟩
  · obtain ⟨B, hB⟩ := te hw t1 u x σ σ0 _ (hΩ.image (continuous_const_mul (torus f.n a)))
    refine ⟨B, fun l o ho => le_of_eq_of_le ?_ (hB l _ ⟨o, ho, rfl⟩)⟩
    rw [WeightedShifting.coef, WeightedShifting.coef, LinearMap.comp_apply, ← Module.End.mul_apply (π _), ← map_mul, ← mul_assoc, ← mul_assoc, torus, diag_mul_diag₂, diag_mul_diag₂, mul_comm (_ : Fin f.n → (kv v)ˣ)]

end GeneralLinearForms.Pairs
