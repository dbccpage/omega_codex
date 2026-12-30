import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.ArchimedeanVectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.TwistFactors

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN LocalTorusSeries FactorsOverPlaces cu IsTrivialAtInfinityAndOn₂ iteratedLocalOperators)
open GeneralLinearForms.Proofs₂.ZetaIntegralOneSide (mv LocalFactorRemainder ph)
namespace Global

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m : ℕ} {S : Finset (Pl K)}
theorem det_uni {u : Pl K} {y : GLv u n} (h : Uni y) : GeneralLinearGroup.det y = 1 := Units.ext (uni_det h)
theorem whittaker_twist {θ : (Ad K)ˣ →* ℂ} (hθ : IsChar θ) {u : Pl K} {ψ} {W : GLv u n → ℂ} (h : IsWhittaker ψ W) : IsWhittaker ψ (twist (cu θ u) W) := by
  obtain ⟨l, t, t0, ht⟩ := h
  obtain ⟨M, -, hM⟩ := (s_IwahoriForms_St_chU K θ hθ).2 n
  obtain ⟨s, s0, -, s1, s2⟩ := exists_small t0 (Model.localComponent_idele_val_ne_zero (v := u) M)
  refine ⟨fun y g hy => by simp only [twist, l y g hy, map_mul, det_uni hy, one_mul, mul_assoc], s, s0, smoothOfLevel_iff.2 fun k hk g => ?_⟩
  have := (s_LocalZetaFunction_levelIffLocalLevel K u n M _).1 (Model.lev_one hM) k (Kl_mono s2 hk) (finitePlaceEmbedding u g)
  simp only [twist, smoothOfLevel_iff.1 ht k (Kl_mono s1 hk), ZetaIntegralOneSide.localCharacter_det adelic_analysis_basis_statement adelicAnalysis_aux_three_holds reductionTheory_matrix_holds]
  rw [map_mul (finitePlaceEmbedding u), this]
theorem Good.neg {c : K} {a W} {φ : AdelicBoundedContinuous K n} {β} (h : Good c S a W φ β) : Good (- -c) S a W φ β := (neg_neg c).symm ▸ h

structure Pre (c : K) (ψ : ∀ u : Pl K, AddChar (kv u) ℂ) (S : Finset (Pl K)) (a : Sys K) (η : (Ad K)ˣ →* ℂ) (M : (Ad K)ˣ) (W : ∀ u : Pl K, GLv u n → ℂ) (V : Submodule ℂ (AdelicBoundedContinuous K n)) : Prop where
  md : IsModulus₂ S M
  spc : Growth.Spc V
  loc : ∀ u ∈ S, IsWhittaker (ψ u) (W u) ∧ W u 1 = 1 ∧ IsCongruenceRightInvariant u (pv u M.val) (W u)
  ex : ∃ φ ∈ V, IsSmoothVector₃ φ ∧ co c 0 φ 1 = 1
  mem : ∀ φ ∈ V, In η S a φ ∧ Lev Set.univ M φ ∧ ∃ κ, FactorsOverPlaces S (co c 0 φ) W κ
  unit : ∀ u ∉ S, ∀ z ∈ a u, ‖z‖ = 1
theorem Pre.act {c : K} {ψ a η M W} {V : Submodule ℂ (AdelicBoundedContinuous K n)} (h : Pre c ψ S a η M W V) (ν : ∀ u : Pl K, GLv u n →₀ ℂ) : ∃ T : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n, (∀ φ, ⇑(T φ) = iteratedLocalOperators S ν φ) ∧
    ∀ φ ∈ V, (IsSmoothVector₃ φ → Nice (T φ)) ∧ Good c S a (fun u => act (ν u) (W u)) (T φ) fun y => co c 0 φ (jE y) :=
  let ⟨T, H⟩ := exists_act S ν
  ⟨T, fun φ => (H φ).1, fun φ m => let ⟨i, l, _, F⟩ := h.mem φ m; ⟨fun s => (H φ).2.1 ⟨s, hasLevel_of_level_univ l⟩, (H φ).2.2 _ _ _ _ _ i F fun u hu => (h.loc u hu).2.1⟩⟩
theorem Vec.side {c : K} {a b} {d : ∀ u : Pl K, Datum u n m} {V} {F : (Fin m → EE K) → AdelicBoundedContinuous K n} {φ' β β'} (h : Vec V F) (T : AdelicBoundedContinuous K n →L[ℂ] AdelicBoundedContinuous K n) (nT : ∀ φ ∈ V, IsSmoothVector₃ φ → Nice (T φ))
    (h1 : ∀ y, Good c S a (fun u => (d u).W) (T (F y)) (β y)) (h2 : Good (-c) S b (fun u => (d u).W') φ' β') (h3 : Nice φ')
    (h4 : ∀ u ∈ S, ∃ ψ, d u ∈ rankinSelbergData {W | IsWhittaker ψ W} {W | IsWhittaker ψ⁻¹ W}) (h5 : ∀ u ∉ S, ∀ z ∈ a u, ‖z‖ = 1) (h6 : ∀ u ∉ S, ∀ z ∈ b u, ‖z‖ = 1) : Side c S a b d (fun y => T (F y)) φ' β β' :=
  ⟨T.continuous.comp h.cont, h1, h2, h3, fun lt => ⟨fun y => congrArg T ((h.lt lt).1 y), nT _ (h.mem 0) (h.lt lt).2⟩, fun e N => let ⟨C, hC⟩ := h.eq e N; ⟨‖T‖ * C, fun y =>
    (mul_le_mul_of_nonneg_left (T.le_opNorm _) (by positivity)).trans (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _))⟩, h4,
    fun u hu z hz => (Multiset.mem_add.1 hz).elim (h5 u hu z) (h6 u hu z)⟩
theorem norm_eq_one_of_chAt {θ : (Ad K)ˣ →* ℂ} (hθ : IsChar θ) {u z} (h : IsUnramifiedWithValueAt θ u z) : ‖z‖ = 1 := by
  obtain ⟨ϖ, hϖ⟩ := TestFunctionZetaNonvanishing.exUnif u
  rw [← zpow_one z, ← h ϖ 1 hϖ, hθ.abs]
theorem unit_map {a : Sys K} {f : Pl K → ℂ → ℂ} (h : ∀ u ∉ S, ∀ z ∈ a u, ‖z‖ = 1) (hf : ∀ u ∉ S, ∀ z, ‖f u z‖ = ‖z‖) : ∀ u ∉ S, ∀ z ∈ (a u).map (f u), ‖z‖ = 1 := fun u hu z hz => by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [hf u hu, h u hu y hy]

theorem core (h1 : St_cells K) (h13 : St_unfold K) (h14 : St_euler K) (h15 : St_poisson K) (h18 : St_exchange K) (L : ∀ u : Pl K, Place u) (hL : ∀ u, IsStandard (L u).μ (L u).ψ)
    (le : m ≤ n) (m0 : 0 < m) (U : IsUnramifiedCharacterOff (1 : K) S) {a b η η' M M' W W'} {V : Submodule ℂ (AdelicBoundedContinuous K n)} {V' : Submodule ℂ (AdelicBoundedContinuous K m)}
    (P : Pre 1 (fun u => (L u).ψ) S a η M W V) (P' : Pre (-1) (fun u => (L u).ψ⁻¹) S b η' M' W' V') :
    ∃ A B : ℂ → ℂ, A (n + 1) ≠ 0 ∧ ∀ θ (z : Pl K → ℂ) (d : ∀ u : Pl K, Datum u n m), IsChar θ → IsTrivialAtInfinityAndOn₂ ∅ θ → (∀ u ∉ S, IsUnramifiedWithValueAt θ u (z u)) →
      (∀ u ∈ S, d u ∈ rankinSelbergData (translates (W u)) (twist (cu θ u) '' translates (W' u))) → (∃ u ∈ S, (L u).Vanishes (d u)) → ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, n + 1 ≤ s.re →
        Z s = A s * partialL S (fun u => ten (a u) ((b u).map (· * z u))) s * ∏ u ∈ S, zeta (L u).μ (L u).ϖ n ((d u).left le) s ∧
        Z (1 - s) = B s * partialL S (fun u => ten ((a u).map conj) (((b u).map (· * z u)).map conj)) s * ∏ u ∈ S, zeta (L u).μ (L u).ϖ n ((d u).right (L u).μ (L u).ψ) s := by
  obtain ⟨φ, φV, sφ, φ1⟩ := P.ex
  obtain ⟨φ', φV', sφ', φ1'⟩ := P'.ex
  obtain ⟨F, hF, sF, ne⟩ := bump le m0 P.spc φV sφ φ1 (P'.spc.2 _ φV').1 φ1'
  obtain ⟨F', hF', H⟩ := dual h15 h18 L hL le m0 U P.md P.spc (fun ψ h => (P.mem ψ h).2.1) hF sF
  refine ⟨fun s => ∫ g in {g | ∀ u, NK u g}, arch le (fun y g => co 1 0 (F y) (jE g)) (fun g => co (-1) 0 φ' (jE g)) s (glInfiniteComponent g) ∂qm K m 0,
    fun s => ∫ g in {g | ∀ u, NK u g}, arch le (fun y g => co 1 0 (F' y) (jE (weylUnit _ n.zero_le * transposeInverse₃ g * weylUnit _ le)))
      (fun g => co (-1) 0 φ' (jE (weylUnit _ m.zero_le * transposeInverse₃ g * weylUnit _ le_rfl))) s (glInfiniteComponent g) ∂qm K m 0, ne, fun θ z d hθ t hz hd h0 => ?_⟩
  have : ∀ u ∈ S, ∃ ν ν', act ν (W u) = (d u).W ∧ twist (cu θ u) (act ν' (W' u)) = (d u).W' := fun u hu =>
    let ⟨⟨ν, h⟩, ⟨_, ⟨ν', rfl⟩, h'⟩, _⟩ := hd u hu; ⟨ν, ν', h, h'⟩
  choose! ν ν' e e' using this
  obtain ⟨ν₁, r, H⟩ := H ν
  obtain ⟨T, hT, g⟩ := P.act ν
  obtain ⟨T₁, hT₁, g₁⟩ := P.act ν₁
  obtain ⟨T', -, g'⟩ := P'.act ν'
  have n' := ((g' _ φV').1 sφ').twist hθ t
  have g' := ((g' _ φV').2.twist hθ t hz).congr (fun _ _ => rfl) e'
  have ub := unit_map (f := fun u x => x * z u) P'.unit fun u hu x => by rw [norm_mul, norm_eq_one_of_chAt hθ (hz u hu), mul_one]
  have w' : ∀ u ∈ S, IsWhittaker (L u).ψ⁻¹ (d u).W' := fun u hu => e' u hu ▸ whittaker_twist hθ ((P'.loc u hu).1.act _)
  have s₁ := hF.side (d := d) T (fun φ h => (g φ h).1) (fun y => (g _ (hF.mem y)).2.congr (fun _ _ => rfl) e) g' n'
    (fun u hu => ⟨_, e u hu ▸ (P.loc u hu).1.act _, w' u hu, (hd u hu).2.2⟩) P.unit ub
  have s₂ := hF'.side (d := fun u => ⟨sharp m (act (ν₁ u) (W u)), sharp m (d u).W', hat (L u).μ (L u).ψ (d u).Φ⟩) (sharpL le ∘L T₁) (fun φ h s => ((g₁ φ h).1 s).sharp le)
    (fun y => (g₁ _ (hF'.mem y)).2.neg.sharp le P.unit) (g'.sharp le_rfl ub).neg (n'.sharp le_rfl)
    (fun u hu => have := test_hat (L u) (hd u hu).2.2.1 (hd u hu).2.2.2; ⟨_, ((P.loc u hu).1.act _).sharp le, (w' u hu).sharp le_rfl, this.1, this.2.1⟩)
    (unit_map P.unit fun _ _ => norm_conj) (unit_map ub fun _ _ => norm_conj)
  obtain ⟨Z, dZ, hZ⟩ := (h13 n m le _ _ m0 s₁.family).2 _ _ s₂.family fun x => H T T₁ d _ x hT hT₁ (fun u hu => (hd u hu).2.2) h0
  refine ⟨Z, dZ, fun s hs => ⟨(hZ s hs).1.trans (s₁.integral 1 (by simp) h1 h13 h14 L le m0 U hs), (hZ s hs).2.trans ((s₂.integral (-1) (by simp) h1 h13 h14 L le m0 U hs).trans ?_)⟩⟩
  refine congrArg _ (Finset.prod_congr rfl fun u hu => congrArg (zeta _ _ n · s) (funext fun h => ?_))
  simp only [Datum.left, Datum.right, r u hu _ h (P.loc u hu).1.1 (P.loc u hu).2.2, e u hu]

theorem pre (h9 : St_models K) (h19 : FactorisedWhittakerSpace K) (R : Main.Unramified K) (L : ∀ u : Pl K, Place u) (hL : ∀ u, IsStandard (L u).μ (L u).ψ) (U : IsUnramifiedCharacterOff (1 : K) S) {f : Form K} {a} (p : Par f S a) (e : Eigen f)
    (c : ℤˣ) {c' : K} (hc : c.val = c') {ψ : ∀ u : Pl K, AddChar (kv u) ℂ} (hψ : ∀ u, (L u).ψ.mulShift (c.val : kv u) = ψ u) :
    ∃ η M W, ∃ V : Submodule ℂ (AdelicBoundedContinuous K f.n), Pre c' ψ S a η M W V ∧ ∀ u ∈ S, translates (W u) = model f (ψ u) := by
  subst hc
  obtain rfl := funext hψ
  obtain ⟨η, M, W, V, -, md, spc, l, ex, mem⟩ := h19 L hL f S a c p U
  have := fun u hu => (h9 u (L u) (hL u) f e c).2.2 _ (l u hu).1
  exact ⟨η, M, W, V, ⟨md, spc, fun u hu => ⟨(this u hu).1, (l u hu).2⟩, ex, mem, fun u hu => R f u _ (p u hu)⟩, fun u hu => (this u hu).2.1 fun h => by simpa [h] using (l u hu).2.1⟩
end Global
open Global

theorem s_global (K : Type) [Field K] [NumberField K] [AdeleTopologyProperties K] (h1 : St_cells K) (h9 : St_models K) (h13 : St_unfold K) (h14 : St_euler K) (h15 : St_poisson K) (h18 : St_exchange K)
    (h19 : FactorisedWhittakerSpace K) : St_global K := fun R L hL f f' le S a b χ p p' U hχ hu => by
  choose! e he using hu
  have E : ∀ {f : Form K} {a}, Par f S a → Eigen f := fun p => S.eventually_cofinite_notMem.mono fun u hu => ⟨_, p u hu⟩
  have p'' : Par (EpsilonFactors₂.DeepTwists.twistForm f' hχ) S fun u => (b u).map (· * e u) := fun u hu => (s_IwahoriForms_St_twF K _ _ χ hχ).2 u _ _ (p' u hu) (he u hu)
  obtain ⟨_, _, W, V, P, t⟩ := pre h9 h19 R L hL U p (E p) 1 (c' := 1) (by simp) fun u => mulShift_one' _
  obtain ⟨_, _, W', V', P', t'⟩ := pre h9 h19 R L hL U p'' (E p'') (-1) (c' := -1) (by simp) fun u => mulShift_neg_one _
  obtain ⟨A, B, ne, H⟩ := core h1 h13 h14 h15 h18 L hL le f'.pos U P P'
  refine ⟨A, B, ne, fun θ z d hθ tr hz hd h0 => ?_⟩
  have e0 : ∀ u ∉ S, e u ≠ 0 := fun u hu => norm_ne_zero_iff.1 (by rw [norm_eq_one_of_chAt hχ (he u hu)]; simp)
  refine Exists.imp (fun Z hZ => ⟨hZ.1, fun s hs => ?_⟩) (H θ (fun u => z u / e u) d hθ tr (fun u hu x j hx => ?_) (fun u hu => ?_) h0)
  · have : ∀ u : {u // u ∉ S}, ((b u).map (· * e u)).map (· * (z u / e u)) = (b u).map (· * z u) := fun u => by
      rw [Multiset.map_map]; exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp, mul_assoc, mul_div_cancel₀ _ (e0 u u.2)]
    rw [(hZ.2 s hs).1, (hZ.2 s hs).2]
    simp only [partialL, this]
    simp only [ten, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def, map_mul, mul_assoc, and_self]
  · rw [div_zpow, ← hz u hu x j hx, MonoidHom.mul_apply, he u hu x j hx, mul_div_cancel_left₀ _ (zpow_ne_zero _ (e0 u hu))]
  · obtain ⟨w, ⟨_, ⟨X, π, c, Λ, x, hΛ, rfl⟩, e⟩, h⟩ := hd u hu
    refine ⟨t u hu ▸ w, ⟨twist (cu χ u) (WeightedShifting.coef π Λ x), ?_, e ▸ funext fun g => by simp only [twist, cu, MonoidHom.mul_apply, mul_assoc]⟩, h⟩
    rw [t' u hu, ← mulShift_neg_one, ← (h9 u (L u) (hL u) _ (E p'') (-1)).2.1 _ _ _ (Twists.component c (E p') hχ), mulShift_neg_one]
    exact ⟨Λ, x, fun y v hy => by simp [Twists.twistRep, det_uni hy, hΛ y v hy], funext fun g => by simp [twist, WeightedShifting.coef, Twists.twistRep, coe_loc, mul_comm]⟩

end GeneralLinearForms.Pairs
