import Gln.GaussianModel.AbcAndZeta.WittVanishing.FractionHeight.Main
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FiltrationLiouville.Main
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FiltrationLiouville.Points
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField EuclideanCone CatZeroCone MetricLattice RealFiltration Finset Filter Topology
  EuclideanCone.Ultralimit DigitHeight DigitWeight WittJet FiltrationCone Discrete
  ModP FractionHeight
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace WittVanishing.JetScales

open HeightScales Subring

variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  {dep : C → ℕ} [DecidableEq C] {X : JetScales R n dep}
  {κ b : WittIndex dep → ℝ≥0} {β : WittIndex dep}

omit [DecidableEq C] in
theorem blockDigitWeight_le {a : WittIndex dep → ℝ≥0} {t} (ha : ∀ β, a β ≤ t)
    (hb : ∀ β, b β ≤ t) : ∀ α, X.blockDigitWeight a b α ≤ t • low n n
  | .inl β => smul_mono (ha β) (low_le (min_le_right ..))
  | .inr β => smul_mono (hb β) (low_le (min_le_right ..))

omit [DecidableEq C] in
theorem isModerate_weight {a : WittIndex dep → ℝ≥0} (ha : ∀ β, a β ≤ X.Q)
    (hb : ∀ β, b β ≤ X.Q) : X.IsModerate (X.blockDigitWeight a b) where
  card_le := by
    rify [Fintype.card_sum]
    exact X.scales.le_monomial
  le α := (blockDigitWeight_le ha hb α).trans <|
    smul_mono (X.scales.le_monomial (x := X.Q) (y := X.U)) le_rfl

theorem ht_point_smallIntegers_le {A} (hA : X.IsModerate A) :
    X.ht (X.smallIntegers.point A) ≤ X.J / X.U ^ 24 :=
  ht_point_le_of_small hA fun α _ ω =>
    logHouseBall_mono _ X.scales.le_monomial (X.smallIntegers_mem ω α)

theorem ht_weightPoint_le (hκ : ∀ β, κ β ≤ X.Q) : X.ht (X.weightPoint κ) ≤ X.J / X.U ^ 24 :=
  ht_point_smallIntegers_le (isModerate_weight (fun _ => zero_le) hκ)

theorem norm_weightPoint_le (hκ : ∀ β, κ β ≤ X.Q) : ‖X.weightPoint κ‖ ≤ X.U ^ 2 :=
  X.smallIntegers.norm_point_le (isModerate_weight (fun _ => zero_le) hκ)

theorem weightPoint_mul (t : ℝ≥0) (b : WittIndex dep → ℝ≥0) :
    (X.weightPoint fun β => t * b β) = t • X.weightPoint b := by
  have weight : X.blockDigitWeight 0 (fun β => t * b β) = t • X.blockDigitWeight 0 b := by
    ext1 (_ | _) <;> simp [mul_smul]
  rw [weightPoint, weight, DigitUniformTuple.point_smul]
  rfl

theorem point_single_eq_linePoint {σ : Type} [Fintype σ] [DecidableEq σ] {E : X.DigitUniformTuple σ}
    {α c N} (eq : ∀ ω, E ω α = c * X.smallIntegers ω (.inl β) + N * X.smallIntegers ω (.inr β)) :
    E.point (Pi.single α (low n (blockDepth dep β))) = X.linePoint β c N := by
  rw [E.point_single]
  exact congrArg (X.digitPoint _) (funext₂ fun ω _ => eq ω)

variable (dep) in
abbrev lineMap (c N : 𝓞 F) : Module.End (𝓞 F) (WittIndex dep ⊕ WittIndex dep → 𝓞 F) :=
  (Matrix.fromBlocks (.diagonal fun _ => c) (.diagonal fun _ => N) 0 1).toLin'

omit [NumberField F] in
theorem det_lineMap_ne_zero {c : 𝓞 F} (ne : c ≠ 0) (N) : (lineMap dep c N).det ≠ 0 := by
  simp [ne]

theorem point_map_lineMap {c N} (det) : (X.smallIntegers.map (lineMap dep c N) det).point
    (Pi.single (.inl β) (low n (blockDepth dep β))) = X.linePoint β c N :=
  point_single_eq_linePoint (by simp [DigitUniformTuple.map, Matrix.fromBlocks_mulVec])

theorem point_map_lineMap_weight {c N} (det) :
    (X.smallIntegers.map (lineMap dep c N) det).point (X.blockDigitWeight 0 κ) = X.weightPoint κ :=
  DigitUniformTuple.point_congr (by simp [DigitUniformTuple.map, Matrix.fromBlocks_mulVec])

theorem inner_linePoint_weightPoint {c} (ne : c ≠ 0) (N) :
    ⟪X.linePoint β c N, X.weightPoint κ⟫ = 0 := by
  have det := det_lineMap_ne_zero (dep := dep) ne N
  rw [← point_map_lineMap det, ← point_map_lineMap_weight det, DigitUniformTuple.inner_point]
  simp [profileInner, logInner]

theorem ht_linePoint_sub_pair_le (hκ : ∀ β, κ β ≤ X.Q) {i : ℕ} (hi : i ≤ κ β) {N}
    (hN : N ∈ R.logHouseBall ((i + 1) * X.J)) :
    X.ht (X.linePoint β (X.u ^ i) N) - (X.divisorPairing X.u).pair (X.linePoint β (X.u ^ i) N)
      (X.weightPoint κ ∔ X.smallIntegers.point fun _ => (5 * n : ℝ≥0) • low n n) ≤ X.J := by
  have J_pos := X.J_pos
  let x := Sum.elim (Pi.single β 1) (Pi.single β N)
  let μ := Sum.elim (fun _ : WittIndex dep => 0) (Pi.single β i)
  have μ_le : ∀ α, μ α ≤ i := by grind
  have x_mem : ∀ α, x α ∈ R.logHouseBall ((μ α + 1) * X.J) := by
    rintro (α | α) <;> obtain rfl | ne := eq_or_ne α β <;>
      simp [x, μ, one_mem_logHouseBall, zero_mem_logHouseBall, J_pos.le, *]
  let κ₀ := Sum.elim (fun _ : WittIndex dep => 0) κ
  let κ' (α) := κ₀ α + 5 * n
  have κ₀_mem : ∀ α, κ₀ α ∈ Set.Icc (μ α : ℝ≥0) X.Q := by
    rintro (α | α) <;> obtain rfl | ne := eq_or_ne α β <;> simp [κ₀, μ, *]
  have κ'_mem (α) : κ' α ∈ Set.Icc (μ α + 5 * n : ℝ≥0) (X.W ^ 2) :=
    ⟨add_le_add_left (κ₀_mem α).1 _, (add_le_add_left (κ₀_mem α).2 _).trans
      (X.scales.le_monomial (x := X.Q + 5 * n) (y := X.W ^ 2))⟩
  have card_le : Fintype.card (WittIndex dep ⊕ WittIndex dep) ≤ X.W ^ 2 := by
    rify [Fintype.card_sum]
    exact X.scales.le_monomial
  have u_ne : (X.u : 𝓞 F) ^ i ≠ 0 := pow_ne_zero i (mod_cast X.u_ne_zero)
  let E := X.smallIntegers.map _ (det_lineMap_ne_zero u_ne N)
  let Y := E.restrict (.punit (.inl β))
  have Y_eq (ω) : Y ω () = ∑ α, X.u ^ (i - μ α) * x α * X.smallIntegers ω α := by
    show E ω (.inl β) = _
    simp [E, DigitUniformTuple.map, Matrix.fromBlocks_mulVec, x, μ, Pi.single_apply]
  let ξ := Y.point fun _ => low n (blockDepth dep β)
  have ξ_eq : ξ = X.linePoint β (X.u ^ i) N := by
    unfold ξ
    rw [← E.point_single, point_map_lineMap]
  let η := X.smallIntegers.point (κ' · • low n n)
  have η_eq : η = X.weightPoint κ ∔ X.smallIntegers.point fun _ => (5 * n : ℝ≥0) • low n n := by
    unfold η
    rw [weightPoint, ← DigitUniformTuple.point_add]
    exact congrArg _ (funext (by simp [κ', κ₀, add_smul]))
  have i_le : i ≤ X.W := (Nat.cast_le.1 (hi.trans (hκ β))).trans X.Q_le
  have cost : X.ht ξ - (X.divisorPairing X.u).pair ξ η ≤ X.J :=
    ht_sub_pair_le_of_interpolates X.smallInterpolants₂ X.log_eq card_le X.noise_entry_mem_logHouseBall_bot
      i_le μ_le x_mem κ'_mem
      X.independent_smallIntegers Y_eq (X.depth_le β)
  rwa [ξ_eq, η_eq] at cost

theorem residualHeight_linePoint_le (hκ : ∀ β, κ β ≤ X.Q) {i : ℕ} (hi : i ≤ κ β) {N}
    (hN : N ∈ R.logHouseBall ((i + 1) * X.J)) :
    residualHeight X.u (X.weightPoint κ) (X.linePoint β (X.u ^ i) N) ≤
      (12 * (Fintype.card (WittIndex dep) * n ^ 2) : ℕ) * X.J := by
  have J_pos := X.J_pos
  set ξ := X.linePoint β (X.u ^ i) N
  let ζ := X.smallIntegers.point fun _ => (5 * n : ℝ≥0) • low n n
  have cost : X.ht ξ - (X.divisorPairing X.u).pair ξ (X.weightPoint κ ∔ ζ) ≤ X.J :=
    ht_linePoint_sub_pair_le hκ hi hN
  have u_ne : (X.u : 𝓞 F) ^ i ≠ 0 := pow_ne_zero i (mod_cast X.u_ne_zero)
  have ξ_le : ‖ξ‖ ^ 2 ≤ n := by
    unfold ξ
    rw [← point_map_lineMap (det_lineMap_ne_zero u_ne N), DigitUniformTuple.point_single,
      DigitUniformTuple.norm_point_sq]
    simpa [profileInner, logInner_low (X.depth_le β)] using X.depth_le β
  set b := Fintype.card (WittIndex dep)
  have one_le : (1 : ℝ) ≤ b := mod_cast @Fintype.card_pos _ _ X.nonempty_wittIndex
  have ζ_le : ‖ζ‖ ^ 2 ≤ (b + b) * (n * (5 * n) ^ 2) := by
    simpa [ζ, b, DigitUniformTuple.norm_point_sq] using profileInner_self_le_card_mul
      (σ := WittIndex dep ⊕ WittIndex dep) fun _ => le_refl ((5 * n : ℝ≥0) • low n n)
  have paid : ‖ξ‖ * ‖ζ‖ ≤ 10 * (b * n ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    grw [mul_pow, ξ_le, ζ_le]
    nlinarith [mul_nonneg (sub_nonneg.2 one_le) (by positivity : (0 : ℝ) ≤ b * n ^ 4),
      (by positivity : (0 : ℝ) ≤ b * n ^ 4)]
  have short : ‖ξ‖ ≤ X.U := le_of_sq_le_sq (ξ_le.trans X.scales.le_monomial) (by positivity)
  have weight_eq : meanLogAbs ((X.u : 𝓞 F) : F) = X.J := (meanLogAbs_natCast _).trans X.log_eq
  have moved : (X.divisorPairing X.u).pair ξ (X.weightPoint κ ∔ ζ) -
      (X.divisorPairing X.u).pair ξ (X.weightPoint κ) ≤ X.J * (10 * (b * n ^ 2)) := by
    grw [BusemannPairing.pair_sub_pair_le_mul_dist_right, dist_comm, dist_self_coneAdd, weight_eq,
      mul_left_comm, paid]
  calc _ ≤ X.J * (10 * (b * n ^ 2)) + X.J + X.J / X.U ^ 2 * X.U := by
        grw [residualHeight, BusemannPairing.excess, inner_linePoint_weightPoint u_ne, short]
        linarith
    _ ≤ X.J * (10 * (b * n ^ 2)) + 1 * n ^ 2 * X.J + 1 * n ^ 2 * X.J := by
        gcongr _ + ?_ + ?_ <;> exact X.scales.le_monomial
    _ ≤ _ := by
        grw [one_le]
        exact le_of_eq (by push_cast; ring)

theorem blockDigitWeight_single :
    X.blockDigitWeight (Pi.single β 1) 0 = Pi.single (.inl β) (low n (blockDepth dep β)) := by
  ext1 (α | α) <;> simp +contextual [Pi.single_apply, apply_ite]

theorem isModerate_single : X.IsModerate (X.blockDigitWeight (Pi.single β 1) 0) :=
  isModerate_weight (by grind [X.one_le_Q, zero_le]) fun _ => zero_le

theorem norm_le_and_ht_linePoint_one_zero_le :
    ‖X.linePoint β 1 0‖ ≤ X.U ^ 2 ∧ X.ht (X.linePoint β 1 0) ≤ X.J / X.U ^ 24 := by
  rw [← point_single_eq_linePoint (E := X.smallIntegers) (α := .inl β) (by simp),
    ← X.blockDigitWeight_single]
  exact ⟨X.smallIntegers.norm_point_le isModerate_single,
    ht_point_smallIntegers_le isModerate_single⟩

omit [DecidableEq C] in
theorem isCoprime_and_meanLogAbs_mem {j : ℕ} (hj : j ∈ Set.Ioc 0 X.Q) {M : 𝓞 F}
    (far : HasDominantDenominator M (X.u ^ j)) : IsCoprime (X.u : 𝓞 F) (X.u ^ j + M) ∧
      meanLogAbs ((X.u ^ j + M : 𝓞 F) : F) ∈ Set.Icc ((j - 1) * X.J) (X.U * X.J) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 hj.1
  have coprime : IsCoprime (X.u : 𝓞 F) M := by
    simpa [IsCoprime.pow_left_iff] using far.isCoprime.symm
  have near : |meanLogAbs ((X.u ^ (i + 1) + M : 𝓞 F) : F) - (i + 1 : ℕ) * X.J| ≤ 1 := by
    simpa [add_comm M, X.log_eq] using
      far.abs_meanLogAbs_evalLocalParameter_sub_le (K := 1) (some 0)
  have le : (i + 1 : ℕ) * X.J + 1 ≤ X.U * X.J := by
    have J_pos := X.J_pos
    grw [hj.2]
    exact X.scales.le_monomial
  have one_le : 1 ≤ X.J := X.scales.le_monomial
  exact ⟨pow_succ' (X.u : 𝓞 F) i ▸ coprime.mul_add_left_right _,
    by linarith [abs_le.1 near], by linarith [abs_le.1 near]⟩

theorem defect_linePoint_le (hβ : blockDepth dep β = 1) {j : ℕ} (hj : j ≤ X.Q) {M : 𝓞 F}
    (far : HasDominantDenominator M (X.u ^ j)) : (X.divisorPairing (X.u ^ j + M)).defect
      (X.linePoint β (X.u ^ j) (X.u ^ j + M)) (X.linePoint β 1 0) ≤ X.J / X.U ^ 7 := by
  have chain : X.IsFarChain (fun _ : Unit => M) fun _ => X.u ^ j := by
    refine ⟨fun _ => far, nofun, ?_⟩
    grw [Fintype.sum_unique, Nat.cast_pow, Real.log_pow, X.log_eq, hj]
    exacts [X.scales.le_monomial, X.J_pos.le]
  let o : LowExponent Unit 1 1 := ⟨0, one_pos⟩
  let _ : Unique (LowExponent Unit 1 1) := ⟨⟨o⟩, by decide⟩
  let G : X.DigitUniformTuple (LowExponent Unit 1 1 ⊕ Unit) := X.smallIntegers.restrict
    (.sumMap ⟨fun _ => β, Function.injective_of_subsingleton _⟩ (.punit β))
  have one_le {k : ℕ} : 1 ≤ X.W ^ k :=
    Nat.one_le_pow _ _ (mod_cast X.scales.pos_of_isMonomial (x := X.W))
  have system : IsSmallSystem 1 1 2 G :=
    { order_le := X.depth_pos
      monomialCountLe := mod_cast X.pow_le_W (y := 1 + 2) X.scales.le_monomial
      degree_le := one_le
      card_le := one_le
      abs_le := by simp
      mem ω _ := X.smallIntegers_mem ω _
      factor_mem _ := ⟨one_pos, one_le⟩
      weight_mem _ := ⟨by simp, X.scales.le_monomial (x := 2) (y := X.W ^ 2)⟩
      le_weight _ _ e _ := by grw [Fin.is_le]; norm_num }
  let E (s : 𝓞 F) := chain.lowJets 1 G (Function.update 0 () s)
  let ξ (s : 𝓞 F) := (E s).point (jetWeight 1)
  have congruent : (X.divisorPairing (M + (X.u ^ j : ℕ))).defect (ξ M) (ξ (-(X.u ^ j : ℕ))) ≤
      X.J / X.U ^ 7 := system.defect_le chain le_rfl (g := 0) (i := ()) (by simp)
  have value (s ω) : E s ω (.inl o) = X.u ^ j * G ω (.inl o) + (X.u ^ j + s) * G ω (.inr ()) := by
    change jets (fun _ => X.u ^ j) 1 _ (G ω) 0 = _
    rw [jets_apply, Matrix.mulVec, dotProduct, ← (Equiv.funUnique Unit _).symm.sum_comp]
    simp [taylorMatrix, show default = o from rfl, o, Pi.single_apply, funext_iff]
    ring
  have weight : jetWeight 1 = Pi.single (.inl o : _ ⊕ Unit) (low n (blockDepth dep β)) :=
    funext (Sum.rec (Unique.forall_iff.2 (by rw [hβ]; rfl)) fun _ => rfl)
  have ξ_eq (s) : ξ s = X.linePoint β (X.u ^ j) (X.u ^ j + s) :=
    (congrArg (E s).point weight).trans (point_single_eq_linePoint (value s))
  have scaled : X.linePoint β (X.u ^ j) 0 = X.linePoint β 1 0 := by
    have ne : (X.u ^ j : 𝓞 F) ≠ 0 := mod_cast far.pos.ne'
    rw [← point_single_eq_linePoint (E := X.smallIntegers.mul _ fun _ => ne) (α := .inl β)
      (by simp [DigitUniformTuple.mul]), DigitUniformTuple.point_mul,
      point_single_eq_linePoint (c := 1) (N := 0) (by simp)]
  rwa [ξ_eq, ξ_eq, Nat.cast_pow, add_neg_cancel, scaled, add_comm M] at congruent

section

variable {k : Stage F} {z : C → ℤ_[k.2.p]}

theorem modelDigits_zero_left : X.modelDigits k z 0 b = X.modelDigits k 0 0 b := by
  refine SpectralMeasure.piFiltration_comp_eq_of_eq_mul
    (X.smallIntegers.uniform_uniformModel k) _ _ ?_
  rintro (β | β) ne
  ·
    simp at ne
  ·
    exact ⟨1, fun _ => (one_mul _).symm⟩

theorem modelDigits_zero : X.modelDigits k z 0 0 = 0 := by
  have zero : (fun α => (X.blockDigitWeight 0 0 α).1) = 0 := by
    funext α
    cases α <;> simp
  simp [modelDigits, zero, SpectralMeasure.piFiltration_zero]

end

theorem reducesAddingUniformNoise_linePoint {z : ∀ k : Stage F, C → ℤ_[k.2.p]} {c N} (ne : c ≠ 0)
    (eq : ∀ᶠ k in stageUltrafilter F, k.2.toPadicInt c * z k β.1 = k.2.toPadicInt N) :
    X.smallIntegers.ReducesAddingUniformNoise (fun k => X.modelDigits k (z k) (Pi.single β 1) 0)
      (X.linePoint β c N) := by
  have det := det_lineMap_ne_zero (dep := dep) ne N
  rw [← point_map_lineMap det, ← X.blockDigitWeight_single]
  refine (X.smallIntegers.reducesAddingUniformNoise_point isModerate_single).congr ?_
  filter_upwards [eq, eventually_exists_linearEquiv det] with k eq ⟨e, he⟩
  let s := shear fun α : WittIndex dep => PadicInt.toZModPow k.1 (z k α.1)
  let A (α) : DigitProfile := X.blockDigitWeight (Pi.single β 1) 0 α
  let residues := X.smallIntegers.uniformModel k
  suffices X.digitFiltrationModP k A (e ∘ residues) =
      X.digitFiltrationModP k A (s ∘ residues) by rwa [he] at this
  have support (α) (ne : A α ≠ 0) : α = .inl β :=
    by_contra fun other => ne (by simp [A, blockDigitWeight_single, other])
  have entry (v) : e v (.inl β) = k.2.toZModPow k.1 c * s v (.inl β) := by
    simp [he, s, Stage.linearMap, Matrix.fromBlocks_map, Matrix.fromBlocks_mulVec,
      PadicPoint.toZModPow, ← eq, mul_add, mul_assoc]
  have multiple (α) (ne : A α ≠ 0) : ∃ a, ∀ v, e v α = a * s v α :=
    ⟨k.2.toZModPow k.1 c, support α ne ▸ entry⟩
  exact SpectralMeasure.piFiltration_comp_eq_of_eq_mul (X.smallIntegers.uniform_uniformModel k) e s
    multiple

theorem reducesAddingUniformNoise_weightPoint (hb : ∀ β, b β ≤ X.Q) :
    X.smallIntegers.ReducesAddingUniformNoise (X.modelDigits · 0 0 b) (X.weightPoint b) := by
  have name := X.smallIntegers.reducesAddingUniformNoise_point (g := .id) (det := by simp)
    (isModerate_weight (a := 0) (fun _ => zero_le) hb)
  refine name.congr (.of_forall fun k => congrArg _ ?_)
  ext ω (α | α) <;> simp [Stage.linearMap]

end WittVanishing.JetScales
