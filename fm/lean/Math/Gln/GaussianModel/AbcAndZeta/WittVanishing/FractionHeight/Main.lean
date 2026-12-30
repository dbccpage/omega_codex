import Gln.GaussianModel.AbcAndZeta.WittVanishing.Interpolant.Fractions
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FractionHeight.Jets
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone DigitHeight.DigitWeight Finset Function Subring
  FractionHeight FiltrationCone ModP
open scoped NNReal RealInnerProductSpace

noncomputable section

theorem EuclideanCone.BusemannPairing.excess_coneAdd_le {X : Type*} [CatZeroCone X] {ν : ℝ}
    (P : BusemannPairing X ν) {x y η : X} {M : ℝ≥0} (ne : M ≠ 0) (acute : 0 ≤ ⟪y ∔ M • x, η⟫) :
    P.excess (y ∔ M • x) (x ∔ η) ≤ P.pair (y ∔ M • x) η + ν * (‖y‖ ^ 2 / (2 * M)) := by
  set s := y ∔ M • x
  have parallel := calc ‖s‖ * ‖x‖
    _ ≤ ⟪x, y⟫ + ⟪x, M • x⟫ + ‖y‖ ^ 2 / (2 * M) := by
        grw [norm_coneAdd_smul_mul_norm_le y x ne, inner_smul_right, inner_self, inner_comm y,
          add_comm ⟪x, y⟫]
    _ ≤ ⟪s, x ∔ η⟫ + ‖y‖ ^ 2 / (2 * M) := by
        grw [inner_add_inner_le, inner_comm x, ← inner_add_inner_le s, ← acute, add_zero]
  have moved : P.pair s (x ∔ η) - P.pair s η ≤ ‖s‖ * (ν * ‖x‖) :=
    dist_coneAdd_self x η ▸ P.pair_sub_pair_le_mul_dist_right ..
  linarith [mul_le_mul_of_nonneg_left parallel P.weight_nonneg, excess.eq_1 P s (x ∔ η)]

namespace DigitHeight.HeightScales

variable {F ι γ : Type} [Field F] [NumberField F] {n d j : ℕ} {S : HeightScales F n} [Fintype ι]
  [LinearOrder ι] [Fintype γ]

theorem excess_mul_add_excess_mul_le {u v v' : ℕ} (ne : u * (v * v') ≠ 0)
    (hv : IsCoprime (u : 𝓞 F) v) (hv' : IsCoprime (u : 𝓞 F) v') (coprime : IsCoprime (v : 𝓞 F) v')
    (log_le : Real.log u + (Real.log v + Real.log v') ≤ S.U * S.J) {s ω : S.Cone}
    (low : S.ht ω ≤ S.J / S.U ^ 24) (short : ‖ω‖ ≤ S.U ^ 2) :
    letI e (w : ℕ) := (S.divisorPairing w).excess s ω
    e (u * v) + e (u * v') ≤ e u + (lipschitzHeight (3 * S.Λ) 0 s + S.J / S.U ^ 11 * ‖s‖) := by
  let e (w : ℕ) := (S.divisorPairing w).excess s ω
  have log_mul {w w' : ℕ} (ne : w * w' ≠ 0) : Real.log (w * w' : ℕ) = Real.log w + Real.log w' := by
    simp_all [Real.log_mul]
  have additive {w w' : ℕ} (h : IsCoprime (w : 𝓞 F) w') (ne : w * w' ≠ 0) :
      e (w * w') = e w + e w' := by
    simp only [e, BusemannPairing.excess, map_natCast, meanLogAbs_natCast, log_mul ne,
      divisorPairing_mul h (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]
    ring
  have weight_le : meanLogAbs (((u * (v * v') : ℕ) : 𝓞 F) : F) ≤ S.U * S.J := by
    refine (meanLogAbs_natCast _).trans_le ?_
    rwa [log_mul ne, log_mul (right_ne_zero_of_mul ne)]
  calc e (u * v) + e (u * v') = e u + e (u * (v * v')) := by
        rw [additive (mod_cast hv.mul_right hv') ne, additive hv, additive hv', additive coprime]
        · ring
        all_goals simp_all
    _ ≤ _ := add_le_add_right
      (excess_le weight_le low short (S.scales.le_monomial (y := 3 * S.Λ))) _

theorem IsSmallSystem.ht_sub_pair_le {m Ψ κ} {T : S.DigitUniformTuple (LowExponent ι d n ⊕ γ)}
    (h : IsSmallSystem m Ψ κ T) (fresh : Independent (T.restrict .inl) (T.restrict .inr))
    {Y : S.DigitUniformTuple Unit} (known : (⇑Y).FactorsThrough (T.restrict .inr)) {D : 𝓞 F}
    (hD : D ≠ 0)
    {W : S.DigitUniformTuple (LowExponent ι d n)} {o : LowExponent ι d n} (ho : o.1 = 0)
    (eq : ∀ x, W x = (fun e => D * T x (.inl e)) + Pi.single o (Y x ())) {u : 𝓞 F}
    (hu : meanLogAbs (u : F) ≤ S.J) : letI ξ := Y.point fun _ => low n j
    letI s := W.point (risingWeight γ j (S.W ^ 3))
    S.ht ξ - (S.divisorPairing u).pair ξ ((T.restrict .inr).point (κ · • low n n)) ≤
      lipschitzHeight (3 * S.Λ) 0 s - (S.divisorPairing u).excess s (T.point (flagWeight κ)) +
        S.J / 2 := by
  set G := T.restrict .inr
  set η := G.point (κ · • low n n)
  set P := S.divisorPairing u
  set M : ℝ≥0 := S.W ^ 3
  set s := W.point (risingWeight γ j M)
  set ξ := Y.point fun _ => low n j
  let x₀ := T.point (flagWeight 0)
  let y := W.point (jetWeight (γ := γ) j ∘ .inl)
  have flag : T.point (flagWeight κ) = x₀ ∔ η := by
    let B := Sum.elim (fun _ : LowExponent ι d n => 0) (κ · • low n n)
    have η_eq : η = T.point B := T.point_restrict_comp (A := B) .inr (by simp [B])
    rw [η_eq, ← T.point_add]
    exact congrArg _ (funext (by simp [flagWeight, B]))
  have s_eq : s = y ∔ M • x₀ := by
    have x₀_eq : x₀ = W.point (flagWeight (0 : γ → _) ∘ .inl) :=
      (point_flagWeight_zero hD ho eq).symm
    rw [x₀_eq, ← W.point_smul, ← W.point_add]
    rfl
  have back : P.excess s (T.point (flagWeight κ)) ≤
      P.pair s η + meanLogAbs (u : F) * (‖y‖ ^ 2 / (2 * M)) := by
    have acute : 0 ≤ ⟪s, η⟫ := (G.hasFullNorm_weight _).inner_digitPoint_nonneg
      (W.dependsOnVar_point.isFinitelySupported W.isLocal)
    have M_pos : 0 < M := NNReal.coe_pos.1 (S.scales.pos_of_isMonomial (x := S.W ^ 3))
    rw [s_eq] at acute
    rw [flag, s_eq]
    exact P.excess_coneAdd_le M_pos.ne' acute
  have y_le : ‖y‖ ^ 2 ≤ S.W * n := by
    grw [W.norm_point_sq, profileInner_self_le_card_mul (A := jetWeight j ∘ .inl)
      fun _ => low_le_smul le_rfl, card_lowExponent_le, h.monomialCountLe]
    simp
  have J_pos := S.J_pos
  have error := calc meanLogAbs (u : F) * (‖y‖ ^ 2 / (2 * M))
    _ ≤ S.J * (S.W * n / (2 * S.W ^ 3)) := by
        grw [hu, y_le]
        simp [M]
    _ ≤ S.J / 2 := S.scales.le_monomial
  have moderate : S.IsModerate (κ · • low n n) :=
    { card_le := (Fintype.card_le_of_embedding .inr).trans h.card_le_U
      le := fun β => h.isModerate_flagWeight.le (.inr β) }
  have η_le := calc meanLogAbs (u : F) * ‖η‖
    _ ≤ S.J * S.U ^ 2 :=
        mul_le_mul hu (G.norm_point_le moderate) (EuclideanCone.norm_nonneg η) J_pos.le
    _ ≤ S.Λ := S.scales.le_monomial
  have placed (x) : W x = (D * T.restrict .inl x ·) + extend (Embedding.punit o) (Y x) 0 := by
    simp [DigitUniformTuple.restrict, funext_iff, extend_def, Pi.single_apply, eq,
      eq_comm, Embedding.punit,
      Unique.eq_default (Classical.choose _)]
  have projected : S.ht ξ - P.pair ξ η ≤ lipschitzHeight (3 * S.Λ) 0 s - P.pair s η := by
    have ξ_eq : ξ = Y.point fun _ => risingWeight γ j M o := by
      simp [ξ, jetWeight, flagWeight, ho, degree]
    have three : 3 * S.Λ = S.Λ + S.Λ + S.Λ := by ring
    rw [ξ_eq, three]
    exact HasFullNorm.lipschitzHeight_sub_le_of_eq_add (a := (risingWeight γ j M ·)) (e := .punit o)
      (Y.hasFullNorm_weight fun _ => risingWeight γ j M o) (W.hasFullNorm_weight _) known fresh.symm
      (f := fun x e => D * x e) placed G.dependsOnVar_point η_le
  linear_combination projected + back + error

namespace SmallInterpolants

variable {Λ : Subring (𝓞 F)} (P : S.SmallInterpolants Λ) {u r : ℕ} (log_eq : Real.log u = S.J)
  (card_le : Fintype.card γ ≤ S.W ^ 2)
      {T : S.DigitUniformTuple (LowExponent P.Variable (S.W ^ 3) n ⊕ γ)}
  (small : ∀ ω x, T ω x ∈ logHouseBall ⊥ (S.U / 2)) (hr : r ≤ S.W) {μ : γ → ℕ} (hμ : ∀ β, μ β ≤ r)
  {x : γ → 𝓞 F} (hx : ∀ β, x β ∈ Λ.logHouseBall ((μ β + 1) * S.J)) {κ : γ → ℝ≥0}
  (hκ : ∀ β, κ β ∈ Set.Icc (μ β + 5 * n : ℝ≥0) (S.W ^ 2))
include log_eq card_le small hr hμ hx hκ

theorem exists_isSmallSystem {ℓ : ℕ} (lt : 1 < ℓ) (le : Real.log ℓ ≤ S.U) :
    ∃ Ψ, IsSmallSystem (if · = ⊥ then 1 else S.W ^ 3) Ψ κ T ∧
      ∀ β, Interpolates n (fun i => (P.numerator i / P.denominator u ℓ i : F)) (Ψ β)
        ((P.m * (u ^ (r - μ β) * x β) : 𝓞 F) / (u ^ (r + 3) : 𝓞 F)) := by
  choose Ψ hΨ Ψ_le degree_le using fun β =>
    P.exists_interpolates_div log_eq lt le ((hμ β).trans hr) (hx β)
  have few : (Fintype.card P.Variable + 2 : ℝ) ^ n ≤ S.W := by
    have card_bounded := S.scales.boundedBy_of_nonneg_of_le P.card_variable_le
    exact S.pow_le_W S.scales.le_monomial
  have one_le : 1 ≤ S.W ^ 3 := mod_cast (S.scales.le_monomial : (1 : ℝ) ≤ S.W ^ 3)
  have heavy (β) {k : ℕ} (le : k ≤ μ β + 5 * n) : k ≤ κ β := (hκ β).1.trans' (mod_cast le)
  have first (β e) (term : Ψ β e ≠ 0) : (e ⊥ + n : ℕ) ≤ κ β :=
    heavy β (by linarith [degree_le β e term, S.depth_pos])
  have other (β) (k : Fin (S.W ^ 3 + 1)) : (k : ℕ) + (S.W ^ 3 : ℕ) * n ≤ (S.W ^ 3 : ℕ) * κ β := by
    have succ_le : (n + 1 : ℕ) ≤ κ β := heavy β (by linarith [S.depth_pos])
    grw [k.is_le, ← succ_le, Nat.cast_add_one, mul_add_one, add_comm]
  have value (β) : ((P.m * (u ^ (r - μ β) * x β) : 𝓞 F) / (u ^ (r + 3) : 𝓞 F) : F) =
      P.m * x β / u ^ (μ β + 3) := by
    have ne : (u : F) ≠ 0 := mod_cast (base_pos log_eq lt 0).ne'
    rw [show r + 3 = r - μ β + (μ β + 3) by grind, pow_add]
    push_cast
    field
  refine ⟨Ψ,
    { card_le
      order_le := le_rfl
      monomialCountLe := mod_cast few
      degree_le := le_rfl
      abs_le := Ψ_le
      mem := small
      factor_mem i := by split_ifs <;> simp [one_le, Nat.succ_le_iff.1 one_le]
      weight_mem β := ⟨heavy β (by omega), (hκ β).2⟩
      le_weight i β e term := ?_ }, fun β => by simpa only [value] using hΨ β⟩
  obtain rfl | ne := eq_or_ne i ⊥
  · simpa using first β e term
  · simpa only [ne, ite_false] using other β (e i)

theorem _root_.DigitHeight.HeightScales.ht_sub_pair_le_of_interpolates
    (fresh : Independent (T.restrict .inl) (T.restrict .inr)) {Y : S.DigitUniformTuple Unit}
    (eq : ∀ ω, Y ω () = ∑ β, u ^ (r - μ β) * x β * T.restrict .inr ω β) (hj : j ≤ n) :
    letI ξ := Y.point fun _ => low n j
    S.ht ξ - (S.divisorPairing u).pair ξ ((T.restrict .inr).point (κ · • low n n)) ≤ S.J := by
  classical
  obtain ⟨ℓ₀, lt₀, le₀, prime₀, chain₀⟩ := P.exists_isFarChain log_eq one_pos (by simp)
  obtain ⟨ℓ₁, lt₁, le₁, prime₁, chain₁⟩ := P.exists_isFarChain log_eq (by omega) le₀
  let ℓ := ![ℓ₀, ℓ₁]
  let q (f) := P.denominator u (ℓ f)
  have chain : ∀ f, S.IsFarChain P.numerator (q f) := Fin.forall_fin_two.2 ⟨chain₀, chain₁⟩
  choose Ψ system presents using fun f => P.exists_isSmallSystem log_eq card_le small hr hμ hx hκ
    (ℓ := ℓ f) (by fin_cases f <;> assumption) (by fin_cases f <;> assumption)
  let o : LowExponent P.Variable (S.W ^ 3) n := ⟨0, by simpa [degree] using S.depth_pos⟩
  let D : 𝓞 F := u ^ (r + 3)
  have pos (f i) := ((chain f).far i).pos
  have hD : D ≠ 0 := pow_ne_zero _ (mod_cast (pos 0 ⊥).ne')
  let W := ((T.restrict .inl).mul _ fun _ => hD).addComp (fresh.comp_left fun x e => D * x e)
    fun g => Pi.single o (∑ β, P.m * (u ^ (r - μ β) * x β) * g β)
  let s := W.point (risingWeight γ j (S.W ^ 3))
  let H := lipschitzHeight (3 * S.Λ) 0 s
  let e (w : ℕ) := (S.divisorPairing w).excess s (T.point (flagWeight κ))
  let m (i : P.Variable) := if i = ⊥ then 1 else S.W ^ 3
  let v (f) := ∏ i ∈ univ.erase ⊥, q f i ^ m i
  have upper (f) : H ≤ e (u * v f) + S.J / S.U ^ 2 := by
    have prod_eq : ∏ i, q f i ^ m i = u ^ 1 * v f := (mul_prod_erase _ _ (mem_univ ⊥)).symm
    rw [← pow_one u, ← prod_eq]
    exact (system f).lipschitzHeight_le_excess (chain f) hj hD (presents f) rfl (fun _ => rfl)
      ⟨S.scales.le_monomial (x := 1) (y := S.W ^ 3), le_rfl⟩
  have prime_to (f) {y} (h : IsCoprime y (ℓ f : 𝓞 F)) : IsCoprime y (v f : 𝓞 F) :=
    mod_cast IsCoprime.prod_right fun i hi =>
      (P.isCoprime_denominator h i (ne_of_mem_erase hi)).pow_right
  have left : IsCoprime (u : 𝓞 F) (v 0) := prime_to 0 prime₀.of_mul_left_left
  have right : IsCoprime (u : 𝓞 F) (v 1) := prime_to 1 prime₁.of_mul_left_left
  have both : IsCoprime (v 0 : 𝓞 F) (v 1) :=
    prime_to 1 (prime_to 0 prime₁.of_mul_left_right.symm).symm
  have lower : e (u * v 0) + e (u * v 1) ≤ e u + (H + S.J / S.U ^ 11 * ‖s‖) := by
    have v_pos (f) : 0 < v f := prod_pos fun i _ => pow_pos (pos f i) _
    have ne : u * (v 0 * v 1) ≠ 0 := (mul_pos (pos 0 ⊥) (mul_pos (v_pos 0) (v_pos 1))).ne'
    have log_le : Real.log u + (Real.log (v 0) + Real.log (v 1)) ≤ S.U * S.J := by
      grw [log_eq, (system 0).log_prod_le (chain 0), (system 1).log_prod_le (chain 1)]
      exact S.scales.le_monomial
    exact excess_mul_add_excess_mul_le ne left right both log_le (system 0).ht_le (system 0).norm_le
  have s_le : ‖s‖ ≤ S.U ^ 2 := W.norm_point_le
    { card_le := (Fintype.card_le_of_embedding .inl).trans (system 0).card_le_U
      le := fun x => ((system 0).isModerate_add (j := j) le_rfl).le (.inl x) }
  have errors : 2 * (S.J / S.U ^ 2) + S.J / S.U ^ 11 * ‖s‖ ≤ S.J / 2 := by
    have J_pos := S.J_pos
    grw [s_le]
    exact S.scales.le_monomial
  have known : (⇑Y).FactorsThrough (T.restrict .inr) := fun _ _ same => by
    simp [funext_iff, eq, same]
  have dropped : _ ≤ H - e u + S.J / 2 := (system 0).ht_sub_pair_le fresh
    (Y := Y.mul _ fun _ => P.m_ne) (known.comp_left fun y i => P.m * y i) hD (u := u) (o := o) rfl
    (fun x => by simp [DigitUniformTuple.mul, eq, mul_sum, ← mul_assoc, W]; rfl)
    ((meanLogAbs_natCast u).trans log_eq).le
  rw [DigitUniformTuple.point_mul] at dropped
  have cancelled : H - e u ≤ S.J / 2 := by linear_combination upper 0 + upper 1 + lower + errors
  exact dropped.trans (by linarith)

end SmallInterpolants

end DigitHeight.HeightScales
