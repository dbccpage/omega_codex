import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Metric

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
open Filter Topology Set Matrix Siegel Siegel.Theta

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {ψ : ℚ_[p] → ℂ}
  {τ τ' : Matrix n n ℂ} {u u' a : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

theorem act_surjective (h : IsUnit u) : Function.Surjective (act u) := fun y =>
  ⟨act ↑h.unit⁻¹ y, by
    rw [← act_mul, h.mul_val_inv]
    exact (congrArg (· *ᵥ y) PadicInt.Coe.ringHom.mapMatrix.map_one).trans (one_mulVec y)⟩

theorem continuousAt_lengthSq (hτ : τ ∈ upperHalfSpace n) (w : n ⊕ n → ℝ) : ContinuousAt (lengthSq · w) τ := by
  have hi : Continuous fun τ : Matrix n n ℂ => τ.map Complex.im := continuous_id.matrix_map Complex.continuous_im
  have h : ContinuousAt (fun τ : Matrix n n ℂ => (τ.map Complex.im)⁻¹) τ :=
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (isUnit_det_im hτ).unit)).comp
      (f := fun τ : Matrix n n ℂ => τ.map Complex.im) hi.continuousAt
  have : Continuous fun x : Matrix n n ℝ × Matrix n n ℝ × Matrix n n ℝ =>
      w ⬝ᵥ fromBlocks x.1 (-(x.1 * x.2.1)) (-(x.2.1 * x.1)) (x.2.2 + x.2.1 * x.1 * x.2.1) *ᵥ w := by fun_prop
  simpa only [lengthSq, metric, Function.comp_def, id] using
    this.continuousAt.comp (h.prodMk ((continuous_id.matrix_map Complex.continuous_re).prodMk hi).continuousAt)

theorem exists_finite_moebius (hτ : τ ∈ upperHalfSpace n) : ∃ Γ : Set (Matrix (n ⊕ n) (n ⊕ n) ℤ), Γ.Finite ∧
    ∀ᶠ x in 𝓝 (τ, τ), x.1 ∈ upperHalfSpace n → ∀ γ, IsSimilitude 1 γ → x.2 = moebius γ x.1 → γ ∈ Γ := by
  have key (y z : n ⊕ n → ℝ) : ∃ B : ℤ, ∀ᶠ x in 𝓝 (τ, τ), x.1 ∈ upperHalfSpace n → ∀ γ, IsSimilitude 1 γ →
      x.2 = moebius γ x.1 → y ⬝ᵥ γ.map (↑) *ᵥ z ≤ B := by
    obtain ⟨B, hB⟩ := exists_int_gt ((lengthSq τ (-(J n ℝ *ᵥ y)) + lengthSq τ z) / 2)
    refine ⟨B, ?_⟩
    filter_upwards [((((continuousAt_lengthSq hτ (-(J n ℝ *ᵥ y))).snd' (x := τ)).add
      ((continuousAt_lengthSq hτ z).fst' (y := τ))).div_const 2).eventually_lt_const hB] with x hx h1 γ hγ h2
    have := two_mul_pairing_le (moebius_mem (mem_symplecticGroup hγ) h1) (-(J n ℝ *ᵥ y)) (γ.map (↑) *ᵥ z)
    rw [lengthSq_moebius (mem_symplecticGroup hγ) h1, ← h2, pairing_eq_dotProduct, mulVec_neg,
      J_mulVec_J_mulVec, neg_neg] at this
    simp only [Pi.add_apply] at hx
    linarith
  choose B hB using fun (c : ℝ) i j => key (Pi.single i c) (Pi.single j 1)
  refine ⟨{γ | ∀ i j, γ i j ∈ Icc (-B (-1) i j) (B 1 i j)}, Finite.pi' fun i => Finite.pi' fun j => finite_Icc _ _, ?_⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (hB 1 i j).and (hB (-1) i j)]
    with x hx h1 γ hγ h2 i j
  refine ⟨neg_le.1 (Int.cast_le (R := ℝ).1 ?_), ?_⟩
  · simpa using (hx i j).2 h1 γ hγ h2
  · simpa using (hx i j).1 h1 γ hγ h2

section complex
variable {ϑ ϑ' : (n ⊕ n → ℚ_[p]) → ℂ}

structure IsPeriod (ϑ : (n ⊕ n → ℚ_[p]) → ℂ) (τ : Matrix n n ℂ) (u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : Prop where
  ne_zero : ϑ ≠ 0
  mem : τ ∈ upperHalfSpace n
  isUnit : IsUnit u
  eq : ∃ κ : ℂ, ∀ y, ϑ y = κ * theta τ (act u y)

def SameLeaf (ϑ ϑ' : (n ⊕ n → ℚ_[p]) → ℂ) : Prop := ∃ τ τ' u, IsPeriod ϑ τ u ∧ IsPeriod ϑ' τ' u

theorem IsPeriod.of_hasPeriod (h : HasPeriod ψ ϑ τ u) (h0 : ϑ ≠ 0) : IsPeriod ϑ τ u :=
  ⟨h0, h.mem, h.marking.choose_spec.1.isUnit, h.eq⟩

theorem IsPeriod.comp_act (h : IsPeriod ϑ τ u) (ha : IsUnit a) : IsPeriod (ϑ ∘ act a) τ (u * a) :=
  ⟨fun h0 => h.ne_zero ((act_surjective ha).injective_comp_right h0), h.mem, h.isUnit.mul ha,
    h.eq.imp fun κ h y => by simp [h, act_mul]⟩

theorem SameLeaf.comp_act (h : SameLeaf ϑ ϑ') (ha : IsUnit a) : SameLeaf (ϑ ∘ act a) (ϑ' ∘ act a) :=
  let ⟨τ, τ', _, h, h'⟩ := h
  ⟨τ, τ', _, h.comp_act ha, h'.comp_act ha⟩

theorem IsPeriod.exists_theta_eq (h : IsPeriod ϑ τ u) : ∃ κ : ℂ, ∀ y, theta τ (act u y) = κ * ϑ y := by
  obtain ⟨κ, hκ⟩ := h.eq
  have : κ ≠ 0 := fun h0 => h.ne_zero (funext fun y => by simp [hκ, h0])
  exact ⟨κ⁻¹, fun y => by rw [hκ, inv_mul_cancel_left₀ this]⟩

variable (hU : Uniqueness p n)
include hU

theorem IsPeriod.exists_moebius (h : IsPeriod ϑ τ u) (h' : IsPeriod ϑ τ' u') :
    ∃ γ, IsSimilitude 1 γ ∧ u' = γ.map (Int.cast : ℤ → ℤ_[p]) * u ∧ τ' = moebius γ τ := by
  obtain ⟨κ, hκ⟩ := h.eq
  obtain ⟨κ', hκ'⟩ := h'.exists_theta_eq
  obtain ⟨w, hw, rfl⟩ : ∃ w, IsUnit w ∧ u' = w * u :=
    ⟨u' * ↑h.isUnit.unit⁻¹, h'.isUnit.mul (Units.isUnit _), by rw [mul_assoc, IsUnit.val_inv_mul, mul_one]⟩
  obtain ⟨γ, h1, h2, h3⟩ := hU τ h.mem τ' h'.mem (w.map (↑)) (κ' * κ)
    ((isUnit_iff_isUnit_det _).1 (hw.map PadicInt.Coe.ringHom.mapMatrix)).ne_zero
    ((act_surjective h.isUnit).forall.2 fun y => by rw [mul_assoc, ← hκ, ← hκ', act_mul]; rfl)
  refine ⟨γ, h1, congrArg (· * u) (Matrix.ext fun i j => PadicInt.ext ?_), h3⟩
  exact congr($h2 i j)

theorem IsPeriod.hasPeriod (h : IsPeriod ϑ τ u) (hϑ : IsThetaNull ψ ϑ) : HasPeriod ψ ϑ τ u := by
  obtain ⟨τ₀, u₀, h₀⟩ := hϑ
  obtain ⟨γ, hγ, rfl, -⟩ := (IsPeriod.of_hasPeriod h₀ h.ne_zero).exists_moebius hU h
  exact ⟨h.mem, h₀.marking.imp fun ν hν => ⟨by simpa using (isSimilitude_intCast hγ).mul hν.1, hν.2⟩, h.eq⟩

theorem eventually_level_eq (hτ : τ ∈ upperHalfSpace n) (hu : IsUnit u) :
    ∀ᶠ x in 𝓝 ((τ, u), (τ, u)), ∀ ϑ, IsPeriod ϑ x.1.1 x.1.2 → IsPeriod ϑ x.2.1 x.2.2 → x.2.2 = x.1.2 := by
  obtain ⟨Γ, hΓ, h⟩ := exists_finite_moebius hτ
  have key (w : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) : ∀ᶠ x in 𝓝 ((τ, u), (τ, u)), x.2.2 = w * x.1.2 → w = 1 := by
    by_cases hw : w = 1
    · simp [hw]
    · refine ((isOpen_ne_fun continuous_snd.snd (continuous_fst.snd.const_mul w)).eventually_mem ?_).mono
        fun x h h' => (h h').elim
      exact fun h => hw (hu.mul_eq_right.1 h.symm)
  filter_upwards [((continuous_fst.prodMap continuous_fst).tendsto ((τ, u), (τ, u))).eventually h,
    hΓ.eventually_all.2 fun γ _ => key (γ.map (↑))] with x h1 h2 ϑ hx hx'
  obtain ⟨γ, hγ, e, e'⟩ := hx.exists_moebius hU hx'
  rw [e, h2 γ (h1 hx.mem γ hγ e') e, one_mul]

theorem exists_nhds_sameLeaf (hC : Continuity p n) (hϑ : IsThetaNull ψ ϑ) (h0 : ϑ ≠ 0) :
    ∃ U ∈ 𝓝 ϑ, ∀ V ⊆ U, IsPreconnected V → (∀ v ∈ V, IsThetaNull ψ v) → ∀ v ∈ V, ∀ v' ∈ V, SameLeaf v v' := by
  obtain ⟨τ, u, h⟩ := hϑ
  obtain ⟨O, hO, hx, huniq⟩ := exists_nhds_square (eventually_level_eq hU h.mem (IsPeriod.of_hasPeriod h h0).isUnit)
  refine ⟨_, (hC ψ ϑ τ u h0 h O (hO.mem_nhds hx)).and (eventually_ne_nhds h0), fun V hV hc hθ v hv v' hv' => ?_⟩
  choose! x hxO hx using fun v hv => (hV hv).1 (hθ v hv)
  have hp v hv := IsPeriod.of_hasPeriod (hx v hv) (hV hv).2
  have hcont : ContinuousOn (fun v => (x v).2) V := fun v hv N hN => by
    rw [mem_map]
    filter_upwards [nhdsWithin_le_nhds (hC ψ v _ _ (hV hv).2 (hx v hv) (O ∩ Prod.snd ⁻¹' N)
      (inter_mem (hO.mem_nhds (hxO v hv)) (continuousAt_snd hN))), self_mem_nhdsWithin] with w h1 hw
    obtain ⟨y, hy, h2⟩ := h1 (hθ w hw)
    have : (x w).2 = y.2 := huniq (mk_mem_prod hy.1 (hxO w hw)) w (.of_hasPeriod h2 (hV hw).2) (hp w hw)
    exact mem_preimage.2 (this ▸ hy.2)
  have : TotallyDisconnectedSpace (Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) :=
    inferInstanceAs (TotallyDisconnectedSpace (_ → _ → _))
  have e : (x v').2 = (x v).2 := (hc.image _ hcont).subsingleton ⟨v', hv', rfl⟩ ⟨v, hv, rfl⟩
  exact ⟨_, (x v').1, _, hp v hv, e ▸ hp v' hv'⟩

theorem countable_sameLeaf (h : IsPeriod ϑ τ u) (h' : IsPeriod ϑ' τ' u') :
    {a | IsUnit a ∧ SameLeaf (ϑ ∘ act a) ϑ'}.Countable := by
  have : Countable (Matrix (n ⊕ n) (n ⊕ n) ℤ) := inferInstanceAs (Countable (_ → _ → _))
  refine ((countable_range fun γ : Matrix (n ⊕ n) (n ⊕ n) ℤ × Matrix (n ⊕ n) (n ⊕ n) ℤ =>
    γ.1.map (Int.cast : ℤ → ℤ_[p]) * (γ.2.map (Int.cast : ℤ → ℤ_[p]) * u')).preimage
      h.isUnit.mul_right_injective).mono ?_
  rintro a ⟨ha, _, _, w, h1, h2⟩
  obtain ⟨γ, -, e, -⟩ := h1.exists_moebius hU (h.comp_act ha)
  obtain ⟨γ', -, rfl, -⟩ := h'.exists_moebius hU h2
  exact ⟨(γ, γ'), e.symm⟩

theorem IsPeriod.eventually_eq (h : IsPeriod ϑ τ u) (ha : IsUnit a) {α : Type*} {l : Filter α}
    {b c : α → Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} (hb : Tendsto b l (𝓝 a)) (hc : Tendsto c l (𝓝 a))
    (he : ∀ᶠ k in l, ∀ y, ϑ (act (b k) y) = ϑ (act (c k) y)) : b =ᶠ[l] c := by
  have hu : ∀ᶠ m in 𝓝 a, IsUnit m := by
    simp only [isUnit_iff_isUnit_det] at ha ⊢
    exact (Units.isOpen.preimage continuous_id.matrix_det).mem_nhds ha
  filter_upwards [((tendsto_const_nhds.prodMk_nhds (hc.const_mul u)).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (hb.const_mul u))).eventually (eventually_level_eq hU h.mem (h.isUnit.mul ha)),
    hb.eventually hu, hc.eventually hu, he] with k h1 h2 h3 h4
  exact h.isUnit.mul_left_cancel (h1 _ (h.comp_act h3) ((funext h4 : ϑ ∘ act (b k) = ϑ ∘ act (c k)) ▸ h.comp_act h2))

end complex

variable {ι : AlgebraicClosure ℚ →+* ℂ} {ϑ ϑ' : (n ⊕ n → ℚ_[p]) → AlgebraicClosure ℚ}
  {ρ ρ' : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) → Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]}

theorem isTateRepresentation_mul (h : IsTateRepresentation ϑ ρ) (c : AlgebraicClosure ℚ) :
    IsTateRepresentation (fun y => ϑ y * c) ρ := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  refine ⟨h.tendsto, ?_⟩
  filter_upwards [h.apply, (stabilizer_isOpen_of_isIntegral (K := ℚ) c).mem_nhds (one_mem _)] with σ h1 h2 y
  rw [map_mul, h1, show σ c = c from h2]

variable (hU : Uniqueness p n)
include hU

theorem IsPeriod.tateRepresentation_eq (h : IsPeriod (ι ∘ ϑ) τ u) (hρ : IsTateRepresentation ϑ ρ)
    (hρ' : IsTateRepresentation ϑ ρ') : ρ =ᶠ[𝓝 1] ρ' :=
  h.eventually_eq hU isUnit_one hρ.tendsto hρ'.tendsto <| by
    filter_upwards [hρ.apply, hρ'.apply] with σ h1 h2 y using congrArg ι ((h1 y).symm.trans (h2 y))

theorem IsPeriod.exists_isClosed (h : IsPeriod (ι ∘ ϑ) τ u) (hρ : IsTateRepresentation ϑ ρ) :
    ∃ N, IsClosed N ∧ ∀ a, IsUnit a → (IsTateRepresentation (ϑ ∘ act a) ρ ↔ a ∈ N) := by
  let N : Submodule ℤ_[p] (Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) :=
    { carrier := {a | ∀ᶠ σ in 𝓝 1, Commute a (ρ σ)}
      zero_mem' := by simp
      add_mem' := fun h h' => (Eventually.and h h').mono fun _ h => h.1.add_left h.2
      smul_mem' := fun c _ h => Eventually.mono h fun _ h => h.smul_left c }
  refine ⟨N, (Submodule.isCompact_of_fg (IsNoetherian.noetherian N)).isClosed, fun a ha =>
    ⟨fun h' => ?_, fun h' => ⟨hρ.tendsto, ?_⟩⟩⟩
  · refine h.eventually_eq hU ha (b := fun σ => a * ρ σ) (c := fun σ => ρ σ * a)
      (by simpa using hρ.tendsto.const_mul a) (by simpa using hρ.tendsto.mul_const a) ?_
    filter_upwards [hρ.apply, h'.apply] with σ h1 h2 y
    rw [act_mul, act_mul]
    exact congrArg ι ((h2 y).symm.trans (h1 _))
  · filter_upwards [hρ.apply, show ∀ᶠ σ in 𝓝 1, Commute a (ρ σ) from h'] with σ h1 h2 y
    simp only [Function.comp_apply, h1, ← act_mul, h2.eq]

theorem SameLeaf.exists_eq_mul (hF : Faltings p n n) (h : SameLeaf (ι ∘ ϑ) (ι ∘ ϑ')) (hϑ : IsThetaNull ψ (ι ∘ ϑ))
    (hϑ' : IsThetaNull ψ (ι ∘ ϑ')) (hρ : IsTateRepresentation ϑ ρ) (hρ' : IsTateRepresentation ϑ' ρ) :
    ∃ κ : ℂ, ∀ y, ι (ϑ y) = κ * ι (ϑ' y) := by
  obtain ⟨τ, τ', u, h, h'⟩ := h
  have H := hF ι ψ ψ ϑ ϑ' τ u τ' u ρ ρ 1 (fun e => h.ne_zero (by ext; simp [e]))
    (fun e => h'.ne_zero (by ext; simp [e])) (h.hasPeriod hU hϑ) (h'.hasPeriod hU hϑ') hρ hρ' (by simp)
  rw [mul_one, mul_nonsing_inv _ ((isUnit_iff_isUnit_det u).1 h.isUnit)] at H
  have key : ∀ l : ℤ_[p] →+ ℝ, (1 : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]).map l * complexStructure τ =
      complexStructure τ' * (1 : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]).map l := by
    generalize (1 : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]) = m at H
    induction H using Submodule.span_induction with
    | mem _ hA =>
      obtain ⟨A, hA, rfl⟩ := hA
      intro l
      have : (A.map (Int.cast : ℤ → ℤ_[p])).map l = l 1 • A.map (Int.cast : ℤ → ℝ) := by
        ext i j
        simpa [mul_comm] using map_zsmul l (A i j) 1
      rw [this, Matrix.smul_mul, hA, Matrix.mul_smul]
    | zero => simp
    | add _ _ _ _ h1 h2 => intro l; rw [Matrix.map_add _ (map_add l), add_mul, mul_add, h1, h2]
    | smul c _ _ h1 => exact fun l => h1 (l.comp (.mulLeft c))
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℚ_[p]))
  specialize key (.mk' (fun x => (l x : ℚ)) (by simp))
  rw [Matrix.map_one _ (by simp) (by simp [hl]), one_mul, mul_one] at key
  obtain rfl := eq_of_lengthSq h.mem h'.mem fun m => by simp only [lengthSq, dotProduct_metric, key]
  obtain ⟨κ, hκ⟩ := h.eq
  obtain ⟨κ', hκ'⟩ := h'.exists_theta_eq
  exact ⟨κ * κ', fun y => (hκ y).trans (by rw [hκ', mul_assoc]; rfl)⟩

end MainClauses.AnabelianReciprocity.Forms.Transfer.Analytic
