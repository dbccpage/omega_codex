import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.ChainMonomials

set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Far.Wild

open Filter FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField Real Base Grand.Limit FormsAsCovers.Infinity.Pole
open Grand (Chain Exponent HasField Fld)
open scoped ContDiff

attribute [-simp] Grand.Chain.val_apply

section
variable {n : ℕ} [HasField n] {P : Type} {c : P → Chain n} {D E : P → ℝ} {ψ χ : ℝ → ℝ}

variable (c D ψ) in
def HasPole : Prop := n = 2 → ∃ M, ∀ p, IsQuaternion (c p) → D p ≤ depth (c p) * ψ (spot (c p)) + M * ((c p).z + (c p).mirror.z)

theorem HasPole.mono (h : HasPole c D ψ) (l : ∀ σ, ψ σ ≤ χ σ) : HasPole c D χ := fun two => (h two).imp fun _ h p q => by
  have := depth_nonneg (c p); grw [h p q, l]

theorem HasPole.add (h : HasPole c D ψ) (k : HasPole c E χ) : HasPole c (D + E) (ψ + χ) := fun two =>
  let ⟨⟨a, h⟩, b, k⟩ := And.intro (h two) (k two); ⟨a + b, fun p q => by dsimp; linarith [h p q, k p q]⟩

theorem HasPole.cancel (h : HasPole c D (-ψ)) (k : HasPole c E ψ) : HasPole c (D + E) 0 := neg_add_cancel ψ ▸ h.add k

theorem HasPole.sup (h : HasPole c D ψ) (k : HasPole c E ψ) : HasPole c (D ⊔ E) ψ := fun two =>
  let ⟨⟨a, h⟩, b, k⟩ := And.intro (h two) (k two); ⟨max a b, fun p q => have := add_nonneg (c p).z_nonneg (c p).mirror.z_nonneg
    max_le (by grw [h p q, ← le_max_left]) (by grw [k p q, ← le_max_right])⟩

variable [Divisors P]

variable (c) in
def mild : AddSubmonoid (P → ℝ) where
  carrier := {D | IsConvex D ∧ (∀ p, IsFinite (c p) → D p ≤ 0) ∧ HasPole c D 0}
  zero_mem' := ⟨Base.convex_zero, by simp, fun _ => ⟨0, by simp⟩⟩
  add_mem' a b := ⟨a.1.plus b.1, fun p f => add_nonpos (a.2.1 p f) (b.2.1 p f), (a.2.2.add b.2.2).mono (by simp)⟩

theorem sup_mild (a : D ∈ mild c) (b : E ∈ mild c) : D ⊔ E ∈ mild c := ⟨Divisors.sup_mem a.1 b.1, fun p f => max_le (a.2.1 p f) (b.2.1 p f), a.2.2.sup b.2.2⟩

theorem exists_mild {S : Set (P → ℝ)} (fin : S.Finite) (sub : S ⊆ mild c) : ∃ D ∈ mild c, ∀ E ∈ S, E ≤ D :=
  let ⟨D, l⟩ := (@Set.Finite.bddAbove (mild c) _ ⟨fun a b => ⟨⟨_, sup_mild a.2 b.2⟩, le_sup_left (a := a.1), le_sup_right (a := a.1)⟩⟩ ⟨0⟩ _ (fin.preimage Subtype.val_injective.injOn))
  ⟨D, D.2, fun E m => @l ⟨E, sub m⟩ m⟩

theorem le_of_mild (two : n = 2) (h : D ∈ mild c) : ∃ M, ∀ p, IsQuaternion (c p) → D p ≤ M * ((c p).z + (c p).mirror.z) := by simpa using h.2.2 two

end

variable {n M : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero M] [IsGauss (Fld n)] (G : Tests.Hecke.Good n M) {ψ : ℝ → ℝ}

theorem eventually_theta (k : Continuous ψ) (s : HasCompactSupport ψ) :
    ∀ᶠ C : ℕ in atTop, ∀ ⦃P : Type⦄ (c : P → Chain (base n)), HasPole c (-orders c (C • thetaUnit _ 0)) (-ψ) := by
  obtain ⟨B, -, l⟩ := exists_le_profile (le_two (base n)) k s
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B] with C big P c
  refine HasPole.mono (ψ := fun σ => -(C * profile (base n) σ)) (fun two => ?_) fun σ =>
    neg_le_neg ((le_of_abs_le (l σ)).trans (mul_le_mul_of_nonneg_right big (profile_pos (le_two (base n)) σ).le))
  obtain ⟨A, -, order⟩ := exists_isOrder_theta two
  refine ⟨C * A, fun p q => ?_⟩
  have := (abs_le.1 (((order 0 _ q.1).mul C).pole q)).1
  simp at this ⊢; linarith

variable {P : Type} [Divisors P] {c : P → Chain (base n)}

theorem hasPole_legs : ∀ D ∈ ({orders c (fast G), -orders c (fast G), -orders c (fast G).exponentFieldMirror} : Set _), HasPole c D 0 := fun D m _ => by
  obtain ⟨A, le⟩ := (eventually_all.2 fun w : InfinitePlace (Fld n) => eventually_ge_atTop |log (w G.b.1)|).exists
  have key {c : Chain (base n)} (f : c.IsFixed) : -c.fieldAnomaly G.b ≤ |A| * c.z := by
    obtain z | z := c.z_nonneg.eq_or_lt'
    · simpa [z] using (Period.Local.zeros_fieldAnomaly G f).2.1 z
    refine (neg_le_abs _).trans ?_
    rw [f.fieldAnomaly_eq, c.zFin_of_z_pos z]
    simpa [abs_of_pos z, mul_comm c.z, z] using (le c.place).trans (le_abs_self A)
  refine ⟨|A|, fun p q => ?_⟩
  have a := key q.1; have b := key q.1.isFixed_fieldMirror; have neg := not_le.1 (mt (Period.Local.zeros_fieldAnomaly G q.1).2.2 q.2.choose_spec.z_pos.ne')
  rw [Chain.fieldMirror_z] at b
  have := mul_nonneg (abs_nonneg A) (c p).z_nonneg; have := mul_nonneg (abs_nonneg A) (c p).mirror.z_nonneg
  obtain rfl | rfl | rfl := m <;> simp [val_anomalyExponent, val_fmirror_anomalyExponent] <;> linarith!

theorem exists_equations (k : IsChains c) (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) :
    ∃ K H, IsConvex K ∧ IsConvex H ∧ HasPole c K (-ψ) ∧ HasPole c H ψ ∧ ∀ p, IsFinite (c p) → K p = -band (c p) ψ ∧ H p = band (c p) ψ := by
  by_cases two : base n = 2; swap
  · obtain ⟨H, K, a, b, e⟩ := k.flatOn_finite_band d s
    exact ⟨K, H, b, a, (absurd · two), (absurd · two), fun p f => ⟨neg_eq_iff_eq_neg.1 (e p f).2.symm, (e p f).1.symm⟩⟩
  have one {ψ} (d : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ) : ∃ H, IsConvex H ∧ HasPole c H ψ ∧ ∀ p, IsFinite (c p) → H p = band (c p) ψ := by
    obtain ⟨C, h⟩ := (Infinity.Pole.exists_convex_equation_isOrder two k d s).exists
    obtain ⟨H, convex, -, -, order⟩ := h 0
    simp only [sub_zero] at order
    exact ⟨H, convex, fun _ => ⟨_, fun p q => sub_le_iff_le_add'.1 (le_of_abs_le ((order p).pole q))⟩, fun p f => ((order p).finite f).tsum_eq.symm⟩
  obtain ⟨⟨K, a, b, e⟩, H, x, y, z⟩ := And.intro (one (ψ := -ψ) d.neg s.neg) (one d s)
  exact ⟨K, H, a, x, b, y, fun p f => ⟨by simp [e p f, band, tsum_neg], z p f⟩⟩

end FormsAsCovers.Summit.Far.Wild
