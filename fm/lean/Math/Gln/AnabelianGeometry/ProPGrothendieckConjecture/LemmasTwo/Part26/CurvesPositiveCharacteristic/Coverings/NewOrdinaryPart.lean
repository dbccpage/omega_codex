import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.NoExactRegularForm

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Filter
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
variable {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k} (m : CurveMapWithPlaces k Y.F T.F)
omit [IsAlgClosed k] in
theorem lb_not {D : Dv k T.F} {h : T.F} (h0 : h ≠ 0) {Q : Place k T.F} (lt : ord Q h < -D Q) : h ∉ LL D := fun e => by
  have := e.resolve_left h0 Q
  omega
theorem lb_rep {n : ℕ} (fu : CoveringFullnessCondition m.ψ n) {c : AuxiliaryDivisorType Y} (hc : c ∈ PicardTorsion Y n) : ∃ (E : Dv k Y.F) (f : Y.F) (y : T.F), c = E ∧ f ≠ 0 ∧ (∀ V, ord V f = n * E V) ∧ y ^ n = m.ψ f := by
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨f, f0, hf⟩ : n • E ∈ principalDivisorSubgroup k Y.F := (QuotientAddGroup.eq_zero_iff _).1 hc
  have o : ∀ V, ord V f = n * E V := fun V => by
    rw [← principalDivisor_apply₂, ← hf, Finsupp.smul_apply, nsmul_eq_mul]
  obtain ⟨y, hy⟩ := fu.1 f fun V => ⟨E V, o V⟩
  exact ⟨E, f, y, rfl, f0, o, hy⟩
theorem deg_eq_zero_of_ord_eq_mul {n : ℕ} (n0 : n ≠ 0) {E : Dv k Y.F} {f : Y.F} (hf : ∀ V, ord V f = n * E V) : deg E = 0 := by
  have e : dv k f = (n : ℤ) • E := Finsupp.ext fun V => by rw [principalDivisor_apply₂, hf, Finsupp.smul_apply, smul_eq_mul]
  have := deg_principal_divisor_eq_zero₃ (k := k) f
  rw [e, deg_smul] at this
  exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 n0)
theorem lb_two {n : ℕ} (n0 : n ≠ 0) {K' : Dv k T.F} {P Q : Place k T.F} (PQ : P ≠ Q) {γ : T.F ≃ₐ[k] T.F} (hγ : ∀ a, γ (m.ψ a) = m.ψ a) (st : ∀ a, γ a ∈ Q.1 ↔ a ∈ P.1) {y y₀ : T.F} {f f₀ s₁ s₂ : Y.F}
    (y0 : y ≠ 0) (hy : y ^ n = m.ψ f) (y1 : y₀ ≠ 0) (hy₀ : y₀ ^ n = m.ψ f₀) (ne : γ y₀ ≠ y₀) (m₁ : y * m.ψ s₁ ∈ LL K') (m₂ : y * y₀ * m.ψ s₂ ∈ LL K') (z₁ : s₁ ≠ 0) (z₂ : s₂ ≠ 0)
    (o₁ : ord P (y * m.ψ s₁) = -K' P) (o₂ : ord P (y * y₀ * m.ψ s₂) = -K' P) (o₃ : ord Q (y * y₀ * m.ψ s₂) = -K' Q) (KK : K' P = K' Q) :
    ∃ a : k, y * m.ψ s₁ - a • (y * y₀ * m.ψ s₂) ∈ LL (K' - single P 1) ∧ y * m.ψ s₁ - a • (y * y₀ * m.ψ s₂) ∉ LL (K' - single P 1 - single Q 1) := by
  classical
  obtain ⟨h₁, e₁⟩ : ∃ h₁, h₁ = y * m.ψ s₁ := ⟨_, rfl⟩
  obtain ⟨h₂, e₂⟩ : ∃ h₂, h₂ = y * y₀ * m.ψ s₂ := ⟨_, rfl⟩
  rw [← e₁] at m₁ o₁ ⊢
  rw [← e₂] at m₂ o₂ o₃ ⊢
  have n₁ : h₁ ≠ 0 := e₁ ▸ mul_ne_zero y0 ((map_ne_zero _).2 z₁)
  have n₂ : h₂ ≠ 0 := e₂ ▸ mul_ne_zero (mul_ne_zero y0 y1) ((map_ne_zero _).2 z₂)
  obtain ⟨c, cn, hc⟩ := exists_deck_root_eq_rootOfUnity_smul m n0 hγ y0 hy
  obtain ⟨ζ, -, hζ⟩ := exists_deck_root_eq_rootOfUnity_smul m n0 hγ y1 hy₀
  have c0 : c ≠ 0 := fun q => by rw [q, zero_pow n0] at cn; exact zero_ne_one cn
  have ζ1 : ζ - 1 ≠ 0 := fun q => ne (by rw [hζ, sub_eq_zero.1 q, one_smul])
  obtain ⟨a, ha⟩ := ord_value P n₂ o₂ (Or.inr o₁.ge : h₁ = 0 ∨ -K' P ≤ ord P h₁)
  have a0 : a ≠ 0 := fun q => by
    rw [q, zero_smul, sub_zero] at ha
    have := ha.resolve_left n₁
    omega
  have g₁ : γ h₁ = c • h₁ := by rw [e₁, map_mul, hγ, hc, smul_mul_assoc]
  have g₂ : γ h₂ = (c * ζ) • h₂ := by rw [e₂, map_mul, map_mul, hγ, hc, hζ, smul_mul_smul_comm, smul_mul_assoc]
  have gh : γ (h₁ - a • h₂) = c • (h₁ - (a * ζ) • h₂) := by rw [map_sub, map_smul, g₁, g₂, smul_sub, smul_smul, smul_smul]; congr 2; ring
  have h' : h₁ - (a * ζ) • h₂ = 0 ∨ -K' P + 1 ≤ ord Q (h₁ - (a * ζ) • h₂) := by
    rcases ha with ha | ha
    · rw [ha, map_zero] at gh
      exact Or.inl ((smul_eq_zero.1 gh.symm).resolve_left c0)
    · rw [← ord_apply_eq_of_mem_iff γ.toRingEquiv P Q st] at ha
      rw [show γ.toRingEquiv (h₁ - a • h₂) = γ (h₁ - a • h₂) from rfl, gh, ord_smul _ c0] at ha
      exact Or.inr ha
  have sp : h₁ - a • h₂ = (a * (ζ - 1)) • h₂ + (h₁ - (a * ζ) • h₂) := by rw [mul_sub, mul_one, sub_smul]; abel
  have az : a * (ζ - 1) ≠ 0 := mul_ne_zero a0 ζ1
  obtain ⟨hn, hq⟩ := ord_add_of_lt Q (smul_ne_zero az n₂) (h'.imp id fun l => by rw [ord_smul _ az, o₃, ← KK]; omega)
  rw [← sp, ord_smul _ az, o₃] at hq
  rw [← sp] at hn
  refine ⟨a, Or.inr fun τ => ?_, lb_not hn (by rw [hq, Finsupp.sub_apply, Finsupp.sub_apply, single_eq_same, single_eq_of_ne PQ.symm]; omega)⟩
  rw [Finsupp.sub_apply, single_apply]
  split_ifs with e
  · rw [← e]
    have := ha.resolve_left hn
    omega
  · have := ((mem_riemannRochSpace K' _).1 (sub_mem ((mem_riemannRochSpace K' _).2 m₁) (Submodule.smul_mem _ a ((mem_riemannRochSpace K' _).2 m₂)))).resolve_left hn τ
    omega
section
variable (ho : ∀ τ a, ord τ (m.ψ a) = ord (m.π τ) a)
include ho
theorem lb_mem {y : T.F} {s : Y.F} {E D : Dv k Y.F} {D' : Dv k T.F} (y0 : y ≠ 0) (s0 : s ≠ 0) (oy : ∀ τ, ord τ y = E (m.π τ)) (hs : ∀ V, -D V ≤ ord V s) (le : ∀ τ, D (m.π τ) ≤ D' τ + E (m.π τ)) : y * m.ψ s ∈ LL D' :=
  Or.inr fun τ => by
    rw [ord_mul_pullback m ho y0 s0, oy]
    have := hs (m.π τ)
    have := le τ
    omega
end
theorem lb_of (hs : HS) (rk : RiemannRochWithForms) (bb : BB) (pb : CurvePullbackStatement) (km : LevelCoveringStatement) (f1 : F1) (f2 : F2) : NewOrdinaryPartEmbeds := by
  classical
  intro p hp k _ _ _ Y d x dx g t K hg ty kn g3
  obtain ⟨M, bn, hM⟩ := bb p k Y d x dx g t K hg ty kn
  obtain ⟨E₁, dE₁, nE₁⟩ := f1 p k Y d x dx g t K hg ty kn
  obtain ⟨C₁, hC₁⟩ := f2 p k Y d x dx _ M E₁ bn fun h => nE₁ ((hM _).1 h)
  obtain ⟨E₂, dE₂, lE₂⟩ := lb_e0 hg g3
  obtain ⟨C₂, hC₂⟩ := f2 p k Y d x dx 1 _ E₂ isBundleWithSection_one fun h => by have := (lb_bd _).1 h; omega
  replace rk := rk p k Y d x dx g t K hg ty kn
  refine eventually_atTop.2 ⟨2 * C₁ + 2 * C₂ + p + 1, fun n hn pn T ψ d' K' ex fu => ?_⟩
  obtain ⟨m, rfl⟩ := (pb k Y T).1 ψ
  have np : n ≠ p := by omega
  have nk : (n : k) ≠ 0 := fun q => np ((Nat.prime_dvd_prime_iff_eq hp.out pn).1 ((CharP.cast_eq_zero_iff k p n).1 q)).symm
  obtain ⟨fin, -, ho, orb⟩ := km k Y T m n nk fu
  have big : 2 * (n * C₁ + C₂) < n ^ 2 := by
    have a1 : n * (2 * C₁ + 2 * C₂ + p + 1) ≤ n * n := Nat.mul_le_mul_left n hn
    have a2 : C₂ ≤ n * C₂ := Nat.le_mul_of_pos_left _ pn.pos
    nlinarith [a1, a2, pn.pos, Nat.zero_le (n * p)]
  intro P Q
  have h1 := hC₁ n nk fin 0 (by rw [deg_zero, dE₁])
  have h2 := hC₂ n nk fin (single (m.π P) 1 + single (m.π Q) 1) (by rw [dE₂, deg_add, deg_single, deg_single]; norm_num)
  have KP := lb_K m ho kn ex
  have pk : ∀ (E : Dv k Y.F) f y, (E : AuxiliaryDivisorType Y) ∈ PicardTorsion Y n → ((∀ j : ℕ, ¬ n ∣ j → j • (E : AuxiliaryDivisorType Y) ∉ {c ∈ PicardTorsion Y n | ∃ E : Dv k Y.F, c = E ∧ Bd M (0 + E)}) ∧
        -(E : AuxiliaryDivisorType Y) ∉ {c ∈ PicardTorsion Y n | ∃ E : Dv k Y.F, c = E ∧ Bd (fun _ : Place k Y.F => (1 : Matrix (Fin 1) (Fin 1) Y.F)) (single (m.π P) 1 + single (m.π Q) 1 + E)}) → f ≠ 0 → (∀ V, ord V f = n * E V) → y ^ n = m.ψ f →
      y ≠ 0 ∧ (∀ τ, ord τ y = E (m.π τ)) ∧ NoExactRegularFormAlongRoot d' K' m.ψ n y ∧ (∃ s, s ≠ 0 ∧ (∀ V, -(K + E) V ≤ ord V s) ∧ ord (m.π P) s = -(K + E) (m.π P)) ∧
        ∃ s, s ≠ 0 ∧ (∀ V, -(K + E - single (m.π P) 1 : Dv k Y.F) V ≤ ord V s) ∧ ord (m.π Q) s = -(K + E - single (m.π P) 1 : Dv k Y.F) (m.π Q) := by
    intro E f y cS gd f0 hf hy
    have cS' : n • (E : AuxiliaryDivisorType Y) = 0 := cS
    have l : dm k (LL (single (m.π P) 1 + single (m.π Q) 1 + -E)) = 0 := by
      by_contra q
      exact gd.2 ⟨by show n • -(E : AuxiliaryDivisorType Y) = 0; rw [smul_neg, cS', neg_zero], -E, rfl, (lb_bd _).2 (Nat.pos_of_ne_zero q)⟩
    obtain ⟨l0, l1, l2⟩ := dim_canonical_add_separates_two_points rk (deg_eq_zero_of_ord_eq_mul pn.ne_zero hf) _ _ l
    exact ⟨fun q => (map_ne_zero m.ψ).2 f0 (by rw [← hy, q, zero_pow pn.ne_zero]), ord_root_eq_divisor_proj m ho pn.ne_zero hf hy,
      no_exact_regular_form_along_root_powers m ho hs pb dx kn ex pn np fu f0 hf hy l0 fun j nj th => gd.1 j nj ⟨by show n • j • (E : AuxiliaryDivisorType Y) = 0; rw [smul_comm, cS', smul_zero], j • E, rfl, by rw [zero_add]; exact (hM _).2 th⟩, lb_ex l1, lb_ex l2⟩
  have um : ∀ {y : T.F} {s : Y.F}, y ≠ 0 → NoExactRegularFormAlongRoot d' K' m.ψ n y → y * m.ψ s ∈ LL K' → y * m.ψ s ∈ Submodule.span k {h ∈ LL K' | ∃ y, NoExactRegularFormAlongRoot d' K' m.ψ n y ∧ h / y ∈ m.ψ.range} :=
    fun y0 oy h => Submodule.subset_span ⟨h, _, oy, ⟨_, (mul_div_cancel_left₀ _ y0).symm⟩⟩
  have mK : ∀ {E : Dv k Y.F} {y : T.F} {s : Y.F}, y ≠ 0 → s ≠ 0 → (∀ τ, ord τ y = E (m.π τ)) → (∀ V, -(K + E) V ≤ ord V s) → y * m.ψ s ∈ LL K' :=
    fun y0 s0 oy hs => lb_mem m ho y0 s0 oy hs fun τ => by rw [Finsupp.add_apply, KP]
  obtain ⟨c, cS, g1, -⟩ := lb_cnt pn (fun _ => Iff.rfl) fin (Set.sep_subset _ _) (Set.sep_subset _ _) h1 h2 big (c₀ := 0) (smul_zero n)
  obtain ⟨E, f, y, rfl, f0, hf, hy⟩ := lb_rep m fu cS
  obtain ⟨y0, oy, O1, ⟨s, s0, a1, b1⟩, ⟨s', s0', a1', b1'⟩⟩ := pk E f y cS g1 f0 hf hy
  refine ⟨⟨_, um y0 O1 (mK y0 s0 oy a1), lb_not (mul_ne_zero y0 ((map_ne_zero _).2 s0)) (Q := P) (by
    rw [ord_mul_pullback m ho y0 s0, oy, b1, Finsupp.sub_apply, single_eq_same, Finsupp.add_apply, KP]; omega)⟩, ?_⟩
  by_cases c2 : P ≠ Q ∧ m.π P = m.π Q
  · obtain ⟨PQ, e⟩ := c2
    obtain ⟨γ, hγ, st⟩ := orb P Q e
    have γ1 : γ ≠ 1 := fun q => PQ (Subtype.ext (SetLike.ext fun a => by
      have := st a
      rw [q] at this
      exact this.symm))
    obtain ⟨y₀, ⟨f₀, df₀, e₀⟩, ne₀⟩ : ∃ y₀ ∈ {y | ∃ f, DivisorDivisibleBy k n f ∧ y ^ n = m.ψ f}, γ y₀ ≠ y₀ := by
      by_contra no
      push Not at no
      exact γ1 (algEquiv_eq_one_of_fixes_generators γ fu.2 no)
    have y1 : y₀ ≠ 0 := fun q => ne₀ (by rw [q, map_zero])
    have f1' : f₀ ≠ 0 := fun q => y1 (by rw [q, map_zero] at e₀; exact (pow_eq_zero_iff pn.ne_zero).1 e₀)
    obtain ⟨E₀, hE₀⟩ : ∃ E₀ : Dv k Y.F, ∀ V, ord V f₀ = n * E₀ V :=
      ⟨(dv k f₀).mapRange (· / (n : ℤ)) (Int.zero_ediv _), fun V => by rw [mapRange_apply, principalDivisor_apply₂]; exact (Int.mul_ediv_cancel' (df₀ V)).symm⟩
    have c0S : (E₀ : AuxiliaryDivisorType Y) ∈ PicardTorsion Y n := (QuotientAddGroup.eq_zero_iff (n • E₀)).2 ⟨f₀, f1', Finsupp.ext fun V => by rw [principalDivisor_apply₂, hE₀, Finsupp.smul_apply, nsmul_eq_mul]⟩
    obtain ⟨c, cS, g1, g2⟩ := lb_cnt pn (fun _ => Iff.rfl) fin (Set.sep_subset _ _) (Set.sep_subset _ _) h1 h2 big c0S
    obtain ⟨E, f, y, rfl, f0, hf, hy⟩ := lb_rep m fu cS
    obtain ⟨y0, oy, O1, ⟨s₁, z₁, a₁, b₁⟩, -⟩ := pk E f y cS g1 f0 hf hy
    obtain ⟨y2, oy2, O2, ⟨s₂, z₂, a₂, b₂⟩, -⟩ := pk (E + E₀) (f * f₀) (y * y₀) (by
      show n • ((E : AuxiliaryDivisorType Y) + (E₀ : AuxiliaryDivisorType Y)) = 0
      rw [smul_add, show n • (E : AuxiliaryDivisorType Y) = 0 from cS, show n • (E₀ : AuxiliaryDivisorType Y) = 0 from c0S, add_zero]) g2 (mul_ne_zero f0 f1')
      (fun V => by rw [ord_mul V f0 f1', hf, hE₀, Finsupp.add_apply]; ring) (by rw [mul_pow, hy, e₀, map_mul])
    obtain ⟨a, ha1, ha2⟩ := lb_two m pn.ne_zero PQ hγ st y0 hy y1 e₀ ne₀ (mK y0 z₁ oy a₁) (mK y2 z₂ oy2 a₂) z₁ z₂
      (by rw [ord_mul_pullback m ho y0 z₁, oy, b₁, Finsupp.add_apply, KP]; ring) (by rw [ord_mul_pullback m ho y2 z₂, oy2, b₂, KP]; simp only [Finsupp.add_apply]; ring)
      (by rw [ord_mul_pullback m ho y2 z₂, oy2, KP, ← e, b₂]; simp only [Finsupp.add_apply]; ring) (by rw [KP, KP, e])
    exact ⟨_, sub_mem (um y0 O1 (mK y0 z₁ oy a₁)) (Submodule.smul_mem _ a (um y2 O2 (mK y2 z₂ oy2 a₂))), ha1, ha2⟩
  · have le : ∀ τ, (K + E - single (m.π P) 1 : Dv k Y.F) (m.π τ) ≤ (K' - single P 1 : Dv k T.F) τ + E (m.π τ) := fun τ => by
      rw [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.sub_apply, KP, single_apply, single_apply]
      split_ifs with a b b
      · omega
      · omega
      · exact absurd (congrArg m.π b) a
      · omega
    have hP := lb_mem m ho y0 s0' oy a1' le
    have hK : y * m.ψ s' ∈ LL K' := hP.imp id fun h τ => by
      have := h τ
      have l : (K' - single P 1 : Dv k T.F) τ ≤ K' τ := (sub_le_self K' (single_nonneg.2 zero_le_one) : K' - single P 1 ≤ K') τ
      omega
    refine ⟨_, um y0 O1 hK, hP, lb_not (mul_ne_zero y0 ((map_ne_zero _).2 s0')) (Q := Q) ?_⟩
    rw [ord_mul_pullback m ho y0 s0', oy, b1', Finsupp.sub_apply, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.sub_apply, single_eq_same, KP, single_apply, single_apply]
    split_ifs with a b b
    · omega
    · exact absurd ⟨b, a⟩ c2
    · exact absurd (congrArg m.π b) a
    · omega
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
