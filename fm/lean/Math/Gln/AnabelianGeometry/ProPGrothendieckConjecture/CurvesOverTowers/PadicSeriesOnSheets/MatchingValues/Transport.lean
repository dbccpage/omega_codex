import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CompatiblePairs

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime]
theorem isClosed_of_subnormal {n} {B : Subgroup (padicAbsGaloisGroup p)} (h : Birational₂.IsSubnormalUpToFiniteIndex n B) : IsClosed (B : Set (padicAbsGaloisGroup p)) := by cases n; exacts [h ▸ isClosed_univ, h.1]
theorem Sn_succ_inf_of_normal_closed {n} {B N : Subgroup (padicAbsGaloisGroup p)} (h : Birational₂.IsSubnormalUpToFiniteIndex n B) (m : N.Normal) (c : IsClosed (N : Set (padicAbsGaloisGroup p))) : Birational₂.IsSubnormalUpToFiniteIndex (n + 1) (B ⊓ N) :=
  ⟨(isClosed_of_subnormal h).inter c, B, inf_le_left, .inr ⟨fun x a g => ⟨(g * x * g⁻¹).2, m.conj_mem _ a.2 g⟩⟩, h⟩
theorem eq_one_of_commutator_eq_one_of_Sn {n} {B : Subgroup (padicAbsGaloisGroup p)} (h : Birational₂.IsSubnormalUpToFiniteIndex n B) (b : B ≠ ⊥) {c} (k : ∀ g ∈ B, c * g * c⁻¹ * g⁻¹ = 1) : c = 1 :=
  Birational₂.subnormalCentralizerTrivial_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) n B c h b fun g m => commutatorElement_eq_one_iff_commute.1 (k g m)
theorem subnormal_inf_normal_ne_bot {N : Subgroup (padicAbsGaloisGroup p)} (m : N.Normal) (c : IsClosed (N : Set (padicAbsGaloisGroup p))) (n0 : N ≠ ⊥) (n : ℕ) : ∀ B, Birational₂.IsSubnormalUpToFiniteIndex n B → B ≠ ⊥ → B ⊓ N ≠ ⊥ := by
  induction n with
  | zero => rintro _ rfl -; rwa [top_inf_eq]
  | succ n ih =>
  rintro B ⟨-, D, le, st, sd⟩ b o
  have d := ih D sd fun e => b (eq_bot_iff.2 (e ▸ le))
  rcases st with st | st
  · have := (Birational₂.k2_of Birational₂.kf_holds (Birational₂.k0_of Birational₂.k0a_holds) Birational₂.subnormalKummerSpanBound_holds p ℚ_[p] (Qb p) (.inr ⟨.refl _⟩) _ _ (Sn_succ_inf_of_normal_closed sd m c) d).1
    refine st (Subgroup.relIndex_eq_zero_of_le_right (inf_le_left (b := N)) ?_)
    rw [← Subgroup.inf_relIndex_right, ← inf_assoc, inf_eq_left.2 le, o, Subgroup.relIndex_bot_left, Nat.card_eq_zero_of_infinite]
  exact b (eq_bot_iff.2 fun x a => eq_one_of_commutator_eq_one_of_Sn (Sn_succ_inf_of_normal_closed sd m c) d fun g k => o.le ⟨show _ ∈ B by
    simpa only [mul_assoc] using mul_mem a (show g * x⁻¹ * g⁻¹ ∈ B from st.conj_mem ⟨x⁻¹, le (inv_mem a)⟩ (inv_mem a) ⟨g, k.1⟩), N.mul_mem (m.conj_mem g k.2 x) (N.inv_mem k.2)⟩)
theorem snd_eq_conj_fst_of_eq_on_subgroups {n} {Γ : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p)} (c : IsClosed (Γ : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p))) (i : ∀ g ∈ Γ, g.2 = 1 → g.1 = 1) (s : Birational₂.IsSubnormalUpToFiniteIndex n (Γ.map (.fst _ _))) (s' : Birational₂.IsSubnormalUpToFiniteIndex n (Γ.map (.snd _ _))) (b : Γ.map (.fst _ _) ≠ ⊥)
    {M M' : Subgroup (padicAbsGaloisGroup p)} (m : M.Normal) (d : IsClosed (M : Set (padicAbsGaloisGroup p))) (o : M ≠ ⊥) (m' : M'.Normal) (d' : IsClosed (M' : Set (padicAbsGaloisGroup p))) (o' : M' ≠ ⊥) {τ}
    (h : ∀ g ∈ Γ, g.1 ∈ M → g.2 ∈ M' → g.2 = τ * g.1 * τ⁻¹) : ∀ g ∈ Γ, g.2 = τ * g.1 * τ⁻¹ := fun g k => by
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  obtain ⟨⟨_, ⟨x, x1, rfl⟩, x2⟩, x3⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 (subnormal_inf_normal_ne_bot m d o n _ s b)
  have x4 : x.2 ≠ 1 := fun e => x3 (Subtype.ext (i x x1 e))
  have := eq_one_of_commutator_eq_one_of_Sn (n := n + 1) (B := (Γ ⊓ M.prod M').map (MonoidHom.snd (padicAbsGaloisGroup p) (padicAbsGaloisGroup p))) (c := g.2⁻¹ * (τ * g.1 * τ⁻¹)) ⟨((c.inter (d.prod d')).isCompact.image continuous_snd).isClosed, _, Subgroup.map_mono inf_le_left,
    .inr ⟨by rintro ⟨_, _⟩ ⟨y, a, rfl⟩ ⟨_, u, e, rfl⟩; exact ⟨u * y * u⁻¹, ⟨Γ.mul_mem (Γ.mul_mem e a.1) (Γ.inv_mem e), m.conj_mem _ a.2.1 _, m'.conj_mem _ a.2.2 _⟩, rfl⟩⟩, s'⟩
    (fun e => x4 (eq_one_of_commutator_eq_one_of_Sn (Sn_succ_inf_of_normal_closed s' m' d') (subnormal_inf_normal_ne_bot m' d' o' n _ s' fun e => x4 (e.le ⟨x, x1, rfl⟩)) (by
      rintro _ ⟨⟨y, a, rfl⟩, f⟩
      exact e.le ⟨x * y * x⁻¹ * y⁻¹, ⟨Γ.mul_mem (Γ.mul_mem (Γ.mul_mem x1 a) (Γ.inv_mem x1)) (Γ.inv_mem a), show x.1 * y.1 * x.1⁻¹ * y.1⁻¹ ∈ M by
        simpa only [mul_assoc] using M.mul_mem (show x.1 ∈ M from x2) (m.conj_mem x.1⁻¹ (M.inv_mem x2) y.1), M'.mul_mem (m'.conj_mem _ f x.2) (M'.inv_mem f)⟩, rfl⟩))) (by
      rintro _ ⟨y, a, rfl⟩
      have u := h y a.1 a.2.1 a.2.2
      have v : g.2 * y.2 * g.2⁻¹ = τ * (g.1 * y.1 * g.1⁻¹) * τ⁻¹ := h (g * y * g⁻¹) (Γ.mul_mem (Γ.mul_mem k a.1) (Γ.inv_mem k)) (m.conj_mem _ a.2.1 _) (m'.conj_mem _ a.2.2 _)
      change _ * y.2 * _ * y.2⁻¹ = 1
      calc _ = g.2⁻¹ * (τ * (g.1 * (τ⁻¹ * y.2 * τ) * g.1⁻¹) * τ⁻¹) * g.2 * y.2⁻¹ := by group
        _ = 1 := by rw [show τ⁻¹ * y.2 * τ = y.1 by rw [u]; group, ← v]; group)
  exact inv_mul_eq_one.1 this
variable {X X' : ClosedCurveField p} {A D E : CurveWithCusps X} {A' D' E' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {e f f₁ b : X.Au → ℤ_[p]} {f' b' : X'.Au → ℤ_[p]} {d c c₁ : SheetWithZero 2 X} {c' : SheetWithZero 2 X'} (p2 : p ≠ 2)
theorem Mt_cj₂ {k k'} (m : (k, k') ∈ R) (n : D.NormalisesGroupAndCusps k) (h : MatchAlongGraph D R b b') : MatchAlongGraph D R (cj ℤ_[p] k b) (cj ℤ_[p] k' b') := fun g a o => h (k⁻¹ * g.1 * k, k'⁻¹ * g.2 * k') (mul_mem (mul_mem (inv_mem m) a) m) ((classModule_conj_mem_J_iff n).2 o)
theorem cj_indicator {k} (n : E.NormalisesGroupAndCusps k) : cj ℤ_[p] k (Set.indicator E.J b) = Set.indicator E.J (cj ℤ_[p] k b) := funext fun s => by classical exact if_congr (classModule_conj_mem_J_iff n) rfl rfl
theorem cj_one₂ : cj ℤ_[p] 1 b = b := funext fun s => congrArg b (by simp)
theorem galois_smul_ne_zero {σ : padicAbsGaloisGroup p} {a : ℂ_[p]} (h : a ≠ 0) : σ • a ≠ 0 := by rwa [← norm_ne_zero_iff, norm_padicAbsGalois_smul, norm_ne_zero_iff]
theorem galois_one_smul (a : ℂ_[p]) : (1 : padicAbsGaloisGroup p) • a = a := instMulSemiringActionAbsGaloisPadicComplex.one_smul a
variable (D D' R c c') in
def matchesValuesAfterMove (δ : X.Au) (τ : padicAbsGaloisGroup p) : Prop := ∃ u ≠ 0, ∀ b b' a a', D.IsPadicClass p b → MatchAlongGraph D R b b' → HasValueAtPoint₂ D (cj ℤ_[p] δ b) c a → HasValueAtPoint₂ D' b' c' a' → a' = u * τ • a
include p2
theorem matchesValuesAfterMove_mul (z : IsSimpleZeroOffCusps D f c) (z' : IsSimpleZeroOffCusps D' f' c') {δ τ h σ h' σ' k} (x : matchesValuesAfterMove D D' R c c' δ τ) (y : (h, σ) ∈ hzG p2 z) (y' : (h', σ') ∈ hzG p2 z') (m : (k, h') ∈ R) (n : D.NormalisesGroupAndCusps k) : matchesValuesAfterMove D D' R c c' (h * δ * k⁻¹) (σ' * τ * σ⁻¹) := by
  obtain ⟨u, u0, x⟩ := x
  obtain ⟨-, v, v0, y⟩ := inv_mem y
  obtain ⟨-, w, w0, y'⟩ := inv_mem y'
  refine ⟨σ' • (w⁻¹ * (u * τ • v)), galois_smul_ne_zero (mul_ne_zero (inv_ne_zero w0) (mul_ne_zero u0 (galois_smul_ne_zero v0))), fun b b' a a' i j r s => ?_⟩
  have q := y _ _ r
  rw [← cj_mul₂, show (h, σ)⁻¹.1 * (h * δ * k⁻¹) = δ * k⁻¹ by simp [mul_assoc], cj_mul₂] at q
  have := congrArg (σ' • ·) ((eq_inv_mul_iff_mul_eq₀ w0).2 (x _ _ _ _ (hom_conjAction_normalizer i (normalizes_inv n)) (Mt_cj₂ (inv_mem m) (normalizes_inv n) j) q (y' _ _ s)))
  simpa only [Prod.snd_inv, padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, mul_inv_cancel, galois_one_smul, mul_assoc] using this
theorem mem_hzG_of_matchesValuesAfterMove (z : IsSimpleZeroOffCusps D f c) (z' : IsSimpleZeroOffCusps D' f' c') (t : ∀ b, D.IsPadicClass p b → ∃ b', D'.IsPadicClass p b' ∧ MatchAlongGraph D R b b') {δ τ ε σ} (n : D.NormalisesGroupAndCusps δ) (n' : D.NormalisesGroupAndCusps ε) (x : matchesValuesAfterMove D D' R c c' δ τ) (y : matchesValuesAfterMove D D' R c c' ε σ) : (δ * ε⁻¹, τ⁻¹ * σ) ∈ hzG p2 z := by
  obtain ⟨u, u0, x⟩ := x
  obtain ⟨v, v0, y⟩ := y
  refine ⟨normalizes_mul₂ n (normalizes_inv n'), τ⁻¹ • (u⁻¹ * v), galois_smul_ne_zero (mul_ne_zero (inv_ne_zero u0) v0), fun b a o => ?_⟩
  have i := hom_conjAction_normalizer o.choose_spec.1.2.2.1 (normalizes_inv n')
  obtain ⟨b', j, k⟩ := t _ i
  obtain ⟨a', r⟩ := exists_hasValueAtPoint_of_isSimpleZeroOffCusps p2 z' j
  obtain ⟨w, s⟩ := exists_hasValueAtPoint_of_isSimpleZeroOffCusps p2 z (hom_conjAction_normalizer i n)
  have := congrArg (τ⁻¹ • ·) ((eq_inv_mul_iff_mul_eq₀ u0).2 ((x _ _ _ _ i k s r).symm.trans (y _ _ _ _ i k (by rwa [← cj_mul₂, mul_inv_cancel, cj_one₂]) r)))
  simp only [padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, inv_mul_cancel, galois_one_smul, ← mul_assoc] at this
  rwa [cj_mul₂, padicComplex_galois_smul_mul₂, ← this]
theorem isClosed_setOf_matchesValuesAfterMove (z : IsSimpleZeroOffCusps D f c) (z' : IsSimpleZeroOffCusps D' f' c') (t : ∀ b, D.IsPadicClass p b → ∃ b', D'.IsPadicClass p b' ∧ MatchAlongGraph D R b b') (l : A.IsCoveringWithSameCusps D) (n : ∀ s ∈ A.J, D.NormalisesGroupAndCusps s) : IsClosed {τ | ∃ δ ∈ A.J, matchesValuesAfterMove D D' R c c' δ τ} := by
  rcases Set.eq_empty_or_nonempty {τ | ∃ δ ∈ A.J, matchesValuesAfterMove D D' R c c' δ τ} with e | ⟨τ, δ, m, x⟩
  · exact e ▸ isClosed_empty
  have q : IsClosed (hzK p2 z A.J : Set (padicAbsGaloisGroup p)) := isClosed_of_le_of_relIndex_ne_zero (isClosed_subgroup_of_isSimpleZeroOffCusps p2 z) (Subgroup.map_mono (inf_le_inf_left _ (Subgroup.comap_mono l.1.1))) (hzK_relIndex_ne_zero p2 z l)
  have r : ∀ σ, σ ∈ hzK p2 z A.J ↔ ∃ h ∈ A.J, (h, σ) ∈ hzG p2 z := fun σ => ⟨by rintro ⟨g, a, rfl⟩; exact ⟨g.1, a.2, a.1⟩, fun ⟨h, a, b⟩ => ⟨(h, σ), ⟨b, a⟩, rfl⟩⟩
  have s : ∀ σ, (∃ δ ∈ A.J, matchesValuesAfterMove D D' R c c' δ σ) ↔ σ⁻¹ * τ ∈ hzK p2 z A.J := fun σ => by
    rw [r]
    refine ⟨fun ⟨ε, k, y⟩ => ⟨_, mul_mem k (inv_mem m), mem_hzG_of_matchesValuesAfterMove p2 z z' t (n ε k) (n δ m) y x⟩, fun ⟨h, k, y⟩ => ⟨_, mul_mem (mul_mem k m) (inv_mem (one_mem _)), ?_⟩⟩
    have := matchesValuesAfterMove_mul p2 (h' := 1) (σ' := 1) (k := 1) z z' x y (hzG p2 z').one_mem R.one_mem (curveStabilizer D).one_mem
    rwa [one_mul τ, mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  rw [show {σ | ∃ δ ∈ A.J, matchesValuesAfterMove D D' R c c' δ σ} = (fun σ => σ⁻¹ * τ) ⁻¹' hzK p2 z A.J from Set.ext s]
  exact q.preimage (continuous_inv.mul continuous_const)
variable (ly : ValuesAtPointsOverPoint₂) (lf : LF)
include ly
theorem exists_mul_pair_mem_of_fixes_zero (z₀ : IsSimpleZeroOffCusps A e d) (l : A.IsCoveringWithSameCusps D) (z : IsSimpleZeroOffCusps D f c) (y : LiesOverPoint₃ A d c) (n : ∀ s ∈ A.J, D.NormalisesGroupAndCusps s) {g} (a : A.NormalisesGroupAndCusps g) (a' : D.NormalisesGroupAndCusps g) (t : g (d.τ 1) = d.τ 1) (u : g d.b = d.b) (v : X.res g • d.z = d.z) : ∃ β ∈ A.J, (β * g, X.res g) ∈ hzG p2 z :=
  ((ly p X p2 A e d D f c z₀ l z y).2 g f c n z y a a' t u v).imp fun β k => ⟨k.1, normalizes_mul₂ (n β k.1) a', zC p (X.χ g)⁻¹.1, ((X.χ g)⁻¹.isUnit.map (zC p)).ne_zero, fun b a o => by
    simpa only [smul_smul, Units.inv_mul, one_smul] using Az_smul p2 (k.2 b a o) (X.χ g)⁻¹.1⟩
include lf
theorem exists_hasValueAtPoint_indicator_conj (z₀ : IsSimpleZeroOffCusps A e d) (l : A.IsCoveringWithSameCusps D) (z : IsSimpleZeroOffCusps D f c) (y : LiesOverPoint₃ A d c) (l₁ : D.IsCoveringWithSameCusps E) (z₁ : IsSimpleZeroOffCusps E f₁ c₁) (y₁ : LiesOverPoint₃ A d c₁) (n : ∀ s ∈ A.J, E.NormalisesGroupAndCusps s) : ∃ γ ∈ A.J, ∀ b a, HasValueAtPoint₂ D b c a → HasValueAtPoint₂ E (Set.indicator E.J (cj ℤ_[p] γ b)) c₁ a := by
  obtain ⟨e', d', z', y'⟩ := exists_Zo_Ly_of_Le p2 lf z l₁
  have on : ∀ a : ℂ_[p], X.res 1 • a = a := fun a => by rw [map_one, galois_one_smul]
  obtain ⟨γ, m, k⟩ := (ly p X p2 A e d E e' d' z₀ (hz_le p2 l l₁) z' (liesOverPoint_trans l y y')).2 1 f₁ c₁ n z₁ y₁ (curveStabilizer A).one_mem (curveStabilizer E).one_mem rfl rfl (on _)
  exact ⟨γ, m, fun b a o => by simpa only [on, map_one X.χ, Units.val_one, one_smul, mul_one, cj_indicator (n γ m)] using k _ _ (hasValueAtPoint_indicator_of_liesOverPoint p2 ly z l₁ z' y' o)⟩
end ProPGrothendieck.CurvesOverTowers
