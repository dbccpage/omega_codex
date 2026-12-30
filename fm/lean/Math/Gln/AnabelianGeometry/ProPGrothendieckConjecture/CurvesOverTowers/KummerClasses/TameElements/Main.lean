import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.TameElements.Commutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SheetUnits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A A₁ A₂ : CurveWithCusps X} {A' A₁' : CurveWithCusps X'} {R R₁ : Subgroup (X.Au × X'.Au)} {V : X.ValuationRings} {V' : X'.ValuationRings} {t b : X.Ω} {ρ : Qb p} {e : X.Au → ℤ_[p]} {a : ℂ_[p]}
theorem exists_mul_mem_relation_smul_eq (w : A.IsClosedIsomorphismGraph₂ A' n R) (dc : ∀ g ∈ R, A.KeepsUniversalPoint V g.1 ↔ A'.KeepsUniversalPoint V' g.2) {s s'} (m : (s, s') ∈ R) (r : s • V = V) : ∃ k ∈ A'.K, (s, k * s') ∈ R ∧ (k * s') • V' = V' := by
  obtain ⟨k, a, c⟩ := (dc _ m).1 ⟨1, one_mem _, by rwa [one_mul]⟩
  exact ⟨k, a, by simpa using mul_mem (mem_map_prodComm_iff.1 ((w.2.1.k k).2 a)) m, c⟩
theorem stabilizer_le_iff_of_matched (w : A.IsClosedIsomorphismGraph₂ A' n R) (dc : ∀ g ∈ R, A.KeepsUniversalPoint V g.1 ↔ A'.KeepsUniversalPoint V' g.2) {H : Subgroup X.Au} {H' : Subgroup X'.Au} (mt : ∀ g ∈ R, g.1 ∈ H ↔ g.2 ∈ H') :
    (∀ s ∈ A.J, s • V = V → s ∈ H) ↔ ∀ s ∈ A'.J, s • V' = V' → s ∈ H' := by
  refine ⟨fun h s' a r => ?_, fun h s a r => ?_⟩
  · obtain ⟨s, m⟩ := w.2.1.su s' a
    rw [mem_map_prodComm_iff] at m
    obtain ⟨k, c, d⟩ := (dc _ m).2 ⟨1, one_mem _, by rwa [one_mul]⟩
    have : (k * s, s') ∈ R := by simpa using mul_mem ((w.1.k k).2 c) m
    exact (mt _ this).1 (h _ ((mem_geometric_iff_of_mem_graph w this).2 a) d)
  obtain ⟨s', m⟩ := w.1.su s a
  obtain ⟨k, -, c, d⟩ := exists_mul_mem_relation_smul_eq w dc m r
  exact (mt _ c).2 (h _ ((mem_geometric_iff_of_mem_graph w c).1 a) d)
theorem mem_J_iff_of_Pw (w : A.IsClosedIsomorphismGraph₂ A' n R₁) (f : ∀ g ∈ R, g.1 ∈ A.J ∨ g.2 ∈ A'.J → g ∈ R₁) : ∀ g ∈ R, g.1 ∈ A.J ↔ g.2 ∈ A'.J :=
  fun g m => ⟨fun o => (mem_geometric_iff_of_mem_graph w (f g m (.inl o))).1 o, fun o => (mem_geometric_iff_of_mem_graph w (f g m (.inr o))).2 o⟩
theorem J_le_of_matched_le (w : A.IsClosedIsomorphismGraph₂ A' n R) (l : A'.IsCoveringWithSameCusps A₁') {H H₁ : Subgroup X.Au} {H' : Subgroup X'.Au} (a : ∀ g ∈ R, g.1 ∈ H₁ ↔ g.2 ∈ A₁'.J) (c : ∀ g ∈ R, g.1 ∈ H ↔ g.2 ∈ H') (h : H₁ ≤ H) : A₁'.J ≤ H' :=
  fun s m => (w.2.1.su s (l.1.1 m)).elim fun _ o => (c _ (mem_map_prodComm_iff.1 o)).1 (h ((a _ (mem_map_prodComm_iff.1 o)).2 m))
variable (A A' n R V t) in
structure taG (B : CurveWithCusps X) (B' : CurveWithCusps X') : Prop where
  le : A.IsCoveringWithSameCusps B
  le' : A'.IsCoveringWithSameCusps B'
  iv : ∀ s ∈ A.J, s • V = V → s ∈ B.J
  st : ∀ g, A.NormalisesGroupAndCusps g → g • V = V → g t = t → ∀ s, g * s * g⁻¹ ∈ B.J ↔ s ∈ B.J
  ex : ∃ R₁, B.IsClosedIsomorphismGraph₂ B' (n + 1) R₁ ∧ R₁ ≤ R ∧ (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧ ∀ g ∈ R, g.1 ∈ B.J ∨ g.2 ∈ B'.J → g ∈ R₁
theorem fst_mem_group_iff_snd_mem_group (G : taG n A A' R V t A₁ A₁') : ∀ g ∈ R, g.1 ∈ A₁.J ↔ g.2 ∈ A₁'.J := let ⟨_, a, _, _, c⟩ := G.ex; mem_J_iff_of_Pw a c
variable (R V V' t) in
def matchedClassValues (t' : X'.Ω) (B : CurveWithCusps X) (B' : CurveWithCusps X') : Set (ℂ_[p] × ℂ_[p]) := {z | ∃ e e', MatchAlongGraph B R e e' ∧ B.HasValueAtPlace₅ t V e z.1 ∧ B'.HasValueAtPlace₅ t' V' e' z.2}
theorem smul_mem_matchedClassValues (l2 : L2) (p2 : p ≠ 2) (w : A.IsClosedIsomorphismGraph₂ A' n R) (G : taG n A A' R V t A₁ A₁') {g g' t'} (m : (g, g') ∈ R) (g1 : g • V = V) (g2 : g' • V' = V') (g3 : g t = t) (g4 : g' t' = t') {z} (h : z ∈ matchedClassValues R V V' t t' A₁ A₁') :
    (zC p (X'.χ g').1 * X.res g • z.1, zC p (X.χ g).1 * X'.res g' • z.2) ∈ matchedClassValues R V V' t t' A₁ A₁' := by
  obtain ⟨e, e', a, c, d⟩ := h
  have N := (w.1.nm _ m).1
  have N' : A'.NormalisesGroupAndCusps g' := (w.2.1.nm _ (mem_map_prodComm_iff.2 m)).1
  have st := G.st g N g1 g3
  refine ⟨_, _, fun s u v => ?_, Av_smul_cj l2 p2 ⟨st, G.le.2 ▸ N.2⟩ g1 g3 _ c, Av_smul_cj l2 p2 ⟨fun s' => ?_, G.le'.2 ▸ N'.2⟩ g2 g4 _ d⟩
  · rw [mul_comm]
    exact congrArg (((X.χ g).1 * (X'.χ g').1) * ·) (a _ (mul_mem (mul_mem (inv_mem m) u) m) ((st _).1 (by simpa [mul_assoc] using v)))
  by_cases o : s' ∈ A'.J
  · obtain ⟨s, u⟩ := w.2.1.su s' o
    rw [mem_map_prodComm_iff] at u
    exact ((fst_mem_group_iff_snd_mem_group G _ (mul_mem (mul_mem m u) (inv_mem m))).symm.trans (st s)).trans (fst_mem_group_iff_snd_mem_group G _ u)
  exact iff_of_false (fun q => o ((N'.1 _).1 (G.le'.1.1 q))) fun q => o (G.le'.1.1 q)
set_option maxHeartbeats 600000 in
theorem exists_near_res_eq_conj_res (lv : LevelsRanksParameters) (eu : EulerRankExistsUnique) (sw : SheetWeierstrassFactorization) (ka : KummerExponentsExist) (wi : WildInertiaAndTameGroup) (l1 : L1) (l2 : L2) (sb : TransportAlongGraphCoverings) (t1 : T1) (p2 : p ≠ 2) (w : A.IsClosedIsomorphismGraph₂ A' n R) (hV : V ∈ A.C) (hV' : V' ∈ A'.C) (dc : ∀ g ∈ R, A.KeepsUniversalPoint V g.1 ↔ A'.KeepsUniversalPoint V' g.2)
    {l : ℕ} [Fact l.Prime] (lp : l ≠ p) {γ} (γ1 : γ ∈ R.map (X.res.prodMap X'.res)) (γ2 : IsTameElementPair l γ) (c4 : A.C4) (c4' : A'.C4) (ph : ∀ A₁, A.IsCoveringWithSameCusps A₁ → ∃ f : _ → ℤ_[l], f.Surjective ∧ IsRamifiedInertiaFixedClass A₁ f V)
    (go : ∀ t ρ b n (B : Subgroup (padicAbsGaloisGroup p)), A.IsDiscSheet₂ t V ρ b → Birational₂.IsSubnormalUpToFiniteIndex n B → B ≠ ⊥ → ∃ A₂, A.IsCoveringWithSameCusps A₂ ∧ (∀ s ∈ A.J, s • V = V → s ∈ A₂.J) ∧ ∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, A₂.FixesValueRatios t V σ) → H.relIndex B = 0)
    (go' : ∀ t ρ b n (B : Subgroup (padicAbsGaloisGroup p)), A'.IsDiscSheet₂ t V' ρ b → Birational₂.IsSubnormalUpToFiniteIndex n B → B ≠ ⊥ → ∃ A₂, A'.IsCoveringWithSameCusps A₂ ∧ (∀ s ∈ A'.J, s • V' = V' → s ∈ A₂.J) ∧ ∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, A₂.FixesValueRatios t V' σ) → H.relIndex B = 0)
    (h1 : ∀ t ρ b (σ : padicAbsGaloisGroup p), A'.IsDiscSheet₂ t V' ρ b → (∀ A₂, A'.IsCoveringWithSameCusps A₂ → (∀ s ∈ A'.J, s • V' = V' → s ∈ A₂.J) → A₂.FixesValueRatios t V' σ) → σ = 1) :
    ∃ τ : padicAbsGaloisGroup p, HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → X'.res s' = τ * X.res s * τ⁻¹ := by
  have v := (A.st V hV).1
  obtain ⟨⟨t, ρ, b, sh⟩, nv⟩ := (lv p X p2 A).2.2.2.1 V v
  obtain ⟨t', ρ', b', sh'⟩ := ((lv p X' p2 A').2.2.2.1 V' (A'.st V' hV').1).1
  have γ0 : γ.1 ≠ 1 := fun o => γ2.2.2.2 ⟨NeZero.ne _, fun m y _ => by rw [o, Pi.one_apply, UniformSpace.Completion.coe_one, one_pow, one_mul]; exact instMulSemiringActionAbsGaloisPadicComplex.one_smul y⟩
  obtain ⟨A₃, l₃, i₃, z₃⟩ := go t ρ b _ _ sh (Sn_succ_map_inf_inertia (MonoidHom.fst _ _) wi p2 w.2.2.1 continuous_fst (by rw [Subgroup.map_map]; exact w.1.sn)) fun o => γ0 (o.le ⟨γ, ⟨γ1, γ2.1, γ2.2.1⟩, rfl⟩)
  obtain ⟨A₃', l₃', i₃', z₃'⟩ := go' t' ρ' b' _ _ sh' (Sn_succ_map_inf_inertia (MonoidHom.snd _ _) wi p2 w.2.2.1 continuous_snd (by have := w.2.1.sn; rw [Subgroup.map_map] at this ⊢; exact this)) fun o => γ0 (by
    have : γ.2 = 1 := o.le ⟨γ, ⟨γ1, γ2.1, γ2.2.1⟩, rfl⟩
    obtain ⟨g, m, rfl⟩ := γ1
    exact (res_fst_eq_one_iff_res_snd_eq_one w m).2 this)
  obtain ⟨A₄, R₄, l₄, w₄, -, -, u₄⟩ := exists_Pw_succ_of_Le_right lv sb p2 w l₃'
  have m₄ := mem_J_iff_of_Pw w₄ u₄
  let Λ := {x : CurveWithCusps X × CurveWithCusps X' // taG n A A' R V t x.1 x.2 ∧ x.1.J ≤ A₃.J ⊓ A₄.J}
  have dp : ∀ H, A.IsCoveringGroup H → (∀ s ∈ A.J, s • V = V → s ∈ H) → ∃ x : Λ, x.1.1.J ≤ H := fun H o i => by
    obtain ⟨H', a, c, d, f⟩ := exists_op_le_conj_stable sh.1 (op_inf₃ o (op_inf₃ l₃.1 l₄.1)) fun s m r => ⟨i s m r, i₃ s m r, (stabilizer_le_iff_of_matched w dc m₄).2 i₃' s m r⟩
    obtain ⟨B, k, rfl⟩ := (lv p X p2 A).1 _ c
    obtain ⟨B', R₁, k', q⟩ := exists_Pw_succ_of_Le_left lv sb p2 w k
    exact ⟨⟨(B, B'), ⟨k, k', d, f, R₁, q⟩, a.trans inf_le_right⟩, a.trans inf_le_left⟩
  choose r c sx using fun x : Λ => go_sh sw p2 sh x.2.1.le x.2.1.iv
  choose r' c' sx' using fun x : Λ => go_sh sw p2 sh' x.2.1.le' ((stabilizer_le_iff_of_matched w dc (fst_mem_group_iff_snd_mem_group x.2.1)).1 x.2.1.iv)
  let M := fun x : Λ => matchedClassValues R V V' t t' x.1.1 x.1.2
  have mo : ∀ x y : Λ, x.1.1.J ≤ y.1.1.J → M y ⊆ M x := fun x y h z ⟨e, e', a, d, d'⟩ => ⟨_, _, fun g m o => by
    rw [Set.indicator_of_mem o, Set.indicator_of_mem ((fst_mem_group_iff_snd_mem_group x.2.1 g m).1 o), a g m (h o)], Av_indicator_of_Le l1 l2 p2 (curveWithCusps_le_of_group_le y.2.1.le x.2.1.le h) (sx x) d,
    Av_indicator_of_Le l1 l2 p2 (curveWithCusps_le_of_group_le y.2.1.le' x.2.1.le' (J_le_of_matched_le w x.2.1.le' (fst_mem_group_iff_snd_mem_group x.2.1) (fst_mem_group_iff_snd_mem_group y.2.1) h)) (sx' x) d'⟩
  have T : ∀ x : Λ, ∃ (τ : padicAbsGaloisGroup p) (c : ℂ_[p]), ∀ z ∈ M x, z.2 = c * τ • z.1 := fun x => by
    obtain ⟨R₁, w₁, a, d, -⟩ := x.2.1.ex
    obtain ⟨U, hU⟩ := exists_openSubgroup_mem_map_res_prodMap w v d
    obtain ⟨N, n1, n2⟩ := exists_pow_mem_isTameElementPair ka p2 lp γ2 U
    obtain ⟨f, f1, f2⟩ := ph _ x.2.1.le
    obtain ⟨k1, -, k2, -⟩ := (lv p X p2 A).2.1 _ x.2.1.le
    obtain ⟨k1', -, k2', -⟩ := (lv p X' p2 A').2.1 _ x.2.1.le'
    obtain ⟨q, hq⟩ := exists_Eu_succ_of_C4 eu p2 (k2 c4)
    have eI : (R₁ ⊓ ((padicInertiaSubgroup p).prod (padicInertiaSubgroup p)).comap (X.res.prodMap X'.res)).map (X.res.prodMap X'.res) = R₁.map (X.res.prodMap X'.res) ⊓ (padicInertiaSubgroup p).prod (padicInertiaSubgroup p) :=
      Subgroup.ext fun g => ⟨by rintro ⟨g, m, rfl⟩; exact ⟨⟨g, m.1, rfl⟩, m.2⟩, by rintro ⟨⟨g, m, rfl⟩, o⟩; exact ⟨g, ⟨m, o⟩, rfl⟩⟩
    obtain ⟨τ, u, -, h⟩ := t1 p X p2 _ X' _ _ R₁ w₁ l f t t' _ _ _ _ q V (x.2.1.le.2 ▸ hV) V' (x.2.1.le'.2 ▸ hV') _ (hU _ (pow_mem γ1 N) n1) lp n2.1 n2.2.1 n2.2.2.1 n2.2.2.2 f1 f2 (k2 c4) (k2' c4') hq (sx x) (sx' x)
      (fun g m => by simpa only [CurveWithCusps.KeepsUniversalPoint, k1, k1'] using dc g (a m)) (R₁ ⊓ ((padicInertiaSubgroup p).prod (padicInertiaSubgroup p)).comap (X.res.prodMap X'.res)) (fun _ => .rfl) fun H => ⟨fun h => by
        have j := curveWithCusps_le_of_group_le l₃ x.2.1.le (x.2.2.trans inf_le_left)
        have := relIndex_map_inf_eq_zero _ hU _ (z₃ H fun σ m e e' a a' u u' => h σ m _ _ a a' (Av_indicator_of_Le l1 l2 p2 j (sx x) u) (Av_indicator_of_Le l1 l2 p2 j (sx x) u'))
        rw [← eI, Subgroup.map_map] at this
        exact this, fun h => by
        have j := curveWithCusps_le_of_group_le l₃' x.2.1.le' (J_le_of_matched_le w x.2.1.le' (fst_mem_group_iff_snd_mem_group x.2.1) m₄ (x.2.2.trans inf_le_right))
        have := relIndex_map_inf_eq_zero _ hU _ (z₃' H fun σ m e e' a a' u u' => h σ m _ _ a a' (Av_indicator_of_Le l1 l2 p2 j (sx' x) u) (Av_indicator_of_Le l1 l2 p2 j (sx' x) u'))
        rw [← eI, Subgroup.map_map] at this
        exact this⟩
    exact ⟨τ, u, fun z ⟨e, e', m, o, o'⟩ => h e e' _ _ (fun g j => m g (a j)) o o'⟩
  let S := fun x : Λ => ⋂ z ∈ M x, ⋂ z' ∈ M x, {τ : padicAbsGaloisGroup p | z.2 * τ • z'.1 = z'.2 * τ • z.1}
  have cS : ∀ x, IsClosed (S x) := fun x => isClosed_biInter fun z _ => isClosed_biInter fun z' _ => isClosed_eq (continuous_const.mul (continuous_padicAbsGalois_orbit _)) (continuous_const.mul (continuous_padicAbsGalois_orbit _))
  have mS : ∀ x τ, τ ∈ S x ↔ ∀ z ∈ M x, ∀ z' ∈ M x, z.2 * τ • z'.1 = z'.2 * τ • z.1 := fun x τ => by simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
  have : Nonempty Λ := ⟨(dp _ (Cw_Le_refl A).1 fun _ m _ => m).choose⟩
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S (fun x y => by
    obtain ⟨u, h⟩ := dp _ (op_inf₃ x.2.1.le.1 y.2.1.le.1) fun s m r => ⟨x.2.1.iv s m r, y.2.1.iv s m r⟩
    have k : ∀ y : Λ, u.1.1.J ≤ y.1.1.J → S u ⊆ S y := fun y h τ o => (mS _ _).2 fun z a z' a' => (mS _ _).1 o z (mo _ _ h a) z' (mo _ _ h a')
    exact ⟨u, k x (h.trans inf_le_left), k y (h.trans inf_le_right)⟩) (fun x => by
    obtain ⟨τ, u, h⟩ := T x
    exact ⟨τ, (mS _ _).2 fun z a z' a' => by rw [h z a, h z' a', mul_right_comm]⟩) (fun x => (cS x).isCompact) cS
  have lf : ∀ (x : Λ) e' a', x.1.2.HasValueAtPlace₅ t' V' e' a' → ∃ a, (a, a') ∈ M x := fun x e' a' h => by
    obtain ⟨R₁, w₁, -, -, u⟩ := x.2.1.ex
    obtain ⟨e, e1, e2⟩ := (sb p X p2 _ X' _ _ R₁ w₁).2.2.1 e' (let ⟨_, _, _, o, _⟩ := h; o.2.2.1)
    have e3 : MatchAlongGraph x.1.1 R e e' := fun g m o => e2 g (u g m (.inl o)) o
    obtain ⟨a, o⟩ := exists_classValue_of_vanishes_at_place l1 p2 (sx x) e1 fun s m q => by
      obtain ⟨s', j⟩ := w.1.su s (x.2.1.le.1.1 m)
      obtain ⟨k, -, d, d'⟩ := exists_mul_mem_relation_smul_eq w dc j q
      exact (e3 _ d m).trans (vanishes_at_place_of_classValue l1 p2 h _ ((fst_mem_group_iff_snd_mem_group x.2.1 _ d).1 m) d')
    exact ⟨a, e, e', e3, o, h⟩
  have key : ∀ g g', (g, g') ∈ R → g • V = V → g' • V' = V' → g t = t → g' t' = t' → X'.res g' = τ * X.res g * τ⁻¹ := fun g g' m g1 g2 g3 g4 =>
    inv_mul_eq_one.1 (h1 t' ρ' b' _ sh' fun B' k i e e' a a' u u' => by
      obtain ⟨B, R₂, k₂, w₂, -, -, u₂⟩ := exists_Pw_succ_of_Le_right lv sb p2 w k
      obtain ⟨x, h⟩ := dp _ k₂.1 ((stabilizer_le_iff_of_matched w dc (mem_J_iff_of_Pw w₂ u₂)).2 i)
      have j := curveWithCusps_le_of_group_le k x.2.1.le' (J_le_of_matched_le w x.2.1.le' (fst_mem_group_iff_snd_mem_group x.2.1) (mem_J_iff_of_Pw w₂ u₂) h)
      obtain ⟨y, o⟩ := lf x _ _ (Av_indicator_of_Le l1 l2 p2 j (sx' x) u)
      obtain ⟨y', o'⟩ := lf x _ _ (Av_indicator_of_Le l1 l2 p2 j (sx' x) u')
      have q := (mS x τ).1 (Set.mem_iInter.1 hτ x)
      obtain ⟨μ, d, f⟩ := T x
      exact inv_mul_conj_smul_mul_eq_mul_smul ((X'.χ g').isUnit.map (zC p)).ne_zero ((X.χ g).isUnit.map (zC p)).ne_zero (q _ o _ o') (q _ (smul_mem_matchedClassValues l2 p2 w x.2.1 m g1 g2 g3 g4 o) _ (smul_mem_matchedClassValues l2 p2 w x.2.1 m g1 g2 g3 g4 o'))
        fun z => (f _ o).trans (by rw [z, padicAbsGalois_smul_def, map_zero, mul_zero]))
  have f' : ∀ k ∈ A'.J, k t' = t' := fun k m => mem_Fx_iff_forall_apply_eq.1 (sh'.2.1 m) _ rfl
  refine ⟨τ, nearOne_mono (nearOne_inter (nearOne_inter nv (w.1.ct t' fun k m => f' k (tameElement_k (Cw_Le_refl A') m))) (R' := (· ∈ X.PointwiseFixingSubgroup {t})) ⟨_, Set.finite_singleton t, fun _ => id⟩) ?_⟩
  rintro s ⟨⟨⟨u, u1, u2⟩, s1⟩, s2⟩ s' m
  obtain ⟨u', u3⟩ := w.1.su u u1
  obtain ⟨k, k1, k2, k3⟩ := exists_mul_mem_relation_smul_eq w dc (s := u * s) (s' := u' * s') (mul_mem u3 m) u2
  have j := mul_mem (tameElement_k (Cw_Le_refl A') k1) ((mem_geometric_iff_of_mem_graph w u3).1 u1)
  have := key _ _ k2 u2 k3 (mem_Fx_iff_forall_apply_eq.1 (mul_mem (sh.2.1 u1) s2) t rfl) (by rw [← mul_assoc, AlgEquiv.mul_apply, s1 s' m, f' _ j])
  rwa [← mul_assoc k, map_mul, map_mul X.res, res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 u1), res_eq_one_iff_fixes_Cs.2 ((go_geo A').1 j), one_mul, one_mul] at this
omit hp in
theorem tameElements_main (lv : LevelsRanksParameters) (eu : EulerRankExistsUnique) (sb : TransportAlongGraphCoverings) (cu : CuspsPreserved₂) (go : PointValuesInfiniteOrbits) (tm : TM) (ph : InertiaFixedTameClassExists) (t1 : T1) (h1 : H1) : TA := by
  have ka := kummerExponentsExist_holds
  rintro p _ X p2 A X' A' n R w ⟨V, hV⟩
  obtain ⟨V', hV', dc⟩ := (cu p X p2 A X' A' n R w).1 V hV
  obtain ⟨l, _, lp, γ, γ1, γ2⟩ := tm p p2 n _ w.2.2.1 (by rintro _ ⟨g, m, rfl⟩; exact res_fst_eq_one_iff_res_snd_eq_one w m) (by rw [Subgroup.map_map]; exact w.1.sn)
    (by have := w.2.1.sn; rw [Subgroup.map_map] at this ⊢; exact this) (let ⟨g, m, o⟩ := w.2.2.2; ⟨_, ⟨g, m, rfl⟩, o⟩)
  obtain ⟨B₁, a₁, c4⟩ := (lv p X p2 A).2.2.2.2 w.1.hy ⟨V, hV⟩
  obtain ⟨B₂, a₂, p₂⟩ := ph p X p2 B₁ l V (a₁.2 ▸ hV) lp c4
  obtain ⟨B₃, a₃, p₃⟩ := go p X p2 A w.1.hy V hV
  obtain ⟨C₁, b₁, q₁⟩ := go p X' p2 A' w.2.1.hy V' hV'
  obtain ⟨C₂, b₂, q₂⟩ := h1 p X' p2 A' w.2.1.hy V' hV'
  obtain ⟨C₃, b₃, e₃⟩ := (lv p X' p2 A').1 _ (op_inf₃ b₁.1 b₂.1)
  obtain ⟨B₄, R₄, a₄, w₄, -, -, u₄⟩ := exists_Pw_succ_of_Le_right lv sb p2 w b₃
  obtain ⟨B, a, e⟩ := (lv p X p2 A).1 _ (op_inf₃ (op_inf₃ (curveWithCusps_le_trans a₁ a₂).1 a₃.1) a₄.1)
  obtain ⟨B', R₁, a', w₁, le, nr, u⟩ := exists_Pw_succ_of_Le_left lv sb p2 w a
  have j := (J_le_of_matched_le w a' (mem_J_iff_of_Pw w₁ u) (mem_J_iff_of_Pw w₄ u₄) (e.le.trans inf_le_right)).trans e₃.le
  have j₂ := curveWithCusps_le_of_group_le (curveWithCusps_le_trans a₁ a₂) a (e.le.trans (inf_le_left.trans inf_le_left))
  have c := ((lv p X p2 B₁).2.1 _ (curveWithCusps_le_trans a₂ j₂)).2.2.1 c4
  obtain ⟨U, hU⟩ := exists_openSubgroup_mem_map_res_prodMap w (A.st V hV).1 nr
  obtain ⟨N, n1, n2⟩ := exists_pow_mem_isTameElementPair ka p2 lp γ2 U
  obtain ⟨τ, h⟩ := exists_near_res_eq_conj_res lv eu sheetWeierstrassFactorization_holds ka wildInertiaAndTameGroup_holds l1_holds l2_holds sb t1 p2 w₁ (a.2 ▸ hV) (a'.2 ▸ hV') (fun g m => by simpa only [CurveWithCusps.KeepsUniversalPoint, ((lv p X p2 A).2.1 _ a).1, ((lv p X' p2 A').2.1 _ a').1] using dc g (le m)) lp
    (hU _ (pow_mem γ1 N) n1) n2 c ((cu p X p2 B X' B' _ R₁ w₁).2 c) (fun D d => p₂ D (curveWithCusps_le_trans j₂ d)) (fun t ρ b n D => p₃ B t ρ b n D (curveWithCusps_le_of_group_le a₃ a (e.le.trans (inf_le_left.trans inf_le_right))))
    (fun t ρ b n D => q₁ B' t ρ b n D (curveWithCusps_le_of_group_le b₁ a' (j.trans inf_le_left))) fun t ρ b σ => q₂ B' t ρ b σ (curveWithCusps_le_of_group_le b₂ a' (j.trans inf_le_right))
  exact ⟨τ, nearOne_mono (nearOne_inter nr h) fun s o s' m => o.2 s' (o.1 s' m)⟩
omit hp in
theorem auxiliary_claim_of_inputs (h : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (_ : L1) (_ : L2) (sb : TransportAlongGraphCoverings) (_ : ClassBasesAndAction) (_ : GoodClassesGenericAtCusp) : CuspsPreserved₂ → PointValuesInfiniteOrbits → TM → InertiaFixedTameClassExists → T1 → H1 → TA := tameElements_main h.1 h.2.1 sb
end ProPGrothendieck.CurvesOverTowers
