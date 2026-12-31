import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.MatchingValues.Transport

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} (W : CurveWithCusps X → CurveWithCusps X' → ℕ → Subgroup (X.Au × X'.Au) → Prop) {A D E : CurveWithCusps X} {A' D' E' : CurveWithCusps X'} {R S : Subgroup (X.Au × X'.Au)}
def frameProperties : Prop := ∀ A A' n R, W A A' n R → A.IsHalfIsomorphismGraph A' n R ∧ A'.IsHalfIsomorphismGraph A n (R.map MulEquiv.prodComm.toMonoidHom) ∧ IsClosed (R.map (X.res.prodMap X'.res) : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) ∧ (∃ g ∈ R, X.res g.1 ≠ 1) ∧
  (∀ r c, A.RankCuspCondition r c → A'.RankCuspCondition r c) ∧ (∀ e, A.IsPadicClass p e → ∃ e', A'.IsPadicClass p e' ∧ MatchAlongGraph A R e e') ∧ (∀ e', A'.IsPadicClass p e' → ∃ e, A.IsPadicClass p e ∧ MatchAlongGraph A R e e') ∧
  (∀ A₁, A.IsCoveringWithSameCusps A₁ → ∃ A₁' R₁, A'.IsCoveringWithSameCusps A₁' ∧ W A₁ A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧ ∀ A₁', A'.IsCoveringWithSameCusps A₁' → A.IsCoveringGroup ((R ⊓ A₁'.J.comap (MonoidHom.snd X.Au X'.Au)).map (MonoidHom.fst _ _))
variable (A A' n R) in
def tpL (t : X.Ω) (D : CurveWithCusps X) (D' : CurveWithCusps X') (S : Subgroup (X.Au × X'.Au)) : Prop := A.IsCoveringWithSameCusps D ∧ A'.IsCoveringWithSameCusps D' ∧ W D D' (n + 1) S ∧ S ≤ R ∧ (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ S) ∧
  (∀ g ∈ R, g.1 ∈ D.J ↔ g.2 ∈ D'.J) ∧ ∀ g ∈ R, g.1 t = t → D.NormalisesGroupAndCusps g.1 ∧ D'.NormalisesGroupAndCusps g.2
def commonDeepLevel : Prop := ∀ A A' n R e e' k (d : Fin k → _) (d' : Fin k → _), W A A' n R → IsZeroFamilyOffCusps A e d → IsZeroFamilyOffCusps A' e' d' → ∃ A₁ A₁', A.IsCoveringWithSameCusps A₁ ∧ A'.IsCoveringWithSameCusps A₁' ∧ ∀ t D D' S f f' m c (y : Fin m → _) (y' : Fin m → _), tpL n W A A' R t D D' S → A₁.IsCoveringWithSameCusps D → A₁'.IsCoveringWithSameCusps D' →
  D.RankCuspCondition m c → IsZeroFamilyOffCusps D f y → IsZeroFamilyOffCusps D' f' y' → MatchAlongGraph D S f f' → f.Surjective → m ≠ 0 → (∀ i, (∃ j, LiesOverPoint₃ A (d j) (y i)) ∧ ∃ j, LiesOverPoint₃ A' (d' j) (y' i)) →
  ∃ (i j : _) (τ : padicAbsGaloisGroup p) (u : ℂ_[p]), u ≠ 0 ∧ ∀ b b' a a', MatchAlongGraph D S b b' → HasValueAtPoint₂ D b (y i) a → HasValueAtPoint₂ D' b' (y' j) a' → a' = u * τ • a
variable {W} (p2 : p ≠ 2)
theorem mem_J_iff_mem_J_of_Hf (a : A.IsHalfIsomorphismGraph A' n R) (b : A'.IsHalfIsomorphismGraph A n (R.map MulEquiv.prodComm.toMonoidHom)) {s s'} (m : (s, s') ∈ R) : s ∈ A.J ↔ s' ∈ A'.J :=
  ⟨fun o => ((a.nm _ m).2 (res_eq_one_of_mem_J o)).2, fun o => ((b.nm _ (mem_map_prodComm_iff.2 m)).2 (res_eq_one_of_mem_J o)).2⟩
theorem mul_inv_pair_mem_of_pair_mem {G H : Type} [Group G] [Group H] {R : Subgroup (G × H)} {a b : G} {c d : H} (h : (a, c) ∈ R) : ((a, d) ∈ R → (1, d * c⁻¹) ∈ R) ∧ ((b, c) ∈ R → (b * a⁻¹, 1) ∈ R) :=
  ⟨fun k => by simpa using mul_mem k (inv_mem h), fun k => by simpa using mul_mem k (inv_mem h)⟩
include p2
theorem curveWithCusps_le_of_subgroup_le (a : A.IsCoveringWithSameCusps D) (b : A.IsCoveringWithSameCusps E) (l : E.J ≤ D.J) : D.IsCoveringWithSameCusps E := ⟨(((levelsRanksParameters_holds p X p2 A).2.1 D a).2.2.2.2 _).2 ⟨b.1, l⟩, b.2.trans a.2.symm⟩
theorem exists_curveWithCusps_upperBound_of_finite {I : Type} [Finite I] (F : I → CurveWithCusps X) (l : ∀ i, A.IsCoveringWithSameCusps (F i)) : ∃ D, A.IsCoveringWithSameCusps D ∧ ∀ i, (F i).IsCoveringWithSameCusps D := by
  have : ∀ T : Set I, T.Finite → ∃ H, A.IsCoveringGroup H ∧ ∀ i ∈ T, H ≤ (F i).J := fun T f => f.induction_on T ⟨_, open_geometric_group_self A, by simp⟩ fun {i _} _ _ ⟨H, a, b⟩ =>
    ⟨_, open_inf_of_open (l i).1 a, fun j m => m.elim (fun e => e ▸ inf_le_left) fun m => inf_le_right.trans (b j m)⟩
  obtain ⟨H, a, b⟩ := this _ Set.finite_univ
  exact ((levelsRanksParameters_holds p X p2 A).1 H a).imp fun D c => ⟨c.1, fun i => curveWithCusps_le_of_subgroup_le p2 (l i) c.1 (c.2.le.trans (b i trivial))⟩
variable (H : frameProperties W) (w : W A A' n R)
include H w
theorem exists_tpL_Le {t} (ht : Transcendental (Qb p) t) (l : A.IsCoveringWithSameCusps E) (l' : A'.IsCoveringWithSameCusps E') : ∃ D D' S, tpL n W A A' R t D D' S ∧ E.IsCoveringWithSameCusps D ∧ E'.IsCoveringWithSameCusps D' := by
  obtain ⟨a, b, -, -, -, -, -, c, d⟩ := H _ _ _ _ w
  obtain ⟨F, f, j⟩ := (levelsRanksParameters_holds p X p2 A).1 _ (open_inf_of_open l.1 (d E' l'))
  obtain ⟨D, g, s⟩ := exists_le_normalized_by_fixing_transcendental p2 ht f
  have m := hz_le p2 f g
  obtain ⟨D', S, m', u, v, x⟩ := c D m
  obtain ⟨a', b', -⟩ := H _ _ _ _ u
  have k : ∀ {G : CurveWithCusps X'} {s s' s''}, A'.IsCoveringWithSameCusps G → (s, s') ∈ R → (s, s'') ∈ R → s' ∈ G.J → s'' ∈ G.J := fun o y z q =>
    (mul_mem_cancel_right (inv_mem q)).1 (Subgroup.mem_sInf.1 ((b.k _).1 (mem_map_prodComm_iff.2 ((mul_inv_pair_mem_of_pair_mem (b := 1) y).1 z))) _ o.1)
  have i : ∀ g ∈ R, g.1 ∈ D.J ↔ g.2 ∈ D'.J := fun g o => ⟨fun q => (a'.su _ q).elim fun _ r => k m' (v r) o ((mem_J_iff_mem_J_of_Hf a' b' r).1 q), fun q => (b'.su _ q).elim fun _ r =>
    (mul_mem_cancel_right (inv_mem ((mem_J_iff_mem_J_of_Hf a' b' (mem_map_prodComm_iff.1 r)).2 q))).1 (Subgroup.mem_sInf.1 ((a.k _).1 ((mul_inv_pair_mem_of_pair_mem (d := 1) (v (mem_map_prodComm_iff.1 r))).2 o)) _ m.1)⟩
  refine ⟨D, D', S, ⟨m, m', u, v, x, i, fun g o q => ⟨s _ (a.nm g o).1 q, fun s' => ?_, fun V => m'.2 ▸ (b.nm _ (mem_map_prodComm_iff.2 o)).1.2 V⟩⟩, curveWithCusps_le_of_subgroup_le p2 l m (g.1.1.trans (j.le.trans inf_le_left)), curveWithCusps_le_of_subgroup_le p2 l' m' fun s' q => ?_⟩
  · have : s' ∈ A'.J → (g.2 * s' * g.2⁻¹ ∈ D'.J ↔ s' ∈ D'.J) := fun r => (b.su _ r).elim fun y z => (i _ ((prod_subgroup_pow_mem_and_conj_mem (mem_map_prodComm_iff.1 z)).2 o)).symm.trans (((s _ (a.nm g o).1 q).1 y).trans (i _ (mem_map_prodComm_iff.1 z)))
    exact ⟨fun r => (this (((b.nm _ (mem_map_prodComm_iff.2 o)).1.1 s').1 (m'.1.1 r))).1 r, fun r => (this (m'.1.1 r)).2 r⟩
  obtain ⟨y, z⟩ := b.su _ (m'.1.1 q)
  obtain ⟨⟨_, s''⟩, ⟨r, e⟩, rfl⟩ := (j.le (g.1.1 ((i _ (mem_map_prodComm_iff.1 z)).2 q))).2
  exact k l' r (mem_map_prodComm_iff.1 z) e
theorem Mt_of_tpL {t} (L : tpL n W A A' R t D D' S) {b : X.Au → ℤ_[p]} {b'} (h : D'.IsPadicClass p b') (m : MatchAlongGraph D S b b') : MatchAlongGraph D R b b' := fun g o q => by
  obtain ⟨s, r⟩ := (H _ _ _ _ L.2.2.1).1.su _ q
  have k := ((levelsRanksParameters_holds p X' p2 A').2.1 _ L.2.1).1.ge (((H _ _ _ _ w).2.1.k _).1 (mem_map_prodComm_iff.2 ((mul_inv_pair_mem_of_pair_mem (b := 1) (L.2.2.2.1 r)).1 o)))
  have := h.1 _ (Subgroup.mem_sInf.1 k _ (open_geometric_group_self D')) s ((L.2.2.2.2.2.1 _ (L.2.2.2.1 r)).1 q)
  rw [inv_mul_cancel_right, Hz_apply_eq_zero_of_mem_K h k, zero_add] at this
  exact (m _ r q).trans this.symm
omit p2 in
theorem eq_of_Mt_of_eq_off_J {b : X.Au → ℤ_[p]} {x y} (a : ∀ s ∉ A'.J, x s = y s) (u : MatchAlongGraph A R b x) (v : MatchAlongGraph A R b y) : x = y := funext fun s => (em (s ∈ A'.J)).elim (fun m =>
  ((H _ _ _ _ w).2.1.su s m).elim fun _ r => have q := (mem_J_iff_mem_J_of_Hf (H _ _ _ _ w).1 (H _ _ _ _ w).2.1 (mem_map_prodComm_iff.1 r)).2 m; (u _ (mem_map_prodComm_iff.1 r) q).symm.trans (v _ (mem_map_prodComm_iff.1 r) q)) (a s)
theorem exists_Zf_Zf_Mt (bv : SmallTowerSecondLemma) (gv : GoodClassesGenericAtPoint₂) {r c} (ev : A.RankCuspCondition r c) (c4 : A.C = ∅ ∨ A.C4) (c4' : A'.C = ∅ ∨ A'.C4) : ∃ (e e' : _) (d : Fin r → _) (d' : Fin r → _), IsZeroFamilyOffCusps A e d ∧ IsZeroFamilyOffCusps A' e' d' ∧ MatchAlongGraph A R e e' := by
  obtain ⟨a, b, -, -, f, g, h, -⟩ := H _ _ _ _ w
  obtain ⟨k, e, -, s⟩ := (bv p X p2 A).1
  obtain ⟨k', E, -, s'⟩ := (bv p X' p2 A').1
  choose e' i j using fun i => g (e i) ((s _).2 (Submodule.subset_span ⟨i, rfl⟩))
  have m : ∀ x : Fin k → ℤ_[p], MatchAlongGraph A R (∑ i, x i • e i) (∑ i, x i • e' i) := fun x g o q => by simp [fun i => j i g o q]
  obtain ⟨F, f0, f1⟩ := gv p X p2 A r c k e a.hy c4 ev s
  obtain ⟨G, g0, g1⟩ := gv p X' p2 A' r c k e' b.hy c4' (f r c ev) fun x => ⟨fun o => by
    obtain ⟨y, u, v⟩ := h x o
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((s y).1 u)
    exact (Submodule.mem_span_range_iff_exists_fun _).2 ⟨z, eq_of_Mt_of_eq_off_J H w (fun s q => by simp [o.2.1 s q, fun l => (i l).2.1 s q]) (m z) v⟩,
    fun o => (s' x).2 (Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact (s' _).1 (i l)) o)⟩
  obtain ⟨x, o⟩ : ∃ x : Fin k → ℤ_[p], MvPolynomial.eval (zC p ∘ x) (F * G) ≠ 0 := by_contra fun o => mul_ne_zero f0 g0 (MvPolynomial.funext_set (fun _ => Set.range (zC p))
    (fun _ => Set.infinite_range_of_injective ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective)) fun y q => by
      choose x e using fun l => q l trivial
      exact (funext e : zC p ∘ x = y) ▸ (not_not.1 (not_exists.1 o x)).trans (map_zero _).symm)
  rw [map_mul] at o
  exact (f1 x (left_ne_zero_of_mul o)).elim fun d u => (g1 x (right_ne_zero_of_mul o)).elim fun d' v => ⟨_, _, d, d', u, v, m x⟩
variable (ly : ValuesAtPointsOverPoint₂) (lf : LF)
include ly lf
theorem matchesValuesAfterMove_descend {t T e e' d d' f f' c c' g g' y y' τ} (jt : ∀ s ∈ A.J, s t = t) (z₀ : IsSimpleZeroOffCusps A e d) (z₀' : IsSimpleZeroOffCusps A' e' d') (L : tpL n W A A' R t D D' S) (M : tpL n W A A' R t E E' T) (l : D.IsCoveringWithSameCusps E) (l' : D'.IsCoveringWithSameCusps E')
    (z : IsSimpleZeroOffCusps D f c ∧ LiesOverPoint₃ A d c) (z' : IsSimpleZeroOffCusps D' f' c' ∧ LiesOverPoint₃ A' d' c') (x : IsSimpleZeroOffCusps E g y ∧ LiesOverPoint₃ A d y) (x' : IsSimpleZeroOffCusps E' g' y' ∧ LiesOverPoint₃ A' d' y') (h : ∃ δ ∈ A.J, matchesValuesAfterMove E E' R y y' δ τ) : ∃ δ ∈ A.J, matchesValuesAfterMove D D' R c c' δ τ := by
  obtain ⟨a, b, -⟩ := H _ _ _ _ w
  obtain ⟨δ, m, u, u0, h⟩ := h
  have n1 : ∀ s ∈ A.J, E.NormalisesGroupAndCusps s := fun s o => (a.su s o).elim fun _ r => (M.2.2.2.2.2.2 _ r (jt s o)).1
  obtain ⟨γ, g1, g2⟩ := exists_hasValueAtPoint_indicator_conj p2 ly lf z₀ L.1 z.1 z.2 l x.1 x.2 n1
  obtain ⟨γ', g3, g4⟩ := exists_hasValueAtPoint_indicator_conj p2 ly lf z₀' L.2.1 z'.1 z'.2 l' x'.1 x'.2 fun s o => (b.su s o).elim fun _ r => (M.2.2.2.2.2.2 _ (mem_map_prodComm_iff.1 r) (jt _ ((mem_J_iff_mem_J_of_Hf a b (mem_map_prodComm_iff.1 r)).2 o))).2
  obtain ⟨ε, r⟩ := b.su _ g3
  rw [mem_map_prodComm_iff] at r
  have j := (mem_J_iff_mem_J_of_Hf a b r).2 g3
  have n2 : D.NormalisesGroupAndCusps ε := (L.2.2.2.2.2.2 _ r (jt _ j)).1
  refine ⟨_, mul_mem (mul_mem (inv_mem g1) m) j, u, u0, fun β β' v v' i k o o' => h _ _ _ _ (hom_indicator_of_le (hom_conjAction_normalizer i n2) l) (fun s q q' => ?_) ?_ (g4 _ _ o')⟩
  · rw [Set.indicator_of_mem (show s.1 ∈ (E.J : Set X.Au) from q'), Set.indicator_of_mem (show s.2 ∈ (E'.J : Set X'.Au) from (M.2.2.2.2.2.1 s q).1 q')]
    exact Mt_cj₂ r n2 k s q (l.1.1 q')
  have := g2 _ _ o
  rwa [← cj_mul₂, mul_assoc, mul_inv_cancel_left, cj_mul₂, ← cj_indicator (n1 δ m)] at this
end ProPGrothendieck.CurvesOverTowers
