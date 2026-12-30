import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A D E : CurveWithCusps X} {A' D' E' : CurveWithCusps X'} {R S T : Subgroup (X.Au × X'.Au)} (p2 : p ≠ 2)
def tuG (A : CurveWithCusps X) (R : Subgroup (X.Au × X'.Au)) : Subgroup (X'.Au × X.Au) := (R ⊓ A.J.comap (MonoidHom.fst _ _)).comap MulEquiv.prodComm.toMonoidHom
theorem Mt_tuG_iff_Mt (l : IsPulledBackLevel A A' R D D') {b : X.Au → ℤ_[p]} {b'} : MatchAlongGraph D' (tuG A R) b' b ↔ MatchAlongGraph D R b b' :=
  ⟨fun h g u j => (h (g.2, g.1) ⟨u, l.1.1.1 j⟩ ((l.2.2 g u (l.1.1.1 j)).1 j)).symm, fun h g u j => (h _ u.1 ((l.2.2 _ u.1 u.2).2 j)).symm⟩
variable (n A A' R) in
def inverseGraphLevel (t : X'.Ω) (D : CurveWithCusps X) (D' : CurveWithCusps X') (S : Subgroup (X.Au × X'.Au)) : Prop := IsPulledBackLevel A A' R D D' ∧ D.Hh D' (n + 1) S ∧ S ≤ R ∧ (∀ g ∈ R, g.1 ∈ D.J → g ∈ S) ∧ (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ S) ∧
  (∀ g ∈ R, g.2 t = t → D.NormalisesGroupAndCusps g.1 ∧ D'.NormalisesGroupAndCusps g.2) ∧ (∀ s ∈ A.J, D.NormalisesGroupAndCusps s) ∧ ∀ s ∈ A'.J, D'.NormalisesGroupAndCusps s
variable (n A A' R) in
structure tuI (t : X'.Ω) (d : SheetWithZero 2 X) (d' : SheetWithZero 2 X') where
  (D : CurveWithCusps X) (D' : CurveWithCusps X') (S : Subgroup (X.Au × X'.Au)) (f : X.Au → ℤ_[p]) (f' : X'.Au → ℤ_[p]) (c : SheetWithZero 2 X) (c' : SheetWithZero 2 X')
  L : inverseGraphLevel n A A' R t D D' S
  z : IsSimpleZeroOffCusps D f c ∧ LiesOverPoint₃ A d c
  z' : IsSimpleZeroOffCusps D' f' c' ∧ LiesOverPoint₃ A' d' c'
include p2
theorem matchesValuesAfterMove_mul₂ {f f' c c'} (z : IsSimpleZeroOffCusps D f c) (z' : IsSimpleZeroOffCusps D' f' c') {δ τ h σ h' σ' k} (x : matchesValuesAfterMove D D' R c c' δ τ) (y : (h, σ) ∈ hzG p2 z) (y' : (h', σ') ∈ hzG p2 z') (m : ∀ b b', MatchAlongGraph D R b b' → MatchAlongGraph D R (cj ℤ_[p] k⁻¹ b) (cj ℤ_[p] h'⁻¹ b')) (n : D.NormalisesGroupAndCusps k) : matchesValuesAfterMove D D' R c c' (h * δ * k⁻¹) (σ' * τ * σ⁻¹) := by
  obtain ⟨u, u0, x⟩ := x
  obtain ⟨-, v, v0, y⟩ := inv_mem y
  obtain ⟨-, w, w0, y'⟩ := inv_mem y'
  refine ⟨σ' • (w⁻¹ * (u * τ • v)), galois_smul_ne_zero (mul_ne_zero (inv_ne_zero w0) (mul_ne_zero u0 (galois_smul_ne_zero v0))), fun b b' a a' i j r s => ?_⟩
  have q := y _ _ r
  rw [← cj_mul₂, show (h, σ)⁻¹.1 * (h * δ * k⁻¹) = δ * k⁻¹ by simp [mul_assoc], cj_mul₂] at q
  have := congrArg (σ' • ·) ((eq_inv_mul_iff_mul_eq₀ w0).2 (x _ _ _ _ (hom_conjAction_normalizer i (normalizes_inv n)) (m _ _ j) q (y' _ _ s)))
  simpa only [Prod.snd_inv, padicComplex_galois_smul_mul₂, ← padicGalois_mul_smul, mul_inv_cancel, galois_one_smul, mul_assoc] using this
theorem eq_one_of_commute_of_Cm_of_Sn {B B' N : Subgroup (padicAbsGaloisGroup p)} (s : Birational₂.IsSubnormalUpToFiniteIndex (n + 1) B) (s' : Birational₂.IsSubnormalUpToFiniteIndex n B') (o : B' ≠ ⊥) (i : B.relIndex B' ≠ 0) (cm : ContainsCommutatorsInKernel N B) {c} (h : ∀ g ∈ N, c * g = g * c) : c = 1 := by
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  obtain ⟨K, ⟨k1, k2, k3⟩, cm⟩ := cm
  have sm := smallGroupProperties_holds p p2
  have : (B.subgroupOf B').FiniteIndex := ⟨i⟩
  obtain ⟨O, u, e⟩ := isOpen_induced_iff.1 ((B.subgroupOf B').isOpen_of_isClosed_of_finiteIndex (s.1.preimage continuous_subtype_val))
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u (e.ge (one_mem (B.subgroupOf B')))
  have n0 := subnormal_inf_normal_ne_bot k1 k2 (fun e => not_small_bot (by simpa [e] using k3 ⊤ sm.2.2.1 isClosed_univ)) _ B s fun q => subnormal_inf_normal_ne_bot V.2 V.1.isClosed (fun e => not_small_bot (e ▸ sm.1 ⊤ _ sm.2.2.1 (relIndex_ne_zero_of_isOpen_galois V.1.isOpen _))) _ B' s' o
    (eq_bot_iff.2 fun x m => q.le ((Set.ext_iff.1 e ⟨x, m.1⟩).1 (v m.2)))
  have sc := Sn_succ_inf_of_normal_closed s k1 k2
  have cc a (u : a ∈ B ⊓ K) b (v : b ∈ B ⊓ K) : a * b * a⁻¹ * b⁻¹ ∈ B ⊓ K ⊓ Subgroup.centralizer {c} := have m := mul_mem (mul_mem (mul_mem u v) (inv_mem u)) (inv_mem v); ⟨m, by rintro _ rfl; exact h _ (cm a u.1 b v.1 m.2)⟩
  refine eq_one_of_commutator_eq_one_of_Sn (n := n + 1 + 1 + 1) (B := B ⊓ K ⊓ Subgroup.centralizer {c}) ⟨sc.1.inter (Set.isClosed_centralizer _), _, inf_le_left, .inr ⟨fun x m g => ?_⟩, sc⟩
    (fun q => n0 (eq_bot_iff.2 fun a u => eq_one_of_commutator_eq_one_of_Sn sc n0 fun b v => q.le (cc a u b v))) fun g m => by rw [m.2 c rfl]; group
  simpa [Subgroup.mem_subgroupOf] using (Subgroup.mem_inf.1 (mul_mem (cc _ g.2 _ x.2) m)).2
variable (sh : GraphClassPullbackUnique) (w : A.Hh A' n R)
include w
omit p2 in
theorem snd_mem_geometric_of_fst_mem {g} (u : g ∈ R) (j : g.1 ∈ A.J) : g.2 ∈ A'.J := ((w.nm g u).2.2.1 (res_eq_one_of_mem_J j)).2
theorem level_le_of_target_le (L : IsPulledBackLevel A A' R D D') (M : IsPulledBackLevel A A' R E E') (l : D'.IsCoveringWithSameCusps E') : D.IsCoveringWithSameCusps E := curveWithCusps_le_of_subgroup_le p2 L.1 M.1 fun s j => (w.su.1 s (M.1.1.1 j)).elim fun _ r => (L.2.2 _ r (M.1.1.1 j)).2 (l.1.1 ((M.2.2 _ r (M.1.1.1 j)).1 j))
theorem matchesValuesAfterMove_descend₂ {t e e' d d' f f' c c' g g' y y' τ} (z₀ : IsSimpleZeroOffCusps A e d) (z₀' : IsSimpleZeroOffCusps A' e' d') (L : inverseGraphLevel n A A' R t D D' S) (M : inverseGraphLevel n A A' R t E E' T) (l' : D'.IsCoveringWithSameCusps E')
    (z : IsSimpleZeroOffCusps D f c ∧ LiesOverPoint₃ A d c) (z' : IsSimpleZeroOffCusps D' f' c' ∧ LiesOverPoint₃ A' d' c') (x : IsSimpleZeroOffCusps E g y ∧ LiesOverPoint₃ A d y) (x' : IsSimpleZeroOffCusps E' g' y' ∧ LiesOverPoint₃ A' d' y') (h : ∃ δ ∈ A'.J, matchesValuesAfterMove E' E (tuG A R) y' y δ τ) : ∃ δ ∈ A'.J, matchesValuesAfterMove D' D (tuG A R) c' c δ τ := by
  obtain ⟨δ, m, u, u0, h⟩ := h
  obtain ⟨γ, g1, g2⟩ := exists_hasValueAtPoint_indicator_conj p2 valuesAtPointsOverPoint_holds localExpansionLemma_holds z₀' L.1.2.1 z'.1 z'.2 l' x'.1 x'.2 M.2.2.2.2.2.2.2
  obtain ⟨γ', g3, g4⟩ := exists_hasValueAtPoint_indicator_conj p2 valuesAtPointsOverPoint_holds localExpansionLemma_holds z₀ L.1.1 z.1 z.2 (level_le_of_target_le p2 w L.1 M.1 l') x.1 x.2 M.2.2.2.2.2.2.1
  obtain ⟨ε, r⟩ := w.su.1 _ g3
  have j : ε ∈ A'.J := snd_mem_geometric_of_fst_mem w r g3
  have n2 := L.2.2.2.2.2.2.2 ε j
  refine ⟨_, mul_mem (mul_mem (inv_mem g1) m) j, u, u0, fun β β' v v' i k o o' => h _ _ _ _ (hom_indicator_of_le (hom_conjAction_normalizer i n2) l') (fun s q q' => ?_) ?_ (g4 _ _ o')⟩
  · rw [Set.indicator_of_mem (show s.1 ∈ (E'.J : Set X'.Au) from q'), Set.indicator_of_mem (show s.2 ∈ (E.J : Set X.Au) from (M.1.2.2 _ q.1 q.2).2 q')]
    exact Mt_cj₂ (show (ε, γ') ∈ tuG A R from ⟨r, g3⟩) n2 k s q (l'.1.1 q')
  have := g2 _ _ o
  rwa [← cj_mul₂, mul_assoc, mul_inv_cancel_left, cj_mul₂, ← cj_indicator (M.2.2.2.2.2.2.2 δ m)] at this
include sh
theorem exists_subgraph_at_level (lv : IsPulledBackLevel A A' R D D') : ∃ S, D.Hh D' (n + 1) S ∧ S ≤ R ∧ (∀ g ∈ R, g.1 ∈ D.J → g ∈ S) ∧ HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ S := by
  obtain ⟨E, S, L, h⟩ := (sh p X p2 A X' A' n R w).2 D' lv.2.1
  have a := level_le_of_target_le p2 w L lv (curveWithCusps_le_self _)
  have b := le_antisymm a.1.1 (level_le_of_target_le p2 w lv L (curveWithCusps_le_self _)).1.1
  cases E; cases D; cases b; cases a.2
  exact ⟨S, h⟩
variable {t : X'.Ω} (ht : Transcendental (Qb p) t) (jt : ∀ s ∈ A'.J, s t = t)
omit w in
theorem exists_Hz_Mt_of_inverseGraphLevel (L : inverseGraphLevel n A A' R t D D' S) (b') (h : D'.IsPadicClass p b') : ∃ b, D.IsPadicClass p b ∧ MatchAlongGraph D' (tuG A R) b' b := ((sh p X p2 D X' D' _ S L.2.1).1 _ _ b' h (t3_k h)).exists.imp fun _ q => ⟨q.1, (Mt_tuG_iff_Mt L.1).2 fun g u j => q.2 g (L.2.2.2.1 g u j) j⟩
include ht jt
theorem exists_inverseGraphLevel_Le (l' : A'.IsCoveringWithSameCusps E') : ∃ D D' S, inverseGraphLevel n A A' R t D D' S ∧ E'.IsCoveringWithSameCusps D' := by
  obtain ⟨D', g, s⟩ := exists_le_normalized_by_fixing_transcendental p2 ht l'
  obtain ⟨D, S, L, u, v, x, y⟩ := (sh p X p2 A X' A' n R w).2 D' (hz_le p2 l' g)
  have k g (o : g ∈ R) (q : g.2 t = t) : D.NormalisesGroupAndCusps g.1 ∧ D'.NormalisesGroupAndCusps g.2 := by
    have a := s _ (w.nm g o).2.1 q
    have b := (w.nm g o).1
    have c s (j : s ∈ A.J) : g.1 * s * g.1⁻¹ ∈ D.J ↔ s ∈ D.J := (w.su.1 s j).elim fun s' r => (L.2.2 _ (mul_mem (mul_mem o r) (inv_mem o)) ((b.1 s).2 j)).trans ((a.1 s').trans (L.2.2 _ r j).symm)
    exact ⟨⟨fun s => ⟨fun r => (c s ((b.1 s).1 (L.1.1.1 r))).1 r, fun r => (c s (L.1.1.1 r)).2 r⟩, fun V => L.1.2 ▸ b.2 V⟩, a⟩
  exact ⟨D, D', S, ⟨L, u, v, x, y, k, fun s j => (w.su.1 s j).elim fun _ r => (k _ r (jt _ (snd_mem_geometric_of_fst_mem w r j))).1, fun s' j => s _ (normalizes_of_mem_group j) (jt _ j)⟩, g⟩
theorem exists_tuI_Le {e e' d d'} (z : IsSimpleZeroOffCusps A e d) (z' : IsSimpleZeroOffCusps A' e' d') (l' : A'.IsCoveringWithSameCusps E') : ∃ x : tuI n A A' R t d d', E'.IsCoveringWithSameCusps x.D' := by
  obtain ⟨D, D', S, L, a⟩ := exists_inverseGraphLevel_Le p2 sh w ht jt l'
  obtain ⟨f, c, u⟩ := exists_Zo_Ly_of_Le p2 localExpansionLemma_holds z L.1.1
  obtain ⟨f', c', u'⟩ := exists_Zo_Ly_of_Le p2 localExpansionLemma_holds z' L.1.2.1
  exact ⟨⟨D, D', S, f, f', c, c', L, u, u'⟩, a⟩
theorem exists_simple_zero_matchesValuesAfterMove (lm : SimpleZerosLiftsValues) (lh : MatchedZerosOnLevels) (t5 : T5) {e e' k k' μ} {d : Fin k → _} {d' : Fin k' → _} (gd : Gd' A A' e R e' d μ d') : ∃ i j τ, μ i = 1 ∧ ∀ x : tuI n A A' R t (d i) (d' j), ∃ δ ∈ A'.J, matchesValuesAfterMove x.D' x.D (tuG A R) x.c' x.c δ τ := by
  have ⟨_, _, _, _, z, z', _⟩ := gd
  obtain ⟨⟨i, o⟩, j, h⟩ : ∃ (i : {i // μ i = 1}) (j : _), ∀ x : tuI n A A' R t (d i) (d' j), ∃ τ, ∃ δ ∈ A'.J, matchesValuesAfterMove x.D' x.D (tuG A R) x.c' x.c δ τ := by
    by_contra o
    choose x o using fun q : {i // μ i = 1} × Fin k' => not_forall.1 fun h => o ⟨q.1, q.2, h⟩
    choose G g1 g3 using fun i => g2_of smallGroupProperties_holds smallTowerSecondLemma_holds powersFillOpenSubgroup_holds GZ_holds₂ valuesAtPointsOverPoint_holds p X' p2 A' e' _ n _ w.hy.2.1 (z' i).1 w.sn.2.1 fun q => w.sn.2.2.elim fun g m => m.2 (q.le ⟨g, m.1, rfl⟩)
    obtain ⟨E', b', k'⟩ := exists_curveWithCusps_upperBound_of_finite p2 (Sum.elim G fun q => (x q).D') (Sum.rec g1 fun q => (x q).L.1.2.1)
    obtain ⟨D, D', S, L, l'⟩ := exists_inverseGraphLevel_Le p2 sh w ht jt b'
    obtain ⟨j, f, f', _, _, y, a, y', -, -, g, y2, y4⟩ := lh p X p2 A X' A' n R w e e' _ _ d μ d' gd D D' L.1
    have ⟨_, _, _, _, y1, y3, _⟩ := g
    obtain ⟨F, f1, f2⟩ := (eventually_nearIdentityFilter_of_near w.nr.1).and (eventually_nearIdentityFilter_of_near L.2.2.2.2.1)
    obtain ⟨O, hO⟩ := (exists_transcendental_group_le_fixing_insert A).elim fun t h => (PP_singleton_nonempty h.1 0).elim fun V v => (exists_openSubgroup_res_lift_stabilizer v.1 f1).imp fun _ h σ m => (h σ m).imp fun _ h => And.intro h.1 h.2.2
    obtain ⟨i, i', τ, u, m, u0, h⟩ := t5 p X p2 D X' D' _ S L.2.1 f f' _ _ y _ y' (matched_zeros_of_subgraph L.2.2.1 L.2.2.2.1 g) fun i => (y4 i).elim fun r h => large_of_isClosed_of_pow_mem (g3 r D' f' _ ⊤ (hz_le p2 (k' (.inl r)) l') (y3 i).1 h) L.2.1.sn.2.1.1
      ⟨_, (O.toSubgroup.relIndex ⊤).factorial_ne_zero, by
        rintro _ ⟨⟨g, u, rfl⟩, -⟩
        obtain ⟨s, a1, a2⟩ := hO _ (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd (relIndex_ne_zero_of_isOpen_galois O.isOpen ⊤) (a := X.res g.1) trivial fun _ => Nat.dvd_factorial).1
        obtain ⟨s', c⟩ := (f2 s a1).1 ⟨_, pow_mem u _, (map_pow _ _ _).trans a2.symm⟩
        exact ⟨_, (f2 s a1).2 s' c, by simpa [mul_inv_eq_one] using res_eq_one_of_mem_J ((w.nm _ (mul_mem c (inv_mem (pow_mem u (O.toSubgroup.relIndex ⊤).factorial)))).2.2.1 (by simp [a2])).2⟩⟩
    obtain ⟨q', s'⟩ := y4 i'
    exact o (⟨a i, m⟩, q') ⟨τ⁻¹, matchesValuesAfterMove_descend₂ p2 w (isSimpleZeroOffCusps_of_order_eq_one lm p2 z m) (z' q').1 (x (⟨a i, m⟩, q')).L L (hz_le p2 (k' (.inr _)) l') (x (⟨a i, m⟩, q')).z (x (⟨a i, m⟩, q')).z' ⟨isSimpleZeroOffCusps_of_order_eq_one lm p2 y1 m, y2 i⟩ ⟨(y3 i').1, s'⟩
      ⟨1, one_mem _, τ⁻¹ • u⁻¹, galois_smul_ne_zero (inv_ne_zero u0), fun b' b v' v _ k o r => by
        rw [h b b' v v' (fun g q => (Mt_tuG_iff_Mt L.1).1 k g (L.2.2.1 q)) r (cj_one₂ (b := b') ▸ o), ← padicComplex_galois_smul_mul₂, inv_mul_cancel_left₀ u0, ← padicGalois_mul_smul, inv_mul_cancel, galois_one_smul]⟩⟩
  have zo := isSimpleZeroOffCusps_of_order_eq_one lm p2 z o
  have : Nonempty (tuI n A A' R t (d i) (d' j)) := (exists_tuI_Le p2 sh w ht jt zo (z' j).1 (curveWithCusps_le_self A')).nonempty
  have cl (x : tuI n A A' R t (d i) (d' j)) : IsClosed {τ | ∃ δ ∈ A'.J, matchesValuesAfterMove x.D' x.D (tuG A R) x.c' x.c δ τ} := isClosed_setOf_matchesValuesAfterMove p2 x.z'.1 x.z.1 (exists_Hz_Mt_of_inverseGraphLevel p2 sh x.L) x.L.1.2.1 x.L.2.2.2.2.2.2.2
  obtain ⟨τ, k⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ (fun x y => by
    obtain ⟨E', b', k'⟩ := exists_curveWithCusps_upperBound_of_finite p2 (Bool.rec x.D' y.D') (Bool.rec x.L.1.2.1 y.L.1.2.1)
    obtain ⟨u, l'⟩ := exists_tuI_Le p2 sh w ht jt zo (z' j).1 b'
    exact ⟨u, fun τ => matchesValuesAfterMove_descend₂ p2 w zo (z' j).1 x.L u.L (hz_le p2 (k' false) l') x.z x.z' u.z u.z', fun τ => matchesValuesAfterMove_descend₂ p2 w zo (z' j).1 y.L u.L (hz_le p2 (k' true) l') y.z y.z' u.z u.z'⟩) h (fun x => (cl x).isCompact) cl
  exact ⟨i, j, τ, o, Set.mem_iInter.1 k⟩
theorem res_eq_conj_of_smul_zero_eq {e e' d d' τ g g'} (z : IsSimpleZeroOffCusps A e d) (z' : IsSimpleZeroOffCusps A' e' d') (h : ∀ x : tuI n A A' R t d d', ∃ δ ∈ A'.J, matchesValuesAfterMove x.D' x.D (tuG A R) x.c' x.c δ τ) (m : (g, g') ∈ R) (f : g (d.τ 1) = d.τ 1 ∧ g d.b = d.b)
    (f' : g' t = t ∧ g' (d'.τ 1) = d'.τ 1 ∧ g' d'.b = d'.b) (u : X.res g • d.z = d.z) (u' : X'.res g' • d'.z = d'.z) : X'.res g' = τ⁻¹ * X.res g * τ := by
  have := HZ_holds p X' p2 A' e' d' (τ⁻¹ * (X.res g * τ * (X'.res g')⁻¹)) w.hy.2.1 z' fun A₁ l => by
    obtain ⟨x, i⟩ := exists_tuI_Le p2 sh w ht jt z z' l
    obtain ⟨δ, j, k⟩ := h x
    obtain ⟨L, -, -, -, -, s, n0, n1⟩ := id x.L
    have n2 := s _ m f'.1
    obtain ⟨β, b1, b2⟩ := exists_mul_pair_mem_of_fixes_zero p2 valuesAtPointsOverPoint_holds z' L.2.1 x.z'.1 x.z'.2 n1 (w.nm _ m).2.1 n2.2 f'.2.1 f'.2.2 u'
    obtain ⟨β', b3, b4⟩ := exists_mul_pair_mem_of_fixes_zero p2 valuesAtPointsOverPoint_holds z L.1 x.z.1 x.z.2 n0 (w.nm _ m).1 n2.1 f.1 f.2 u
    obtain ⟨ε, r⟩ := w.su.1 _ b3
    have e1 : ε ∈ A'.J := snd_mem_geometric_of_fst_mem w r b3
    have e2 : β * g' * δ * (ε * g')⁻¹ ∈ A'.J := by simpa only [mul_assoc, mul_inv_rev] using mul_mem (mul_mem b1 (((w.nm _ m).2.1.1 δ).2 j)) (inv_mem e1)
    obtain ⟨-, v, v0, q⟩ := mem_hzG_of_matchesValuesAfterMove p2 x.z'.1 x.z.1 (exists_Hz_Mt_of_inverseGraphLevel p2 sh x.L) (n1 δ j) (n1 _ e2) k
      (matchesValuesAfterMove_mul₂ p2 x.z'.1 x.z.1 k b2 b4 (k := ε * g') (fun b' b o => (Mt_tuG_iff_Mt L).2 (Mt_cj₂ (inv_mem (mul_mem r m)) (normalizes_inv (normalizes_mul₂ (n0 _ b3) n2.1)) ((Mt_tuG_iff_Mt L).1 o))) (normalizes_mul₂ (n1 ε e1) n2.2))
    exact ⟨x.D', x.f', x.c', v, _, mul_mem j (inv_mem e2), i, n1, x.z'.1, x.z'.2, v0, q⟩
  rw [← mul_assoc, mul_inv_eq_one] at this
  rw [← this, mul_assoc]
omit p2 sh w ht jt
theorem ontoGraphConjugateSmallRank_of_matchedZerosOnLevels (sh : GraphClassPullbackUnique) (lm : SimpleZerosLiftsValues) (vn : ValuesAndVerticesAtZero) (lh : MatchedZerosOnLevels) (st : ST) (t5 : T5) : OntoGraphConjugateSmallRank := by
  intro p _ X p2 A₀ X' A₀' n R₀ w₀ r c ev lt
  obtain ⟨A, A', e, e', k, k', d, μ, d', lv, gd⟩ := st p X p2 A₀ X' A₀' n R₀ w₀ r c ev lt
  obtain ⟨R, w, le, r1, nr⟩ := exists_subgraph_at_level p2 sh w₀ lv
  replace gd := matched_zeros_of_subgraph le r1 gd
  obtain ⟨t, ht, jt⟩ := exists_transcendental_group_le_fixing_insert A'
  replace jt s (j : s ∈ A'.J) := (mem_Fx_insert_Cs_iff.1 (jt j)).1
  obtain ⟨i, j, τ, o, h⟩ := exists_simple_zero_matchesValuesAfterMove p2 sh w ht jt lm lh t5 gd
  obtain ⟨he, mt, -, -, z, z', -⟩ := gd
  have zo := isSimpleZeroOffCusps_of_order_eq_one lm p2 z o
  have s' := (z' j).1.2.2.2.2.1
  have ct y (f : ∀ s ∈ A'.J, s y = y) := eventually_nearIdentityFilter_of_near (w.ct y fun s q => f s (Subgroup.mem_sInf.1 q _ (curveWithCusps_le_self A').1))
  have n1 : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ (R.map (MonoidHom.fst _ _)).map X.res → s ∈ R.map (MonoidHom.fst _ _) := w.nr.1.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ => (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩
  have n2 : ∀ g ∈ R.map (MonoidHom.fst _ _), X.res g = 1 → g ∈ A.J := by rintro _ ⟨g, u, rfl⟩ q; exact ((w.nm g u).2.2.1 q).1
  obtain ⟨N, NR, B, sn, ix, cm, nm, key⟩ := exists_group_of_inertia_pairs_near_one p2 w (((eventually_isInertiaFixingClasses p2 vn n1 n2 (zero_family_single z i) (E := ![]) (Φ := ![]) (by simp)).and (eventually_exists_geometric_mul_stabilizer n1 n2 zo.2.2.2.2.1.2.2.2.1.2.1.1.1 (((eventually_nearIdentityFilter_apply_eq ((d i).τ 1)).and (eventually_nearIdentityFilter_apply_eq (d i).b)).and
    ((ct t jt).and ((ct _ fun s j => mem_Fx_singleton_iff.1 (s'.2.1 j)).and (ct _ s'.2.2.2.1.2.2.1)))))).and (eventually_isInertiaFixingClasses p2 vn (Q := R.map (MonoidHom.snd _ _)) (w.nr.2.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ =>
      (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩) (by rintro _ ⟨g, u, rfl⟩; exact (w.nm g u).2.2.2) (((lm p X' p2 A').1 _ _).2 (z' j).1) (E := ![]) (Φ := ![]) (by simp)))
  have E g (u : g ∈ N) : X'.res g.2 = τ⁻¹ * X.res g.1 * τ := by
    obtain ⟨⟨⟨a, b⟩, -⟩, ⟨-, a'⟩, i1, i2, f, f'⟩ := key g u
    have q := f'.2 _ (Lz_and_norm_le_and_Sz_of_Zo p2 (z' j).1).1.2.2.1
    obtain ⟨y, k, s, ⟨c1, c2, c3, c4⟩, -, x⟩ := b _ ⟨g, NR u, rfl⟩ rfl
    obtain ⟨y', v⟩ := w.su.1 y k
    have m : (s, y'⁻¹ * g.2) ∈ R := by convert mul_mem (inv_mem v) (NR u) using 1; exact Prod.ext (eq_inv_mul_of_mul_eq x.symm) rfl
    have e1 : X.res s = X.res g.1 := by rw [show g.1 = y * s from x, map_mul, res_eq_one_of_mem_J k, one_mul]
    have e2 : X'.res (y'⁻¹ * g.2) = X'.res g.2 := by rw [map_mul, res_eq_one_of_mem_J (inv_mem (snd_mem_geometric_of_fst_mem w v k)), one_mul]
    exact e1 ▸ e2 ▸ res_eq_conj_of_smul_zero_eq p2 sh w ht jt zo (z' j).1 h m c1 ⟨c2 _ m, c3 _ m, c4 _ m⟩ (e1 ▸ (a _ ⟨g, NR u, rfl⟩ rfl ⟨(w.nm g (NR u)).1, i1, f, cj_fst_eq_of_cj_snd_eq w he mt (NR u) q, rfl⟩ (by simp)).1.2.2.2.2)
      (e2 ▸ (a' _ ⟨g, NR u, rfl⟩ rfl ⟨(w.nm g (NR u)).2.1, i2, f'.1, q, rfl⟩ (by simp)).1.2.2.2.2)
  refine ⟨τ⁻¹, (eventually_nearIdentityFilter_of_near nr).mono fun s q s' u => inv_mul_eq_one.1 (eq_one_of_commute_of_Cm_of_Sn p2 sn w.sn.2.1 (fun q => w.sn.2.2.elim fun g m => m.2 (q.le ⟨g, m.1, rfl⟩)) ix cm ?_)⟩
  rintro _ ⟨y, a, rfl⟩
  have v := E _ (nm.conj_mem ⟨y, NR a⟩ a ⟨_, q s' u⟩)
  simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, map_mul, map_inv] at v
  change _ * X'.res y.2 = X'.res y.2 * _
  calc _ = (X'.res s')⁻¹ * (τ⁻¹ * (X.res s * X.res y.1 * (X.res s)⁻¹) * τ) * (τ⁻¹ * X.res s * τ) := by rw [E y a]; group
    _ = _ := by rw [← v]; group
end ProPGrothendieck.CurvesOverTowers
