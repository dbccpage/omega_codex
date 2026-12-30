import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.TrivialInertia.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.UnitRoots.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.KummerExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.WildInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.ClosedSubalgebra.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {t b : X.Ω} {V : X.ValuationRings} {ρ : Qb p}
  {t' b' : X'.Ω} {V' : X'.ValuationRings} {ρ' : Qb p} {n : ℕ} {R : Subgroup (X.Au × X'.Au)}

theorem conjAction_eq_self_of_related_fixesParameterAndClasses (su' : ∀ s' ∈ A'.J, ∃ s ∈ A.J, (s, s') ∈ R) (mt : ∀ e', A'.IsPadicClass p e' → ∃ e, A.IsPadicClass p e ∧ MatchAlongGraph A R e e') {s : X.Au} {s' : X'.Au}
    (m : (s, s') ∈ R) (nm' : A'.NormalisesGroupAndCusps s') (tv : FixesParameterAndClasses A t V s) (e' : X'.Au → ℤ_[p]) (h' : A'.IsPadicClass p e') : cj ℤ_[p] s' e' = e' := by
  funext w'
  obtain ⟨e, h, q⟩ := mt e' h'
  rw [conjAction_padicInt_apply]
  by_cases o : w' ∈ A'.J
  · obtain ⟨w, w1, w2⟩ := su' w' o
    have m2 : (s⁻¹ * w * s, s'⁻¹ * w' * s') ∈ R := by
      have := mul_mem (mul_mem (inv_mem m) w2) m
      rwa [Prod.inv_mk, Prod.mk_mul_mk, Prod.mk_mul_mk] at this
    have m3 : s⁻¹ * w * s ∈ A.J := by
      rw [← tv.1.1, show s * (s⁻¹ * w * s) * s⁻¹ = w by group]; exact w1
    have h1 : e (s⁻¹ * w * s) = e' (s'⁻¹ * w' * s') := q _ m2 m3
    have h2 : e w = e' w' := q _ w2 w1
    rw [← h1, ← h2, ← conjAction_padicInt_apply (e := e), tv.2.2.2 e h]
  · rw [h'.2.1 _ o, h'.2.1]
    rw [← nm'.1, show s' * (s'⁻¹ * w' * s') * s'⁻¹ = w' by group]; exact o

theorem t1_nr (hf : A.IsHalfIsomorphismGraph A' n R) (U' : OpenSubgroup (padicAbsGaloisGroup p)) : HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → X'.res s' ∈ U' := by
  obtain ⟨T, hT⟩ := t1_fin U'
  have : ∀ y : Qb p, HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → s' (X'.c y) = X'.c y := fun y =>
    hf.ct (X'.c y) fun k m => mem_Fx_iff_forall_apply_eq.1 ((go_geo A').1 (kernel_le_curveGroup_inertia A' m)) _ ⟨y, rfl⟩
  obtain ⟨S, fS, hS⟩ := HyperbolicCurves.nearOne_forall_finite (I := T) fun y => this y.1
  exact ⟨S, fS, fun s m s' o => hT _ fun y r => X'.c.injective ((c_res_eq_apply_c s' y).trans (hS s m ⟨y, r⟩ s' o))⟩

theorem t1_r2 (hf : A.IsHalfIsomorphismGraph A' n R) {g g' : X.Au × X'.Au} (m : g ∈ R) (m' : g' ∈ R) (h : X.res g.1 = X.res g'.1) : X'.res g.2 = X'.res g'.2 := by
  have := t1_res ((hf.nm _ (mul_mem m (inv_mem m'))).2 (by rw [Prod.fst_mul, Prod.fst_inv, map_mul, map_inv, h, mul_inv_cancel])).2
  rwa [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, mul_inv_eq_one] at this

theorem exists_inertiaTrivial_not_hasKummerExponent_zero (kr : KummerClosedFieldProperty) (wi : WildInertiaAndTameGroup) (l1 : L1) (l2 : L2) (ba : ClassBasesAndAction) (nd : LieExtensionStabilizerUnit) (p2 : p ≠ 2)
    (hf : A.IsHalfIsomorphismGraph A' n R) (nm' : ∀ g ∈ R, A'.NormalisesGroupAndCusps g.2) (su' : ∀ s' ∈ A'.J, ∃ s ∈ A.J, (s, s') ∈ R)
    (mt : ∀ e', A'.IsPadicClass p e' → ∃ e, A.IsPadicClass p e ∧ MatchAlongGraph A R e e') (dc : ∀ g ∈ R, A.KeepsUniversalPoint V g.1 → A'.KeepsUniversalPoint V' g.2)
    (hV : V ∈ A.C) (c4 : A.C4) (sh : A.IsDiscSheet₂ t V ρ b) (hV' : V' ∈ A'.C) (c4' : A'.C4) (sh' : A'.IsDiscSheet₂ t' V' ρ' b')
    {B : Subgroup (padicAbsGaloisGroup p)} (hB : ∀ σ, σ ∈ B ↔ ∃ g ∈ R, X.res g.1 = σ ∧ σ ∈ padicInertiaSubgroup p ∧ X'.res g.2 ∈ padicInertiaSubgroup p) (cB : IsClosed (B : Set (padicAbsGaloisGroup p)))
    {k : ℕ} {x : Fin k → ℂ_[p]} (hx : ∀ σ : padicAbsGaloisGroup p, (∀ i, σ • x i = x i) ↔ A.FixesValueRatios t V σ)
    (hI : ∀ H : Subgroup (padicAbsGaloisGroup p), (∀ σ ∈ H, A.FixesValueRatios t V σ) → H.relIndex B = 0) :
    ∃ g ∈ R, IsInertiaTrivialOnClassesAndRoots A t V g.1 ∧ IsInertiaTrivialOnClassesAndRoots A' t' V' g.2 ∧ ∃ u ∈ ClosedSubfieldGeneratedBy x, ‖u - 1‖ * p ≤ 1 ∧ ¬ HasKummerExponent X.ζ (X.res g.1) u (0 : ℤ_[p]) := by
  obtain ⟨U', hU'⟩ : ∃ U' : OpenSubgroup (padicAbsGaloisGroup p), ∀ s, X'.res s ∈ U' → FixesParameterAndClasses A' t' V' s → ∀ m, X'.res s (X'.ζ m) = X'.ζ m := by
    obtain ⟨d', U', π', -, hU'⟩ := (ba p X' p2 A' t' ρ' b' V' hV' c4' sh').2
    exact ⟨U', fun s mU tv => (hU' ⟨_, mU⟩).2.1 (((hU' ⟨_, mU⟩).2.2 s rfl tv.1 tv.2.1 tv.2.2.1).2 tv)⟩
  have n1 : HyperbolicCurves.HoldsNearIdentity₃ X fun s => s t = t := ⟨_, Set.finite_singleton t, fun s m => mem_Fx_iff_forall_apply_eq.1 m t rfl⟩
  have n2 := hf.ct t' fun k m => mem_Fx_iff_forall_apply_eq.1 (sh'.2.1 (kernel_le_curveGroup_inertia A' m)) t' rfl
  obtain ⟨S, fS, hS⟩ := HyperbolicCurves.nearOne_inter (HyperbolicCurves.nearOne_inter hf.nr n1) (HyperbolicCurves.nearOne_inter n2 (t1_nr hf U'))
  obtain ⟨U₀, hU₀⟩ := exists_openSubgroup_res_lift_stabilizer (A.st V hV).1 fS
  obtain ⟨σ, σB, σU, σz, σt, hu⟩ := t1_n0 kr l1 l2 ba nd p2 hV c4 sh (subnormal_succ_of_isClosed_inertia wi p2 hf.sn hB cB) hx hI U₀
  obtain ⟨s, s1, s2, rfl⟩ := hU₀ σ σU
  obtain ⟨g, g1, g2, g3, g4⟩ := (hB _).1 σB
  obtain ⟨⟨f1, f2⟩, f3, f4⟩ := hS s s1
  obtain ⟨s', m⟩ := f1 ⟨g, g1, g2⟩
  have D : A.KeepsUniversalPoint V s := ⟨1, one_mem _, by rwa [one_mul]⟩
  have tv : FixesParameterAndClasses A t V s := σt s rfl (hf.nm _ m).1 D f2
  have tv' : FixesParameterAndClasses A' t' V' s' := ⟨nm' (s, s') m, dc (s, s') m D, f3 s' m, conjAction_eq_self_of_related_fixesParameterAndClasses su' mt m (nm' (s, s') m) tv⟩
  rw [t1_r2 hf g1 m g2] at g4
  exact ⟨(s, s'), m, ⟨g3, tv, σz⟩, ⟨g4, tv', hU' s' (f4 s' m) tv'⟩, hu⟩

theorem vanishes_at_place_of_matchAlongGraph (su' : ∀ s' ∈ A'.J, ∃ s ∈ A.J, (s, s') ∈ R) (dc : ∀ g ∈ R, A'.KeepsUniversalPoint V' g.2 → A.KeepsUniversalPoint V g.1) {e : X.Au → ℤ_[p]} {e' : X'.Au → ℤ_[p]}
    (h : A.IsPadicClass p e) (z : A.Z0 V e) (q : MatchAlongGraph A R e e') : A'.Z0 V' e' := fun s' m o => by
  obtain ⟨s, s1, s2⟩ := su' s' m
  obtain ⟨k, k1, k2⟩ := dc _ s2 ⟨1, one_mem _, by rwa [one_mul]⟩
  have := z _ (mul_mem (kernel_le_curveGroup_inertia A k1) s1) k2
  rw [h.1 _ (kernel_le_curveGroup_inertia A k1) _ s1, t1_K h k k1, zero_add] at this
  exact (q _ s2 s1).symm.trans this

theorem smul_div_eq_iff_liesOverRationalPointOutside {k : ℕ} {a : Fin k → ℂ_[p]} (h : ∀ c, (∃ e, A.HasValueAtPlace₅ t V e c) ↔ ∃ y : Fin k → ℤ_[p], c = ∑ i, zC p (y i) * a i) {β : Fin k → ℤ_[p]} {c : ℂ_[p]}
    (hc : c = ∑ i, zC p (β i) * a i) (c0 : c ≠ 0) (σ : padicAbsGaloisGroup p) : (∀ i, σ • (a i / c) = a i / c) ↔ A.FixesValueRatios t V σ := by
  classical
  have s0 : galoisExtendCompletion σ c ≠ 0 := (map_ne_zero _).2 c0
  have r : ∀ d, σ • (d / c) = d / c ↔ σ • d * c = d * σ • c := fun d => by
    change galoisExtendCompletion σ _ = _ ↔ galoisExtendCompletion σ _ * _ = _ * galoisExtendCompletion σ _
    rw [map_div₀, div_eq_div_iff s0 c0]
  constructor
  · intro o
    have : ∀ e d, A.HasValueAtPlace₅ t V e d → σ • d * c = d * σ • c := fun e d v => by
      obtain ⟨y, rfl⟩ := (h d).1 ⟨e, v⟩
      change galoisExtendCompletion σ _ * _ = _
      rw [map_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, show galoisExtendCompletion σ (zC p (y i)) = zC p (y i) from padicAbsGalois_smul_algebraMap σ _, mul_assoc, mul_assoc]
      exact congrArg _ ((r _).1 (o i))
    intro e e' d d' v v'
    apply mul_right_cancel₀ c0
    linear_combination d' * this e d v - d * this e' d' v'
  · intro o i
    obtain ⟨e, v⟩ := (h (a i)).2 ⟨Pi.single i 1, by simp [Pi.single_apply, apply_ite]⟩
    obtain ⟨e', v'⟩ := (h c).2 ⟨β, hc⟩
    exact (r _).2 (o _ _ _ _ v v')

theorem t1_ne {k : ℕ} {a : Fin k → ℂ_[p]} (h : ∀ c, (∃ e, A.HasValueAtPlace₅ t V e c) ↔ ∃ y : Fin k → ℤ_[p], c = ∑ i, zC p (y i) * a i) {B : Subgroup (padicAbsGaloisGroup p)}
    (hI : (∀ σ ∈ (⊤ : Subgroup (padicAbsGaloisGroup p)), A.FixesValueRatios t V σ) → (⊤ : Subgroup (padicAbsGaloisGroup p)).relIndex B = 0) : ∃ i, a i ≠ 0 := by
  by_contra! n
  have : ∀ e d, A.HasValueAtPlace₅ t V e d → d = 0 := fun e d v => by simpa [n] using (h d).1 ⟨e, v⟩
  simpa using hI fun σ _ e e' d d' v v' => by rw [this _ _ v, this _ _ v', mul_zero, zero_mul]

theorem exists_coeffs_sum_ne_zero_and_sum_ne_zero {k : ℕ} {a a' : Fin k → ℂ_[p]} (h : ∃ i, a i ≠ 0) (h' : ∃ i, a' i ≠ 0) :
    ∃ (β : Fin k → ℤ_[p]) (i : Fin k), β i = 1 ∧ ∑ i, zC p (β i) * a i ≠ 0 ∧ ∑ i, zC p (β i) * a' i ≠ 0 := by
  classical
  have s : ∀ (a : Fin k → ℂ_[p]) i, ∑ j, zC p ((Pi.single i 1 : Fin k → ℤ_[p]) j) * a j = a i := fun a i => by simp [Pi.single_apply, apply_ite]
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  by_cases o : a' i = 0
  · by_cases o' : a j = 0
    · have : i ≠ j := by rintro rfl; exact hi o'
      refine ⟨Pi.single i 1 + Pi.single j 1, i, by simp [this], ?_, ?_⟩ <;>
        simpa only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, s, o, o', add_zero, zero_add]
    · exact ⟨Pi.single j 1, j, by simp, by rwa [s], by rwa [s]⟩
  · exact ⟨Pi.single i 1, i, by simp, by rwa [s], by rwa [s]⟩

theorem t1_on (p2 : p ≠ 2) {k : ℕ} {e : Fin k → X.Au → ℤ_[p]} (sp : SpansClassesAtPlace A V e) (li : LinearIndependent ℤ_[p] e) {y : Fin k → ℤ_[p]} {i : Fin k}
    (h : ‖y i - 1‖ < 1) : (∑ i, y i • e i).Surjective := by
  have m := (sp _).2 ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨y, rfl⟩)
  by_contra n
  obtain ⟨x, x1, x2, x3⟩ := t1_div m.1 m.2 fun s o => n (surjective_of_Hz_of_norm_eq_one p2 m.1 o)
  obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((sp x).1 ⟨x1, x2⟩)
  have := Fintype.linearIndependent_iff.1 li (fun i => y i - p * w i) (by simp only [sub_smul, Finset.sum_sub_distrib, x3, mul_smul, Finset.smul_sum, sub_self]) i
  obtain ⟨v, hv⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 h
  have := (PadicInt.norm_lt_one_iff_dvd (1 : ℤ_[p])).2 ⟨w i - v, by linear_combination this - hv⟩
  simp at this
end

theorem t1_B {G G' Γ : Type} [Group G] [Group G'] [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [T2Space Γ] (r : G →* Γ) (r' : G' →* Γ) {H : Subgroup Γ}
    (c : IsClosed (H : Set Γ)) {R I : Subgroup (G × G')} {R' : Subgroup (G' × G)} (mI : ∀ g, g ∈ I ↔ g ∈ R ∧ r g.1 ∈ H ∧ r' g.2 ∈ H)
    (mR : ∀ g, g ∈ R' ↔ (g.2, g.1) ∈ R) (cl : IsClosed (R.map (r.prodMap r') : Set (Γ × Γ))) :
    (∀ σ, σ ∈ I.map (r.comp (MonoidHom.fst _ _)) ↔ ∃ g ∈ R, r g.1 = σ ∧ σ ∈ H ∧ r' g.2 ∈ H) ∧ IsClosed (I.map (r.comp (MonoidHom.fst _ _)) : Set Γ) ∧
    (∀ σ, σ ∈ I.map (r'.comp (MonoidHom.snd _ _)) ↔ ∃ g ∈ R', r' g.1 = σ ∧ σ ∈ H ∧ r g.2 ∈ H) ∧ IsClosed (I.map (r'.comp (MonoidHom.snd _ _)) : Set Γ) := by
  have cp : IsCompact (I.map (r.prodMap r') : Set (Γ × Γ)) := by
    convert (cl.inter (c.prod c)).isCompact
    ext σ
    exact ⟨by rintro ⟨g, m, rfl⟩; exact ⟨⟨g, ((mI g).1 m).1, rfl⟩, ((mI g).1 m).2⟩, by rintro ⟨⟨g, m, rfl⟩, o⟩; exact ⟨g, (mI g).2 ⟨m, o⟩, rfl⟩⟩
  refine ⟨fun σ => ⟨?_, ?_⟩, ?_, fun σ => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨g, m, rfl⟩; exact ⟨g, ((mI g).1 m).1, rfl, ((mI g).1 m).2⟩
  · rintro ⟨g, m, rfl, o⟩; exact ⟨g, (mI g).2 ⟨m, o⟩, rfl⟩
  · convert (cp.image continuous_fst).isClosed using 1
    rw [Subgroup.coe_map, Subgroup.coe_map, Set.image_image]; rfl
  · rintro ⟨g, m, rfl⟩; exact ⟨(g.2, g.1), (mR _).2 ((mI g).1 m).1, rfl, ((mI g).1 m).2.symm⟩
  · rintro ⟨g, m, rfl, o⟩; exact ⟨(g.2, g.1), (mI _).2 ⟨(mR _).1 m, o.symm⟩, rfl⟩
  · convert (cp.image continuous_snd).isClosed using 1
    rw [Subgroup.coe_map, Subgroup.coe_map, Set.image_image]; rfl

theorem t1_of (sb : TransportAlongGraphCoverings) (ba : ClassBasesAndAction) (k2 : K2) (nd : LieExtensionStabilizerUnit) : T1 := by
  have kr := kummerClosedFieldProperty_holds
  have wi := wildInertiaAndTameGroup_holds
  have l1 := l1_holds
  have l2 := l2_holds
  have su := SU_holds
  intro p _ X p2 A X' A' n R pw l _ f t t' ρ ρ' b b' r V hV V' hV' g₀ g0 a1 a2 a3 a4 a5 a6 a7 c4 c4' eu sh sh' dc I mI hI
  obtain ⟨c, hc⟩ := k2 p X p2 A X' A' n R pw l f t t' ρ ρ' b b' r V hV V' hV' g₀ g0 a1 a2 a3 a4 a5 a6 a7 c4 c4' eu sh sh' dc
  obtain ⟨-, s2, s3, -⟩ := sb p X p2 A X' A' n R pw
  obtain ⟨hf, hf', cl, -⟩ := pw
  obtain ⟨R', mR, hf'⟩ : ∃ R' : Subgroup (X'.Au × X.Au), (∀ g, g ∈ R' ↔ (g.2, g.1) ∈ R) ∧ A'.IsHalfIsomorphismGraph A n R' := ⟨_, fun _ => Subgroup.mem_map_equiv, hf'⟩
  have su' : ∀ s' ∈ A'.J, ∃ s ∈ A.J, (s, s') ∈ R := fun s' m => let ⟨s, o⟩ := hf'.su s' m; ⟨s, ((hf'.nm _ o).2 (t1_res m)).2, (mR _).1 o⟩
  have su₀ : ∀ s ∈ A.J, ∃ s' ∈ A'.J, (s', s) ∈ R' := fun s m => let ⟨s', o⟩ := hf.su s m; ⟨s', ((hf.nm _ o).2 (t1_res m)).2, (mR _).2 o⟩
  have ms : ∀ {e e'}, MatchAlongGraph A R (M := ℤ_[p]) e e' → MatchAlongGraph A' R' e' e := fun q g m o => (q _ ((mR g).1 m) ((hf'.nm g m).2 (t1_res o)).2).symm
  have pa : ∀ e, A.IsPadicClass p e → ∃ e', A'.IsPadicClass p e' ∧ MatchAlongGraph A R e e' := fun e h => (s2 _ _ e nhds_neBot.ne h (t1_K h)).exists
  have dc' : ∀ g ∈ R', A'.KeepsUniversalPoint V' g.1 ↔ A.KeepsUniversalPoint V g.2 := fun g m => (dc _ ((mR g).1 m)).symm
  obtain ⟨k, e, sp, li⟩ := (ba p X p2 A t ρ b V hV c4 sh).1
  have fu : ∀ x ∈ Submodule.span ℤ_[p] (Set.range e), ∃ x' d d', MatchAlongGraph A R x x' ∧ A.HasValueAtPlace₅ t V x d ∧ A'.HasValueAtPlace₅ t' V' x' d' := fun x m => by
    have m := (sp x).2 m
    obtain ⟨x', u, q⟩ := pa x m.1
    obtain ⟨d, v⟩ := exists_classValue_of_sheet l1 p2 sh m.1 m.2
    obtain ⟨d', v'⟩ := exists_classValue_of_sheet l1 p2 sh' u (vanishes_at_place_of_matchAlongGraph su' (fun g o => (dc g o).2) m.1 m.2 q)
    exact ⟨x', d, d', q, v, v'⟩
  choose e' a a' q v v' using fun i => fu (e i) (Submodule.subset_span ⟨i, rfl⟩)
  have ln : ∀ (y : Fin k → ℤ_[p]) d, A.HasValueAtPlace₅ t V (∑ i, y i • e i) d → d = ∑ i, zC p (y i) * a i := fun y d o => t1_lin l1 l2 p2 y o v fun s _ => by simp
  have ln' : ∀ (y : Fin k → ℤ_[p]) x' d, MatchAlongGraph A R (∑ i, y i • e i) x' → A'.HasValueAtPlace₅ t' V' x' d → d = ∑ i, zC p (y i) * a' i := fun y x' d u o =>
    t1_lin l1 l2 p2 y o v' fun s' m => by
      obtain ⟨s, s1, s2⟩ := su' s' m
      have h1 : (∑ i, y i • e i) s = x' s' := u (s, s') s2 s1
      have h2 : ∀ i, e i s = e' i s' := fun i => q i (s, s') s2 s1
      simp [← h1, h2]
  have co : ∀ y : Fin k → ℤ_[p], ∃ x', MatchAlongGraph A R (∑ i, y i • e i) x' ∧ A.HasValueAtPlace₅ t V (∑ i, y i • e i) (∑ i, zC p (y i) * a i) ∧ A'.HasValueAtPlace₅ t' V' x' (∑ i, zC p (y i) * a' i) := fun y => by
    obtain ⟨x', d, d', u, o, o'⟩ := fu _ ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨y, rfl⟩)
    exact ⟨x', u, by rwa [← ln y d o], by rwa [← ln' y x' d' u o']⟩
  have ex : ∀ x, A.IsPadicClass p x → A.Z0 V x → ∃ y : Fin k → ℤ_[p], ∑ i, y i • e i = x := fun x h z => (Submodule.mem_span_range_iff_exists_fun _).1 ((sp x).1 ⟨h, z⟩)
  have al : ∀ c, (∃ e, A.HasValueAtPlace₅ t V e c) ↔ ∃ y : Fin k → ℤ_[p], c = ∑ i, zC p (y i) * a i := fun d => ⟨fun ⟨x, o⟩ => by
    obtain ⟨y, rfl⟩ := ex x (t1_z0 l1 p2 o).1 (t1_z0 l1 p2 o).2
    exact ⟨y, ln y d o⟩, by rintro ⟨y, rfl⟩; exact ⟨_, (co y).choose_spec.2.1⟩⟩
  have al' : ∀ c, (∃ e, A'.HasValueAtPlace₅ t' V' e c) ↔ ∃ y : Fin k → ℤ_[p], c = ∑ i, zC p (y i) * a' i := fun d => ⟨fun ⟨x', o⟩ => by
    obtain ⟨h, z⟩ := t1_z0 l1 p2 o
    obtain ⟨x, u, w⟩ := s3 x' h
    obtain ⟨y, rfl⟩ := ex x u (vanishes_at_place_of_matchAlongGraph su₀ (fun g o => (dc' g o).2) h z (ms w))
    exact ⟨y, ln' y x' d w o⟩, by rintro ⟨y, rfl⟩; exact ⟨_, (co y).choose_spec.2.2⟩⟩
  obtain ⟨β, i₀, β1, n0, n0'⟩ := exists_coeffs_sum_ne_zero_and_sum_ne_zero (t1_ne al (hI ⊤).1) (t1_ne al' (hI ⊤).2)
  obtain ⟨α, hα⟩ : ∃ α, α = ∑ i, zC p (β i) * a i := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α', α' = ∑ i, zC p (β i) * a' i := ⟨_, rfl⟩
  rw [← hα] at n0
  rw [← hα'] at n0'
  have hx := smul_div_eq_iff_liesOverRationalPointOutside al hα n0
  have hx' := smul_div_eq_iff_liesOverRationalPointOutside al' hα' n0'
  have dv : ∀ (y : Fin k → ℤ_[p]) (a : Fin k → ℂ_[p]) α, ∑ i, zC p (y i) * (a i / α) = (∑ i, zC p (y i) * a i) / α := fun y a α => by
    simp only [Finset.sum_div, mul_div_assoc]
  obtain ⟨b1, b2, b3, b4⟩ := t1_B X.res X'.res (padicInertiaSubgroup_closed p) mI mR cl
  have n1 : ∀ g ∈ R, A'.NormalisesGroupAndCusps g.2 := fun g m => (hf'.nm (g.2, g.1) ((mR _).2 m)).1
  have n2 : ∀ g ∈ R', A.NormalisesGroupAndCusps g.2 := fun g m => (hf.nm (g.2, g.1) ((mR g).1 m)).1
  have pa' : ∀ e, A.IsPadicClass p e → ∃ e', A'.IsPadicClass p e' ∧ MatchAlongGraph A' R' e' e := fun e h => (pa e h).imp fun _ o => ⟨o.1, ms o.2⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_inertiaTrivial_not_hasKummerExponent_zero kr wi l1 l2 ba nd p2 hf n1 su' s3 (fun g m => (dc g m).1) hV c4 sh hV' c4' sh' b1 b2 hx fun H => (hI H).1
  obtain ⟨γ, γ1, γ2, γ3, γ4⟩ := exists_inertiaTrivial_not_hasKummerExponent_zero kr wi l1 l2 ba nd p2 hf' n2 su₀ pa' (fun g m => (dc' g m).1) hV' c4' sh' hV c4 sh b3 b4 hx' fun H => (hI H).2
  obtain ⟨τ, hτ⟩ := su p p2 k (fun i => a i / α) (fun i => a' i / α') X.ζ X'.ζ c {σ | ∃ g ∈ R, σ = (X.res g.1, X'.res g.2) ∧ IsInertiaTrivialOnClassesAndRoots A t V g.1 ∧ IsInertiaTrivialOnClassesAndRoots A' t' V' g.2} 1 β X.ep X'.ep
    ⟨by rintro _ ⟨_, ⟨g, -, rfl, o, -⟩, rfl⟩; exact ⟨o.2.2, (hx _).2 (liesOverRationalPointOutside_res l1 l2 p2 o.2.1)⟩, _, ⟨_, ⟨g, g1, rfl, g2, g3⟩, rfl⟩, g4⟩
    ⟨by rintro _ ⟨_, ⟨g, -, rfl, -, o⟩, rfl⟩; exact ⟨o.2.2, (hx' _).2 (liesOverRationalPointOutside_res l1 l2 p2 o.2.1)⟩, _, ⟨_, ⟨(γ.2, γ.1), (mR γ).1 γ1, rfl, γ3, γ2⟩, rfl⟩, γ4⟩
    (by rw [dv, ← hα, div_self n0]) (by rw [dv, ← hα', div_self n0']) (by
      rintro _ ⟨g, m, rfl, o, o'⟩ y hy u u' ku ku'
      rw [dv] at ku ku'
      obtain ⟨x', w1, w2, w3⟩ := co y
      obtain ⟨z', z1, z2, z3⟩ := co β
      rw [← hα] at z2
      rw [← hα'] at z3
      have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have y1 : ‖y i₀ - 1‖ < 1 := by
        have := norm_le_pi_norm (y - β) i₀
        rw [Pi.sub_apply, β1] at this
        rw [pow_one] at hy
        nlinarith
      refine hc g m o.1 o'.1 o.2.1 o'.2.1 ![∑ i, y i • e i, ∑ i, β i • e i] ![x', z'] ![_, α] ![_, α'] u u' (Fin.forall_fin_two.2 ⟨?_, ?_⟩) ku ku'
      · exact ⟨w1, t1_on p2 sp li y1, w2, w3, trivial⟩
      · exact ⟨z1, t1_on p2 sp li (i := i₀) (by simp [β1]), z2, z3, trivial⟩)
  have t0 : galoisExtendCompletion τ α ≠ 0 := (map_ne_zero _).2 n0
  refine ⟨τ, α' / galoisExtendCompletion τ α, div_ne_zero n0' t0, fun x x' d d' w o o' => ?_⟩
  obtain ⟨y, rfl⟩ := ex x (t1_z0 l1 p2 o).1 (t1_z0 l1 p2 o).2
  rw [ln y d o, ln' y x' d' w o']
  change _ = _ * galoisExtendCompletion τ _
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : galoisExtendCompletion τ (a i / α) = a' i / α' := hτ i
  rw [map_div₀, div_eq_div_iff t0 n0'] at this
  rw [map_mul, show galoisExtendCompletion τ (zC p (y i)) = zC p (y i) from padicAbsGalois_smul_algebraMap τ _]
  field_simp
  linear_combination -zC p (y i) * this

theorem t1_cl (_ : LevelsRanksParameters ∧ EulerRankExistsUnique ∧ SheetFunctionsSeriesZerosUnits ∧ SheetWeierstrassFactorization ∧ KummerExponentsExist ∧ KummerClosedFieldProperty ∧ WildInertiaAndTameGroup ∧ HenselSimpleZeros) (_ : L1) (_ : L2) (sb : TransportAlongGraphCoverings) (ba : ClassBasesAndAction) (_ : GoodClassesGenericAtCusp) (k2 : K2) (_ : SU) (nd : LieExtensionStabilizerUnit) : T1 :=
  t1_of sb ba k2 nd
end ProPGrothendieck.CurvesOverTowers
