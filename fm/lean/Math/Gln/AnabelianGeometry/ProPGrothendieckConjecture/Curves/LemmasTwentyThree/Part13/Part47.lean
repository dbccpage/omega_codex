import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part50
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part51
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part52
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Main

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity p0S specializes_mono_field p0_mv p0_cg place_smul_of_place dlog_pow_eq_mul_dlog)
open ProPGrothendieck.CurveTowers.A.H (HasOrderAt₂)
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} {h : p0B T v D x X A r ρ}
  {γ n : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (n + 1) Y.Q} {V : Fin (n + 1) → ValuationSubring T.KK} {C : Fin (n + 1) → ValuationSubring X.E} {ζ : ℕ → Qb p} {O : OpenSubgroup Y.Q} {y : T.KK}
variable (D r O) in
def towerRootForms : AddSubgroup X.E where
  carrier := {z | ∃ y ≠ 0, ∃ a : A, y ^ p ∈ fx (Qb p) T.af O ∧ a.1 = p * D y / y ∧ r a = z}
  zero_mem' := ⟨1, one_ne_zero, 0, by simp, by simp, by simp⟩
  add_mem' := fun ⟨f, f0, a, b, c, d⟩ ⟨g, g0, a', b', c', d'⟩ => ⟨f * g, mul_ne_zero f0 g0, a + a', mul_pow f g p ▸ mul_mem b b', by
    rw [Subring.coe_add, c, c', D.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring, by rw [map_add, d, d']⟩
  neg_mem' := fun ⟨f, f0, a, b, c, d⟩ => ⟨f⁻¹, inv_ne_zero f0, -a, inv_pow f p ▸ inv_mem b, by
    rw [Subring.coe_neg, c, D.leibniz_inv, smul_eq_mul]; field_simp, by rw [map_neg, d]⟩
variable (h) in
include h in
theorem p0_GL (U : OpenSubgroup X.F) : towerRootForms D r (U.comap ρ h.c) ≤ p0L U.toSubgroup := fun z ⟨y, y0, a, b, c, d⟩ => by
  obtain ⟨a', g, g1, g2, g3, -⟩ := exists_residue_logDeriv_eq₂ h U b
  obtain rfl : a = a' := Subtype.ext (by rw [c, g2, dlog_pow_eq_mul_dlog y0])
  exact logDeriv_mem_logForms g1 (d.symm.trans g3)
theorem places_condition_of_distinct_discs (u : ∀ i, p0U h (V i) (C i)) (v1 : ∀ i k W, IsSpecialFibrePoint₂ p v W → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V i) → PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x W (V k) → k = i) : CurveTowers.A.H.PlacesInDistinctOrbits X ⊤ C := fun i => ⟨(u i).2.1, fun j => h.s.forall.2 fun q _ o => by
    obtain ⟨W, P, f⟩ := p0_up h (u j).2.1
    have z := specializes_mono_field (p0_le h (O := ⊤) (Set.subset_univ _)) ((condition_smul_of_stabilizing h (u i) (q := q) (V' := (V i).comap (T.af q).symm.toRingHom) fun a => by simp).2.2 W P (o ▸ f))
    exact v1 j i W P (specializes_mono_field (p0_le h (O := ⊤) (Set.subset_univ _)) ((u j).2.2 W P f)) (p0_mv (v := v) (σ := .refl _) (g := .refl _) ⟨fun _ => .rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩ rfl h.xm (fun _ _ => .rfl)
      (fun a b => by change a ∈ V i ↔ (T.af q).symm a ∈ V i; rw [(T.af q).symm_apply_eq.2 ((tower_mem_fixedField_top_iff T _).1 b q).symm]) (u i).1 z)⟩
variable (c : p0C h S V C ζ) (ds : CurveTowers.A.P.OrdinaryDiscs) (a0 : CurveTowers.A.P.A0) (b0 : CurveTowers.A.P.B0) (l1 : ∀ w, IsPlaceTrivialOnConstants X.k w → ∃ s, X.IsParameterAtPlace w s)
include c ds a0 b0 l1
theorem logForm_mem_formsRegularAt_iff {a : A} (o : DistinguishedElements T v ⊆ O) (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) (e : a.1 = p * D y / y) (w) (pl : IsPlaceTrivialOnConstants X.k w) : r a ∈ formsRegularAt w ↔ ∀ i q, w = ρ q • C i → T.af (cu S i q) y = y :=
  ⟨fun k => (l1 w pl).elim fun s u => (logForm_div_mem_place_iff_unramified c ds a0 b0 o y0 m e u).1 (k s u), fun k s u => (logForm_div_mem_place_iff_unramified c ds a0 b0 o y0 m e u).2 k⟩
theorem logForm_notMem_formsRegularAt_cusp_iff {a : A} (o : DistinguishedElements T v ⊆ O) (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) (e : a.1 = p * D y / y) (i q) : r a ∉ formsRegularAt (ρ q • C i) ↔ T.af (cu S i q) y ≠ y :=
  ((logForm_mem_formsRegularAt_iff c ds a0 b0 l1 o y0 m e _ (place_smul_of_place (c.u i).2.1 _)).trans ⟨fun k => k i q rfl, fun k j s f => by
    obtain ⟨rfl, g⟩ := eq_and_mem_inertia_of_smul_cusp_eq₂ c f.symm
    exact p0_tr y0 m (o g) k⟩).not
theorem p0_t2 (ku : CurveTowers.A.P.OrdinaryKummerFormExists) (g0 : γ ≠ 0) (rc : ClassesWithTwoPoles₂) : ∀ (U : OpenSubgroup X.F) i j γ' δ, ¬ (i = j ∧ γ' * δ⁻¹ ∈ U) → ∃ z ∈ towerRootForms D r (U.comap ρ h.c), z ∉ formsRegularAt (γ' • C i) ∧ ∀ W, IsPlaceTrivialOnConstants X.k W → (∀ u ∈ U, u • γ' • C i ≠ W ∧ u • δ • C j ≠ W) → z ∈ formsRegularAt W :=
    fun U i j => h.s.forall₂.2 fun q s ne => by
      have o : DistinguishedElements T v ⊆ U.comap ρ h.c := p0_in h _
      obtain ⟨y, y0, m, a, b⟩ := exists_root_ramified_at_two_cusps c ku o g0 rc (i := i) (j := j) (q := q) (t := s) (by simpa using ne)
      obtain ⟨d, -, -, d1, -⟩ := exists_residue_logDeriv_eq₂ h U m
      rw [dlog_pow_eq_mul_dlog y0] at d1
      refine ⟨_, ⟨y, y0, d, m, d1, rfl⟩, (logForm_notMem_formsRegularAt_cusp_iff c ds a0 b0 l1 o y0 m d1 i q).2 a, fun w pl k => (logForm_mem_formsRegularAt_iff c ds a0 b0 l1 o y0 m d1 w pl).2 fun i' q' f => b _ _ (fun g => (k _ g.2).1 ?_) fun g => (k _ g.2).2 ?_⟩ <;>
      rw [← mul_smul, ← map_mul, inv_mul_cancel_right, f, g.1]
end
theorem p0_of : CurveTowers.G.TowerFrameLemma → CurveTowers.A.P.B0 → ClassesWithTwoPoles₂ → CuspidalFrameLemma → CurveTowers.S.P0 → P0 := by
  intro _ b0 rc bf _ p hp Y T v D x auxiliaryFullCondition na vc xm dx ζ γ n S V ze mk
  obtain ⟨iso, ⟨t, re, tk⟩, lay, stb⟩ := bf p Y T v D x auxiliaryFullCondition na vc xm dx ζ γ n S V ze mk
  have cI : ∀ i q, cu S i q ∈ DistinguishedElements T v := fun i q => tk.le (re.2.2.1 i q)
  have hA : p0A T v D x := ⟨auxiliaryFullCondition, na, vc, xm, dx, iso, lay, ⟨t, by rw [mk.1]; exact re.2.1, tk⟩, stb⟩
  obtain ⟨Y', π, T', ι, v', D', x', st⟩ := st_ex na vc xm mk
  obtain ⟨X, A, r, ρ, h, ok, M⟩ := p0_ex hA cI st
  have ds := CurveTowers.A.P.discs_statement_holds
  have a0 := CurveTowers.A.P.a0_of ds
  have ku := CurveTowers.A.P.ordinaryKummerFormExists_holds
  have g0 : γ ≠ 0 := fun o => by have := mk.2.1; omega
  obtain ⟨-, -, -, -, -, ⟨v1, v2⟩, v3, -⟩ := mk
  choose C u using fun i => p0_U1 h ds (v1 i).1
  have c : p0C h S V C ζ := ⟨fun i => (v1 i).2, v2, u, places_condition_of_distinct_discs u v3, cI, ze⟩
  have p1 := CurveTowers.S.p1_holds
  have pa : ∀ W, IsPlaceTrivialOnConstants X.k W → (∃ s, X.IsParameterAtPlace W s) ∧ (∀ s, X.IsParameterAtPlace W s → X.d s ≠ 0 ∧ ∀ a ∈ W, X.d a / X.d s ∈ W) ∧ ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n :=
    fun W w => ⟨((p1 p X ⊤ hp.out ok).1 W w).1, fun s k => derivation_div_mem_of_parameter h ds k, fun a a0 => exists_order_at_place p1 hp.out ok w a0⟩
  have pa1 := fun W w => (pa W w).1
  have tw := p0_t2 c ds a0 b0 pa1 ku g0 rc
  have tp : DistinguishedElements T v ⊆ (⊤ : OpenSubgroup Y.Q) := Set.subset_univ _
  refine ⟨X, A, r, ρ, C, ok, ⟨c.ds, fun U i j γ' δ o => ?_⟩, h.mem, h.ker, h.c, h.s, h.k, fun a a' => ⟨fun d => h.eqv d a a', fun o => (h.der a a' o.symm).symm⟩, fun b => ⟨fun k => p0_K h ⊤ k, h.con b⟩, fun w pl => ?_, fun U m o k => ?_⟩
  · obtain ⟨z, a, b, d⟩ := tw U i j γ' δ fun k => one_ne_zero ((o 1).2 0 _ k.2 (by simp [← mul_smul, k.1]))
    obtain ⟨f, -, k⟩ := p0_GL h U a
    exact ⟨z, ⟨⟨f, k⟩, fun w k => d w k.1 fun u m => ⟨k.2 0 u m, k.2 1 u m⟩⟩, b⟩
  · obtain ⟨W, P, e⟩ := p0_up h pl
    refine ⟨W, P, e, fun z => ?_, fun ⟨q, hq⟩ => ?_⟩
    · obtain ⟨s, -, f⟩ := p0_sz c tp P e z (q := 1) (i := 0) fun a => by simp
      exact ⟨s, f⟩
    · subst hq
      have P2 : IsSpecialFibrePoint₂ p v (W.comap (T.af q).toRingHom) := (eq_Z.symm (L := ⊤) (g := .refl _) ⟨fun _ => .rfl, h.iso q, T.lin.1 q, fun _ => rfl⟩).pt (fun a => by simp) P
      have e2 : ∀ a : A, a.1 ∈ W.comap (T.af q).toRingHom ↔ r a ∈ C 0 := fun a => by
        change T.af q a ∈ W ↔ _
        rw [e ⟨_, h.act q _ a.2⟩, h.eqv q a _ rfl, ValuationSubring.smul_mem_pointwise_smul_iff]
      have z : PlaceLiesInResidueDisc (fx (Qb p) T.af ⊤) x (W.comap (T.af q).toRingHom) (V 0) := specializes_mono_field (p0_le h (O := ⊤) (Set.subset_univ _)) ((u 0).2.2 _ P2 e2)
      exact p0_cg v h.xm (fun a m => by change a ∈ W ↔ T.af q a ∈ W; rw [(tower_mem_fixedField_top_iff T _).1 m q]) z
  have cm : (U.toSubgroup.map ρ).comap ρ = U.toSubgroup := Subgroup.comap_map_eq_self fun d i => o (h.k.le i)
  obtain ⟨U', hU, hm⟩ : ∃ U' : OpenSubgroup X.F, U.toOpenSubgroup = U'.comap ρ h.c ∧ U'.toSubgroup = U.toSubgroup.map ρ := ⟨⟨U.toSubgroup.map ρ, (h.c.isClosedMap.isQuotientMap h.c h.s).isOpen_preimage.1 (show IsOpen ((U.toSubgroup.map ρ).comap ρ : Set Y.Q) from cm.symm ▸ U.isOpen)⟩,
    OpenSubgroup.toSubgroup_injective cm.symm, rfl⟩
  rw [hU]
  rw [← hm] at k
  obtain ⟨y, y0, a, m1, b, d⟩ := mem_of_twoPole_and_regular_forms_mem pa hp.out ok.2.2.2.2.2.1 ok.2.2.2.2.2.2.2.1 U' c.ds (fun a a0 m => let ⟨n, S, d, i, j⟩ := exists_places_and_divisor_of_fixed p1 hp.out ok U' a0 m; ⟨n, S, d, i, j, sum_divisor_orders_eq_zero p1 hp.out ok U' i j⟩)
    (towerRootForms D r (U'.comap ρ h.c)) (p0_GL h U') (fun z zl rg => by
      obtain ⟨f, -, f1, f2⟩ := zl
      obtain ⟨a, y, y1, y2, y3⟩ := M U' z ⟨⟨f, f1, f2⟩, fun W s k => rg W k.1 s k⟩
      by_cases y0 : y = 0
      · rw [← y3, show a = 0 from Subtype.ext (by simp [y2, y0]), map_zero]
        exact zero_mem _
      · exact ⟨y, y0, a, y1, y2, y3⟩) (fun i γ' ne => by simpa only [one_smul] using tw U' i 0 γ' 1 (by simpa using ne)) k
  exact ⟨a, d, b ▸ hasLogFormClassOfLayer_logDeriv c ku (p0_in h _) g0 rc y0 m1 fun i q => d ▸ logForm_notMem_formsRegularAt_cusp_iff c ds a0 b0 pa1 (p0_in h _) y0 m1 b i q⟩
end ProPGrothendieck.CurveTowers.W
