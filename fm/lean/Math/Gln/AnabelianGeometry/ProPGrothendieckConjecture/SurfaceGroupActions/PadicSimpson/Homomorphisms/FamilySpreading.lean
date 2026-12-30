import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.ComapRank

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g : ℕ} (S : NodalCurveWithGroup p Q g) {O : Subgroup Q}
theorem family_pi_one (v) : S.π v 1 = 1 := by simpa using S.mul v 1 (one_mem _) 1 (one_mem _)
theorem family_pi_inv (v) {a} (h : a ∈ S.X.PointwiseFixingSubgroup (S.M v)) : S.π v a⁻¹ = (S.π v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← S.mul v _ (inv_mem h) _ h, inv_mul_cancel, family_pi_one]
theorem family_pi_conj (v) {a s} (h : a ∈ S.X.PointwiseFixingSubgroup (S.M v)) (k : s ∈ S.X.PointwiseFixingSubgroup (S.M v)) : S.π v (a * s * a⁻¹) = S.π v a * S.π v s * (S.π v a)⁻¹ := by
  rw [S.mul v _ (mul_mem h k) _ (inv_mem h), S.mul v _ h _ k, family_pi_inv S v h]
theorem fx_M_le_fx_insert (v) : S.X.PointwiseFixingSubgroup (S.M v) ≤ S.X.PointwiseFixingSubgroup (insert S.t S.X.ConstantField₃) := Fx_le_Fx_of_subset (Set.insert_subset (S.curveCondition v).1 fun _ ⟨a, e⟩ => e ▸ (S.M v).algebraMap_mem a)
theorem conj_mem_J_iff_of_normal [hO : O.Normal] (v) {a} (h : a ∈ S.X.PointwiseFixingSubgroup (S.M v)) (s) : a * s * a⁻¹ ∈ S.J O v ↔ s ∈ S.J O v := by
  have e : a * s * a⁻¹ ∈ S.X.PointwiseFixingSubgroup (S.M v) ↔ s ∈ S.X.PointwiseFixingSubgroup (S.M v) := by rw [mul_mem_cancel_right (inv_mem h), mul_mem_cancel_left h]
  refine ⟨fun k => ⟨e.1 k.1, ?_⟩, fun k => ⟨e.2 k.1, ?_⟩⟩
  · have := hO.conj_mem _ k.2 (S.π v a)⁻¹
    rw [family_pi_conj S v h (e.1 k.1)] at this
    simpa [mul_assoc] using this
  · rw [family_pi_conj S v h k.1]; exact hO.conj_mem _ k.2 _
theorem lg_of_lf [hO : O.Normal] {G} (hG : S.IsLayerDualisingSection O G) (f v) {J : Subgroup S.X.Au} (hJ : (J : Set _) = S.J O v) : ChartFunctionCondition S.t S.B J (G f v) := by
  obtain ⟨a, b, c, d, e⟩ := hG.1 f v
  refine ⟨fun s hs => ?_, c, fun V w w' m => ?_⟩
  · have k : s ∈ S.J O v := hJ ▸ hs
    have := b s k.1
    rwa [show f * S.π v s = f * S.π v s * f⁻¹ * f by group, a _ (hO.conj_mem _ k.2 f)] at this
  · obtain ⟨m, rfl, rfl⟩ | ⟨m, n, -, rfl⟩ := m
    · exact (d V m _ rfl).1
    · rw [neg_mul]; exact neg_mem ((V.valuation_le_one_iff _).1 (e V m n).le)
theorem lf_zero₂ : S.IsLayerDualisingSection O 0 := by
  refine ⟨fun f v => ⟨fun _ _ => rfl, fun s _ => map_zero s, fun V _ => zero_mem V, fun V _ w e => ?_, fun V _ _ => by simp⟩, fun f i => ?_⟩
  · simp [e]
  · simp [NodalCurveWithGroup.rs, place_ev_zero (S.marking₂ _).1.1]
theorem family_spreads_from_representatives [hO : O.Normal] (hf : FieldNaturality) (hp : p ≠ 2) {n : ℕ} {f : Fin n → Q} {v : Fin n → Fin (S.r + 1)} (hR : AreVertexRepresentatives S O f v) {J : _ → Subgroup S.X.Au} (hJ : ∀ v, (J v : Set _) = S.J O v)
    {G} (hG : S.IsLayerDualisingSection O G) {η : ℝ} (l : Fin n → S.X.Au → ℂ_[p]) (hl : ∀ i, IsUnramifiedContinuousRep S.X S.t S.B (J (v i)) (fun s => !![1, l i s; 0, 1]) ∧ (∀ s ∈ J (v i), ‖l i s‖ ≤ η) ∧
      ∀ V ∈ S.X.PP S.t S.Bᶜ, cr S.X S.t 1 (l i) V = S.X.ev V (G (f i) (v i))) :
    ∃ m : Q → Fin (S.r + 1) → S.X.Au → ℂ_[p], (∀ i, ∀ s ∈ S.J O (v i), m (f i) (v i) s = l i s) ∧ ∀ f v, IsUnramifiedContinuousRep S.X S.t S.B (J v) (fun s => !![1, m f v s; 0, 1]) ∧
      (∀ V ∈ S.X.PP S.t S.Bᶜ, cr S.X S.t 1 (m f v) V = S.X.ev V (G f v)) ∧ ∀ s ∈ S.J O v, ‖m f v s‖ ≤ η ∧ (∀ o ∈ O, m (o * f) v s = m f v s) ∧
      ∀ a ∈ S.X.PointwiseFixingSubgroup (S.M v), m (f * S.π v a) v s = m f v (a * s * a⁻¹) := by
  have mem : ∀ v s, s ∈ J v ↔ s ∈ S.J O v := fun v s => by rw [← hJ]; rfl
  choose I hI o ho a ha e using fun f' v' => (hR f' v').exists
  have T : ∀ i, ∀ o' ∈ O, ∀ a' ∈ S.X.PointwiseFixingSubgroup (S.M (v i)), ∀ f', f' = o' * f i * S.π (v i) a' → ∀ s ∈ S.J O (v i),
      l (I f' (v i)) (a f' (v i) * s * (a f' (v i))⁻¹) = l i (a' * s * a'⁻¹) := by
    intro i o' ho' a' ha' f' e' s hs
    have e1 : I f' (v i) = i := (hR f' (v i)).unique ⟨hI _ _, _, ho _ _, _, ha _ _, e _ _⟩ ⟨rfl, _, ho', _, ha', e'⟩
    have e2 := e f' (v i)
    rw [e1] at e2 ⊢
    have k : a f' (v i) * a'⁻¹ ∈ S.J O (v i) := by
      refine ⟨mul_mem (ha _ _) (inv_mem ha'), ?_⟩
      rw [S.mul _ _ (ha _ _) _ (inv_mem ha'), family_pi_inv S _ ha']
      have := hO.conj_mem _ (mul_mem (inv_mem (ho f' (v i))) ho') (f i)⁻¹
      convert this using 1
      have e3 : S.π (v i) (a f' (v i)) = (o f' (v i) * f i)⁻¹ * (o' * f i * S.π (v i) a') := by rw [eq_inv_mul_iff_mul_eq, ← e2, e']
      rw [e3]; group
    rw [← map_conj_eq_of_rc_unipotent (hl i).1 ((mem _ _).2 k) ((mem _ _).2 ((conj_mem_J_iff_of_normal S _ ha' s).2 hs))]
    congr 1; group
  refine ⟨fun f' v' s => l (I f' v') (a f' v' * s * (a f' v')⁻¹), fun i s hs => ?_, fun f' v' => ?_⟩
  · simpa using T i 1 (one_mem _) 1 (one_mem _) (f i) (by simp [family_pi_one]) s hs
  have h1 := hI f' v'; have h2 := ho f' v'; have h3 := ha f' v'; have h4 := e f' v'
  have h5 := hl (I f' v')
  have h6 := T (I f' v')
  rw [h1] at h5 h6
  obtain ⟨r1, r2⟩ := rc_and_cr_conj_unipotent hf hp h5.1 (fx_M_le_fx_insert S _ h3) fun s => by rw [mem, mem, conj_mem_J_iff_of_normal S _ h3]
  refine ⟨r1, fun V hV => ?_, fun s hs => ⟨h5.2.1 _ ((mem _ _).2 ((conj_mem_J_iff_of_normal S _ h3 s).2 hs)), fun o' ho' => ?_, fun a' ha' => ?_⟩⟩
  · rw [r2 V hV, h5.2.2 _ (smul_mem_PP_of_mem_Fx_insert_Cs (fx_M_le_fx_insert S _ h3) hV), ← (hG.1 _ v').2.1 _ h3, ev_smul_apply_of_fixes_c hV.1 (mem_Fx_insert_Cs_iff.1 (fx_M_le_fx_insert S _ h3)).2 ((hG.1 _ v').2.2.1 V hV),
      ← (hG.1 _ v').1 _ h2, ← mul_assoc, ← h4]
  · exact h6 _ (mul_mem ho' h2) _ h3 _ (by rw [mul_assoc o', mul_assoc o', ← h4]) s hs
  · refine (h6 _ h2 _ (mul_mem h3 ha') _ (by rw [S.mul _ _ h3 _ ha', ← mul_assoc, ← h4]) s hs).trans ?_
    simp only [mul_inv_rev, mul_assoc]
variable (ev : PlaceValuesAndConjugacy) (km : KummerCocyclesFixedFields) (hv : CornerIsLogarithmicForm) (hp : p ≠ 2) [hO : O.Normal] {v : Fin (S.r + 1)} {J : Subgroup S.X.Au} (hJ : (J : Set _) = S.J O v) {G : Q → Fin (S.r + 1) → S.X.Ω} (hG : S.IsLayerDualisingSection O G) {f : Q}
  {m : S.X.Au → ℂ_[p]} (hm : IsUnramifiedContinuousRep S.X S.t S.B J fun s => !![1, m s; 0, 1]) (hc : ∀ V ∈ S.X.PP S.t S.Bᶜ, cr S.X S.t 1 m V = S.X.ev V (G f v))
omit hO in
include hJ in
theorem subgroup_le_fx_parameter : J ≤ S.X.PointwiseFixingSubgroup {S.t} := fun s hs => mem_Fx_singleton_iff.2 (mem_Fx_insert_Cs_iff.1 (fx_M_le_fx_insert S v (show s ∈ S.J O v from hJ ▸ hs).1)).1
include ev km hv hp hJ hG hm hc
theorem mk_or_eq_zero_of_stabilizes {s} (hs : s ∈ S.J O v) {V} (hV : IsPlaceTrivialOnConstants ℚ_[p] V) (e : s • V = V) : S.IsMarkedPlaceAtVertex v V ∨ m s = 0 := by
  have s1 := fx_M_le_fx_insert S v hs.1
  have s2 := mem_Fx_insert_Cs_iff.1 s1
  have s3 : s ∈ J := by rw [← hJ] at hs; exact hs
  have key : ∀ w w', IsParameterWithDlog S.t S.B V w w' → w ≠ 0 → s w = w → V.valuation (w' * G f v) < 1 → m s = 0 := by
    intro w w' pm w0 sw lt
    obtain ⟨r, rfl, hr⟩ := (km p S.X hp).1 w
    obtain ⟨x, hx, -⟩ := ((km p S.X hp).2.1 r w0 hr s (mem_Fx_insert_Cs_iff.2 ⟨sw, s2.2⟩)).1
    rw [unipotent_entry_eq_zC_mul_residue ev hv hp hm (subgroup_le_fx_parameter S hJ) S.fin.2 (lg_of_lf S hG f v hJ) hc pm hr s3 e hx, ev_eq_of_valuation_sub_c_lt_one hV (a := 0) (by simpa using lt)]
    simp
  have nc : ∀ a, S.t ≠ S.X.c a := fun a h => S.tr (isAlgebraic_Qb_iff_mem_Cs.2 ⟨a, h.symm⟩)
  by_cases h1 : S.t ∈ V
  · by_cases h2 : S.X.ev V S.t ∈ S.B
    · refine ((hG.1 f v).2.2.2.1 V ⟨hV, h1, h2⟩ _ rfl).2.imp_right fun lt => key _ _ (.inl ⟨⟨hV, h1, h2⟩, rfl, rfl⟩) (sub_ne_zero.2 (nc _)) ?_ lt
      rw [map_sub, s2.1, s2.2]
    · right
      simpa using congrFun (congrFun (hm.2.2.2.2.2.2 V ⟨hV, h1, h2⟩ s s1 e).2 0) 1
  · refine .inr (key _ _ (.inr ⟨hV, h1, rfl, rfl⟩) (inv_ne_zero (by simpa using nc 0)) (by rw [map_inv₀, s2.1]) ?_)
    rw [neg_mul, Valuation.map_neg]; exact (hG.1 f v).2.2.2.2 V hV h1
theorem eq_zC_mul_rs_of_km {b} (hb : S.vx b = v) {s} (hs : s ∈ S.J O v) (e : s • S.P b = S.P b) {a : ℤ_[p]}
    (ha : ∀ r : ℕ → S.X.Ω, r 0 = S.t - S.X.c (S.X.ev (S.P b) S.t) → (∀ m, r (m + 1) ^ p = r m) → S.X.Km r s (S.e b * a)) : m s = zC p (S.u v * a) * S.rs G f b := by
  obtain ⟨r, r0, hr⟩ := (km p S.X hp).1 (S.t - S.X.c (S.X.ev (S.P b) S.t))
  have s3 : s ∈ J := by rw [← hJ] at hs; exact hs
  rw [unipotent_entry_eq_zC_mul_residue ev hv hp hm (subgroup_le_fx_parameter S hJ) S.fin.2 (lg_of_lf S hG f v hJ) hc (.inl ⟨(S.marking₂ b).1, r0, rfl⟩) hr s3 e (ha r r0 hr), NodalCurveWithGroup.rs, r0, hb, ← mul_assoc]
  congr 1
  rw [← map_natCast (zC p), ← map_mul, ← map_mul]
  congr 1
  linear_combination (-(S.e b : ℤ_[p]) * a) * (S.u v).mul_inv
end
theorem zero_add_conj_of_zc {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c) :
    c 1 = 0 ∧ (∀ a ∈ O, ∀ b ∈ O, c (a * b) = c a + c b) ∧ ∀ a ∈ O, ∀ b ∈ O, c (a * b * a⁻¹) = c b := by
  have e : ∀ a ∈ O, ∀ b ∈ O, c (a * b) = c a + c b := fun a ha b hb => by simpa using (h.2.2.2 a ha b hb).2
  have z : c 1 = 0 := by simpa using e 1 (one_mem _) 1 (one_mem _)
  refine ⟨z, e, fun a ha b hb => ?_⟩
  have := e a ha _ (inv_mem ha)
  rw [mul_inv_cancel, z] at this
  rw [e _ (mul_mem ha hb) _ (inv_mem ha), e _ ha _ hb]; linear_combination -this
theorem lp_fb' : W0 → KummerCocyclesFixedFields → InertiaGeneration → InertiaAtMarkedPoints → HomomorphismsWithGivenValues → LayerRepresentations → CornerRules → CornerIsLinearForm → FieldNaturality → CornerIsLogarithmicForm → FV → SecondAuxiliaryReduction → CocycleSpanRankAndBound := by
  intro w km _ iy hm sb cr' _ hf hv fv mv p _ _ hp
  obtain ⟨_, iy⟩ := iy p hp; obtain ⟨_, hm⟩ := hm p hp; obtain ⟨_, sb⟩ := sb p hp; obtain ⟨_, mv⟩ := mv p hp
  refine ⟨p ^ 9, fun Q _ _ _ _ _ g h S O x h1 h2 h3 => ?_⟩
  replace iy := iy Q g h S O x h1 h2 h3
  replace sb := sb Q g h S O x h1 h2 h3
  obtain ⟨hm1, hm2, -⟩ := hm Q g h S O x h1 h2 h3
  obtain ⟨mv1, n, f, v, γ, L, K, hL, hR, hK, hn⟩ := mv Q g h S O x h1 h2 h3
  have ev := w.ev
  have hO : O.toSubgroup.Normal := O.isNormal'
  generalize (fun i => (x i : Q)) = y at *
  have mem : ∀ v s, s ∈ S.X.PointwiseFixingSubgroup (L v) ↔ s ∈ S.J O.toSubgroup v := fun v s => by rw [← (hL v).1]; rfl
  have rc : ∀ α f v, IsUnramifiedContinuousRep S.X S.t S.B (S.X.PointwiseFixingSubgroup (L v)) fun s => !![1, NodalCurveWithGroup.hm (p := p) O.toSubgroup y α (f * S.π v s * f⁻¹); 0, 1] := by
    intro α f v
    obtain ⟨L', -, e, -, -, k⟩ := sb v O le_rfl
    obtain ⟨z1, z2, -⟩ := zero_add_conj_of_zc (hm1 α).1
    rw [show S.X.PointwiseFixingSubgroup (L v) = S.X.PointwiseFixingSubgroup L' from SetLike.coe_injective ((hL v).1.trans e.symm)]
    refine (k 2 (fun a => !![1, NodalCurveWithGroup.hm (p := p) O.toSubgroup y α a; 0, 1]) f ?_ (by simp [z1, Matrix.one_fin_two]) fun a ha b hb => ?_).1
    · refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
      fin_cases i <;> fin_cases j
      exacts [continuousOn_const, (hm1 α).1.2.1, continuousOn_const, continuousOn_const]
    · simp [z2 a ha b hb, add_comm]
  have r0 : ∀ v, IsUnramifiedContinuousRep S.X S.t S.B (S.X.PointwiseFixingSubgroup (L v)) (n := 0) 1 := fun v => by
    obtain ⟨a, b, c, -, -, d, e⟩ := rc 0 1 v
    refine ⟨a, b, c, rfl, fun _ _ _ _ => Subsingleton.elim _ _, fun ε he => ?_, fun V hV s hs k => ⟨(e V hV s hs k).1, rfl⟩⟩
    obtain ⟨T, a, b⟩ := d ε he
    exact ⟨T, a, fun s hs => ⟨(b s hs).1, fun i => i.elim0⟩⟩
  have le := fun v => subgroup_le_fx_parameter S (hL v).1
  have fv' := fun v => fv p S.X hp S.t S.B (L v) (γ v) (mem_of_gn_of_fx_le ev hp (hL v).2 (le v)) S.fin.2 (hL v).2 (r0 v)
  have glue : ∀ G (η : ℝ) (l : Fin n → S.X.Au → ℂ_[p]), 0 ≤ η → S.IsLayerDualisingSection O.toSubgroup G → (∀ i, IsUnramifiedContinuousRep S.X S.t S.B (S.X.PointwiseFixingSubgroup (L (v i))) (fun s => !![1, l i s; 0, 1]) ∧ (∀ s ∈ S.X.PointwiseFixingSubgroup (L (v i)), ‖l i s‖ ≤ η) ∧
      ∀ V ∈ S.X.PP S.t S.Bᶜ, cr S.X S.t 1 (l i) V = S.X.ev V (G (f i) (v i))) → ∃ α, ‖α‖ ≤ η ∧ S.CornerEqualsForm O.toSubgroup y G α ∧
      ∀ i, ∀ s ∈ S.X.PointwiseFixingSubgroup (L (v i)), NodalCurveWithGroup.hm O.toSubgroup y α (f i * S.π (v i) s * (f i)⁻¹) = l i s := by
    intro G η l h0 hG hl
    obtain ⟨m, m1, m2⟩ := family_spreads_from_representatives S hf hp hR (fun v => (hL v).1) hG l hl
    obtain ⟨α, a1, a2⟩ := mv1 m η h0 (fun f v => ⟨gm_norm_le_of_rc_unipotent (m2 f v).1, fun s hs => ⟨((m2 f v).2.2 s hs).1, fun s' hs' => map_mul_eq_add_of_rc_unipotent (m2 f v).1 ((mem _ _).2 hs) ((mem _ _).2 hs'),
      ((m2 f v).2.2 s hs).2.1, ((m2 f v).2.2 s hs).2.2, fun V hV e => mk_or_eq_zero_of_stabilizes S ev km hv hp (hL v).1 hG (m2 f v).1 (m2 f v).2.1 hs hV e⟩⟩) fun f i s hs s' hs' e e0 e' => by
        obtain ⟨a, a1, a2⟩ := (iy (i, false)).2.2 s hs.1 e
        obtain ⟨b, b1, b2⟩ := (iy (i, true)).2.2 s' hs'.1 e'
        rw [eq_zC_mul_rs_of_km S ev km hv hp (hL _).1 hG (m2 _ _).1 (m2 _ _).2.1 rfl hs e a2, eq_zC_mul_rs_of_km S ev km hv hp (hL _).1 hG (m2 _ _).1 (m2 _ _).2.1 rfl hs' e' b2]
        have c := S.edge i (.ofAdd (S.u (S.vx (i, false)) * a))
        rw [← a1, e0, b1, ← map_mul, ← map_one (S.y (i, true))] at c
        have d : (S.u (S.vx (i, true)) * b : ℤ_[p]) + S.u (S.vx (i, false)) * a = 0 := congrArg Multiplicative.toAdd ((S.marking₂ _).2.2.1 c)
        rw [eq_neg_of_add_eq_zero_left d, map_neg, eq_neg_of_add_eq_zero_left (hG.2 f i)]; ring
    refine ⟨α, a1, fun f v V hV => ?_, fun i s hs => by rw [a2 _ _ s ((mem _ _).1 hs), m1 i s ((mem _ _).1 hs)]⟩
    rw [← (m2 f v).2.1 V hV]
    exact cr_congr_on_subgroup cr' hp (r0 v) (fun s hs => ⟨rfl, a2 f v s ((mem _ _).1 hs)⟩) hV
  refine ⟨?_, fun G η hG hN => ?_⟩
  swap
  · obtain ⟨V, hV, -⟩ := exists_place_valuation_eq_one ev hp S.tr S.fin.1 one_ne_zero
    obtain ⟨b, -, hb⟩ := hN 1 0 V hV
    choose l hl using fun i => (fv' (v i)).1 (G (f i) (v i)) η (lg_of_lf S hG _ _ (hL _).1) fun V hV => by simpa using hN (f i) (v i) V hV
    obtain ⟨α, a, b, -⟩ := glue G _ l (mul_nonneg (by positivity) (le_trans (by positivity) hb)) hG hl
    exact ⟨α, a, b⟩
  choose e e1 e2 using fun v => (fv' v).2
  have cm : ∀ f v, ∀ s ∈ S.X.PointwiseFixingSubgroup (L v), f * S.π v s * f⁻¹ ∈ O.toSubgroup := fun f v s hs => hO.conj_mem _ ((mem _ _).1 hs).2 f
  have z0 : ∀ a ∈ O.toSubgroup, NodalCurveWithGroup.hm (p := p) O.toSubgroup y 0 a = 0 := fun a ha => by simpa using ((hm1 0).2.2 a ha).1
  let Φ : (Ix h → ℂ_[p]) →ₗ[ℂ_[p]] ∀ i, S.X.PointwiseFixingSubgroup (L (v i)) → ℂ_[p] :=
    { toFun := fun α i s => NodalCurveWithGroup.hm O.toSubgroup y α (f i * S.π (v i) s * (f i)⁻¹)
      map_add' := fun α β => by ext i s; simpa using ((hm1 α).2.2 _ (cm _ _ _ s.2)).2 1 β
      map_smul' := fun u α => by ext i s; simpa [z0 _ (cm _ _ _ s.2)] using ((hm1 α).2.2 _ (cm _ _ _ s.2)).2 u 0 }
  let Ψ : (∀ i, Fin (γ (v i)) → ℂ_[p]) →ₗ[ℂ_[p]] ∀ i, S.X.PointwiseFixingSubgroup (L (v i)) → ℂ_[p] :=
    { toFun := fun a i s => ∑ j, a i j * e (v i) j s
      map_add' := fun a b => by ext i s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun u a => by ext i s; simp [Finset.mul_sum, mul_assoc] }
  have inj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun a ha => funext fun i => funext (Fintype.linearIndependent_iff.1 (e1 (v i)) (a i) ?_)
    ext s; simpa [Ψ] using congrFun (congrFun ha i) s
  have sp : ∀ α β, Φ α = Φ β → ∀ f v, ∀ s ∈ S.J O.toSubgroup v, NodalCurveWithGroup.hm O.toSubgroup y α (f * S.π v s * f⁻¹) = NodalCurveWithGroup.hm O.toSubgroup y β (f * S.π v s * f⁻¹) := by
    intro α β k f' v' s hs
    obtain ⟨i, rfl, o, ho, a, ha, rfl⟩ := (hR f' v').exists
    have c := (mem _ _).2 ((conj_mem_J_iff_of_normal S _ ha s).2 hs)
    rw [show o * f i * S.π (v i) a * S.π (v i) s * (o * f i * S.π (v i) a)⁻¹ = o * (f i * S.π (v i) (a * s * a⁻¹) * (f i)⁻¹) * o⁻¹ by rw [family_pi_conj S _ ha hs.1]; group,
      (zero_add_conj_of_zc (hm1 α).1).2.2 _ ho _ (cm _ _ _ c), (zero_add_conj_of_zc (hm1 β).1).2.2 _ ho _ (cm _ _ _ c)]
    exact congrFun (congrFun k i) ⟨_, c⟩
  have on : ∀ a, ∃ α, S.CornerEqualsForm O.toSubgroup y 0 α ∧ Φ α = Ψ a := by
    intro a
    have k := fun i => (e2 (v i) fun s => ∑ j, a i j * e (v i) j s).2 ⟨a i, fun _ _ => rfl⟩
    choose η hη using fun i => bounded_of_rc_unipotent ev hp (k i).1 (le _)
    obtain ⟨α, -, b, c⟩ := glue 0 ‖η‖ _ (norm_nonneg _) (lf_zero₂ S) fun i => ⟨(k i).1, fun s hs => (hη i s hs).trans ((le_abs_self _).trans (norm_le_pi_norm η i)),
      fun V hV => by rw [(k i).2 V hV]; simp [place_ev_zero hV.1]⟩
    exact ⟨α, b, funext fun i => funext fun s => c i s s.2⟩
  have kr : LinearMap.ker Φ = K := by
    ext α
    rw [hK]
    refine ⟨fun k f v s hs => ?_, fun k => funext fun i => funext fun s => k _ _ _ ((mem _ _).1 s.2)⟩
    rw [sp α 0 (by rw [map_zero]; exact k) f v s hs, z0 _ (cm _ _ _ ((mem _ _).2 hs))]
  have fl : S.CocycleValueSpan O.toSubgroup y 1 = (LinearMap.range Ψ).comap Φ := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun α ⟨a, ha⟩ => Submodule.subset_span ⟨1, _, (hm1 α).1, by ext; simp, (hm1 α).2.1, fun f v V hV => ?_⟩
    · rintro α ⟨ψ, c, c1, c2, c3, c4⟩
      have u := hm2 ψ c 1 _ c1 (hm1 α).1 (by rw [c2]; ext; simp) (by rw [c3, (hm1 α).2.1])
      choose a ha using fun i => (e2 (v i) _).1 ⟨rc α (f i) (v i), fun V hV => by
        rw [← c4 (f i) (v i) V hV]
        exact cr_congr_on_subgroup cr' hp (r0 _) (fun s hs => ⟨(u _ (cm _ _ _ hs)).1.symm, (u _ (cm _ _ _ hs)).2.symm⟩) hV⟩
      exact ⟨a, funext fun i => funext fun s => (ha i s s.2).symm⟩
    · obtain ⟨β, b1, b2⟩ := on a
      have := b1 f v V hV
      rw [Pi.zero_apply, Pi.zero_apply, place_ev_zero hV.1, coe_Qb_eq_algebraMap, map_zero] at this
      rw [← this]
      exact cr_congr_on_subgroup cr' hp (r0 v) (fun s hs => ⟨rfl, sp α β (by rw [b2, ha]) f v s ((mem _ _).1 hs)⟩) hV
  rw [fl, finrank_comap_range_eq_ker_add Φ Ψ inj (by rintro _ ⟨a, rfl⟩; exact (on a).imp fun _ k => k.2), kr, Module.finrank_pi_fintype]
  simpa using hn
end ProPGrothendieck.PadicSimpsonCocycles
