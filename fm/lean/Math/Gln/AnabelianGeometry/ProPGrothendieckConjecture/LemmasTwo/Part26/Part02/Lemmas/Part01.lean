import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part25
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part24
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂ LocalGaloisTower section12_lemma19 section12_lemma24 tower_isAlgebraic_adjoin_transcendental)
open ProPGrothendieck.CurveTowers.T.B (InertialCentralizer InertialCentralizerPResidual discComap)
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.T.B (b1_sh Sm_of_Sm_map disc_discComap b1_cm inertialCentralizerPResidual_le smul_add_mem_disc_ring_and_uniformizer b1_tr b1_rw exists_algebraMap_eq_of_isAlgebraic₄ b1_im)
variable {p : ℕ} [hp : Fact p.Prime]
theorem b1_nr {u x : Qb p} (h : ‖u - x‖ < 1) (o : ‖x‖ = 1) : ‖u‖ = 1 := by
  rw [← sub_add_cancel u x, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [o]; exact h.ne), o, max_eq_right h.le]
theorem exists_tame_map_on_local_tower (st : ST) {X : Fr p} {N Φ c} {H : OpenSubgroup X.P} (ph : IsTameInertialTrivialOnProP X N Φ c) (hH : ∀ d ∈ H, c d ∈ H) {w D n} {b : Qb p} {I : Subgroup X.P} {B : IntermediateField ℚ_[p] (Qb p)} (hI : I = X.TowerInertiaSet w) (nB : Normal ℚ_[p] B)
    (l : Lc X w D (ProPQuotientKernel p H.toSubgroup.normalCore) I (InertialCentralizingMaps X N (ProPQuotientKernel p H.toSubgroup.normalCore) B)) {S' g} (hw : ∀ a, w (X.T.af g (Φ a)) = w a) (pn : ¬ p ∣ n) (bN : b • l.ι S' ∈ N) (tu : RotatesByRootOfOrder X Φ b n) :
    ∃ (φ : RingAut l.T.KK) (c' : MulAut l.Y.Q) (ω₀ : Qb p), (∀ a, l.ι (φ a) = X.T.af g (Φ (l.ι a))) ∧ (∀ d d' : I, d'.1 = g * c d * g⁻¹ → l.π d' = c' (l.π d)) ∧ IsPrimitiveRoot ω₀ n ∧ ‖ω₀‖ = 1 ∧ L.ActsOnGroupBy l.T l.v l.Γ φ c' ∧
      ∀ j : ℕ, (φ ^ j) (algebraMap _ _ ω₀) = algebraMap _ _ ω₀ ∧ ∃ u : Qb p, (φ ^ j) S' = u • S' ∧ ‖u - ω₀⁻¹ ^ j‖ < 1 := by
  obtain ⟨b', ω₀, f2, f3, f4⟩ := tu
  obtain ⟨md, ⟨a1, a2, a3, -⟩, te, -⟩ := id ph
  obtain ⟨-, o2, o3, o4, o5⟩ := l.ok
  have : Finite (X.P ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen
  have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have i : Function.Injective l.ι := l.ι.injective
  have hv := fun a => (o4 a).2.1
  have mI (d) : d ∈ I ↔ d ∈ X.TowerInertiaSet w := Set.ext_iff.1 hI d
  obtain ⟨Ψ, eΨ⟩ : ∃ Ψ, Ψ = X.T.af g * Φ := ⟨_, rfl⟩
  obtain ⟨κ, eκ⟩ : ∃ κ, κ = MulAut.conj g * c := ⟨_, rfl⟩
  have q0 (d) : κ d = g * c d * g⁻¹ := by rw [eκ]; rfl
  have q1 (d) : Ψ * X.T.af d = X.T.af (κ d) * Ψ := by rw [eΨ, q0, mul_assoc, a3, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel_right]
  have q2 (a) : Ψ a = X.T.af g (Φ a) := by rw [eΨ]; rfl
  have q3 := map_mem_proPQuotientKernel_iff (κ := κ) (K := H.toSubgroup.normalCore) ((((continuous_const_mul g).comp a2).mul_const g⁻¹).congr fun d => (q0 d).symm) fun d => by
    rw [q0, H.toSubgroup.normalCore_normal.mem_comm_iff, inv_mul_cancel_left]; exact map_mem_normalCore_iff hH d
  have q4 (d) : κ d ∈ I ↔ d ∈ I := by
    rw [mI, mI]
    exact Ψ.surjective.forall.trans (forall_congr' fun a => by rw [b1_ap q1, ← map_sub, q2, q2, hw, hw])
  have q5 : ∀ a ∈ N, Ψ a = a := fun a m => by rw [q2, a1 a m, (tower_mem_fixedField_top_iff X.T a).1 (md.2.2.1.le (subset_adjoin _ _ m))]
  obtain ⟨γ, q6⟩ := b1_g fun x => q5 _ (b1_q md x)
  obtain ⟨φ, q7⟩ := b1_res l.ι Ψ (o3 ▸ map_mem_fixedField_iff_of_map_mem_iff q1 q3)
  have fI (a) : (∀ d, l.T.af d a = a) ↔ l.ι a ∈ fx (Qb p) X.T.af I := o2.forall.trans (by rw [tower_mem_fixedField_iff]; exact ⟨fun h d m => ((o4 a).1 ⟨d, m⟩).symm.trans (congrArg _ (h _)), fun h u => i (((o4 a).1 u).trans (h u u.2))⟩)
  obtain ⟨c', q8⟩ := exists_mulAut_of_preserves_fixedField l.T.inj l.T.lin.2 φ fun a => by rw [fI, fI, q7, map_mem_fixedField_iff_of_map_mem_iff q1 q4]
  have q9 (x) : φ (algebraMap _ _ x) = algebraMap _ _ (γ x) := i (by rw [q7, l.ι.commutes, l.ι.commutes, q6])
  have tg (e : padicAbsGaloisGroup p) (x) (h : CurveTowers.R.PadicElementCondition (e x)) : CurveTowers.R.PadicElementCondition x := h.imp fun m o => ⟨o.1, e.injective (by rw [map_pow, o.2])⟩
  have nm := (show L.ActsOnGroupBy l.T l.v l.Γ φ c' from ⟨continuous_of_isLocallyConstant_action l.T.inj l.T.lin.2 _ (φ.surjective.forall.2 fun a => by simpa only [← q8, Function.comp_def] using (isLocallyConstant_orbit_map₂ l.T.lin.2 a).comp φ), fun d => RingEquiv.ext (q8 d),
    fun a => by rw [hv, q7, q2, hw, hv], fun a k o => by
      obtain ⟨x, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic₄ (k := Qb p) (IsAlgebraic.of_pow (pow_pos hp.out.pos k) (o ▸ isAlgebraic_one))
      exact i (by rw [q7, l.ι.commutes, q2, map_pPowerRootOfUnity_eq_self st ph x k ((algebraMap _ l.T.KK).injective (by rw [map_pow, o, map_one])), X.T.lin.1]), fun σ m => by
      obtain ⟨τ, ⟨z1, z2, z3⟩, e⟩ := (o5 σ).1 m
      refine (o5 _).2 ⟨Ψ * τ * Ψ⁻¹, ⟨fun a m => ?_, γ.surjective.forall.2 fun x m => ?_, κ.surjective.forall.2 fun d => (z3 d).elim fun k o => ⟨_, (q3 k).2 o.1, ?_⟩⟩, φ.surjective.forall.2 fun a => ?_⟩
      · rw [← q5 a m, ← RingAut.mul_apply, inv_mul_cancel_right, RingAut.mul_apply, z1 a m]
      · rw [← q6, ← RingAut.mul_apply, inv_mul_cancel_right, RingAut.mul_apply, z2 x (m.imp (fun m => normal_iff_forall_map_le'.1 nB γ.symm ⟨_, m, γ.symm_apply_apply x⟩) (tg γ x))]
      · rw [← map_mul, eq_mul_inv_of_mul_eq (q1 d).symm, eq_mul_inv_of_mul_eq (q1 _).symm, eq_mul_inv_of_mul_eq o.2.symm]; group
      · rw [← RingAut.mul_apply, inv_mul_cancel_right, q7, ← RingAut.mul_apply, inv_mul_cancel_right, RingAut.mul_apply, q7, e, RingAut.mul_apply], γ, q9⟩)
  have n0 : n ≠ 0 := fun o => pn (o ▸ dvd_zero p)
  have w1 : ‖ω₀‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [← norm_pow, f3.pow_eq_one, norm_one])
  have b1 := b1_nr f4 w1
  obtain ⟨b2, b0⟩ := div_ne_zero_iff.1 (norm_pos_iff.1 (one_pos.trans_eq b1.symm))
  have w2 : γ ω₀ = ω₀ := (algebraMap _ X.T.KK).injective (by
    rw [← q6, q2, te _ ⟨n.totient, (Nat.totient_pos.2 n0.bot_lt).ne', by rw [pow_eq_pow_mod _ f3.pow_eq_one, Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 pn), ← pow_eq_pow_mod _ f3.pow_eq_one, pow_one]⟩, X.T.lin.1])
  have w3 : φ S' = (b' / b)⁻¹ • S' := i (by
    rw [q7, map_smul, inv_div, div_eq_inv_mul, mul_smul, ← q5 _ bN, Algebra.smul_def b, map_mul, q2 (algebraMap _ _ b), f2, X.T.lin.1, ← Algebra.smul_def, inv_smul_smul₀ b2])
  have w4 (j : ℕ) : (φ ^ j) (algebraMap _ _ ω₀) = algebraMap _ _ ω₀ ∧ ∃ u : Qb p, (φ ^ j) S' = u • S' ∧ ‖u - ω₀⁻¹ ^ j‖ < 1 := by
    induction j with
    | zero => exact ⟨rfl, 1, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨e, u, u1, u2⟩ := ih
      rw [pow_succ', RingAut.mul_apply, RingAut.mul_apply, e, q9, w2, u1, Algebra.smul_def, map_mul, q9, w3, ← Algebra.smul_def, smul_smul]
      refine ⟨rfl, _, rfl, ?_⟩
      have := norm_pos_iff.1 (one_pos.trans_eq w1.symm)
      rw [show γ u * (b' / b)⁻¹ - ω₀⁻¹ ^ (j + 1) = (γ (u - ω₀⁻¹ ^ j) + (b' / b - ω₀) * -ω₀⁻¹ ^ (j + 1)) / (b' / b) by rw [map_sub, map_pow, map_inv₀, w2, pow_succ]; field_simp; ring, norm_div, b1, div_one]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((isom_bar γ _).trans_lt u2) (by simpa [w1] using f4))
  exact ⟨φ, c', ω₀, fun a => (q7 a).trans (q2 _), fun d d' e => l.T.inj (RingEquiv.ext (φ.surjective.forall.2 fun a => i (by rw [← q8, (o4 _).1, q7, q7, (o4 _).1, e, ← q0, b1_ap q1]))), f3, w1, nm, w4⟩
theorem exists_translated_discs {Y : T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {Γ} {φ : RingAut T.KK} {c : MulAut Y.Q} (nm : ∀ j : ℕ, L.ActsOnGroupBy T v Γ (φ ^ j) (c ^ j)) {S' W} {ω₀ : Qb p}
    (na : IsNonarchimedean v) (vc : ∀ a : Qb p, v (algebraMap _ _ a) = ‖a‖) (dx' : D S' = 1) (v1 : v S' = 1) (co : CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D W (S' - 1)) (w1 : ‖ω₀‖ = 1)
    (w4 : ∀ j : ℕ, (φ ^ j) (algebraMap _ _ ω₀) = algebraMap _ _ ω₀ ∧ ∃ u : Qb p, (φ ^ j) S' = u • S' ∧ ‖u - ω₀⁻¹ ^ j‖ < 1) : ∃ V : ℕ → ResidueDisc₂ T.KK, (∀ j, (φ ^ j : RingAut _) '' CurveTowers.T.L.LocalDiscRegularFunctions T (V j) = CurveTowers.T.L.LocalDiscRegularFunctions T W) ∧
      (∀ j a, a ∈ (V j).A ↔ (φ ^ j) a ∈ W.A) ∧ ∀ j, CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D (V j) (S' - algebraMap _ _ (ω₀⁻¹ ^ j)) ∧ v ((φ ^ j) S' - ω₀⁻¹ ^ j • S') < 1 := by
  choose V k1 k2 k3 using fun j => b1_mv (nm j) dx' co
  have k4 (j : ℕ) : CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D (V j) (S' - algebraMap _ _ (ω₀⁻¹ ^ j)) ∧ v ((φ ^ j) S' - ω₀⁻¹ ^ j • S') < 1 := by
    obtain ⟨e, u, u1, u2⟩ := w4 j
    obtain ⟨-, -, ab, -, -, δ, e'⟩ := nm j
    obtain ⟨u, rfl⟩ := δ.surjective u
    have u3 : ‖u - ω₀⁻¹ ^ j‖ < 1 := by rwa [← isom_bar δ, map_sub, map_pow, map_inv₀, (algebraMap (Qb p) T.KK).injective ((e' _).symm.trans e)]
    have u4 : S' - algebraMap _ _ (ω₀⁻¹ ^ j) = u • (φ ^ j).symm (S' - 1) + algebraMap _ _ (u - ω₀⁻¹ ^ j) := (φ ^ j).injective (by
      simp only [Algebra.smul_def, map_sub (φ ^ j), map_add, map_mul, RingEquiv.apply_symm_apply, u1, e' u, map_sub (algebraMap (Qb p) T.KK)]; ring)
    have d0 : D ((φ ^ j).symm (S' - 1)) ≠ 0 := fun z => by
      have := congrArg D u4
      rw [map_sub, map_add, D.map_smul, z, dx', D.map_algebraMap, D.map_algebraMap] at this
      simp at this
    obtain ⟨y1, y2⟩ := smul_add_mem_disc_ring_and_uniformizer vc (k1 j).dk (b1_nr u3 (by simp [w1])) u3 u4
    exact ⟨⟨CurveTowers.T.B.disc_reparametrization_holds p _ _ _ _ Y.odd na vc _ (tower_isAlgebraic_adjoin_transcendental _ (b1_tr d0)) d0 _ _ y1 (k1 j).dk y2, (k1 j).ur⟩, by rwa [u1, ← sub_smul, abv_smul_eq_norm_mul vc, v1, mul_one]⟩
  exact ⟨V, k2, k3, k4⟩
set_option maxHeartbeats 800000 in
theorem b1_of (st : ST) (sm : H.InertiaFieldSmooth) (lt : LocalTowerFormsPass) : B1 := by
  classical
  intro p hp X ζ N Φ c H hζ ph hH w D S b n I B mq hI fB nB l S' g rfl hw
  obtain ⟨l1, -⟩ := (lt p X ζ N Φ c H hζ ph hH w D _ b n I B mq hI fB nB).2 l
  obtain ⟨gs, dx, pn, bN, tu, -, U, W, iU, cU, lq, s0, dk, B₀, hB₀⟩ := mq
  have md := ph.1
  obtain ⟨-, o2, o3, o4, o5⟩ := l.ok
  have : Finite (X.P ⧸ H.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ H.isOpen
  have : H.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let C : OpenSubgroup X.P := ⟨H.toSubgroup.normalCore, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.toSubgroup.normalCore_isClosed H.isClosed)⟩
  have hι := o3.trans (congrArg _ ((st p X U).2.1 C cU lq))
  have fK (a) := (tower_mem_fixedField_iff X.T _ _).1 (o3.le ⟨a, rfl⟩ : l.ι a ∈ _)
  obtain ⟨s⟩ := (st p X U).1
  obtain ⟨af, t1, t2, t3, t4, t5, fl, ur⟩ := b1_tw hι s
  obtain ⟨G, N₁, n1, n2, n3, n4, n5⟩ := exists_normal_form_of_layer hι md
  let R : BranchedGaloisCover (Qb p) s.Y.Q := ⟨l.T.KK, af, t1, t2, t3, t4⟩
  have sr := s.ok.2.1
  have i : Function.Injective l.ι := l.ι.injective
  have hv := fun a => (o4 a).2.1
  have hD := fun a => (o4 a).2.2
  have fT (a) : a ∈ fx (Qb p) af ⊤ ↔ l.ι a ∈ fx (Qb p) X.T.af U := (tower_mem_fixedField_top_iff R a).trans (sr.forall.trans (by rw [tower_mem_fixedField_iff]; exact ⟨fun h d m => (t5 ⟨d, m⟩ a).symm.trans (congrArg _ (h _)), fun h u => i ((t5 u a).trans (h u u.2))⟩))
  have mT : (fx (Qb p) af ⊤).map l.ι = fx (Qb p) X.T.af U := le_antisymm (map_le_iff_le_comap.2 fun a => (fT a).1) fun a m => let ⟨b, e⟩ := exists_preimage_of_mem_fixedField hι m; ⟨b, (fT b).2 (e ▸ m), e⟩
  have md' : A.P.IsModelSubfield R N₁ := ⟨⟨G, n1⟩, map_injective l.ι (n3.trans mT.symm), n4⟩
  have na : IsNonarchimedean l.v := fun a b => by rw [hv, hv, hv, map_add]; exact gs.1.1 _ _
  have vc : ∀ a : Qb p, l.v (algebraMap _ _ a) = ‖a‖ := fun a => by rw [hv, l.ι.commutes, gs.1.2]
  have dx' : l.D' S' = 1 := i (by rw [hD, dx, map_one])
  have v1 : l.v S' = 1 := by simpa [hv] using gs.2 0
  have mI (d) : d ∈ I ↔ d ∈ X.TowerInertiaSet w := Set.ext_iff.1 hI d
  have va : ∀ d a, l.v (l.T.af d a) = l.v a := o2.forall.2 fun d a => by
    obtain ⟨-, -, -, -, de, -⟩ := sm p X w _ gs
    rw [hv, hv, (o4 a).1]; exact de ((mI d).1 d.2) _
  have tp (d : I) : l.T.af (l.π d) = af (s.r ⟨d, iU ((mI d).1 d.2)⟩) := RingEquiv.ext fun a => i (by rw [(o4 a).1, t5])
  rw [← map_one l.ι, ← map_sub, ← mT] at s0 dk
  have s1 := Sm_of_Sm_map hv hD s0
  have d1 := disc_discComap hv hD dk
  obtain ⟨⟨J, j1, -⟩, -⟩ := CurveTowers.T.K.lu_holds₂ p s.Y R l.v l.D' ζ ⊤ _ na vc hζ s1
  have fJ : fx (Qb p) R.af (J ⊔ ⊥) = fx (Qb p) l.T.af ⊤ := SetLike.ext fun a => by
    rw [sup_bot_eq, tower_mem_fixedField_iff R, section12_lemma24]
    refine ⟨fun h => o2.forall.2 fun d => tp d ▸ h _ (j1.ge (show ∀ a, _ → l.v (af _ a - a) < 1 from tp d ▸ l1 _)), fun h => sr.forall.2 fun u m => i ((t5 u a).trans ?_)⟩
    obtain ⟨d, d1, d2⟩ := exists_inertial_inv_mul_mem X.T w gs.1.1 ((MulAction.stabilizer _ (l.ι a)).comap X.T.af) (X.T.lin.2 _) u fun x o q => by
      obtain ⟨x, rfl⟩ : ∃ y, l.ι y = x := o3.ge (T1.H.tower_fixedField_antitone₂ (fK a) o)
      rw [← t5, ← map_sub, ← hv]
      exact j1.le m x (by rwa [hv])
    rw [← mul_inv_cancel_left d u, T1.H.tower_action_mul_apply, show X.T.af (d⁻¹ * u) (l.ι a) = _ from d2, ← (o4 a).1 ⟨d, (mI d).2 d1⟩, h]
  have ah {Q} (h : CurveTowers.T.B.ForAllUnbranchedDiscData Q) := h p s.Y R l.v l.D' ζ ⊤ _ na vc hζ s1 ⊥ J _ bot_le isClosed_singleton inferInstance (j1.trans (Set.inter_univ _).symm) d1 fun V z d _ o => ur V d z.1 o
  obtain ⟨s2, W', dk', le⟩ := ah (CurveTowers.T.B.layerCount_of' CurveTowers.T.K.lu_holds₂ CurveTowers.T.B.h0_of CurveTowers.T.B.h1_of)
  have hu := ah (CurveTowers.T.B.section02_lemma4 CurveTowers.T.K.lu_holds₂)
  have zk := CurveTowers.T.B.inertialCentralizerLemma_holds p s.Y R N₁ md'
  have s3 : IsSmoothWithCoordinate l.v l.D' (fx _ l.T.af ⊤) S' := by simpa using b1_sh (s := S' - 1) X.odd na vc (fJ ▸ s2) 1 (by simp)
  have co : CurveTowers.T.L.IsUnbranchedDiscParameter₂ l.T l.v l.D' W' (S' - 1) := ⟨fJ ▸ dk', fun V => o2.forall.2 fun d z o => l.T.inj (by rw [tp] at o ⊢; rw [ur V _ z.1 o, map_one, map_one])⟩
  obtain ⟨φ, c', ω₀, f1, f2, f3, w1, nm, w4⟩ := exists_tame_map_on_local_tower st ph hH hI nB l hw pn bN tu
  replace nm := actsOnGroupBy_pow nm
  obtain ⟨V, k2, k3, k4⟩ := exists_translated_discs nm na vc dx' v1 co w1 w4
  refine ⟨s3, φ, c', ω₀⁻¹, V, f1, f2, f3.inv, fun F K₀ fd => ?_, fun j => ⟨nm j, (k4 j).1, (k2 j).trans ((k2 0).symm.trans (Set.image_id _)), (k4 j).2⟩⟩
  have : CharZero X.T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have := md.2.2.2
  have : IsGalois N X.T.KK := {}
  obtain ⟨β, bc, hβ⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) X.T.KK) fun c => ⟨⟨_, b1_q md c⟩, rfl⟩
  obtain ⟨K', _, y1⟩ := CurveTowers.C.c4_op md.2.1.choose_spec (B₀.finite_toSet.union (G.finite_toSet.image l.ι)) β bc hβ
  obtain ⟨A, y2⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 ((B ⊔ K').fixingSubgroup_isOpen.mem_nhds (one_mem _))
  obtain ⟨B₁, y3⟩ : ∃ B₁ : Finset l.T.KK, B₁ = insert S' (A.image (algebraMap _ _)) := ⟨_, rfl⟩
  have lf : ∀ θ : RingAut l.T.KK, θ ∈ InertialCentralizer R N₁ B₁ → θ ∈ l.Γ ∧ (∀ a ∈ fx (Qb p) af ⊤, l.v (θ a) = l.v a) ∧ θ '' (discComap l.ι W).A = (discComap l.ι W).A := fun θ m => by
    have m2 := (_root_.mem_fixingSubgroup_iff _).1 m.2
    obtain ⟨σ, z1, z2⟩ := n5 θ fun a o => m2 a (.inl (.inl o))
    obtain ⟨δ, z3⟩ := b1_g fun x => z1 _ (b1_q md x)
    have z4 (x : Qb p) (h : θ (algebraMap _ _ x) = algebraMap _ _ x) : σ (algebraMap _ _ x) = algebraMap _ _ x := by rw [← l.ι.commutes, ← z2, h]
    have z5 : δ ∈ (B ⊔ K').fixingSubgroup := y2 δ fun x o => (algebraMap _ X.T.KK).injective ((z3 x).symm.trans (z4 x (m2 _ (.inl (.inr (y3 ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ o) : _ ∈ B₁))))))
    obtain ⟨μ, -, z6⟩ := exists_continuous_mulAut_intertwining md z1
    obtain ⟨ε, e1, rfl⟩ := y1 (fixingSubgroup_le le_sup_right z5)
    obtain ⟨e2, e3⟩ := hB₀ ε fun a o => e1 ⟨a, subset_adjoin _ _ (.inl o)⟩
    have e4 : ∀ a ∈ fx (Qb p) X.T.af U, σ a = ε a := n2 ▸ apply_eq_on_adjoin_of_eq_on_generators (τ := ε.toRingEquiv) (fun x => (z3 x).trans (hβ ε x)) fun _ ⟨a, o, e⟩ => e ▸
      ((z2 a).symm.trans (congrArg _ (m2 a (.inl (.inl (n1.ge (Subfield.subset_closure (.inl o)))))))).trans (e1 ⟨_, subset_adjoin _ _ (.inr ⟨a, o, rfl⟩)⟩).symm
    have e5 : ∀ a ∈ W.A, a ∈ fx (Qb p) X.T.af U := fun a o => mT.le ((dk.2.2.1 a).1 o).1
    refine ⟨(o5 θ).2 ⟨σ, ⟨z1, fun x o => o.elim (fun o => (z3 x).trans (congrArg _ (z5 ⟨x, le_sup_left (a := B) o⟩))) fun o => z4 x (m2 _ (.inr ⟨x, o, rfl⟩)),
      fun d => ⟨_, inv_mul_map_mem_proPQuotientKernel (κ := μ) st C H.toSubgroup.normalCore_normal (fun u o => MetabelianQuotients.tw_m X.T (b1_cl C) fun ⟨a, k⟩ => ?_) d, by rw [mul_inv_cancel_left, z6]⟩⟩, z2⟩,
      fun a o => by rw [hv, hv, z2, e4 _ ((fT a).1 o), e3 _ ((fT a).1 o)], Set.Subset.antisymm (Set.image_subset_iff.2 fun a o => e2.le ⟨_, o, ((z2 a).trans (e4 _ (e5 _ o))).symm⟩) fun a o => ?_⟩
    · obtain ⟨a, rfl⟩ : ∃ y, l.ι y = a := o3.ge k
      obtain ⟨a, rfl⟩ := θ.surjective a
      refine (X.T.af u).injective ?_
      dsimp only
      rw [← T1.H.tower_action_mul_apply, mul_inv_cancel_left, ← t5 ⟨u, cU o⟩, z2, b1_ap z6, ← t5 ⟨u, cU o⟩, ← z2]
      exact congrArg _ (RingEquiv.congr_fun (b1_cm m _).eq a)
    · obtain ⟨x, x1, x2⟩ := e2.ge o
      obtain ⟨x, rfl⟩ := exists_preimage_of_mem_fixedField hι (e5 x x1)
      exact ⟨x, x1, i ((z2 x).trans ((e4 _ (e5 _ x1)).trans x2))⟩
  have hh (θ) (m : θ ∈ InertialCentralizer R N₁ B₁) := hu θ _ (b1_cm m) (fun c => (((zk B₁).1 θ m).choose_spec c).1) (lf θ m).2.1
  have kv : ∀ σ ∈ InertialCentralizerPResidual R N₁ B₁, ∀ a, l.v (σ a) = l.v a := fun σ m a => ((zk B₁).2.2 {z | l.v z = l.v a} (fun τ o => by
    obtain ⟨d, -, e⟩ := (hh _ (inv_mem o)).1
    refine ⟨d⁻¹, ?_⟩
    rw [map_inv]
    exact (τ.toEquiv.image_eq_preimage_symm _).trans ((Set.ext fun z => (congrArg (· = l.v a) (e z)).to_iff).trans ((af d).symm.toEquiv.image_eq_preimage_symm {z | l.v z = l.v a}).symm)) σ m).le ⟨a, rfl, rfl⟩
  have kw := (zk B₁).2.2 W'.A fun θ m => ((hh θ m).2 W' dk' le (by rw [map_sub, map_one, CurveTowers.T.B.apply_eq_of_mem_inertialCentralizer m (y3 ▸ Finset.mem_insert_self _ _ : _ ∈ B₁)]) (lf θ m).2.2).imp fun _ => And.right
  obtain ⟨B', hB⟩ : ∃ B' : Finset l.T.KK, B' = F ∪ (B₁ ∪ (Finset.range n).biUnion fun j => (G ∪ B₁).image (φ ^ j).symm) := ⟨_, rfl⟩
  have sb : (B₁ : Set l.T.KK) ⊆ B' := fun a m => hB ▸ Finset.mem_union_right _ (Finset.mem_union_left _ m)
  have cj (j) (o : j < n) := conj_mem_smallGroup_of_conj_mem (T := R) (N := N₁) (B := B₁) (B' := B') (φ ^ j) fun θ m => by
    obtain ⟨-, -, -, -, x1, δ, x2⟩ := nm j
    have m2 := (_root_.mem_fixingSubgroup_iff _).1 m.2
    obtain ⟨σ, ⟨z1, z2, z3⟩, e⟩ := (o5 _).1 (x1 θ (lf θ ⟨m.1, fixingSubgroup_antitone _ _ (Set.union_subset_union_left _ (Set.union_subset_union_right _ sb)) m.2⟩).1)
    have x3 : ∀ a ∈ G ∪ B₁, (φ ^ j * θ * (φ ^ j)⁻¹) a = a := fun a k => (congrArg (φ ^ j) (CurveTowers.T.B.apply_eq_of_mem_inertialCentralizer m (hB ▸ Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 o, Finset.mem_image_of_mem _ k⟩)) : _ ∈ B'))).trans ((φ ^ j).apply_symm_apply a)
    generalize φ ^ j * θ * (φ ^ j)⁻¹ = τ at e x3
    refine ⟨?_, (_root_.mem_fixingSubgroup_iff _).2 ?_⟩
    · rintro _ ⟨q, rfl⟩
      obtain ⟨u, rfl⟩ := sr q
      obtain ⟨k, k1, k2⟩ := z3 u
      refine RingEquiv.ext fun a => i ?_
      show l.ι (af _ (τ a)) = l.ι (τ (af _ a))
      rw [e (af _ a), t5, t5, ← RingAut.mul_apply, k2, RingAut.mul_apply, ← e, T1.H.tower_action_mul_apply, fK _ k k1]
    · rintro a ((k | k) | ⟨x, k, rfl⟩)
      · exact (Subfield.closure_le (t := τ.toRingHom.eqLocusField (.id _))).2 (Set.union_subset (fun a k => x3 a (Finset.mem_union_left _ k))
          (Set.range_subset_iff.2 fun x => i ((e _).trans (by rw [RingHom.id_apply, l.ι.commutes, z1 _ (b1_q md x)])))) (n1.le k)
      · exact x3 a (Finset.mem_union_right _ k)
      · exact i ((e _).trans (by rw [l.ι.commutes, z2 x (.inr k)]))
  obtain ⟨K₁, r1, e, r2⟩ := CurveTowers.T.B.c4_of p s.Y R N₁ md' B' K₀ fd
  refine ⟨K₁, r1, e, fun m => ?_⟩
  obtain ⟨K, ϖ, Z, ρ, r3, r4, r5, r6⟩ := r2 m
  have zz := r5.trans ((zk B₁).2.1 _ sb)
  have kp : ∀ j < n, ∀ δ ∈ Z, ∀ a ∈ CurveTowers.T.L.LocalDiscRegularFunctions l.T (V j), δ a ∈ CurveTowers.T.L.LocalDiscRegularFunctions l.T (V j) := fun j o δ h a =>
    b1_rw (fun a m => (k3 j _).2 ((kw _ (cj j o δ (r5 h))).le ⟨_, (k3 j a).1 m, congrArg (fun x => (φ ^ j) (δ x)) ((φ ^ j).symm_apply_apply a)⟩)) fun c => (((zk _).1 δ (inertialCentralizerPResidual_le (r5 h))).choose_spec c).1
  refine ⟨K, ϖ, Z, ρ, r3, r4, fun δ => ?_⟩
  have h := inertialCentralizerPResidual_le (zz δ.2)
  obtain ⟨η, hη⟩ := (zk B₁).1 _ h
  have g1 : δ.1 ∈ CurveTowers.T.L.LocalTowerAutomorphisms l.T l.v l.Γ := ⟨⟨(lf _ h).1, fl _ (b1_cm h)⟩, o2.forall.2 fun d => tp d ▸ b1_cm h _, kv _ (zz δ.2)⟩
  refine ⟨g1, fun x o => by rw [(hη x).1, ← map_sub, vc]; exact (hη x).2 o, fun a m => CurveTowers.T.B.apply_eq_of_mem_inertialCentralizer (inertialCentralizerPResidual_le (r5 δ.2)) (hB ▸ Finset.mem_union_left _ m : _ ∈ B'), ?_, r6 δ⟩
  rintro _ ⟨j, o, rfl⟩
  have e : δ.1 '' CurveTowers.T.L.LocalDiscRegularFunctions l.T (V j) = CurveTowers.T.L.LocalDiscRegularFunctions l.T (V j) := Set.Subset.antisymm (Set.image_subset_iff.2 (kp j o δ δ.2)) fun a m => ⟨_, kp j o _ (inv_mem δ.2) a m, δ.1.apply_symm_apply a⟩
  refine ⟨e, fun z h => ?_⟩
  have cv := (k4 j).1
  have pt := CurveTowers.T.L.pt_holds p l.Y l.T l.v l.D' S' ζ ⊤ na vc s3 dx' va l1 hζ
  have eq := CurveTowers.T.L.localDiscEquivariance_holds p l.Y l.T l.v l.D' S' ζ ⊤ na vc s3 dx' va l1 hζ l.Γ
  obtain ⟨z', y1, y2⟩ := ((eq _ _ η δ g1 cv fun c => (hη c).1).2 _ _ z cv e h.1).1
  exact ⟨z', ⟨y1, fun a m f k => y1.2.2 a ((cv.dk.2.2.1 a).2 ⟨(section12_lemma24 _ a).2 fun d => f d (l1 d), cv.dk.1.1 a (((V j).W.valuation_le_one_iff a).1 k.le), ((pt _ _ cv).2.2.1 a).1 m⟩) k⟩, y2⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
