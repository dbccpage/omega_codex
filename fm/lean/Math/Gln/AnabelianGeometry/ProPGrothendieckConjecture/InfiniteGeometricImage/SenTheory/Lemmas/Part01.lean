import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SenTheory.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.Derivation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.SO.G
open Polynomial IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T.K
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {s : F} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F}
theorem exists_abs_eq_norm_constant (sm : IsSmoothWithCoordinate v D L s) (a : L) : ∃ c : Qb p, v a = ‖c‖ := by
  obtain ⟨N, ϖ, -, n1, -, n2⟩ := sm.2.1 {a}
  by_cases o : a.1 = 0
  · exact ⟨0, by simp [o]⟩
  exact ((n2 _ (n1 _ (Finset.mem_singleton_self _))).1 o).elim fun n e => ⟨ϖ ^ n, e.trans (norm_zpow _ _).symm⟩
theorem d0_gal [IsAlgClosed F] (al : Algebra.IsAlgebraic (Qb p)⟮s⟯ F) (m : s ∈ L) : IsGalois L F := by
  have : Algebra.IsAlgebraic L F := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le (A := (Qb p)⟮s⟯.toSubalgebra) (B := L.toSubalgebra) (adjoin_simple_le_iff.2 m)⟩
  have : IsAlgClosure L F := ⟨inferInstance, inferInstance⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) L).injective
  exact ⟨⟩
variable (p2 : p ≠ 2) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include hv hc
theorem abs_sub_algebraMap_eq_max_one_norm (h : ResidueNotPthPower v L s) (c : Qb p) : v (s - algebraMap _ _ c) = max 1 ‖c‖ := by
  rcases le_or_gt ‖c‖ 1 with o | o
  · obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
    exact (le_antisymm (abv_sub_le_of_le_of_le hv h.2.1 ((hc _).trans_le o)) (map_pow (algebraMap (Qb p) F) b p ▸ h.2.2 _ (L.algebraMap_mem b))).trans (max_eq_left o).symm
  · rw [max_eq_right o.le, v.map_sub, ← hc]
    exact abv_eq_of_abv_sub_lt₂ hv (by rw [sub_sub_cancel_left, v.map_neg, hc]; exact h.2.1.trans_lt o)
include p2
theorem d0_X (hG : ∀ c : Qb p, v (s - algebraMap _ _ c) = max 1 ‖c‖) (d1 : D s = 1) (M : IntermediateField (Qb p)⟮s⟯ F) [FiniteDimensional (Qb p)⟮s⟯ M] [IsGalois (Qb p)⟮s⟯ M]
    (H : Subgroup (M ≃ₐ[(Qb p)⟮s⟯] M)) (h : ∀ τ : M ≃ₐ[(Qb p)⟮s⟯] M, (∀ a : M, v a ≤ 1 → v (τ a - a) < 1) → τ ∈ H) (e : L = (lift (fixedField H)).restrictScalars (Qb p)) :
    IsSmoothWithCoordinate v D L s ∧ inertiaMovesBoundedly v L ∧ ∀ T : Set F, T.Finite → (∀ a ∈ T, a ∈ L ∧ v a ≤ 1) → ∃ c : Qb p, ‖c‖ ≤ 1 ∧ ∃ A : Subring F, CurveTowers.T.B.HasIsometricExpansion v L A (s - algebraMap _ _ c) ∧ T ⊆ A := by
  have g c : 1 ≤ v (s - algebraMap (Qb p) _ c) := hG c ▸ le_max_left _ _
  have sm : IsSmoothWithCoordinate v D (Qb p)⟮s⟯ s := CurveTowers.U.sm_adjoin_of_dense_rational_field hv hc hG rfl ∅ (fun N _ a m ε o => ⟨a, m, by simpa⟩) (d1 ▸ one_ne_zero) fun a m => ⟨d0_ind (fun a => D a ∈ (Qb p)⟮s⟯) (fun c => by simp)
    (fun c => by simp [d1]) (fun a b x y => by rw [MulMemClass.coe_mul, D.leibniz]; exact add_mem (mul_mem a.2 y) (mul_mem b.2 x))
    (fun a x => by rw [IntermediateField.coe_inv, D.leibniz_inv]; exact mul_mem (neg_mem (pow_mem (inv_mem a.2) _)) x) ⟨a, m⟩, CurveTowers.U.abv_deriv_le_abv_mul_abv_deriv hv g m⟩
  obtain ⟨z, f, f1, f2, f3, f4, f5⟩ := d0_th hv _ hc M H h
  rw [← f5] at e
  subst e
  obtain ⟨a, b⟩ := unramified_step_adjoin_simple_root p2 hc sm ⟨f, f3, f4⟩
  exact ⟨a, d0_u1 hv (d0_u0 hv sm.1.2.1 g) b, fun T => d0_em hc hG f1 f2 f3 f4 b⟩
theorem d0_up' [IsAlgClosed F] {t : F} (al : Algebra.IsAlgebraic (Qb p)⟮t⟯ F) (M : IntermediateField (Qb p) F) (n : ℕ) : ∀ L ≤ M, ∀ s, t ∈ L → relfinrank L M = n → n ≠ 0 → IsSmoothWithCoordinate v D L s → inertiaMovesBoundedly v L →
    (∀ σ : F ≃ₐ[Qb p] F, (∀ a ∈ L, σ a = a) → ∀ a ∈ M, σ a ∈ M ∧ (v a ≤ 1 → v (σ a - a) < 1)) → ∃ s, IsSmoothWithCoordinate v D M s ∧ inertiaMovesBoundedly v M := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rintro L le s m rfl n0 sm u h
  have := d0_gal al m
  have h' (σ : F ≃ₐ[L] F) := h (σ.restrictScalars _) fun a o => σ.commutes ⟨a, o⟩
  have : FiniteDimensional L (extendScalars le) := .of_finrank_pos (relfinrank_eq_finrank_of_le le ▸ n0.bot_lt)
  have : Normal L (extendScalars le) := normal_iff_forall_map_le'.2 fun σ _ ⟨a, o, e⟩ => e ▸ (h' σ a o).1
  have : IsGalois L (extendScalars le) := ⟨⟩
  rcases subsingleton_or_nontrivial (extendScalars le ≃ₐ[L] extendScalars le) with _ | _
  · obtain rfl := le.antisymm (relfinrank_eq_one_iff.1 (by rw [relfinrank_eq_finrank_of_le le, ← IsGalois.card_aut_eq_finrank, Nat.card_unique]))
    exact ⟨s, sm, u⟩
  obtain ⟨⟨y, my⟩, τ, ζ, y0, hζ, e, c, k⟩ := exists_radical_eigenvector_of_inertia (K := L) (v := v.comp (f := algebraMap (extendScalars le) F) (algebraMap (extendScalars le) F).injective) (fun a b => hv a.1 b.1) hc (exists_abs_eq_norm_constant sm)
    fun τ a o => (congrArg (fun x => v (x - a)) (τ.liftNormal_commutes F a)).ge.trans_lt ((h' (τ.liftNormal F) a a.2).2 o)
  replace y0 : y ≠ 0 := fun o => y0 (Subtype.ext o)
  replace e : τ.liftNormal F y = ζ • y := (τ.liftNormal_commutes F ⟨y, my⟩).trans (congrArg Subtype.val e)
  generalize τ.liftNormal F = σ at e
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := kummerNormalForm_of s0_holds p F v D L p2 hv hc s ζ sm hζ (y ^ p) ((show c.1 = y ^ p from congrArg Subtype.val k) ▸ c.2) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : σ (y / g) = ζ • (y / g) := by rw [map_div₀, e, show σ g = g from σ.commutes ⟨g, hg⟩, smul_div_assoc]
  have m' : y / g ∈ M := div_mem my (le hg)
  have x0 := div_ne_zero y0 g0
  generalize y / g = x at e2 e3 m' x0
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one hζ
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · have y1 := et_y hv (hζ.map_of_injective (algebraMap (Qb p) F).injective) vG (y := x) (by simpa [Algebra.smul_def] using e2)
    rw [← map_one (algebraMap (Qb p) F), ← map_sub, hc, map_one] at y1
    have := (h' σ _ (M.smul_mem (x := (ζ - 1)⁻¹) (sub_mem m' (one_mem _)))).2 (by rwa [abv_smul_eq_norm_mul hc, norm_inv, inv_mul_le_one₀ l0])
    rw [map_smul, ← smul_sub, map_sub, map_one, sub_sub_sub_cancel_right, show σ.restrictScalars _ x - x = (ζ - 1) • x by rw [sub_smul, one_smul, ← e3]; rfl, inv_smul_smul₀ (norm_pos_iff.1 l0),
      abv_eq_of_abv_sub_lt₂ hv (b := 1) (by simpa using y1.trans_lt l1), map_one] at this
    exact this.false.elim
  have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
  obtain ⟨a1, -, -, a2⟩ := st_of s0_holds p F v D L p2 hv hc ζ η G x (η⁻¹ • (x - 1)) σ _ _
    ⟨hζ, h1, h2, ((s0_holds p F v D L p2 hv hc s sm).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ rfl rfl
  have l2 : L ≤ L⟮x⟯.restrictScalars (Qb p) := fun a o => L⟮x⟯.algebraMap_mem ⟨a, o⟩
  have l3 : L⟮x⟯.restrictScalars (Qb p) ≤ M := fun a o => (adjoin_simple_le_iff.2 m' : _ ≤ extendScalars le) o
  have r := relfinrank_mul_relfinrank l2 l3
  have r1 := mt relfinrank_eq_one_iff.1 fun o : L⟮x⟯.restrictScalars (Qb p) ≤ L => by
    rw [show σ x = x from σ.commutes ⟨x, o (mem_adjoin_simple_self L x)⟩, eq_comm, ← sub_eq_zero] at e3
    exact norm_pos_iff.1 l0 ((smul_eq_zero_iff_left x0).1 (by rwa [sub_smul, one_smul]))
  have r0 := mul_ne_zero_iff.1 (r ▸ n0)
  exact ih _ (r ▸ lt_mul_of_one_lt_left r0.2.bot_lt (by omega)) _ l3 _ (l2 m) rfl r0.2 a1 (d0_u2 hv u l2 a1.1.1 (by simpa using abs_sub_algebraMap_eq_max_one_norm hv hc a1.1 0) fun a o => (a2 a o).1) fun σ o => h σ fun a m => o a (l2 m)
omit p2 hv hc in
theorem d0_fd (al : Algebra.IsAlgebraic (Qb p)⟮s⟯ F) {T : Set F} (fT : T.Finite) : FiniteDimensional (Qb p)⟮s⟯ (adjoin (Qb p)⟮s⟯ T) :=
  have := fT.to_subtype; finiteDimensional_adjoin fun x _ => (al.1 x).isIntegral
omit p2 hv hc in
theorem restrictScalars_adjoin_adjoin_of_mem {T : Set F} (m : s ∈ adjoin (Qb p) T) : (adjoin (Qb p)⟮s⟯ T).restrictScalars (Qb p) = adjoin (Qb p) T := by rw [← extendScalars_adjoin (adjoin_simple_le_iff.2 m)]; rfl
omit p2 hc in
theorem d0_in (M : IntermediateField L F) [FiniteDimensional L M] [Normal L M] : ∃ I : Subgroup (M ≃ₐ[L] M), (∀ τ : M ≃ₐ[L] M, (∀ a : M, v a ≤ 1 → v (τ a - a) < 1) → τ ∈ I) ∧
    (lift (fixedField I)).restrictScalars (Qb p) ≤ M.restrictScalars (Qb p) ∧ relfinrank ((lift (fixedField I)).restrictScalars (Qb p)) (M.restrictScalars (Qb p)) ≠ 0 ∧
    ∀ σ : F ≃ₐ[Qb p] F, (∀ a ∈ (lift (fixedField I)).restrictScalars (Qb p), σ a = a) → ∀ a ∈ M.restrictScalars (Qb p), σ a ∈ M.restrictScalars (Qb p) ∧ (v a ≤ 1 → v (σ a - a) < 1) := by
  obtain ⟨I, hI⟩ : ∃ I : Subgroup (M ≃ₐ[L] M), ∀ τ, τ ∈ I ↔ ∀ a : M, v a ≤ 1 → v (τ a - a) < 1 := by
    let I₀ : Submonoid (M ≃ₐ[L] M) := ⟨⟨{τ | ∀ a : M, v a ≤ 1 → v (τ a - a) < 1}, fun {σ τ} x y a o => et_tr hv (x (τ a) (et_int hv ((v.map_sub _ _).trans_lt (y a o)) o)) (y a o)⟩, by simp⟩
    exact ⟨⟨I₀, fun {τ} x => by rw [inv_eq_of_mul_eq_one_left ((pow_sub_one_mul (orderOf_pos τ).ne' τ).trans (pow_orderOf_eq_one τ))]; exact I₀.pow_mem x _⟩, fun _ => Iff.rfl⟩
  have l1 : L ≤ (lift (fixedField I)).restrictScalars (Qb p) := fun a o => (lift (fixedField I)).algebraMap_mem ⟨a, o⟩
  have l2 : (lift (fixedField I)).restrictScalars (Qb p) ≤ M.restrictScalars (Qb p) := fun _ o => lift_le (fixedField I) o
  have r := relfinrank_mul_relfinrank l1 l2
  rw [relfinrank_eq_finrank_of_le (l1.trans l2), show extendScalars (l1.trans l2) = M from SetLike.ext fun _ => Iff.rfl] at r
  refine ⟨I, fun τ => (hI τ).2, l2, right_ne_zero_of_mul (r.trans_ne Module.finrank_pos.ne'), fun σ o x n => ?_⟩
  obtain ⟨τ, e⟩ : ∃ τ : M ≃ₐ[L] M, ∀ y, (τ y).1 = σ y := ⟨_, (AlgEquiv.ofRingEquiv (R := L) (f := σ.toRingEquiv) fun c => o _ (l1 c.2)).restrictNormal_commutes M⟩
  have i : τ ∈ I := (fixingSubgroup_fixedField I).le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y k => Subtype.ext ((e y).trans (o _ ((mem_lift y).2 k))))
  rw [← e ⟨x, n⟩]
  exact ⟨(τ _).2, (hI τ).1 i ⟨x, n⟩⟩
variable [IsAlgClosed F] (al : Algebra.IsAlgebraic (Qb p)⟮s⟯ F) {T : Set F} (fT : T.Finite)
include al fT
theorem d0_s1 (hG : ∀ c : Qb p, v (s - algebraMap _ _ c) = max 1 ‖c‖) (d1 : D s = 1) (m : s ∈ adjoin (Qb p) T) (st : ∀ σ : F ≃ₐ[(Qb p)⟮s⟯] F, ∀ a ∈ T, σ a ∈ T) :
    ∃ s, IsSmoothWithCoordinate v D (adjoin (Qb p) T) s ∧ inertiaMovesBoundedly v (adjoin (Qb p) T) := by
  have := d0_fd al fT
  have := d0_gal al (mem_adjoin_simple_self _ s)
  have : Normal (Qb p)⟮s⟯ (adjoin (Qb p)⟮s⟯ T) := normal_iff_forall_map_le'.2 fun σ => (adjoin_map _ _ _).trans_le (adjoin.mono _ _ _ fun _ ⟨a, o, e⟩ => e ▸ st σ a o)
  have : IsGalois (Qb p)⟮s⟯ (adjoin (Qb p)⟮s⟯ T) := ⟨⟩
  obtain ⟨I, i1, i2, i3, i4⟩ := d0_in hv (adjoin (Qb p)⟮s⟯ T)
  obtain ⟨a, b, -⟩ := d0_X p2 hv hc hG d1 _ I i1 rfl
  exact restrictScalars_adjoin_adjoin_of_mem m ▸ d0_up' p2 hv hc al _ _ _ i2 s a.1.1 rfl i3 a b i4
theorem d0_s2 (sm : IsSmoothWithCoordinate v D (adjoin (Qb p) T) s) (U : inertiaMovesBoundedly v (adjoin (Qb p) T)) {D' : Derivation (Qb p) F F} (d1 : D' s = 1) : IsSmoothWithCoordinate v D' (adjoin (Qb p) T) s ∧
    ∀ S : Set F, S.Finite → (∀ a ∈ S, a ∈ adjoin (Qb p) T ∧ v a ≤ 1) → ∃ c : Qb p, ‖c‖ ≤ 1 ∧ ∃ A : Subring F, CurveTowers.T.B.HasIsometricExpansion v (adjoin (Qb p) T) A (s - algebraMap _ _ c) ∧ S ⊆ A := by
  have hG := abs_sub_algebraMap_eq_max_one_norm hv hc sm.1
  have := d0_fd al fT
  have := d0_gal al (mem_adjoin_simple_self _ s)
  have le := le_normalClosure (adjoin (Qb p)⟮s⟯ T)
  obtain ⟨a, -, b⟩ := d0_X p2 hv hc hG d1 (L := adjoin (Qb p) T) _ (restrict le).fixingSubgroup (fun τ h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y k => by
      have e := τ.liftNormal_commutes F
      refine Subtype.ext ((e y).symm.trans (d0_fix hv (σ := ((τ.liftNormal F).restrictScalars (Qb p)).toAlgHom) p2 hc (abs_prime_lt_one_and_ne_zero hc).1 sm U ((τ.liftNormal F).commutes (AdjoinSimple.gen _ s)) (fun x m o => ?_) _
        ((restrictScalars_adjoin_adjoin_of_mem sm.1.1).le ((mem_restrict le y).1 k))))
      exact (congrArg (fun u => v (u - x)) (e ⟨x, le ((restrictScalars_adjoin_adjoin_of_mem sm.1.1).ge m)⟩)).trans_lt (h _ o))
    (by rw [IsGalois.fixedField_fixingSubgroup, lift_restrict, restrictScalars_adjoin_adjoin_of_mem sm.1.1])
  exact ⟨a, b⟩
end
open ProPGrothendieck.SenTheoryCharts in
theorem d0_holds : D0 := by
  rintro p _ X p2 t v T F _ ⟨hv, hc, z, r, r0, hr⟩ fT tT rfl fF FL st
  have al {s : X.Ω} (h : Transcendental (SenTheoryCharts.Qb p) s) : Algebra.IsAlgebraic (SenTheoryCharts.Qb p)⟮s⟯ X.Ω := ⟨fun x => (((ev_holds₂ p X p2).2 s h).1.1 x).tower_top_of_subalgebra_le
    (A := ℚ_[p]⟮s⟯.toSubalgebra) (B := ((SenTheoryCharts.Qb p)⟮s⟯.restrictScalars ℚ_[p]).toSubalgebra) (adjoin_simple_le_iff.2 (mem_adjoin_simple_self (SenTheoryCharts.Qb p) s))⟩
  obtain ⟨D, s, sm, U⟩ : ∃ D s, IsSmoothWithCoordinate v D (adjoin (SenTheoryCharts.Qb p) T) s ∧ inertiaMovesBoundedly v (adjoin (SenTheoryCharts.Qb p) T) := by
    obtain ⟨s, rfl⟩ : ∃ s, t = X.c z + X.c r * s := ⟨(t - X.c z) / X.c r, by rw [mul_div_cancel₀ _ ((_root_.map_ne_zero _).2 r0), add_sub_cancel]⟩
    have hG c : v (s - algebraMap (SenTheoryCharts.Qb p) _ c) = max 1 ‖c‖ := mul_left_cancel₀ (norm_ne_zero_iff.2 r0) (by
      have := hr (z + r * c)
      rwa [map_add, map_mul, add_sub_add_left_eq_sub, ← mul_sub, map_mul, hc, add_sub_cancel_left, norm_mul, ← congrArg (max · _) (mul_one ‖r‖), ← mul_max_of_nonneg _ _ (norm_nonneg r)] at this)
    have m : s ∈ adjoin (SenTheoryCharts.Qb p) T := by
      simpa [c_eq_algebraMap₂, r0] using div_mem (sub_mem (subset_adjoin (SenTheoryCharts.Qb p) T tT) (IntermediateField.algebraMap_mem _ z)) (IntermediateField.algebraMap_mem _ r)
    have tr := d0_tr hG
    obtain ⟨D, d1⟩ := PadicSimpsonCocycles.exists_derivation_parameter_eq_one ev_holds₂ p2 tr
    refine ⟨D, d0_s1 p2 hv hc (al tr) fT hG d1 m fun σ => st ((σ.restrictScalars (SenTheoryCharts.Qb p)).restrictScalars ℚ_[p]) ?_⟩
    have c a : σ (X.c a) = X.c a := σ.commutes (algebraMap _ (SenTheoryCharts.Qb p)⟮s⟯ a)
    exact mem_Fx_insert_Cs_iff.2 ⟨show σ (_ + _ * s) = _ by rw [map_add, map_mul, c, c, show σ s = s from σ.commutes (AdjoinSimple.gen _ s)], c⟩
  have tr := d0_tr (abs_sub_algebraMap_eq_max_one_norm hv hc sm.1)
  obtain ⟨D', d1⟩ := PadicSimpsonCocycles.exists_derivation_parameter_eq_one ev_holds₂ p2 tr
  obtain ⟨a, b⟩ := d0_s2 p2 hv hc (al tr) fT sm U d1
  choose! n n0 n1 using fun f (m : f ∈ adjoin (SenTheoryCharts.Qb p) T) => show ∃ c : SenTheoryCharts.Qb p, c ≠ 0 ∧ (f = 0 ∨ v (X.c c * f) = 1) by
    obtain ⟨c, e⟩ := exists_abs_eq_norm_constant sm ⟨f, m⟩
    by_cases o : f = 0
    · exact ⟨1, one_ne_zero, .inl o⟩
    exact ⟨c⁻¹, inv_ne_zero (norm_ne_zero_iff.1 (e ▸ v.ne_zero o)), .inr (by rw [map_mul, hc, norm_inv, ← e, inv_mul_cancel₀ (v.ne_zero o)])⟩
  obtain ⟨c, c1, A, em, hA⟩ := b ((fun f => X.c (n f) * f) '' F ∪ (fun f => (X.c (n f) * f)⁻¹) '' F) ((fF.image _).union (fF.image _)) (by
    rintro _ (⟨f, m, rfl⟩ | ⟨f, m, rfl⟩)
    · exact ⟨mul_mem (IntermediateField.algebraMap_mem _ _) (FL m), (n1 f (FL m)).elim (fun o => by simp [o]) Eq.le⟩
    · exact ⟨inv_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (FL m)), (n1 f (FL m)).elim (fun o => by simp [o]) fun o => by rw [map_inv₀, o, inv_one]⟩)
  have sm' := CurveTowers.T.B.b1_sh p2 hv hc a (-c) (by rwa [norm_neg])
  rw [map_neg, ← sub_eq_add_neg] at sm'
  obtain ⟨W, dk, hW⟩ := (CurveTowers.T.B.h0_main p X.Ω v D' _ p2 hv hc _ (al (d0_tr (abs_sub_algebraMap_eq_max_one_norm hv hc sm'.1))) sm'.2.2.2.1).2 A em
  refine ⟨D', _, W, sm', dk, fun f m V sz => ?_⟩
  have pl := Pl_Qb_iff_Pl_padic.1 sz.1
  obtain ⟨-, un, -, -, -, ms, φ, -, h1, -, h3⟩ := dk
  obtain ⟨c₀, c2, c3⟩ := sz.2 _ ms
  have k x (o : x ∈ A) (l : v x = 1) : x ∈ V ∧ ‖X.ev V x‖ ≤ 1 := by
    obtain ⟨y, y1, y2, -⟩ := (h3 V c₀ sz c2).2 ⟨x, hW x o l.le⟩
    refine ⟨mem_of_valuation_sub_c_lt_one pl y2, ?_⟩
    rw [ev_eq_of_valuation_sub_c_lt_one pl y2, ← y1.tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun i => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_one₀ (((h1 _).2.1.2 ⟨i, rfl⟩).trans l.le) (by positivity) (pow_le_one₀ (norm_nonneg _) (c3 un.2.1).le)
  obtain rfl | o := n1 f (FL m)
  · exact ⟨zero_mem _, by simp [place_ev_zero pl]⟩
  obtain ⟨k1, k2⟩ := k _ (hA (.inl ⟨f, m, rfl⟩)) o
  obtain ⟨k3, k4⟩ := k _ (hA (.inr ⟨f, m, rfl⟩)) (by rw [map_inv₀, o, inv_one])
  have fV : f ∈ V := by simpa [← mul_assoc, ← map_mul, n0 f (FL m)] using mul_mem (c_mem_valuationSubring pl (n f)⁻¹) k1
  have e := congrArg norm (place_ev_mul pl k1 k3)
  rw [mul_inv_cancel₀ (v.ne_zero_iff.1 (o ▸ one_ne_zero)), placeValue_one pl, norm_one, norm_mul] at e
  have e' := k2.antisymm (e.trans_le (mul_le_of_le_one_right (norm_nonneg _) k4))
  rw [place_ev_c_mul pl _ fV, norm_mul, ← o, map_mul, hc] at e'
  exact ⟨fV, mul_left_cancel₀ (norm_ne_zero_iff.2 (n0 f (FL m))) e'⟩
end ProPGrothendieck.SO.G
