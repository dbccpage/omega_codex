import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.S (p0_int)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
include h
theorem p0_top : Gd v D (fx (Qb p) T.af ⊤) x ∧ IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af ⊤) 1 := h.oy ⊤ (Set.subset_univ _)
theorem p0_xA : x ∈ A := p0_A h (O := ⊤) (Set.subset_univ _) h.xm (p0_top h).1.1.1.2.1
theorem coordinate_fixed_top : X.IsFixedBySubgroup₆ ⊤ X.x := h.xx ⟨x, p0_xA h⟩ rfl ▸ residue_fixed_of_mem_fixedField_comap h (a := ⟨x, p0_xA h⟩) (tower_fixedField_top_le T _ h.xm)
theorem p0_x (c : Qb p) : 1 ≤ v (x - algebraMap _ _ c) := by
  obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.out.pos
  rw [map_pow]
  exact (p0_top h).1.1.1.2.2 _ (IntermediateField.algebraMap_mem _ b)
theorem p0_x1 : v x = 1 := le_antisymm (p0_top h).1.1.1.2.1 (by simpa using p0_x h 0)

theorem p0_st (W : ValuationSubring X.E) (γ : X.F) (w : IsPlaceTrivialOnConstants X.k W) (k : γ • W = W) : γ = 1 := by
  obtain ⟨W', P, e⟩ := p0_up h w
  obtain ⟨d, rfl⟩ := h.s γ
  exact h.k.ge (h.oz.2.2.2.2.1 W' d P (act_preserves_place_of_smul_eq h P e k))

open Polynomial in
theorem p0_rat (P Q : (Qb p)[X]) (l : v (aeval x P / aeval x Q) ≤ 1) : ∃ b : A, r b ∈ X.k⟮X.x⟯ ∧ b.1 = aeval x P / aeval x Q := by
  have g := norm_coeff_le_aeval h.na h.vc (p0_x1 h).le (p0_x h)
  have xm : x ∈ (X.k⟮X.x⟯.toSubring.comap r).map A.subtype := ⟨⟨x, p0_xA h⟩, show r ⟨x, p0_xA h⟩ ∈ X.k⟮X.x⟯ by rw [h.xx _ rfl]; exact mem_adjoin_simple_self _ _, rfl⟩
  have pol : ∀ P : (Qb p)[X], v (aeval x P) ≤ 1 → aeval x P ∈ (X.k⟮X.x⟯.toSubring.comap r).map A.subtype := fun P l => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    obtain ⟨a, c, a1, a2⟩ := p0_cst h ((g P i).trans l)
    rw [Algebra.smul_def]
    exact Subring.mul_mem _ ⟨a, show r a ∈ X.k⟮X.x⟯ from a2 ▸ IntermediateField.algebraMap_mem _ c, a1⟩
      (Subring.pow_mem _ xm i)
  by_cases q0 : aeval x Q = 0
  · exact ⟨0, by simp, by simp [q0]⟩
  obtain ⟨j, hj⟩ := exists_val_aeval_le_norm_coeff h.na h.vc (p0_x1 h).le Q
  have e := le_antisymm hj (g Q j)
  have u0 : Q.coeff j ≠ 0 := norm_pos_iff.1 (e ▸ v.pos q0)
  have q1 : v (aeval x (C (Q.coeff j)⁻¹ * Q)) = 1 := by rw [map_mul, aeval_C, map_mul, h.vc, e, ← norm_mul, inv_mul_cancel₀ u0, norm_one]
  have q2 : aeval x (C (Q.coeff j)⁻¹ * P) / aeval x (C (Q.coeff j)⁻¹ * Q) = aeval x P / aeval x Q := by
    rw [map_mul, map_mul, mul_div_mul_left _ _ (by simpa using u0)]
  rw [← q2] at l ⊢
  rw [map_div₀, q1, div_one] at l
  obtain ⟨a, a1, a2⟩ := pol _ l
  obtain ⟨b, b1, b2⟩ := pol _ q1.le
  obtain ⟨c, c1, c2⟩ := p0_div h a (b := b) fun z => ((h.ker b).1 z).ne ((congrArg v b2).trans q1)
  exact ⟨c, c2 ▸ div_mem (show r a ∈ X.k⟮X.x⟯ from a1) (show r b ∈ X.k⟮X.x⟯ from b1), by rw [c1, ← a2, ← b2]; rfl⟩

theorem p0_fd : ∃ L : IntermediateField X.k⟮X.x⟯ X.E, FiniteDimensional X.k⟮X.x⟯ L ∧ ∀ a, a ∈ L ↔ X.IsFixedBySubgroup₆ ⊤ a := by
  have l : X.k⟮X.x⟯ ≤ FixedPoints.intermediateField X.F := adjoin_simple_le_iff.2 fun γ => coordinate_fixed_top h γ trivial
  refine ⟨extendScalars l, ?_, fun a => ⟨fun m γ _ => m γ, fun m γ => m γ trivial⟩⟩
  let t : fx (Qb p) T.af ⊤ := ⟨x, h.xm⟩
  have := S.finiteDimensional_adjoin_transcendental_of_genus (p0_top h).2 (t := t) fun a => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one (Qb p) t (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    have := p0_x h c
    rw [show algebraMap _ T.KK c = x from congrArg Subtype.val e] at this
    norm_num at this
  refine Module.rank_lt_aleph0_iff.1 ((rank_le (n := Module.finrank (Qb p)⟮t⟯ (fx (Qb p) T.af ⊤)) fun s li => ?_).trans_lt (Cardinal.natCast_lt_aleph0))
  choose a a1 a2 using fun i : s => p0_K h ⊤ (b := i.1.1) fun γ _ => i.1.2 γ
  rw [← Fintype.card_coe]
  refine LinearIndependent.fintype_card_le_finrank (b := fun i => (⟨a i, a1 i⟩ : fx (Qb p) T.af ⊤)) (Fintype.linearIndependent_iff.2 fun c hc j => by_contra fun n => ?_)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => v (c i).1.1) ⟨j, Finset.mem_univ _⟩
  have cp : 0 < v (c m).1.1 := (v.pos fun z => n (Subtype.ext (Subtype.ext z))).trans_le (hm j (Finset.mem_univ _))
  have c0 := v.pos_iff.1 cp
  have k : ∀ i, ∃ b : A, r b ∈ X.k⟮X.x⟯ ∧ b.1 = (c i).1.1 / (c m).1.1 := fun i => by
    obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff _ _).1 (c i / c m).2
    have e : (c i).1.1 / (c m).1.1 = Polynomial.aeval x P / Polynomial.aeval x Q := by
      have := congrArg (fx (Qb p) T.af ⊤).val e
      rwa [map_div₀, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at this
    rw [e]
    exact p0_rat h P Q (by rw [← e, map_div₀, div_le_one cp]; exact hm i (Finset.mem_univ _))
  choose b b1 b2 using k
  have z : ∑ i, b i * a i = 0 := Subtype.ext (by
    have := congrArg (fx (Qb p) T.af ⊤).val hc
    rw [map_sum, map_zero] at this
    simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, b2, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_eq_zero_iff.2 (.inl this))
  have := Fintype.linearIndependent_iff.1 li (fun i => ⟨r (b i), b1 i⟩) (Subtype.ext (by
    have := congrArg r z
    simp only [map_sum, map_mul, map_zero, a2] at this
    rw [AddSubmonoidClass.coe_finsetSum]
    exact this)) m
  have := (h.ker _).1 (congrArg Subtype.val this)
  rw [b2, div_self c0, map_one] at this
  exact this.false

theorem p0_B1 (U : Subgroup X.F) (y : A) {c : T.KK} (m : c ∈ ModelChart (fx (Qb p) T.af (U.comap ρ)) y) : ∃ b : A, b.1 = c ∧ r b ∈ X.B U (r y) := by
  refine ⟨⟨c, p0_A h (p0_in h U) m.1 (d3_le h.na h.vc ((h.mem y).1 y.2).1 (mem_regularOnSpecialFibreChart_of_mem_modelChart m))⟩, rfl, residue_fixed_of_mem_fixedField_comap h m.1, (p0_int _ _).2 fun W w i => ?_⟩
  obtain ⟨W', P, e⟩ := p0_up h w
  exact (e _).1 (mem_of_mem_modelChart P ((e y).2 i) m)

theorem p0_B2 (U : OpenSubgroup X.F) {b : X.E} (m : b ∈ X.B U X.x) : ∃ a : A, a.1 ∈ ModelChart (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x ∧ r a = b := by
  obtain ⟨u, u1, rfl⟩ := p0_K h U m.1
  have gd := (h.oy (U.comap ρ h.c) (p0_in h _)).1
  have x1 := p0_x1 h
  have x0 : x ≠ 0 := fun e => by simp [e] at x1
  have xL := tower_fixedField_top_le T (U.toSubgroup.comap ρ) h.xm
  have o : ∀ a ∈ ModelChart (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x, v a ≤ 1 := fun a m => d3_le h.na h.vc x1.le (mem_regularOnSpecialFibreChart_of_mem_modelChart m)
  let N : AddSubgroup T.KK :=
    { carrier := {a | ∃ b ∈ integralChartSubring (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x, v (b - a) < 1}
      add_mem' := fun ⟨c, m, i⟩ ⟨d, n, j⟩ => ⟨c + d, add_mem m n, by rw [add_sub_add_comm]; exact et_alt h.na i j⟩
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      neg_mem' := fun ⟨c, m, i⟩ => ⟨-c, neg_mem m, by rwa [neg_sub_neg, v.map_sub]⟩ }
  obtain ⟨c, c1, c2⟩ := d3_glue h.na h.vc xL x1 (fun i => by
      obtain ⟨c, l⟩ := d3_const h.na h.vc i (d3_in (.inl rfl))
      have := (p0_top h).1.1.2.2.2.2 _ (sub_mem (inv_mem h.xm) (IntermediateField.algebraMap_mem _ c))
      refine (this.2.trans_lt (by rwa [h.dx, map_one, mul_one])).ne ?_
      simp [D.leibniz_inv, h.dx, x1]) N
    (fun f i a ⟨c, m, l⟩ => ⟨f * c, mul_mem (mem_modelChart_iff_mem_integralChartSubring.1 i) m, by rw [← mul_sub, mul_comm]; exact abv_mul_lt_of_lt_of_le_one l (o f i)⟩) (fun a l => ⟨0, zero_mem _, by simpa⟩) ((h.mem u).1 u.2).1 fun W' P i => by
      obtain ⟨W, w, e⟩ := p0_dn h P
      obtain ⟨c, c1, c2⟩ := gd.2.2 W' P u u1 ((e u).2 ((p0_int _ _).1 m.2 W w (h.xx ⟨x, p0_xA h⟩ rfl ▸ (e _).1 i)))
      obtain ⟨f, f1, f2, f3⟩ := d3_loc x0 xL c1 i (.inl rfl)
      exact ⟨f, f1, f2, _, f3, by rw [← mul_sub, mul_comm]; exact abv_mul_lt_of_lt_of_le_one (by rwa [v.map_sub]) (o f f1)⟩
  exact ⟨⟨c, p0_A h (p0_in h _) c1.1 (o c c1)⟩, c1, (p0_eq h).2 c2⟩
theorem derivation_mem_subring (a : A) : D a ∈ A := (h.mem _).2 ⟨(p0_D h.top0A ((h.mem a).1 a.2).2).1.trans ((h.mem a).1 a.2).1, (p0_D h.top0A ((h.mem a).1 a.2).2).2⟩
theorem good_and_genus_one_fixedField_comap (U : OpenSubgroup X.F) : Gd v D (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x ∧ IsFunctionFieldOfGenus (Qb p) (fx (Qb p) T.af (U.toSubgroup.comap ρ)) 1 := h.oy (U.comap ρ h.c) (p0_in h _)

theorem exists_residue_logDeriv_eq (U : OpenSubgroup X.F) {f : T.KK} (hf : f ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ)) : ∃ (a : A) (g : X.E), X.IsFixedBySubgroup₆ U g ∧ a.1 = D f / f ∧ r a = X.d g / g ∧ (f ≠ 0 → ∃ (u : Qb p) (b : A), b = u • f ∧ r b = g ∧ v b = 1) := by
  by_cases f0 : f = 0
  · exact ⟨0, 0, fun _ _ => smul_zero _, by simp [f0], by simp, fun o => (o f0).elim⟩
  obtain ⟨N, ϖ, -, hA, -, hx⟩ := (good_and_genus_one_fixedField_comap h U).1.1.2.1 {⟨f, hf⟩}
  obtain ⟨m, e⟩ := (hx f (hA ⟨f, hf⟩ (by simp))).1 f0
  rw [← norm_zpow] at e
  generalize ϖ ^ m = u at e
  have u0 : u ≠ 0 := norm_pos_iff.1 (e ▸ v.pos f0)
  have g1 : v (u⁻¹ • f) = 1 := by rw [Algebra.smul_def, map_mul, h.vc, e, ← norm_mul, inv_mul_cancel₀ u0, norm_one]
  have gL := IntermediateField.smul_mem _ hf (x := u⁻¹)
  let g : A := ⟨_, p0_A h (p0_in h _) gL g1.le⟩
  obtain ⟨c, c1, c2⟩ := p0_div h ⟨_, derivation_mem_subring h g⟩ (b := g) fun z => ((h.ker g).1 z).ne g1
  refine ⟨c, r g, residue_fixed_of_mem_fixedField_comap h gL, c1.trans ?_, by rw [c2, h.der g ⟨_, derivation_mem_subring h g⟩ rfl], fun _ => ⟨_, g, rfl, rfl, g1⟩⟩
  change D (u⁻¹ • f) / (u⁻¹ • f) = _
  rw [D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ (by simpa using u0)]

theorem isInducedByPadicInertia_tuple {n : ℕ} (a : Fin n → A) (i : G.IsIndependentModMaximalIdeal (p := p) v fun i => (a i).1) : LinearIndependent X.k fun i => r (a i) := Fintype.linearIndependent_iff.2 fun c hc j => by
  choose b d b1 b2 using fun i => (h.con _).1 ⟨c i, rfl⟩
  have : r (∑ i, b i * a i) = 0 := by simpa only [map_sum, map_mul, b2, Algebra.smul_def] using hc
  rw [h.ker] at this
  refine (map_eq_zero (algebraMap X.k X.E)).1 (b2 j ▸ (h.ker _).2 ?_)
  rw [b1, h.vc]
  refine (i d j).trans_lt ?_
  simpa only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, b1, Algebra.smul_def] using this

theorem p0_cnt (U : OpenSubgroup X.F) : Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} =
    Nat.card {l : U.toSubgroup.comap ρ →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : U.toSubgroup.comap ρ, d.1 ∈ DistinguishedElements T v → l d = 1} := by
  let t := ρ.subgroupComap U.toSubgroup
  have tc : Continuous t := (h.c.comp continuous_subtype_val).subtype_mk _
  have ts : Function.Surjective t := ρ.subgroupComap_surjective_of_surjective _ h.s
  have : CompactSpace (U.toSubgroup.comap ρ) := isCompact_iff_compactSpace.1 (U.isClosed.preimage h.c).isCompact
  refine Nat.card_eq_of_bijective (fun l => ⟨l.1.comp t, l.2.continuous.comp tc, fun d i => by rw [MonoidHom.comp_apply, show t d = 1 from Subtype.ext (h.k.ge i), map_one]⟩)
    ⟨fun l m e => Subtype.ext (MonoidHom.ext (ts.forall.2 fun d => DFunLike.congr_fun (congrArg Subtype.val e) d)), fun l => ?_⟩
  have k := t.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv ts) ⟨l.1, fun d i => l.2.2 d (h.k.le (congrArg Subtype.val i))⟩
  exact ⟨⟨_, (IsLocallyConstant.iff_continuous _).2 ((tc.isClosedMap.isQuotientMap tc ts).continuous_iff.2 (l.2.1.congr fun s => (k s).symm))⟩, Subtype.ext (MonoidHom.ext k)⟩

theorem standing_conditions_hold (d1 : D1) (cn : ∀ U : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ U → Nat.card {l : U.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : U.toSubgroup, d.1 ∈ DistinguishedElements T v → l d = 1} = p) : H.IsUnramifiedOrdinaryGenusOne X := by
  refine ⟨fun c => ?_, fun U => ?_, h.rs.forall.2 fun a => ?_, coordinate_fixed_top h, ?_, h.s.forall.2 fun d => h.rs.forall.2 fun a => ?_, p0_fd h, p0_st h, fun U => ?_⟩
  · by_cases c0 : c = 0
    · exact ⟨1, one_ne_zero, by simp [c0, hp.out.ne_zero]⟩
    obtain ⟨a, d, i, j⟩ := (h.con _).1 ⟨c, rfl⟩
    have l := p0_one h (j ▸ (map_ne_zero (algebraMap X.k X.E)).2 c0)
    obtain ⟨ζ, ⟨⟨n, n1, n2⟩, z⟩, -⟩ := (ForallProSigmaSurfaceQuotients.l1_holds p).2.1 d (by rw [← h.vc, ← i, l])
    rw [← h.vc, map_sub, ← i] at z
    obtain ⟨b, -, b1, -⟩ := p0_cst h (c := ζ) (h.vc ζ ▸ et_int h.na z l.le)
    have e : c ^ n = 1 := (algebraMap X.k X.E).injective (by
      rw [map_pow, ← j, (p0_eq h (b := b)).2 (b1 ▸ z), ← map_pow, show b ^ n = 1 from Subtype.ext (by rw [SubmonoidClass.coe_pow, b1, ← map_pow, n2, map_one]; rfl), map_one, map_one])
    refine ⟨n.totient, (Nat.totient_pos.2 (Nat.pos_of_ne_zero fun o : n = 0 => n1 (o ▸ dvd_zero p))).ne', ?_⟩
    rw [pow_eq_pow_mod _ e, Nat.ModEq.pow_totient (hp.out.coprime_iff_not_dvd.2 n1), ← pow_eq_pow_mod _ e, pow_one]
  · rw [← Subgroup.index_comap_of_surjective _ h.s]
    exact Y.pro (U.comap ρ h.c)
  · refine (h.c.isClosedMap.isQuotientMap h.c h.s).isOpen_preimage.1 (Subgroup.isOpen_mono (H₁ := (p0S T a).toSubgroup) (H₂ := (MulAction.stabilizer _ (r a)).comap ρ) (fun d m => ?_) (p0S T a).isOpen)
    exact (h.eqv d a a (Eq.symm m)).symm
  · rw [← h.xx ⟨x, p0_xA h⟩ rfl, h.der _ 1 h.dx, map_one]
  · rw [← h.eqv d a ⟨_, h.act d _ a.2⟩ rfl, h.der _ ⟨_, derivation_mem_subring h _⟩ rfl, h.der a ⟨_, derivation_mem_subring h _⟩ rfl]
    exact h.eqv d _ _ (derivation_act_comm T D (fun a m => ((p0_top h).1.1.2.2.2.2 a m).1) d a)
  refine ⟨(p0_cnt h U).trans (cn (U.comap ρ h.c) (p0_in h _)), fun a j ha => ?_⟩
  choose u u1 u2 using fun i => p0_B2 h U (ha i)
  have x1 := p0_x1 h
  have x0 : x ≠ 0 := fun e => by simp [e] at x1
  let t : A := ⟨x, p0_xA h⟩
  have t1 : r t = X.x := h.xx t rfl
  have t0 : r t ≠ 0 := fun z => ((h.ker t).1 z).ne x1
  choose w w1 w2 using fun i => p0_div h (u i) (b := t ^ j) (by rw [map_pow]; exact pow_ne_zero _ t0)
  obtain ⟨c, i, c1, c2, b, b1, b', b2, l⟩ := (d1 p Y T v D x h.auxiliaryFullCondition h.na h.vc h.xm h.dx (U.comap ρ h.c) (good_and_genus_one_fixedField_comap h U).1 2 (good_and_genus_one_fixedField_comap h U).2 two_ne_zero).2 (fun i => w i) j fun i => by
    rw [w1, show ((t ^ j : A) : T.KK) = x ^ j from rfl, mul_div_cancel₀ _ (pow_ne_zero _ x0)]
    exact u1 i
  choose f e f1 f2 using fun i => p0_cst h (c2 i)
  obtain ⟨s, s1, s2⟩ := p0_div h 1 t0
  rw [map_one, one_div, t1] at s2
  obtain ⟨b, rfl, b3⟩ := p0_B1 h U t b1
  obtain ⟨b', rfl, b4⟩ := p0_B1 h U s (c := b') (by rw [s1, OneMemClass.coe_one, one_div]; exact b2)
  refine ⟨e, fun z => ((h.ker (f i)).1 (by rw [f2, z, Pi.zero_apply, map_zero])).ne (by rw [f1, h.vc, c1]), r b, t1 ▸ b3, r b', s2 ▸ b4, ?_⟩
  have := (p0_eq h (a := ∑ i, f i * w i) (b := b + b')).2 (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Subring.coe_add, f1, Algebra.smul_def, sub_sub] using l)
  simp only [map_sum, map_mul, map_add, f2, w2, u2, map_pow, t1, mul_div_cancel_left₀ _ (pow_ne_zero j (t1 ▸ t0)), ← Algebra.smul_def] at this
  exact this.symm

end ProPGrothendieck.CurveTowers.A.P
