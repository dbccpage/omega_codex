import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity p0S p0_orb p0_fin mem_iff_mem_of_pow_sub_lt_one)
open ProPGrothendieck.CurveTowers.S (p0_int)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable (T v D x) in
structure p0A : Prop where
  auxiliaryFullCondition : CentralizerFixesRootsOfUnity T
  na : IsNonarchimedean v
  vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖
  xm : x ∈ fx (Qb p) T.af ⊤
  dx : D x = 1
  iso : ∀ d a, v (T.af d a) = v a
  oy : ∀ O : OpenSubgroup Y.Q, DistinguishedElements T v ⊆ O → Gd v D (fx (Qb p) T.af O) x
  rt : ∃ t : Y.Q →* Y.Q, IsRetractionOfRank Y.g t ∧ (t.ker : Set Y.Q) = DistinguishedElements T v
  st : ∀ W d, IsSpecialFibrePoint₂ p v W → Kv (T.af d) W → d ∈ DistinguishedElements T v
variable (T v D x) in
structure p0B (X : CurveTowers.S.CharPTower p) (A : Subring T.KK) (r : A →+* X.E) (ρ : Y.Q →* X.F) : Prop extends p0A T v D x where
  mem : ∀ a, a ∈ A ↔ v a ≤ 1 ∧ ∀ d ∈ DistinguishedElements T v, T.af d a = a
  ker : ∀ a, r a = 0 ↔ v a < 1
  c : Continuous ρ
  s : Function.Surjective ρ
  k : (ρ.ker : Set Y.Q) = DistinguishedElements T v
  eqv : ∀ d (a a' : A), a' = T.af d a → r a' = ρ d • r a
  con : ∀ b, (∃ c, b = algebraMap X.k _ c) ↔ ∃ (a : A) (c : Qb p), a.1 = algebraMap _ _ c ∧ r a = b
  rs : Function.Surjective r
  act : ∀ d, ∀ a ∈ A, T.af d a ∈ A
  der : ∀ a a' : A, D a = a' → X.d (r a) = r a'
  xx : ∀ a : A, a = x → r a = X.x
theorem p0_D (h : p0A T v D x) {a : T.KK} (m : ∀ d ∈ DistinguishedElements T v, T.af d a = a) : v (D a) ≤ v a ∧ ∀ d ∈ DistinguishedElements T v, T.af d (D a) = D a := by
  have := (h.oy (p0S T a) m).1.2.2.2.2 a ((tower_mem_fixedField_iff T _ _).2 fun d o => o)
  rw [h.dx, map_one, mul_one] at this
  exact ⟨this.2, fun d o => (tower_mem_fixedField_iff T _ _).1 this.1 d (m d o)⟩
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
include h
theorem p0_in (U : Subgroup X.F) : DistinguishedElements T v ⊆ U.comap ρ := fun d m => show ρ d ∈ U from (h.k.ge m : ρ d = 1) ▸ U.one_mem
theorem p0_A {O : Subgroup Y.Q} (o : DistinguishedElements T v ⊆ O) {a : T.KK} (m : a ∈ fx (Qb p) T.af O) (l : v a ≤ 1) : a ∈ A := (h.mem a).2 ⟨l, fun d i => (tower_mem_fixedField_iff T O a).1 m d (o i)⟩
theorem residue_fixed_of_mem_fixedField_comap₂ {U : Subgroup X.F} {a : A} (m : a.1 ∈ fx (Qb p) T.af (U.comap ρ)) : X.IsFixedBySubgroup₆ U (r a) := h.s.forall.2 fun d o => (h.eqv d a a ((tower_mem_fixedField_iff T _ _).1 m d o).symm).symm
theorem p0_one {a : A} (n : r a ≠ 0) : v a = 1 := ((h.mem a).1 a.2).1.eq_of_not_lt fun l => n ((h.ker a).2 l)
theorem p0_eq {a b : A} : r a = r b ↔ v (a - b) < 1 := by rw [← sub_eq_zero, ← map_sub, h.ker]; rfl
theorem p0_div (a : A) {b : A} (n : r b ≠ 0) : ∃ c : A, c.1 = a / b ∧ r c = r a / r b := by
  have b1 := p0_one h n
  have b0 : b.1 ≠ 0 := fun e => by simp [e] at b1
  refine ⟨⟨a / b, (h.mem _).2 ⟨by rw [map_div₀, b1, div_one]; exact ((h.mem a).1 a.2).1, fun d i => by rw [map_div₀, ((h.mem a).1 a.2).2 d i, ((h.mem b).1 b.2).2 d i]⟩⟩, rfl, ?_⟩
  rw [eq_div_iff n, ← map_mul]
  exact congrArg r (Subtype.ext (div_mul_cancel₀ _ b0))
theorem p0_cst {c : Qb p} (l : ‖c‖ ≤ 1) : ∃ (a : A) (e : X.k), a.1 = algebraMap _ _ c ∧ r a = algebraMap _ _ e :=
  have m := p0_A h (O := ⊤) (Set.subset_univ _) (IntermediateField.algebraMap_mem _ c) ((h.vc c).trans_le l)
  let ⟨e, i⟩ := (h.con _).2 ⟨⟨_, m⟩, c, rfl, rfl⟩
  ⟨_, e, rfl, i⟩

theorem p0_K (U : OpenSubgroup X.F) {b : X.E} (f : X.IsFixedBySubgroup₆ U b) : ∃ a : A, a.1 ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ) ∧ r a = b := by
  obtain ⟨a, rfl⟩ := h.rs b
  let V := p0S T a.1
  have i : DistinguishedElements T v ⊆ V.toSubgroup := ((h.mem a).1 a.2).2
  let O := U.toSubgroup.comap ρ
  have := p0_fin O (U.isClosed.preimage h.c) V
  have := Fintype.ofFinite (O ⧸ V.toSubgroup.subgroupOf O)
  let S := (fx (Qb p) T.af V.toSubgroup).toSubring.comap A.subtype
  let χ : O ⧸ V.toSubgroup.subgroupOf O → S →* X.E := fun q => ((MulSemiringAction.toRingHom _ _ (ρ q.out)).comp (r.comp S.subtype) : S →+* X.E)
  have li := (linearIndependent_monoidHom S X.E).comp χ fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
    obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v h.na V V.isOpen (q.out⁻¹ * q'.out).1 fun z m l => by
      have zA := p0_A h i m l
      have : ρ q.out • r ⟨z, zA⟩ = ρ q'.out • r ⟨z, zA⟩ := DFunLike.congr_fun e ⟨⟨z, zA⟩, m⟩
      refine (p0_eq h (a := ⟨_, h.act _ _ zA⟩) (b := ⟨z, zA⟩)).1 ?_
      rw [h.eqv _ ⟨z, zA⟩ _ rfl, Subgroup.coe_mul, map_mul, mul_smul, ← this, Subgroup.coe_inv, map_inv, inv_smul_smul]
    have := V.toSubgroup.mul_mem (i c1) c2
    rwa [mul_inv_cancel_left] at this
  obtain ⟨z, hz⟩ := Function.ne_iff.1 fun e => one_ne_zero (Fintype.linearIndependent_iff.1 li (fun _ => 1) e (QuotientGroup.mk 1))
  have tr : ∀ z : S, ∃ t : A, t.1 ∈ fx (Qb p) T.af O ∧ r t = ∑ q, χ q z := fun z => by
    refine ⟨∑ q : O ⧸ V.toSubgroup.subgroupOf O, ⟨_, h.act q.out _ z.1.2⟩, (tower_mem_fixedField_iff T _ _).2 fun g o => ?_, ?_⟩
    · simp only [AddSubmonoidClass.coe_finsetSum, map_sum]
      exact Fintype.sum_equiv (MulAction.toPerm (⟨g, o⟩ : O)) _ _ fun q => (p0_orb O V z.2 ⟨g, o⟩ q).symm
    · rw [map_sum]
      exact Finset.sum_congr rfl fun q _ => h.eqv _ _ _ rfl
  obtain ⟨t, t1, t2⟩ := tr z
  obtain ⟨u, u1, u2⟩ := tr (z * ⟨a, (tower_mem_fixedField_iff T _ _).2 fun d o => o⟩)
  have t0 : r t ≠ 0 := by simpa [t2] using hz
  obtain ⟨c, c1, c2⟩ := p0_div h u t0
  refine ⟨c, c1 ▸ div_mem u1 t1, ?_⟩
  rw [c2, div_eq_iff t0, u2, t2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [map_mul, mul_comm]; exact congrArg (· * _) (f _ q.out.2)

theorem exists_pow_sub_abv_lt_one {a : T.KK} (l : v a ≤ 1) : ∃ n ≠ 0, ∃ b : A, v (a ^ n - b) < 1 := by
  classical
  have := p0_fin ρ.ker (isClosed_eq h.c continuous_const) (p0S T a)
  have := Fintype.ofFinite (ρ.ker ⧸ (p0S T a).toSubgroup.subgroupOf ρ.ker)
  have k : ∀ s : Finset (ρ.ker ⧸ (p0S T a).toSubgroup.subgroupOf ρ.ker), v (a ^ s.card - ∏ q ∈ s, T.af q.out a) < 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert q s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n]
      convert abv_sub_lt_of_lt_of_lt h.na (abv_mul_lt_of_lt_of_le_one ih l) (abv_mul_lt_of_lt_of_le_one (h.k.le q.out.2 a l) (et_int h.na ih (st_p1 l _))) using 2
      ring
  refine ⟨_, Finset.card_ne_zero.2 ⟨QuotientGroup.mk 1, Finset.mem_univ _⟩, ⟨_, (h.mem _).2 ⟨et_int h.na (k _) (st_p1 l _), fun g o => ?_⟩⟩, k _⟩
  rw [map_prod]
  exact Fintype.prod_equiv (MulAction.toPerm (⟨g, h.k.ge o⟩ : ρ.ker)) _ _ fun q => (p0_orb ρ.ker _ ((tower_mem_fixedField_iff T _ _).2 fun d o => o) ⟨g, h.k.ge o⟩ q).symm

theorem p0_up {W : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) : ∃ W', IsSpecialFibrePoint₂ p v W' ∧ ∀ a : A, a.1 ∈ W' ↔ r a ∈ W := by
  obtain ⟨O, E, _, _, π, hO, -, h0⟩ := s0_res h.na (by rw [s0_nat h.vc]; exact Padic.norm_p_lt_one : v (p : T.KK) < 1) ⊤
  simp only [Subfield.mem_top, true_and] at hO
  have l : A ≤ O := fun a m => (hO a).2 ((h.mem a).1 m).1
  obtain ⟨ι, k⟩ : ∃ ι : X.E →+* E, ∀ a, ι (r a) = π (Subring.inclusion l a) :=
    ⟨_, r.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h.rs) ⟨π.comp (Subring.inclusion l), fun a m => (h0 _).2 ((h.ker a).1 m)⟩⟩
  obtain ⟨Z, rfl⟩ := PadicSimpsonCocycles.exists_valuationSubring_extension ι W
  have s : ∀ a, v a < 1 → a ∈ (Z.toSubring.comap π).map O.subtype := fun a m => ⟨⟨a, (hO a).2 m.le⟩, show π _ ∈ Z from ((h0 ⟨a, (hO a).2 m.le⟩).2 m).symm ▸ Z.zero_mem, rfl⟩
  have e : ∀ a : A, a.1 ∈ (Z.toSubring.comap π).map O.subtype ↔ r a ∈ Z.comap ι := fun a => by
    rw [ValuationSubring.mem_comap, k]
    exact Subring.mem_map.trans ⟨fun ⟨b, m, e⟩ => (Subtype.ext e : b = Subring.inclusion l a) ▸ m, fun m => ⟨_, m, rfl⟩⟩
  refine ⟨⟨(Z.toSubring.comap π).map O.subtype, fun a => ?_⟩, ⟨?_, s, fun c m => ?_, ?_⟩, e⟩
  · rcases lt_trichotomy (v a) 1 with m | m | m
    · exact .inl (s a m)
    · have a0 : a ≠ 0 := fun e => by simp [e] at m
      let b : O := ⟨a, (hO a).2 m.le⟩
      let c : O := ⟨a⁻¹, (hO _).2 (by rw [map_inv₀, m, inv_one])⟩
      have : π c = (π b)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_one π]; exact congrArg π (Subtype.ext (inv_mul_cancel₀ a0)))
      exact (Z.mem_or_inv_mem (π b)).imp (fun m => ⟨b, m, rfl⟩) fun m => ⟨c, show π c ∈ Z from this ▸ m, rfl⟩
    · exact .inr (s _ ((map_inv₀ v a).trans_lt (inv_lt_one_of_one_lt₀ m)))
  · rintro _ ⟨b, -, rfl⟩
    exact (hO _).1 b.2
  · obtain ⟨a, d, i, j⟩ := p0_cst h m
    exact i ▸ (e a).2 (j ▸ w.2 _ (isAlgebraic_algebraMap d))
  · obtain ⟨b, m⟩ := not_forall.1 fun m => w.1 (top_unique fun b _ => m b)
    obtain ⟨a, rfl⟩ := h.rs b
    exact ⟨a, ((h.mem a).1 a.2).1, fun i => m ((e a).1 i)⟩

theorem p0_dn {W' : ValuationSubring T.KK} (P : IsSpecialFibrePoint₂ p v W') : ∃ W, IsPlaceTrivialOnConstants X.k W ∧ ∀ a : A, a.1 ∈ W' ↔ r a ∈ W := by
  have e : ∀ a : A, a.1 ∈ W' ↔ r a ∈ (W'.toSubring.comap A.subtype).map r := fun a =>
    ⟨fun m => ⟨a, m, rfl⟩, fun ⟨b, m, e⟩ => (mem_iff_mem_of_pow_sub_lt_one P one_ne_zero (by rw [pow_one]; exact (p0_eq h).1 e)).1 m⟩
  refine ⟨⟨(W'.toSubring.comap A.subtype).map r, h.rs.forall.2 fun a => ?_⟩, ⟨fun t => ?_, fun z a => ?_⟩, e⟩
  · by_cases n : r a = 0
    · exact .inl (n ▸ Subring.zero_mem _)
    obtain ⟨c, c1, c2⟩ := p0_div h 1 n
    rw [map_one, one_div] at c2
    exact (W'.mem_or_inv_mem a).imp (e a).1 fun m => c2 ▸ (e c).1 (by simpa [c1] using m)
  · obtain ⟨a, l, m⟩ := P.2.2.2
    obtain ⟨n, n0, b, i⟩ := exists_pow_sub_abv_lt_one h l
    exact m ((mem_iff_mem_of_pow_sub_lt_one P n0 i).2 ((e b).2 (t.ge trivial)))
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one X.k z (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    obtain ⟨b, d, i, j⟩ := (h.con _).1 ⟨c, rfl⟩
    exact ⟨b, show b.1 ∈ W' from i ▸ P.2.2.1 d ((h.vc d).ge.trans (i ▸ ((h.mem b).1 b.2).1)), j⟩

variable {W : ValuationSubring X.E} {W' : ValuationSubring T.KK} (P : IsSpecialFibrePoint₂ p v W') (e : ∀ a : A, a.1 ∈ W' ↔ r a ∈ W)
include P e
theorem stabilizes_place_of_smul_eq {d : Y.Q} (k : ρ d • W = W) : Kv (T.af d) W' := fun z => by
  by_cases l : v z ≤ 1
  · obtain ⟨n, n0, b, i⟩ := exists_pow_sub_abv_lt_one h l
    rw [mem_iff_mem_of_pow_sub_lt_one P n0 i, mem_iff_mem_of_pow_sub_lt_one P n0 (b := T.af d b) (by rwa [← map_pow, ← map_sub, h.iso]), e, e ⟨_, h.act d _ b.2⟩, h.eqv d b _ rfl]
    conv_lhs => rw [← k]
    exact ValuationSubring.smul_mem_pointwise_smul_iff
  · exact iff_of_false (fun m => l (h.iso d z ▸ P.1 _ m)) fun m => l (P.1 _ m)

theorem p0_lt (a : A) : W'.valuation a < 1 ↔ W.valuation (r a) < 1 := by
  by_cases n : r a = 0
  · exact iff_of_true (a1_small P ((h.ker a).1 n)) (by simp [n])
  obtain ⟨c, c1, c2⟩ := p0_div h 1 n
  have a0 : a.1 ≠ 0 := fun z => n (by rw [show a = 0 from Subtype.ext z, map_zero])
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, n, a0, false_or]
  simpa [c1, c2] using (e c).not

theorem uniformizer_of_residue_extendsImageOnConstants {O : Subgroup Y.Q} (o : DistinguishedElements T v ⊆ O) {s : A} (m : s.1 ∈ fx (Qb p) T.af O) (u : X.IsParameterAtPlace W (r s)) : IsParameterAt (fx (Qb p) T.af O) W' s ∧ r s ≠ 0 := by
  have n : r s ≠ 0 := fun z => u.1.1 (top_unique fun b _ => by_contra fun i => by
    have := u.2.2.2 b⁻¹ (by rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]; exact .inr i)
    rw [z, map_zero, le_zero_iff, map_eq_zero, inv_eq_zero] at this
    exact i (this ▸ zero_mem _))
  refine ⟨⟨m, (p0_lt h P e s).2 u.2.2.1, fun a i l => ?_⟩, n⟩
  let b : A := ⟨a, p0_A h o i (P.1 _ ((W'.valuation_le_one_iff _).1 l.le))⟩
  obtain ⟨c, c1, c2⟩ := p0_div h b n
  obtain ⟨t, ht⟩ := (W.valuation_le_iff _ _).1 (u.2.2.2 _ ((p0_lt h P e b).1 l))
  have s0 : s.1 ≠ 0 := fun z => n (by rw [show s = 0 from Subtype.ext z, map_zero])
  exact (W'.valuation_le_iff _ _).2 ⟨⟨c, (e c).2 (by rw [c2, ← ht, mul_div_cancel_right₀ _ n]; exact t.2)⟩, by rw [show ((⟨c, _⟩ : W') : T.KK) = b / s from c1, div_mul_cancel₀ _ s0]⟩
omit P e
theorem p0_top : Gd v D (fx (Qb p) T.af ⊤) x := h.oy ⊤ (Set.subset_univ _)
theorem p0_st (W : ValuationSubring X.E) (γ : X.F) (w : IsPlaceTrivialOnConstants X.k W) (k : γ • W = W) : γ = 1 := by
  obtain ⟨W', P, e⟩ := p0_up h w
  obtain ⟨d, rfl⟩ := h.s γ
  exact h.k.ge (h.st W' d P (stabilizes_place_of_smul_eq h P e k))
theorem derivation_mem_subring₂ (a : A) : D a ∈ A := (h.mem _).2 ⟨(p0_D h.top0A ((h.mem a).1 a.2).2).1.trans ((h.mem a).1 a.2).1, (p0_D h.top0A ((h.mem a).1 a.2).2).2⟩
theorem good_fixedField_comap (U : OpenSubgroup X.F) : Gd v D (fx (Qb p) T.af (U.toSubgroup.comap ρ)) x := h.oy (U.comap ρ h.c) (p0_in h _)

theorem exists_residue_logDeriv_eq₂ (U : OpenSubgroup X.F) {f : T.KK} (hf : f ∈ fx (Qb p) T.af (U.toSubgroup.comap ρ)) : ∃ (a : A) (g : X.E), X.IsFixedBySubgroup₆ U g ∧ a.1 = D f / f ∧ r a = X.d g / g ∧ (f ≠ 0 → ∃ (u : Qb p) (b : A), b = u • f ∧ r b = g ∧ v b = 1) := by
  by_cases f0 : f = 0
  · exact ⟨0, 0, fun _ _ => smul_zero _, by simp [f0], by simp, fun o => (o f0).elim⟩
  obtain ⟨N, ϖ, -, hA, -, hx⟩ := (good_fixedField_comap h U).1.2.1 {⟨f, hf⟩}
  obtain ⟨m, e⟩ := (hx f (hA ⟨f, hf⟩ (by simp))).1 f0
  rw [← norm_zpow] at e
  generalize ϖ ^ m = u at e
  have u0 : u ≠ 0 := norm_pos_iff.1 (e ▸ v.pos f0)
  have g1 : v (u⁻¹ • f) = 1 := by rw [Algebra.smul_def, map_mul, h.vc, e, ← norm_mul, inv_mul_cancel₀ u0, norm_one]
  have gL := IntermediateField.smul_mem _ hf (x := u⁻¹)
  let g : A := ⟨_, p0_A h (p0_in h _) gL g1.le⟩
  obtain ⟨c, c1, c2⟩ := p0_div h ⟨_, derivation_mem_subring₂ h g⟩ (b := g) fun z => ((h.ker g).1 z).ne g1
  refine ⟨c, r g, residue_fixed_of_mem_fixedField_comap₂ h gL, c1.trans ?_, by rw [c2, h.der g ⟨_, derivation_mem_subring₂ h g⟩ rfl], fun _ => ⟨_, g, rfl, rfl, g1⟩⟩
  change D (u⁻¹ • f) / (u⁻¹ • f) = _
  rw [D.map_smul, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ (by simpa using u0)]

end ProPGrothendieck.CurveTowers.W
