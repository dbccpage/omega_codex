import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem exists_injective_addChar_Qz (K : Type) [Field K] [CharZero K] [IsAlgClosed K] : ∃ ξ : AddChar RatModInt₂ K, Function.Injective ξ := by
  let e : ℚ → ℂ := fun x => Complex.exp (x * (2 * Real.pi * Complex.I))
  have ea x y : e (x + y) = e x * e y := by simp [e, add_mul, Complex.exp_add]
  have e1 x : e x = 1 ↔ ∃ n : ℤ, (n : ℚ) = x := by
    simp only [e, Complex.exp_eq_one_iff]
    exact exists_congr fun n => by rw [mul_left_inj' Complex.two_pi_I_ne_zero, eq_comm]; exact_mod_cast Iff.rfl
  have al x : e x ∈ algebraicClosure ℚ ℂ := mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow x.den_pos (by
    have : e x ^ x.den = e (x.den * x) := by simp only [e]; rw [← Complex.exp_nat_mul, ← mul_assoc]; push_cast; rfl
    rw [this, (e1 _).2 ⟨x.num, (Rat.den_mul_eq_num x).symm⟩]; exact isAlgebraic_one))
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  let ι : algebraicClosure ℚ ℂ →ₐ[ℚ] K := IsAlgClosed.lift
  have pe : Function.Periodic (fun x => ι ⟨e x, al x⟩) 1 := fun x => congrArg ι (Subtype.ext (by
    show e (x + 1) = e x
    rw [ea, (e1 1).2 ⟨1, by simp⟩, mul_one]))
  refine ⟨⟨pe.lift, (congrArg ι (Subtype.ext ((e1 0).2 ⟨0, by simp⟩))).trans (map_one ι), fun a b => ?_⟩, fun a b => ?_⟩
  · induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact (congrArg ι (Subtype.ext (ea _ _))).trans (map_mul ι _ _)
  · induction a using QuotientAddGroup.induction_on with | H a => ?_
    induction b using QuotientAddGroup.induction_on with | H b => ?_
    intro h
    have h : e a = e b := congrArg Subtype.val (ι.injective h)
    obtain ⟨m, hm⟩ := (e1 (-a + b)).1 (by rw [ea, ← h, ← ea]; exact (e1 _).2 ⟨0, by simp⟩)
    exact QuotientAddGroup.eq.2 ⟨m, by simpa using hm⟩
theorem exists_addSubgroup_graph {D T : Type} [AddCommGroup D] [AddCommGroup T] (P : AddSubgroup D) (Q : D → T → Prop) (u : ∀ h ∈ P, ∃! c, Q h c)
    (a : ∀ h ∈ P, ∀ h' ∈ P, ∀ c c', Q h c → Q h' c' → Q (h + h') (c + c')) : ∃ R : AddSubgroup (D × T), ∀ h c, (h, c) ∈ R ↔ h ∈ P ∧ Q h c := by
  have z c (k : Q 0 c) : c = 0 := by
    have := a 0 (zero_mem _) 0 (zero_mem _) c c k k
    rw [add_zero] at this
    simpa using (u 0 (zero_mem _)).unique this k
  refine ⟨⟨⟨⟨{x | x.1 ∈ P ∧ Q x.1 x.2}, fun x y => ⟨add_mem x.1 y.1, a _ x.1 _ y.1 _ _ x.2 y.2⟩⟩, zero_mem _, ?_⟩, fun {x} m => ⟨neg_mem m.1, ?_⟩⟩, fun _ _ => Iff.rfl⟩
  · obtain ⟨c, k, -⟩ := u 0 (zero_mem _)
    rwa [z c k] at k
  · obtain ⟨c, k, -⟩ := u _ (neg_mem m.1)
    have := a _ m.1 _ (neg_mem m.1) _ _ m.2 k
    rw [add_neg_cancel] at this
    rwa [eq_neg_of_add_eq_zero_right (z _ this)] at k
theorem aeval_prod_mem_of_stable_relation {D T : Type} [AddCommGroup D] [AddCommGroup T] {R : AddSubgroup (D × T)} {O : Module.End ℤ D} {S : Module.End ℤ T} (s : ∀ h c, (h, c) ∈ R → (O h, S c) ∈ R)
    {h c} (m : (h, c) ∈ R) (f : ℤ[X]) : (aeval O f h, aeval S f c) ∈ R := by
  induction f using Polynomial.induction_on with
  | C a => simpa using zsmul_mem m a
  | add f g a b => simpa using add_mem a b
  | monomial n a b => simpa only [pow_succ', mul_left_comm _ X, map_mul _ X, aeval_X, Module.End.mul_apply] using s _ _ b
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {M : Type} [AddCommGroup M] {𝓕 : Filter M} {l : X.Au → M} {N : ℕ} {χ : X.Au → ZMod N} {g g' s : X.Au}
theorem conjAction_mul₃ (a b : X.Au) (h : X.Au → M) : cj M (a * b) h = cj M a (cj M b h) := funext fun s => congrArg h (show (a * b)⁻¹ * s * (a * b) = b⁻¹ * (a⁻¹ * s * a) * b by group)
theorem conjAction_pow (a : X.Au) (m : ℕ) (h : X.Au → M) : cj M (a ^ m) h = (cj M a ^ m) h := by
  induction m with
  | zero => exact funext fun s => congrArg h (show (a ^ 0)⁻¹ * s * a ^ 0 = s by group)
  | succ m b => rw [pow_succ', conjAction_mul₃, b, pow_succ']; rfl
theorem Hm_map_zpow (h : A.IsHomExtendedByZero 𝓕 l) (m : s ∈ A.J) (a : ℤ) : l (s ^ a) = a • l s :=
  map_zpow (MonoidHom.mk' (fun s : A.J => Multiplicative.ofAdd (l s)) fun a b => h.1 _ a.2 _ b.2) ⟨s, m⟩ a
theorem Hm_map_inv (h : A.IsHomExtendedByZero 𝓕 l) (m : s ∈ A.J) : l s⁻¹ = - l s := by simpa using Hm_map_zpow h m (-1)
theorem conjAction_eq_self_of_mem_group (h : A.IsHomExtendedByZero 𝓕 l) (m : s ∈ A.J) : cj M s l = l := funext fun x => by
  show l (s⁻¹ * x * s) = l x
  by_cases k : x ∈ A.J
  · rw [h.1 _ (mul_mem (inv_mem m) k) _ m, h.1 _ (inv_mem m) _ k, Hm_map_inv h m]; abel
  · rw [h.2.1 _ k, h.2.1 _ (by rwa [A.J.mul_mem_cancel_right m, A.J.mul_mem_cancel_left (inv_mem m)])]
theorem J_le_Fx_Cs_and_Op (A : CurveWithCusps X) : A.J ≤ X.PointwiseFixingSubgroup X.ConstantField₃ ∧ A.IsCoveringGroup A.J := A.lv.elim fun S h => ⟨h.2.1.le.trans (Fx_le_Fx_of_subset Set.subset_union_right), le_rfl, ⟨S, h.1, h.2.1.ge⟩, fun _ _ _ _ m _ => m⟩
theorem Ig_of_mem_J {𝓖} (h : A.IsHomExtendedByZero 𝓖 χ) (m : s ∈ A.J) : IsInertiaFixingCharacter A χ s :=
  ⟨⟨fun x => by rw [A.J.mul_mem_cancel_right (inv_mem m), A.J.mul_mem_cancel_left m], fun V => ⟨fun c => inv_smul_smul s V ▸ (A.st _ c).2 _ (inv_mem m), fun c => (A.st _ c).2 _ m⟩⟩,
    res_eq_one_iff_fixes_Cs.2 ((J_le_Fx_Cs_and_Op A).1 m) ▸ one_mem _, conjAction_eq_self_of_mem_group h m⟩
theorem Ig_mul₂ (a : IsInertiaFixingCharacter A χ g) (b : IsInertiaFixingCharacter A χ g') : IsInertiaFixingCharacter A χ (g * g') :=
  ⟨⟨fun x => by rw [← b.1.1 x, ← a.1.1 (g' * x * g'⁻¹), mul_inv_rev]; simp only [mul_assoc], fun V => by rw [mul_smul, a.1.2, b.1.2]⟩, map_mul X.res _ _ ▸ mul_mem a.2.1 b.2.1, by rw [conjAction_mul₃, b.2.2, a.2.2]⟩
theorem inv_conj_mem_J_iff_of_Nm (a : A.NormalisesGroupAndCusps g) (s : X.Au) : g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J := by rw [← a.1]; simp [mul_assoc]
theorem Nm_ker_of_Ig (L : A.IsCoveringWithSameCusps U) (hU : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) (a : IsInertiaFixingCharacter A χ g) : U.NormalisesGroupAndCusps g :=
  ⟨fun x => by
    have : χ (g⁻¹ * (g * x * g⁻¹) * g) = χ (g * x * g⁻¹) := congrFun a.2.2 _
    rw [hU, hU, a.1.1, ← this]; simp [mul_assoc], L.2 ▸ a.1.2⟩
theorem Hm_cj₂ (a : A.NormalisesGroupAndCusps g) (h : A.IsHomExtendedByZero 𝓕 l) : A.IsHomExtendedByZero 𝓕 (cj M g l) := by
  refine ⟨fun x m y k => (congrArg l (by group)).trans (h.1 _ ((inv_conj_mem_J_iff_of_Nm a x).2 m) _ ((inv_conj_mem_J_iff_of_Nm a y).2 k)), fun x m => h.2.1 _ (mt (inv_conj_mem_J_iff_of_Nm a x).1 m), fun W w => ?_⟩
  obtain ⟨H, ⟨o1, ⟨S, f, o2⟩, o3⟩, k⟩ := h.2.2 W w
  refine ⟨H.comap (MulAut.conj g).symm.toMonoidHom, ⟨fun x m => (inv_conj_mem_J_iff_of_Nm a x).1 (o1 m), ⟨g '' S, f.image _, fun x m => o2 (g⁻¹ * x * g) (mem_Fx_iff_forall_apply_eq.2 fun y c => ?_)⟩, fun V v c x m e => o3 (g⁻¹ • V) (Pl_smul_valuationSubring v _) ?_ (g⁻¹ * x * g) ((inv_conj_mem_J_iff_of_Nm a x).2 m) ?_⟩, fun x m => k _ m⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Fx_iff_forall_apply_eq.1 m (g y) (c.imp (Set.mem_image_of_mem _) fun ⟨z, e⟩ => ⟨_, (c_res_eq_apply_c g z).trans (congrArg g e)⟩), ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · rwa [← a.2, smul_inv_smul]
  · rw [mul_smul, smul_inv_smul, mul_smul, e]
theorem Dd_cj₂ {q : ℕ} {h} (a : U.NormalisesGroupAndCusps g) (d : IsPrimaryTorsionCharacter U q h) : IsPrimaryTorsionCharacter U q (cj RatModInt₂ g h) := ⟨Hm_cj₂ a d.1, d.2.imp fun k e => by rw [← map_nsmul, e, map_zero]⟩
theorem exists_addSubgroup_mem_iff_Dd (U : CurveWithCusps X) (q : ℕ) : ∃ P : AddSubgroup (X.Au → RatModInt₂), ∀ h, h ∈ P ↔ IsPrimaryTorsionCharacter U q h := by
  refine ⟨⟨⟨⟨{h | IsPrimaryTorsionCharacter U q h}, fun {a b} ⟨x, k, e⟩ ⟨y, k', e'⟩ => ⟨⟨fun s m t n => ?_, fun s m => ?_, fun W w => ?_⟩, k + k', ?_⟩⟩, ⟨fun _ _ _ _ => by simp, fun _ _ => rfl, fun W w => ⟨_, (J_le_Fx_Cs_and_Op U).2, fun _ _ => w⟩⟩, 0, by simp⟩,
    fun {a} ⟨x, k, e⟩ => ⟨⟨fun s m t n => ?_, fun s m => ?_, fun W w => ?_⟩, k, by rw [smul_neg, e, neg_zero]⟩⟩, fun _ => Iff.rfl⟩
  · simp only [Pi.add_apply, x.1 s m t n, y.1 s m t n]; abel
  · simp [x.2.1 s m, y.2.1 s m]
  · obtain ⟨H, ⟨o1, ⟨S, f, o2⟩, o3⟩, z⟩ := x.2.2 {0} rfl
    obtain ⟨H', ⟨-, ⟨S', f', o2'⟩, o3'⟩, z'⟩ := y.2.2 {0} rfl
    refine ⟨H ⊓ H', ⟨inf_le_left.trans o1, ⟨S ∪ S', f.union f', fun s m => ⟨o2 s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_left) m), o2' s (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) m)⟩⟩,
      fun V v c s m e => ⟨o3 V v c s m e, o3' V v c s m e⟩⟩, fun s m => ?_⟩
    rwa [Pi.add_apply, show a s = 0 from z s m.1, show b s = 0 from z' s m.2, add_zero]
  · rw [smul_add, pow_add, mul_smul _ _ b, e', mul_comm, mul_smul, e]; simp
  · simp only [Pi.neg_apply, x.1 s m t n]; abel
  · simp [x.2.1 s m]
  · obtain ⟨H, o, z⟩ := x.2.2 {0} rfl
    exact ⟨H, o, fun s m => by rwa [Pi.neg_apply, show a s = 0 from z s m, neg_zero]⟩
theorem exists_not_dvd_Ac {𝓖} (h : A.IsHomExtendedByZero 𝓖 χ) {v : SheetVertexData X} (x : IsArtinSchreierVertex A v χ) (m : s ∈ A.J) (e : p • χ s = 0) (n : χ s ≠ 0) : ∃ j : ℕ, ¬ p ∣ j ∧ v.ShiftsReductionBy s j := by
  obtain ⟨-, J, sh, -, -, y⟩ := x
  have k s (m : s ∈ A.J) (e : p • χ s = 0) W (w : W ∈ v.P) : s • W ∈ v.P ∧ X.ev (s • W) v.t = X.ev W v.t := by
    have c a := mem_Fx_iff_forall_apply_eq.1 ((J_le_Fx_Cs_and_Op A).1 m) _ ⟨a, rfl⟩
    have t : s v.t = v.t := mem_Fx_iff_forall_apply_eq.1 (J m) _ rfl
    have b := ev_smul_apply_of_fixes_c w.1.1 c ((sh.2.2.2.1 _ w.1.2.2).2.2 W ⟨w.1.1, w.1.2.1, rfl⟩).1
    have t' := ev_smul_apply_of_fixes_c w.1.1 c w.1.2.1
    rw [sh.2.2.1 s ⟨m, e⟩] at b
    rw [t] at t'
    exact ⟨⟨smul_mem_PP_of_mem_Fx_insert_Cs (mem_Fx_insert_Cs_iff.2 ⟨t, c⟩) w.1, b ▸ w.2⟩, t'⟩
  obtain ⟨j, a, b⟩ := (y s m e).2 n
  refine ⟨j, a, Set.Subset.antisymm ?_ fun W w => ⟨_, (k _ (inv_mem m) (by rw [Hm_map_inv h m, smul_neg, e, neg_zero]) W w).1, smul_inv_smul _ _⟩, fun W w => ⟨by simp [SheetVertexData.S, (k s m e W w).2], b W w⟩⟩
  rintro _ ⟨W, w, rfl⟩
  exact (k s m e W w).1
end
theorem inertiaActionOnFaithfulPart_of : LevelsRanksParameters → EulerRankExistsUnique → SheetFunctionsSeriesZerosUnits → SheetWeierstrassFactorization → WildInertiaAndTameGroup → A0 → S3 → S4 → F3 → F4 → A3 → InertiaActionOnFaithfulPart := by
  intro _ _ _ _ wi a0 s3 s4 _ f4 a3 p pp X hp A U q n χ o k v hC hq hn hχ L hU ho o1 hv g i k' u' u hu hg ac hu' kil
  have N0 : n * p ≠ 0 := fun e => hn (e ▸ dvd_zero q)
  have : NeZero (n * p) := ⟨N0⟩
  have : Fact q.Prime := ⟨hq⟩
  have n0 : 0 < n := Nat.pos_of_ne_zero (left_ne_zero_of_mul N0)
  obtain ⟨r, hr⟩ := (wi p hp 1).2.2.1
  obtain ⟨ξ, hξ⟩ := exists_injective_addChar_Qz (Qb p)
  obtain ⟨τ, hτ, -⟩ := (a0 p hp).1 1 1 0 (by simp)
  simp only [pow_zero, pow_one, one_pow, one_mul, Nat.cast_one] at hτ
  obtain ⟨τp, c, an⟩ := a3 p hp q hq (fun e => hn (e ▸ dvd_mul_left _ _)) τ hτ
  have zp (a : ℤ) : χ (o ^ a) = a := by rw [Hm_map_zpow hχ ho, o1, zsmul_one]
  obtain ⟨j, pj, aj⟩ := exists_not_dvd_Ac hχ (hv i).1 (zpow_mem ho n) (by rw [zp, nsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, mul_comm p, ZMod.natCast_self]) (by
    rw [zp, Int.cast_natCast, ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt n0 (lt_mul_of_one_lt_right n0 pp.out.one_lt))
  obtain ⟨⟨H, pe, aH⟩, fin⟩ := f4 p q n j (DivisorClassGroup₂ p) τ c pp.out hq hn pj τp an
  set S := LinearMap.funLeft ℤ (DivisorClassGroup₂ p) (· + (1 : ℤ))
  have qH : q • H = 0 := by simpa using (aH (C (q : ℤ))).2 (by simp)
  obtain ⟨h, dh, sh⟩ := s3 p X hp A U q n χ o k v hC hq hn hχ L hU ho o1 hv r ξ (fun _ a => H a.1) 1 hr hξ (by ext _ a; simpa using congrFun qH a.1)
  have s4 := fun h => s4 p X hp A U q n χ o k v hC hq hn hχ L hU ho o1 hv r ξ i h hr hξ
  obtain ⟨P, hP⟩ := exists_addSubgroup_mem_iff_Dd U q
  obtain ⟨R, hR⟩ := exists_addSubgroup_graph P (IsReducedClassOfCharacter U (v i) r ξ) (fun h m => (s4 h ((hP h).1 m)).1) fun h m h' m' c c' a b => ((s4 h ((hP h).1 m)).2 c a).1 h' c' ((hP h').1 m') b
  simp only [hP] at hR
  have dd {g x} (a : IsInertiaFixingCharacter A χ g) (d : IsPrimaryTorsionCharacter U q x) := Dd_cj₂ (Nm_ker_of_Ig L hU a) d
  have mv {x c g j} (m : (x, c) ∈ R) (a : IsInertiaFixingCharacter A χ g) (b : (v i).ShiftsReductionBy g j) : (cj RatModInt₂ g x, (τ ^ j) c) ∈ R := (hR _ _).2 ⟨dd a ((hR _ _).1 m).1, ((s4 x ((hR _ _).1 m).1).2 c ((hR _ _).1 m).2).2 g j τ a b hτ⟩
  have un {x c c'} (m : (x, c) ∈ R) (m' : (x, c') ∈ R) : c = c' := (s4 x ((hR _ _).1 m).1).1.unique ((hR _ _).1 m).2 ((hR _ _).1 m').2
  have eq {x a b} (d : IsPrimaryTorsionCharacter U q x) (m : a⁻¹ * b ∈ U.J) : cj RatModInt₂ b x = cj RatModInt₂ a x := by rw [← mul_inv_cancel_left a b, conjAction_mul₃, conjAction_eq_self_of_mem_group d.1 m]
  let R' : AddSubgroup ((X.Au → RatModInt₂) × (ℤ → DivisorClassGroup₂ p)) := ⨅ a : ℤ, R.comap ((cj RatModInt₂ (o ^ a)).toAddMonoidHom.prodMap (Pi.evalAddMonoidHom _ a))
  have hR' x F : (x, F) ∈ R' ↔ ∀ a : ℤ, (cj RatModInt₂ (o ^ a) x, F a) ∈ R := AddSubgroup.mem_iInf
  have d' {x F} (m : (x, F) ∈ R') : IsPrimaryTorsionCharacter U q x := by
    have := ((hR _ _).1 ((hR' _ _).1 m (0 : ℕ))).1
    rwa [zpow_natCast, conjAction_pow] at this
  have so x F (m : (x, F) ∈ R') : (cj RatModInt₂ o x, S F) ∈ R' := (hR' _ _).2 fun a => by rw [← conjAction_mul₃, ← zpow_add_one]; exact (hR' _ _).1 m (a + 1)
  have su {x F w} (m : (x, F) ∈ R') (j : w ∈ A.J) : (cj RatModInt₂ w x, aeval S (Polynomial.X ^ (χ w).val : ℤ[X]) F) ∈ R' := by
    have := aeval_prod_mem_of_stable_relation so m (Polynomial.X ^ (χ w).val)
    rwa [aeval_X_pow (cj RatModInt₂ o), ← conjAction_pow, ← zpow_natCast, eq (a := w) (d' m) ((hU _).2 ⟨mul_mem (inv_mem j) (zpow_mem ho _), by rw [hχ.1 _ (inv_mem j) _ (zpow_mem ho _), Hm_map_inv hχ j, zp]; simp⟩)] at this
  have sg {x F} (m : (x, F) ∈ R') : (cj RatModInt₂ g x, aeval S (Polynomial.X ^ (χ u).val : ℤ[X]) F) ∈ R' := (hR' _ _).2 fun a => by
    have := mv ((hR' _ _).1 (su m hu) a) (Ig_mul₂ (Ig_of_mem_J hχ (inv_mem hu)) hg) ac
    have oa := zpow_mem ho a
    have j := (inv_conj_mem_J_iff_of_Nm hg.1 _).2 (mul_mem hu oa)
    have e : χ (g⁻¹ * (u * o ^ a) * g) = χ (u * o ^ a) := congrFun hg.2.2 _
    rw [← conjAction_mul₃, ← conjAction_mul₃, pow_zero, ← eq (b := o ^ a * g) (d' m), conjAction_mul₃] at this
    · exact this
    · rw [show (u⁻¹ * g * o ^ a * u)⁻¹ * (o ^ a * g) = (o ^ a * u)⁻¹ * (g⁻¹ * (u * o ^ a) * g) by group]
      exact (hU _).2 ⟨mul_mem (inv_mem (mul_mem oa hu)) j, by rw [hχ.1 _ (inv_mem (mul_mem oa hu)) _ j, e, Hm_map_inv hχ (mul_mem oa hu), hχ.1 _ oa _ hu, hχ.1 _ hu _ oa]; abel⟩
  have hH : (h, H) ∈ R' := (hR' _ _).2 fun a => by
    have ex (a : ℤ) : ∃ c, (cj RatModInt₂ (o ^ a) h, c) ∈ R := have d := dd (Ig_of_mem_J hχ (zpow_mem ho a)) dh; (s4 _ d).1.exists.imp fun c e => (hR _ _).2 ⟨d, e⟩
    have st (a : ℤ) {c} (m : (cj RatModInt₂ (o ^ a) h, c) ∈ R) : (cj RatModInt₂ (o ^ (a + n)) h, (τ ^ j) c) ∈ R := by
      rw [add_comm, zpow_add, conjAction_mul₃]; exact mv m (Ig_of_mem_J hχ (zpow_mem ho _)) aj
    have inj : Function.Injective (τ ^ j : Module.End ℤ (DivisorClassGroup₂ p)) := ((Module.End.isUnit_iff _).1 ((IsUnit.of_pow_eq_one τp pp.out.ne_zero).pow j)).1
    have N1 : (0 : ℤ) < n := Nat.cast_pos.2 n0
    rw [← Int.emod_add_mul_ediv a n]
    induction a / n using Int.induction_on with
    | zero =>
      obtain ⟨b, e⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg a N1.ne')
      have lt := Int.emod_lt_of_pos a N1
      rw [mul_zero, add_zero, e, zpow_natCast]
      exact (hR _ _).2 ⟨dd (Ig_of_mem_J hχ (pow_mem ho _)) dh, sh i ⟨b, by omega⟩⟩
    | succ m b => rw [mul_add, mul_one, ← add_assoc, pe]; exact st _ b
    | pred m b =>
      obtain ⟨c, e⟩ := ex (a % n + n * (-m - 1))
      rw [show a % n + n * (-m : ℤ) = a % n + n * (-m - 1) + n by ring, pe] at b
      exact inj (un (st _ e) b) ▸ e
  obtain ⟨f, hf⟩ := cyclotomic.dvd_X_pow_sub_one (n * p) ℤ
  have h1 := aeval_prod_mem_of_stable_relation so hH f
  have k0 := kil _ ⟨d' h1, by
    rw [← Module.End.mul_apply, ← map_mul, ← hf, map_sub, aeval_X_pow, map_one, LinearMap.sub_apply, ← conjAction_pow, ← zpow_natCast, conjAction_eq_self_of_mem_group dh.1 ((hU _).2 ⟨zpow_mem ho _, by rw [zp, Int.cast_natCast, ZMod.natCast_self]⟩)]
    exact sub_self _⟩
  have ls (l : List (Fin k')) {x F} (m : (x, F) ∈ R') : ((l.map fun j => cj RatModInt₂ g - cj RatModInt₂ (u' j)).prod x, aeval S (l.map fun j => Polynomial.X ^ (χ u).val - Polynomial.X ^ (χ (u' j)).val : List ℤ[X]).prod F) ∈ R' := by
    induction l with
    | nil => simpa using m
    | cons a l b =>
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, map_mul, map_sub]
      exact sub_mem (sg b) (su b (hu' a))
  have h2 := ls (List.finRange k') h1
  rw [← List.ofFn_eq_map, k0, ← Fin.prod_univ_def, ← Module.End.mul_apply, ← map_mul] at h2
  have h3 := (aH _).1 (funext fun a => un ((hR' _ _).1 h2 a) ((hR' _ _).1 (zero_mem R') a))
  have sp : (Polynomial.X ^ (n * p) - 1 : (ZMod q)[X]).Separable := X_pow_sub_one_separable_iff.2 (mt (ZMod.natCast_eq_zero_iff _ _).1 hn)
  have hf' := congrArg (Polynomial.map (Int.castRingHom (ZMod q))) hf
  simp only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one, Polynomial.map_mul, map_cyclotomic_int, Polynomial.map_prod] at hf' h3
  obtain ⟨a, e⟩ := fin k' _ _ ((hf' ▸ sp).isCoprime.dvd_of_dvd_mul_right h3)
  exact ⟨a, by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 e⟩
end ProPGrothendieck.CurvesOverTowers
