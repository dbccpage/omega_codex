import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Filter Topology IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
open ProPGrothendieck.AbsoluteGenusZero.N (GaloisGroupOverLine)
open AbsoluteGrothendieck.L0 (Qb)
open Multiplicative
theorem exists_zmod_power_hom_of_root_of_unity {p m : ℕ} [hp : Fact p.Prime] {R : Type} [Field R] {θ : R} (h : IsPrimitiveRoot θ (p ^ m)) : ∃ Z : Multiplicative (ZMod (p ^ m)) →* R, (∀ n : ℕ, Z (ofAdd n) = θ ^ n) ∧ (∀ x, Z x = θ ^ x.toAdd.val) ∧
    ∀ t : ℤ_[p], θ ^ t.appr m = Z (ofAdd (PadicInt.toZModPow m t)) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have a : ∀ n : ℕ, θ ^ (n : ZMod (p ^ m)).val = θ ^ n := fun n => (AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq h this.1).2 (ZMod.natCast_zmod_val _)
  exact ⟨⟨⟨fun x => θ ^ x.toAdd.val, by simp⟩, fun x y => by rw [← pow_add, ← a (_ + _)]; simp⟩, a, fun _ => rfl, fun t => (a _).symm⟩
set_option maxHeartbeats 800000 in
theorem k1_of (lc : S.LC) (tt : S.TT) (mb : MotivesForAllParts) : K1 := by
  classical
  intro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 hy ι Y lx F _ _ _ u r fd O o sO
  obtain ⟨⟨C₀, mc⟩, ⟨ζ, hζ⟩, ⟨k, f, fk, fc, hf⟩, -⟩ := id fd
  obtain ⟨π, hπ⟩ := AbsoluteGenusZero.N.v0_pi (k := k) (u := u)
  have ai := (algebraMap (Qb p) F).injective
  have l : k1L r f π := ⟨fk, fc, fun γ => ⟨fun y => (hf γ).1.elim fun t a => (a.2 y).trans (ai ((a.1 _).symm.trans (hπ γ _))), hπ γ, (hf γ).2⟩⟩
  have n0 : ∀ m, NeZero (p ^ m) := fun m => ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have u0 : ∀ j : ℕ, u - j ≠ 0 := fun j e => k1_tr fd (sub_eq_zero.1 e ▸ isAlgebraic_natCast j)
  choose t t0 t1 using fun (m : ℕ) (j : Fin 2) => show ∃ t : Y.D →* Multiplicative (ZMod (p ^ m)), IsLocallyConstant t ∧ (∀ i : Fin 2, t (Y.c i.castSucc) = ofAdd (if i = j then 1 else 0)) ∧ t (Y.c 2) = ofAdd (-1) from
    (Y.T.univ (Multiplicative (ZMod (p ^ m))) (.of_card (Nat.card_zmod (p ^ m))) nofun nofun ![ofAdd (if 0 = j then 1 else 0), ofAdd (if 1 = j then 1 else 0), ofAdd (-1)] (by fin_cases j <;> simp [CuspidalExtension.rel])).exists.imp fun t a =>
      ⟨a.1, Fin.forall_fin_two.2 ⟨a.2.2.2 0, a.2.2.2 1⟩, a.2.2.2 2⟩
  choose v hv using fun (m : ℕ) (j : Fin 2) => IsAlgClosed.exists_pow_nat_eq (u - (j : ℕ)) (NeZero.pos (p ^ m))
  have v0 : ∀ m j, v m j ≠ 0 := fun m j => ne_zero_pow (n0 m).1 ((hv m j).trans_ne (u0 _))
  choose Z Z1 Z2 Z3 using fun m => exists_zmod_power_hom_of_root_of_unity (hζ m).1
  have ku : ∀ m (j : Fin 2) y, y ^ p ^ m = u - (j : ℕ) → ∀ s, s.1 y = Z m (t m j (r s)) • y := fun m j y a s => Z2 m _ ▸ (hζ m).2 j y _ a (t0 m j) (t1 m j).1 s
  have cm : ∀ m, ζ (m + 1) ^ p = ζ m := fun m => by
    obtain ⟨s, e⟩ := mc.2.2.1 (Y.c 0)
    have a : ∀ m, Z m (t m 0 (r s)) = ζ m := fun m => by rw [e, show t m 0 (Y.c 0) = _ from (t1 m 0).1 0]; simpa using Z1 m 1
    have := ku m 0 (v (m + 1) 0 ^ p) (by rw [← pow_mul, ← pow_succ', hv]) s
    rw [map_pow, ku _ 0 _ (hv _ _), smul_pow, a, a] at this
    exact smul_left_injective _ (pow_ne_zero _ (v0 _ _)) this
  refine (k.fixingSubgroup_isOpen.eventually_mem (one_mem _)).mono fun σ σk e a1 a2 a3 a4 => ?_
  obtain ⟨γ₀, rfl, rfl⟩ := k1_on fd p2 l a1 a2 fun c m => σk ⟨c, m⟩
  have sz := fun m => a4 m _ (hζ m).1.pow_eq_one
  obtain ⟨κ, k1, k2, k3⟩ := exists_continuous_kummer_character₂ (fun m => (hζ m).1) cm (π γ₀) sz
  choose α hα using fun j : Fin 2 => exists_kummer_exponent_of_fixed (fun m => (hζ m).1.map_of_injective ai) (fun m => by rw [← map_pow, cm]) γ₀.toRingEquiv.toRingHom (fun m => (hπ _ _).trans (congrArg _ (sz m))) (u0 j)
    ((map_sub ..).trans (by rw [map_natCast]; exact congrArg (· - _) (k1_u γ₀)))
  refine ⟨-Function.update κ 0 1, α 0, α 1, (k1.congr ((eventually_ne_nhds one_ne_zero).mono fun x a => (Function.update_of_ne a ..).symm)).neg, fun x a y b => by simp [a, b, k2, add_comm], fun m w c a b => neg_ne_zero.2 ?_, fun U hU => ?_⟩
  · by_cases c0 : (c : ℚ_[p]) = 0
    · simp [c0]
    exact Function.update_of_ne c0 1 κ ▸ fun z => b (by rw [k3 c c0 m w (by simpa), z, Z3]; simp)
  choose k' J l' zk j1 j2 using fun m => exists_finite_level_containing_root fd p2 l (U m) (hU m).2 (ζ (m + 1))
  choose 𝓕 f1 f2 f3 using fun m => lc p F (k' m) u (π.comp (J m))
  refine ⟨𝓕, fun m => ⟨f1 m, f2 m⟩, fun a b pa b0 ab => (tt p a b (by rintro rfl; simp at pa) b0 ab).and ((eventually_gt_atTop (a.natAbs + b.natAbs)).mono fun m h => h.trans ((Nat.lt_pow_self hp.1.one_lt).trans (pow_lt_pow_right₀ hp.1.one_lt m.lt_succ_self))) |>.mono
    fun m ⟨tm, lm⟩ θ ψ A θ1 lψ pq hψ uψ inj st => ?_⟩
  have a0 : a ≠ 0 := by rintro rfl; simp at pa
  obtain ⟨γ, e₀⟩ := j2 m γ₀ (hU m).1 (sz _)
  obtain ⟨W, W1, W2, W3⟩ := exists_zmod_power_hom_of_root_of_unity θ1
  let i : Y.D →* O := Y.i.toMonoidHom.codRestrict O fun d => sO ⟨d, rfl⟩
  let T := t (m + 1) 0 ^ a * t (m + 1) 1 ^ b
  have W4 : ∀ c : ℤ, W (ofAdd 1 ^ c) = θ ^ c := fun c => by rw [map_zpow, show W (ofAdd 1) = θ by simpa using W1 1]
  have T0 : T (Y.c 0) = ofAdd 1 ^ a := by simp [T, show t _ 0 (Y.c 0) = _ from (t1 _ 0).1 0, show t _ 1 (Y.c 0) = _ from (t1 _ 1).1 0]
  have T1 : T (Y.c 1) = ofAdd 1 ^ b := by simp [T, show t _ 0 (Y.c 1) = _ from (t1 _ 0).1 1, show t _ 1 (Y.c 1) = _ from (t1 _ 1).1 1]
  have c2 : Y.c 2 = (Y.c 0 * Y.c 1)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [CuspidalExtension.rel, mul_assoc, LocalTripod.c] using Y.T.one)
  have p0 := (hψ (i (Y.c 0))).1 rfl
  have p1 := (hψ (i (Y.c 1))).2 rfl
  have eT : ∀ d, ψ (i d) = W (T d) := CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ Y.T ((ψ.comp i).toHomUnits.eqLocus (W.comp T).toHomUnits) (by
      convert isClosed_eq (lψ.comp_continuous (Y.i.continuous.subtype_mk fun d => sO ⟨d, rfl⟩)).continuous (((t0 (m + 1) 0).comp₂ (t0 (m + 1) 1) fun x y => W (x ^ a * y ^ b)).continuous) using 1
      exact Set.ext fun _ => Units.ext_iff) nofun nofun (by
      have h0 : Y.c 0 ∈ (ψ.comp i).toHomUnits.eqLocus (W.comp T).toHomUnits := Units.ext (p0.trans ((congrArg W T0).trans (W4 a)).symm)
      have h1 : Y.c 1 ∈ (ψ.comp i).toHomUnits.eqLocus (W.comp T).toHomUnits := Units.ext (p1.trans ((congrArg W T1).trans (W4 b)).symm)
      intro j; fin_cases j
      exacts [h0, h1, show Y.c 2 ∈ _ from c2 ▸ inv_mem (mul_mem h0 h1)]) |> fun h d => congrArg Units.val (h d)
  obtain ⟨y, ey⟩ : ∃ y, y = v (m + 1) 0 ^ a * v (m + 1) 1 ^ b := ⟨_, rfl⟩
  have y0 : y ≠ 0 := ey ▸ mul_ne_zero (zpow_ne_zero _ (v0 _ _)) (zpow_ne_zero _ (v0 _ _))
  have yn : y ^ p ^ (m + 1) = u ^ a * (u - 1) ^ b := by rw [ey, mul_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm, zpow_comm _ b, zpow_natCast, zpow_natCast, hv, hv]; simp
  have sy : ∀ s, s.1 y = Z _ (T (r s)) • y := fun s => by simp only [ey, T, map_mul, map_zpow₀, ku _ _ _ (hv _ _), MonoidHom.mul_apply, MonoidHom.zpow_apply, map_zpow, Algebra.smul_def, mul_zpow]; ring
  obtain ⟨s₀, s1⟩ : ∃ s, T (r s) = ofAdd 1 := by
    obtain ⟨c, c', e⟩ := ((Nat.prime_iff_prime_int.1 hp.1).coprime_iff_not_dvd.2 pa).pow_left (m := m + 1)
    obtain ⟨s, hs⟩ := mc.2.2.1 (Y.c 0 ^ c')
    refine ⟨s, ?_⟩
    rw [hs, map_zpow, T0, ← zpow_mul, ← ofAdd_zsmul, zsmul_one, mul_comm, eq_sub_of_add_eq' e, ← Nat.cast_pow]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero, Int.cast_one]
  obtain ⟨d, hd⟩ := k1_mk (k := k' m) (u := u) s₀.1.toRingEquiv (s₀.1.commutes ⟨u, mem_adjoin_simple_self _ u⟩) fun c _ => k1_gc s₀ c
  have d1 : ∀ z, d z = s₀.1 z := DFunLike.congr_fun hd
  have d2 : ψ (i (r s₀)) = θ := by rw [eT, s1]; simpa using W4 1
  have ne : ∀ c : ℤ, c ≠ 0 → c.natAbs ≤ a.natAbs + b.natAbs → θ ^ c ≠ 1 := fun c h q w => h (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((θ1.zpow_eq_one_iff_dvd c).1 w) (q.trans_lt lm))
  obtain ⟨cv, g₁, g1, g2, g3⟩ := k1_pt fd p2 (l' m) o i (fun _ => rfl) lψ θ1 (hζ _).1 pq y0 (fun s => ⟨_, Z2 _ _ ▸ sy s, (eT _).trans (W2 _)⟩) d1 d2 (U m) (fun γ => (j1 m γ).2) uψ inj
    (fun γ => st (_, _) ((l' m).2.2 γ).1 (j1 m γ).2 (normalizes_range_leaf_inclusion fd (l' m) γ)) (fun Γ H η => mb p g n K Ω P E X p2 hy lx ι ⟨O, o⟩ ψ Γ H η lψ) fun j => by
      fin_cases j
      exacts [p0.trans_ne (ne a a0 (by omega)), p1.trans_ne (ne b b0 (by omega)), show ψ (i (Y.c 2)) ≠ 1 by
        rw [c2, map_inv, map_inv, map_mul, map_mul, p0, p1, ← zpow_add₀ (θ1.ne_zero (n0 _).1)]; exact inv_ne_one.2 (ne _ ab (by omega))]
  obtain ⟨pd, fd'⟩ := k1_ge fd p2 (l' m) d1
  replace f3 := f3 m
  clear tt mb lc hf
  have hπ' := fun γ => ((l' m).2.2 γ).2.1
  generalize hN : a * _ + b * _ + a * α 0 + b * α 1 = N
  have cc : AbsoluteGenusZero.N.IsCyclicCoveringOfLine y (π.comp (J m)) d m := ⟨p2, (l' m).1, cv, hπ', pd, y0, yn ▸ mul_mem (zpow_mem (mem_adjoin_simple_self _ u) a) (zpow_mem (sub_mem (mem_adjoin_simple_self _ u) (one_mem _)) b),
    ⟨_, zk m⟩, .of_map_of_injective (f := (k' m).val) (hζ _).1 (k' m).val.injective, by rw [d1, sy, s1, show Z _ (ofAdd 1) = _ by simpa using Z1 (m + 1) 1, Algebra.smul_def]; rfl⟩
  have ab' : (a + b : ℚ_[p]) ≠ 0 := by exact_mod_cast ab
  have ab'' : (a + b : Qb p) ≠ 0 := by exact_mod_cast ab
  have q1 : (a / (a + b) : ℚ_[p]) ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 a0) ab'
  have q2 : (b / (a + b) : ℚ_[p]) ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 b0) ab'
  obtain ⟨w₁, h₁⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] (Qb p) (a / (a + b))) (NeZero.pos (p ^ (m + 1)))
  obtain ⟨w₂, h₂⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[p] (Qb p) (b / (a + b))) (NeZero.pos (p ^ (m + 1)))
  have pg : π.comp (J m) (d ^ (-N).appr (m + 1) * γ) = π γ₀ := by rw [map_mul, map_pow, pd, one_pow, one_mul, ← e₀]; rfl
  have dn : ∀ (c : ℕ) z, (d ^ c) z = (s₀ ^ c).1 z := fun c => c.rec (fun _ => rfl) fun c q z => by rw [pow_succ, pow_succ, AlgEquiv.mul_apply, q, d1]; rfl
  replace tm := tm F _ u y _ d (d ^ (-N).appr (m + 1) * γ) (w₁ ^ a * (-w₂) ^ b) cc yn (by
      rw [mul_pow, ← zpow_natCast, ← zpow_natCast, zpow_comm, zpow_comm _ b, zpow_natCast, zpow_natCast, (hp.1.odd_of_ne_two p2).pow.neg_pow, h₁, h₂, div_sub_one ab'']; simp [neg_div]) (pg ▸ a3 :) (by
    have gy : γ y = Z (m + 1) (ofAdd (PadicInt.toZModPow _ (a * α 0 + b * α 1))) • y := by
      have := fun j => hα j _ _ (hv (m + 1) j)
      rw [← (j1 m γ).1, e₀]
      simp only [← map_pow, Z3] at this
      simp only [ey, map_mul, map_zpow₀, show ∀ j, γ₀ (v _ j) = _ from this, map_add, map_intCast, ← zsmul_eq_mul, map_zsmul, ofAdd_add, ofAdd_zsmul, map_zpow, Algebra.smul_def (R := Qb p), mul_zpow]; ring
    rw [Algebra.smul_def, map_mul, hπ', pg, AlgEquiv.mul_apply, dn, gy, Algebra.smul_def, map_mul, k1_gc, sy, map_pow, map_pow, s1, ← ofAdd_nsmul, nsmul_one, AbsoluteGenusZero.cast_appr_eq_toZModPow, ← hN, Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    have z0 := fun x => (Z (m + 1)).toHomUnits x |>.ne_zero
    simp only [MonoidHom.coe_toHomUnits] at z0
    simp only [map_inv₀, map_mul, map_zpow₀, map_neg, k3 _ q1 _ _ h₁, k3 _ q2 _ _ h₂, Z3, Pi.neg_apply, Function.update_of_ne q1, Function.update_of_ne q2, map_add, map_intCast, ← zsmul_eq_mul, map_zsmul, ofAdd_add, ofAdd_neg, ofAdd_zsmul, map_zpow,
      map_inv, ← mul_neg, mul_zpow, inv_zpow]
    field_simp [z0, zpow_ne_zero])
  have := k1_gal (k := k' m) fd
  have fin : FiniteDimensional ℚ_[p] ℚ_[p]⟮θ⟯ := adjoin.finiteDimensional (.of_pow (NeZero.pos _) (θ1.pow_eq_one ▸ isIntegral_one))
  have ky : ∀ s, ψ (i (r s)) = 1 ↔ s.1 y = y := fun s => by
    rw [eT, sy, W2, Z2, ← pow_zero θ, AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq θ1 (n0 _).1, ← AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq (hζ _).1 (n0 _).1, ← (smul_left_injective _ y0).eq_iff, pow_zero, one_smul]
  have ev := g3 (fun c => ∀ᶠ Z in 𝓕 m, S.BoundedHomCondition y (π.comp (J m)) d ((d ^ (-N).appr (m + 1) * γ) ^ 2) g₁ Z → c) (.of_forall fun _ _ => trivial) (fun _ _ h q => q.mono fun _ w z => h (w z)) (f3 y d _ m _ g₁ cc tm ⟨k1_fd o (d2.trans_ne (by simpa using ne 1 one_ne_zero (by omega))) _, fun γ a b => LinearMap.ext fun v => Subtype.ext (by
    obtain ⟨s, s1, s2⟩ := exists_geometric_of_proj_eq_one fd p2 (l' m) a
    simpa [(ky s).2 (s1 y ▸ b)] using g2 γ _ s2 v)⟩)
  obtain ⟨N₁, n1, N₂, n2, n3⟩ := mem_nhds_prod_iff.1 ((((e1_gal y) {y}).isClosed_compl.isCompact.image ((l' m).2.1.prodMk (continuous_galois_projection fd (l' m)))).isClosed.isOpen_compl.mem_nhds (x := (1, 1)) (by
    rintro ⟨γ, a, b⟩
    obtain ⟨s, s1, s2⟩ := exists_geometric_of_proj_eq_one fd p2 (l' m) (Prod.mk.inj b).2
    exact a ((s1 y).trans ((ky s).1 (by rw [show r s = 1 from Y.inj (X.inj (s2.symm.trans ((Prod.mk.inj b).1.trans (by simp)))), map_one, map_one])))))
  have := (l' m).1
  have ex : ∀ γ (y : ψ.ker), ∃ x : ψ.ker, ActionSendsTo X (f.comp (J m) γ) x.1 y.1 := fun γ y => by
    obtain ⟨x, e⟩ := (X.ex ((f (J m γ))⁻¹ * X.j y * f (J m γ))).1 (by simp [(X.ex _).2 ⟨y.1.1, rfl⟩])
    have c : ActionSendsTo X (f (J m γ)) x y := by simp [ActionSendsTo, e, mul_assoc]
    exact ⟨⟨⟨x, ((uψ _ (j1 m γ).2).1 _ _ c).2 y.1.2⟩, ((uψ _ (j1 m γ).2).2 _ _ c).symm.trans y.2⟩, c⟩
  refine ⟨N₁, n1, (ev.and (f2 m _ (inter_mem n2 ((k' m).fixingSubgroup_isOpen.mem_nhds (one_mem _))))).mono fun Z' ⟨h, hH⟩ nf => h fun c V j w => nf (g₁ d) (fun v => d2 ▸ g2 d _ fd' v) c V j fun x q => ⟨(w x q).1, fun z m' => (w x q).2 z ?_⟩⟩
  obtain ⟨⟨σ, e, c⟩, h | ⟨h1, h2, h3, h4, rfl⟩, z1, z2⟩ := m'
  · obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨_, .inl rfl, Prod.ext (z1.trans (by rw [map_pow, pg])) (LinearMap.ext fun v => Subtype.ext (funext fun y => ?_))⟩
    obtain ⟨x, c1⟩ := ex γ y
    obtain ⟨x', c2⟩ := ex γ x
    have gd := fun v y => congrFun (g2 _ _ (k1_ge fd p2 (l' m) (dn ((-N).appr (m + 1)))).2 v) y
    simp only [map_pow ψ, map_pow i, map_pow r, d2, Pi.smul_apply, smul_eq_mul] at gd
    rw [z2 v x' y (by rw [ActionSendsTo, show X.j y = _ from c1, show X.j x = _ from c2, ← e₀]; simp [sq, mul_assoc]), ← g1 γ v x' x c2, ← gd, ← g1 γ _ x y c1, ← gd]
    dsimp only
    rw [sq, map_mul, map_mul, ← mul_assoc, ← mul_assoc, W3, W3, ← map_mul, ← map_mul, ← ofAdd_add, ← ofAdd_add,
      ← map_add, ← map_add, show 2 * N + -N + -N = 0 by ring, map_zero, ofAdd_zero, map_one, one_mul]; rfl
  obtain ⟨s, rfl, rfl⟩ := k1_on fd p2 (l' m) h3 h4 fun c w => (hH h1).2 ⟨c, w⟩
  exact ⟨s, .inr ⟨by_contra fun w => n3 (Set.mk_mem_prod h2 (hH h1).1) ⟨s, w, rfl⟩, h1⟩, Prod.ext z1 (LinearMap.ext fun v => Subtype.ext (funext fun y => (ex s y).elim fun x c => (z2 v x y c).trans ((one_mul _).trans (g1 s v x y c).symm)))⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
