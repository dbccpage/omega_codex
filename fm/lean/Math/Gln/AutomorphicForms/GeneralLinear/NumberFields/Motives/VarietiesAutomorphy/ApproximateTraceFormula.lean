import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.TraceFromFinitePlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.FrobeniusFixedPoints

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy

section
set_option backward.isDefEq.respectTransparency false
open GaussianVarieties GaussianVarieties.Fibre GaussianFoundations GaussianFoundations.Places GaussianFoundations.Laurent GaussianFoundations.Integers Filter Setting Ground GaussianVarieties.Integral GaussianVarieties.Pascal MulOpposite GaussianCohomology RamanujanBound Finset
open RankTwoForms.Planes (Adm)

variable {D : ℕ} {A : Type} [CommRing A] [IsLocalization.Away (D : ℤ) A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Transfer.Rational A]
  [Ground] {v : L.Place} (ρ : Root D v) (q : ℕ+) (σ : Qbar ≃+* Qbar)

theorem isFinite_placeB {p j : ℕ} [Fact p.Prime] (pos : j ≠ 0) (eq : q = p ^ j) (field : ∃ _ : Algebra A (ZMod p), IsResidue (ZMod p) (p : A))
    (order : tail (im (num matrices fun i => (p ^ τ.N i : ℕ))) v 0 = 1) {O s} (acts : ActsAt v O) (raise : ∀ a ∈ s, ∃ c ∈ O, σ a ^ p ^ j = a + p * c)
    {O' W} (acts' : ActsAt v O') (meet : ∀ x ∈ W, IsIntegral ℤ x ∧ ∃ c ∈ O', x = p * c) : IsFiniteB germs (ρ.place A q σ) p j s W := by
  obtain ⟨κ, res, kill, prime, val⟩ := exists_residue A ρ q σ
  let Q := regular res.toRingHom
  have zero {x} (z : res x = 0) : Q.op x = 0 := (congrArg (RingEquiv.moduleEndSelf _) z).trans (map_zero _)
  refine ⟨pos, eq, tendsto_scale, field, κ, inferInstance, inferInstance, Q, zero kill, moduleDim_self, fun h l => ?_⟩
  have short : RankTwoForms.Planes.Short fun i : τ => ⌈h * τ.N i⌉₊ := ⟨⌈h⌉₊, .of_forall fun _ => Nat.ceil_le.2 (by push_cast; gcongr; exact Nat.le_ceil h)⟩
  have adm {n} (s : RankTwoForms.Planes.Short n) : Adm fun i : τ => ((p ^ n i : ℕ) : Qbar) := by simpa using Adm.pow p s
  have small := (val _ (adm short)).1.symm.trans <| prime.mem_of_pow_mem ⌈h⁻¹⌉₊ <| Ideal.mem_of_dvd _ (pi_dvd_iff.2 fun i => by
    simp only [Pi.pow_apply, Nat.cast_pow, ← pow_mul]
    refine pow_dvd_pow _ (Nat.cast_le (α := ℝ).1 ?_)
    push_cast; grw [← Nat.le_ceil, ← Nat.le_ceil]; exact le_of_eq (by field_simp)) ((val _ (adm ⟨1, by simp⟩)).2 order)
  have null {O} (acts : ActsAt v O) {x c} (int : IsIntegral ℤ x) (m : c ∈ O) (z : x = p * c) : Null Q (x ^ ⌈h * τ.N ·⌉₊) := by
    obtain ⟨n, ω, span⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (int.tower_top (A := A)).fg_adjoin_singleton
    choose a sum using fun i => (Submodule.mem_span_range_iff_exists_fun A).1 (span.ge (pow_mem (Algebra.self_mem_adjoin_singleton A x) ⌈h * τ.N i⌉₊))
    have one := num_mem ρ.acts (adm short) (by simp [pow_mem]); have two := num_mem acts (.pow c short) fun _ => pow_mem m _
    have mul := congrArg asOp (num_mul (W := matrices) (adm short) (.pow c short))
    refine ⟨n, ω, flip a, sum, .trans (by simp only [map_sum, Algebra.smul_def (ω _), map_mul]; rfl) <| zero <| (congrArg res <|
      (sum_eq_num ρ ((adm short).mul (.pow c short)) (Set.mem_of_eq_of_mem mul ((integralOperators₂ v).mul_mem one two)) (c := flip a) (ω := ω) fun i => (sum i).trans (by simp [z, mul_pow])).trans
        (congrArg Hat.of (Subtype.ext mul : _ = ⟨_, one⟩ * ⟨_, two⟩))).trans (by rw [map_mul, map_mul, small, zero_mul])⟩
  exact ⟨null acts (isIntegral_natCast p) O.one_mem (mul_one _).symm, fun x m int => have ⟨c, m, z⟩ := raise x m
    null acts (((int.map σ.toRingHom.toIntAlgHom).pow _).sub int) m (sub_eq_of_eq_add' z), fun x m => have ⟨i, _, m, z⟩ := meet x m; null acts' i m z⟩

end

open Filter CategoryTheory GaussianVarieties GaussianVarieties.Fibre GaussianVarieties.Weil GaussianVarieties.Weil.Super Setting Ground GaussianFoundations.Integers

variable [Ground]

theorem cyc_realB {X : Factor} (f : obj X ⟶ obj X) (z : Z) {m} (σ : Equiv.Perm (Fin m)) : letI x := Young.cyc (fun n => H.str ((pl f * ac X z) ^ n)) σ; x.re = x := by
  have (n : ℕ) : starRingEnd ℂ (H.str ((pl f * ac X z) ^ n)) = H.str ((pl f * ac X z) ^ n) :=
    conj_trace (H.conj.comp H.par.toLinearMap) (Function.bijective_iff_has_inverse.2 ⟨H.conj, fun _ => by simp [H.conj_conj], fun _ => by simp [H.par_conj, H.conj_conj]⟩) fun x => by
      have := Function.Commute.iterate_left (f := (pl f * ac X z :)) (g := fun x => H.conj (H.par x))
        (fun x => (congrArg (H.pull f) (acts.act_conj z x)).trans (by simp)) n x
      simp only [← Module.End.coe_pow] at this
      simp [this, H.par_conj]
  exact Complex.conj_eq_iff_re.1 (by simp only [Young.map_cyc, this])

set_option maxHeartbeats 500000 in
theorem trace_formulaB {X : Factor} {M} {f₁ : obj X ⟶ obj X} (sM : Stable X M) (lM : IsLin (obj X).e M f₁.map) {m : ℕ} (pos : 0 < m) (c : Equiv.Perm (Fin m) → ℝ) {b : (PrimePlace L × Z) × ℕ → ℝ}
    (h : ∀ (W : Obj) (x y : Fin m → (W ⟶ obj X)) (ℓ : Module.Dual ℂ ((super germs).A W)),
      (fun q => ℓ (immanant (H.kernel (acts.act (W := obj X) (q.1.2 ^ q.2)).toLinearMap).even c x y)) =O[Ground.frobenius ×ˢ 𝓟 (.Ioi 0)] b) {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ q : (PrimePlace L × Z) × ℕ in Ground.frobenius ×ˢ 𝓟 (.Ioi 0), ∀ B, Meets q.1.1 M B →
      ‖∑ σ, c σ • (Young.cyc (fun n => (cardFixedPointsTwistedFrobenius X q.1.1.1 (B ^ n) (q.2 * n) : ℂ)) σ - Young.cyc (fun n => H.str ((pl f₁ * ac X (q.1.2 ^ q.2)) ^ n)) σ)‖ ≤ ε * ‖b q‖ := by_contra fun bad => by
  classical
  have := NeZero.of_pos pos
  obtain ⟨S⟩ := nonempty_scalars X m
  obtain ⟨s, count, spans⟩ := Generic.exists_special (P := X) (m := m) germs ((curve.blocks false).var S.A) ((X.power m).var S.A)
  let B := Module.finBasis ℂ (Module.Dual ℂ ((super germs).A (Generic.square X m)))
  choose C bound using fun i => (h _ (CartesianMonoidalCategory.snd .. ≫ proj X ·) (CartesianMonoidalCategory.fst .. ≫ proj X ·) (B i)).bound
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨T, all⟩ := exists_seq_tendsto (atTop : Filter (Finset Qbar))
  have large {P : ℕ → Prop} (h : ∀ᶠ p in atTop, P p) : ∀ᶠ x in Ground.frobenius, P x.1.1 :=
    Integral.ae_frobenius (P := fun p _ => P p) (((Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually h).mono (by simp +contextual))
  have order := Integral.ae_frobenius <| .of_forall fun p => (Pascal.ae_vanishes p).mp <|
    (Integral.ae_order (x := fun i => (p.1 ^ τ.N i : ℕ)) (by simpa using RankTwoForms.Planes.Adm.pow p.1 (n := τ.N) ⟨1, by simp⟩)).mono fun _ => Function.comp
  obtain ⟨x, hx, ⟨f⟩⟩ := Integral.exists_finite_family S.A S.pos count fun t => ((not_eventually.1 bad).and_eventually <| (eventually_all.2 bound).and <|
    (((congruent_frobenius (T t)).and (order.and (mem_inf_of_right (mem_principal_self _)))).and (large ((eventually_ge_atTop t).and (eventually_residue S.A S.pos)))).prod_mk (mem_principal_self _)).filter_mono (prod_mono le_rfl le_top)
  have : Algebra.IsAlgebraic ℤ Qbar := ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨d, ne, int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image fun w : _ × _ => M w.1 w.2)
  replace int (a b) : IsIntegral ℤ (d • M a b) := int _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))
  choose N hN using fun t => not_forall.1 (hx t).1
  replace hN (t) := Classical.not_imp.1 (hN t)
  obtain ⟨t, small⟩ := ((trace_of_finiteB sM lM ne int ((curve.blocks false).var S.A) (f.good (((X.power m).var S.A).prod ((X.power m).var S.A)) Sum.isLeft Generic.moving S.suits)
    (fun _ => acts.const _) (c ·⁻¹) S.general (spans _ _ (Integral.subset_tame s)) Nat.hyperfilter_le_atTop (p := (x · |>.1.1.1)) (j := (x · |>.2)) (β := (b <| x ·))
    ((tendsto_atTop_mono (hx · |>.2.2.1.2.1) tendsto_id).mono_left Nat.hyperfilter_le_atTop) (B := N) (fun t => (hN t).1.1)
    (fun s fin => ((all.mono_left Nat.hyperfilter_le_atTop).eventually_ge_atTop fin.toFinset).mono fun t sub => by
      obtain ⟨-, -, ⟨⟨⟨O, acts, raise⟩, order, eq, -⟩, -, field⟩, pos⟩ := hx t
      obtain ⟨O', acts', meet⟩ := (hN t).1.2
      refine isFinite_placeB _ _ _ (ne_of_gt pos) (Nat.cast_injective (R := ℝ) (by rw [← f.modulus, map_pow, eq, Nat.cast_pow])) (field _) order acts
        (fun a m => (raise a (sub (fin.mem_toFinset.2 m)) _).2) acts' ?_
      rintro _ ⟨a, b, rfl⟩
      obtain ⟨y, my, e⟩ := meet a b
      exact ⟨(int a b).sub (by simpa using isIntegral_algebraMap (R := ℤ) (A := Qbar) (x := d * N t a b)), d * y, mul_mem (intCast_mem O' d) my, by rw [e, zsmul_eq_mul]; ring⟩) fun ℓ => by
      rw [← B.sum_repr ℓ]
      simp only [LinearMap.sum_apply]
      exact .fun_sum fun i _ => .const_mul_left (.of_bound (C i) (.of_forall fun t => by simpa only [inv_inv, onH_eq (f.modulus t)] using! (hx t).2.1 i)) _).bound l).exists
  simp only [onH_eq (f.modulus t)] at small
  refine (hN t).2 (le_of_eq_of_le ?_ small)
  rw [← Complex.norm_real]; push_cast
  refine congrArg _ (Fintype.sum_equiv (.inv _) _ _ fun σ => ?_)
  exact congr(c σ * ($(Eq.trans (by simp [Young.cyc_eq]) (ncard_twistedB (hN t).1.1 (x t).2 σ⁻¹).symm) - $(Eq.trans (by simp [Young.cyc_eq]) (cyc_realB f₁ ((x t).1.2 ^ (x t).2) σ⁻¹).symm)))

theorem s_approx : St_approx := fun X M f s l m pos c n kill ε o =>
  (trace_formulaB s l pos c (fun W x y ℓ => (Count.isBigO_kernel acts X kill W x y ℓ).comp_tendsto (k := fun q : (_ × Z) × ℕ => q.1.2 ^ q.2) tendsto_top) o).mono fun q h B k =>
    (h B k).trans_eq (congrArg _ (Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (Real.sqrt_nonneg _) _)))

end GeneralLinearForms.Link.VarietiesAutomorphy
