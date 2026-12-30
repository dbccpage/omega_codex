import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.ClosedCurve
noncomputable section
open Classical MvPolynomial Filter TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductRationalTerms
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ RealPushforwardPurity ProductConstantExtension ProductIrreducibleLimit TwistedCharacters ProductRationalFactors ClosedCurveOfChart
variable {l : ℕ} [Fact l.Prime] {ka kb K : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K}
omit [Fact l.Prime] in
theorem ext (hb : Base ka kb l) {c : ℕ} (hc : 1 ≤ c) : ∃ k : IntermediateField ka kb, Module.finrank ka k = c := by
  have := hb.1
  have := hb.2.1.isAlgClosed
  have := Fintype.ofFinite ka
  obtain ⟨p, hp, -, hp', -⟩ := FiniteField.card' ka
  have := Fact.mk hp'
  have : NeZero c := ⟨by omega⟩
  let f : FiniteField.Extension ka p c →ₐ[ka] kb := IsAlgClosed.lift
  exact ⟨f.fieldRange, (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm.trans (FiniteField.finrank_extension ka p c)⟩
variable {Y : Set (Fin C.m → kb)} {s : ℕ} (j : kb →ₐ[ka] Cl K)
def J (x : CartesianPowerSet Y s) : Fin s → ClosureCoordinateTuple C := fun i u => j (x.1 (i, u))
theorem J_fr (h : IsAdmissibleCurveCoordinates C ka S) (hs : IsFrobeniusStableSet ka Y) (e : Fin s → ℕ) (x : CartesianPowerSet Y s) (i) : J j (fr hs e x) i = th C (e i) (J j x i) := j_th h (pr i x).1 (e i)
omit [Algebra ka K] [Algebra ka kb] [Field ka] in
theorem rational_proj_of_rational {k : Type} [Field k] [Finite k] [Algebra k kb] {n} {x : CartesianPowerSet Y s} (h : Rat n (pt k x)) (i) : Rat n (pt k (pr i x)) := rat_pt.2 fun u => rat_pt.1 h (i, u)
variable [Irr Y]
theorem term (hp : Pts) (hc : Cheb) (hk : Kep) (hr : Rig) (hf : Clf) (h : IsAdmissibleCurveCoordinates C ka S) (hb : Base ka kb l) (hY : IsZariskiClosedOver ka Y) (hs : IsFrobeniusStableSet ka Y)
    (P2 : ∀ S₁ : ValuationSubringSet K, S₁.Finite → ∀ᶠ y in gen Y, ∀ n, 1 ≤ n → Rat n (pt ka y) → (fun u => j (y.1 u)) ∈ RationalChartPoints C S₁ n)
    (P3 : ∀ (k : Type) [Field k] [Algebra ka k] [Algebra k kb] [IsScalarTower ka k kb] (c : ℕ), 1 ≤ c → Module.finrank ka k = c →
      ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra k A) (ε : A ≃ₐ[k] V k Y), Algebra.trdeg k A = 1 ∧ ∀ a₀ : A, a₀ ≠ 0 → ∃ S', S ⊆ S' ∧ S'.Finite ∧
        ∀ R : LadicGaloisSystem l A, R.IsNormalizedPureSystem k kb a₀ → R.IsGeometricallySimple → ∃ W : Sys C l S', W.c = c ∧ W.Simple ∧ W.Pure ∧
          ∀ᶠ y in gen Y, ∀ n, 1 ≤ n → Rat n (pt k y) → W.tr (c * n) (fun u => j (y.1 u)) = R.tr n ((pt k y).comp ε))
    {a : V ka (CartesianPowerSet Y s)} (ha : Nice ka _ a) {R : LadicGaloisSystem l (V ka (CartesianPowerSet Y s))} (hR : R.IsNormalizedPureSystem ka kb a) (H : ∀ i, ∃ b, 1 ≤ b ∧ Kb hs (fun n x => R.tr n (pt ka x)) (Pi.single i b)) :
    ∃ (c : ℕ) (ze : PadicAlgCl l) (S' : ValuationSubringSet K) (W : Fin s → Sys C l S'), 1 ≤ c ∧ ze ≠ 0 ∧ IsAlgebraic ℚ ze ∧ S'.Finite ∧ (∀ i, (W i).c = c ∧ (W i).Simple ∧ (W i).Pure) ∧
      (∀ᶠ x in gen _, ∀ n, 1 ≤ n → Rat n (pt ka x) → R.tr n (pt ka x) = if c ∣ n then ze ^ (n / c) * ∑ m : Fin c, ∏ i, (W i).tr n (th C m (J j x i)) else 0) ∧
      ∀ (L : ℕ) (S₁ : ValuationSubringSet K), S₁.Finite → (∀ i n, 1 ≤ n → c ∣ n → ∀ z ∈ RationalChartPoints C S₁ n, (W i).tr n (th C L z) = (W i).tr n z) → c ∣ L := by
  have := hb.1
  obtain ⟨c, hc1, hf⟩ := hf ka kb l _ a R hb ha (deg hb (hY.pw s).st) hR
  obtain ⟨k, hk1⟩ := ext hb hc1
  have : FiniteDimensional ka k := Module.finite_of_finrank_pos (by omega)
  have hb' : Base k kb l := CliffordBaseChange.base hb
  have := hb'.1
  have hq : Nat.card k = Nat.card ka ^ c := by rw [← hk1]; exact Module.natCard_eq_pow_finrank
  have hY' := hY.up k
  obtain ⟨e, he⟩ := bc (k' := k) hb (hY.pw s).st
  let := (up ka (CartesianPowerSet Y s) k).toRingHom.toAlgebra
  obtain ⟨ha', T, t1, t2, t3, t4⟩ := hf k _ e c he hk1 hc1 dvd_rfl
  have up' : ∀ (x : CartesianPowerSet Y s) y, pt k x (algebraMap _ _ y) = pt ka x y := pt_up
  have rt : ∀ n (x : CartesianPowerSet Y s), Rat n (pt k x) ↔ Rat (c * n) (pt ka x) := fun n x => by simp only [rat_pt, hq, pow_mul (Nat.card ka)]
  have fe : ∀ e (x : CartesianPowerSet Y s), fr hY'.st e x = fr hs (c • e) x := fun e x => Subtype.ext (funext fun p => by simp only [fr, hq, ← pow_mul]; rfl)
  have sm : ∀ n, 1 ≤ n → ∀ x, pt ka x a ≠ 0 → Rat n (pt k x) → R.tr (c * n) (pt ka x) = ∑ i, (T i).tr n (pt k x) := fun n hn x hx hr =>
    (t4 n hn _ ⟨by rwa [up'], hr⟩).1 _ fun y => (up' x y).symm
  have ds : ∀ i i', HaveEqualTwistedCharacters k 1 (T i) 1 (T i') → i = i' := fun i i' h => t2 (funext fun g => by simpa using h g.1⁻¹ 0 (deg_zero.2 ((G0 _).inv_mem g.2)))
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have rot : ∀ n, 1 ≤ n → ∀ x, pt ka x a ≠ 0 → Rat n (pt k x) → ∀ m i, (T (Fin.ofNat _ i)).tr n (pt k (fr hs (fun _ => m) x)) = (T (Fin.ofNat _ (i + m))).tr n (pt k x) :=
    fun n hn x hx hr m => by
    induction m with
    | zero => exact fun i => congrArg (fun x => (T _).tr n (pt k x)) (fr_zero hs x)
    | succ m ih =>
      intro i
      rw [(t4 n hn (pt k (fr hs (fun _ => m) x)) ⟨by rw [up', pt_fr]; exact pow_ne_zero _ hx, rat_fr hs _ hr⟩).2 _ fun y => by
        rw [up', up', pt_fr, pt_fr, pow_succ, pow_mul], add_comm m, ← add_assoc, ← ih]
      congr 2
      rw [finRotate_succ_apply]; ext; simp [Fin.val_add]
  obtain ⟨A, _, _, _, ε, hA, P3⟩ := P3 k _ hc1 hk1
  obtain ⟨ze, U, a₀, z1, z2, z3, z4, z5⟩ := fac (h := hY'.st) hp hc hk hr hb' hY' ε hA s (T 0) _ ha' (t1 0).1 (t1 0).2 fun i => by
    obtain ⟨b, b1, H⟩ := H i
    obtain ⟨m, hm, H⟩ := exists_multiple_each_trace_of_twisted_sum (h := hY'.st) (e := Pi.single i b) hp hc hk hb' hY' ha' T 1 1 (fun i => ⟨(t1 i).1, one_ne_zero, one_ne_zero⟩) ds (by
      filter_upwards [H.mul hb (c + 1), gen_ne ha.1, (tend_fr hY'.st hb' (Pi.single i b)).eventually (gen_ne ha.1)] with x x1 x2 x3 n hn hx
      simp only [Pi.one_apply, one_pow, one_mul]
      rw [← sm n hn x x2 hx, ← sm n hn _ x3 (rat_fr _ _ hx), fe]
      exact x1 _ (Nat.mul_pos hc1 hn) ((rt n x).1 hx))
    exact ⟨m * b, Nat.mul_pos hm b1, by rw [← smul_eq_mul, Pi.single_smul']; exact H 0⟩
  obtain ⟨S', -, s2, P3⟩ := P3 a₀ z3
  choose W w1 w2 w3 w4 using fun i => P3 (U i) (z4 i).1 (z4 i).2
  have G : ∀ m, ∀ᶠ x : CartesianPowerSet Y s in gen (CartesianPowerSet Y s), ∀ n, 1 ≤ n → Rat n (pt k x) → (T (Fin.ofNat _ m)).tr n (pt k x) = ze ^ n * ∏ i, (W i).tr ((c + 1) * n) (th C m (J j x i)) := fun m => by
    filter_upwards [gen_ne ha.1, (tend_fr hs hb fun _ => m).eventually (z5.and (eventually_all.2 fun i => (tendsto_proj_generic i).eventually (w4 i)))] with x x1 ⟨x2, x3⟩ n hn hx
    have := rot n hn x x1 hx m 0
    rw [zero_add] at this
    rw [← this]
    refine (x2 n hn (rat_fr _ _ hx)).trans (congrArg _ (Finset.prod_congr rfl fun i _ => ?_))
    rw [← x3 i n hn (rational_proj_of_rational (rat_fr _ _ hx) i)]
    exact congrArg _ (J_fr j h hs (fun _ => m) x i)
  refine ⟨_, ze, S', W, hc1, z1, z2, s2, fun i => ⟨w1 i, w2 i, w3 i⟩, ?_, fun L S₁ hS hL => ?_⟩
  · filter_upwards [gen_ne ha.1, eventually_all.2 fun m : Fin (c + 1) => G m] with x x1 x2 n hn hx
    split_ifs with hd
    · obtain ⟨n, rfl⟩ := hd
      have hn := Nat.pos_of_mul_pos_left hn
      rw [sm n hn x x1 ((rt n x).2 hx), Nat.mul_div_cancel_left _ hc1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by simpa using x2 m n hn ((rt n x).2 hx)
    · exact t3 n _ hd x1
  obtain ⟨a', a0, h1⟩ := of_gen hb' (((G L).and (G 0)).and (eventually_all.2 fun i => (tendsto_proj_generic i).eventually (P2 S₁ hS)))
  have d := dvd_mul_right (algebraMap _ _ a) a'
  have := ds (Fin.ofNat _ L) (Fin.ofNat _ 0) (eqc hp hc hb' (nice ha' d (mul_ne_zero ha'.1 a0)) (functionFieldLFunctionRoots_mono_of_dvd d (t1 _).1) (functionFieldLFunctionRoots_mono_of_dvd d (t1 _).1) one_ne_zero one_ne_zero fun n hn z hz => by
    obtain ⟨x, rfl⟩ := (hY'.pw s).sur z
    obtain ⟨⟨x1, x2⟩, x3⟩ := h1 x (ne_of (dvd_mul_left _ _) hz.1)
    rw [x1 n hn hz.2, x2 n hn hz.2]
    refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun i _ => ?_))
    rw [LocalSystemNormalization.th_zero]
    exact hL i _ (Nat.mul_pos hc1 hn) (dvd_mul_right _ _) _ (x3 i _ (Nat.mul_pos hc1 hn) (rational_proj_of_rational ((rt n x).1 hz.2) i)))
  exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val this)
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.ProductRationalTerms
