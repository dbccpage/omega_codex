import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnramifiedBaseChange.Plainness
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinAllFieldsProofs.UniformizerRootAdjunction
open PadicHodge
open scoped IntermediateField
variable {p : ℕ} [Fact p.Prime]

def IsPrimeToPRootOfUnity₂ (η : Qp p) : Prop := ∃ k : ℕ, 0 < k ∧ ¬ p ∣ k ∧ η ^ k = 1

theorem IsPrimeToPRootOfUnity₂.norm {η : Qp p} (h : IsPrimeToPRootOfUnity₂ η) : ‖η‖ = 1 := by
  obtain ⟨k, hk, -, h1⟩ := h
  exact ArtinAllFieldsProofs.RootOfUnityAdjunction.norm_eq_one_of_pow_eq_one₇ hk h1

theorem IsPrimeToPRootOfUnity₂.pw {η : Qp p} (h : IsPrimeToPRootOfUnity₂ η) (n : ℕ) : IsPrimeToPRootOfUnity₂ (η ^ n) := by
  obtain ⟨k, hk, hp, h1⟩ := h
  exact ⟨k, hk, hp, by rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]⟩

theorem IsPrimeToPRootOfUnity₂.map {η : Qp p} (h : IsPrimeToPRootOfUnity₂ η) (g : Γ p) : IsPrimeToPRootOfUnity₂ (g η) := by
  obtain ⟨k, hk, hp, h1⟩ := h
  exact ⟨k, hk, hp, by rw [← map_pow, h1, map_one]⟩

theorem IsPrimeToPRootOfUnity₂.eq_of_close {ζ η : Qp p} (h : IsPrimeToPRootOfUnity₂ ζ) (h' : IsPrimeToPRootOfUnity₂ η) (hd : ‖ζ - η‖ < 1) : ζ = η := by
  obtain ⟨k, hk, hp, h1⟩ := h
  obtain ⟨l, hl, hl', h2⟩ := h'
  refine ArtinAllFieldsProofs.RootOfUnityAdjunction.rootOfUnity_eq_of_norm_sub_lt_one (Nat.mul_pos hk hl) ?_ ?_ ?_ hd
  · exact fun e => ((Fact.out : p.Prime).dvd_mul.1 e).elim hp hl'
  · rw [pow_mul, h1, one_pow]
  · rw [mul_comm, pow_mul, h2, one_pow]

theorem norm_sub_lt_one_trans₂ {a b c : Qp p} (h1 : ‖a - b‖ < 1) (h2 : ‖b - c‖ < 1) : ‖a - c‖ < 1 := by
  rw [← sub_add_sub_cancel a b c]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)

theorem pow_congr {ζ : Qp p} {N a : ℕ} (hζ : ζ ^ N = 1) (h : a ≡ 1 [MOD N]) : ζ ^ a = ζ := by
  rw [pow_eq_pow_mod a hζ, show a % N = 1 % N from h, ← pow_eq_pow_mod 1 hζ, pow_one]

abbrev O (p : ℕ) [Fact p.Prime] : Type := OE (⊤ : PadicCoeffField p)

def mkO (x : Qp p) (h : ‖x‖ ≤ 1) : O p := ⟨x, IntermediateField.mem_top, h⟩

def mI (p : ℕ) [Fact p.Prime] : Ideal (O p) where
  carrier := {x | ‖(x : Qp p)‖ < 1}
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max (a : Qp p) (b : Qp p)).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    show ‖(c : Qp p) * (x : Qp p)‖ < 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) c.2.2).trans_lt hx

instance : (mI p).IsPrime := by
  refine ⟨fun e => ?_, fun {a b} h => ?_⟩
  · have : ((1 : O p)) ∈ mI p := by rw [e]; trivial
    have h1 : ‖((1 : O p) : Qp p)‖ < 1 := this
    simp at h1
  · by_contra hc
    obtain ⟨ha, hb⟩ := not_or.1 hc
    have ha' : ‖(a : Qp p)‖ = 1 := le_antisymm a.2.2 (not_lt.1 ha)
    have hb' : ‖(b : Qp p)‖ = 1 := le_antisymm b.2.2 (not_lt.1 hb)
    have h1 : ‖(a : Qp p) * (b : Qp p)‖ < 1 := h
    rw [norm_mul, ha', hb', one_mul] at h1
    exact lt_irrefl _ h1

def kk (p : ℕ) [Fact p.Prime] : Type := O p ⧸ mI p

instance instCommRing₂ : CommRing (kk p) := inferInstanceAs (CommRing (O p ⧸ mI p))
instance instDom : IsDomain (kk p) := Ideal.Quotient.isDomain (mI p)
instance nontrivial_residueField : Nontrivial (kk p) := instDom.toNontrivial
instance noZeroDivisors_residueField : NoZeroDivisors (kk p) := IsDomain.to_noZeroDivisors _

def res (p : ℕ) [Fact p.Prime] : O p →+* kk p := Ideal.Quotient.mk (mI p)

theorem res_eq {a b : O p} : res p a = res p b ↔ ‖(a : Qp p) - b‖ < 1 :=
  Ideal.Quotient.eq (I := mI p)

theorem res_eq0 {a : O p} : res p a = 0 ↔ ‖(a : Qp p)‖ < 1 :=
  Ideal.Quotient.eq_zero_iff_mem (I := mI p)

attribute [irreducible] res

theorem coe_mkInteger (x : Qp p) (h : ‖x‖ ≤ 1) : ((mkO x h : O p) : Qp p) = x := rfl

theorem residue_eq_zero_of_norm_lt_one₇ {x : Qp p} (h : ‖x‖ ≤ 1) (h1 : ‖x‖ < 1) : res p (mkO x h) = 0 := res_eq0.2 h1

theorem res_close {x y : Qp p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) :
    res p (mkO x hx) = res p (mkO y hy) := (res_eq (a := mkO x hx) (b := mkO y hy)).2 h

theorem close_res {x y : Qp p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : res p (mkO x hx) = res p (mkO y hy)) :
    ‖x - y‖ < 1 := (res_eq (a := mkO x hx) (b := mkO y hy)).1 h

instance : CharP (kk p) p := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (res p), res_eq0]
  have h1 : ((p : O p) : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) := by simp
  rw [h1, norm_algebraMap']
  exact Padic.norm_p_lt_one

instance instExp : ExpChar (kk p) p := ExpChar.prime Fact.out

theorem frob_inj {k : ℕ} {a b : kk p} (h : a ^ p ^ k = b ^ p ^ k) : a = b := by
  have e : (a - b) ^ p ^ k = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero e)

theorem teich {a : Qp p} (ha : ‖a‖ = 1) : ∃ η : Qp p, IsPrimeToPRootOfUnity₂ η ∧ ‖a - η‖ < 1 := by
  let K : PadicCoeffField p := ℚ_[p]⟮a⟯
  have hK : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have haK : a ∈ K := IntermediateField.mem_adjoin_simple_self ℚ_[p] a
  obtain ⟨i, j, hij, h⟩ := pigeonE K
    (fun n => (⟨a ^ p ^ n, pow_mem haK _, by simp [ha]⟩ : OE K)) (ε := (1 : ℝ) / 2) (by norm_num)
  have h' : res p (mkO a ha.le) ^ p ^ i = (res p (mkO a ha.le) ^ p ^ (j - i)) ^ p ^ i := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hij.le, ← map_pow, ← map_pow, res_eq]
    exact lt_trans h (by norm_num)
  have h2 := frob_inj h'
  have hq : 1 < p ^ (j - i) := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hne : res p (mkO a ha.le) ≠ 0 := fun e => by
    have : ‖((mkO a ha.le : O p) : Qp p)‖ < 1 := res_eq0.1 e
    rw [coe_mkInteger] at this
    linarith
  have h3 : res p (mkO a ha.le) ^ (p ^ (j - i) - 1) = 1 := by
    refine mul_right_cancel₀ hne ?_
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq.le]
    exact h2.symm
  set N := p ^ (j - i) - 1 with hN
  have hN0 : 0 < N := by omega
  have hpN : ¬ p ∣ N := fun e => by
    have h4 : p ∣ N + 1 := by
      rw [hN, Nat.sub_add_cancel hq.le]; exact dvd_pow_self p (by omega)
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right e).1 h4))
  rw [← map_pow, ← map_one (res p), res_eq] at h3
  have h5 : ‖a ^ N - 1‖ < 1 := h3
  have : NeZero ((N : ℕ) : Qp p) := ⟨Nat.cast_ne_zero.2 hN0.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N (Qp p))
    (Polynomial.degree_cyclotomic_pos N _ hN0).ne'
  rw [Polynomial.isRoot_cyclotomic_iff] at hz
  have e := congrArg (Polynomial.eval a) (Polynomial.X_pow_sub_one_eq_prod hN0 hz)
  rw [Polynomial.eval_prod] at e
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C] at e
  rw [e, norm_prod] at h5
  by_contra hcon
  push_neg at hcon
  refine absurd h5 (not_lt.2 (Finset.one_le_prod₀ fun η hη => hcon η ⟨N, hN0, hpN, ?_⟩))
  exact (Polynomial.mem_nthRootsFinset hN0 1).1 hη

theorem mem_of_fix {K : PadicCoeffField p} {x : Qp p} (h : ∀ s ∈ K.fixingSubgroup, s x = x) : x ∈ K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
  exact h

theorem fixes {K : PadicCoeffField p} {s : Γ p} (hs : s ∈ K.fixingSubgroup) {x : Qp p} (hx : x ∈ K) : s x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hs x hx

theorem mem_of_close {K : PadicCoeffField p} {a η : Qp p} (hη : IsPrimeToPRootOfUnity₂ η) (ha : a ∈ K) (h : ‖a - η‖ < 1) : η ∈ K := by
  refine mem_of_fix fun s hs => (hη.map s).eq_of_close hη (norm_sub_lt_one_trans₂ (b := a) ?_ h)
  rw [show a = s a from (fixes hs ha).symm, ← map_sub, norm_gal, norm_sub_rev]
  exact h

theorem res_rep {K : PadicCoeffField p} {a : Qp p} (ha : a ∈ K) (h1 : ‖a‖ ≤ 1) :
    ‖a‖ < 1 ∨ ∃ η ∈ K, IsPrimeToPRootOfUnity₂ η ∧ ‖a - η‖ < 1 := by
  rcases h1.lt_or_eq with h | h
  · exact Or.inl h
  · obtain ⟨η, hη, hd⟩ := teich h
    exact Or.inr ⟨η, mem_of_close hη ha hd, hη, hd⟩

theorem finite_primeToP_rootsOfUnity (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] : {η : Qp p | η ∈ K ∧ IsPrimeToPRootOfUnity₂ η}.Finite := by
  by_contra h
  let f := (Set.not_finite.1 h).natEmbedding
  obtain ⟨i, j, hij, hd⟩ := pigeonE K
    (fun n => (⟨(f n : Qp p), (f n).2.1, (f n).2.2.norm.le⟩ : OE K)) (ε := (1 : ℝ) / 2) (by norm_num)
  have he : (f i : Qp p) = f j :=
    (f i).2.2.eq_of_close (f j).2.2 (lt_trans hd (by norm_num))
  exact hij.ne (f.injective (Subtype.ext he))

theorem gen (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] :
    ∃ (ζ : Qp p) (N : ℕ), 0 < N ∧ ¬ p ∣ N ∧ IsPrimitiveRoot ζ N ∧ ζ ∈ K ∧
      ∀ η ∈ K, IsPrimeToPRootOfUnity₂ η → ∃ i : ℕ, ζ ^ i = η := by
  classical
  let S := (finite_primeToP_rootsOfUnity K).toFinset
  have hS : ∀ η ∈ S, IsPrimeToPRootOfUnity₂ η := fun η hη => ((finite_primeToP_rootsOfUnity K).mem_toFinset.1 hη).2
  choose! k hk0 hkp hk1 using hS
  set M := ∏ η ∈ S, k η with hM
  have hM0 : 0 < M := Finset.prod_pos hk0
  have hMp : ¬ p ∣ M := fun e => by
    obtain ⟨η, hη, he⟩ := ((Fact.out : p.Prime).prime.dvd_finset_prod_iff k).1 e
    exact hkp η hη he
  have : NeZero M := ⟨hM0.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity M K)
  set ζ : Qp p := (((g : Kˣ) : K) : Qp p) with hζd
  have hζM : ζ ^ M = 1 := by
    have := (mem_rootsOfUnity M (g : Kˣ)).1 g.2
    have := congrArg (fun u : Kˣ => ((u : K) : Qp p)) this
    simpa using this
  refine ⟨ζ, orderOf ζ, ?_, ?_, IsPrimitiveRoot.orderOf ζ, ((g : Kˣ) : K).2, fun η hη hr => ?_⟩
  · exact orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨M, hM0, hζM⟩)
  · exact fun e => hMp (e.trans (orderOf_dvd_of_pow_eq_one hζM))
  · have hmem : η ∈ S := (finite_primeToP_rootsOfUnity K).mem_toFinset.2 ⟨hη, hr⟩
    have hηM : η ^ M = 1 := by
      obtain ⟨c, hc⟩ : k η ∣ M := Finset.dvd_prod_of_mem k hmem
      rw [hc, pow_mul, hk1 η hmem, one_pow]
    let u : rootsOfUnity M K := rootsOfUnity.mkOfPowEq (⟨η, hη⟩ : K) (Subtype.ext (by simpa using hηM))
    obtain ⟨i, hi⟩ : u ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]; exact hg u
    refine ⟨i, ?_⟩
    have := congrArg (fun w : rootsOfUnity M K => (((w : Kˣ) : K) : Qp p)) hi
    simpa [u, hζd] using this

def gO (g : Γ p) : O p →+* O p where
  toFun x := mkO (g x) ((norm_gal g _).trans_le x.2.2)
  map_one' := Subtype.ext (map_one g)
  map_mul' a b := Subtype.ext (map_mul g _ _)
  map_zero' := Subtype.ext (map_zero g)
  map_add' a b := Subtype.ext (map_add g _ _)

theorem galoisInteger_apply (g : Γ p) (x : O p) : ((gO g x : O p) : Qp p) = g x := rfl

theorem conj_pow (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {k : ℕ}
    (hfix : ∀ η ∈ K, IsPrimeToPRootOfUnity₂ η → η ^ p ^ k = η) {η : Qp p} (hη : IsPrimeToPRootOfUnity₂ η) :
    ∃ g ∈ K.fixingSubgroup, g η = η ^ p ^ k := by
  classical
  obtain ⟨N, hN0, hpN, hN⟩ := id hη
  let T : Finset (Qp p) := (Polynomial.nthRootsFinset N (1 : Qp p)).filter
    (fun r => ∃ g ∈ K.fixingSubgroup, g η = r)
  have hT : ∀ r, r ∈ T ↔ ∃ g ∈ K.fixingSubgroup, g η = r := fun r => by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun ⟨g, hg, e⟩ => Finset.mem_filter.2 ⟨?_, g, hg, e⟩⟩
    rw [Polynomial.mem_nthRootsFinset hN0, ← e, ← map_pow, hN, map_one]
  have hT1 : ∀ r : T, ‖(r : Qp p)‖ ≤ 1 := fun r => by
    obtain ⟨g, -, e⟩ := (hT r.1).1 r.2
    rw [← e, norm_gal, hη.norm]
  let P : Polynomial (O p) := ∏ r : T, (Polynomial.X - Polynomial.C (mkO r.1 (hT1 r)))
  have hinv : ∀ s ∈ K.fixingSubgroup, P.map (gO s) = P := by
    intro s hs
    have hmem : ∀ r : T, s r.1 ∈ T := fun r => by
      obtain ⟨g, hg, e⟩ := (hT r.1).1 r.2
      refine (hT _).2 ⟨s * g, mul_mem hs hg, ?_⟩
      rw [AlgEquiv.mul_apply, e]
    let e : T → T := fun r => ⟨s r.1, hmem r⟩
    have he : Function.Bijective e := Finite.injective_iff_bijective.1 fun a b h =>
      Subtype.ext (s.injective (congrArg Subtype.val h))
    rw [Polynomial.map_prod]
    refine Fintype.prod_bijective e he _ _ fun r => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hcoef : ∀ n, ((P.coeff n : O p) : Qp p) ∈ K := fun n => mem_of_fix fun s hs => by
    have h := congrArg (fun Q : Polynomial (O p) => ((Q.coeff n : O p) : Qp p)) (hinv s hs)
    simpa [Polynomial.coeff_map, galoisInteger_apply] using h
  have hfr : (P.map (res p)).map (iterateFrobenius (kk p) p k) = P.map (res p) := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_map, iterateFrobenius_def]
    rcases res_rep (hcoef n) (P.coeff n).2.2 with h | ⟨θ, hθK, hθ, hd⟩
    · rw [res_eq0.2 h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    · have e : res p (P.coeff n) = res p (mkO θ hθ.norm.le) := res_eq.2 hd
      rw [e, ← map_pow]
      exact congrArg (res p) (Subtype.ext (hfix θ hθK hθ))
  have hroot : (P.map (res p)).eval (res p (mkO η hη.norm.le)) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_prod]
    convert map_zero (res p)
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨η, (hT η).2 ⟨1, one_mem _, rfl⟩⟩ : T)) ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_self _
  have hroot' : (P.map (res p)).eval (res p (mkO η hη.norm.le) ^ p ^ k) = 0 := by
    rw [← iterateFrobenius_def, ← hfr, Polynomial.eval_map, Polynomial.eval₂_at_apply, hroot, map_zero]
  rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot'
  obtain ⟨r, -, hr⟩ := hroot'
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero, ← map_pow, res_eq] at hr
  obtain ⟨g, hg, e⟩ := (hT r.1).1 r.2
  refine ⟨g, hg, ?_⟩
  rw [e]
  refine ((hη.pw _).eq_of_close ?_ hr).symm
  exact e ▸ hη.map g

theorem ex_frob (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {k : ℕ}
    (hfix : ∀ η ∈ K, IsPrimeToPRootOfUnity₂ η → η ^ p ^ k = η) :
    ∃ g ∈ K.fixingSubgroup, ∀ η : Qp p, IsPrimeToPRootOfUnity₂ η → g η = η ^ p ^ k := by
  classical
  let I := {η : Qp p // IsPrimeToPRootOfUnity₂ η}
  let C : I → Set (Γ p) := fun η => {g | g η.1 = η.1 ^ p ^ k}
  have hC : ∀ η, IsClosed (C η) := fun η => by
    have : FiniteDimensional ℚ_[p] ℚ_[p]⟮η.1⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral η.1)
    have hH := IntermediateField.fixingSubgroup_isOpen ℚ_[p]⟮η.1⟯
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun h => g⁻¹ * h) ⁻¹' (ℚ_[p]⟮η.1⟯.fixingSubgroup : Set (Γ p)), fun h hh hc => hg ?_,
      hH.preimage (continuous_const_mul _), by simp⟩
    have := fixes (s := g⁻¹ * h) hh (IntermediateField.mem_adjoin_simple_self ℚ_[p] η.1)
    rw [AlgEquiv.mul_apply] at this
    have e := congrArg g this
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at e
    show g η.1 = η.1 ^ p ^ k
    rw [← e]
    exact hc
  have hKc : IsClosed (K.fixingSubgroup : Set (Γ p)) := IntermediateField.fixingSubgroup_isClosed K
  obtain ⟨g, hg, hgC⟩ := hKc.isCompact.inter_iInter_nonempty C hC fun u => by
    choose n hn0 hnp hn1 using fun η : I => η.2
    set N := ∏ η ∈ u, n η with hN
    have hN0 : 0 < N := Finset.prod_pos fun η _ => hn0 η
    have hpN : ¬ p ∣ N := fun e => by
      obtain ⟨η, -, he⟩ := ((Fact.out : p.Prime).prime.dvd_finset_prod_iff n).1 e
      exact hnp η he
    have : NeZero ((N : ℕ) : Qp p) := ⟨Nat.cast_ne_zero.2 hN0.ne'⟩
    have : NeZero N := ⟨hN0.ne'⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N (Qp p))
      (Polynomial.degree_cyclotomic_pos N _ hN0).ne'
    rw [Polynomial.isRoot_cyclotomic_iff] at hz
    obtain ⟨g, hg, e⟩ := conj_pow K hfix (η := z) ⟨N, hN0, hpN, hz.pow_eq_one⟩
    refine ⟨g, hg, Set.mem_iInter₂.2 fun η hη => ?_⟩
    obtain ⟨c, hc⟩ : n η ∣ N := Finset.dvd_prod_of_mem n hη
    obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one (ξ := η.1) (by rw [hc, pow_mul, hn1, one_pow])
    show g η.1 = η.1 ^ p ^ k
    rw [← hi, map_pow, e, ← pow_mul, ← pow_mul, mul_comm]
  exact ⟨g, hg, fun η hη => Set.mem_iInter.1 hgC ⟨η, hη⟩⟩

open ArtinAllFields.EF.EveryFieldAutomorphy in
theorem deg_iff (s : Γ p) (k : ℕ) : ArtinSoluble.L.HasDeg s k ↔ ∀ η : Qp p, IsPrimeToPRootOfUnity₂ η → s η ^ p ^ k = η := by
  refine ⟨fun h η hη => ((hη.map s).pw _).eq_of_close hη (h η hη.norm.le), fun h x hx => ?_⟩
  rcases hx.lt_or_eq with h1 | h1
  · refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_ |> fun e => by simpa [sub_eq_add_neg] using e
    rw [norm_neg, norm_pow, norm_gal]
    exact max_lt (pow_lt_one₀ (norm_nonneg _) h1 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)) h1
  · obtain ⟨η, hη, hd⟩ := teich h1
    have e : res p (mkO (s x) ((norm_gal s x).trans_le hx)) = res p (mkO (s η) (hη.map s).norm.le) := by
      rw [res_eq]
      show ‖s x - s η‖ < 1
      rw [← map_sub, norm_gal]; exact hd
    have e' := congrArg (· ^ p ^ k) e
    rw [← map_pow, ← map_pow, res_eq] at e'
    have e2 : ‖s x ^ p ^ k - η‖ < 1 := by
      have e3 : ‖s x ^ p ^ k - s η ^ p ^ k‖ < 1 := e'
      rwa [h η hη] at e3
    exact norm_sub_lt_one_trans₂ e2 (by rw [norm_sub_rev]; exact hd)

open ArtinAllFields.EF.EveryFieldAutomorphy in
theorem ex_deg_iff (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (k : ℕ) :
    (∃ s ∈ K.fixingSubgroup, ArtinSoluble.L.HasDeg s k) ↔ ∀ η ∈ K, IsPrimeToPRootOfUnity₂ η → η ^ p ^ k = η := by
  refine ⟨fun ⟨s, hs, h⟩ η hη hr => by simpa [fixes hs hη] using (deg_iff s k).1 h η hr, fun h => ?_⟩
  obtain ⟨g, hg, hg'⟩ := ex_frob K h
  refine ⟨g⁻¹, inv_mem hg, (deg_iff _ k).2 fun η hη => g.injective ?_⟩
  rw [map_pow, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hg' η hη]

open ArtinAllFields.EF.EveryFieldAutomorphy in
theorem resDeg_spec (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] :
    0 < resDeg K ∧ (∀ η ∈ K, IsPrimeToPRootOfUnity₂ η → η ^ p ^ resDeg K = η) ∧
      ∀ k, 0 < k → (∀ η ∈ K, IsPrimeToPRootOfUnity₂ η → η ^ p ^ k = η) → resDeg K ≤ k := by
  obtain ⟨ζ, N, hN0, hpN, hζ, hζK, hgen⟩ := gen K
  have hne : {f | 0 < f ∧ ∃ s ∈ K.fixingSubgroup, ArtinSoluble.L.HasDeg s f}.Nonempty := by
    refine ⟨N.totient, Nat.totient_pos.2 hN0, (ex_deg_iff K _).2 fun η hη hr => ?_⟩
    obtain ⟨i, rfl⟩ := hgen η hη hr
    have h1 := Nat.ModEq.pow_totient ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hpN)
    have h2 : ζ ^ p ^ N.totient = ζ := pow_congr hζ.pow_eq_one h1
    rw [← pow_mul, mul_comm, pow_mul, h2]
  obtain ⟨h0, h1⟩ := Nat.sInf_mem hne
  exact ⟨h0, (ex_deg_iff K _).1 h1, fun k hk hf => Nat.sInf_le ⟨hk, (ex_deg_iff K k).2 hf⟩⟩

theorem finite_subring_card_and_pow_eq_self {k : Type*} [CommRing k] [IsDomain k] [CharP k p] (S : Subring k) [Fintype S] :
    ∃ n : ℕ+, Fintype.card S = p ^ (n : ℕ) ∧ ∀ a : S, (a : k) ^ p ^ (n : ℕ) = a := by
  classical
  let F : Field S := Fintype.fieldOfDomain S
  have hc : CharP S p := CharP.subring k p S
  obtain ⟨n, -, hn⟩ := @FiniteField.card S F _ p hc
  refine ⟨n, hn, fun a => ?_⟩
  have e := FiniteField.pow_card a
  rw [hn] at e
  calc (a : k) ^ p ^ (n : ℕ) = ((a ^ p ^ (n : ℕ) : S) : k) := (SubmonoidClass.coe_pow a _).symm
    _ = a := congrArg Subtype.val e

theorem count {k : Type*} [CommRing k] [IsDomain k] [CharP k p] (S : Subring k) (hS : (S : Set k).Finite)
    {f : ℕ} (hf0 : 0 < f) (hf : ∀ a ∈ S, a ^ p ^ f = a)
    (hmin : ∀ n, 0 < n → (∀ a ∈ S, a ^ p ^ n = a) → f ≤ n) {x : k} (hx : x ^ p ^ f = x) : x ∈ S := by
  classical
  let iS : Fintype S := hS.fintype
  obtain ⟨n, hn, hfix⟩ := @finite_subring_card_and_pow_eq_self p _ k _ _ _ S iS
  have hfn : f ≤ n := hmin n n.2 fun a ha => hfix ⟨a, ha⟩
  have hq : 1 < p ^ f := Nat.one_lt_pow hf0.ne' (Fact.out : p.Prime).one_lt
  have hpow : p ^ f ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfn
  generalize p ^ f = q at hq hpow hf hx
  generalize p ^ (n : ℕ) = qn at hpow hn
  have hQ : (Polynomial.X ^ q - Polynomial.X : Polynomial k).natDegree = q := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hQ0 : (Polynomial.X ^ q - Polynomial.X : Polynomial k) ≠ 0 := by
    intro e
    rw [e, Polynomial.natDegree_zero] at hQ
    omega
  have hA : hS.toFinset.card = qn := by
    rw [← hn, ← Set.ncard_eq_toFinset_card _ hS, ← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    rfl
  have hroot : ∀ a : k, a ^ q = a → a ∈ (Polynomial.X ^ q - Polynomial.X : Polynomial k).roots.toFinset := by
    intro a ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact ha
  have hle : (Polynomial.X ^ q - Polynomial.X : Polynomial k).roots.toFinset.card ≤ hS.toFinset.card := by
    rw [hA]
    exact le_trans (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _)) (le_of_eq_of_le hQ hpow)
  have he : hS.toFinset = (Polynomial.X ^ q - Polynomial.X : Polynomial k).roots.toFinset :=
    Finset.eq_of_subset_of_card_le (fun a ha => hroot a (hf a (hS.mem_toFinset.1 ha))) hle
  have hm := hroot x hx
  rw [← he] at hm
  exact hS.mem_toFinset.1 hm

def integersOfSubfield (K : PadicCoeffField p) : Subring (O p) where
  carrier := {x | (x : Qp p) ∈ K}
  mul_mem' := fun ha hb => mul_mem (s := K) ha hb
  one_mem' := one_mem K
  add_mem' := fun ha hb => add_mem (s := K) ha hb
  zero_mem' := zero_mem K
  neg_mem' := fun ha => neg_mem (s := K) ha

theorem mem_integersOfSubfield {K : PadicCoeffField p} {x : O p} : x ∈ integersOfSubfield K ↔ (x : Qp p) ∈ K := Iff.rfl

theorem residue_eq_residue_mkInteger (x : O p) : res p x = res p (mkO (x : Qp p) x.2.2) := congrArg (res p) (Subtype.ext rfl)

theorem mem_of_pow (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {η : Qp p} (hη : IsPrimeToPRootOfUnity₂ η)
    (h : η ^ p ^ ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K = η) : η ∈ K := by
  classical
  obtain ⟨hf0, hf, hmin⟩ := resDeg_spec K
  have hrep : ∀ y ∈ (integersOfSubfield K).map (res p), y = 0 ∨ ∃ (r : Qp p) (_ : r ∈ K) (hr : IsPrimeToPRootOfUnity₂ r),
      y = res p (mkO r hr.norm.le) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Subring.mem_map.1 hy
    rcases res_rep (mem_integersOfSubfield.1 hx) x.2.2 with h' | ⟨r, hr, hr', hd⟩
    · exact Or.inl ((residue_eq_residue_mkInteger x).trans (residue_eq_zero_of_norm_lt_one₇ x.2.2 h'))
    · exact Or.inr ⟨r, hr, hr', (residue_eq_residue_mkInteger x).trans (res_close x.2.2 hr'.norm.le hd)⟩
  have hpw : ∀ (r : Qp p) (hr : IsPrimeToPRootOfUnity₂ r) (n : ℕ),
      res p (mkO r hr.norm.le) ^ n = res p (mkO (r ^ n) (hr.pw n).norm.le) := fun r hr n => by
    rw [← map_pow]
    exact congrArg (res p) (Subtype.ext (SubmonoidClass.coe_pow _ _))
  have hfin : (((integersOfSubfield K).map (res p) : Subring (kk p)) : Set (kk p)).Finite := by
    refine (((finite_primeToP_rootsOfUnity K).dependent_image fun r hr => res p (mkO r hr.2.norm.le)).insert 0).subset ?_
    intro y hy
    rcases hrep y hy with h' | ⟨r, hr, hr', e⟩
    · exact Or.inl h'
    · exact Or.inr ⟨r, ⟨hr, hr'⟩, e.symm⟩
  have hm : res p (mkO η hη.norm.le) ∈ (integersOfSubfield K).map (res p) := by
    refine count (p := p) _ hfin hf0 (fun y hy => ?_) (fun n hn hall => hmin n hn fun r hr hr' => ?_) ?_
    · rcases hrep y hy with rfl | ⟨r, hr, hr', rfl⟩
      · exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
      · rw [hpw r hr']
        exact res_close _ _ (by rw [hf r hr hr', sub_self, norm_zero]; exact one_pos)
    · have e := hall _ (Subring.mem_map.2 ⟨mkO r hr'.norm.le, mem_integersOfSubfield.2 hr, rfl⟩)
      rw [hpw r hr'] at e
      exact (hr'.pw _).eq_of_close hr' (close_res _ _ e)
    · rw [hpw η hη]
      exact res_close _ _ (by rw [h, sub_self, norm_zero]; exact one_pos)
  obtain ⟨x, hx, e⟩ := Subring.mem_map.1 hm
  exact mem_of_close hη (mem_integersOfSubfield.1 hx) (close_res x.2.2 hη.norm.le ((residue_eq_residue_mkInteger x).symm.trans e))

theorem deg_adj (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {ζ : Qp p} {N : ℕ} (hN : 0 < N) (hpN : ¬ p ∣ N)
    (hζ : ζ ^ N = 1) :
    ∃ d : ℕ, 0 < d ∧ Module.finrank ℚ_[p] (ArtinAllFieldsProofs.RootOfUnityAdjunction.adj K ζ) = d * Module.finrank ℚ_[p] K ∧
      ζ ^ p ^ (ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K * d) = ζ ∧
      ∀ k, 0 < k → ζ ^ p ^ k = ζ → (∀ η ∈ K, IsPrimeToPRootOfUnity₂ η → η ^ p ^ k = η) → ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K * d ≤ k := by
  classical
  have hr : IsPrimeToPRootOfUnity₂ ζ := ⟨N, hN, hpN, hζ⟩
  obtain ⟨hf0, hf, hmin⟩ := resDeg_spec K
  set f := ArtinAllFields.EF.EveryFieldAutomorphy.resDeg K
  obtain ⟨g, hg, hg'⟩ := ex_frob K hf
  have hex : ∃ e, 0 < e ∧ ζ ^ p ^ (f * e) = ζ := by
    refine ⟨N.totient, Nat.totient_pos.2 hN, ?_⟩
    have h1 := Nat.ModEq.pow_totient (x := p ^ f)
      (Nat.Coprime.pow_left f ((Fact.out : p.Prime).coprime_iff_not_dvd.2 hpN))
    rw [pow_mul p]
    exact pow_congr hζ h1
  set e := Nat.find hex with hed
  obtain ⟨he0, he⟩ := Nat.find_spec hex
  have hmul : ∀ i, ζ ^ p ^ (f * (e * i)) = ζ := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ e, Nat.mul_add, pow_add, pow_mul, ih, he]
  have hit : ∀ i, (g ^ i) ζ = ζ ^ p ^ (f * i) := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, hg' _ (hr.pw _), ← pow_mul, ← pow_add]
      rfl
  let z : Fin e → O p := fun i => mkO (ζ ^ p ^ (f * i.1)) (hr.pw _).norm.le
  let Q : Polynomial (O p) := ∏ i : Fin e, (Polynomial.X - Polynomial.C (z i))
  have hQg : Q.map (gO g) = Q := by
    have hinj : Function.Injective fun i : Fin e => (⟨(i.1 + 1) % e, Nat.mod_lt _ he0⟩ : Fin e) := by
      intro a b hab
      have h1 : (a.1 + 1) ≡ (b.1 + 1) [MOD e] := congrArg Fin.val hab
      exact Fin.ext ((Nat.ModEq.add_right_cancel' 1 h1).eq_of_lt_of_lt a.2 b.2)
    rw [Polynomial.map_prod]
    refine Fintype.prod_bijective _ (Finite.injective_iff_bijective.1 hinj) _ _ fun i => ?_
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    congr 2
    refine Subtype.ext ?_
    show g (ζ ^ p ^ (f * i.1)) = ζ ^ p ^ (f * ((i.1 + 1) % e))
    rw [hg' _ (hr.pw _), ← pow_mul, ← pow_add]
    conv_lhs => rw [show f * i.1 + f = f * (e * ((i.1 + 1) / e)) + f * ((i.1 + 1) % e) by
      rw [← Nat.mul_add, Nat.div_add_mod, Nat.mul_succ]]
    rw [pow_add, pow_mul, hmul]
  have horb : ∀ h ∈ K.fixingSubgroup, ∃ i : Fin e, h ζ = ζ ^ p ^ (f * i.1) := by
    intro h hh
    have hc : ∀ n, res p (gO h (Q.coeff n)) = res p (Q.coeff n) := fun n => by
      rw [res_eq, galoisInteger_apply]
      have hgc : g ((Q.coeff n : O p) : Qp p) = (Q.coeff n : O p) := by
        have := congrArg (fun R : Polynomial (O p) => ((R.coeff n : O p) : Qp p)) hQg
        simpa [Polynomial.coeff_map, galoisInteger_apply] using this
      rcases (Q.coeff n).2.2.lt_or_eq with h1 | h1
      · refine norm_sub_lt_one_trans₂ (b := 0) ?_ ?_
        · rw [sub_zero, norm_gal]; exact h1
        · rw [zero_sub, norm_neg]; exact h1
      · obtain ⟨θ, hθ, hd⟩ := teich h1
        have hgθ : g θ = θ := (hθ.map g).eq_of_close hθ (norm_sub_lt_one_trans₂ (b := ((Q.coeff n : O p) : Qp p))
          (by rw [← hgc, ← map_sub, norm_gal, norm_sub_rev]; exact hd) hd)
        have hθK : θ ∈ K := mem_of_pow K hθ ((hg' θ hθ).symm.trans hgθ)
        refine norm_sub_lt_one_trans₂ (b := θ) ?_ (by rw [norm_sub_rev]; exact hd)
        conv_lhs => rw [← fixes hh hθK, ← map_sub, norm_gal]
        exact hd
    have h0 : Q.eval (mkO ζ hr.norm.le) = 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, he0⟩ : Fin e)) ?_
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
      exact Subtype.ext (by simp [z, mkO])
    have hm : Q.map ((res p).comp (gO h)) = Q.map (res p) := by
      ext n; rw [Polynomial.coeff_map, Polynomial.coeff_map]; exact hc n
    have h1 : (Q.map (res p)).eval (res p (gO h (mkO ζ hr.norm.le))) = 0 := by
      rw [← hm, ← RingHom.comp_apply, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
    rw [Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h1
    obtain ⟨i, -, hi⟩ := h1
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero, res_eq] at hi
    exact ⟨i, (hr.map h).eq_of_close (hr.pw _) hi⟩
  have hint : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
  let R : Finset (Qp p) := Finset.univ.image fun i : Fin e => ζ ^ p ^ (f * i.1)
  have hroots : ((minpoly K ζ).rootSet (Qp p)) = (R : Set (Qp p)) := by
    ext y
    rw [Polynomial.mem_rootSet]
    constructor
    · rintro ⟨-, hy⟩
      obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (E := Qp p)).1
        (minpoly.eq_of_root (Algebra.IsAlgebraic.isAlgebraic ζ) hy)
      have hy' : ∃ h ∈ K.fixingSubgroup, h ζ = y := ⟨σ.restrictScalars ℚ_[p],
        (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩, hσ⟩
      obtain ⟨h, hh, rfl⟩ := hy'
      obtain ⟨i, hi⟩ := horb h hh
      simp only [Finset.mem_coe, R, Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, hi.symm⟩
    · intro hy
      simp only [Finset.mem_coe, R, Finset.mem_image] at hy
      obtain ⟨i, -, rfl⟩ := hy
      refine ⟨minpoly.ne_zero hint, ?_⟩
      rw [← hit]
      let σ : Qp p →ₐ[K] Qp p :=
        { toRingHom := ((g ^ i.1 : Γ p) : Qp p →+* Qp p),
          commutes' := fun x => fixes (pow_mem hg _) x.2 }
      show Polynomial.aeval (σ ζ) _ = 0
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdeg : (minpoly K ζ).natDegree = e := by
    rw [← Polynomial.card_rootSet_eq_natDegree (K := Qp p) (IsSeparable.tower_top K (Algebra.IsSeparable.isSeparable ℚ_[p] ζ))
      (IsAlgClosed.splits _)]
    simp only [hroots, Fintype.card_coe, Finset.coe_sort_coe]
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro a b hab
    by_contra hne
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) fun e => hne (Fin.ext e.symm))
    have hab' : ζ ^ p ^ (f * a.1) = ζ ^ p ^ (f * b.1) := hab
    rw [← hit, ← hit, show b.1 = a.1 + (b.1 - a.1) by omega, pow_add, AlgEquiv.mul_apply] at hab'
    have h2 := (g ^ a.1 : Γ p).injective hab'
    rw [hit] at h2
    exact Nat.find_min hex (show b.1 - a.1 < Nat.find hex by have := b.2; omega) ⟨by omega, h2.symm⟩
  refine ⟨e, he0, ?_, he, fun k hk hk1 hk2 => ?_⟩
  · have h2 := Module.finrank_mul_finrank ℚ_[p] K (IntermediateField.adjoin K {ζ})
    rw [IntermediateField.adjoin.finrank hint, hdeg, mul_comm] at h2
    exact h2.symm
  · have hdvd : f ∣ k := by
      rw [Nat.dvd_iff_mod_eq_zero]
      by_contra h0
      refine absurd (hmin (k % f) (Nat.pos_of_ne_zero h0) fun θ hθ hθ' => ?_) (not_le.2 (Nat.mod_lt _ hf0))
      have e1 : ∀ j, θ ^ p ^ (f * j) = θ := fun j => by
        induction j with
        | zero => simp
        | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hf θ hθ hθ']
      have := hk2 θ hθ hθ'
      rwa [← Nat.div_add_mod k f, pow_add, pow_mul, e1] at this
    obtain ⟨j, rfl⟩ := hdvd
    have hj : 0 < j := Nat.pos_of_mul_pos_left hk
    exact Nat.mul_le_mul_left f (Nat.find_le ⟨hj, hk1⟩)

end ArtinAllFieldsProofs.UniformizerRootAdjunction
