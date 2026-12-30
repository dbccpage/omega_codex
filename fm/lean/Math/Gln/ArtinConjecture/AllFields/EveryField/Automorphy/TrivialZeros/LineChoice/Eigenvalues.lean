import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Topology Gal RankInduction₂ NearRatio
open scoped Classical Matrix Polynomial
variable {n e : ℕ} {R R' κ : Type} [CommRing R] [CommRing R'] [Field κ]

section
open Polynomial
theorem charpoly_pow [IsDomain R] {M : Mat n R} {a : Fin (n + 1) → R} (h : M.charpoly = ∏ i, (X - .C (a i))) (e : ℕ) :
    (M ^ e).charpoly = ∏ i, (X - .C (a i ^ e)) := by
  obtain ⟨k, _, _, j, inj⟩ := Z.exists_algClosed R
  refine map_injective j inj (Polynomial.funext fun t => ?_)
  have := Z.det_aeval (M.map j) (.C t - X ^ e)
  rw [show (M.map j).charpoly = ((Finset.univ.val.map fun i => j (a i)).map (X - .C ·)).prod by
    rw [Multiset.map_map, Finset.prod_map_val]; simp [Matrix.charpoly_map, h, Polynomial.map_prod],
    roots_multiset_prod_X_sub_C, Multiset.map_map, Finset.prod_map_val, map_sub, aeval_C, aeval_X_pow] at this
  rw [← Matrix.charpoly_map, Matrix.eval_charpoly, Matrix.map_pow]
  exact this.trans (by simp [Polynomial.map_prod, eval_prod])

theorem root_pow {M : Mat n R} {a} (h : M.charpoly.IsRoot a) (e : ℕ) : (M ^ e).charpoly.IsRoot (a ^ e) := by
  rw [IsRoot.def, Matrix.eval_charpoly] at h ⊢
  rw [map_pow, ← (Matrix.scalar_commute a (.all a) M).geom_sum₂_mul, Matrix.det_mul, h, mul_zero]

def dsc (M : Mat n R) : R := (aeval M M.charpoly.derivative).det

theorem map_dsc_eq_dsc_map (f : R →+* R') (M : Mat n R) : f (dsc M) = dsc (M.map f) := by
  let := f.toAlgebra
  rw [dsc, dsc, f.map_det, Matrix.charpoly_map, derivative_map]
  exact congrArg _ ((aeval_algHom_apply (Algebra.ofId R R').mapMatrix M _).symm.trans (aeval_map_algebraMap R' _ _).symm)

theorem sep_iff (M : Mat n κ) : M.charpoly.Separable ↔ dsc M ≠ 0 := by
  rw [← _root_.map_ne_zero (algebraMap κ (AlgebraicClosure κ)), map_dsc_eq_dsc_map, dsc, Z.det_aeval, separable_def,
    isCoprime_iff_aeval_ne_zero_of_isAlgClosed κ (AlgebraicClosure κ)]
  simp [Matrix.charpoly_map, M.charpoly_monic.ne_zero, imp_iff_not_or]

theorem dsc_pow_ne_zero [IsDomain R] {M : Mat n R} {a : Fin (n + 1) → R} (h : M.charpoly = ∏ i, (X - .C (a i))) (inj : Function.Injective (a · ^ e)) : dsc (M ^ e) ≠ 0 := by
  obtain ⟨k, _, _, j, i⟩ := Z.exists_algClosed R
  rw [← _root_.map_ne_zero_iff j i, map_dsc_eq_dsc_map, ← sep_iff, Matrix.charpoly_map, charpoly_pow h]
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  exact separable_prod_X_sub_C_iff.2 (i.comp inj)

theorem charpoly_derivative_eval_ne_zero_of_dsc {M : Mat n R} (h : dsc M ≠ 0) {a} (r : M.charpoly.IsRoot a) : M.charpoly.derivative.eval a ≠ 0 := fun z => h <| by
  obtain ⟨Q, e⟩ := dvd_iff_isRoot.2 z
  rw [dsc, e, map_mul, Matrix.det_mul, map_sub, aeval_X, aeval_C, ← neg_sub, Matrix.det_neg]
  exact mul_eq_zero_of_left (mul_eq_zero_of_right _ ((M.eval_charpoly a).symm.trans r)) _

theorem charpoly_sub_one (M : Mat n R) : (M - 1).charpoly = M.charpoly.comp (X + 1) := by simpa using M.charpoly_sub_scalar 1
end

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)}

abbrev off (S : D.K.Lev) : Subgroup D.K.G := (Subgroup.closure (inertiaOff D.K.G S.set)).topologicalClosure

variable (S) in
def IsConjugateInProP (g h : D.K.G) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (f : D.K.G →* G), IsPGroup p G → IsLocallyConstant f → inertiaOff D.K.G S.set ≤ f.ker → IsConj (f g) (f h)

theorem IsConjugateInProP.exists {M : Type} [Monoid M] {a b} (c : IsConjugateInProP S a b) (f : D.K.G →* M) (lc : IsLocallyConstant f) (pg : ∀ g, f (g ^ p ^ e) = 1)
    (unr : ∀ g ∈ inertiaOff D.K.G S.set, f g = 1) : ∃ g, f (g * a * g⁻¹) = f b := by
  obtain ⟨G, _, q, i, su, inj, rfl⟩ : ∃ (G : Type) (_ : Group G) (q : D.K.G →* G) (i : G →* M), Function.Surjective q ∧ Function.Injective i ∧ i.comp q = f :=
    ⟨_, inferInstance, f.toHomUnits.rangeRestrict, (Units.coeHom M).comp f.toHomUnits.range.subtype, f.toHomUnits.rangeRestrict_surjective,
      Units.val_injective.comp Subtype.val_injective, rfl⟩
  replace lc : IsLocallyConstant q := .desc _ i lc inj
  have : Finite G := Set.finite_univ_iff.1 (su.range_eq ▸ lc.range_finite)
  obtain ⟨g, h⟩ := su.exists.1 (isConj_iff.1 (c G q (su.forall.2 fun g => ⟨e, by rw [← map_pow]; exact (map_eq_one_iff i inj).1 (pg g)⟩) lc
    fun g m => (map_eq_one_iff i inj).1 (unr g m)))
  exact ⟨g, by simp [← h]⟩

section
variable [IsCNL R] {ρ : MatRep D.K.G (Fin (n + 1)) R}

theorem eq_of_quot {a b : R} (h : ∀ e : ℕ, Ideal.Quotient.mk (maximalIdeal R ^ e) a = Ideal.Quotient.mk _ b) : a = b :=
  sub_eq_zero.1 ((Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top').le (Ideal.mem_iInf.2 fun e => Ideal.Quotient.eq.1 (h e)))

variable (h : ρ.IsRep R S.set)
include h

theorem const_quot (e : ℕ) : IsLocallyConstant (ρ.map (Ideal.Quotient.mk (maximalIdeal R ^ e))) := (IsLocallyConstant.iff_eventually_eq _).2 fun g =>
  (eventually_all.2 fun i => eventually_all.2 fun k => isCont_iff_of_finite.1 (h.cont i k) e g).mono fun _ m =>
    Matrix.ext fun i k => Ideal.Quotient.eq.2 (by simpa [ringJacobson_eq_maximalIdeal] using m i k)

theorem rep_off {g} (m : g ∈ off S) : ρ g = 1 := Matrix.ext fun i k => eq_of_quot fun e => by
  have := Subgroup.topologicalClosure_minimal _ (t := MonoidHom.ker (ρ.map (Ideal.Quotient.mk (maximalIdeal R ^ e))))
    ((Subgroup.closure_le _).2 fun g m => by simp [h.unr g m]) ((const_quot h e).isClosed_fiber 1) m
  exact (congrFun₂ this i k).trans (by simp [Matrix.one_apply])

theorem charpoly_eq_of_conj₃ (one : ∀ g i k, (ρ g - 1) i k ∈ maximalIdeal R) {a b} (c : IsConjugateInProP S a b) : (ρ a).charpoly = (ρ b).charpoly := by
  have pw (g) (e : ℕ) : ∀ i k, (ρ (g ^ p ^ e) - 1) i k ∈ maximalIdeal R ^ e := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ p, pow_mul, map_pow, ← mul_geom_sum, pow_succ]
      intro i k
      rw [Matrix.mul_apply]
      refine Ideal.sum_mem _ fun m _ => Ideal.mul_mem_mul (ih i m) ?_
      convert add_mem (Ideal.sum_mem (t := .range p) _ fun l _ => one ((g ^ p ^ e) ^ l) m k) ((maximalIdeal R).mul_mem_right ((1 : Mat n R) m k) h.1) using 1
      simp [Matrix.sum_apply]
  refine Polynomial.ext fun i => eq_of_quot fun e => ?_
  obtain ⟨g, hg⟩ := c.exists (e := e) _ (const_quot h e) (fun g => Matrix.ext fun i k => (Ideal.Quotient.eq.2 (pw g e i k)).trans (by simp [Matrix.one_apply]))
    fun g m => by simp [h.unr g m]
  rw [show (ρ a).charpoly = (ρ (g * a * g⁻¹)).charpoly by rw [map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]]
  simp only [← Polynomial.coeff_map, ← Matrix.charpoly_map]
  exact congrArg (fun x => (Matrix.charpoly x).coeff i) hg

theorem exists_kind (one : ∀ g i k, (ρ g - 1) i k ∈ maximalIdeal R) (k : Kind O D) {T} (l : S ≤ T) (ne : (MC.tames T).Nonempty) :
    ∃ y : MatRep D.K.G (Fin (n + 1)) R, ⇑y = k.rep ρ ∧ MC.Small T y := by
  unfold Kind.rep
  cases k.dual
  · exact ⟨ρ, rfl, h.mono l, one, ne⟩
  refine ⟨⟨⟨fun g => (ρ g⁻¹)ᵀ, by simp⟩, by simp⟩, rfl, .mono (S := S.set) ⟨h.1, fun i k => (h.cont k i).comp continuous_inv, fun g m => ?_⟩ l, fun g i k => ?_, ne⟩
  · exact Matrix.transpose_eq_one.2 ((MonoidHom.ker ρ).inv_mem (h.unr g m))
  · simpa [Matrix.one_apply, eq_comm] using one g⁻¹ k i
end

variable [Algebra O R] [Algebra O R'] (z : PlainUniversalRingEmpty O D n →ₐ[O] R)

abbrev mx : D.K.G → Mat n R := ((uP O D Empty n).map z).mat

omit [Algebra O R'] in
theorem map_pointMatrix (f : R →+* R') (g) : (mx z g).map f = ((uP O D Empty n).map fun a => f (z a)).mat g := map_toMat ..

theorem xQ_eq_charpoly_comp (q : TamePrime D.K) : xQ q z = (mx z (frob q.1)).charpoly.comp (.X + 1) := by rw [xQ_eq_map_dat_Q, Summands₂.Q_dat, charpoly_sub_one]
theorem root_iff (q : TamePrime D.K) {α} : (xQ q z).IsRoot (α - 1) ↔ (mx z (frob q.1)).charpoly.IsRoot α := by simp [xQ_eq_charpoly_comp]

theorem xQ_eq_mul_halves (q : TamePrime D.K) (z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] R) (t : ∀ j, j.1 = n → z ((uP O D Empty _).t j) = 0) :
    xQ q z = xQ q (z.comp (subSolutionHom O D _ 0 n)) * xQ q (z.comp (subSolutionHom O D _ (n + 1) n)) := by
  rw [xQ_comp_subP q z (by omega), xQ_comp_subP q z (by omega), xQ_eq_map_dat_Q, Summands₂.Q_dat, Summands₂.Q_dat, Summands₂.Q_dat]
  have e : Summands₂.Ends 0 n ((uP O D Empty _).map z).t := fun j h => t j (by rcases h with h | h <;> omega)
  rw [Sol.mat, (e.tri (j := n) (.inr (by omega)) _).charpoly_eq rfl, ← Summands₂.toMat_sub (by omega), ← Summands₂.toMat_sub (by omega)]
  rfl

variable (S) in
def IsPt : Prop := IsLocalHom z ∧ ∃ H, Std D (0 : Exp Empty n) H ∧ plainSolutionIdeal O 0 H S ≤ RingHom.ker z

namespace IsPt
variable [IsCNL R] {z} (h : IsPt S z) {a b : D.K.G}
include h

theorem rep : ∃ ρ : MatRep D.K.G (Fin (n + 1)) R, mx z = ρ ∧ ρ.IsRep R S.set ∧ ∀ g i k, (ρ g - 1) i k ∈ maximalIdeal R := by
  obtain ⟨_, H, st, l⟩ := h
  have s := (st.plainSolutionIdeal_le z).1 l
  have m := Pl.uP_mem (D := D) z
  have pm : (p : R) ∈ nonunits R := fun u => IsScal.p_mem (O := O) (by simpa using (IsUnit.of_map z (p : PlainUniversalRingEmpty O D n) (by rwa [map_natCast])).map (Ser.const O))
  unfold mx
  generalize (uP O D Empty n).map z = P at s m
  refine ⟨⟨⟨fun g => toMat P.t (P.r g), by simp [s.junk 1]⟩, fun g h => ?_⟩, funext fun g => by simp [Sol.mat, s.x], ⟨pm, fun i k => ?_, fun g m => by simp [s.unr g m]⟩, fun g i k => ?_⟩
  · rw [← toMat_orderMul]
    refine congrArg (toMat P.t) ((s.mul _ (st.base_le g.2) _ (st.base_le h.2)).trans ?_)
    rw [star, if_pos (D.K.le g.2), Pl.mul, dmul_zero_exp_eq_omul]
  · exact ((s.cont i k).comp (continuous_inclusion st.base_le)).const_smul (wt P.t i k)
  · have : wt P.t i k * (P.r g i k - (1 : Mat n R) i k) ∈ maximalIdeal R := Ideal.mul_mem_left _ _ (m (.inr (.inr (g, i, k))))
    rw [mul_sub] at this
    change (toMat P.t (P.r g) - 1) i k ∈ _
    rw [← toMat_one (t := P.t)]; exact this

theorem cj (c : IsConjugateInProP S a b) : (mx z a).charpoly = (mx z b).charpoly := let ⟨_, e, r, one⟩ := h.rep; e ▸ charpoly_eq_of_conj₃ r one c

theorem pow (m : (a ^ e)⁻¹ * b ∈ off S) : mx z b = mx z a ^ e := by
  obtain ⟨ρ, k, r, -⟩ := h.rep
  rw [k, ← mul_inv_cancel_left (a ^ e) b, map_mul, rep_off r m, mul_one, map_pow]

theorem dsc_mx_ne_zero_of_cj [IsDomain R] {g} (c : IsConjugateInProP S g b) (m : (a ^ e)⁻¹ * b ∈ off S) (ne : dsc (mx z a ^ e) ≠ 0) : dsc (mx z g) ≠ 0 := by
  obtain ⟨k, _, _, j, i⟩ := Z.exists_algClosed R
  rw [← map_ne_zero_iff j i, map_dsc_eq_dsc_map, ← sep_iff, Matrix.charpoly_map] at ne ⊢
  rwa [h.cj c, h.pow m]
end IsPt

variable {z}

theorem dsc_frob_pow_ne_zero [IsCNL R] [IsLocalHom z] {𝔭 X} (h : IsPBase 0 A 𝔭 X) (s : plainSolutionIdeal O 0 D.F S ≤ RingHom.ker z) (l : RingHom.ker z ≤ 𝔭) {v : D.K.Prime}
    (m : v.place ∈ A.set) (pos : 0 < e) : dsc (mx z (frob v) ^ e) ≠ 0 := by
  have := h.prime
  have t : Lo.frac 𝔭 ∘ (uP O D Empty n).t = 0 := Lo.atP_t_eq_zero_of_le h.level.choose_spec
  have ind : Lo.Indep fun i => Lo.frac 𝔭 ((uP O D Empty n).r (frob v) i i) := h.indep v m
  rw [show mx z (frob v) = (toMat (uP O D Empty n).t ((uP O D Empty n).r (frob v))).map z.toRingHom by
    rw [mx, Sol.mat, ((Lo.std.plainSolutionIdeal_le z).1 s).x, map_toMat]; rfl, ← Matrix.map_pow, ← map_dsc_eq_dsc_map]
  refine mt (@l _) ?_
  rw [← Lo.frac_zero, map_dsc_eq_dsc_map, Matrix.map_pow, map_toMat, t]
  refine dsc_pow_ne_zero (Matrix.charpoly_of_upperTriangular _ fun i k (l : k < i) => ?_) (Lo.Indep.inj fun a b k => ?_)
  · rw [toMat_apply, wt, Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩), zero_mul]
    exact if_pos ⟨le_rfl, l⟩
  · exact funext fun i => Nat.eq_of_mul_eq_mul_left pos (congrFun (@ind (e * a ·) (e * b ·) (by simpa [toMat_apply, pow_mul] using k)) i)

include p in
theorem ker_ne_bot [IsNoetherianRing R] {σ : Type} [Infinite σ] (z : Ser O σ →ₐ[O] R) (fin : z.Finite) : RingHom.ker z ≠ ⊥ := fun h => by
  obtain ⟨s, l, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) ((fun i => z (Ser.X O i)) '' .univ)).1 (IsNoetherian.noetherian _)
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 l
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset s
  have : IsLocalHom (algebraMap O O) := ⟨fun _ => id⟩
  obtain ⟨f, hf⟩ := AnalyticLocalRing.ex (O := O) (fun i => if i ∈ s then 0 else (p : O)) fun i => by split_ifs; exacts [zero_mem _, IsScal.p_mem]
  let := z.toRingHom.toAlgebra
  have : Module.Finite (Ser O σ) R := fin
  have := RingHom.ker_isPrime f
  obtain ⟨Q, -, -, k⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) (⊥ : Ideal R) (h.trans_le bot_le)
  replace k (i) : z (Ser.X O i) ∈ Q ↔ i ∈ s := (SetLike.ext_iff.1 k (Ser.X O i)).trans (by simp [hf, NeZero.ne p])
  exact hi ((k i).1 (e.trans_le (Ideal.span_le.2 (Finset.forall_mem_image.2 fun i => (k i).2)) (Ideal.subset_span ⟨i, trivial, rfl⟩)))

theorem of_parallelLocus [IsNoetherianRing R] {𝔭 : Ideal (PlainUniversalRingEmpty O D n)} (q : 𝔭.IsPrime) {𝔠} (fin : z.Finite) (h : RingHom.ker z = parallelLocus 0 𝔭 𝔠 S) :
    conditionSolutionIdeal O 0 D.F 𝔠 S ≤ RingHom.ker z ∧ RingHom.ker z ≤ 𝔭 := by
  have : Infinite ℤ_[p]ˣ := .of_injective (fun k : ℕ => (isUnit_one_sub_self_of_mem_nonunits (k * p : ℤ_[p]) (mul_mem_nonunits_right PadicInt.p_nonunit)).unit)
    fun a b e => by simpa [Units.ext_iff, NeZero.ne p] using e
  have : Infinite (𝔾 p) := .of_surjective (eps p) fun u => (D.eps_onto u).imp fun _ => And.right
  have ne := ker_ne_bot z fin
  rw [h] at ne ⊢
  obtain ⟨_, ⟨u, hu, -⟩, -⟩ := not_forall₂.1 (mt Ideal.span_eq_bot.2 ne)
  exact ⟨fun r m => Ideal.subset_span ⟨u, hu, Ideal.mul_mem_left _ _ m⟩,
    Ideal.span_le.2 fun r ⟨u, hu, m⟩ => by_contra fun n => hu (Ideal.subset_span ⟨r, n, Lo.pall_le_pall_diag (mul_comm u r ▸ m)⟩)⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.RetractionPrimitivity
