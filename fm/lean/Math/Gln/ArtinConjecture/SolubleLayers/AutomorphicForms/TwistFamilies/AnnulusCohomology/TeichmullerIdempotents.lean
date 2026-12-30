import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamInvariants.Idempotents
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
open Filter Topology Polynomial
open PadicHodge (Qp Γ tm)
open ArtinGaloisProofs.WeightLogAdditivity (RootOfUnityInTilt)
variable {p : ℕ} [hp : Fact p.Prime] {f : ℕ} {O S : Type} [CommRing O] [CommRing S] {ι : O →+* Qp p}

theorem dist_le (ι : O →+* Qp p) (le : ∀ a, ‖ι a‖ ≤ 1) {t a b : O} {k : ℕ} (h : t ^ k ∣ a - b) : dist (ι a) (ι b) ≤ ‖ι t‖ ^ k := by
  obtain ⟨c, e⟩ := h
  rw [dist_eq_norm, ← map_sub, e, map_mul, map_pow, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) (le c)

theorem ζ_appr (z : P.Roots p) (a : ℤ_[p]) {n k : ℕ} (l : n ≤ k) : z.ζ n ^ a.appr k = z.e (.ofAdd (a / (p : ℚ_[p]) ^ n)) := by
  obtain ⟨c, e⟩ := (pow_dvd_pow _ l).trans (Ideal.mem_span_singleton.1 (a.appr_spec k))
  have e := congrArg ((↑) : ℤ_[p] → ℚ_[p]) e
  push_cast at e
  have := NeZero.ne (p : ℚ_[p])
  rw [show a / (p : ℚ_[p]) ^ n = c + a.appr k • (1 / (p : ℚ_[p]) ^ n) by rw [nsmul_eq_mul]; field_simp; linear_combination e,
    ofAdd_add, map_mul, (z.ker _).2 c.2, one_mul, ofAdd_nsmul, map_pow]; rfl

variable (ι) in
def IsRingOfIntegers : Prop := ∃ E : IntermediateField ℚ_[p] (Qp p), FiniteDimensional ℚ_[p] E ∧ ∀ x, x ∈ ι.range ↔ x ∈ E ∧ ‖x‖ ≤ 1

theorem IsRingOfIntegers.le (h : IsRingOfIntegers ι) (a) : ‖ι a‖ ≤ 1 := h.elim fun _ h => ((h.2 _).1 ⟨a, rfl⟩).2

theorem IsRingOfIntegers.complete (h : IsRingOfIntegers ι) (inj : Function.Injective ι) {t : O} (t0 : ι t ≠ 0) (lt : ‖ι t‖ < 1) : IsAdicComplete (.span {t}) O := by
  have ⟨E, _, m⟩ := h
  have mem (a) := (m _).1 ⟨a, rfl⟩
  have key (n : ℕ) (x y : O) : x ≡ y [SMOD (Ideal.span {t} ^ n • ⊤ : Submodule O O)] ↔ dist (ι x) (ι y) ≤ ‖ι t‖ ^ n := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨dist_le ι h.le, fun l => ?_⟩
    obtain ⟨c, e⟩ := (m (ι (x - y) / ι (t ^ n))).2 ⟨div_mem (mem _).1 (mem _).1, by
      rw [norm_div]; exact div_le_one_of_le₀ (by simpa [dist_eq_norm] using l) (norm_nonneg _)⟩
    exact ⟨c, inj (by rw [map_mul, e, mul_div_cancel₀]; simp [t0])⟩
  have T := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt
  refine { haus' := fun x hx => inj (dist_le_zero.1 (ge_of_tendsto' T fun n => (key n _ _).1 (hx n))), prec' := fun u hu => ?_ }
  simp only [key] at hu ⊢
  have : FiniteDimensional ℚ_[p] E.toSubalgebra.toSubmodule := ‹_›
  obtain ⟨l, e, hl⟩ := cauchySeq_tendsto_of_isComplete E.toSubalgebra.toSubmodule.complete_of_finiteDimensional (fun n => (mem (u n)).1)
    (cauchySeq_of_le_tendsto_0' _ (fun _ _ => hu) T)
  obtain ⟨l, rfl⟩ := (m l).2 ⟨e, le_of_tendsto' hl.norm fun _ => h.le _⟩
  exact ⟨l, fun n => le_of_tendsto (tendsto_const_nhds.dist hl) ((eventually_ge_atTop n).mono fun _ => hu)⟩

theorem exists_ringOfIntegers_clearing_denominators {I} {x : S →+* Qp p} (h : IsPt I x) {J : Type} [Finite J] (a : J → Qp p) : ∃ (O : Type) (_ : CommRing O) (ι : O →+* Qp p) (y : S →+* O),
    ι.comp y = x ∧ Function.Injective ι ∧ IsRingOfIntegers ι ∧ ∃ s, ι s ≠ 0 ∧ ∀ j, ∃ b, ι b = ι s * a j := by
  obtain ⟨E₀, _, m⟩ := h.fin
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := .range a) fun _ _ => Algebra.IsIntegral.isIntegral _
  let E := E₀ ⊔ .adjoin ℚ_[p] (.range a)
  let O : Subring (Qp p) := E.toSubring ⊓ (NormedField.valuation (K := Qp p)).integer
  have lt : ‖(p : Qp p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨k, l⟩ := (eventually_all.2 fun j => ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).mul_const (a j)).norm.eventually_le_const (u := 1) (by simp)).exists
  exact ⟨O, _, O.subtype, x.codRestrict O fun b => ⟨(le_sup_left : _ ≤ E) (m b), h.le b⟩, rfl, Subtype.val_injective,
    ⟨E, inferInstance, fun _ => by rw [Subring.range_subtype]; rfl⟩, p ^ k, by simp [NeZero.ne p],
    fun j => ⟨⟨_, E.mul_mem (pow_mem (natCast_mem E p) k) ((le_sup_right : _ ≤ E) (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)), l j⟩, rfl⟩⟩

variable (p) in
def pol (ω : O) (ν : ZMod f) : O[X] := ∑ j ∈ .range (p ^ f - 1), monomial j (((ω ^ j) ^ (p ^ f - 2)) ^ p ^ ν.val)

theorem eval_pol (x : O →+* S) (s ω) (ν : ZMod f) : (pol p ω ν).eval₂ x s = ∑ j ∈ .range (p ^ f - 1), x (((ω ^ j) ^ (p ^ f - 2)) ^ p ^ ν.val) * s ^ j := by
  simp only [pol, eval₂_finset_sum, eval₂_monomial]

variable (r : RootOfUnityInTilt p f)

theorem N_eq : p ^ f - 1 = r.N := by simp [← r.hN]

def cj (μ : ZMod f) : Qp p := r.ω ^ p ^ μ.val

theorem y_fix {g} (h : P.Over f g 0) : PadicHodge.σF g r.y = r.y := by
  have : NeZero r.N := ⟨r.N0.ne'⟩
  obtain ⟨i, -, e⟩ := r.hy.eq_pow_of_pow_eq_one (ξ := PadicHodge.σF g r.y) (by rw [← map_pow, r.hy.pow_eq_one, map_one])
  rw [← e, (r.inj _ _).1 ((r.gal g e.symm).symm.trans (h _ r.ω_pow))]; simp

variable [NeZero f]

theorem N_unit : IsUnit (r.N : ℤ_[p]) := PadicInt.isUnit_iff.2 <| PadicInt.norm_natCast_eq_one_iff.2 <| (Nat.coprime_pow_left_iff (NeZero.pos f) _ _).1 (by simp [← r.hN])

theorem conjugateRoot_pow (μ) (n : ℕ) : cj r μ ^ p ^ n = cj r (μ + n) := by
  rw [cj, ← pow_mul, ← pow_add]; exact r.mod _ _ ((ZMod.natCast_eq_natCast_iff ..).1 (by simp))

theorem conjugateRoot_injective : Function.Injective (cj r) := fun μ ν e => by
  have := congrArg (· ^ p ^ (-ν).val) e
  simp only [conjugateRoot_pow, ZMod.natCast_zmod_val, add_neg_cancel] at this
  simpa [add_neg_eq_zero] using (ZMod.natCast_eq_natCast_iff ..).2 ((r.mod' (NeZero.pos f) _).1 (this.trans (by simp [cj])))

theorem idempotentPolynomial_eval_conjugateRoot {ω} (e : ι ω = r.ω) (ν μ : ZMod f) : (pol p ω ν).eval₂ ι (cj r μ) = if μ = ν then (r.N : Qp p) else 0 := by
  have one (μ) : cj r μ ^ r.N = 1 := by rw [cj, pow_right_comm, r.prim.pow_eq_one, one_pow]
  have n : cj r ν ≠ 0 := pow_ne_zero _ (r.prim.ne_zero r.N0.ne')
  have i : r.ω ^ (p ^ f - 2) = r.ω⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, ← r.prim.pow_eq_one, ← r.hN]; congr 1; have := r.N0; omega)
  rw [eval_pol, N_eq r, Finset.sum_congr rfl (g := ((cj r μ / cj r ν) ^ ·)) fun j _ => by simp only [map_pow, e]; rw [pow_right_comm r.ω, i, cj, cj]; ring]
  split_ifs with h
  · simp [h, n]
  · rw [geom_sum_eq (div_ne_one_of_ne ((conjugateRoot_injective r).ne h)), div_pow, one, one]; simp

open PadicHodge PadicHodge.W PadicHodge.G TotallyRealModularity.FontaineLaffaille.e in
theorem aeval_ω {G : ℤ_[p][X]} (h : aeval (tm r.y) G = 0) : aeval r.ω G = 0 := by
  have := ArtinGaloisProofs.WeightLogAdditivity.dD_aD_tm_root_pow r 1
  rw [pow_one, pow_one] at this
  rw [← _root_.map_eq_zero (fZ p), ← aeval_algHom_apply, ← this]
  exact (aeval_algHom_apply (⟨(dD p).comp (aD p), fun _ => rfl⟩ : Ainf p →ₐ[ℤ_[p]] BdR p) (tm r.y) G).trans (by rw [h, map_zero])

theorem eval_congr (j : ℤ_[p] →+* O) (inj : Function.Injective ι) (zp : ∀ a, ι (j a) = algebraMap _ _ a) (x : O →+* S) (s : PadicHodge.Ainf p →+* S)
    (hs : ∀ a, s (algebraMap _ _ a) = x (j a)) {F G : O[X]} (h : ∀ μ, F.eval₂ ι (cj r μ) = G.eval₂ ι (cj r μ)) : F.eval₂ x (s (tm r.y)) = G.eval₂ x (s (tm r.y)) := by
  have int : IsIntegral ℤ_[p] r.ω := .of_pow r.N0 (r.prim.pow_eq_one ▸ isIntegral_one)
  have : FaithfulSMul ℤ_[p] (Qp p) := .trans _ ℚ_[p] _
  have z : aeval (tm r.y) (minpoly ℤ_[p] r.ω) = 0 := by
    obtain ⟨Q, e⟩ := minpoly.isIntegrallyClosed_dvd int (p := .X ^ r.N - 1) (by simp [r.prim.pow_eq_one])
    refine (mul_eq_zero (b := aeval (tm r.y) Q)).1 ?_ |>.resolve_right fun k => ?_
    · rw [← map_mul, ← e, map_sub, aeval_X_pow, ← map_pow, r.hy.pow_eq_one]; simp
    · simpa [aeval_ω r k, derivative_X_pow, r.N0.ne', r.prim.ne_zero r.N0.ne'] using congrArg (fun G : ℤ_[p][X] => aeval r.ω (derivative G)) e
  obtain ⟨Q, e⟩ : (minpoly ℤ_[p] r.ω).map j ∣ F - G := by
    rw [← map_dvd_map ι inj ((minpoly.monic int).map j), Polynomial.map_map, show ι.comp j = (algebraMap ℚ_[p] _).comp (algebraMap _ _) from RingHom.ext zp,
      ← Polynomial.map_map, ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] int]
    by_cases n : (F - G).map ι = 0
    · rw [n]; exact dvd_zero _
    refine (IsAlgClosed.splits _).dvd_of_roots_le_roots (Polynomial.map_ne_zero (minpoly.ne_zero int.tower_top))
      ((Multiset.le_iff_subset (nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable ℚ_[p] r.ω)))).2 fun a m => (mem_roots n).2 ?_)
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic r.ω) (mem_aroots.1 m).2
    obtain ⟨d, -, -, e⟩ := ArtinGaloisProofs.WeightLogAdditivity.ex_deg r (NeZero.pos f)
    rw [IsRoot, eval_map, eval₂_sub, sub_eq_zero, e g]; exact h _
  rw [← sub_eq_zero, ← eval₂_sub, e, eval₂_mul, eval₂_map, ← show s.comp (algebraMap _ _) = x.comp j from RingHom.ext hs, ← hom_eval₂, ← aeval_def, z, map_zero, zero_mul]

end ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
