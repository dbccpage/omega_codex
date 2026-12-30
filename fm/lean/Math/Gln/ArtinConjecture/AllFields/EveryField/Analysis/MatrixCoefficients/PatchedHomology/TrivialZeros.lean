import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2 Weight algHom algHom_apply)
open ArtinSoluble.L.Op (Witt)
open scoped MC
open MC (𝕆)
open Blk (recip)
variable {p n : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {A B C : Type} [Ring B] [Algebra (NormalClosureIntegers K)[X] B]
  [CommRing A] [IsCNL A] [PComplete p A] [Algebra (Z2 p) A] [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C] {F : Model 𝔈 K} {P : Par (n + 1)} {ρ : GL (Fin (n + 1)) K → B} {𝒯 : Torus K} {Θ : MC.𝔸 A 𝒯.G} {x : BanachAlgebraPoint p A C}
  {ϖ : Kˣ} {q e : ℕ} {w : Blk.weil K}

variable (A) in
def cyc (w : Blk.weil K) : Aˣ := (Blk.cyc w.1).map ((algebraMap (Z2 p) A).comp Vec.toUnramifiedQuadraticIntegers).toMonoidHom

def weilCyclotomicCharacter (w : Blk.weil K) : ℂ_[p]ˣ := (Blk.cyc w.1).map ((algebraMap (PadicAlgCl p) ℂ_[p]).comp ((Z2 p).subtype.comp Vec.toUnramifiedQuadraticIntegers)).toMonoidHom

theorem cyc_eq {z : K} {u : ℤ_[p]ˣ} {d : ℤ} (h : Algebra.norm ℚ_[p] z = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ d) : EF.Op.cyc z = u.val := by
  have p0 : (p : ℚ_[p]) ^ d ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  have v := Padic.norm_eq_zpow_neg_valuation (mul_ne_zero (PadicInt.coe_ne_zero.2 u.ne_zero) p0)
  rw [norm_mul, ← PadicInt.norm_def, PadicInt.norm_units, one_mul, Padic.norm_p_zpow,
    zpow_right_inj₀ (Nat.cast_pos.2 (NeZero.pos p)) (Nat.cast_ne_one.2 (Fact.out : p.Prime).ne_one), neg_inj] at v
  rw [EF.Op.cyc, h, ← v, mul_div_cancel_right₀ _ p0]; exact Function.leftInverse_invFun (f := fun z : ℤ_[p] => (z : ℚ_[p])) Subtype.val_injective _

theorem cycPow_recip (k) : cycPow k (recip w).val = Vec.toUnramifiedQuadraticIntegers (Blk.cyc w.1 ^ k).val := by
  rw [cycPow, ← Units.val_zpow_eq_zpow_val, show recip w ^ k = recip (w ^ k) from ((recip (K := K)).toMonoidHom.map_zpow w k).symm, cyc_eq (Blk.algNorm_recip _), Subgroup.coe_zpow, map_zpow]

theorem cycPow_cyc (k) : algebraMap _ A (cycPow k (recip w).val) = (cyc A w ^ k : Aˣ) := by rw [cycPow_recip, cyc, ← MonoidHom.map_zpow _ (Blk.cyc w.1)]; rfl
theorem cycPow_recip_eq_weilCyclotomicCharacter_pow (k) : ((cycPow k (recip w).val : PadicAlgCl p) : ℂ_[p]) = (weilCyclotomicCharacter w).val ^ k := by
  rw [cycPow_recip, ← Units.val_zpow_eq_zpow_val (weilCyclotomicCharacter w), weilCyclotomicCharacter, ← MonoidHom.map_zpow _ (Blk.cyc w.1)]; rfl

theorem cyc_p (h : (recip w).val = p) : cyc A w = 1 := by
  have := (cyc_eq (Blk.algNorm_recip w)).symm.trans (cyc_eq (u := 1) (d := Module.finrank ℚ_[p] K)
    (by rw [h, ← map_natCast (algebraMap ℚ_[p] K), Algebra.norm_algebraMap]; simp))
  rw [cyc, Units.ext this, map_one]

theorem q_ne (un : IsUnif ϖ q) : q ≠ 0 := fun h => by simpa [h] using un.card

theorem norm_p (un : IsUnif ϖ q) : ∃ e : ℕ, ‖(p : K)‖ = ‖ϖ.val‖ ^ (e + 1) := by
  have lt : ‖(p : K)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']; exact Padic.norm_p_lt_one
  have pos := norm_pos_iff.2 ϖ.ne_zero
  obtain ⟨e, a, b⟩ := exists_nat_pow_near_of_lt_one (norm_pos_iff.2 (NeZero.ne (p : K))) lt.le pos ((un.lt _).2 le_rfl)
  have k := un.lt (p / ϖ.val ^ e)
  rw [norm_div, norm_pow, div_lt_one (pow_pos pos _), div_le_iff₀' (pow_pos pos _)] at k
  have h := b.eq_of_not_lt fun l => a.not_ge (k.1 l)
  cases e; exacts [absurd h lt.ne, ⟨_, h⟩]

section
variable (un : IsUnif ϖ q) (h : ‖(recip w).val‖ = ‖ϖ.val‖ ^ e)
include un h

theorem pow_deg : (p : ℚ) ^ Blk.deg w.1 = q ^ e := by
  have := Blk.norm_recip w
  rw [h, pow_right_comm, eq_inv_of_mul_eq_one_right un.card, inv_pow, zpow_neg, inv_inj] at this
  exact Rat.cast_injective (α := ℝ) (by push_cast; exact this.symm)

theorem prod_recip : ∏ σ : Emb p K, σ (recip w) = q ^ e * (cycPow 1 (recip w).val).1 := by
  have := congrArg (Rat.cast (K := ℚ_[p])) (pow_deg un h)
  push_cast at this
  rw [← Algebra.norm_eq_prod_embeddings, Blk.algNorm_recip, this, map_mul, map_pow, map_natCast, mul_comm, cycPow_recip, zpow_one]; rfl

theorem algHom_shift (m : Emb p K → ℤ) (k : ℤ) : (algHom (m · + k) (recip w)).val = algHom m (recip w) * (q ^ e * (weilCyclotomicCharacter w).val) ^ k := by
  have := congrArg (algebraMap _ ℂ_[p]) (prod_recip un h)
  rw [map_prod, map_mul, map_pow, map_natCast] at this
  rw [← this.trans (congrArg _ ((cycPow_recip_eq_weilCyclotomicCharacter_pow 1).trans (zpow_one _))), algHom_apply, algHom_apply, ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun σ _ => zpow_add₀ ((map_ne_zero _).2 (Units.ne_zero _)) _ _
end

theorem rho_centre (sub : P.IsSub ρ) {z : Kˣ} (le : ‖z.val‖ ≤ 1) (h : z.val = p ∨ algebraMap (NormalClosureIntegers K)[X] B .X = 0) :
    ρ (dg _ 0 z) = algebraMap (NormalClosureIntegers K)[X] B (.C ((∏ σ, integralEmbedding σ z.val) ^ ∑ i, P.𝒱.hw i)) := by
  have hp : 2 < p := lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)
  have near (e) : ∃ Q, Near K e (fun w => pw w (∏ σ ∈ cmType K !P.s, Loc.embIn ℂ_[p] σ z)) Q ∧ algebraMap _ B Q = 1 := by
    rcases h with h | h
    · refine ⟨1, fun w _ => ?_, map_one _⟩
      have : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
      simp only [h, map_natCast, Finset.prod_const, pw, norm_pow, this]
      rw [inv_pow, ← zpow_natCast (p : ℝ), ← zpow_neg, Int.log_zpow (by omega), zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (NeZero.ne _))]
      simp
    · obtain ⟨Q, k⟩ := exists_near_pw_prod_embIn (s := P.s) hp z e
      refine ⟨.X * Q.divX + 1, fun w l => ?_, by rw [map_add, map_mul, h, zero_mul, zero_add, map_one]⟩
      refine le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (k w l) ((norm_neg _).trans_le (k 0 (by simp)))))
      have (w : ℂ_[p]) := congrArg (Polynomial.aeval w) Q.X_mul_divX_add
      rw [← this w, ← this 0]
      simp only [CritCl.pw0, map_add, map_mul, map_one, Polynomial.aeval_X, Polynomial.aeval_C]; ring
  obtain ⟨c, k⟩ := sub.le
  refine sub_eq_zero.1 (sub.complete.haus' _ fun e => ?_)
  obtain ⟨Q, nr, one⟩ := near (e + c)
  have ac := Crit.act_centre (𝒱 := P.𝒱) hp le nr
  generalize Polynomial.C ((∏ σ, integralEmbedding σ z.val) ^ ∑ i, P.𝒱.hw i) = a at ac ⊢
  obtain ⟨b, d⟩ := k (.single (dg _ 0 z) 1 - .single 1 (a * Q)) e (fun x m => by
    rcases Finset.mem_union.1 (Finsupp.support_sub m) with m | m <;> rw [((Finsupp.mem_support_single ..).1 m).1]
    exacts [stepDiagonal_mem_monoid le, one_mem _]) fun f ω => by
      rw [Finsupp.sum_sub_index fun _ _ _ => by rw [map_sub, sub_mul], Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), map_one, one_mul,
        ← Crit.act_apply hp (stepDiagonal_mem_monoid le), ← Crit.act_apply hp (one_mem _), (Crit.isAct hp).one, ← Crit.smul_apply, ← Crit.sub_apply]
      exact Crit.pow_dvd_iff.1 ((ac f).imp fun _ => sub_eq_of_eq_add') ω
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_smul .., Finsupp.sum_single_index (by exact zero_smul ..), Finsupp.sum_single_index (by exact zero_smul ..), one_smul, sub.one,
    Algebra.smul_def, map_mul, one, mul_one, mul_one] at d
  rw [d, SModEq.zero, ← map_natCast (algebraMap (NormalClosureIntegers K)[X] B), ← map_pow, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) e) trivial

theorem hw_last_eq_zero (𝒱 : Weight (n + 1)) : 𝒱.hw (.last n) = 0 := by
  obtain ⟨i, e⟩ := 𝒱.isLeast.1
  have := 𝒱.anti.antitone i.le_last
  have := 𝒱.highestWeightEq (.last n)
  rw [Fin.val_last] at this; omega

theorem big_le : P.big ≤ bound P.twistedWeights := by
  have a (i) : |P.twistedWeights i| ≤ ∑ i, (|P.twistedWeights i| + 1) - (n + 1) := by
    simpa [Finset.sum_add_distrib] using Finset.single_le_sum (f := fun i => |P.twistedWeights i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  rw [bound, Par.big]
  generalize ∑ i, (|P.twistedWeights i| + 1) = H at a ⊢
  have b (i : Fin (n + 1)) : |P.k| ≤ H ∧ n + 1 ≤ H ∧ P.𝒱.hw i ≤ 2 * H := by
    have k := And.intro (And.intro (a 0) (a (.last n))) (And.intro (a i) (a i.rev))
    simp only [Par.twistedWeights, abs_le, Fin.rev_rev, Fin.rev_zero, hw_last_eq_zero] at k ⊢
    cases h : P.o <;> simp only [h, cond_true, cond_false] at k <;> omega
  have := Finset.sum_le_card_nsmul .univ _ _ fun i _ => (b i).2.2
  rw [Finset.card_fin, nsmul_eq_mul] at this
  push_cast at this ⊢
  nlinarith [b 0, mul_nonneg (Int.natCast_nonneg n) (show 0 ≤ H by have := b 0; omega)]

variable (P ρ) in
def Sing (m : Emb p K → ℤ) : Prop := ∃ h c : ℕ, ∀ (d : GL (Fin (n + 1)) K →₀ NormalClosureIntegers K) (e : ℕ), ↑d.support ⊆ plus (n + 1) K false →
  (∀ g ∈ doms (n + 1) K P.s h, ‖d.sum fun x a => algebraMap _ ℂ_[p] a * algHom m x.det * g x‖ ≤ (p : ℝ)⁻¹ ^ (e + c)) →
  (p : B) ^ e ∣ d.sum fun x a => Polynomial.C a • ρ (dg _ 0 x.det * idOrInverseTranspose false x)

variable (χ : Chars 𝒯.G C) (m : Emb p K → ℤ) (k : ℤ) (z : Aˣ)

variable (x ϖ) in
def Hits : Prop := ∀ (w : Blk.weil K) (e : ℕ), ‖(recip w).val‖ = ‖ϖ.val‖ ^ e →
  (χ (𝒯.S.π (recip w)) : C) • x.baseRingHom₂ (cyc A w ^ k * z ^ e : Aˣ) = algebraMap ℂ_[p] _ (Blk.mono (m · + k) (recip w))

namespace Hits
variable {χ m k z} (hit : Hits x ϖ χ m k z) (un : IsUnif ϖ q)
include hit un

theorem eq (h : ‖(recip w).val‖ = ‖ϖ.val‖ ^ e) (s c : ℕ) (l t : ℤ) (E : s + e * k = c + e * t) : (χ (𝒯.S.π (recip w)) : C) • x.baseRingHom₂ (q ^ s * (cyc A w ^ (l + t) * z ^ e : Aˣ)) =
    algebraMap ℂ_[p] _ ((q ^ c : ℕ) * (cycPow l (recip w).val : PadicAlgCl p) * algHom (m · + t) (recip w)) := by
  have a (l : ℤ) : x.baseRingHom₂ (cyc A w ^ l : Aˣ) = algebraMap ℂ_[p] _ ((weilCyclotomicCharacter w).val ^ l) := by rw [← cycPow_cyc, ← cycPow_recip_eq_weilCyclotomicCharacter_pow]; exact x.pt.z2 _
  have b (m) : (Blk.mono m (recip w) : ℂ_[p]) = algHom m (recip w) := by
    rw [algHom_apply]; exact (map_prod (algebraMap (PadicAlgCl p) ℂ_[p]) _ _).trans (Finset.prod_congr rfl fun _ _ => map_zpow₀ _ _ _)
  rw [← sub_add_cancel (l + t) k, zpow_add, mul_assoc (cyc A w ^ _), Units.val_mul, ← mul_assoc, map_mul x.baseRingHom₂, ← mul_smul_comm, hit w e h, map_mul x.baseRingHom₂, a, map_pow x.baseRingHom₂, map_natCast x.baseRingHom₂,
    ← map_natCast (algebraMap ℂ_[p] x.A), ← map_pow, ← map_mul, ← map_mul, b, algHom_shift un h, algHom_shift un h, cycPow_recip_eq_weilCyclotomicCharacter_pow]
  have Q := congrArg ((q : ℂ_[p]) ^ ·) E
  have n := (weilCyclotomicCharacter w).ne_zero
  simp only [zpow_add₀ (Nat.cast_ne_zero.2 (q_ne un) : (q : ℂ_[p]) ≠ 0), zpow_mul, zpow_natCast] at Q
  refine congrArg _ ?_
  rw [zpow_sub₀ n, zpow_add₀ n, mul_zpow, mul_zpow, Nat.cast_pow]
  generalize (weilCyclotomicCharacter w).val = y at n ⊢
  generalize (algHom m (recip w)).val = μ
  linear_combination y ^ l * y ^ t * μ * (Q + (q : ℂ_[p]) ^ s * ((q : ℂ_[p]) ^ e) ^ k * mul_inv_cancel₀ (zpow_ne_zero k n))

theorem lifts [Nontrivial x.A] : 𝒯.S.Lifts χ (algHom m) := Blk.recip_surjective.forall.2 fun w h => (algebraMap C x.A).injective <| by
  have := hit.eq un (e := 0) h 0 0 0 0 (by simp)
  rw [cycPow_recip_eq_weilCyclotomicCharacter_pow] at this
  rw [← IsScalarTower.algebraMap_apply]
  simpa only [pow_zero, add_zero, zpow_zero, one_mul, Units.val_one, map_one, Nat.cast_one, Algebra.smul_def, mul_one] using this

variable [Algebra (NormalClosureIntegers K)[X] (𝕆 A)] [IsScalarTower (Z2 p) (NormalClosureIntegers K)[X] (𝕆 A)] [IsAddTorsionFree (𝕆 A)] [Nontrivial x.A]
  {Z : (𝒯.G → ArtinSoluble.C.Rec.Pole p (F.Idx (n + 1)) → B) →ₗ[(NormalClosureIntegers K)[X]] 𝕆 A} (sub : P.IsSub ρ) (pt : IsPointWithWeightVariable K x.ι)
include sub pt

theorem zero (ho : P.o = true) (hn : n ≠ 0) {s : ℕ} (E : s + k = -P.k) (eig : Eig F P ρ 𝒯.S Z (P.hk ρ (dg _ n ϖ)) 1 (algebraMap A _ (q ^ s * z)))
    (big : ∀ σ ∈ cmType K P.s, P.big ≤ m σ) (neg : ∀ σ ∈ cmType K !P.s, m σ + P.twistedWeights 0 ≤ 0) : thetaU 𝒯.S x.ι P ρ Z χ = 0 := by
  obtain ⟨w, rfl⟩ := Blk.recip_surjective ϖ
  refine Eig.zero (m := (m · + -P.k)) sub pt ho (by omega) un one_ne_zero eig (fun σ h => ?_) (fun σ h => by simpa [Par.twistedWeights, ho, hw_last_eq_zero] using neg σ h)
    (by simpa only [neg_add_cancel_right] using hit.lifts un) ?_
  · have := big σ h; rw [Par.big] at this; push_cast at this ⊢; linarith [le_abs_self P.k]
  · have := hit.eq un (pow_one _).symm s 0 P.k (-P.k) (by simpa)
    rwa [add_neg_cancel, zpow_zero, one_mul, pow_one] at this

theorem zero' (ho : P.o = false) (h0 : algebraMap (NormalClosureIntegers K)[X] B .X = 0) (hw : recip w = ϖ) {s c : ℕ} (E : s + k = c + ((∑ i, P.𝒱.hw i : ℕ) - P.k)) {b : Aˣ}
    (eig : Eig F P ρ 𝒯.S Z (P.hk ρ (dg _ 1 ϖ)) (q ^ c) (algebraMap A _ (q ^ s * b)))
    (ctr : Eig F P ρ 𝒯.S Z (P.ctr ρ ϖ) 1 (algebraMap A _ (cyc A w ^ ((∑ i, P.𝒱.hw i : ℕ) - (n + 1 : ℕ) * P.k) * (b⁻¹ * z) : Aˣ)))
    (sing : Sing P ρ (m · + ((∑ i, P.𝒱.hw i : ℕ) - P.k))) : thetaU 𝒯.S x.ι P ρ Z χ = 0 := by
  subst hw
  refine Eig.zero_companion sub pt ho h0 un (pow_ne_zero _ (q_ne un)) eig ctr sing (by simpa only [add_assoc, sub_add_cancel, add_sub_cancel_right] using hit.lifts un)
    (.trans ?_ (hit.eq un (pow_one _).symm s c _ _ (by simpa using E)))
  rw [← map_mul (algebraMap A _), mul_assoc, ← Units.val_mul, mul_left_comm b, mul_inv_cancel_left, pow_one,
    show P.k * (1 - (n + 1 : ℕ)) + ((∑ i, P.𝒱.hw i : ℕ) - P.k) = (∑ i, P.𝒱.hw i : ℕ) - (n + 1 : ℕ) * P.k by ring]; rfl

theorem zero_one (hn : n = 0) (h0 : algebraMap (NormalClosureIntegers K)[X] B .X = 0) (hw : recip w = ϖ) (E : k = -P.k) (eig : Eig F P ρ 𝒯.S Z (P.hk ρ (dg _ 1 ϖ)) 1 (algebraMap A _ 1))
    (ctr : Eig F P ρ 𝒯.S Z (P.ctr ρ ϖ) 1 (algebraMap A _ (cyc A w ^ (-P.k) * z : Aˣ)))
    (sing : Sing P ρ (m · + ((∑ i, P.𝒱.hw i : ℕ) - P.k))) : thetaU 𝒯.S x.ι P ρ Z χ = 0 := by
  subst hn
  have z0 : ∑ i, P.𝒱.hw i = 0 := (Fin.sum_univ_one _).trans (hw_last_eq_zero P.𝒱)
  have ex {g h : GL (Fin (0 + 1)) K} (e : g 0 0 = h 0 0) : g = h := Units.ext (Matrix.ext fun i j => by rwa [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j])
  have mem (o) (g : GL (Fin (0 + 1)) K) : idOrInverseTranspose o g ∈ iwahoriSubgroup₈ K _ ↔ g ∈ iwahoriSubgroup₈ K _ := by
    cases o; exacts [by rw [show idOrInverseTranspose false g = g⁻¹ from ex rfl, inv_mem_iff], .rfl]
  have one {g} (m : g ∈ iwahoriSubgroup₈ K _) : ρ g = 1 := by
    have d : g.det.val = g 0 0 := Matrix.det_fin_one g.val
    rw [show g = dg _ 0 g.det from ex d.symm, rho_centre sub (d ▸ (norm_diag m 0).le) (.inr h0), z0, pow_zero, map_one, map_one]
  have hk (P : Par (0 + 1)) : P.hk ρ 1 = fun g => if g ∈ iwahoriSubgroup₈ K _ then integersToAlgebraHom K B (cycPow P.k g.val.det) else 0 := funext fun g =>
    if_ctx_congr (.trans ⟨fun ⟨a, ha, b, hb, e⟩ => e ▸ mul_mem (mul_mem ha (one_mem _)) hb, fun h => ⟨_, h, 1, one_mem _, by rw [mul_one, mul_one]⟩⟩ (mem P.o g))
      (fun h => by rw [one ((mem _ _).2 h), mul_one]) fun _ => rfl
  have J (P : Par (0 + 1)) : P.J K = iwahoriSubgroup₈ K _ := Subgroup.ext (mem _)
  have d1 : dg (0 + 1) 1 ϖ = 1 := ex rfl
  have := hit.zero' (F := F) (Z := Z) (P := { P with o := false }) (ρ := ρ) (s := 0) (c := 0) (b := 1) un ⟨sub.1, sub.2, sub.3, sub.4, sub.5⟩ pt rfl h0 hw
    (by simp only [z0, E]; simp) ?_ ?_ sing
  · simpa only [thetaU, hk] using this
  · intro t h
    simpa only [d1, hk, J, pow_zero, Units.val_one, mul_one] using eig t ⟨by simpa only [hk, J] using h.1, h.2⟩
  · unfold Par.ctr at ctr ⊢
    intro t h
    simpa only [hk, J, z0, inv_one, one_mul, Nat.cast_zero, Nat.zero_add, Nat.cast_one, zero_sub] using ctr t ⟨by simpa only [hk, J] using h.1, h.2⟩

end ArtinAllFields.EF.An.Find.Hits
