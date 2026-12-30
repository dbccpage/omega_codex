import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.HenselLiftStatement
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.HeckePolynomialPowers
set_option autoImplicit false
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.PowerSeriesLifting
open ArtinGalois.Fam
open DworkFamily.St (Fld Ql)

def orderGeIdeal (σ k : Type) [Field k] (n : ℕ) : Ideal (MvPowerSeries σ k) where
  carrier := {f | (n : ℕ∞) ≤ f.order}
  add_mem' := fun hf hg => le_trans (le_min hf hg) MvPowerSeries.min_order_le_add
  zero_mem' := by simp
  smul_mem' := fun c f hf => by
    simpa using le_trans (le_trans hf le_add_self) (MvPowerSeries.le_order_mul (f := c) (g := f))

variable {σ k : Type} [Field k]

theorem mem_orderGeIdeal {n : ℕ} {f : MvPowerSeries σ k} :
    f ∈ orderGeIdeal σ k n ↔ ∀ e : σ →₀ ℕ, Finsupp.degree e < n → MvPowerSeries.coeff e f = 0 :=
  ⟨fun h e he => MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast he) h),
    fun h => MvPowerSeries.nat_le_order h⟩

theorem mem_orderGeIdeal_one {f : MvPowerSeries σ k} : f ∈ orderGeIdeal σ k 1 ↔ MvPowerSeries.constantCoeff f = 0 := by
  show ((1 : ℕ) : ℕ∞) ≤ f.order ↔ _
  rw [Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]

theorem orderGeIdeal_antitone {m n : ℕ} (h : m ≤ n) : orderGeIdeal σ k n ≤ orderGeIdeal σ k m := fun f hf => by
  show (m : ℕ∞) ≤ f.order
  exact le_trans (by exact_mod_cast h) hf

theorem orderGeIdeal_succ_sq_le (n : ℕ) : orderGeIdeal σ k (n + 1) ^ 2 ≤ orderGeIdeal σ k (n + 2) := by
  rw [pow_two, Ideal.mul_le]
  intro f hf g hg
  show ((n + 2 : ℕ) : ℕ∞) ≤ (f * g).order
  exact le_trans (le_trans (by exact_mod_cast (by omega : n + 2 ≤ (n + 1) + (n + 1))) (add_le_add hf hg))
    MvPowerSeries.le_order_mul

theorem lift {R T : Type} [CommRing R] [CommRing T] [Algebra R T] (x : T →+* k)
    (s0 : R →+* MvPowerSeries σ k) (h : ∀ r, MvPowerSeries.constantCoeff (s0 r) = x (algebraMap R T r))
    [(RingHom.ker x).IsPrime] (he : Algebra.IsEtaleAt R (RingHom.ker x)) :
    ∃ g : T →+* MvPowerSeries σ k,
      g.comp (algebraMap R T) = s0 ∧ ∀ t, MvPowerSeries.constantCoeff (g t) = x t := by
  let : Algebra R (MvPowerSeries σ k) := s0.toAlgebra
  let A := Localization.AtPrime (RingHom.ker x)
  have : Algebra.FormallyEtale R A := he
  let P := MvPowerSeries σ k
  let x0 : T →ₐ[R] P ⧸ orderGeIdeal σ k 1 :=
    { ((Ideal.Quotient.mk (orderGeIdeal σ k 1)).comp MvPowerSeries.C).comp x with
      commutes' := fun r => by
        change Ideal.Quotient.mk (orderGeIdeal σ k 1) (MvPowerSeries.C (x (algebraMap R T r))) =
          Ideal.Quotient.mk (orderGeIdeal σ k 1) (s0 r)
        rw [Ideal.Quotient.eq, mem_orderGeIdeal_one, map_sub, MvPowerSeries.constantCoeff_C, h, sub_self] }
  let y0 : A →ₐ[R] P ⧸ orderGeIdeal σ k 1 :=
    IsLocalization.liftAlgHom (M := (RingHom.ker x).primeCompl) (f := x0) (fun t => by
      change IsUnit (((Ideal.Quotient.mk (orderGeIdeal σ k 1)).comp MvPowerSeries.C) (x t.1))
      exact (isUnit_iff_ne_zero.2 t.2).map _)
  let π : ∀ n, (P ⧸ orderGeIdeal σ k (n + 2) →ₐ[R] P ⧸ orderGeIdeal σ k (n + 1)) := fun n =>
    Ideal.Quotient.factorₐ R (orderGeIdeal_antitone (n + 1).le_succ)
  have hs : ∀ n, Function.Surjective (π n) := fun n =>
    Ideal.Quotient.factor_surjective (orderGeIdeal_antitone (n + 1).le_succ)
  have hk : ∀ n, IsNilpotent (RingHom.ker (π n : P ⧸ orderGeIdeal σ k (n + 2) →+* P ⧸ orderGeIdeal σ k (n + 1))) := fun n => by
    refine ⟨2, ?_⟩
    have h1 : RingHom.ker (π n : P ⧸ orderGeIdeal σ k (n + 2) →+* P ⧸ orderGeIdeal σ k (n + 1))
        = (orderGeIdeal σ k (n + 1)).map (Ideal.Quotient.mk (orderGeIdeal σ k (n + 2))) :=
      Ideal.Quotient.factor_ker (orderGeIdeal_antitone (n + 1).le_succ)
    rw [h1, ← Ideal.map_pow]
    rw [Ideal.zero_eq_bot, eq_bot_iff, ← Ideal.map_quotient_self (orderGeIdeal σ k (n + 2))]
    exact Ideal.map_mono (orderGeIdeal_succ_sq_le n)
  let f : ∀ n, A →ₐ[R] P ⧸ orderGeIdeal σ k (n + 1) := fun n =>
    Nat.rec (motive := fun n => A →ₐ[R] P ⧸ orderGeIdeal σ k (n + 1)) y0
      (fun n fn => Algebra.FormallySmooth.liftOfSurjective fn (π n) (hs n) (hk n)) n
  have hf : ∀ n a, π n (f (n + 1) a) = f n a := fun n a =>
    Algebra.FormallySmooth.liftOfSurjective_apply (f n) (π n) (hs n) (hk n) a
  choose F hF using fun n a => Ideal.Quotient.mk_surjective (f n a)
  let G : A → P := fun a e => MvPowerSeries.coeff e (F (Finsupp.degree e) a)
  have hst : ∀ m n, m ≤ n → ∀ a, F n a - F m a ∈ orderGeIdeal σ k (m + 1) := by
    intro m n hmn a
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have h1 : F (n + 1) a - F n a ∈ orderGeIdeal σ k (n + 1) := by
        rw [← Ideal.Quotient.eq, hF n a, ← hf n a, ← hF (n + 1) a]
        exact (Ideal.Quotient.factor_mk (orderGeIdeal_antitone (n + 1).le_succ) _).symm
      have h2 := add_mem (orderGeIdeal_antitone (Nat.add_le_add_right hn 1) h1) ih
      rwa [sub_add_sub_cancel] at h2
  have hG : ∀ n a, Ideal.Quotient.mk (orderGeIdeal σ k (n + 1)) (G a) = f n a := fun n a => by
    rw [← hF n a, Ideal.Quotient.eq, mem_orderGeIdeal]
    intro e he
    have h1 := mem_orderGeIdeal.1 (hst (Finsupp.degree e) n (by omega) a) e (Nat.lt_succ_self _)
    rw [map_sub] at h1 ⊢
    change MvPowerSeries.coeff e (F (Finsupp.degree e) a) - _ = 0
    rw [sub_eq_zero] at h1 ⊢
    exact h1.symm
  have ext' : ∀ u v : P, (∀ n, Ideal.Quotient.mk (orderGeIdeal σ k (n + 1)) u = Ideal.Quotient.mk _ v) → u = v := by
    intro u v huv
    refine MvPowerSeries.ext fun e => sub_eq_zero.1 ?_
    rw [← map_sub]
    exact mem_orderGeIdeal.1 (Ideal.Quotient.eq.1 (huv (Finsupp.degree e))) e (Nat.lt_succ_self _)
  let g : A →+* P :=
    { toFun := G
      map_one' := ext' _ _ fun n => by rw [hG, map_one, map_one]
      map_mul' := fun a b => ext' _ _ fun n => by rw [hG, map_mul, map_mul, hG, hG]
      map_zero' := ext' _ _ fun n => by rw [hG, map_zero, map_zero]
      map_add' := fun a b => ext' _ _ fun n => by rw [hG, map_add, map_add, hG, hG] }
  refine ⟨g.comp (algebraMap T A), ?_, fun t => ?_⟩
  · refine RingHom.ext fun r => ext' _ _ fun n => ?_
    change Ideal.Quotient.mk _ (G (algebraMap T A (algebraMap R T r))) = _
    rw [hG, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    rfl
  · have h1 : Ideal.Quotient.mk (orderGeIdeal σ k 1) (G (algebraMap T A t)) =
        Ideal.Quotient.mk (orderGeIdeal σ k 1) (MvPowerSeries.C (x t)) :=
      (hG 0 _).trans (IsLocalization.lift_eq _ _)
    rw [Ideal.Quotient.eq, mem_orderGeIdeal_one, map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at h1
    exact h1

theorem sat (B : Base) (R : Subring (Ql B.p)) (a : Multiset ℂ) (f : ℕ)
    (h : ∀ i, (hp B a).coeff i ∈ R) (i : ℕ) : (hp B (a.map (· ^ f))).coeff i ∈ R := by
  induction a using Quotient.inductionOn with
  | h l =>
    let α : Fin l.length → Ql B.p := fun j => B.iC.symm (l.get j)
    have e1 : ∀ u : ℂ → ℂ, hp B ((↑l : Multiset ℂ).map u) = ∏ j, (1 - C (B.iC.symm (u (l.get j))) * X) := by
      intro u
      simp only [hp, Multiset.map_coe, Multiset.prod_coe, List.map_map]
      rw [← List.prod_ofFn]
      congr 1
      conv_lhs => rw [← List.ofFn_get l, List.map_ofFn]
      rfl
    have e0 : hp B (↑l : Multiset ℂ) = ∏ j, (1 - C (α j) * X) := by
      simpa [α] using e1 id
    obtain ⟨P, hP⟩ : ∃ P : R[X], P.map R.subtype = hp B (↑l : Multiset ℂ) := by
      refine Polynomial.mem_lifts _ |>.1 ?_
      rw [Polynomial.lifts_iff_coeff_lifts]
      exact fun n => ⟨⟨_, h n⟩, rfl⟩
    have e2 := ArtinGaloisProofs.F9o_uniq.map_rootPowerCoeff R.subtype l.length f P i
    rw [hP, e0, ArtinGaloisProofs.F9o_uniq.rootPowerCoeff_prod] at e2
    change (hp B ((↑l : Multiset ℂ).map (· ^ f))).coeff i ∈ R
    rw [e1, show (∏ j, (1 - C (B.iC.symm (l.get j ^ f)) * X)) = ∏ j, (1 - C (α j ^ f) * X) by simp [α], ← e2]
    exact SetLike.coe_mem _

end ArtinGaloisProofs.PowerSeriesLifting

theorem ArtinGalois.Fam.SubfieldDescentStep.germLift_holds : ArtinGalois.Fam.SubfieldDescentStep.GermLift := by
  unfold ArtinGalois.Fam.SubfieldDescentStep.GermLift
  intro R T k _ _ _ _ σ x s0 h _ he
  exact ArtinGaloisProofs.PowerSeriesLifting.lift x s0 h he

theorem ArtinGalois.Fam.SubfieldDescentStep.satPow_holds : ArtinGalois.Fam.SubfieldDescentStep.SatPow := by
  unfold ArtinGalois.Fam.SubfieldDescentStep.SatPow
  exact fun B R a f h i => ArtinGaloisProofs.PowerSeriesLifting.sat B R a f h i
