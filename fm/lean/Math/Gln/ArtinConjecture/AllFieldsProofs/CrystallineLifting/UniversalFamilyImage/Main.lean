import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.UniversalFamilyImage.FiniteGeneration
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.LargeCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.Disc
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocalPQuotientGenerators
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal Filter Topology IsLocalRing MvPowerSeries

theorem finite_quot (R : Type) [CommRing R] [CA.IsCNL R] [Finite (ResidueField R)] (n : ℕ) :
    Finite (R ⧸ maximalIdeal R ^ n) := by
  have : Finite (R ⧸ maximalIdeal R) := inferInstanceAs (Finite (ResidueField R))
  exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) n

theorem exists_lim (R : Type) [CommRing R] [CA.IsCNL R] [Finite (ResidueField R)] (a : ℕ → R) :
    ∃ L, ∀ n m, ∃ i ≥ m, L - a i ∈ maximalIdeal R ^ n := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have h : ∀ n, ∃ b, ∀ᶠ i in (U : Filter ℕ), b - a i ∈ maximalIdeal R ^ n := fun n => by
    have := finite_quot R n
    obtain ⟨c, hc⟩ := (U.map fun i => Ideal.Quotient.mk (maximalIdeal R ^ n) (a i)).eq_pure_of_finite
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : {Ideal.Quotient.mk (maximalIdeal R ^ n) b} ∈ U.map fun i =>
        Ideal.Quotient.mk (maximalIdeal R ^ n) (a i) := by rw [hc]; simp
    exact ⟨b, Filter.mem_of_superset (Ultrafilter.mem_map.1 h1) fun i hi => Ideal.Quotient.eq.1 (Eq.symm hi)⟩
  choose b hb using h
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal R) inferInstance (f := b) fun {m n} hmn => by
    obtain ⟨i, h1, h2⟩ := ((hb m).and (hb n)).exists
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    simpa using sub_mem h1 (Ideal.pow_le_pow_right hmn h2)
  refine ⟨L, fun n m => ?_⟩
  obtain ⟨i, h1, h2⟩ := ((hb n).and (Ultrafilter.of_le _ (eventually_ge_atTop m))).exists
  have h3 := hL n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h3
  exact ⟨i, h2, by convert sub_mem h1 h3 using 1; ring⟩

theorem haus {R : Type} [CommRing R] [CA.IsCNL R] {x : R} (h : ∀ n, x ∈ maximalIdeal R ^ n) : x = 0 :=
  IsHausdorff.haus (I := maximalIdeal R) inferInstance _ fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]; exact h n

theorem map_pow_mem {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (f : R →+* S)
    [IsLocalHom f] {n : ℕ} {x : R} (h : x ∈ maximalIdeal R ^ n) : f x ∈ maximalIdeal S ^ n :=
  (Ideal.map_le_iff_le_comap.1 ((Ideal.map_pow _ _ n).trans_le (Ideal.pow_right_mono (map_maximalIdeal_le _) n))) h

theorem chevalley_lemma_of_injective {R S : Type} [CommRing R] [CommRing S] [CA.IsCNL R] [CA.IsCNL S] [Finite (ResidueField R)]
    (f : R →+* S) [IsLocalHom f] (inj : Function.Injective f) (N : ℕ) :
    ∃ n, ∀ x, f x ∈ maximalIdeal S ^ n → x ∈ maximalIdeal R ^ N := by
  by_contra! hc
  choose x h1 h2 using hc
  obtain ⟨L, hL⟩ := exists_lim R x
  have h0 : L = 0 := inj <| (haus fun n => by
    obtain ⟨i, hi, e⟩ := hL n n
    have := add_mem (map_pow_mem f e) (Ideal.pow_le_pow_right hi (h1 i))
    simpa using this).trans (map_zero f).symm
  obtain ⟨i, -, e⟩ := hL N 0
  exact h2 i (by simpa [h0] using e)

theorem isPGroup_units {m p : ℕ} [Fact p.Prime] {B : Type} [CommRing B] {J : Ideal B} {k : ℕ} (hJ : J ^ k = ⊥)
    (hpJ : (p : B) ∈ J) (U : Subgroup (Matrix (Fin m) (Fin m) B)ˣ)
    (hU : ∀ g ∈ U, ∀ i j, (g.1 - 1) i j ∈ J) : IsPGroup p U := by
  rintro ⟨g, hg⟩
  let a := g.1 - 1
  have hpow : ∀ n i j, (a ^ n) i j ∈ J ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro i j; rw [pow_succ, pow_succ, Matrix.mul_apply]; exact sum_mem fun l _ => Ideal.mul_mem_mul (ih i l) (hU g hg l j)
  have ha : a ^ (p ^ k) = 0 := Matrix.ext fun i j => by
    have h := Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le (hpow (p ^ k) i j)
    rw [hJ, Ideal.mem_bot] at h
    simpa using h
  obtain ⟨r, hr⟩ := (Commute.one_left a).exists_add_pow_prime_pow_eq (Fact.out : p.Prime) k
  have e : g.1 ^ (p ^ k) = 1 + (p : Matrix (Fin m) (Fin m) B) * (a * r) := by
    rw [show g.1 = 1 + a from (add_sub_cancel _ _).symm, hr, one_pow, ha, add_zero, mul_one, mul_assoc]
  have step : ∀ j, ∃ b, g.1 ^ (p ^ (k + j)) = 1 + (p : Matrix (Fin m) (Fin m) B) ^ (j + 1) * b := fun j => by
    induction j with
    | zero => exact ⟨_, by simpa using e⟩
    | succ j ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨r, hr⟩ := (Commute.one_left ((p : Matrix (Fin m) (Fin m) B) ^ (j + 1) * b)).exists_add_pow_prime_eq (Fact.out : p.Prime)
      have hle : j + 1 + 1 ≤ (j + 1) * p := by nlinarith [(Fact.out : p.Prime).two_le]
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      rw [← add_assoc, pow_succ p, pow_mul, hb, hr, one_pow, mul_one, ((Nat.cast_commute p b).pow_left _).mul_pow,
        ← pow_mul, ht, pow_add _ (j + 1 + 1) t]
      exact ⟨(p : Matrix (Fin m) (Fin m) B) ^ t * b ^ p + b * r, by
        rw [mul_add, pow_succ' _ (j + 1)]; simp only [mul_assoc, add_assoc]⟩
  obtain ⟨b, hb⟩ := step k
  refine ⟨k + k, Subtype.ext (Units.ext ?_)⟩
  have hp0 : (p : B) ^ (k + 1) = 0 := by
    have h := Ideal.pow_le_pow_right (Nat.le_succ k) (Ideal.pow_mem_pow hpJ (k + 1))
    rwa [hJ, Ideal.mem_bot] at h
  have hp1 : (p : Matrix (Fin m) (Fin m) B) ^ (k + 1) = 0 := by
    rw [← map_natCast (Matrix.scalar (Fin m)), ← map_pow, hp0, map_zero]
  simpa [hp1] using hb

variable {p : ℕ} [Fact p.Prime]

theorem exists_poly {σ R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] [Finite σ] (h : MvPowerSeries σ R) (k : ℕ) :
    ∃ q ∈ Algebra.adjoin R (Set.range fun i => (X i : MvPowerSeries σ R)), h - q ∈ maximalIdeal _ ^ k := by
  induction k generalizing h with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | succ k ih =>
    have hr : h - C (constantCoeff h) ∈ Ideal.span (Set.range fun i : σ => (X i : MvPowerSeries σ R)) := by
      change _ ∈ Ultrapatching.VariablesIdeal₅ σ R
      rw [← Ultrapatching.ker_constantCoeff, RingHom.mem_ker]
      simp
    have main : ∀ g ∈ Ideal.span (Set.range fun i : σ => (X i : MvPowerSeries σ R)),
        ∃ q ∈ Algebra.adjoin R (Set.range fun i => (X i : MvPowerSeries σ R)), g - q ∈ maximalIdeal _ ^ (k + 1) := fun g hg => by
      induction hg using Submodule.span_induction with
      | mem g hg => exact ⟨g, Algebra.subset_adjoin hg, by simp⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨x, hx, ex⟩ := ha
        obtain ⟨y, hy, ey⟩ := hb
        exact ⟨x + y, add_mem hx hy, by convert add_mem ex ey using 1; ring⟩
      | smul c g hg' hg =>
        obtain ⟨x, hx, ex⟩ := hg
        obtain ⟨y, hy, ey⟩ := ih c
        refine ⟨y * x, mul_mem hy hx, ?_⟩
        have hgm : g ∈ maximalIdeal (MvPowerSeries σ R) := (Ideal.span_le.2 (by
          rintro _ ⟨i, rfl⟩ hu; simpa using hu.map constantCoeff)) hg'
        convert add_mem ((maximalIdeal _ ^ (k + 1)).mul_mem_left y ex)
          (show (c - y) * g ∈ maximalIdeal _ ^ (k + 1) from pow_succ (maximalIdeal (MvPowerSeries σ R)) k ▸ Ideal.mul_mem_mul ey hgm) using 1
        rw [smul_eq_mul]; ring
    obtain ⟨q, hq, e⟩ := main _ hr
    exact ⟨q + algebraMap R _ (constantCoeff h), add_mem hq (Subalgebra.algebraMap_mem _ _), by
      convert e using 1; rw [← c_eq_algebraMap]; ring⟩

theorem sub {E : PField p} (A : Dom E) (G : Set A) (hfin : G.Finite) (hG : ∀ d ∈ G, d ∈ maximalIdeal A) :
    ∃ (Z : Dom E) (i : Z →+* A), Function.Injective i ∧
      (∀ a : IntegerSubring₂ E, i (algebraMap (IntegerSubring₂ E) Z a) = algebraMap (IntegerSubring₂ E) A a) ∧ IsLocalHom i ∧ G ⊆ Set.range i ∧
      ∀ (a : Z) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) {c : Z | i c ∈ G}, a - q ∈ maximalIdeal Z ^ k := by
  have := A.fd
  have := hfin.to_subtype
  obtain ⟨F, hF⟩ := CA.exists_eval (R := IntegerSubring₂ E) (maximalIdeal A) (fun d : G => d.1) fun d => hG _ d.2
  have cnl : CA.IsCNL (MvPowerSeries G (IntegerSubring₂ E)) := { isAdicComplete := CA.isAdicComplete_mvPowerSeries _ }
  have : IsLocalHom (constantCoeff (σ := G) (R := IntegerSubring₂ E)) := ⟨fun _ => MvPowerSeries.isUnit_iff_constantCoeff.2⟩
  have := Finite.of_injective _ (ResidueField.map (constantCoeff (σ := G) (R := IntegerSubring₂ E))).injective
  have loc : IsLocalHom F.toRingHom := ⟨fun h hu => MvPowerSeries.isUnit_iff_constantCoeff.2 (by
    by_contra hn
    have hr : h - C (constantCoeff h) ∈ Ideal.span (Set.range fun i : G => (X i : MvPowerSeries G (IntegerSubring₂ E))) := by
      change _ ∈ Ultrapatching.VariablesIdeal₅ G (IntegerSubring₂ E)
      rw [← Ultrapatching.ker_constantCoeff, RingHom.mem_ker]
      simp
    have h1 : F (h - C (constantCoeff h)) ∈ maximalIdeal A :=
      (Ideal.span_le (I := (maximalIdeal A).comap F)).2 (by rintro _ ⟨i, rfl⟩; simpa [hF] using hG _ i.2) hr
    rw [map_sub, show F (C (constantCoeff h)) = algebraMap (IntegerSubring₂ E) A (constantCoeff h) from F.commutes _] at h1
    exact (by simpa using add_mem h1 (show algebraMap (IntegerSubring₂ E) A (constantCoeff h) ∈ maximalIdeal A from
      fun hu' => hn (isUnit_of_map_unit _ _ hu')) : F h ∈ maximalIdeal A) hu)⟩
  let Q := RingHom.ker F.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  let i : (MvPowerSeries G (IntegerSubring₂ E) ⧸ Q) →+* A := RingHom.kerLift F.toRingHom
  have surj := Ideal.Quotient.mk_surjective (I := Q)
  have := CA.isCNL_of_surjective_of_nontrivial _ surj
  have : CharZero (MvPowerSeries G (IntegerSubring₂ E) ⧸ Q) := charZero_of_inj_zero fun n hn =>
    Nat.cast_eq_zero.1 (show (n : A) = 0 by simpa using congrArg i hn)
  have : IsLocalHom (Ideal.Quotient.mk Q) := IsLocalHom.of_surjective _ surj
  have := DomainFamilyAlgebra.finite_res (Ideal.Quotient.mk Q) (.of_surjective _ surj)
  have hiC : ∀ a, i (algebraMap (IntegerSubring₂ E) (MvPowerSeries G (IntegerSubring₂ E) ⧸ Q) a) = algebraMap (IntegerSubring₂ E) A a := fun a => F.commutes a
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (MvPowerSeries G (IntegerSubring₂ E) ⧸ Q)) := ⟨fun a ha =>
    isUnit_of_map_unit (algebraMap (IntegerSubring₂ E) A) a (hiC a ▸ ha.map i)⟩
  have iloc : IsLocalHom i := ⟨fun x hx => by
    obtain ⟨h, rfl⟩ := surj x
    exact (isUnit_of_map_unit F.toRingHom h hx).map _⟩
  refine ⟨⟨MvPowerSeries G (IntegerSubring₂ E) ⧸ Q⟩, i, RingHom.kerLift_injective _, hiC, iloc,
    fun d hd => ⟨Ideal.Quotient.mk Q (X ⟨d, hd⟩), hF ⟨d, hd⟩⟩, fun a k => ?_⟩
  obtain ⟨h, rfl⟩ := surj a
  obtain ⟨q, hq, e⟩ := exists_poly h k
  refine ⟨Ideal.Quotient.mk Q q, ?_, ?_⟩
  · have h1 : Ideal.Quotient.mkₐ (IntegerSubring₂ E) Q q ∈ (Algebra.adjoin (IntegerSubring₂ E) (Set.range fun d : G => (X d : MvPowerSeries G (IntegerSubring₂ E)))).map (Ideal.Quotient.mkₐ (IntegerSubring₂ E) Q) :=
      Subalgebra.mem_map.2 ⟨q, hq, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    refine Algebra.adjoin_mono ?_ h1
    rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩
    exact (show F (X d) ∈ G by rw [hF]; exact d.2)
  · rw [← map_sub]
    exact map_pow_mem (Ideal.Quotient.mk Q) e

end ArtinAllFieldsProofs.LocalPQuotientGenerators
