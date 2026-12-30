import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.PrimeDimension
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.Nagata
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.CommutativeAlgebra.AdicCompleteness
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical Matrix

theorem exists_domain_prime_ringHom (p : ℕ) [Fact p.Prime] {A V : Type} [CommRing A] [IsCNL A] [CharP (ResidueField A) p]
    [PerfectField (ResidueField A)] [CommRing V] [IsDomain V] [IsLocalRing V] [IsIntegrallyClosed V]
    (q J : Ideal A) [q.IsPrime] [J.IsPrime] (g : Finset A) (d : ℕ)
    (hIq : Ideal.span (g : Set A) ≤ q) (hq : (g.card + 1 : ℕ∞) ≤ q.height)
    (hdq : ringKrullDim (A ⧸ q) = d) (hdI : ringKrullDim (A ⧸ Ideal.span (g : Set A)) ≤ d + 1)
    (m0 : Finset A) (hm0 : m0.card ≤ d) (hm0J : (m0 : Set A) ⊆ J)
    (hJrad : J ≤ (Ideal.span (g : Set A) ⊔ Ideal.span (m0 : Set A)).radical)
    (hJ1 : ∀ Q : Ideal A, Q.IsPrime → J ≤ Q → Q = J ∨ Q = maximalIdeal A) (hqJ : ¬ q ≤ J)
    (ψ : A →+* V) (hψ : Function.Surjective ψ) (hψk : RingHom.ker ψ = J) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra A R) (𝔮 : Ideal R) (_ : 𝔮.IsPrime) (σ : R →+* V),
      IsCNL R ∧ Ideal.span (g : Set A) ≤ RingHom.ker (algebraMap A R) ∧ RingHom.ker (algebraMap A R) ≤ q ∧
      𝔮.comap (algebraMap A R) = q ∧ IsDiscreteValuationRing (Localization.AtPrime 𝔮) ∧
      IsLocalHom σ ∧ Function.Surjective σ ∧ σ.comp (algebraMap A R) = ψ ∧ IsLocalHom (algebraMap A R) := by
  obtain ⟨P, hP, hIP, hPq, hPJ, hbetw⟩ := exists_prime_covBy_span_le q J g d hIq hq hdq hdI m0 hm0 hm0J hJrad hJ1
  have hmk := Ideal.Quotient.mk_surjective (I := P)
  have : IsDomain (A ⧸ P) := Ideal.Quotient.isDomain P
  have : IsCNL (A ⧸ P) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk P) hmk
  have hloc : IsLocalHom (Ideal.Quotient.mk P) := IsLocalHom.of_surjective _ hmk
  have hres : Function.Surjective (ResidueField.map (Ideal.Quotient.mk P)) := by
    intro y
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, rfl⟩ := hmk b
    exact ⟨residue A a, ResidueField.map_residue _ _⟩
  have : CharP (ResidueField (A ⧸ P)) p :=
    charP_of_injective_ringHom (ResidueField.map (Ideal.Quotient.mk P)).injective p
  have : PerfectField (ResidueField (A ⧸ P)) := by
    have hf : Function.Surjective (frobenius (ResidueField (A ⧸ P)) p) := by
      intro y
      obtain ⟨c, rfl⟩ := hres y
      obtain ⟨x, rfl⟩ := surjective_frobenius (ResidueField A) p c
      exact ⟨ResidueField.map (Ideal.Quotient.mk P) x, by simp [frobenius_def]⟩
    have : PerfectRing (ResidueField (A ⧸ P)) p := PerfectRing.ofSurjective _ p hf
    exact PerfectRing.toPerfectField _ p
  have hqP : P ≤ q := hPq.le
  have hqB : (q.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective hmk (by rw [Ideal.mk_ker]; exact hqP)
  have hJB : (J.map (Ideal.Quotient.mk P)).IsPrime :=
    Ideal.map_isPrime_of_surjective hmk (by rw [Ideal.mk_ker]; exact hPJ)
  have hcq : (q.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = q := by
    rw [Ideal.comap_map_of_surjective' _ hmk, Ideal.mk_ker, sup_eq_left.2 hqP]
  have hcJ : (J.map (Ideal.Quotient.mk P)).comap (Ideal.Quotient.mk P) = J := by
    rw [Ideal.comap_map_of_surjective' _ hmk, Ideal.mk_ker, sup_eq_left.2 hPJ]
  have hq0 : q.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    intro h
    have h1 := hcq
    rw [h, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
    exact hPq.ne h1
  have hq1 : ∀ Q : Ideal (A ⧸ P), Q.IsPrime → Q ≤ q.map (Ideal.Quotient.mk P) →
      Q = ⊥ ∨ Q = q.map (Ideal.Quotient.mk P) := by
    intro Q hQ hQq
    have hQ' : (Q.comap (Ideal.Quotient.mk P)).IsPrime := Ideal.comap_isPrime _ _
    have h1 : P ≤ Q.comap (Ideal.Quotient.mk P) := fun x hx => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact Q.zero_mem
    have h2 : Q.comap (Ideal.Quotient.mk P) ≤ q := hcq ▸ Ideal.comap_mono hQq
    rcases hbetw _ hQ' h1 h2 with h | h
    · left
      rw [← Ideal.map_comap_of_surjective _ hmk Q, h, Ideal.map_quotient_self]
    · right
      rw [← Ideal.map_comap_of_surjective _ hmk Q, h]
  have hqJB : ¬ q.map (Ideal.Quotient.mk P) ≤ J.map (Ideal.Quotient.mk P) := by
    intro h
    exact hqJ (hcq ▸ hcJ ▸ Ideal.comap_mono h)
  have hPψ : P ≤ RingHom.ker ψ := hψk ▸ hPJ
  set ψB : A ⧸ P →+* V := Ideal.Quotient.lift P ψ (fun a ha => (RingHom.mem_ker).1 (hPψ ha)) with hψB
  have hψBs : Function.Surjective ψB := Ideal.Quotient.lift_surjective_of_surjective _ _ hψ
  have hψBk : RingHom.ker ψB = J.map (Ideal.Quotient.mk P) := by
    ext x
    obtain ⟨a, rfl⟩ := hmk x
    rw [RingHom.mem_ker, hψB, Ideal.Quotient.lift_mk, ← RingHom.mem_ker, hψk, ← Ideal.mem_comap, hcJ]
  obtain ⟨R, _, _, _, 𝔮, _, σ, hR, hinj, h𝔮, hdvr, hσl, hσs, hσψ, hlocR⟩ :=
    exists_domain_surjective_isLocalHom_extension p (q.map (Ideal.Quotient.mk P)) (J.map (Ideal.Quotient.mk P)) hq0 hq1 hqJB ψB hψBs hψBk
  letI : Algebra A R := ((algebraMap (A ⧸ P) R).comp (Ideal.Quotient.mk P)).toAlgebra
  have halg : algebraMap A R = (algebraMap (A ⧸ P) R).comp (Ideal.Quotient.mk P) := rfl
  have hker : RingHom.ker (algebraMap A R) = P := by
    rw [halg, ← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).1 hinj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  refine ⟨R, inferInstance, inferInstance, inferInstance, 𝔮, inferInstance, σ, hR, hker ▸ hIP, hker ▸ hqP, ?_, hdvr, hσl,
    hσs, ?_, ?_⟩
  · rw [halg, ← Ideal.comap_comap, h𝔮, hcq]
  · rw [halg, ← RingHom.comp_assoc, hσψ, hψB, Ideal.Quotient.lift_comp_mk]
  · rw [halg]
    have : IsLocalHom (algebraMap (A ⧸ P) R) := hlocR
    infer_instance

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

def inertiaFrobeniusEquation (s : Seeds D) (a n : ℕ) (f : Fin (n + 1) → R0 O n) (T : Finset D.K.Prime) (γ : D.K.Prime → 𝔾 p → ℤ_[p])
    (e : D.K.Prime → Fin (n + 1) → R0 O n) (xw : Fin (n + 1) × T) : FirstStepSeriesRing O n T :=
  deformedCharacter s a n f T γ xw.1 (tau xw.2.1) -
    (1 + ∑ i, MvPowerSeries.C (e xw.2.1 i) * (deformedCharacter s a n f T γ xw.1 (frob xw.2.1) - 1) ^ i.1)

variable (O) in
def residueSubstValue (n : ℕ) (T : Finset D.K.Prime) : Option (Fin (n + 1) × T) → PowerSeries (ResidueField O) :=
  fun i => Option.elim i PowerSeries.X (fun _ => 0)

theorem residueSubstValue_hasSubst (n : ℕ) (T : Finset D.K.Prime) : MvPowerSeries.HasSubst (residueSubstValue O n T) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    cases i with
    | none => exact PowerSeries.constantCoeff_X
    | some _ => simp [residueSubstValue]

variable (O) in
def residueSubstHom (n : ℕ) (T : Finset D.K.Prime) : FirstStepSeriesRing O n T →+* PowerSeries (ResidueField O) :=
  (MvPowerSeries.substAlgHom (residueSubstValue_hasSubst (O := O) n T)).toRingHom.comp
    (MvPowerSeries.map (MvPowerSeries.constantCoeff (R := ResidueField O) (σ := Fin (n + 1))))

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O]

theorem charP_residueField₂ : CharP (ResidueField O) p :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ((residue_eq_zero_iff _).2 IsScal.p_mem)

theorem constantCoeff_oneAddPadicPow_X {τ S : Type} [CommRing S] [Algebra (ResidueField O) S] (c : ℤ_[p]) (i : τ) :
    MvPowerSeries.constantCoeff (oneAddPadicPow O c (MvPowerSeries.X i : MvPowerSeries τ S)) = 1 := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) := PowerSeries.HasSubst.X i
  set F := (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)) with hFdef
  have hF : PowerSeries.constantCoeff F = 1 := by
    rw [hFdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff, map_one]
  have hsplit : F = 1 + (F - 1) := by ring
  have h0 : PowerSeries.constantCoeff (F - 1) = 0 := by simp [hF]
  have hsub : oneAddPadicPow O c (MvPowerSeries.X i : MvPowerSeries τ S) = PowerSeries.substAlgHom ha F := by
    simp [oneAddPadicPow, hFdef, PowerSeries.coe_substAlgHom]
  have h1 : MvPowerSeries.constantCoeff (PowerSeries.substAlgHom ha (F - 1)) = 0 := by
    rw [PowerSeries.coe_substAlgHom]
    exact PowerSeries.constantCoeff_subst_eq_zero (by simp) _ h0
  rw [hsub, hsplit, map_add, map_one, map_add, map_one, h1, add_zero]

section
variable {τ S : Type} [CommRing S] [Algebra (ResidueField O) S]

theorem oneAddPadicPow_X_add (a b : ℤ_[p]) (i : τ) :
    oneAddPadicPow O (a + b) (MvPowerSeries.X i : MvPowerSeries τ S) =
      oneAddPadicPow O a (MvPowerSeries.X i : MvPowerSeries τ S) * oneAddPadicPow O b (MvPowerSeries.X i : MvPowerSeries τ S) := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) := PowerSeries.HasSubst.X i
  simp only [oneAddPadicPow, PowerSeries.binomialSeries_add, map_mul, ← PowerSeries.coe_substAlgHom ha]

theorem oneAddPadicPow_X_zero (i : τ) : oneAddPadicPow O 0 (MvPowerSeries.X i : MvPowerSeries τ S) = 1 := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) := PowerSeries.HasSubst.X i
  simp only [oneAddPadicPow, PowerSeries.binomialSeries_zero, map_one, ← PowerSeries.coe_substAlgHom ha]

theorem oneAddPadicPow_X_one (i : τ) : oneAddPadicPow O 1 (MvPowerSeries.X i : MvPowerSeries τ S) = 1 + MvPowerSeries.X i := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries τ S) := PowerSeries.HasSubst.X i
  have h1 := PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 1
  rw [Nat.cast_one, pow_one] at h1
  simp only [oneAddPadicPow, h1, map_add, map_one, PowerSeries.map_X, ← PowerSeries.coe_substAlgHom ha]
  rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_X ha]

theorem oneAddPadicPow_X_natCast_mul (c : ℤ_[p]) (n : ℕ) (i : τ) :
    oneAddPadicPow O ((n : ℤ_[p]) * c) (MvPowerSeries.X i : MvPowerSeries τ S) = oneAddPadicPow O c (MvPowerSeries.X i : MvPowerSeries τ S) ^ n := by
  induction n with
  | zero => simp [oneAddPadicPow_X_zero]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, oneAddPadicPow_X_add, ih, pow_succ]

theorem oneAddPadicPow_X_sum {ι : Type} (s : Finset ι) (f : ι → ℤ_[p]) (i : τ) :
    oneAddPadicPow O (∑ w ∈ s, f w) (MvPowerSeries.X i : MvPowerSeries τ S) =
      ∏ w ∈ s, oneAddPadicPow O (f w) (MvPowerSeries.X i : MvPowerSeries τ S) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oneAddPadicPow_X_zero]
  | insert w s hw ih => rw [Finset.sum_insert hw, Finset.prod_insert hw, oneAddPadicPow_X_add, ih]

end

theorem exists_X_pow_prime_pow_mem {τ S : Type} [Finite τ] [CommRing S] [IsNoetherianRing S] [IsLocalRing S] [Algebra (ResidueField O) S]
    {m : Type} [Fintype m] [DecidableEq m] (u : m → τ) (G : Matrix m m ℤ_[p]) (hG : G.det ≠ 0)
    (𝔞 : Ideal (MvPowerSeries τ S))
    (h : ∀ w, (∏ v, oneAddPadicPow O (G v w) (MvPowerSeries.X (u v) : MvPowerSeries τ S)) - 1 ∈ 𝔞) (j : m) :
    ∃ k : ℕ, (MvPowerSeries.X (u j) : MvPowerSeries τ S) ^ p ^ k ∈ 𝔞 := by
  classical
  have := charP_residueField₂ (O := O) (p := p)
  have hcp : CharP (MvPowerSeries τ S) p :=
    charP_of_injective_algebraMap (algebraMap (ResidueField O) (MvPowerSeries τ S)).injective p
  obtain ⟨k, w0, hw0⟩ : ∃ (k : ℕ) (w0 : ℤ_[p]ˣ), G.det = (p : ℤ_[p]) ^ k * w0 :=
    ⟨G.det.valuation, PadicInt.unitCoeff hG, by rw [mul_comm]; exact PadicInt.unitCoeff_spec hG⟩
  refine ⟨k, mem_of_mem_sup_pow fun N => ?_⟩
  have hpN : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  suffices hs : (MvPowerSeries.X (u j) : MvPowerSeries τ S) ^ p ^ k ∈ 𝔞 ⊔ maximalIdeal (MvPowerSeries τ S) ^ (p ^ N) from
    (sup_le_sup_left (Ideal.pow_le_pow_right hpN) 𝔞) hs
  set 𝔟 := 𝔞 ⊔ maximalIdeal (MvPowerSeries τ S) ^ (p ^ N) with h𝔟
  set a : m → ℤ_[p] := fun w => ((w0⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * G.adjugate w j with ha
  choose t ht using fun w => Ideal.mem_span_singleton'.1 (PadicInt.appr_spec N (a w))
  set mN : m → ℕ := fun w => PadicInt.appr (a w) N with hmN
  have e1 : ∀ w, (mN w : ℤ_[p]) = a w - t w * (p : ℤ_[p]) ^ N := fun w => by rw [ht w]; ring
  have hadj : ∀ v, ∑ w, G v w * G.adjugate w j = if v = j then G.det else 0 := by
    intro v
    have := congrFun (congrFun (Matrix.mul_adjugate G) v) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hsum : ∀ v, ∑ w, (mN w : ℤ_[p]) * G v w =
      (if v = j then (p : ℤ_[p]) ^ k else 0) + ((p ^ N : ℕ) : ℤ_[p]) * (-(∑ w, t w * G v w)) := by
    intro v
    simp only [e1, sub_mul, Finset.sum_sub_distrib]
    have h2 : ∑ w, a w * G v w = if v = j then (p : ℤ_[p]) ^ k else 0 := by
      simp only [ha, mul_assoc, ← Finset.mul_sum]
      rw [show ∑ w, G.adjugate w j * G v w = ∑ w, G v w * G.adjugate w j from
        Finset.sum_congr rfl fun w _ => mul_comm _ _, hadj v]
      split_ifs
      · rw [hw0, mul_comm, mul_assoc, Units.mul_inv, mul_one]
      · rw [mul_zero]
    rw [h2]
    push_cast
    rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun w _ => by ring
  set ε : m → ℤ_[p] → MvPowerSeries τ S := fun v c => oneAddPadicPow O c (MvPowerSeries.X (u v)) with hε
  have hprod : ∏ w, (∏ v, ε v (G v w)) ^ mN w = ∏ v, ε v (∑ w, (mN w : ℤ_[p]) * G v w) := by
    calc ∏ w, (∏ v, ε v (G v w)) ^ mN w = ∏ w, ∏ v, ε v ((mN w : ℤ_[p]) * G v w) := by
          refine Finset.prod_congr rfl fun w _ => ?_
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl fun v _ => (oneAddPadicPow_X_natCast_mul (O := O) (S := S) (G v w) (mN w) (u v)).symm
      _ = ∏ v, ∏ w, ε v ((mN w : ℤ_[p]) * G v w) := Finset.prod_comm
      _ = ∏ v, ε v (∑ w, (mN w : ℤ_[p]) * G v w) :=
          Finset.prod_congr rfl fun v _ =>
            (oneAddPadicPow_X_sum (O := O) (S := S) Finset.univ (fun w => (mN w : ℤ_[p]) * G v w) (u v)).symm
  have h1 : ∀ w, Ideal.Quotient.mk 𝔟 (∏ v, ε v (G v w)) = 1 := fun w => by
    rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk 𝔟), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (h w)
  have hPi : Ideal.Quotient.mk 𝔟 (∏ w, (∏ v, ε v (G v w)) ^ mN w) = 1 := by
    simp only [map_prod, map_pow, h1, one_pow, Finset.prod_const_one]
  rw [hprod] at hPi
  have hfrob : ∀ (z : MvPowerSeries τ S) (e : ℕ), (1 + z) ^ p ^ e = 1 + z ^ p ^ e := fun z e => by
    rw [add_pow_char_pow, one_pow]
  have hsmall : ∀ v r, Ideal.Quotient.mk 𝔟 (ε v (((p ^ N : ℕ) : ℤ_[p]) * r)) = 1 := by
    intro v r
    simp only [hε]
    rw [oneAddPadicPow_X_natCast_mul]
    have hm : oneAddPadicPow O r (MvPowerSeries.X (u v) : MvPowerSeries τ S) - 1 ∈ maximalIdeal (MvPowerSeries τ S) := by
      rw [maximalIdeal_mvPowerSeries, Ideal.mem_comap, map_sub, constantCoeff_oneAddPadicPow_X, map_one, sub_self]
      exact Ideal.zero_mem _
    rw [show oneAddPadicPow O r (MvPowerSeries.X (u v) : MvPowerSeries τ S) =
      1 + (oneAddPadicPow O r (MvPowerSeries.X (u v) : MvPowerSeries τ S) - 1) by ring, hfrob, map_add, map_one,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.pow_mem_pow hm _)), add_zero]
  have hmain : Ideal.Quotient.mk 𝔟 (ε j ((p : ℤ_[p]) ^ k)) = 1 := by
    have h3 : ∀ v, Ideal.Quotient.mk 𝔟 (ε v (∑ w, (mN w : ℤ_[p]) * G v w)) =
        Ideal.Quotient.mk 𝔟 (ε v (if v = j then (p : ℤ_[p]) ^ k else 0)) := by
      intro v
      rw [hsum v]
      simp only [hε] at hsmall ⊢
      rw [oneAddPadicPow_X_add, map_mul, hsmall, mul_one]
    rw [map_prod, Finset.prod_congr rfl fun v _ => h3 v, Finset.prod_eq_single j] at hPi
    · simpa using hPi
    · intro v _ hv
      simp [hε, hv, oneAddPadicPow_X_zero]
    · simp
  have hpk : ε j ((p : ℤ_[p]) ^ k) = 1 + (MvPowerSeries.X (u j) : MvPowerSeries τ S) ^ p ^ k := by
    simp only [hε]
    rw [show ((p : ℤ_[p]) ^ k) = ((p ^ k : ℕ) : ℤ_[p]) * 1 by push_cast; ring, oneAddPadicPow_X_natCast_mul, oneAddPadicPow_X_one, hfrob]
  rw [hpk, map_add, map_one, add_eq_left] at hmain
  exact Ideal.Quotient.eq_zero_iff_mem.1 hmain

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem gamma_one_tau_eq_zero_of_not_wild (s : Seeds D) (w : D.K.Prime) (hw : ¬ Wild w) : s.γ₁ (tau w) = 0 := by
  have h := (isTau_tau hw).1.1
  have hI : ((tau w : D.K.G) : 𝔾 p) ∈ w.place.I := (Subgroup.mem_inf.1 h).1
  have hK : ((tau w : D.K.G) : 𝔾 p) ∈ D.K.G := (tau w).2
  refine s.anti₁.unr w.place (by simpa [Wild] using hw) _ (Subgroup.mem_inf.2 ⟨?_, ?_⟩) hI
  · exact s.galois.le (D.K_le_F hK)
  · exact D.K.le hK

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Classical Matrix

section
variable {σ R : Type} [Fintype σ] [CommRing R] [IsDomain R]

def zeroInitialVars (e : σ ≃ Fin (Fintype.card σ)) (k : ℕ) : σ → MvPowerSeries σ R :=
  fun i => if ((e i : ℕ) < k) then 0 else MvPowerSeries.X i

theorem zeroInitialVars_hasSubst (e : σ ≃ Fin (Fintype.card σ)) (k : ℕ) : MvPowerSeries.HasSubst (zeroInitialVars (R := R) e k) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    unfold zeroInitialVars; split_ifs <;> simp

def zeroInitialVarsKer (e : σ ≃ Fin (Fintype.card σ)) (k : ℕ) : Ideal (MvPowerSeries σ R) :=
  RingHom.ker (MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e k))

theorem zeroInitialVarsKer_isPrime (e : σ ≃ Fin (Fintype.card σ)) (k : ℕ) : (zeroInitialVarsKer (R := R) e k).IsPrime :=
  RingHom.ker_isPrime _

theorem subst_zeroInitialVars_X (e : σ ≃ Fin (Fintype.card σ)) (k : ℕ) (i : σ) :
    MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e k) (MvPowerSeries.X i : MvPowerSeries σ R) = zeroInitialVars e k i := by
  rw [MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X (zeroInitialVars_hasSubst e k)]

theorem subst_zeroInitialVars_comp (e : σ ≃ Fin (Fintype.card σ)) {k l : ℕ} (h : k ≤ l) (f : MvPowerSeries σ R) :
    MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e l) (MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e k) f) =
      MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e l) f := by
  simp only [MvPowerSeries.coe_substAlgHom]
  rw [MvPowerSeries.subst_comp_subst_apply (zeroInitialVars_hasSubst e k) (zeroInitialVars_hasSubst e l)]
  congr 1
  funext i
  have hX := MvPowerSeries.subst_X (R := R) (zeroInitialVars_hasSubst (R := R) e l) i
  have h0 : MvPowerSeries.subst (zeroInitialVars (R := R) e l) (0 : MvPowerSeries σ R) = 0 := by
    rw [← MvPowerSeries.coe_substAlgHom (zeroInitialVars_hasSubst e l), map_zero]
  unfold zeroInitialVars at hX h0 ⊢
  split_ifs at hX ⊢ with h1 h2 h2
  · exact h0
  · omega
  · exact hX
  · exact hX
theorem zeroInitialVarsKer_mono (e : σ ≃ Fin (Fintype.card σ)) {k l : ℕ} (h : k ≤ l) : zeroInitialVarsKer (R := R) e k ≤ zeroInitialVarsKer (R := R) e l := by
  intro f hf
  rw [zeroInitialVarsKer, RingHom.mem_ker] at hf ⊢
  rw [← subst_zeroInitialVars_comp e h f, hf, map_zero]

theorem zeroInitialVarsKer_lt (e : σ ≃ Fin (Fintype.card σ)) (k : Fin (Fintype.card σ)) :
    zeroInitialVarsKer (R := R) e k < zeroInitialVarsKer (R := R) e (k + 1) := by
  refine lt_of_le_of_ne (zeroInitialVarsKer_mono e (Nat.le_succ _)) fun heq => ?_
  have h1 : (MvPowerSeries.X (e.symm k) : MvPowerSeries σ R) ∈ zeroInitialVarsKer (R := R) e (k + 1) := by
    rw [zeroInitialVarsKer, RingHom.mem_ker, subst_zeroInitialVars_X]
    simp [zeroInitialVars]
  rw [← heq, zeroInitialVarsKer, RingHom.mem_ker, subst_zeroInitialVars_X] at h1
  simp [zeroInitialVars] at h1
  have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single (e.symm k) 1)) h1
  simp [MvPowerSeries.coeff_X] at h2

theorem zeroInitialVarsKer_le (e : σ ≃ Fin (Fintype.card σ)) :
    zeroInitialVarsKer (R := R) e (Fintype.card σ) ≤ RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R)) := by
  intro f hf
  rw [zeroInitialVarsKer, RingHom.mem_ker] at hf
  rw [RingHom.mem_ker]
  have hsplit : f = MvPowerSeries.C (MvPowerSeries.constantCoeff f) + (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by
    ring
  have h0 : MvPowerSeries.constantCoeff (MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e (Fintype.card σ))
      (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f))) = 0 := by
    rw [MvPowerSeries.coe_substAlgHom]
    refine MvPowerSeries.constantCoeff_subst_eq_zero (zeroInitialVars_hasSubst e _) (fun i => ?_) (by simp)
    unfold zeroInitialVars; split_ifs <;> simp
  rw [hsplit, map_add] at hf
  have hC : MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e (Fintype.card σ))
      (MvPowerSeries.C (MvPowerSeries.constantCoeff f)) = MvPowerSeries.C (MvPowerSeries.constantCoeff f) :=
    (MvPowerSeries.substAlgHom (zeroInitialVars_hasSubst (R := R) e (Fintype.card σ))).commutes _
  have := congrArg MvPowerSeries.constantCoeff hf
  rw [map_add, hC, h0, MvPowerSeries.constantCoeff_C, add_zero, map_zero] at this
  exact this

theorem card_le_height_ker_constantCoeff : (Fintype.card σ : ℕ∞) ≤ (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R))).height := by
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have hq : (RingHom.ker (MvPowerSeries.constantCoeff (σ := σ) (R := R))).IsPrime := RingHom.ker_isPrime _
  let F : Fin (Fintype.card σ + 1) → PrimeSpectrum (MvPowerSeries σ R) := fun k => ⟨zeroInitialVarsKer e k, zeroInitialVarsKer_isPrime e k⟩
  have hF : StrictMono F := by
    refine Fin.strictMono_iff_lt_succ.2 fun k => ?_
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    have h := zeroInitialVarsKer_lt (R := R) e ⟨k.1, k.2⟩
    have e1 : (F k.castSucc).asIdeal = zeroInitialVarsKer (R := R) e k.1 := rfl
    have e2 : (F k.succ).asIdeal = zeroInitialVarsKer (R := R) e (k.1 + 1) := rfl
    rw [e1, e2]
    exact h
  let L : LTSeries (PrimeSpectrum (MvPowerSeries σ R)) := LTSeries.mk (Fintype.card σ) F hF
  have hl : L.last ≤ ⟨_, hq⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    exact zeroInitialVarsKer_le e
  rw [PrimeSpectrum.height_eq_orderHeight (⟨_, hq⟩ : PrimeSpectrum (MvPowerSeries σ R))] 
  exact Order.length_le_height hl

end

end ArtinAllFieldsProofs.GrowthAtP
end
end
