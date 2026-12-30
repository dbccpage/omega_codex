import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications

set_option autoImplicit false
open Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8E_8b

lemma pow_val {G : Type} [Monoid G] (u : G) {M : ℕ} (hu : u ^ M = 1) (a b : ZMod M) [NeZero M] :
    u ^ (a + b).val = u ^ a.val * u ^ b.val := by
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ hu]

lemma one_sub_zpow {A : Type} [CommRing A] (u : Aˣ) (s : ℤ) :
    Associated ((u : A) ^ s.natAbs - 1) (1 - ((u ^ s : Aˣ) : A)) := by
  rcases Int.natAbs_eq s with h | h
  · refine ⟨-1, ?_⟩
    conv_rhs => rw [h]
    rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    ring
  · refine ⟨(u ^ s.natAbs)⁻¹, ?_⟩
    conv_rhs => rw [h]
    rw [zpow_neg, zpow_natCast, sub_mul, one_mul, ← Units.val_pow_eq_pow_val, Units.mul_inv]

lemma not_radical {p : ℕ} [Fact p.Prime] {d : ℕ} {O : Type} [CommRing O] (m : Ideal O) (hm : m ≠ ⊤)
    (hp : (p : O) ∈ m) (i0 : Fin d) {ι : Type} (s : Finset ι) (S : ι → ℤ) (hS : ∀ J ∈ s, S J ≠ 0)
    (r : ι → O) (hr : ∀ J, r J - 1 ∈ m) :
    ∏ J ∈ s, (1 - algebraMap O (ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p]))) (r J) *
      ArtinSoluble.Iwasawa.of O (Multiplicative.ofAdd (Pi.single i0 (S J : ℤ_[p]))))
      ∉ (Ideal.span {(p : ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p])))}).radical := by
  rintro ⟨k, hk⟩
  set n := ∑ J ∈ s, (S J).natAbs * k + 1 with hn
  have hM : n < p ^ n := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI : Nontrivial (O ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm
  let F : (O ⧸ m)[X] := X ^ p ^ n - 1
  have hF : F.Monic := monic_X_pow_sub_C (1 : O ⧸ m) (NeZero.ne (p ^ n))
  let A := AdjoinRoot F
  have hu : AdjoinRoot.root F ^ p ^ n = 1 := by
    have := AdjoinRoot.mk_self (f := F)
    simp only [F, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at this
    exact sub_eq_zero.1 this
  let u : Aˣ := Units.ofPowEqOne (AdjoinRoot.root F) (p ^ n) hu (NeZero.ne _)
  have huu : u ^ p ^ n = 1 := Units.pow_ofPowEqOne hu (NeZero.ne _)
  let z : Multiplicative (Fin d → ℤ_[p]) → ZMod (p ^ n) := fun g => PadicInt.toZModPow n (Multiplicative.toAdd g i0)
  let χ : Multiplicative (Fin d → ℤ_[p]) →* Aˣ := MonoidHom.mk' (fun g => u ^ (z g).val) fun g h => by
    rw [← pow_val u huu]
    congr 2
    exact map_add (PadicInt.toZModPow n) _ _
  let U : OpenSubgroup (Multiplicative (Fin d → ℤ_[p])) :=
    { carrier := {g | z g = 0}
      mul_mem' := fun {a b} (ha : z a = 0) (hb : z b = 0) => by
        show PadicInt.toZModPow n (Multiplicative.toAdd a i0 + Multiplicative.toAdd b i0) = 0
        rw [map_add]
        exact (congrArg₂ (· + ·) ha hb).trans (add_zero _)
      one_mem' := map_zero (PadicInt.toZModPow n)
      inv_mem' := fun {a} (ha : z a = 0) => by
        show PadicInt.toZModPow n (-Multiplicative.toAdd a i0) = 0
        rw [map_neg]
        exact neg_eq_zero.2 ha
      isOpen' := by
        show IsOpen (z ⁻¹' {0})
        have hc : Continuous fun g : Multiplicative (Fin d → ℤ_[p]) => Multiplicative.toAdd g i0 :=
          (continuous_apply i0).comp continuous_toAdd
        have he : (z ⁻¹' {0}) = (fun g : Multiplicative (Fin d → ℤ_[p]) => Multiplicative.toAdd g i0) ⁻¹' Metric.ball 0 ((p : ℝ) ^ (-(n : ℤ) + 1)) := by
          ext g
          show PadicInt.toZModPow n _ = 0 ↔ _ ∈ Metric.ball (0 : ℤ_[p]) _
          rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
            Metric.mem_ball, dist_zero_right, PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
        rw [he]
        exact Metric.isOpen_ball.preimage hc }
  have hU : ∀ g ∈ U, χ g = 1 := fun g (hg : z g = 0) => by
    show u ^ (z g).val = 1
    rw [hg, ZMod.val_zero, pow_zero]
  let f : O →+* A := (AdjoinRoot.of F).comp (Ideal.Quotient.mk m)
  let Φ : ArtinSoluble.Iwasawa O (Multiplicative (Fin d → ℤ_[p])) →+* A :=
    (ArtinSoluble.Iwasawa.evalLevel f χ U hU).comp (ArtinSoluble.Iwasawa.proj U).toRingHom
  have hfp : f (p : O) = 0 := by
    show AdjoinRoot.of F (Ideal.Quotient.mk m (p : O)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 hk
  have h0 := congrArg Φ hy
  rw [map_mul, map_natCast, ← map_natCast f, hfp, zero_mul, map_pow, map_prod] at h0
  have hterm : ∀ J ∈ s, Associated (AdjoinRoot.mk F (X ^ (S J).natAbs - 1))
      (Φ (1 - algebraMap O _ (r J) * ArtinSoluble.Iwasawa.of O (Multiplicative.ofAdd (Pi.single i0 (S J : ℤ_[p]))))) := by
    intro J _
    have e1 : Φ (algebraMap O _ (r J)) = 1 := by
      show ArtinSoluble.Iwasawa.evalLevel f χ U hU (ArtinSoluble.Iwasawa.proj U (algebraMap O _ (r J))) = 1
      rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single, map_one, Units.val_one, mul_one]
      show AdjoinRoot.of F (Ideal.Quotient.mk m (r J)) = 1
      rw [(Ideal.Quotient.eq (y := 1)).2 (hr J), map_one, map_one]
    have e2 : Φ (ArtinSoluble.Iwasawa.of O (Multiplicative.ofAdd (Pi.single i0 (S J : ℤ_[p])))) = ((u ^ S J : Aˣ) : A) := by
      show ArtinSoluble.Iwasawa.evalLevel f χ U hU (ArtinSoluble.Iwasawa.proj U _) = _
      rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]
      congr 1
      show u ^ (z _).val = _
      simp only [z, toAdd_ofAdd, Pi.single_eq_same, map_intCast]
      rw [← zpow_natCast, ZMod.val_intCast]
      exact (zpow_eq_zpow_emod' (S J) huu).symm
    rw [RingHom.map_sub Φ, RingHom.map_one Φ, RingHom.map_mul Φ, e1, e2, one_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one]
    exact one_sub_zpow u (S J)
  have ha : Associated (∏ J ∈ s, AdjoinRoot.mk F (X ^ (S J).natAbs - 1)) _ := Associated.prod s _ _ hterm
  have h1 : (∏ J ∈ s, AdjoinRoot.mk F (X ^ (S J).natAbs - 1)) ^ k = 0 := by
    have h2 := ha.pow_pow (n := k)
    rw [h0] at h2
    exact associated_zero_iff_eq_zero _ |>.1 h2
  rw [← map_prod, ← map_pow, AdjoinRoot.mk_eq_zero] at h1
  have hg : ((∏ J ∈ s, (X ^ (S J).natAbs - 1 : (O ⧸ m)[X])) ^ k).Monic :=
    (monic_prod_of_monic _ _ fun J hJ => monic_X_pow_sub_C (1 : O ⧸ m) (Int.natAbs_ne_zero.2 (hS J hJ))).pow k
  refine hF.not_dvd_of_natDegree_lt hg.ne_zero ?_ h1
  refine natDegree_pow_le.trans_lt ?_
  show k * _ < (X ^ p ^ n - 1 : (O ⧸ m)[X]).natDegree
  rw [← map_one C, natDegree_X_pow_sub_C]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left k ((natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun J _ => le_of_eq natDegree_X_pow_sub_C))) ?_
  refine lt_trans ?_ hM
  rw [hn, Finset.mul_sum]
  simp only [mul_comm k]
  omega

lemma geom_ne {m : ℕ} (π : Equiv.Perm (Fin m)) (idx : Fin m → ℕ) (hidx : Function.Injective idx)
    (hcyc : ∀ J : Finset (Fin m), J.Nonempty → J.image π = J → J = Finset.univ)
    (J : Finset (Fin m)) (h0 : J ≠ ∅) (h1 : J ≠ Finset.univ) :
    ∑ x ∈ J, (((2 : ℤ) ^ idx (π x)) - 2 ^ idx x) ≠ 0 := by
  intro h
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h
  have h' : ∑ i ∈ (J.image π).image idx, 2 ^ i = ∑ i ∈ J.image idx, 2 ^ i := by
    rw [Finset.sum_image (fun a _ b _ e => hidx e), Finset.sum_image (fun a _ b _ e => π.injective e),
      Finset.sum_image (fun a _ b _ e => hidx e)]
    exact_mod_cast h
  exact h1 (hcyc J (Finset.nonempty_iff_ne_empty.2 h0)
    (Finset.image_injective hidx (Finset.geomSum_injective le_rfl h')))

end ArtinGaloisProofs.F8E_8b
