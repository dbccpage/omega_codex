import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.KummerDescent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.CharacterExtension

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open Polynomial

noncomputable section

universe u

def kummerNonPowerHyp {K : Type*} [Field K] (p : ℕ) {A : Type} [AddCommGroup A] (T : AddSubgroup A)
    (e : Multiplicative T →* Kˣ) : Prop :=
  ∀ a : A, a ∉ T → ∀ h : p • a ∈ T, ∀ β : K,
    β ^ p ≠ ((e (Multiplicative.ofAdd (⟨p • a, h⟩ : T)) : Kˣ) : K)

structure kummerCharacterField (K : Type u) [Field K] (A : Type) [AddCommGroup A] (T : AddSubgroup A)
    (e : Multiplicative T →* Kˣ) where
  K' : Type u
  [fld : Field K']
  [alg : Algebra K K']
  χ : Multiplicative A →* K'ˣ
  ext : ∀ t : T, (χ (Multiplicative.ofAdd (t : A)) : K') = algebraMap K K' (e (Multiplicative.ofAdd t))
  ι : Type
  [fin : Fintype ι]
  r : ι → A
  cover : ∀ a : A, ∃ j, a - r j ∈ T
  indep : LinearIndependent K (fun j => (χ (Multiplicative.ofAdd (r j)) : K'))

attribute [instance] kummerCharacterField.fld kummerCharacterField.alg kummerCharacterField.fin

lemma nonempty_kummerCharacterField_of_forall_mem {K : Type u} [Field K] {A : Type} [AddCommGroup A] (T : AddSubgroup A)
    (hT : ∀ a, a ∈ T) (e : Multiplicative T →* Kˣ) : Nonempty (kummerCharacterField K A T e) := by
  let g : A →+ T := AddMonoidHom.codRestrict (AddMonoidHom.id A) T hT
  refine ⟨⟨K, e.comp (AddMonoidHom.toMultiplicative g), ?_, Unit, fun _ => 0, ?_, ?_⟩⟩
  · intro t
    have hg : g t = t := Subtype.ext rfl
    show ((e (Multiplicative.ofAdd (g t)) : Kˣ) : K) = _
    rw [hg]; rfl
  · intro a; exact ⟨(), by simpa using hT a⟩
  · rw [linearIndependent_unique_iff]
    simp

variable {p : ℕ} [hp : Fact p.Prime]

lemma linearIndependent_adjoinRoot_root_pow {K : Type*} [Field K] (c : K) :
    LinearIndependent K (fun i : Fin p => AdjoinRoot.root (X ^ p - C c) ^ (i : ℕ)) := by
  have hf : (X ^ p - C c : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hp.out.pos c
  set pb := AdjoinRoot.powerBasis hf with hpb
  have hdim : pb.dim = p := by rw [hpb]; exact natDegree_X_pow_sub_C
  have hgen : pb.gen = AdjoinRoot.root (X ^ p - C c) := AdjoinRoot.powerBasis_gen hf
  have e : (fun i : Fin p => AdjoinRoot.root (X ^ p - C c) ^ (i : ℕ)) =
      ⇑(pb.basis.reindex (finCongr hdim)) := by
    funext i
    rw [Module.Basis.reindex_apply, pb.basis_eq_pow, hgen]
    rfl
  rw [e]
  exact Module.Basis.linearIndependent _

theorem kummer_character_field_of_adjoin_root {K : Type u} [Field K] (ω : K) (hω : IsPrimitiveRoot ω (p ^ 2))
    {A : Type} [AddCommGroup A] (T : AddSubgroup A) (b : A) (hbT : b ∉ T) (hpb : p • b ∈ T)
    (e : Multiplicative T →* Kˣ) (hKP : kummerNonPowerHyp p T e)
    (IH : ∀ (K1 : Type u) [Field K1] (ω1 : K1), IsPrimitiveRoot ω1 (p ^ 2) →
      ∀ e1 : Multiplicative (supZmultiples T b) →* K1ˣ, kummerNonPowerHyp p (supZmultiples T b) e1 →
        Nonempty (kummerCharacterField K1 A (supZmultiples T b) e1)) :
    Nonempty (kummerCharacterField K A T e) := by
  obtain ⟨c, hc⟩ : ∃ c : K, c = ((e (Multiplicative.ofAdd (⟨p • b, hpb⟩ : T)) : Kˣ) : K) :=
    ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; exact Units.ne_zero _
  have hirr : Irreducible (X ^ p - C c) :=
    X_pow_sub_C_irreducible_of_prime hp.out (fun β => hc ▸ hKP b hbT hpb β)
  haveI : Fact (Irreducible (X ^ p - C c)) := ⟨hirr⟩
  have hαp := adjoinRoot_root_pow_prime (p := p) c
  have hinj : Function.Injective (algebraMap K (pthRootAdjoin p c)) := (algebraMap K _).injective
  have hα0 : AdjoinRoot.root (X ^ p - C c) ≠ 0 := by
    intro h
    rw [h, zero_pow hp.out.pos.ne', eq_comm, map_eq_zero_iff _ hinj] at hαp
    exact hc0 hαp
  obtain ⟨α1, hα1⟩ : ∃ α1 : (pthRootAdjoin p c)ˣ, (α1 : pthRootAdjoin p c) = AdjoinRoot.root _ :=
    ⟨Units.mk0 _ hα0, rfl⟩
  obtain ⟨f1, hf1⟩ : ∃ f1 : Multiplicative T →* (pthRootAdjoin p c)ˣ,
      ∀ t, (f1 t : pthRootAdjoin p c) = algebraMap K _ (e t) :=
    ⟨(Units.map (algebraMap K (pthRootAdjoin p c)).toMonoidHom).comp e, fun t => rfl⟩
  have hα1p : α1 ^ p = f1 (Multiplicative.ofAdd (⟨p • b, hpb⟩ : T)) := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, hα1, hαp, hf1, hc]
  have hval : ∀ (x : supZmultiples T b) (t : T) (k : ℤ), (t : A) + k • b = x →
      ((charExtension T b hbT hpb f1 α1 hα1p (Multiplicative.ofAdd x) : (pthRootAdjoin p c)ˣ) :
        pthRootAdjoin p c) = algebraMap K _ (e (Multiplicative.ofAdd t)) *
          AdjoinRoot.root (X ^ p - C c) ^ k := by
    intro x t k htk
    rw [charExtension_apply T b hbT hpb f1 α1 hα1p x t k htk, Units.val_mul,
      Units.val_zpow_eq_zpow_val, hα1, hf1]
  have hKP1 : kummerNonPowerHyp p (supZmultiples T b) (charExtension T b hbT hpb f1 α1 hα1p) := by
    intro a haT1 hpa β hβ
    obtain ⟨⟨t, k⟩, htk⟩ := exists_add_zsmul_eq_of_mem_sup_zmultiples T b (p • a) hpa
    rw [hval ⟨p • a, hpa⟩ t k htk] at hβ
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hkdec := Int.mul_ediv_add_emod k p
    have hi0 : 0 ≤ k % p := Int.emod_nonneg k hp0.ne'
    have hilt : k % p < p := Int.emod_lt_of_pos k hp0
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = k % p := ⟨(k % p).toNat, Int.toNat_of_nonneg hi0⟩
    have hip : i < p := by omega
    set q := k / p with hq
    have hroot : AdjoinRoot.root (X ^ p - C c) ^ k =
        algebraMap K (pthRootAdjoin p c) (c ^ q) * AdjoinRoot.root (X ^ p - C c) ^ i := by
      rw [← hkdec, zpow_add₀ hα0, zpow_mul, zpow_natCast, hαp, ← hi, zpow_natCast, map_zpow₀]
    rw [hroot, ← mul_assoc, ← map_mul] at hβ
    have hl : ((e (Multiplicative.ofAdd t) : Kˣ) : K) * c ^ q ≠ 0 :=
      mul_ne_zero (Units.ne_zero _) (zpow_ne_zero _ hc0)
    obtain ⟨hi00, μ, j, hβμ⟩ := kummer_descent_pthRootAdjoin c hc0 ω hω β _ hl i hip hβ
    subst hi00
    have hk : k = p * q := by omega
    rw [hβμ, mul_pow, ← map_pow, ← pow_mul, mul_comm j p, pow_mul, hαp, ← map_pow, ← map_mul,
      pow_zero, mul_one] at hβ
    have heq := hinj hβ
    have ha' : a - j • b ∉ T := by
      intro h
      apply haT1
      have : a = (a - j • b) + j • b := by abel
      rw [this]
      exact (supZmultiples T b).add_mem (AddSubgroup.mem_sup_left h)
        (AddSubgroup.mem_sup_right (AddSubgroup.nsmul_mem_zmultiples b j))
    have hpa' : p • (a - j • b) = (t : A) + (q - j) • (p • b) := by
      rw [smul_sub, smul_comm p j b, sub_smul, ← htk, hk, mul_comm, mul_smul, natCast_zsmul,
        natCast_zsmul]
      abel
    have hmem : p • (a - j • b) ∈ T := by
      rw [hpa']; exact T.add_mem t.2 (T.zsmul_mem hpb _)
    apply hKP (a - j • b) ha' hmem μ
    have hsub : (⟨p • (a - j • b), hmem⟩ : T) = t + (q - j) • (⟨p • b, hpb⟩ : T) :=
      Subtype.ext (by rw [AddSubgroup.coe_add, AddSubgroup.coe_zsmul]; exact hpa')
    rw [hsub, ofAdd_add, ofAdd_zsmul, map_mul, map_zpow, Units.val_mul,
      Units.val_zpow_eq_zpow_val, ← hc, zpow_sub₀ hc0, zpow_natCast, mul_div_assoc',
      eq_div_iff (pow_ne_zero _ hc0), heq]
  obtain ⟨D1⟩ := IH (pthRootAdjoin p c) (algebraMap K _ ω) (hω.map_of_injective hinj) _ hKP1
  letI : Algebra K D1.K' :=
    ((algebraMap (pthRootAdjoin p c) D1.K').comp (algebraMap K (pthRootAdjoin p c))).toAlgebra
  haveI : IsScalarTower K (pthRootAdjoin p c) D1.K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hχb : (D1.χ (Multiplicative.ofAdd b) : D1.K') =
      algebraMap (pthRootAdjoin p c) D1.K' (AdjoinRoot.root _) := by
    have h := D1.ext ⟨b, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples b)⟩
    rw [hval ⟨b, _⟩ 0 1 (by simp)] at h
    exact h.trans (by simp)
  refine ⟨⟨D1.K', D1.χ, ?_, Fin p × D1.ι, fun q => (q.1 : ℕ) • b + D1.r q.2, ?_, ?_⟩⟩
  · intro t
    have h := D1.ext ⟨t, AddSubgroup.mem_sup_left t.2⟩
    rw [hval ⟨t, _⟩ t 0 (by simp)] at h
    rw [zpow_zero, mul_one] at h
    exact h
  · intro a
    obtain ⟨j, hj⟩ := D1.cover a
    obtain ⟨⟨t, k⟩, htk⟩ := exists_add_zsmul_eq_of_mem_sup_zmultiples T b _ hj
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have hkdec := Int.mul_ediv_add_emod k p
    have hi0 : 0 ≤ k % p := Int.emod_nonneg k hp0.ne'
    have hilt : k % p < p := Int.emod_lt_of_pos k hp0
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = k % p := ⟨(k % p).toNat, Int.toNat_of_nonneg hi0⟩
    refine ⟨(⟨i, by omega⟩, j), ?_⟩
    have e : a - ((i : ℕ) • b + D1.r j) = (t : A) + (k / p) • (p • b) := by
      have h1 : a - D1.r j = (t : A) + k • b := htk.symm
      have h2 : k • b = (k / p) • (p • b) + (i : ℕ) • b := by
        have e1 : ((i : ℕ) • b : A) = (k % (p : ℤ)) • b := by rw [← hi, natCast_zsmul]
        have e2 : (k / (p : ℤ)) • (p • b) = ((p : ℤ) * (k / p)) • b := by
          rw [← natCast_zsmul, smul_smul, mul_comm]
        rw [e1, e2, ← add_smul, hkdec]
      calc a - ((i : ℕ) • b + D1.r j) = (a - D1.r j) - (i : ℕ) • b := by abel
        _ = (t : A) + (k / p) • (p • b) := by rw [h1, h2]; abel
    simp only
    rw [e]
    exact T.add_mem t.2 (T.zsmul_mem hpb _)
  · have hfam : (fun q : Fin p × D1.ι =>
        (D1.χ (Multiplicative.ofAdd ((q.1 : ℕ) • b + D1.r q.2)) : D1.K')) =
        fun q => (AdjoinRoot.root (X ^ p - C c) ^ (q.1 : ℕ)) •
          (D1.χ (Multiplicative.ofAdd (D1.r q.2)) : D1.K') := by
      funext q
      rw [ofAdd_add, ofAdd_nsmul, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, hχb,
        Algebra.smul_def, map_pow]
    show LinearIndependent K (fun q : Fin p × D1.ι =>
        (D1.χ (Multiplicative.ofAdd ((q.1 : ℕ) • b + D1.r q.2)) : D1.K'))
    rw [hfam]
    have h1 := linearIndependent_adjoinRoot_root_pow (K := K) (p := p) c
    have h2 := D1.indep
    have h3 := linearIndependent_smul h1 h2
    exact h3

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
