import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.AutomorphicFunction
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Sieve.Basic

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace DivisorFunctionExistence

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem deg_sub (A D : B.HDiv ka K) : (A - D).deg = A.deg - D.deg := by
  have h := divisor_deg_add₁₅ (A - D) D
  rw [sub_add_cancel] at h
  omega

theorem finrank_eq {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hF : B.IsFunField ka K) (hW : WeilDifferentialData ka K g K0 om) (D : B.HDiv ka K) (hD : 2 * g - 2 < D.deg) :
    (Module.finrank ka (B.LSp D) : ℤ) = D.deg + 1 - g := by
  have h := hW.2.2.2.2.2.2.2 D
  have hb := PrincipalDivisorDegreeZero₃.riemannRochSpace_eq_bot_of_deg_neg₄ hF (K0 - D) (by rw [deg_sub, hW.2.1]; omega)
  rw [hb, finrank_bot] at h
  simpa using h

theorem e_apply (b : ℕ) (Z : Finset (B.HPlace ka K)) (v : B.HPlace ka K) :
    (b • fD Z) v = if v ∈ Z then (b : ℤ) else 0 := by
  rw [Finsupp.smul_apply, finsetDivisor_apply]
  split_ifs <;> simp

theorem e_deg (b : ℕ) (Z : Finset (B.HPlace ka K)) (hZ : ∀ z ∈ Z, z.deg = 1) :
    (b • fD Z).deg = b * Z.card := by
  rw [divisor_deg_nsmul₃, deg_finsetDivisor, Finset.sum_congr rfl (fun z hz => by rw [hZ z hz])]
  simp

theorem choose_b (p q : ℕ) (hp : p.Prime) (hq : 0 < q) (g : ℤ) (hg : 0 ≤ g) :
    ∃ b : ℕ, b % 2 = 1 ∧ ¬ p ∣ b ∧ 2 * g ≤ (b : ℤ) * q ∧ ((b : ℤ) + 1) * q ≤ 2 * g + 6 * q := by
  set n := (2 * g).toNat with hn0
  have hn : (n : ℤ) = 2 * g := Int.toNat_of_nonneg (by omega)
  set c := n / q with hc
  have hcq : c * q ≤ n := Nat.div_mul_le_self n q
  have hcq2 : n < q * (c + 1) := Nat.lt_mul_div_succ n hq
  have key : ∀ b : ℕ, c + 1 ≤ b → b ≤ c + 4 → n ≤ b * q ∧ (b + 1) * q ≤ n + 6 * q := by
    intro b h1 h2
    constructor
    · nlinarith
    · nlinarith
  set b0 := 2 * ((c + 1) / 2) + 1 with hb0
  have hp2 := hp.two_le
  by_cases h : p ∣ b0
  · refine ⟨b0 + 2, by omega, fun h' => ?_, ?_⟩
    · have h2 : p ∣ 2 := (Nat.dvd_add_right h).1 h'
      have : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2
      have hp' : p = 2 := by omega
      subst hp'
      omega
    · obtain ⟨k1, k2⟩ := key (b0 + 2) (by omega) (by omega)
      constructor
      · have : ((n : ℕ) : ℤ) ≤ ((b0 + 2) * q : ℕ) := by exact_mod_cast k1
        push_cast at this ⊢; linarith
      · have : (((b0 + 2 + 1) * q : ℕ) : ℤ) ≤ ((n + 6 * q : ℕ) : ℤ) := by exact_mod_cast k2
        push_cast at this ⊢; linarith
  · refine ⟨b0, by omega, h, ?_⟩
    obtain ⟨k1, k2⟩ := key b0 (by omega) (by omega)
    constructor
    · have : ((n : ℕ) : ℤ) ≤ (b0 * q : ℕ) := by exact_mod_cast k1
      push_cast at this ⊢; linarith
    · have : (((b0 + 1) * q : ℕ) : ℤ) ≤ ((n + 6 * q : ℕ) : ℤ) := by exact_mod_cast k2
      push_cast at this ⊢; linarith

theorem exists_phi [Finite ka] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hF : B.IsFunField ka K) (hW : WeilDifferentialData ka K g K0 om) (Z : Finset (B.HPlace ka K))
    (hZ1 : ∀ z ∈ Z, z.deg = 1) (hcard : Z.card < Nat.card ka) (b : ℕ) (hb : 2 * g ≤ (b : ℤ) * Z.card) :
    ∃ φ : K, φ ∈ B.LSp (b • fD Z) ∧ ∀ z ∈ Z, φ ∉ B.LSp (b • fD Z - Finsupp.single z 1) := by
  set e := b • fD Z with he
  have hfd := fun D => (hW.1.1 D).1
  let P : Z → Submodule ka (B.LSp e) := fun z =>
    (B.LSp (e - Finsupp.single z.1 1)).comap (B.LSp e).subtype
  have hP : ∀ z, P z ≠ ⊤ := by
    intro z htop
    have hle : B.LSp e ≤ B.LSp (e - Finsupp.single z.1 1) := by
      intro x hx
      have : (⟨x, hx⟩ : B.LSp e) ∈ P z := htop ▸ Submodule.mem_top
      exact this
    have := hfd (e - Finsupp.single z.1 1)
    have h1 := Submodule.finrank_mono hle
    have h1' : (Module.finrank ka (B.LSp e) : ℤ) ≤ Module.finrank ka (B.LSp (e - Finsupp.single z.1 1)) := by
      exact_mod_cast h1
    have de := e_deg b Z hZ1
    have ds : (e - Finsupp.single z.1 1).deg = (b : ℤ) * Z.card - 1 := by
      rw [deg_sub, de, divisor_deg_single₈, hZ1 z.1 z.2]; push_cast; ring
    have d1 := finrank_eq hF hW e (by rw [de]; linarith)
    have d2 := finrank_eq hF hW (e - Finsupp.single z.1 1) (by rw [ds]; linarith)
    rw [de] at d1
    rw [ds] at d2
    linarith
  have hc : ((Finset.univ : Finset Z).card : ℕ∞) < ENat.card ka := by
    rw [Finset.card_univ, Fintype.card_coe, ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  have hss := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ P hP hc
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Set.ssubset_univ_iff.1 hss)
  refine ⟨x.1, x.2, fun z hz hxz => hx ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨⟨z, hz⟩, Finset.mem_univ _, hxz⟩

end DivisorFunctionExistence

open FunctionFieldLFunctionRoots

open DivisorFunctionExistence in
theorem phiEx_holds : PhiEx := by
  intro l _ ka K _ _ _ d Z t hZ hcard
  obtain ⟨hp, -, -, hfin, -, hB, -, -, hZne, hZ1, -⟩ := hZ
  obtain ⟨hF, hW, -, -⟩ := hB
  have hq : 0 < Z.card := hZne.card_pos
  have hg : 0 ≤ d.g := by
    have h0 := (hW.1.1 0).2
    rw [PrincipalDivisorDegreeZero₃.finrank_riemannRochSpace_zero₃ hF] at h0
    have h00 : (0 : B.HDiv ka K).deg = 0 := by simp [B.HDiv.deg]
    rw [h00] at h0
    push_cast at h0
    omega
  obtain ⟨b, hbodd, hbp, hb1, hb2⟩ := choose_b d.p Z.card hp hq d.g hg
  obtain ⟨φ, hφ, hφz⟩ := exists_phi hF hW Z hZ1 hcard b hb1
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ d.p - Polynomial.X - Polynomial.C (algebraMap K (HE.Cl K) φ) : Polynomial (HE.Cl K))
    (by
      intro h
      have h2 := Polynomial.natDegree_eq_of_degree_eq_some h
      rw [Polynomial.natDegree_sub_C, FiniteField.X_pow_card_sub_X_natDegree_eq _ hp.one_lt] at h2
      exact hp.ne_zero h2)
  have hne : NeZero (d.p : EllAdicAlgClosure l) := ⟨Nat.cast_ne_zero.2 hp.ne_zero⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic d.p (EllAdicAlgClosure l))
    (Polynomial.degree_cyclotomic_pos d.p (EllAdicAlgClosure l) hp.pos).ne.symm
  have hzp : IsPrimitiveRoot z d.p := Polynomial.isRoot_cyclotomic_iff.1 hz
  refine ⟨b + 1, φ, y, (hzp.isUnit hp.ne_zero).unit, ⟨(b + 1) / 2, by omega⟩, by push_cast; linarith, ?_⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro v
    rw [e_apply]
    split_ifs <;> simp
  · intro h
    obtain ⟨z0, hz0⟩ := hZne
    have := DFunLike.congr_fun h z0
    rw [e_apply, if_pos hz0] at this
    simp at this
    omega
  · intro v
    have hL := mem_riemannRochSpace_iff_inL₃.1 hφ
    refine ⟨fun t ht => hL v t ht, fun hpos => ?_⟩
    have hvZ : v ∈ Z := by
      by_contra hn
      rw [e_apply, if_neg hn] at hpos
      exact lt_irrefl _ hpos
    rw [e_apply, if_pos hvZ]
    refine ⟨fun h => hbp (Int.natCast_dvd_natCast.1 h), fun hO => hφz v hvZ ?_⟩
    rw [mem_riemannRochSpace_iff_inL₃]
    intro V t ht
    rw [Finsupp.sub_apply, Finsupp.single_apply, e_apply]
    by_cases hV : v = V
    · subst hV
      rw [if_pos rfl, if_pos hvZ]
      have := hO t ht
      convert this using 2
      ring
    · rw [if_neg hV, sub_zero]
      have := hL V t ht
      rwa [e_apply] at this
  · have h := hy
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h
    linear_combination h
  · rw [← IsPrimitiveRoot.coe_units_iff, IsUnit.unit_spec]
    exact hzp

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
