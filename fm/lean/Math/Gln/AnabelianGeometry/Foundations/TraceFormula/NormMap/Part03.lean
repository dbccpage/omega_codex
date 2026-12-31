import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Trace
import Gln.AnabelianGeometry.Foundations.TraceFormula.GeometricSide.PicardQuotientFinite
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange

theorem normMap_third_lemma_of_premises : E0 → LocalSystemEquidistribution.Lan → CoprimePlaceDegrees → BaseChangeNormClaim → NP := by
  intro _ hL hG hA ka K _ _ _ X Om _ _ k hX _ D hD
  have := constantExtension_finite_base hX
  have hn := one_le_extensionDegree hX
  have hK := hX.2.1
  have hb := FunctionFieldLFunctionRoots.base_holds ka K hK
  obtain ⟨C, hC⟩ := (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hK).2.2
  obtain ⟨D₁, h1, -⟩ := hG ka K ∅ hK
  let H : AddSubgroup (B.HDiv ka K) :=
    { carrier := {D | ∃ D' : B.HDiv ka K, D - D' ∈ B.Prin ka K ∧ ∀ x : P ka K, (X.n : ℤ) ∣ x.deg * D' x}
      zero_mem' := ⟨0, by simp, by simp⟩
      add_mem' := fun ⟨a, h, i⟩ ⟨b, h', i'⟩ => ⟨a + b, by rw [add_sub_add_comm]; exact add_mem h h',
        fun x => by rw [Finsupp.add_apply, mul_add]; exact dvd_add (i x) (i' x)⟩
      neg_mem' := fun ⟨a, h, i⟩ => ⟨-a, by rw [← neg_sub']; exact neg_mem h, fun x => by simpa using i x⟩ }
  have H1 : B.Prin ka K ≤ H := fun E h => ⟨0, by simpa using h, by simp⟩
  have H2 : ∀ m : ℤ, (X.n : ℤ) ∣ m → m • D₁ ∈ H := fun m h => ⟨m • D₁, by simp, fun x => (h.mul_right _).mul_left _⟩
  have dz : ∀ n : ℤ, (n • D₁).deg = n := fun n => (map_zsmul (B.degHom ka K) n D₁).trans (by rw [show B.degHom ka K D₁ = 1 from h1]; simp)
  have : Finite (B.HDiv ka K ⧸ H) := by
    rcases torsion_or_finite_picard_quotient hK ((X.n : ℤ) • D₁) with ⟨m, h, f, hf, i⟩ | h
    · have := hb.2.2.2.2.2.1 _ _ hf i
      rw [smul_smul, dz] at this
      exact absurd this (mul_ne_zero h (by omega))
    · have := AddSubgroup.finiteIndex_of_finite_quotient (H := B.Prin ka K ⊔ AddSubgroup.zmultiples ((X.n : ℤ) • D₁))
      have := AddSubgroup.finiteIndex_of_le (sup_le H1 (AddSubgroup.zmultiples_le.2 (H2 _ dvd_rfl)))
      infer_instance
  show D ∈ H
  by_contra hH
  have : NeZero ((Monoid.exponent (Multiplicative (B.HDiv ka K ⧸ H)) : ℕ) : ℂ) := ⟨by exact_mod_cast Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative (B.HDiv ka K ⧸ H)) ℂ (a := .ofAdd D)
    fun h => hH ((QuotientAddGroup.eq_zero_iff _).1 h)
  let χ : Multiplicative (B.HDiv ka K) →* ℂˣ := φ.comp (QuotientAddGroup.mk' H).toMultiplicative
  have c1 : ∀ E ∈ H, χ (.ofAdd E) = 1 := fun E h => by
    show φ (.ofAdd (E : B.HDiv ka K ⧸ H)) = 1
    rw [(QuotientAddGroup.eq_zero_iff _).2 h]; exact map_one φ
  obtain ⟨Z, hZ⟩ := hA ka K χ hK (fun E h => c1 E (H1 h)) ⟨D - D.deg • D₁, (map_sub (B.degHom ka K) _ _).trans (sub_eq_zero.2 (dz _).symm), by
    rw [ofAdd_sub, map_div, c1 _ (H2 _ hD), div_one]; exact hφ⟩
  have key : ∀ j, 1 ≤ j → ∃ S : Finset (P ka K), (∀ x : P ka K, x.deg ∣ X.n * j → x ∈ S) ∧
      ((Z.map (· ^ X.n)).map (· ^ j)).sum = -((∑ x ∈ S, x.deg : ℕ) : ℂ) := fun j hj => by
    have hm : 1 ≤ X.n * j := Nat.mul_pos hn hj
    have hf : {x : P ka K | x.deg ∣ X.n * j}.Finite :=
      ((Set.finite_le_nat (X.n * j)).biUnion fun d _ => (hC d).1).subset fun x hx => Set.mem_biUnion (Nat.le_of_dvd hm hx) rfl
    refine ⟨hf.toFinset, fun x h => hf.mem_toFinset.2 h, ?_⟩
    have := (finsum_mem_eq_finite_toFinset_sum _ hf).symm.trans (hZ _ hm)
    rw [Finset.sum_congr rfl (g := fun x => (x.deg : ℂ)) fun x hx => by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, c1, Units.val_one, mul_one]
      refine ⟨_, by rw [sub_self]; exact zero_mem _, fun y => ?_⟩
      by_cases h : y = x
      · rw [h, Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_one, ← Nat.cast_mul, Nat.mul_div_cancel' (hf.mem_toFinset.1 hx)]; simp
      · simp [Finsupp.single_eq_of_ne h]] at this
    simp [this, psm, pow_mul]
  have h0 := hL _ fun j hj => by
    obtain ⟨S, -, h⟩ := key j hj
    rw [h, Complex.neg_re, Complex.natCast_re]; exact neg_nonpos.2 (Nat.cast_nonneg _)
  obtain ⟨x, -⟩ : ∃ x, D₁ x ≠ 0 := by
    by_contra h
    push Not at h
    rw [show D₁ = 0 from Finsupp.ext h] at h1
    simp [B.HDiv.deg] at h1
  have hx := (hb.2.2.2.2.2.2.1 x).1
  obtain ⟨S, h, e⟩ := key _ hx
  rw [Multiset.sum_eq_zero fun y hy => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hy
    rw [h0 b hb, zero_pow (by omega)], zero_eq_neg, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at e
  have := e x (h x (dvd_mul_left _ _))
  omega
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
