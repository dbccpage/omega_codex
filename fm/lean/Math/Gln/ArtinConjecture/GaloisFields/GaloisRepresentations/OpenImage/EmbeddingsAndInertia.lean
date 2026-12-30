import Mathlib
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.SpectralNorm
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.F10_two
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)
open DworkFamily.M.SpectralNormValuationRing

section
variable {F : Fld} [NumberField F] {v : RamanujanSelberg.Pl F}

abbrev sp (z : (LocalCorrespondence.lf v).Kb) : ℝ := spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb z

theorem sp_integer_le_one (i : Qb →+* (LocalCorrespondence.lf v).Kb) (z : Zb) : sp (i z) ≤ 1 := by
  have h1 : IsIntegral (SpectralNormValuationRing₂ (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb) (i z) := by
    obtain ⟨f, hf, hf0⟩ := z.2
    refine ⟨f.map (Int.castRingHom _), hf.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.ext_int ((algebraMap (SpectralNormValuationRing₂ (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb) (LocalCorrespondence.lf v).Kb).comp (Int.castRingHom (SpectralNormValuationRing₂ (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb))) (i.comp (algebraMap ℤ Qb)),
      ← Polynomial.hom_eval₂]
    exact (congrArg i hf0).trans (map_zero i)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  rw [← hy]
  exact y.2

theorem sp_lt_one_iff_mem_asIdeal (i : Qb →+* (LocalCorrespondence.lf v).Kb) (hi : RegularReciprocity.St.Over v i) (a : 𝓞 F) :
    sp (i (algebraMap (𝓞 F) Zb a : Zb)) < 1 ↔ a ∈ v.asIdeal := by
  rw [← NumberField.FinitePlace.norm_lt_one_iff_mem (K := F) v a]
  have : (i ((algebraMap (𝓞 F) Zb a : Zb) : Qb)) = algebraMap (LocalCorrespondence.lf v).K _ (algebraMap F (LocalCorrespondence.lf v).K (a : F)) := hi (a : F)
  rw [this, sp, spectralNorm_extends]
  rfl

def prime (i : Qb →+* (LocalCorrespondence.lf v).Kb) : Ideal Zb where
  carrier := {z | sp (i z) < 1}
  add_mem' {a b} ha hb := by
    show sp (i ((a : Qb) + b)) < 1
    rw [map_add]; exact (extensionSpectralNorm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by
    show sp (i 0) < 1
    rw [map_zero, sp, spectralNorm_zero]; exact zero_lt_one
  smul_mem' c x hx := by
    show sp (i ((c : Qb) * x)) < 1
    rw [map_mul, sp, show spectralNorm _ _ (i (c : Qb) * i (x : Qb)) = _ from extensionSpectralNorm_mul _ _]
    exact mul_lt_one_of_nonneg_of_lt_one_right (sp_integer_le_one i c) (extensionSpectralNorm_nonneg _) hx

theorem prime_isPrime (i : Qb →+* (LocalCorrespondence.lf v).Kb) : (prime i).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} h => ?_⟩
  · have h1 : sp (i ((1 : Zb) : Qb)) < 1 := (h ▸ Submodule.mem_top : (1 : Zb) ∈ prime i)
    simp only [map_one, sp, spectralNorm_one] at h1
    exact lt_irrefl _ h1
  · by_contra hc
    push Not at hc
    have e : sp (i ((a : Qb) * b)) < 1 := h
    rw [map_mul, sp, show spectralNorm _ _ (i (a : Qb) * i (b : Qb)) = _ from extensionSpectralNorm_mul _ _] at e
    have e1 : ¬ sp (i (a : Qb)) < 1 := hc.1
    have e2 : ¬ sp (i (b : Qb)) < 1 := hc.2
    nlinarith [not_lt.1 e1, not_lt.1 e2]

theorem prime_under (i : Qb →+* (LocalCorrespondence.lf v).Kb) (hi : RegularReciprocity.St.Over v i) : (prime i).under (𝓞 F) = v.asIdeal := by
  ext a
  exact sp_lt_one_iff_mem_asIdeal i hi a

theorem exists_emb {P : Ideal Zb} (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal) :
    ∃ i : Qb →+* (LocalCorrespondence.lf v).Kb, RegularReciprocity.St.Over v i ∧ ∀ z : Zb, z ∈ P ↔ sp (i z) < 1 := by
  obtain ⟨i, hi⟩ := RegularReciprocity.WeilDeligneComparison₂.over_ex v
  haveI := prime_isPrime i
  haveI := hP.isPrime
  obtain ⟨g, hg, hPg⟩ := CharactersWithLocalConditions.trans_primes F (prime i) P ((prime_under i hi).trans hv.symm)
  refine ⟨i.comp ((g⁻¹ : AbsGaloisRat) : Qb →+* Qb), fun a => ?_, fun z => ?_⟩
  · have : (g⁻¹ : AbsGaloisRat) (a : Qb) = a :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) _ a.2
    show i ((g⁻¹ : AbsGaloisRat) (a : Qb)) = _
    rw [this]; exact hi a
  · rw [hPg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    exact Iff.rfl

theorem act_mu (w : (LocalCorrespondence.lf v).W) (m : ℕ) (hm : 0 < m) : ∃ k : ℕ, (k : ZMod m) = ((LocalCorrespondence.LF.deg w : ℤ) : ZMod m) ∧
    ∀ ζ : (LocalCorrespondence.lf v).Kb, ζ ^ (LocalCorrespondence.lf v).q ^ m = ζ → w.1.1 ζ = ζ ^ (LocalCorrespondence.lf v).q ^ k := by
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨w, hw⟩ := w
  have key : ∀ (k l : ℕ) (ζ : (LocalCorrespondence.lf v).Kb), ζ ^ (LocalCorrespondence.lf v).q ^ m = ζ → (k : ZMod m) = l →
      ζ ^ (LocalCorrespondence.lf v).q ^ k = ζ ^ (LocalCorrespondence.lf v).q ^ l := by
    intro k l ζ hζ hkl
    have hc : ∀ t r : ℕ, ζ ^ (LocalCorrespondence.lf v).q ^ (r + m * t) = ζ ^ (LocalCorrespondence.lf v).q ^ r := by
      intro t r
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show r + m * (t + 1) = m + (r + m * t) by ring, pow_add, pow_mul, hζ, ih]
    have h' : k % m = l % m := (ZMod.natCast_eq_natCast_iff' k l m).1 hkl
    conv_lhs => rw [← Nat.mod_add_div k m, hc]
    conv_rhs => rw [← Nat.mod_add_div l m, hc]
    rw [h']
  show ∃ k : ℕ, (k : ZMod m) = ((w.2.toAdd : ℤ) : ZMod m) ∧ _
  induction hw using Subgroup.closure_induction with
  | mem w h =>
    refine ⟨1, ?_, fun ζ hζ => ?_⟩
    · rw [h.1]; simp
    · rw [pow_one]; exact h.2 ζ m hm hζ
  | one => exact ⟨0, by simp, fun ζ _ => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, hxa⟩ := hx
    obtain ⟨b, hb, hyb⟩ := hy
    refine ⟨a + b, ?_, fun ζ hζ => ?_⟩
    · simp [ha, hb]
    · show x.1 (y.1 ζ) = _
      rw [hyb ζ hζ, map_pow, hxa ζ hζ, ← pow_mul, ← pow_add]
  | inv x _ hx =>
    obtain ⟨a, ha, hxa⟩ := hx
    refine ⟨a * (m - 1), ?_, fun ζ hζ => ?_⟩
    · have : ((m - 1 : ℕ) : ZMod m) = -1 := by
        rw [Nat.cast_sub hm, ZMod.natCast_self]; simp
      simp [ha, this]
    · show x.1⁻¹ ζ = _
      apply x.1.injective
      rw [show x.1 (x.1⁻¹ ζ) = ζ by simp, map_pow, hxa ζ hζ, ← pow_mul, ← pow_add]
      have := key (a + a * (m - 1)) 0 ζ hζ (by
        have : ((m - 1 : ℕ) : ZMod m) = -1 := by
          rw [Nat.cast_sub hm, ZMod.natCast_self]; simp
        simp [this])
      rw [this]; simp

theorem exists_pow {P : Ideal Zb} (hP : P.IsMaximal) (hv : P.under (𝓞 F) = v.asIdeal) (z : Zb) :
    ∃ m : ℕ, 0 < m ∧ z ^ (LocalCorrespondence.lf v).q ^ m - z ∈ P := by
  haveI := hP
  letI : Field (Zb ⧸ P) := Ideal.Quotient.field P
  letI : Field (𝓞 F ⧸ P.under (𝓞 F)) := by
    haveI : (P.under (𝓞 F)).IsMaximal := hv ▸ v.isMaximal
    exact Ideal.Quotient.field _
  haveI : Finite (𝓞 F ⧸ P.under (𝓞 F)) := by
    rw [hv]; exact Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  letI : Fintype (𝓞 F ⧸ P.under (𝓞 F)) := Fintype.ofFinite _
  set y := Ideal.Quotient.mk P z with hy
  have hi : IsIntegral (𝓞 F ⧸ P.under (𝓞 F)) y :=
    ((Algebra.IsIntegral.isIntegral (R := 𝓞 F) z).map (Ideal.Quotient.mkₐ (𝓞 F) P)).tower_top
  haveI := IntermediateField.adjoin.finiteDimensional hi
  set L := IntermediateField.adjoin (𝓞 F ⧸ P.under (𝓞 F)) {y}
  haveI : Finite L := Module.finite_of_finite (𝓞 F ⧸ P.under (𝓞 F))
  letI : Fintype L := Fintype.ofFinite _
  refine ⟨Module.finrank (𝓞 F ⧸ P.under (𝓞 F)) L, Module.finrank_pos, Ideal.Quotient.eq.1 ?_⟩
  have hc : Fintype.card L = (LocalCorrespondence.lf v).q ^ Module.finrank (𝓞 F ⧸ P.under (𝓞 F)) L := by
    rw [Module.card_eq_pow_finrank (K := 𝓞 F ⧸ P.under (𝓞 F))]
    congr 1
    rw [← Nat.card_eq_fintype_card]
    show _ = Ideal.absNorm v.asIdeal
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hv]
  have h := FiniteField.pow_card (⟨y, IntermediateField.mem_adjoin_simple_self _ y⟩ : L)
  rw [hc] at h
  rw [map_pow]
  exact congrArg Subtype.val h

theorem mem_inertia_of_weil_deg_zero {i : Qb →+* (LocalCorrespondence.lf v).Kb} (hi : RegularReciprocity.St.Over v i) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : ∀ z : Zb, z ∈ P ↔ sp (i z) < 1) {w : (LocalCorrespondence.lf v).W} (hw : LocalCorrespondence.LF.deg w = 0) {g : AbsGaloisRat} (hg : RegularReciprocity.St.IsWeilGroupImage i w g) :
    g ∈ Ine P := by
  have hv : P.under (𝓞 F) = v.asIdeal := by
    ext a; exact (h _).trans (sp_lt_one_iff_mem_asIdeal i hi a)
  show ∀ z : Zb, g • z - z ∈ P
  intro z
  obtain ⟨m, hm, hz⟩ := exists_pow hP hv z
  set Q := (LocalCorrespondence.lf v).q ^ m with hQ
  have hQ1 : 1 < Q := by
    have : 1 < (LocalCorrespondence.lf v).q := by
      show 1 < Ideal.absNorm v.asIdeal
      exact NumberField.HeightOneSpectrum.one_lt_absNorm v
    exact Nat.one_lt_pow hm.ne' this
  let f : Polynomial (LocalCorrespondence.lf v).Kb := Polynomial.X ^ Q - Polynomial.X
  have hf : f.Monic := (Polynomial.monic_X_pow Q).sub_of_left (by
    rw [Polynomial.degree_X_pow, Polynomial.degree_X]; exact_mod_cast hQ1)
  have hs : f.Splits := IsAlgClosed.splits f
  have he : f.eval (i z) = (f.roots.map fun ζ => i z - ζ).prod := by
    conv_lhs => rw [hs.eq_prod_roots_of_monic hf]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  have hsmall : sp (f.eval (i z)) < 1 := by
    have := (h _).1 hz
    simpa [f, hQ] using this
  rw [he] at hsmall
  have : ∃ ζ ∈ f.roots, sp (i z - ζ) < 1 := by
    by_contra hc
    push Not at hc
    revert hsmall hc
    generalize f.roots = M
    induction M using Multiset.induction with
    | empty => simp [sp, spectralNorm_one]
    | cons a M ih =>
      intro h1 h2
      rw [Multiset.map_cons, Multiset.prod_cons, sp, show spectralNorm _ _ (_ * _) = _ from extensionSpectralNorm_mul _ _] at h1
      refine ih ?_ (fun x hx => h2 x (Multiset.mem_cons_of_mem hx))
      have := h2 a (Multiset.mem_cons_self _ _)
      nlinarith [extensionSpectralNorm_nonneg (𝕂 := (LocalCorrespondence.lf v).K) (Multiset.map (fun ζ => i z - ζ) M).prod]
  obtain ⟨ζ, hζ, hn⟩ := this
  have hζ' : ζ ^ Q = ζ := by
    have := (Polynomial.mem_roots hf.ne_zero).1 hζ
    simpa [f, sub_eq_zero] using this
  obtain ⟨k, hk, hact⟩ := act_mu w m hm
  rw [hw, Int.cast_zero, ZMod.natCast_eq_zero_iff] at hk
  obtain ⟨t, rfl⟩ := hk
  have hfix : w.1.1 ζ = ζ := by
    rw [hact ζ hζ']
    clear hact
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hζ']
  refine (h _).2 ?_
  show sp (i (g (z : Qb) - (z : Qb))) < 1
  rw [map_sub, hg, show w.1.1 (i z) - i z = w.1.1 (i z - ζ) - (i z - ζ) by rw [map_sub, hfix]; ring]
  refine (extensionSpectralNorm_sub_le_max _ _).trans_lt (max_lt ?_ hn)
  show spectralNorm _ _ (w.1.1 (i z - ζ)) < 1
  rw [← spectralNorm_eq_of_equiv w.1.1]
  exact hn

theorem exists_artin_eq_unit_deg_zero {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (x : (v.adicCompletionIntegers F)ˣ) :
    ∃ u : (LocalCorrespondence.lf v).W, ((a (LocalCorrespondence.lf v) u : (LocalCorrespondence.lf v).Kˣ) : (LocalCorrespondence.lf v).K) = (x : v.adicCompletionIntegers F) ∧
      LocalCorrespondence.LF.deg u = 0 := by
  obtain ⟨u, hu⟩ := (ha (LocalCorrespondence.lf v)).1 (Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom x)
  refine ⟨u, by rw [hu]; rfl, ?_⟩
  have h1 := (ha (LocalCorrespondence.lf v)).2.1 u
  have h2 : ‖((x : v.adicCompletionIntegers F) : (LocalCorrespondence.lf v).K)‖ = 1 := by
    apply le_antisymm (Valued.toNormedField.norm_le_one_iff.2 x.1.2)
    have h3 : ‖((x⁻¹ : (v.adicCompletionIntegers F)ˣ) : (LocalCorrespondence.lf v).K)‖ ≤ 1 :=
      Valued.toNormedField.norm_le_one_iff.2 x⁻¹.1.2
    have h4 : ((x : v.adicCompletionIntegers F) : (LocalCorrespondence.lf v).K) * ((x⁻¹ : (v.adicCompletionIntegers F)ˣ) : (LocalCorrespondence.lf v).K) = 1 := by
      exact_mod_cast congrArg Subtype.val x.mul_inv
    have h5 := congrArg norm h4
    rw [norm_mul, norm_one] at h5
    nlinarith [norm_nonneg (((x : v.adicCompletionIntegers F) : (LocalCorrespondence.lf v).K))]
  rw [hu] at h1
  change ‖((x : v.adicCompletionIntegers F) : (LocalCorrespondence.lf v).K)‖ = _ at h1
  rw [h2] at h1
  have hq : 1 < (LocalCorrespondence.lf v).q := NumberField.HeightOneSpectrum.one_lt_absNorm v
  exact zpow_right_injective₀ (by positivity) (by exact_mod_cast hq.ne') (h1.symm.trans (zpow_zero _).symm)

end
end ArtinGaloisProofs.F10_two
