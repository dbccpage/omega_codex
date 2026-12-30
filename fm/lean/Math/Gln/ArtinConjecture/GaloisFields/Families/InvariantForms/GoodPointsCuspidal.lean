import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GaloisAction
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.InvariantPoints
set_option autoImplicit false
open scoped Classical NumberField
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.f7_71
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem finite_emb (v : RamanujanSelberg.Pl D.F) : Finite (Emb (D := D) v) := by
  have := D.nF
  exact Finite.of_injective (fun σ : Emb (D := D) v => σ.res) fun σ σ' h =>
    Subtype.ext (RingHom.ext fun x => WeilDeligneTheory.F.dense_ext σ.2 σ'.2 (fun a => RingHom.congr_fun h a) x)

theorem exists_emb (τ : D.F →+* Ql B.p) (v : RamanujanSelberg.Pl D.F) (h : Ind τ v) : ∃ σ : Emb (D := D) v, σ.res = τ := by
  have := D.nF
  obtain rfl : DefiniteUnitaryGroup.placeOfEmbedding₄ τ = v := HeightOneSpectrum.ext (Ideal.ext fun a => DefiniteUnitaryGroup.mem_embeddingIdeal_iff.trans (h a).symm)
  obtain ⟨t, ht, hx, -⟩ := DefiniteUnitaryGroup.ex_ext τ
  exact ⟨⟨t, ht⟩, RingHom.ext hx⟩

theorem m_zero (χ : Arith D) (hμ : IsOfFinOrder χ.μ) (τ : D.F →+* Ql B.p) : χ.m τ = 0 := by
  by_contra hm
  have := D.nF
  obtain ⟨v, hv, hI⟩ : ∃ v ∈ D.P, Ind τ v := by
    by_contra h
    push Not at h
    exact hm (χ.m0 τ h)
  obtain ⟨a, ha, hμa⟩ := hμ.exists_pow_eq_one
  obtain ⟨b, hb, hχb⟩ := (χ.fχ ⟨v, hv⟩).exists_pow_eq_one
  have hp : ((B.p : ℕ) : 𝓞 D.F) ∈ v.asIdeal := (hI _).2 (by simpa using DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := B.p))
  have hne : (1 + (B.p : ℕ) : 𝓞 D.F) ∉ v.asIdeal := fun h =>
    v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by simpa using sub_mem h hp) isUnit_one)
  have hval : Valued.v (algebraMap D.F (v.adicCompletion D.F) (1 + (B.p : ℕ) : 𝓞 D.F)) = 1 := by
    show Valued.v ((((1 + (B.p : ℕ) : 𝓞 D.F) : D.F)) : v.adicCompletion D.F) = 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact le_antisymm (v.valuation_le_one _) (not_lt.1 fun h => hne ((v.valuation_lt_one_iff_mem _).1 h))
  generalize hz : algebraMap D.F (v.adicCompletion D.F) (1 + (B.p : ℕ) : 𝓞 D.F) = z at hval
  have hz0 : z ≠ 0 := fun h => by simp [h] at hval
  let x : (v.adicCompletionIntegers D.F)ˣ :=
    ⟨⟨z, hval.le⟩, ⟨z⁻¹, by show Valued.v z⁻¹ ≤ 1; simp [hval]⟩, Subtype.ext (mul_inv_cancel₀ hz0),
      Subtype.ext (inv_mul_cancel₀ hz0)⟩
  have e := χ.eq ⟨v, hv⟩ x
  have := finite_emb (D := D) v
  let _ : Fintype (Emb (D := D) v) := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype] at e
  have hσ : ∀ σ : Emb (D := D) v, σ.1 z = ((1 + B.p : ℕ) : Ql B.p) := fun σ => by rw [← hz]; simp
  obtain ⟨σ0, hσ0⟩ := exists_emb τ v hI
  have e' := congrArg (fun y : Ql B.p => y ^ (a * b)) e
  simp only [mul_pow] at e'
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    show χ.μ (QuotientGroup.mk (atv ⟨v, hv⟩ x)) ^ (a * b) = 1 by
      rw [pow_mul, ← MonoidHom.pow_apply, hμa]; simp,
    show χ.χ ⟨v, hv⟩ x ^ (a * b) = 1 by
      rw [mul_comm a b, pow_mul, ← MonoidHom.pow_apply, hχb]; simp,
    Units.val_one, one_mul] at e'
  have hx : ((x : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) = z := rfl
  simp only [hx, hσ, zpow_neg, zpow_natCast, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, inv_pow,
    ← pow_mul] at e'
  have e2 : (1 + B.p) ^ ((∑ σ : Emb (D := D) v, χ.m σ.res) * (a * b)) = (1 : ℕ) := by
    have := inv_eq_one.1 e'.symm
    exact_mod_cast this
  have hlt : 1 < 1 + B.p := by have := (Fact.out : B.p.Prime).pos; omega
  have hsum : ∑ σ : Emb (D := D) v, χ.m σ.res = 0 :=
    ((Nat.mul_eq_zero.1 ((Nat.pow_eq_one.1 e2).resolve_left hlt.ne')).resolve_right (Nat.mul_pos ha hb).ne')
  exact hm (hσ0 ▸ (Finset.sum_eq_zero_iff.1 hsum σ0 (Finset.mem_univ _)))

theorem good_form (C : Cx D c H) (hC : C.FamilyComplexHypotheses) {n : ℕ} {χ : Arith D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} (hn : 1 ≤ n)
    (hlev : χ.Lev n) (hμ : IsOfFinOrder χ.μ) (hE : EvS χ n (f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n))))
    (hg : C.Good (f.comp (prT D c n))) : ∃ φ, IsForm n χ φ ∧ ArtinGalois.Aut.Sph φ ∧ IsInv φ ∧ EvF n χ φ f := by
  have ho : C.OccursInDegree D.β (f.comp (prT D c n)) := hg.2.1.1.2.1
  obtain ⟨S, hrk, descentField1, hsys, h1⟩ := hC.isoN n χ f hlev hμ hE ho
  have hr : S.r = 1 := by
    have h2 : ¬ 2 ≤ S.r := fun h2 => hg.2.2 (subset_closure (show _ ∈ C.EisensteinPointSet from by
      refine ⟨n, χ, f, hn, hμ, m_zero χ hμ, hE, ⟨S, h2, hrk, fun i => ?_, ?_⟩, ho, rfl⟩
      · obtain ⟨hs, ρ, hρ, hw⟩ := descentField1 i
        refine ⟨ρ, hρ, (hs.and hw).mono fun w h => ?_⟩
        obtain ⟨⟨b, hb⟩, h⟩ := h
        exact ⟨b, hb, fun P g hP hPw hg => h P g b hP hPw hg hb⟩
      · filter_upwards [hsys] with w ⟨a, ha, ha'⟩ hw'
        refine ⟨a, ha, fun j hj hjN => ?_⟩
        rw [← ha' j hj hjN]
        show f (T D c n ⟨w, hw'⟩ j) = f (dite _ _ _)
        rw [dif_pos hw']))

    rcases Nat.eq_zero_or_pos S.r with h0 | h0
    · exfalso
      have : IsEmpty (Fin S.r) := by rw [h0]; infer_instance
      have : S.rank = 0 := Finset.sum_of_isEmpty _
      have := hN0 (D := D)
      omega
    · omega
  obtain ⟨φ, hF, hS, hEF⟩ := h1 hr
  exact ⟨φ, hF, hS, inv_of_point hF hEF hg.2.1.2.1, hEF⟩

end ArtinGaloisProofs.f7_71
