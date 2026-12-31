import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
section
open NumberField Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.ml
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k K : Fld} [NumberField k] [NumberField K]

lemma chQ_unramified (y : Pt) (μ : y.Kˣ →* ℂˣ) (hμ : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := y.v) μ) {g : G} (hg : g ∈ y.W) :
    chQ y μ g = ((μ (SymplecticTransfer.unif y.v) : ℂˣ) : ℂ) ^ (-deg y.k y.P g) := by
  rw [chQ, subgroupExtendByZero_of_mem₂ _ hg]
  have e : ‖((weilReciprocityMap y ⟨g, hg⟩ : y.Kˣ) : y.K)‖ = SymplecticTransfer.qv y.v ^ (-(-deg y.k y.P g)) := by
    rw [neg_neg]; exact SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity y ⟨g, hg⟩)
  rw [hμ.val e, Units.val_zpow_eq_zpow_val]

def weilDegreeHom₆ (x : Pt) : x.W →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (deg x.k x.P a)
  map_one' := by
    have h := WeilDeligneTheory.weil.mul x 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    have h0 : deg x.k x.P 1 = 0 := by linarith
    simp [h0]
  map_mul' a b := by rw [← ofAdd_add]; congr 1; exact WeilDeligneTheory.weil.mul x a a.2 b b.2

lemma ind_unr {x y : Pt} (h : x.IsLocalExtension y) (hI : LocalInertiaGroup x.k x.P ≤ Gal y.k) (μ : y.Kˣ →* ℂˣ) (hμ : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := y.v) μ) :
    ∃ f : ℕ, 0 < f ∧ y.q = x.q ^ f ∧ ∀ g ∈ x.W, induceCharacter x.W y.W (chQ y μ) g =
      f * (if (f : ℤ) ∣ deg x.k x.P g then ((μ (SymplecticTransfer.unif y.v) : ℂˣ) : ℂ) ^ (-(deg x.k x.P g / f)) else 0) := by
  obtain ⟨hyW, f, f0, hq, hdeg, hfi, hidx⟩ := WeilDeligneTheory.weil.sub x y h
  refine ⟨f, f0, hq, fun g hg => ?_⟩
  have key : ∀ a ∈ x.W, chQ y μ a = if (f : ℤ) ∣ deg x.k x.P a then
      ((μ (SymplecticTransfer.unif y.v) : ℂˣ) : ℂ) ^ (-(deg x.k x.P a / f)) else 0 := by
    intro a ha
    by_cases hy : a ∈ y.W
    · rw [chQ_unramified y μ hμ hy, hdeg a hy, if_pos (dvd_mul_right _ _),
        Int.mul_ediv_cancel_left _ (by exact_mod_cast f0.ne')]
    · rw [chQ, subgroupExtendByZero_of_not_mem _ hy, if_neg]
      rintro ⟨m, hm⟩
      apply hy
      obtain ⟨hΦ, hΦd, -⟩ := WeilDeligneTheory.weil.phi y
      have hΦx : Phi y.k y.P ∈ x.W := by
        have := hΦ; rw [hyW] at this; exact (Subgroup.mem_inf.1 this).1
      have hdΦ : deg x.k x.P (Phi y.k y.P) = -f := by rw [hdeg _ hΦ, hΦd]; ring
      let a' : x.W := ⟨a, ha⟩ * ⟨Phi y.k y.P, hΦx⟩ ^ m
      have h0 : deg x.k x.P (a' : G) = 0 := by
        have e1 : weilDegreeHom₆ x a' = weilDegreeHom₆ x ⟨a, ha⟩ * (weilDegreeHom₆ x ⟨Phi y.k y.P, hΦx⟩) ^ m := by
          simp only [a', map_mul, map_zpow]
        have e2 := congrArg Multiplicative.toAdd e1
        rw [toAdd_mul, toAdd_zpow] at e2
        change deg x.k x.P a' = deg x.k x.P a + m • deg x.k x.P (Phi y.k y.P) at e2
        rw [e2, hm, hdΦ, smul_eq_mul]; ring
      have hII : (a' : G) ∈ LocalInertiaGroup x.k x.P := (WeilDeligneTheory.weil.ker x (a' : G) a'.2).1.1 h0
      have ha'y : (a' : G) ∈ y.W := by rw [hyW]; exact Subgroup.mem_inf.2 ⟨a'.2, hI hII⟩
      have : a = (a' : G) * Phi y.k y.P ^ (-m) := by simp [a']
      rw [this]; exact y.W.mul_mem ha'y (zpow_mem hΦ _)
  obtain ⟨T, _, r, hr⟩ := exists_reps x.W y.W hfi
  rw [induceCharacter_eq_sum hr _ (fun u _ hu a => reciprocityChar_conj y μ hu a) hg]
  have hc : ∀ τ, (r τ)⁻¹ * g * r τ ∈ x.W ∧ deg x.k x.P ((r τ)⁻¹ * g * r τ) = deg x.k x.P g := fun τ => by
    have hrx : r τ ∈ x.W := hr.mem τ
    refine ⟨mul_mem (mul_mem (inv_mem hrx) hg) hrx, ?_⟩
    have : weilDegreeHom₆ x ((⟨r τ, hrx⟩ : x.W)⁻¹ * ⟨g, hg⟩ * ⟨r τ, hrx⟩) = weilDegreeHom₆ x ⟨g, hg⟩ := by
      rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
    exact congrArg Multiplicative.toAdd this
  have h1 : (LocalInertiaGroup y.k y.P).relIndex (LocalInertiaGroup x.k x.P) = 1 := Subgroup.relIndex_eq_one.2 (fun a ha => Subgroup.mem_inf.2
      ⟨by rw [← h.2]; exact (Subgroup.mem_inf.1 ha).1, hI ha⟩)
  rw [Finset.sum_congr rfl fun τ _ => by rw [key _ (hc τ).1, (hc τ).2], Finset.sum_const, Finset.card_univ,
    hr.card, hidx, h1, one_mul, nsmul_eq_mul]

lemma deg_one (x : Pt) : deg x.k x.P 1 = 0 := congrArg Multiplicative.toAdd (weilDegreeHom₆ x).map_one

lemma exists_eulP_eq_expand (α : ℂ) (hα : α ≠ 0) (f : ℕ) (f0 : 0 < f) : ∃ t : Multiset ℂ, 0 ∉ t ∧
    AutomorphicTensorProduct.eulerPolynomial₂ t = expand ℂ f (AutomorphicTensorProduct.eulerPolynomial₂ {α}) ∧
    ∀ d : ℤ, (t.map (· ^ (-d))).sum = f * (if (f : ℤ) ∣ d then α ^ (-(d / f)) else 0) := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α f0
  have hβ0 : β ≠ 0 := by rintro rfl; exact hα (by rw [← hβ, zero_pow f0.ne'])
  have hζ := Complex.isPrimitiveRoot_exp f f0.ne'
  refine ⟨(Finset.range f).val.map (fun j => β * Complex.exp (2 * Real.pi * Complex.I / f) ^ j), ?_, ?_, fun d => ?_⟩
  · simp only [Multiset.mem_map]
    rintro ⟨j, -, hj⟩
    exact mul_ne_zero hβ0 (pow_ne_zero _ (hζ.ne_zero f0.ne')) hj
  · rw [AutomorphicTensorProduct.eulerPolynomial₂, AutomorphicTensorProduct.eulerPolynomial₂, Multiset.map_map, Multiset.map_singleton, Multiset.prod_singleton]
    change ∏ j ∈ Finset.range f, (1 - C (β * Complex.exp (2 * Real.pi * Complex.I / f) ^ j) * X) = _
    rw [BaseChangeAndInduction.Ai.prod_root hζ f0, hβ]
    simp
  · rw [Multiset.map_map]
    change ∑ j ∈ Finset.range f, (β * Complex.exp (2 * Real.pi * Complex.I / f) ^ j) ^ (-d) = _
    generalize Complex.exp (2 * Real.pi * Complex.I / f) = ζ at hζ
    have e : ∀ j : ℕ, (β * ζ ^ j) ^ (-d) = β ^ (-d) * (ζ ^ (-d)) ^ j := fun j => by
      rw [mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (j : ℤ)]
    simp_rw [e]
    rw [← Finset.mul_sum]
    by_cases hd : (f : ℤ) ∣ d
    · obtain ⟨m, rfl⟩ := hd
      have h1 : ζ ^ (-(↑f * m)) = 1 := (hζ.zpow_eq_one_iff_dvd _).2 ⟨-m, by ring⟩
      rw [if_pos ⟨m, rfl⟩, h1, Int.mul_ediv_cancel_left _ (by exact_mod_cast f0.ne'), ← hβ]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← zpow_natCast, ← zpow_mul, neg_mul_eq_mul_neg, mul_comm]
    · rw [if_neg hd, mul_zero]
      have h1 : ζ ^ (-d) ≠ 1 := fun h => hd (by simpa using (hζ.zpow_eq_one_iff_dvd _).1 h)
      have h2 : (ζ ^ (-d)) ^ f = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
      have := geom_sum_mul (ζ ^ (-d)) f
      rw [h2, sub_self] at this
      rw [(mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1), mul_zero]

lemma eulerPoly_finset_sum {ι : Type} (V : Finset ι) (t : ι → Multiset ℂ) : AutomorphicTensorProduct.eulerPolynomial₂ (∑ w ∈ V, t w) = ∏ w ∈ V, AutomorphicTensorProduct.eulerPolynomial₂ (t w) := by
  induction V using Finset.induction_on with
  | empty => simp [AutomorphicTensorProduct.eulerPolynomial₂]
  | insert a V ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]; simp [AutomorphicTensorProduct.eulerPolynomial₂, Multiset.map_add]

lemma sum_map_finset_sum {ι : Type} (V : Finset ι) (t : ι → Multiset ℂ) (F : ℂ → ℂ) :
    ((∑ w ∈ V, t w).map F).sum = ∑ w ∈ V, ((t w).map F).sum := by
  induction V using Finset.induction_on with
  | empty => simp
  | insert a V ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [Multiset.map_add]

lemma off_ne {n : ℕ} (hn : n ≠ 0) {P : Ideal Zb} (hP : P.IsMaximal) (o : Off n.primeFactors P) : (n : Zb) ∉ P := by
  intro h
  have := hP
  obtain ⟨p, pp, hp⟩ := exists_prime_under P
  have hdvd : p ∣ n := by
    by_contra hd
    obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd pp).2 hd)
    apply hP.ne_top
    rw [Ideal.eq_top_iff_one]
    have : ((a * p + b * n : ℤ) : Zb) ∈ P := by
      push_cast; exact P.add_mem (P.mul_mem_left _ hp) (P.mul_mem_left _ h)
    rwa [e, Int.cast_one] at this
  exact o p (Nat.mem_primeFactors.2 ⟨pp, hdvd, hn⟩) pp hp
end LocalLanglandsCorrespondence.ml
end
end
section
open NumberField Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.ml
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL
variable {k : Fld} [NumberField k]

lemma eul_term (c : UnitaryHeckeCharacterOver k) (P : Ideal Zb) (hP : P.IsMaximal) {s : G} (hsk : s ∈ Gal k) {w : AutomorphicTensorProduct.Pl c.K}
    (hsu : (s • P).under (𝓞 c.K) = w.asIdeal) (hUr : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (c.χ.loc w))
    (hI : LocalInertiaGroup k (s • P) ≤ Gal c.K) : ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = expand ℂ (AutomorphicTensorProduct.fd c.le w) (AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.sat (c.χ.cusp.loc w))) ∧ ∀ g ∈ (PolarisedDeformation.pt k P hP).W,
        restrictConjCharacter (PolarisedDeformation.pt k P hP).W s⁻¹ (induceCharacter (WW k (s • P)) (WW c.K (s • P)) (hq c.χ (s • P))) g =
          (t.map (· ^ (-deg k P g))).sum := by
  have hQ := WeilDeligneTheory.max_smul s hP
  have hyv : (PolarisedDeformation.pt c.K (s • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext hsu
  subst hyv
  obtain ⟨f, f0, hq', hind⟩ := ind_unr (x := PolarisedDeformation.pt k (s • P) hQ) (y := PolarisedDeformation.pt c.K (s • P) hQ) ⟨c.le, rfl⟩ hI _ hUr
  have hfd : AutomorphicTensorProduct.fd c.le (PolarisedDeformation.pt c.K (s • P) hQ).v = f := by
    have p1 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k (s • P) hQ)
    have p2 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt c.K (s • P) hQ)
    rw [AutomorphicTensorProduct.fd, PolarisedDeformation.ka.under_place_point c.le _ hQ]
    have := Nat.log_pow p1.2.2.1 f
    rw [← hq', p1.2.2.2, p2.2.2.2] at this
    exact this
  obtain ⟨t, t0, te, tsum⟩ := exists_eulP_eq_expand _ (c.χ.loc (PolarisedDeformation.pt c.K (s • P) hQ).v (SymplecticTransfer.unif _)).ne_zero f f0
  refine ⟨t, t0, ?_, fun g hg => ?_⟩
  · rw [hfd, PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton c.χ hUr, te]
  · rw [restrictConjCharacter_of_mem hg, inv_inv, hq_eq c.χ hQ]
    have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) s (s * g * s⁻¹) hsk
    have hg' : s * g * s⁻¹ ∈ (PolarisedDeformation.pt k (s • P) hQ).W := hc.1.2 (by simpa [mul_assoc] using hg)
    have hdg : deg (PolarisedDeformation.pt k (s • P) hQ).k (PolarisedDeformation.pt k (s • P) hQ).P (s * g * s⁻¹) =
        deg (PolarisedDeformation.pt k P hP).k (PolarisedDeformation.pt k P hP).P g := by
      refine hc.2.trans ?_; simp [mul_assoc]
    refine (hind _ hg').trans ?_
    rw [hdg]
    exact (tsum _).symm

theorem _root_.LocalLanglandsCorrespondence.mEul (_A : GaloisWeilCharacterProperties) : InducedEulerFactors := by
  intro k _ c
  obtain ⟨B1, hB1⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (k := c.K) (LocalCoefficients.BaseChangeRankOne.unr_ae c.χ)
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite c.K
  refine ⟨B1 ∪ n.primeFactors, fun P hP o => ?_⟩
  have o1 : Off B1 P := fun p hp => o p (Finset.mem_union_left _ hp)
  have o2 : Off n.primeFactors P := fun p hp => o p (Finset.mem_union_right _ hp)
  obtain ⟨s, hs, e⟩ := decomp c P hP
  have data : ∀ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = expand ℂ (AutomorphicTensorProduct.fd c.le w) (AutomorphicTensorProduct.eulerPolynomial₂ (AutomorphicTensorProduct.sat (c.χ.cusp.loc w))) ∧ ∀ g ∈ (PolarisedDeformation.pt k P hP).W,
        restrictConjCharacter (PolarisedDeformation.pt k P hP).W (s w)⁻¹ (induceCharacter (WW k (s w • P)) (WW c.K (s w • P)) (hq c.χ (s w • P))) g =
          (t.map (· ^ (-deg k P g))).sum := fun w hw => by
    obtain ⟨hsk, hsu⟩ := hs w hw
    have hQ := WeilDeligneTheory.max_smul (s w) hP
    have hyv : (PolarisedDeformation.pt c.K (s w • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext hsu
    have hUr := hB1 _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o1)
    rw [hyv] at hUr
    exact eul_term c P hP hsk hsu hUr fun a ha => hn _ (off_ne n0 hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o2)) (Subgroup.mem_inf.1 ha).1
  choose! t ht using data
  have tr : ∀ g ∈ (PolarisedDeformation.pt k P hP).W, c.R P g =
      ((∑ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, t w).map (· ^ (-deg k P g))).sum := fun g hg => by
    rw [e, Finset.sum_apply, sum_map_finset_sum]
    exact Finset.sum_congr rfl fun w hw => (ht w hw).2.2 g hg
  refine ⟨∑ w ∈ BaseChangeAndInduction.ov c.le (PolarisedDeformation.pt k P hP).v, t w, fun h0 => ?_, ?_, ?_, tr⟩
  · obtain ⟨w, hw, h⟩ := Multiset.mem_sum.1 h0
    exact (ht w hw).1 h
  · have h1 := tr 1 (one_mem _)
    rw [R_one c P hP, show deg k P 1 = 0 from deg_one (PolarisedDeformation.pt k P hP)] at h1
    simp only [neg_zero, zpow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  · rw [eulerPoly_finset_sum]
    exact Finset.prod_congr rfl fun w hw => (ht w hw).2.1
end LocalLanglandsCorrespondence.ml
end
end
