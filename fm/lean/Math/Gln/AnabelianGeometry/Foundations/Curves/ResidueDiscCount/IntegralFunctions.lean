import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.WholeDisc
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.NormReduction
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.Part02
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.PolynomialRoots
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.FiniteFibres
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_aeval_eq_pow_rootMultiplicity_mul {K L : Type} [Field K] [Field L] [Algebra K L] (u : L) (z : K) (G : Polynomial K) (hG : G ≠ 0) :
    ∃ G' : Polynomial K, G'.eval z ≠ 0 ∧ aeval u G = (u - algebraMap K L z) ^ G.rootMultiplicity z * aeval u G' := by
  obtain ⟨G', hG1, hG2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG z
  refine ⟨G', fun h => hG2 (dvd_iff_isRoot.2 h), ?_⟩
  conv_lhs => rw [hG1]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C]

theorem exists_mul_aeval_eq_zpow_rootMultiplicity_sub_mul {K L : Type} [Field K] [Field L] [Algebra K L] {u N : L} {z : K} (hx : u - algebraMap K L z ≠ 0)
    (G D : Polynomial K) (hG : G ≠ 0) (hD : D ≠ 0) (h : N * aeval u D = aeval u G) :
    ∃ G' D' : Polynomial K, G'.eval z ≠ 0 ∧ D'.eval z ≠ 0 ∧
      N * aeval u D' = (u - algebraMap K L z) ^ ((G.rootMultiplicity z : ℤ) - D.rootMultiplicity z) * aeval u G' := by
  obtain ⟨G', hG', eG⟩ := exists_aeval_eq_pow_rootMultiplicity_mul u z G hG
  obtain ⟨D', hD', eD⟩ := exists_aeval_eq_pow_rootMultiplicity_mul u z D hD
  refine ⟨G', D', hG', hD', ?_⟩
  rw [eG, eD] at h
  rw [zpow_sub₀ hx, zpow_natCast, zpow_natCast]
  field_simp
  linear_combination h

theorem divisor_sum_eq_rootMultiplicity_sub {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (hF : IsFunField Ω F) {u : F} (hu : Transcendental Ω u) {f : F} {E : HDiv Ω F}
    (hD : ArtinSchreierPicard.IsPrincipalDivisorOf f E) (G D : Polynomial Ω) (hG : G ≠ 0) (hDn : D ≠ 0)
    (h : algebraMap Ω⟮u⟯ F (Algebra.norm Ω⟮u⟯ f) * aeval u D = aeval u G) (z : Ω) :
    (E.sum fun Q m => if ArtinSchreierPicard.Val Q u z then m else 0) = (G.rootMultiplicity z : ℤ) - D.rootMultiplicity z := by
  have hx : u - algebraMap Ω F z ≠ 0 := fun h0 =>
    hu ⟨X - C z, X_sub_C_ne_zero z, by rw [map_sub, aeval_X, aeval_C, h0]⟩
  obtain ⟨G', D', hG', hD', e⟩ := exists_mul_aeval_eq_zpow_rootMultiplicity_sub_mul hx G D hG hDn h
  exact (orderOfNormAtPoint_holds l Ω κ F b u f E z _ G' D' hF hu hD hG' hD' e).symm

theorem residue_divisor_sum_eq_rootMultiplicity_sub {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (hF : IsFunField K L)
    {s : L} (hs : Transcendental K s) (hsep : Algebra.IsSeparable K⟮s⟯ L) {f : L} {E : HDiv K L}
    (hD : ArtinSchreierPicard.IsPrincipalDivisorOf f E) (G D : Polynomial K) (hG : G ≠ 0) (hDn : D ≠ 0)
    (h : algebraMap K⟮s⟯ L (Algebra.norm K⟮s⟯ f) * aeval s D = aeval s G) (z : K) :
    (E.sum fun Q m => if ArtinSchreierPicard.Val Q s z then m else 0) = (G.rootMultiplicity z : ℤ) - D.rootMultiplicity z := by
  have hx : s - algebraMap K L z ≠ 0 := fun h0 =>
    hs ⟨X - C z, X_sub_C_ne_zero z, by rw [map_sub, aeval_X, aeval_C, h0]⟩
  obtain ⟨G', D', hG', hD', e⟩ := exists_mul_aeval_eq_zpow_rootMultiplicity_sub_mul hx G D hG hDn h
  exact (orderOfNormSeparable_holds K L s f E z _ G' D' hF hs hsep hD hG' hD' e).symm

theorem divisor_sum_disc_eq_card_roots {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    (b : ConstantFieldWithResidueMap l Ω κ) (u : F) (E : HDiv Ω F) (c : b.O) (G D : Polynomial Ω)
    (hord : ∀ z, (E.sum fun Q m => if ArtinSchreierPicard.Val Q u z then m else 0) = (G.rootMultiplicity z : ℤ) - D.rootMultiplicity z)
    (hDd : ∀ z, ‖b.j (z - c.1)‖ < 1 → D.rootMultiplicity z = 0) :
    (E.sum fun Q m => if ∃ z : b.O, ArtinSchreierPicard.Val Q u z.1 ∧ b.r z = b.r c then m else 0) =
      ((G.roots.filter (fun z => ‖b.j (z - c.1)‖ < 1)).card : ℤ) := by
  set inD : Ω → Prop := fun z => ‖b.j (z - c.1)‖ < 1 with hinD
  have hdisc : ∀ Q : HPlace Ω F, (∃ z : b.O, ArtinSchreierPicard.Val Q u z.1 ∧ b.r z = b.r c) ↔ ∃ z : Ω, ArtinSchreierPicard.Val Q u z ∧ inD z := by
    intro Q; constructor
    · rintro ⟨z, hz, hzc⟩; exact ⟨z.1, hz, (norm_sub_lt_one_iff_residue_eq_key b z.1 c).2 ⟨z.2, hzc⟩⟩
    · rintro ⟨z, hz, hzD⟩
      obtain ⟨hzO, hzc⟩ := (norm_sub_lt_one_iff_residue_eq_key b z c).1 hzD
      exact ⟨⟨z, hzO⟩, hz, hzc⟩
  let v : HPlace Ω F → Ω := fun Q => if h : ∃ z, ArtinSchreierPicard.Val Q u z then h.choose else 0
  have hv : ∀ Q z, ArtinSchreierPicard.Val Q u z → v Q = z := by
    intro Q z hz
    have h : ∃ z, ArtinSchreierPicard.Val Q u z := ⟨z, hz⟩
    simp only [v, dif_pos h]
    exact place_val_unique h.choose_spec hz
  set S := E.support.filter (fun Q => ∃ z, ArtinSchreierPicard.Val Q u z ∧ inD z) with hS
  set T := S.image v ∪ (G.roots.filter inD).toFinset with hT
  have hTD : ∀ z ∈ T, inD z := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨-, z', hz', hzD⟩ := Finset.mem_filter.1 hQ
      rw [hv Q z' hz']; exact hzD
    · exact (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 h)).2
  have step1 : (E.sum fun Q m => if ∃ z : b.O, ArtinSchreierPicard.Val Q u z.1 ∧ b.r z = b.r c then m else 0) = ∑ Q ∈ S, E Q := by
    unfold Finsupp.sum
    rw [hS, Finset.sum_filter]
    exact Finset.sum_congr rfl fun Q _ => if_congr (hdisc Q) rfl rfl
  have step2 : ∑ Q ∈ S, E Q = ∑ z ∈ T, ∑ Q ∈ S with v Q = z, E Q :=
    (Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_union_left _ (Finset.mem_image_of_mem v hQ)) _).symm
  have step3 : ∀ z ∈ T, ∑ Q ∈ S with v Q = z, E Q = (G.rootMultiplicity z : ℤ) := by
    intro z hz
    have h := hord z
    rw [hDd z (hTD z hz), Nat.cast_zero, sub_zero] at h
    rw [← h]
    unfold Finsupp.sum
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext Q
    simp only [hS, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hQ, z', hz', -⟩, hvz⟩
      refine ⟨hQ, ?_⟩; rw [← hvz, hv Q z' hz']; exact hz'
    · rintro ⟨hQ, hz'⟩
      exact ⟨⟨hQ, z, hz', hTD z hz⟩, hv Q z hz'⟩
  rw [step1, step2, Finset.sum_congr rfl step3]
  have hsub : (G.roots.filter inD).toFinset ⊆ T := Finset.subset_union_right
  rw [← Multiset.toFinset_sum_count_eq (G.roots.filter inD), Nat.cast_sum]
  rw [Finset.sum_subset hsub (fun z hzT hz => by
    rw [Multiset.mem_toFinset] at hz
    simp only [Nat.cast_eq_zero]
    exact Multiset.count_eq_zero.2 hz)]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Multiset.count_filter_of_pos (hTD z hz), count_roots]

theorem rootMultiplicity_finset_prod {K ι : Type} [Field K] (z : K) (s : Finset ι) (f : ι → Polynomial K) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).rootMultiplicity z = ∑ i ∈ s, (f i).rootMultiplicity z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, rootMultiplicity_mul, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    exact mul_ne_zero (hf j (Finset.mem_insert_self j s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem divisor_sum_disc_eq_sum_reduced_divisors (hND : NoDefect₂) (h1 : M1) {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F]
    [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (hsep : ∀ i, Algebra.IsSeparable κ⟮M.red i M.t⟯ (M.Fb i)) (a : F)
    (ha : a ∈ IntegralOverChart b M.t) (E : HDiv Ω F) (E' : ∀ i, HDiv κ (M.Fb i)) (c : b.O) (hD : ArtinSchreierPicard.IsPrincipalDivisorOf a E)
    (hD' : ∀ i, ArtinSchreierPicard.IsPrincipalDivisorOf (M.red i a) (E' i)) :
    (E.sum fun Q m => if ∃ z : b.O, ArtinSchreierPicard.Val Q M.t z.1 ∧ b.r z = b.r c then m else 0) =
      ∑ i, (E' i).sum fun W m => if ArtinSchreierPicard.Val W (M.red i M.t) (b.r c) then m else 0 := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  haveI : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨g, d, hd, hN, gi, hi, hgi, hprod⟩ := normReductionWithDenominator_of_noDefect hND h1 l Ω κ F b M M.t (Or.inl rfl) a ha
  haveI : ∀ i, FiniteDimensional κ⟮M.red i M.t⟯ (M.Fb i) := fun i =>
    FunctionFieldTranscendence.fd (M.rd i).1.1 (M.rd i).1.2.1.choose_spec.1 (M.rd i).1.2.1.choose_spec.2 (transcendental_red_parameter M i)
  rw [eval_integer_eq_aeval_map, eval_integer_eq_aeval_map] at hN
  have hgi0 : ∀ i, gi i ≠ 0 := by
    intro i h0
    have h2 := (hgi i).2
    rw [h0, map_zero] at h2
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 := (algebraMap κ⟮M.red i M.t⟯ (M.Fb i)).injective (h3.trans (map_zero _).symm)
      rw [Algebra.norm_eq_zero_iff] at h4
      exact (hD' i).1 h4
    · exact transcendental_red_parameter M i ⟨hi i, (hgi i).1, h3⟩
  have hgr : g.map b.r ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (Finset.prod_ne_zero_iff.2 fun i _ => hgi0 i) hprod.symm
  have hG : g.map b.O.subtype ≠ 0 := by
    intro h0
    have : g = 0 := Polynomial.map_injective _ (fun x y h => Subtype.ext h) (by rw [h0, Polynomial.map_zero])
    rw [this, Polynomial.map_zero] at hgr; exact hgr rfl
  have hDn : d.map b.O.subtype ≠ 0 := by
    intro h0
    have : d = 0 := Polynomial.map_injective _ (fun x y h => Subtype.ext h) (by rw [h0, Polynomial.map_zero])
    rw [this, Polynomial.map_zero] at hd; exact zero_ne_one hd
  have hord := divisor_sum_eq_rootMultiplicity_sub b M.ff.1 M.ff.2.1 hD _ _ hG hDn hN
  have hDd : ∀ z, ‖b.j (z - c.1)‖ < 1 → (d.map b.O.subtype).rootMultiplicity z = 0 := by
    intro z hz
    have hR := residueDiscRootCount_holds l Ω κ b d c (by rw [hd]; exact one_ne_zero)
    rw [hd, ← C_1, rootMultiplicity_C] at hR
    have h0 := Multiset.card_eq_zero.1 hR.symm
    have := congrArg (Multiset.count z) h0
    rw [Multiset.count_filter_of_pos (p := fun z => ‖b.j (z - c.1)‖ < 1) hz, count_roots, Multiset.count_zero] at this
    exact this
  rw [divisor_sum_disc_eq_card_roots b M.t E c _ _ hord hDd, ← residueDiscRootCount_holds l Ω κ b g c hgr]
  have hres : ∀ i, ((E' i).sum fun W m => if ArtinSchreierPicard.Val W (M.red i M.t) (b.r c) then m else 0) =
      ((gi i).rootMultiplicity (b.r c) : ℤ) - (hi i).rootMultiplicity (b.r c) := fun i =>
    residue_divisor_sum_eq_rootMultiplicity_sub (M.rd i).1 (transcendental_red_parameter M i) (hsep i) (hD' i) (gi i) (hi i) (hgi0 i) (hgi i).1 (hgi i).2 (b.r c)
  rw [Finset.sum_congr rfl fun i _ => hres i, Finset.sum_sub_distrib]
  have hp := congrArg (fun p => p.rootMultiplicity (b.r c)) hprod
  rw [rootMultiplicity_mul (by rw [hprod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hgi0 i),
    rootMultiplicity_finset_prod _ _ _ (fun i _ => (hgi i).1), rootMultiplicity_finset_prod _ _ _ (fun i _ => hgi0 i)] at hp
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← hp]
  push_cast; ring

end PadicSections.G.LocalCurveModels
