import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.PrimeStep
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescendedBaseChange
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob Ql)
open ArtinGalois.Data (CycExt IndRep)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ}

theorem good_desc (hη : A.Ari η) {K : Fld} [NumberField K] (hK : A.Mid K) {φ : RamanujanSelberg.G K D.N → ℂ}
    (h : DescentsExistUnique.Good A η K φ) : A.IsDescE η K φ := by
  refine ⟨h.1.1, fun w hw => ?_, ?_⟩
  · obtain ⟨a, ψ, hψ, hne, ha⟩ := (h.2 w hw).1
    exact ⟨h.1.2, ψ, hψ, hne, a, ha⟩
  · refine ArtinGaloisProofs.b1_b91.off_ev {B.p} fun Q hQ o P f a hP hf ha => ?_
    have hw : (B.p : 𝓞 K) ∉ (TotallyRealModularity.pl K Q hQ).asIdeal := fun hm =>
      o B.p (Finset.mem_singleton_self _) B.fp.out (by simpa using (show (B.p : 𝓞 K) ∈ Q.under (𝓞 K) from hm))
    obtain ⟨h1, h2⟩ := (h.2 _ hw).2 P f a hP hf ⟨φ, self_mem_span_of_spherical h.1.1 h.1.2, h.1.1.ne, ha⟩
    refine ⟨h1, h2.trans ?_⟩
    show (ir A η (f⁻¹ ^ _)).val.charpolyRev = _
    rw [inducedRep_pow A hη (inv_mem (gal_anti (mid_le A hK) hf.1)), Units.val_pow_eq_pow_val]
    rfl

theorem baseChange_trans₄ {K X E : Fld} [NumberField K] [NumberField X] [NumberField E] (h1 : K ≤ X) (h2 : X ≤ E) {n : ℕ}
    {φ : RamanujanSelberg.G K n → ℂ} {φ1 : RamanujanSelberg.G X n → ℂ} {φ2 : RamanujanSelberg.G E n → ℂ} (b1 : IsCuspidalBaseChange₃ φ φ1) (b2 : IsCuspidalBaseChange₃ φ1 φ2) : IsCuspidalBaseChange₃ φ φ2 := by
  refine ⟨b1.1, b2.2.1, b1.2.2.1, b2.2.2.2.1, ?_⟩
  obtain ⟨S1, hS1⟩ := ArtinGaloisProofs.b1_b91.ev_off b1.2.2.2.2
  obtain ⟨S2, hS2⟩ := ArtinGaloisProofs.b1_b91.ev_off b2.2.2.2.2
  refine ArtinGaloisProofs.b1_b91.off_ev (S1 ∪ S2) fun P hP o w f a ho ha => ?_
  obtain ⟨Q, hQ, hQw, hq⟩ := exists_lies_of_liesOverWithResidueDegree ho
  haveI := hQ.1
  have o' : AutomorphyLiftingStatement.Off (S1 ∪ S2) Q := fun q hq hqp hm => by
    have h1 : (q : 𝓞 E) ∈ Q.under (𝓞 E) := by simpa using hm
    rw [hQ.2] at h1
    exact o q hq hqp (by simpa using (show (q : 𝓞 E) ∈ P.under (𝓞 E) from h1))
  obtain ⟨f1, -, e1⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h1 Q
  obtain ⟨f2, -, e2⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h2 Q
  rw [eq_place_of_lies hQw] at ha
  have s1 := hS1 Q hQ.1 (fun q hq => o' q (Finset.mem_union_left _ hq)) _ _ a (liesOverWithResidueDegree_pl hQ.1 e1) ha
  have s2 := hS2 Q hQ.1 (fun q hq => o' q (Finset.mem_union_right _ hq)) _ _ _ (liesOverWithResidueDegree_pl hQ.1 e2) s1
  have ef : f = f1 * f2 := Nat.pow_right_injective (WeilDeligneTheory.one_lt_residueCard₁₃ K Q)
    (show GaloisComparison.qq K Q ^ f = GaloisComparison.qq K Q ^ (f1 * f2) by rw [← hq, e2, e1, ← pow_mul])
  rw [show ArtinGaloisProofs.b1_b91.pl E Q hQ.1 = ArtinGaloisProofs.b1_b91.pl E P hP from (eq_place_of_lies hQ).symm] at s2
  rw [Multiset.map_map] at s2
  rw [ef]
  simp only [Function.comp_def, ← pow_mul] at s2
  exact s2

theorem baseChange_of_descents_same_field (I : AutomorphicInputs) (hu : ∀ (X : Fld) [NumberField X], A.Mid X → ∀ φ φ', A.IsDescE η X φ → A.IsDescE η X φ' →
      ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') {K : Fld} [NumberField K] (hK : A.Mid K) {φ φ' : RamanujanSelberg.G K D.N → ℂ}
    (hφ : A.IsDescE η K φ) (hφ' : A.IsDescE η K φ') : IsCuspidalBaseChange₃ φ φ' := by
  refine ⟨hφ.1, hφ'.1, sph_of A hφ, sph_of A hφ', ?_⟩
  filter_upwards [eventually_satake_of_span_eq (n := D.N) B.fp.out.pos I.smo hφ.1 (sph_of A hφ) hφ'.1 (sph_of A hφ') (hu K hK φ φ' hφ hφ')]
    with w' h w f a ho ha
  obtain ⟨P, hP', hP, hq⟩ := exists_lies_of_liesOverWithResidueDegree ho
  haveI := hP.1
  have ew : w' = w := (eq_place_of_lies hP').trans (eq_place_of_lies hP).symm
  have ef : f = 1 := Nat.pow_right_injective (WeilDeligneTheory.one_lt_residueCard₁₃ K P) (show GaloisComparison.qq K P ^ f = GaloisComparison.qq K P ^ 1 by rw [← hq, pow_one])
  subst ew ef
  rw [show a.map (· ^ 1) = a by simp]
  exact h a ha

theorem baseChange_of_cyclic_extension (I : AutomorphicInputs) (hu : ∀ (X : Fld) [NumberField X], A.Mid X → ∀ φ φ', A.IsDescE η X φ → A.IsDescE η X φ' →
      ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ')
    (hd : ∀ (X : Fld) [NumberField X], A.Mid X → ∃ φ : RamanujanSelberg.G X D.N → ℂ, A.IsDescE η X φ) (hη : A.Ari η) :
    ∀ (e : ℕ) (K K' : Fld) [NumberField K] [NumberField K'], CycExt e K K' → A.Mid K → A.Mid K' →
      ∀ (φ : RamanujanSelberg.G K D.N → ℂ) (φ' : RamanujanSelberg.G K' D.N → ℂ), A.IsDescE η K φ → A.IsDescE η K' φ' → IsCuspidalBaseChange₃ φ φ' := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro K K' i1 i2 hc hK hK' φ φ' hφ hφ'
    rcases eq_or_ne e 1 with rfl | he1
    · obtain rfl := cyc_one hc
      exact baseChange_of_descents_same_field A I hu hK hφ hφ'
    obtain ⟨l, hl, m, rfl⟩ := Nat.exists_prime_and_dvd he1
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exfalso
        have h := hc.2.2.1
        rw [mul_zero, zero_mul] at h
        exact (Module.finrank_pos (R := ℚ) (M := K')).ne' h
      · exact h
    obtain ⟨X, hXE, h1, h2⟩ := split_cyc hm hl.pos hc
    haveI := h1.2.1
    haveI := nf_of_fd X
    have hX : A.Mid X := mid_between A hK hK' h1.1 hXE
    obtain ⟨φ1, hφ1⟩ := hd X hX
    exact baseChange_trans₄ h1.1 h2.1 (baseChange_of_prime_degree A I hu hη hl h1 hK hX hφ hφ1)
      (ih m (lt_mul_of_one_lt_left hm hl.one_lt) X K' h2 hX hK' φ1 φ' hφ1 hφ')

theorem reach_le {K K' : Fld} (h : Reach K K') : K ≤ K' := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => obtain ⟨e, he⟩ := hs; exact ih.trans he.1

theorem bcw [CanP] (I : AutomorphicInputs) (hd : DescentsExistUnique.QuadraticDescentExists) (hu : DescentsExistUnique.DescentUniqueUpToSpan) : DescentsExistUnique.DescentsAreBaseChanges := by
  intro B D A η hη
  have hd' : ∀ (X : Fld) [NumberField X], A.Mid X → ∃ φ : RamanujanSelberg.G X D.N → ℂ, A.IsDescE η X φ := fun X _ hX =>
    let ⟨φ, h⟩ := hd B D A η hη X hX
    ⟨φ, good_desc A hη hX h⟩
  have hu' : ∀ (X : Fld) [NumberField X], A.Mid X → ∀ φ φ', A.IsDescE η X φ → A.IsDescE η X φ' →
      ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ' := fun X _ hX => hu B D A η hη X hX
  intro K K' i1 i2 φ φ' hr hK hK' hφ hφ'
  revert i1 φ
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => intro i1 φ hφ; exact baseChange_of_descents_same_field A I hu' hK' hφ hφ'
  | head hs hr ih =>
    rename_i K X
    intro i1 φ hφ
    obtain ⟨e, he⟩ := hs
    haveI := fd_le (reach_le hr)
    haveI := nf_of_fd X
    have hX : A.Mid X := mid_between A hK hK' he.1 (reach_le hr)
    obtain ⟨φ1, hφ1⟩ := hd' X hX
    exact baseChange_trans₄ he.1 (reach_le hr) (baseChange_of_cyclic_extension A I hu' hd' hη e K X he hK hX φ φ1 hφ hφ1) (ih hX φ1 hφ1)

end ArtinGaloisProofs.DescendedBaseChange

theorem ArtinGalois.Fam.DescentsExistUnique.descentBaseChangeReduction_holds : ArtinGalois.Fam.DescentsExistUnique.DescentBaseChangeReduction := by
  unfold ArtinGalois.Fam.DescentsExistUnique.DescentBaseChangeReduction
  exact fun I _ hd hu => ArtinGaloisProofs.DescendedBaseChange.bcw I hd hu
