import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.ReverseCharpoly
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DescentBaseChange.InducedRepresentation
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Statement
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DescendedBaseChange
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob IsRep Ql)
open ArtinGalois.Data (Cosets IndRep CycExt)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ}

theorem lies_pl_of_isMaximal {K : Fld} [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) : Lies P (TotallyRealModularity.pl K P hP) := ⟨hP, rfl⟩

theorem eq_place_of_lies {K : Fld} [NumberField K] {P : Ideal Zb} {w : RamanujanSelberg.Pl K} (h : Lies P w) : w = TotallyRealModularity.pl K P h.1 :=
  HeightOneSpectrum.ext h.2.symm

theorem sph_of {K : Fld} [NumberField K] {φ : RamanujanSelberg.G K D.N → ℂ} (h : A.IsDescE η K φ) : ArtinGalois.Aut.Sph φ := by
  obtain ⟨w, hw⟩ := (ArtinGaloisProofs.b1_b91.off_ev (K := K) (Q := fun w => (B.p : 𝓞 K) ∉ w.asIdeal) {B.p} fun P hP o hm =>
    o B.p (Finset.mem_singleton_self _) B.fp.out
      (by simpa using (show (B.p : 𝓞 K) ∈ P.under (𝓞 K) from hm))).exists
  exact (h.2.1 w hw).1

theorem self_mem_span_of_spherical {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) :
    φ ∈ ArtinGalois.Aut.SatakeSpan φ := Submodule.subset_span ⟨hs, hc, Eventually.of_forall fun _ _ h => h⟩

theorem eventually_satake_of_span_eq {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) (I : StrongMultiplicityOneHypothesis) {φ φ' : RamanujanSelberg.G K n → ℂ}
    (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (hc' : RamanujanSelberg.IsCuspForm φ') (hs' : ArtinGalois.Aut.Sph φ')
    (h : ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') : ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w φ a → RamanujanSelberg.Sat w φ' a := by
  obtain ⟨-, -, ψ, -, hψ, hx⟩ := I K n φ' hn ⟨hc', hs'⟩
  filter_upwards [hs'] with w ⟨b, hb⟩ a ha
  have h1 := hx w a ⟨φ, h ▸ self_mem_span_of_spherical hc hs, hc.ne, ha⟩
  have h2 := hx w b ⟨φ', self_mem_span_of_spherical hc' hs', hc'.ne, hb⟩
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne h1 h2 ▸ hb

theorem exists_lies_of_liesOverWithResidueDegree {F E : Fld} [NumberField F] [NumberField E] {w' : RamanujanSelberg.Pl E} {w : RamanujanSelberg.Pl F} {f : ℕ}
    (h : LiesOverWithResidueDegree w' w f) : ∃ P, Lies P w' ∧ Lies P w ∧ GaloisComparison.qq E P = GaloisComparison.qq F P ^ f := by
  obtain ⟨⟨P, hP, h1, h2⟩, he⟩ := h
  refine ⟨P, ⟨hP, h1⟩, ⟨hP, h2⟩, ?_⟩
  rw [← absNorm_eq_of_lies (w := w') ⟨hP, h1⟩, he, absNorm_eq_of_lies (w := w) ⟨hP, h2⟩]

theorem liesOverWithResidueDegree_pl {F E : Fld} [NumberField F] [NumberField E] {P : Ideal Zb} (hP : P.IsMaximal) {f : ℕ}
    (h : GaloisComparison.qq E P = GaloisComparison.qq F P ^ f) : LiesOverWithResidueDegree (TotallyRealModularity.pl E P hP) (TotallyRealModularity.pl F P hP) f := by
  refine ⟨⟨P, hP, rfl, rfl⟩, ?_⟩
  rw [absNorm_eq_of_lies (lies_pl_of_isMaximal hP), absNorm_eq_of_lies (lies_pl_of_isMaximal hP), h]

theorem ω_pow {x : AbsGaloisRat} (hx : x ∈ Gal D.F) : ∀ k : ℕ, A.ω (x ^ k) = A.ω x ^ k
  | 0 => by
    have h := A.ωmul 1 (one_mem _) x hx
    rw [one_mul] at h
    rw [pow_zero, pow_zero]
    rcases A.ωpm x with h3 | h3 <;> rw [h3] at h <;> omega
  | k + 1 => by rw [pow_succ, pow_succ, A.ωmul _ (pow_mem hx k) _ hx, ω_pow hx k]

theorem expo {x : AbsGaloisRat} (hx : x ∈ Gal D.F) (d : ℕ) :
    ∃ k, d * (if A.ω (x ^ d) = 1 then 1 else 2) = (if A.ω x = 1 then 1 else 2) * k := by
  rw [ω_pow A hx]
  rcases A.ωpm x with h | h
  · exact ⟨d, by simp [h]⟩
  · rcases Nat.even_or_odd d with ⟨k, rfl⟩ | hd
    · exact ⟨k, by simp [h]; omega⟩
    · exact ⟨d, by rw [h, hd.neg_one_pow]; simp [mul_comm]⟩

theorem up_clause (hη : A.Ari η) {K K' : Fld} (hkF : D.kF ≤ K) (hle : K ≤ K') {P : Ideal Zb}
    [P.IsMaximal] [NumberField K'] (hp : (B.p : Zb) ∉ P) {g f : AbsGaloisRat} (hg : g ∈ Gal K) {d : ℕ}
    (hgd : IsFrob K' P (g ^ d)) (hf : IsFrob K' P f) {a : Multiset ℂ}
    (h1 : B.iC.symm a.prod = (ir A η g⁻¹).val.det)
    (h2 : ArtinGalois.Fam.hp B (a.map (· ^ (if A.ω g = 1 then 1 else 2))) =
      ((ir A η g⁻¹).val ^ (if A.ω g = 1 then 1 else 2)).charpolyRev) :
    B.iC.symm (a.map (· ^ d)).prod = (ir A η f⁻¹).val.det ∧
      ArtinGalois.Fam.hp B ((a.map (· ^ d)).map (· ^ (if A.ω f = 1 then 1 else 2))) =
      ((ir A η f⁻¹).val ^ (if A.ω f = 1 then 1 else 2)).charpolyRev := by
  have gk : g ∈ Gal D.kF := gal_anti hkF hg
  have gF : g ∈ Gal D.F := gal_anti F_le_kF gk
  have hi := frob_diff hgd hf
  set i := (g ^ d)⁻¹ * f with hidef
  have hik : i ∈ Ine P ⊓ Gal D.kF := ⟨hi.1, gal_anti (hkF.trans hle) hi.2⟩
  have hfe : f = g ^ d * i := (mul_inv_cancel_left _ _).symm
  have hw : A.ω f = A.ω (g ^ d) := by
    rw [hfe, A.ωmul _ (pow_mem gF d) _ (gal_anti F_le_kF hik.2),
      (omega_eq_one_and_cc_eq_zero_of_mem_inertia A (P := P) (g := i) ⟨hik.1, gal_anti F_le_kF hik.2⟩).1, mul_one]
  have hM : ir A η f⁻¹ = ir A η g⁻¹ ^ d := by
    rw [hfe, mul_inv_rev, inducedRep_mul A hη (inv_mem hik.2) (inv_mem (pow_mem gk d)),
      ir_eq_one_of_mem_inertia A hη hp (inv_mem hik), one_mul, ← inv_pow, inducedRep_pow A hη (inv_mem gk)]
  refine ⟨by rw [Multiset.prod_map_pow, Multiset.map_id', map_pow, h1, hM, Units.val_pow_eq_pow_val, Matrix.det_pow], ?_⟩
  obtain ⟨k, hk⟩ := expo A gF d
  rw [hw, hM]
  unfold ArtinGalois.Fam.hp at h2 ⊢
  rw [lp_map, ← Units.val_pow_eq_pow_val] at h2
  rw [lp_map, ← Units.val_pow_eq_pow_val, ← pow_mul, Multiset.map_map, Multiset.map_map]
  have h0 : (0 : Ql B.p) ∉ a.map B.iC.symm := fun hm => by
    refine Matrix.GeneralLinearGroup.det_ne_zero (ir A η g⁻¹) ?_
    rw [← h1, map_multiset_prod, Multiset.prod_eq_zero_iff]
    exact hm
  have := pow_step _ h0 _ k h2
  rw [← hk] at this
  rw [← this, Multiset.map_map]
  refine congrArg lp (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp_apply]
  rw [map_pow, pow_mul]

theorem no_self (hη : A.Ari η) {K K' : Fld} [NumberField K] [NumberField K'] {l : ℕ} (hl : l.Prime) (hc : CycExt l K K')
    (hne : l ≠ B.p) {τ : AbsGaloisRat} (hτ : τ ∈ Gal K) (hτ' : τ ∉ Gal K') {χ : Gal K →* ℂˣ}
    (hχ : ∀ g : Gal K, χ g = 1 ↔ g.1 ∈ Gal K') (hχl : ∀ g, χ g ^ l = 1)
    {φ : RamanujanSelberg.G K D.N → ℂ} (hφ : A.IsDescE η K φ) : ¬ Tw χ φ φ := by
  intro ht
  obtain ⟨w, P, f, ⟨⟨a, ha⟩, htw, hcl⟩, hP, hf, hout⟩ := frob_out hc.1 (fun g hg h hh => ArtinGaloisProofs.b1_b91.conj_mem_gal_of_cyclic hc hg hh) hτ hτ'
    ((sph_of A hφ).and (ht.and hφ.2.2))
  let g : Gal K := ⟨f, hf.1⟩
  have h := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hφ.1.ne ha (htw P g a hP hf ha)
  have h1 := congrArg Multiset.prod h
  rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, ha.1] at h1
  have h0 : a.prod ≠ 0 := fun h0 => by
    have := (hcl P f a hP hf ha).1
    rw [h0, map_zero] at this
    exact Matrix.GeneralLinearGroup.det_ne_zero _ this.symm
  have hz : ((χ g⁻¹ : ℂˣ) : ℂ) ^ D.N = 1 := (mul_eq_left₀ h0).1 h1.symm
  have hz' : χ g⁻¹ ^ B.p = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  have := pow_gcd_eq_one.2 ⟨hχl g⁻¹, hz'⟩
  rw [(Nat.coprime_primes hl B.fp.out).2 hne, pow_one] at this
  exact hout (inv_mem_iff.1 ((hχ g⁻¹).1 this))

theorem baseChange_of_prime_degree (I : AutomorphicInputs) (hu : ∀ (X : Fld) [NumberField X], A.Mid X → ∀ φ φ', A.IsDescE η X φ → A.IsDescE η X φ' →
      ArtinGalois.Aut.SatakeSpan φ = ArtinGalois.Aut.SatakeSpan φ') (hη : A.Ari η) {K K' : Fld} [NumberField K] [NumberField K'] {l : ℕ} (hl : l.Prime)
    (hc : CycExt l K K') (hK : A.Mid K) (hK' : A.Mid K') {φ : RamanujanSelberg.G K D.N → ℂ} {φ' : RamanujanSelberg.G K' D.N → ℂ}
    (hφ : A.IsDescE η K φ) (hφ' : A.IsDescE η K' φ') : IsCuspidalBaseChange₃ φ φ' := by
  have hkF : D.kF ≤ K := mid_le A hK
  haveI : IsTotallyComplex K :=
    letI := (IntermediateField.inclusion (show B.E ≤ K from le_sup_left.trans hkF)).toRingHom.toAlgebra
    isTotallyComplex_of_algebra B.E K
  have hN : 0 < D.N := B.fp.out.pos
  have hpow := ArtinGaloisProofs.b1_b91.pow_gal hl hc
  have hσ : ∃ τ ∈ Gal K, τ ∉ Gal K' := by
    by_contra h
    push Not at h
    have e := ArtinGaloisProofs.b1_b91.relIndex_cyc hc
    rw [show (CharactersWithLocalConditions.Gal K').relIndex (CharactersWithLocalConditions.Gal K) = 1 from Subgroup.relIndex_eq_one.2 h] at e
    exact hl.ne_one e.symm
  obtain ⟨τ, hτ, hτ'⟩ := hσ
  obtain ⟨χ0, hχ0, hχl⟩ := ArtinGaloisProofs.b1_b91.exists_char hl hc
  let χ : Gal K →* ℂˣ := Circle.toUnits.comp χ0
  have hχ : ∀ g : Gal K, χ g = 1 ↔ g.1 ∈ Gal K' := fun g => by
    refine Iff.trans ?_ (hχ0 g)
    show Circle.toUnits (χ0 g) = 1 ↔ _
    exact ⟨fun h => Subtype.ext (congrArg Units.val h), fun h => by rw [h, map_one]⟩
  have hns := no_self A hη hl hc (step_ne A hK hK' hpow hτ hτ') hτ hτ' hχ
    (fun g => show Circle.toUnits (χ0 g) ^ l = 1 from ((map_pow _ _ _).symm.trans (congrArg _ (hχl g))).trans (map_one _)) hφ
  obtain ⟨φ'', hbc⟩ := ((I.bc K K' hc.1 l τ χ hl hc hτ hτ' hχ D.N hN).1 φ ⟨hφ.1, sph_of A hφ⟩).2 hns
  have hex := ((I.loc K K' hc.1 l τ χ hl hc hτ hτ' hχ D.N).1 φ φ'' hbc).1
  obtain ⟨hc1, hc2, hs1, hs2, hev⟩ := hbc
  have hd : A.IsDescE η K' φ'' := by
    refine ⟨hc2, fun w' hw' => ?_, ?_⟩
    · obtain ⟨P, hP, rfl⟩ := ArtinGaloisProofs.b1_b91.exists_eq_place w'
      obtain ⟨d, -, hdq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hc.1 P
      have hp : (B.p : 𝓞 K) ∉ (TotallyRealModularity.pl K P hP).asIdeal := fun h => hw' (by
        have h1 : (B.p : Zb) ∈ P := by simpa using (show (B.p : 𝓞 K) ∈ P.under (𝓞 K) from h)
        show (B.p : 𝓞 K') ∈ P.under (𝓞 K')
        simpa using h1)
      obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hφ.2.1 _ hp
      obtain ⟨ψ', hψ', hne', ha'⟩ := hex _ _ d a (liesOverWithResidueDegree_pl hP hdq) ⟨ψ, hψ, hne, ha⟩
      exact ⟨hs2, ψ', hψ', hne', _, ha'⟩
    · obtain ⟨S1, hS1⟩ := ArtinGaloisProofs.b1_b91.ev_off ((sph_of A hφ).and hφ.2.2)
      obtain ⟨S2, hS2⟩ := ArtinGaloisProofs.b1_b91.ev_off hev
      obtain ⟨S3, hS3⟩ := ArtinGaloisProofs.b1_b91.exists_finset_unramified_off K K'
      refine ArtinGaloisProofs.b1_b91.off_ev (insert B.p (S1 ∪ S2 ∪ S3)) fun P hP o Q f a' hQ hf ha' => ?_
      have o' : AutomorphyLiftingStatement.Off (insert B.p (S1 ∪ S2 ∪ S3)) Q := fun q hq hqp hm => by
        have h1 : (q : 𝓞 K') ∈ Q.under (𝓞 K') := by simpa using hm
        rw [hQ.2] at h1
        exact o q hq hqp (by simpa using (show (q : 𝓞 K') ∈ P.under (𝓞 K') from h1))
      haveI := hQ.1
      obtain ⟨g, hg⟩ := WeilDeligneTheory.ex_frob K Q
      obtain ⟨hdq, hgd⟩ := ArtinGaloisProofs.b1_b91.frob_up hl hc hpow hQ.1
        (hS3 Q hQ.1 fun q hq => o' q (by simp [hq])) hg
      obtain ⟨⟨a, ha⟩, hcl⟩ := hS1 Q hQ.1 fun q hq => o' q (by simp [hq])
      have h2 := hS2 Q hQ.1 (fun q hq => o' q (by simp [hq])) _ _ a (liesOverWithResidueDegree_pl hQ.1 hdq) ha
      rw [eq_place_of_lies hQ] at ha'
      have := ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hc2.ne ha' h2
      rw [this]
      exact up_clause A hη hkF hc.1 (o' B.p (by simp) B.fp.out) hg.1 hgd hf (hcl Q g a (lies_pl_of_isMaximal hQ.1) hg ha).1
        (hcl Q g a (lies_pl_of_isMaximal hQ.1) hg ha).2
  refine ⟨hc1, hφ'.1, hs1, sph_of A hφ', ?_⟩
  filter_upwards [hev, eventually_satake_of_span_eq hN I.smo hc2 hs2 hφ'.1 (sph_of A hφ') (hu K' hK' φ'' φ' hd hφ')] with w' h1 h2 w f a ho ha
  exact h2 _ (h1 w f a ho ha)

end ArtinGaloisProofs.DescendedBaseChange
