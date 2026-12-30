import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.InertiaAndFrobenius
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.DeterminantStatement

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.QuadraticDescentOffP
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Ine qN)
open ArtinGalois.Fam ArtinGalois.Fam.DescentsExistUnique
open ArtinGaloisProofs.DescentsExistUnique (ev_off ev_up exists_lies ex_frob ev_lies omegaCharacter omegaCharacter_eq_one mem_gal_kF_of_mid mid_le_F plU lies_place_under)

theorem satAt_unique (hS : StrongMultiplicityOneHypothesis) {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a b : Multiset ℂ} (ha : SatAt w φ a) (hb : SatAt w φ b) : a = b := by
  obtain ⟨ψ, -, hψ, hs⟩ := (hS K n φ hn h).2.2
  exact ArtinGaloisProofs.WeakTransferDataEquality.sat_unique hψ.1.ne (hs w a ha) (hs w b hb)

theorem satAt_sat (hS : StrongMultiplicityOneHypothesis) {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) {φ : RamanujanSelberg.G K n → ℂ} (h : IsAlmostSphericalCuspForm φ)
    {w : RamanujanSelberg.Pl K} {a : Multiset ℂ} (ha : SatAt w φ a) (he : ∃ b, RamanujanSelberg.Sat w φ b) : RamanujanSelberg.Sat w φ a := by
  obtain ⟨b, hb⟩ := he
  exact satAt_unique hS hn h (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat h hb) ha ▸ hb

variable {B : Base} {D : Datum B} (A : F0 D) {η : A.Wax →* (Ql B.p)ˣ}
  {K K2 : Fld} [NumberField K] [NumberField K2]

theorem hN : 0 < D.N := B.fp.out.pos

theorem conjugate_self₂ (hη : A.Ari η) (hK : A.Mid K) (hK2 : A.Mid K2) (hc : ArtinGalois.Data.CycExt 2 K K2)
    (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K ∧ A.ω g = 1) {φ2 : RamanujanSelberg.G K2 D.N → ℂ} (g2 : Good A η K2 φ2) {s : AbsGaloisRat}
    (hs : s ∈ Gal K) : IsGaloisConjugateForm s φ2 φ2 := by
  obtain ⟨S, hS⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (show ∀ᶠ w in cofinite, (B.p : 𝓞 K2) ∉ w.asIdeal ∧ ∃ a, RamanujanSelberg.Sat w φ2 a from
    (ev_off B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B)).and g2.1.2)
  have hA : RegularReciprocity.AEv fun P => ∀ w', Lies (s • P) w' → (B.p : 𝓞 K2) ∉ w'.asIdeal ∧ ∃ a, RamanujanSelberg.Sat w' φ2 a :=
    ⟨S, fun P hP o w' hw' => by
      have e := hS (s • P) hw'.1 fun q hq hqp hm => o q hq hqp (mem_smul_nat.1 hm)
      refine (congrArg (fun w : RamanujanSelberg.Pl K2 => (B.p : 𝓞 K2) ∉ w.asIdeal ∧ ∃ a, RamanujanSelberg.Sat w φ2 a)
        (HeightOneSpectrum.ext (hw'.2.symm : w'.asIdeal = _))).mpr e⟩
  filter_upwards [ev_lies (K := K2) hA, ev_off B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B)] with w hw hp P w' a hP hP' ha
  obtain ⟨hp', a', ha'⟩ := hw P hP w' hP'
  have := hP.1
  have := hP'.1
  set v := plU K P
  set v' := plU K (s • P)
  obtain ⟨f, hf⟩ := ex_frob (lies_place_under (K := K) P)
  have hf' : IsFrob K (s • P) (s * f * s⁻¹) := EllipticTateModule.TeichmullerQuadraticTwisting.frob_conj hs hf
  obtain ⟨-, F1, o1⟩ := up A hK hK2 hc mem (lies_place_under P) hP hf
  obtain ⟨-, F2, o2⟩ := up A hK hK2 hc mem (lies_place_under (s • P)) hP' hf'
  have hωc : A.ω (s * f * s⁻¹) = A.ω f := by
    rw [A.ωmul _ (mid_le_F A hK (mul_mem hs hf.1)) _ (mid_le_F A hK (inv_mem hs)),
      A.ωmul s (mid_le_F A hK hs) f (mid_le_F A hK hf.1), ArtinGaloisProofs.DescentsExistUnique.omega_inv A (mid_le_F A hK hs)]
    rcases A.ωpm s with h | h <;> simp [h]
  rw [hωc] at F2 o2
  set e := if A.ω f = 1 then 1 else 2 with he
  have p1 := ((g2.2 w hp).2 P _ a hP F1 (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat g2.1 ha)).2
  have p2 := ((g2.2 w' hp').2 (s • P) _ a' hP' F2 (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat g2.1 ha')).2
  rw [if_pos o1] at p1
  rw [if_pos o2] at p2
  simp only [pow_one, Multiset.map_id'] at p1 p2
  rw [conj_pow, show (s * f ^ e * s⁻¹)⁻¹ = s * (f ^ e)⁻¹ * s⁻¹ by group,
    pol_conj A hη (mem_gal_kF_of_mid A hK hs) (mem_gal_kF_of_mid A hK (inv_mem (pow_mem hf.1 e))), ← p1] at p2
  exact ArtinGaloisProofs.DescentsExistUnique.hp_inj (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g2.1.1.ne ha') (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero g2.1.1.ne ha) p2 ▸ ha'

def IsDet (η : A.Wax →* (Ql B.p)ˣ) (K : Fld) [NumberField K] (χ : RamanujanSelberg.G K 1 → ℂ) : Prop :=
  IsAlmostSphericalCuspForm χ ∧ ∀ w : RamanujanSelberg.Pl K, (B.p : 𝓞 K) ∉ w.asIdeal → UnrAt w χ ∧ ∀ P f a, Lies P w → IsFrob K P f →
    SatAt w χ a → B.iC.symm a.prod = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) f⁻¹).val.det

theorem one_eq {K : Fld} [NumberField K] {χ : RamanujanSelberg.G K 1 → ℂ} {w : RamanujanSelberg.Pl K} {c : Multiset ℂ} (h : RamanujanSelberg.Sat w χ c) :
    c = {c.prod} := by
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 h.1
  rw [Multiset.prod_singleton]

theorem baseChange_determinant (hη : A.Ari η) (hK : A.Mid K) (hK2 : A.Mid K2) (hc : ArtinGalois.Data.CycExt 2 K K2)
    (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K ∧ A.ω g = 1) {Δ : RamanujanSelberg.G K 1 → ℂ} {Δ2 : RamanujanSelberg.G K2 1 → ℂ}
    (d1 : IsDet A η K Δ) (d2 : IsDet A η K2 Δ2) : IsCuspidalBaseChange₃ Δ Δ2 := by
  refine ⟨d1.1.1, d2.1.1, d1.1.2, d2.1.2, ?_⟩
  filter_upwards [ev_up (K' := K2) (ev_off (K := K) B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B)), ev_off B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B),
    d2.1.2] with w' hp hp' ⟨c2, hc2⟩ w d c hd hc'
  obtain ⟨P, hPm, hP', hP⟩ := hd.1
  have l : Lies P w := ⟨hPm, hP⟩
  have l' : Lies P w' := ⟨hPm, hP'⟩
  obtain ⟨f, hf⟩ := ex_frob l
  obtain ⟨-, F, -⟩ := up A hK hK2 hc mem l l' hf
  rw [ovDeg_eq A hK hK2 hc mem l l' hf hd]
  have p1 := (d1.2 w (hp P w l' l)).2 P f c l hf (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat d1.1 hc')
  have p2 := (d2.2 w' hp').2 P _ c2 l' F (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat d2.1 hc2)
  rw [det_pow' A hη (mem_gal_kF_of_mid A hK hf.1), ← p1, ← map_pow] at p2
  rw [one_eq hc', Multiset.map_singleton, ← B.iC.symm.injective p2, ← one_eq hc2]
  exact hc2

theorem baseChange_central_character (hS : StrongMultiplicityOneHypothesis) (hK : A.Mid K) (hK2 : A.Mid K2) (hc : ArtinGalois.Data.CycExt 2 K K2)
    (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K ∧ A.ω g = 1) {φ : RamanujanSelberg.G K D.N → ℂ} {φ2 : RamanujanSelberg.G K2 D.N → ℂ}
    (hb : IsCuspidalBaseChange₃ φ φ2) (g2 : Good A η K2 φ2) {χ : RamanujanSelberg.G K 1 → ℂ} (hχ : IsAlmostSphericalCuspForm χ)
    (hsat : ∀ w a, SatAt w φ a → SatAt w χ {a.prod}) {Δ2 : RamanujanSelberg.G K2 1 → ℂ} (d2 : IsDet A η K2 Δ2) : IsCuspidalBaseChange₃ χ Δ2 := by
  refine ⟨hχ.1, d2.1.1, hχ.2, d2.1.2, ?_⟩
  filter_upwards [ev_up (K' := K2) hb.2.2.1, ev_off B.p (ArtinGaloisProofs.DescentsExistUnique.p_ne B), d2.1.2, hb.2.2.2.2]
    with w' hs hp' ⟨c2, hc2⟩ hbc w d c hd hc'
  obtain ⟨P, hPm, hP', hP⟩ := hd.1
  obtain ⟨a, ha⟩ := hs P w ⟨hPm, hP'⟩ ⟨hPm, hP⟩
  obtain ⟨f, hf⟩ := ex_frob (w := w') ⟨hPm, hP'⟩
  have p2 := (d2.2 w' hp').2 P f c2 ⟨hPm, hP'⟩ hf (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat d2.1 hc2)
  have p1 := ((g2.2 w' hp').2 P f _ ⟨hPm, hP'⟩ hf (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat g2.1 (hbc w d a hd ha))).1
  rw [← p1, Multiset.prod_map_pow, Multiset.map_id'] at p2
  have ec : c = {a.prod} := satAt_unique hS one_pos hχ (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat hχ hc')
    (hsat w a (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat ⟨hb.1, hb.2.2.1⟩ ha))
  rw [ec, Multiset.map_singleton, ← B.iC.symm.injective p2, ← one_eq hc2]
  exact hc2

theorem omegaCharacter_open (hK : A.Mid K) (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K ∧ A.ω g = 1) (i : ℕ) :
    IsOpen ((omegaCharacter A hK ^ i).ker : Set (Gal K)) := by
  have := (NumberField.to_finiteDimensional : FiniteDimensional ℚ K2)
  refine Subgroup.isOpen_mono (H₁ := (Gal K2).subgroupOf (Gal K)) (fun g hg => ?_)
    ((IntermediateField.fixingSubgroup_isOpen K2).preimage continuous_subtype_val)
  show (omegaCharacter A hK g) ^ i = 1
  rw [(omegaCharacter_eq_one A hK g).2 ((mem g.1).1 hg).2, one_pow]

theorem descend (hI : AutomorphicInputs) (hη : A.Ari η) (hK : A.Mid K) (hK2 : A.Mid K2) (hc : ArtinGalois.Data.CycExt 2 K K2)
    (mem : ∀ g, g ∈ Gal K2 ↔ g ∈ Gal K ∧ A.ω g = 1) {s : AbsGaloisRat} (hs : s ∈ Gal K) (hs1 : A.ω s ≠ 1)
    {φ2 : RamanujanSelberg.G K2 D.N → ℂ} (g2 : Good A η K2 φ2) {Δ : RamanujanSelberg.G K 1 → ℂ} {Δ2 : RamanujanSelberg.G K2 1 → ℂ}
    (d1 : IsDet A η K Δ) (d2 : IsDet A η K2 Δ2) :
    ∃ φ : RamanujanSelberg.G K D.N → ℂ, IsAlmostSphericalCuspForm φ ∧ IsCuspidalBaseChange₃ φ φ2 ∧ ∀ w a, SatAt w φ a → SatAt w Δ {a.prod} := by
  have := ArtinGaloisProofs.DescentsExistUnique.tc A hK
  have hsK : s ∉ Gal K2 := fun x => hs1 ((mem s).1 x).2
  set κ := omegaCharacter A hK with hκ
  have hker : ∀ g : Gal K, κ g = 1 ↔ g.1 ∈ Gal K2 := fun g => by
    rw [hκ, omegaCharacter_eq_one, mem]; exact ⟨fun x => ⟨g.2, x⟩, fun x => x.2⟩
  obtain ⟨φ, hb⟩ := (hI.bc K K2 hc.1 2 s κ Nat.prime_two hc hs hsK hker D.N hN).2.1 φ2 g2.1
    (conjugate_self₂ A hη hK hK2 hc mem g2 hs)
  have cφ : IsAlmostSphericalCuspForm φ := ⟨hb.1, hb.2.2.1⟩
  obtain ⟨χ, hχ, -, -, hsat, -⟩ := hI.hecke.2.2.2 K D.N φ hN cφ
  obtain ⟨i, hi⟩ := (hI.bc K K2 hc.1 2 s κ Nat.prime_two hc hs hsK hker 1 one_pos).2.2.1 χ Δ Δ2
    (baseChange_central_character A hI.smo hK hK2 hc mem hb g2 hχ hsat d2) (baseChange_determinant A hη hK hK2 hc mem d1 d2)
  have hop := omegaCharacter_open A hK mem i
  obtain ⟨φ', cφ', htw⟩ := (hI.tw K D.N φ cφ).1 (κ ^ i) hop
  refine ⟨φ', cφ', ⟨cφ'.1, hb.2.1, cφ'.2, hb.2.2.2.1, ?_⟩, ?_⟩
  · filter_upwards [ev_up (K' := K2) (htw.and cφ.2), hb.2.2.2.2] with w' hw hbc w d a' hd ha'
    obtain ⟨P, hPm, hP', hP⟩ := hd.1
    have l : Lies P w := ⟨hPm, hP⟩
    have l' : Lies P w' := ⟨hPm, hP'⟩
    obtain ⟨ht, a, ha⟩ := hw P w l' l
    obtain ⟨f, hf⟩ := ex_frob l
    rw [ArtinGaloisProofs.WeakTransferDataEquality.sat_unique cφ'.1.ne ha' (ht P ⟨f, hf.1⟩ a l hf ha), Multiset.map_map]
    have de := ovDeg_eq A hK hK2 hc mem l l' hf hd
    have o := (up A hK hK2 hc mem l l' hf).2.2
    have one : ((κ ^ i) (⟨f, hf.1⟩ : Gal K)⁻¹) ^ d = 1 := by
      rw [← map_pow, MonoidHom.pow_apply, (omegaCharacter_eq_one A hK _).2 ?_, one_pow]
      show A.ω (f⁻¹ ^ d) = 1
      rw [inv_pow, ArtinGaloisProofs.DescentsExistUnique.omega_inv A (mid_le_F A hK (pow_mem hf.1 d)), de]
      exact o
    refine (Multiset.map_congr rfl fun x _ => ?_) ▸ hbc w d a hd ha
    rw [Function.comp_apply, mul_pow, ← Units.val_pow_eq_pow_val, one, Units.val_one, mul_one]
  · obtain ⟨χ', hχ', -, -, hsat', -⟩ := hI.hecke.2.2.2 K D.N φ' hN cφ'
    have e : ArtinGalois.Aut.SatakeSpan χ' = ArtinGalois.Aut.SatakeSpan Δ := by
      refine ArtinGaloisProofs.DescentsExistUnique.sp_eq hχ' d1.1 ?_
      filter_upwards [cφ.2, htw, hχ.2, hi] with w ⟨a, ha⟩ ht hsχ ti c c' hc hc'
      obtain ⟨P, hP⟩ := exists_lies w
      obtain ⟨f, hf⟩ := ex_frob hP
      have ha' := ht P ⟨f, hf.1⟩ a hP hf ha
      have e0 := satAt_sat hI.smo one_pos hχ (hsat w a (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cφ ha)) hsχ
      rw [satAt_unique hI.smo one_pos hχ' (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat hχ' hc)
          (hsat' w _ (ArtinGaloisProofs.DescentsExistUnique.satAt_of_sat cφ' ha')),
        ArtinGaloisProofs.WeakTransferDataEquality.sat_unique d1.1.1.ne hc' (ti P ⟨f, hf.1⟩ _ hP hf e0), Multiset.map_singleton]
      congr 1
      rw [Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, ha.1]
      congr 1
      set u := (κ ^ i) (⟨f, hf.1⟩ : Gal K)⁻¹
      have u2 : u ^ 2 = 1 := by
        rw [← map_pow, MonoidHom.pow_apply, (omegaCharacter_eq_one A hK _).2 ?_, one_pow]
        exact omega_sq A hK (inv_mem hf.1)
      obtain ⟨m, hm⟩ : Odd D.N := ⟨B.b, B.hp⟩
      rw [← Units.val_pow_eq_pow_val, hm, pow_succ, pow_mul, u2, one_pow, one_mul]
    intro w a ha
    obtain ⟨ψ, hψ, hne, hsψ⟩ := hsat' w a ha
    exact ⟨ψ, e ▸ hψ, hne, hsψ⟩

end ArtinGaloisProofs.QuadraticDescentOffP
