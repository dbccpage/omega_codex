import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.CyclicBaseChange
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
section
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace BaseChangeAndInduction.Q
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

variable {k k' k₁ : Fld} [NumberField k] [NumberField k']

theorem cyc_idx {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) : (Gal k').relIndex (Gal k) = d :=
  (LocalCoefficients.BaseChangeRankOne.cyc_gal (C.cyclicExtensionNormCharacter_of_cycExt ClassFieldsTheory.classFieldTheory_of_reciprocity.gr hd)).2.2.2.2.2

theorem galOver {d s σ η} (C : CycExt k k' d s σ η) : GalOver k k' := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  refine ⟨C.le, fun g hg h hh => ?_⟩
  have hh' : h ∈ Gal k := Gal_anti C.le hh
  apply (hξ ⟨g * h * g⁻¹, mul_mem (mul_mem hg hh') (inv_mem hg)⟩).1
  have : (⟨g * h * g⁻¹, mul_mem (mul_mem hg hh') (inv_mem hg)⟩ : Gal k) = ⟨g, hg⟩ * ⟨h, hh'⟩ * ⟨g, hg⟩⁻¹ := rfl
  rw [this, map_mul, map_mul, (hξ ⟨h, hh'⟩).2 hh, mul_one, map_inv, mul_inv_cancel]

theorem cyc_res [NumberField k₁] [NumberField ↥(k₁ ⊔ k')] {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime)
    (le : k ≤ k₁) (dj : LinearlyDisjointFromGalois k k₁ k') : ∃ s₃ σ₃ η₃, CycExt k₁ (k₁ ⊔ k') d s₃ σ₃ η₃ := by
  obtain ⟨ξ, hξ, hs⟩ := C.hom
  let ξ' : G → Multiplicative (ZMod d) := fun g => if hg : g ∈ Gal k then ξ ⟨g, hg⟩ else 1
  have e : ∀ g (hg : g ∈ Gal k), ξ' g = ξ ⟨g, hg⟩ := fun g hg => dif_pos hg
  obtain ⟨t, ht, ht'⟩ := dj s C.mem
  have tk : t ∈ Gal k := Gal_anti le ht
  have hom : IsHom (Gal k₁) ξ' := fun a ha b hb => by
    rw [e _ (Gal_anti le ha), e _ (Gal_anti le hb), e _ (mul_mem (Gal_anti le ha) (Gal_anti le hb))]
    exact map_mul ξ ⟨a, Gal_anti le ha⟩ ⟨b, Gal_anti le hb⟩
  have h1 : ξ (⟨t, tk⟩⁻¹ * ⟨s, C.mem⟩) = 1 := (hξ _).2 ht'
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  obtain ⟨σ₃, η₃, C₃⟩ := cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity k₁ (k₁ ⊔ k') d ξ' t hd le_sup_left hom (fun g hg => by
    rw [e _ (Gal_anti le hg), hξ, mem_Gal_sup]; exact ⟨fun h => ⟨hg, h⟩, And.right⟩) ht (by rw [e _ tk, h1]; exact hs)
  exact ⟨t, σ₃, η₃, C₃⟩

end BaseChangeAndInduction.Q

namespace BaseChangeAndInduction
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La Q

theorem qEx_of_quad (hQ : AutomorphicTensorProduct.Quad) : QEx := by
  intro k k' _ _ d s σ η C hd _ _ u u' B
  obtain ⟨k₁, _, _, s₁, σ₁, ξ₁, C₁, ⟨u₁, ram⟩, dj, hB, -⟩ := hQ k k' B ∅ u inferInstance (galOver C)
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  obtain ⟨F, hF⟩ := ex_plus (k := k) inferInstance (.inr inferInstance)
  obtain ⟨F₁, hF₁⟩ := ex_plus (k := k₁) inferInstance (.inr inferInstance)
  obtain ⟨F', hF'⟩ := ex_plus (k := k') inferInstance (.inr inferInstance)
  obtain ⟨nK, cmK⟩ := comp_cm hF hF₁ hF' inferInstance hc C₁.le C.le
  obtain ⟨F₂, hF₂⟩ := ex_plus (k := k₁ ⊔ k') inferInstance (.inr cmK)
  have two₁ := cyc_idx C₁ Nat.prime_two
  have i₂ : (Gal (k₁ ⊔ k')).relIndex (Gal k') = 2 := by
    rw [gal_sup, Subgroup.inf_relIndex_right]
    have := fin_idx k₁
    have a := Subgroup.relIndex_le_of_le_right (Gal_anti C.le) (by rw [two₁]; norm_num)
    have b : (Gal k₁).relIndex (Gal k') ≠ 1 := fun e => by
      have : Gal k ≤ Gal k₁ := fun g hg => by
        obtain ⟨t, ht, ht'⟩ := dj g hg
        simpa using mul_mem ht (Subgroup.relIndex_eq_one.1 e ht')
      rw [Subgroup.relIndex_eq_one.2 this] at two₁
      exact absurd two₁ (by norm_num)
    have z : (Gal k₁).relIndex (Gal k') ≠ 0 := by
      haveI := Subgroup.isFiniteRelIndex_of_finiteIndex (H := Gal k₁) (K := Gal k')
      exact Subgroup.relIndex_ne_zero
    omega
  obtain ⟨s₂, σ₂, η₂, C₂⟩ := AutomorphicRepresentationsGL.CM.cyc_two (cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) (le_sup_right : k' ≤ k₁ ⊔ k') i₂
  obtain ⟨s₃, σ₃, η₃, C₃⟩ := cyc_res C hd C₁.le dj
  have key : ∀ P : Ideal Zb, P.IsMaximal → (∃ t ∈ Dec P ⊓ Gal F, t ∉ Gal k) → Dec P ⊓ Gal k ≤ Gal k₁ := by
    rintro P _ ⟨t, ht, tn⟩
    let v : AutomorphicTensorProduct.Pl k := ⟨P.under (𝓞 k), inferInstance, under_ne_bot k P⟩
    have hv : P.under (𝓞 k) = v.asIdeal := rfl
    have ns : ¬ AutomorphicTensorProduct.Split v := fun hs => tn ((split_iff hF hc v hv).1 hs ht)
    have ur := (ram v).resolve_left ns
    have hI : Ine P ⊓ Gal F ≤ Gal k₁ := fun g hg => inertia_inf_le_of_unramifiedIn C₁.le ur hv
      (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, (unramifiedCM_iff_inertia_le hF).1 u P inferInstance hg⟩)
    exact strong hF hF₁ inferInstance inferInstance hc C₁.le two₁ hI ht tn
  have st₁ : Strong C₁.le := fun v hv => by
    by_contra ns
    apply hv
    rw [splitIn_iff]
    intro P _ hP
    apply key P inferInstance
    by_contra hx
    push Not at hx
    exact ns ((split_iff hF hc v hP).2 fun t ht => hx t ht)
  have st₂ : Strong C₂.le := fun w hw => by
    by_contra ns
    apply hw
    rw [splitIn_iff]
    intro P _ hP
    obtain ⟨t, ht, tn⟩ : ∃ t ∈ Dec P ⊓ Gal F', t ∉ Gal k' := by
      by_contra hx
      push Not at hx
      exact ns ((split_iff hF' hc w hP).2 fun t ht => hx t ht)
    have tF : t ∈ Gal F := Gal_anti (le_plus hF hF' C.le) (Subgroup.mem_inf.1 ht).2
    have tk : t ∉ Gal k := fun m => tn (by
      rw [← inf_eq hF hF' inferInstance hc C.le]; exact Subgroup.mem_inf.2 ⟨m, (Subgroup.mem_inf.1 ht).2⟩)
    have K := key P inferInstance ⟨t, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 ht).1, tF⟩, tk⟩
    intro g hg
    obtain ⟨gD, gk'⟩ := Subgroup.mem_inf.1 hg
    rw [gal_sup]
    exact Subgroup.mem_inf.2 ⟨K (Subgroup.mem_inf.2 ⟨gD, Gal_anti C.le gk'⟩), gk'⟩
  refine ⟨k₁, k₁ ⊔ k', inferInstance, nK, inferInstance, cmK, s₁, σ₁, ξ₁, C₁, s₂, σ₂, η₂, C₂, s₃, σ₃, η₃, C₃, u₁,
    comp_unr hF₁ hF' hF₂ u₁ u', st₁, st₂, fun v hv => (hB v hv).1, fun v₁ hv₁ => (hB _ hv₁).2 v₁ rfl,
    fun w hw => ?_⟩
  rw [splitIn_iff]
  intro P _ hP
  have := (splitIn_iff C₁.le _).1 (hB _ hw).1 P inferInstance (AutomorphicTensorProduct.under_eq_placeUnder_of_under hP)
  intro g hg
  obtain ⟨gD, gk'⟩ := Subgroup.mem_inf.1 hg
  rw [gal_sup]
  exact Subgroup.mem_inf.2 ⟨this (Subgroup.mem_inf.2 ⟨gD, Gal_anti C.le gk'⟩), gk'⟩

end BaseChangeAndInduction
end
end
section
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticRadicalTower
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

variable {p c : ℕ} {r : Qb}

theorem half_int (hr : r ^ 2 = -(p : Qb)) (hc : 4 * c = p + 1) : IsIntegral ℤ ((1 + r) / 2 : Qb) := by
  have hc' : (4 : Qb) * c = p + 1 := by exact_mod_cast hc
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (c : ℤ), by monicity!, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
  have : (algebraMap ℤ Qb) (c : ℤ) = (c : Qb) := by simp
  rw [this]
  have hc2 : (c : Qb) = (p + 1) / 4 := by rw [← hc']; ring
  rw [hc2]
  have : ((1 + r) / 2 : Qb) ^ 2 = (1 + 2 * r + r ^ 2) / 4 := by ring
  rw [this, hr]; ring

theorem root_int (hr : r ^ 2 = -(p : Qb)) : IsIntegral ℤ r := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (p : ℤ), by monicity!, ?_⟩
  simp [hr]

def hX (hr : r ^ 2 = -(p : Qb)) (hc : 4 * c = p + 1) : Zb := (⟨_, half_int hr hc⟩ : integralClosure ℤ Qb)
def hR (hr : r ^ 2 = -(p : Qb)) : Zb := (⟨r, root_int hr⟩ : integralClosure ℤ Qb)

theorem coe_hX_eq_one_add_div_two (hr : r ^ 2 = -(p : Qb)) (hc : 4 * c = p + 1) : ((hX hr hc : Zb) : Qb) = (1 + r) / 2 :=
  rfl
theorem coe_hR_eq (hr : r ^ 2 = -(p : Qb)) : ((hR hr : Zb) : Qb) = r :=
  rfl

theorem sign (hr : r ^ 2 = -(p : Qb)) (g : G) : g r = r ∨ g r = -r := by
  have : (g r) ^ 2 = r ^ 2 := by rw [← map_pow, hr, map_neg, map_natCast]
  exact sq_eq_sq_iff_eq_or_eq_neg.1 this

theorem hX_mul_sub_one_eq_neg (hr : r ^ 2 = -(p : Qb)) (hc : 4 * c = p + 1) :
    hX hr hc * (hX hr hc - 1) = -(c : Zb) := by
  apply NumberField.RingOfIntegers.ext
  have hc' : (4 : Qb) * c = p + 1 := by exact_mod_cast hc
  have hc2 : (c : Qb) = (p + 1) / 4 := by rw [← hc']; ring
  show ((hX hr hc : Zb) : Qb) * (((hX hr hc : Zb) : Qb) - 1) = -(c : Qb)
  rw [coe_hX_eq_one_add_div_two, hc2]
  have : (1 + r) / 2 * ((1 + r) / 2 - 1) = (r ^ 2 - 1) / 4 := by ring
  rw [this, hr]; ring

theorem smul_hX_eq_one_sub (hr : r ^ 2 = -(p : Qb)) (hc : 4 * c = p + 1) {g : G} (h : g r = -r) :
    g • hX hr hc = 1 - hX hr hc := by
  apply NumberField.RingOfIntegers.ext
  show g ((hX hr hc : Zb) : Qb) = 1 - ((hX hr hc : Zb) : Qb)
  rw [coe_hX_eq_one_add_div_two, map_div₀, map_add, map_one, h, map_ofNat]; ring

theorem dec_fix (hr : r ^ 2 = -(p : Qb)) (hc : 4 * c = p + 1) {P : Ideal Zb} [hP : P.IsPrime] (hcP : (c : Zb) ∈ P)
    {g : G} (hg : g ∈ Dec P) : g r = r := by
  rcases sign hr g with h | h
  · exact h
  exfalso
  have hs : g • P = P := hg
  have key : ∀ y : Zb, y ∈ P → g • y ∈ P := fun y hy => by
    rw [← hs]; exact Ideal.smul_mem_pointwise_smul _ _ _ hy
  set X := hX hr hc with hXd
  have hm : X * (X - 1) ∈ P := by rw [hX_mul_sub_one_eq_neg]; exact P.neg_mem hcP
  have h1 : (1 : Zb) ∉ P := fun e => hP.ne_top ((Ideal.eq_top_iff_one _).2 e)
  have hgX : g • X = 1 - X := smul_hX_eq_one_sub hr hc h
  rcases hP.mem_or_mem hm with a | a
  · have := key _ a
    rw [hgX] at this
    exact h1 (by simpa using P.add_mem this a)
  · have := key _ a
    rw [smul_sub, hgX, smul_one] at this
    have b : X ∈ P := by simpa using P.neg_mem this
    exact h1 (by simpa using P.sub_mem a b |> P.neg_mem)

theorem inertia_apply_eq_self (hr : r ^ 2 = -(p : Qb)) (hc : 4 * c = p + 1) {P : Ideal Zb} [hP : P.IsPrime] (hpP : (p : Zb) ∉ P)
    {g : G} (hg : g ∈ Ine P) : g r = r := by
  rcases sign hr g with h | h
  · exact h
  exfalso
  have h1 : g • hX hr hc - hX hr hc ∈ P := hg _
  rw [smul_hX_eq_one_sub hr hc h] at h1
  have e : (1 - hX hr hc - hX hr hc : Zb) = - hR hr := by
    apply NumberField.RingOfIntegers.ext
    show 1 - ((hX hr hc : Zb) : Qb) - ((hX hr hc : Zb) : Qb) = -((hR hr : Zb) : Qb)
    rw [coe_hX_eq_one_add_div_two, coe_hR_eq]; ring
  rw [e] at h1
  have h2 : hR hr ∈ P := by simpa using P.neg_mem h1
  have h3 : hR hr * hR hr = -(p : Zb) := by
    apply NumberField.RingOfIntegers.ext
    show ((hR hr : Zb) : Qb) * ((hR hr : Zb) : Qb) = -(p : Qb)
    rw [coe_hR_eq, ← hr]; ring
  have h4 : (p : Zb) ∈ P := by
    have := P.neg_mem (P.mul_mem_left (hR hr) h2); rwa [h3, neg_neg] at this
  exact hpP h4
end BaseChangeAndInduction.QuadraticRadicalTower
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticRadicalTower
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces

variable {k k' : Fld} [NumberField k] [NumberField k']

def sgn (k : Fld) {r : Qb} (h0 : r ≠ 0) (hsq : ∀ g ∈ Gal k, g r = r ∨ g r = -r) : Gal k →* Multiplicative (ZMod 2) where
  toFun g := if (g : G) r = r then 1 else Multiplicative.ofAdd 1
  map_one' := by simp
  map_mul' g h := by
    have hne : -r ≠ r := fun e => h0 (by
      have : (2 : Qb) * r = 0 := by linear_combination -e
      simpa using this)
    have e : ((g * h : Gal k) : G) r = (g : G) ((h : G) r) := rfl
    rcases hsq _ h.2 with a | a <;> rcases hsq _ g.2 with b | b
    · simp [e, a, b]
    · have hb : (g : G) r ≠ r := by rw [b]; exact hne
      simp [e, a, b, hne]
    · have hb : (h : G) r ≠ r := by rw [a]; exact hne
      simp [e, a, b, hne]
    · simp only [e, a, b, map_neg, neg_neg, if_true, if_neg hne]
      rfl

theorem cyc_of (le : k ≤ k') {r : Qb} {s : G} (hs : s ∈ Gal k) (hsr : s r ≠ r)
    (hsq : ∀ g ∈ Gal k, g r = r ∨ g r = -r) (hmem : ∀ g ∈ Gal k, g ∈ Gal k' ↔ g r = r) :
    ∃ σ η, CycExt k k' 2 s σ η := by
  have h0 : r ≠ 0 := fun e => hsr (by rw [e, map_zero])
  let ξ := sgn k h0 hsq
  have hξ : ∀ g : Gal k, ξ g = 1 ↔ (g : G) ∈ Gal k' := fun g => by
    rw [hmem _ g.2]
    show (if (g : G) r = r then _ else _) = _ ↔ _
    split_ifs with h
    · simp [h]
    · simp only [h, iff_false]; decide
  have e1 : ξ ⟨s, hs⟩ = Multiplicative.ofAdd 1 := by
    show (if s r = r then _ else _) = _
    rw [if_neg hsr]
  have nm : ∀ s ∈ Gal k, ∀ g ∈ Gal k', s * g * s⁻¹ ∈ Gal k' := fun s hs g hg => by
    have hgk : g ∈ Gal k := Gal_anti le hg
    have hm : s * g * s⁻¹ ∈ Gal k := mul_mem (mul_mem hs hgk) (inv_mem hs)
    rw [hmem _ hm]
    have hgr := (hmem _ hgk).1 hg
    have : g (s⁻¹ r) = s⁻¹ r := by
      rcases hsq _ (inv_mem hs) with a | a <;> simp [a, hgr]
    show s (g (s⁻¹ r)) = r
    rw [this]; exact s.apply_symm_apply r
  have t : GaloisRepresentationBasics.Tr s k' k' := fun g => ⟨nm s hs g, fun h => by
    simpa [mul_assoc] using nm _ (inv_mem hs) _ h⟩
  have hfd : FiniteDimensional ℚ k' := inferInstance
  have hc : Continuous ((zc 2).comp ξ) := cont_fin hfd fun g hg => by
    show zc 2 (ξ g) = 1
    rw [(hξ g).2 hg, map_one]
  refine ⟨t.e, heckeCharOfGaloisChar₃ hc, le, hs, fun _ => rfl, ⟨ξ, hξ, e1⟩, ⟨(zc 2).comp ξ, fun g => ?_, fun _ => rfl⟩⟩
  rw [← hξ g]
  exact ⟨fun h => zc_injective 2 (h.trans (map_one _).symm), fun h => by
    show zc 2 (ξ g) = 1; rw [h, map_one]⟩
end BaseChangeAndInduction.QuadraticRadicalTower
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticRadicalTower
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

theorem not_sq {R S : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R] [CommRing S] [IsDomain S] [IsDedekindDomain S]
    [Algebra R S] [Module.IsTorsionFree R S] {v : Ideal R} [hvp : v.IsPrime] (hv : v ≠ ⊥) {q : Ideal S} [hq : q.IsPrime]
    [hl : q.LiesOver v] {n : R} (hn : n ∈ v) (hn2 : n ∉ v ^ 2) (he : q.ramificationIdx R = 1) :
    algebraMap R S n ∉ q ^ 2 := by
  intro hq2
  have hpS : v.map (algebraMap R S) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hv
  have hq0 : q ≠ ⊥ := ne_bot_of_le_ne_bot hpS (Ideal.map_le_of_le_comap (q.over_def v).le)
  have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity v q hpS
  have hqp : Prime q := Ideal.prime_of_isPrime hq0 hq
  have hf : FiniteMultiplicity q (v.map (algebraMap R S)) := FiniteMultiplicity.of_not_isUnit hqp.not_unit hpS
  have h1 : ¬ q ^ 2 ∣ v.map (algebraMap R S) := by
    rw [← hf.multiplicity_lt_iff_not_dvd, ← hm, he]; norm_num
  obtain ⟨I, hI⟩ := Ideal.dvd_span_singleton.2 hn
  have hIv : ¬ I ≤ v := fun hle => hn2 (by
    have : v ^ 2 ∣ Ideal.span {n} := by
      rw [hI, sq]; exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.2 hle)
    exact Ideal.dvd_span_singleton.1 this)
  have hIq : ¬ q ∣ I.map (algebraMap R S) := fun hd => hIv (by
    rw [q.over_def v]
    exact Ideal.map_le_iff_le_comap.1 (Ideal.dvd_iff_le.1 hd))
  have h2 : q ^ 2 ∣ v.map (algebraMap R S) * I.map (algebraMap R S) := by
    rw [← Ideal.map_mul, ← hI, Ideal.map_span, Set.image_singleton]
    exact Ideal.dvd_span_singleton.2 hq2
  exact h1 (hqp.pow_dvd_of_dvd_mul_right 2 hIq h2)

theorem no_sq {R : Type} [CommRing R] [IsDomain R] {v : Ideal R} [hv : v.IsPrime] {n : R} (hn : n ∈ v) (h0 : n ≠ 0)
    (hle : v ≤ Ideal.span {n}) : n ∉ v ^ 2 := fun h => by
  have h2 : v ^ 2 ≤ Ideal.span {n ^ 2} := by
    rw [← Ideal.span_singleton_pow]; exact Ideal.pow_right_mono hle 2
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (h2 h)
  have : n * (b * n) = n * 1 := by rw [mul_one]; linear_combination hb
  have h1 : b * n = 1 := mul_left_cancel₀ h0 this
  exact hv.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ v.mul_mem_left b hn))

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem int_bot (hk : k = ⊥) (a : 𝓞 k) : ∃ m : ℤ, a = (m : 𝓞 k) := by
  subst hk
  have h1 : ((a : (⊥ : Fld)) : Qb) ∈ (⊥ : Fld) := (a : (⊥ : Fld)).2
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 h1
  have h2 : IsIntegral ℤ ((a : (⊥ : Fld)) : Qb) := (RingOfIntegers.isIntegral_coe a).algebraMap (B := Qb)
  rw [← hq] at h2
  have h3 : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := Qb)).1 h2
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 h3
  refine ⟨m, RingOfIntegers.ext (Subtype.ext ?_)⟩
  simpa using hq.symm

theorem under_le (hk : k = ⊥) {p : ℕ} (hp : p.Prime) {P : Ideal Zb} [hP : P.IsPrime] (hpP : (p : Zb) ∈ P) :
    P.under (𝓞 k) ≤ Ideal.span {(p : 𝓞 k)} := fun a ha => by
  obtain ⟨m, rfl⟩ := int_bot hk a
  have hm : (m : Zb) ∈ P := by simpa [Ideal.under, Ideal.mem_comap] using ha
  by_cases hd : (p : ℤ) ∣ m
  · obtain ⟨t, rfl⟩ := hd
    exact Ideal.mem_span_singleton'.2 ⟨(t : 𝓞 k), by push_cast; ring⟩
  · exfalso
    obtain ⟨u, w, e⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hd
    have h1 : ((u * p + w * m : ℤ) : Zb) ∈ P := by
      push_cast
      exact P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hm)
    rw [e] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using h1))

theorem nat_mem {n : ℕ} {P : Ideal Zb} : (n : 𝓞 k) ∈ P.under (𝓞 k) ↔ (n : Zb) ∈ P := by
  simp [Ideal.under, Ideal.mem_comap]

theorem sq_mem {p : ℕ} {r : Qb} (hr : r ^ 2 = -(p : Qb)) (hrk : r ∈ k) {P : Ideal Zb} [hP : P.IsPrime] (hpP : (p : Zb) ∈ P) :
    (p : 𝓞 k) ∈ (P.under (𝓞 k)) ^ 2 := by
  have hi : IsIntegral ℤ (⟨r, hrk⟩ : k) := (isIntegral_algebraMap_iff (B := Qb)).1 (root_int hr)
  let R : 𝓞 k := (⟨_, hi⟩ : integralClosure ℤ k)
  have hRR : algebraMap (𝓞 k) Zb R = hR hr := rfl
  have h3 : hR hr * hR hr = -(p : Zb) := by
    apply NumberField.RingOfIntegers.ext
    show ((hR hr : Zb) : Qb) * ((hR hr : Zb) : Qb) = -(p : Qb)
    rw [coe_hR_eq, ← hr]; ring
  have h2 : hR hr ∈ P := by
    rcases hP.mem_or_mem (show hR hr * hR hr ∈ P by rw [h3]; exact P.neg_mem hpP) with a | a <;> exact a
  have h4 : R ∈ P.under (𝓞 k) := by rw [Ideal.under, Ideal.mem_comap, hRR]; exact h2
  have h5 : R * R = -(p : 𝓞 k) := by
    apply (FaithfulSMul.algebraMap_injective (𝓞 k) Zb)
    rw [map_mul, hRR, h3, map_neg, map_natCast]
  have h6 : (p : 𝓞 k) = -(R ^ 2) := by rw [sq, h5, neg_neg]
  rw [h6]
  exact Ideal.neg_mem_iff _ |>.2 (Ideal.pow_mem_pow h4 2)

theorem not_unr (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {P : Ideal Zb} [hP : P.IsMaximal] (hv : P.under (𝓞 k) = v.asIdeal) {n : ℕ}
    (hn : (n : 𝓞 k) ∈ v.asIdeal) (hn2 : (n : 𝓞 k) ∉ v.asIdeal ^ 2) (hq : (n : 𝓞 k') ∈ (P.under (𝓞 k')) ^ 2) :
    ¬ AutomorphicTensorProduct.UnrIn h v := fun hu => by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have hm := Q.mem_primesOver h hv
  have he := (Q.ramification_inertia_unramified_place h v).1 hu _ hm
  haveI := hm.1
  haveI := hm.2
  exact not_sq v.ne_bot hn hn2 he (by simpa using hq)

theorem split_sq (h : k ≤ k') {v : AutomorphicTensorProduct.Pl k} {P : Ideal Zb} [hP : P.IsMaximal] (hv : P.under (𝓞 k) = v.asIdeal) {n : ℕ}
    (hs : AutomorphicTensorProduct.SplitIn h v) (hn : (n : 𝓞 k) ∈ v.asIdeal) (hn2 : (n : 𝓞 k) ∉ v.asIdeal ^ 2) :
    (n : 𝓞 k') ∉ (P.under (𝓞 k')) ^ 2 := fun hq => by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have hm := Q.mem_primesOver h hv
  have he := (Q.split_ramificationIdx_inertiaDeg h v).1 hs _ hm
  haveI := hm.1
  haveI := hm.2
  exact not_sq v.ne_bot hn hn2 (Nat.eq_one_of_mul_eq_one_right he) (by simpa using hq)
end BaseChangeAndInduction.QuadraticRadicalTower
end
end
