import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.BaseChangeFamilies
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z
open scoped Pointwise
open ArtinGalois.Fam (Datum FamilyThroughAnchor Lies)
open DworkFamily.St (Fld Gal)
namespace ArtinGaloisProofs.SliceBaseFamily
variable {B : ArtinGalois.Fam.Base} (D : Datum B)

theorem fieldSeq : IsFieldSeq (LimitField.ofField B.p D.K).toSubgroup fun _ => D.K.fixingSubgroup :=
  fun s => toGQ_ofSeq_mem_iff_eventually ⟨D.K.fixingSubgroup, D.K.fixingSubgroup_isOpen⟩ s

def plK (v : QPlace) : RamanujanSelberg.Pl D.K :=
  ⟨v.ideal.under (𝓞 D.K), inferInstance,
    Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩

theorem lies_placeBelow (v : QPlace) : Lies v.ideal (plK D v) := ⟨v.isMaximal, rfl⟩

theorem eq_placeBelow_of_lies {v : QPlace} {w : RamanujanSelberg.Pl D.K} (h : Lies v.ideal w) : w = plK D v :=
  IsDedekindDomain.HeightOneSpectrum.ext h.2.symm

theorem placeBelow_smul {v : QPlace} {g : GQ} (hg : g ∈ D.K.fixingSubgroup) : plK D (g • v) = plK D v := by
  refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  show algebraMap (𝓞 D.K) AlgebraicIntegers₃ a ∈ g • v.ideal ↔ algebraMap (𝓞 D.K) AlgebraicIntegers₃ a ∈ v.ideal
  have h : g⁻¹ • algebraMap (𝓞 D.K) AlgebraicIntegers₃ a = algebraMap (𝓞 D.K) AlgebraicIntegers₃ a := by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) _ (a : D.K).2
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, h]

theorem eventually_placeBelow_eq_of_mem_prime {v v' : ℕ → QPlace}
    (h : Place.ofSeq B.p v' ∈ (Place.ofSeq B.p v).prime (LimitField.ofField B.p D.K)) :
    ∀ᶠ n in NatHyperfilter, plK D (v' n) = plK D (v n) :=
  ((fieldSeq D).prime v v').1 h |>.mono fun n ⟨g, hg, e⟩ => by rw [← e, placeBelow_smul D hg]

theorem char_of_lies {A : Fld} [NumberField A] {v : QPlace} {s : RamanujanSelberg.Pl A} (h : Lies v.ideal s) :
    v.char = ringChar (𝓞 A ⧸ s.asIdeal) := by
  refine ringChar.eq_iff.2 ⟨fun k => ?_⟩
  rw [← ringChar.spec, ← map_natCast (Ideal.Quotient.mk v.ideal), ← map_natCast (Ideal.Quotient.mk s.asIdeal),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, ← h.2, Ideal.mem_comap, map_natCast]

theorem smul_mem_badPlaces {g : 𝔾 B.p} (hg : g ∈ LimitField.ofField B.p D.K) {w : Place B.p} (hw : w ∈ FamilyThroughAnchor.SR D) :
    g • w ∈ FamilyThroughAnchor.SR D := by
  obtain ⟨g', v, hg', rfl, h⟩ := hw
  exact ⟨g * g', v, mul_mem hg hg', smul_smul _ _ _, h⟩

theorem smul_mem_badPlaces_iff {g : 𝔾 B.p} (hg : g ∈ LimitField.ofField B.p D.K) {w : Place B.p} :
    g • w ∈ FamilyThroughAnchor.SR D ↔ w ∈ FamilyThroughAnchor.SR D :=
  ⟨fun h => by simpa using smul_mem_badPlaces D (inv_mem hg) h, smul_mem_badPlaces D hg⟩

theorem level : IsLevel (LimitField.ofField B.p D.K) (FamilyThroughAnchor.SR D) := by
  have := D.nF
  refine { stable := fun g hg w hw => smul_mem_badPlaces D hg hw, finite := ?_, pPlaces_subset := ?_ }
  · refine Set.Finite.subset
      (((D.S0.finite_toSet.image fun s => (↑(fun _ : ℕ => ringChar (𝓞 D.F ⧸ s.asIdeal)) :
        Germ (NatHyperfilter : Filter ℕ) ℕ))).union
        (Set.finite_range fun i : Fin D.r => (↑(fun n : ℕ => ringChar (𝓞 D.F ⧸ (D.q i n).asIdeal)) :
        Germ (NatHyperfilter : Filter ℕ) ℕ))) ?_
    rintro _ ⟨_, ⟨g, v, -, rfl, h⟩, rfl⟩
    rw [Place.Aux.char_eq]
    rcases h with ⟨s, hs, h⟩ | ⟨i, h⟩
    · exact .inl ⟨s, hs, Germ.coe_eq.2 (.of_forall fun n => (char_of_lies (h n)).symm)⟩
    · exact .inr ⟨i, Germ.coe_eq.2 (h.mono fun n hn => (char_of_lies hn).symm)⟩
  · intro w hw
    obtain ⟨v, g, hg, e⟩ := exists_ofSeq_mem_prime (LimitField.ofField B.p D.K) w
    refine (smul_mem_badPlaces_iff D hg).1 (e ▸ ?_)
    have hc : ∀ᶠ n in NatHyperfilter, (v n).char = B.p := by
      have h1 : (Place.ofSeq B.p v).char = Germ.const B.p := by
        rw [← e, Place.Aux.char_smul]; exact hw
      rw [Place.char_ofSeq] at h1
      exact Germ.coe_eq.1 h1
    let P : ℕ → RamanujanSelberg.Pl D.F := fun n => ⟨(v n).ideal.under (𝓞 D.F), inferInstance,
      Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩
    have hS : ∀ᶠ n in NatHyperfilter, ∃ s : D.S0, P n = s.1 := hc.mono fun n hn => ⟨⟨P n, D.hS0 _ (by
      show (B.p : 𝓞 D.F) ∈ (v n).ideal.under (𝓞 D.F)
      rw [Ideal.mem_comap, map_natCast, ← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ringChar.spec, ← hn]
      exact dvd_rfl)⟩, rfl⟩
    obtain ⟨s, hs⟩ := Ultrafilter.eventually_exists_iff.1 hS
    obtain ⟨n₀, hn₀⟩ := hs.exists
    classical
    let v' : ℕ → QPlace := fun n => if P n = s.1 then v n else v n₀
    have hv' : Place.ofSeq B.p v = Place.ofSeq B.p v' :=
      Place.ofSeq_congr (hs.mono fun n hn => (if_pos hn).symm)
    refine ⟨1, v', one_mem _, by rw [one_smul, hv'], .inl ⟨s.1, s.2, fun n => ?_⟩⟩
    by_cases h : P n = s.1
    · rw [show v' n = v n from if_pos h, ← h]; exact ⟨(v n).isMaximal, rfl⟩
    · rw [show v' n = v n₀ from if_neg h, ← hn₀]; exact ⟨(v n₀).isMaximal, rfl⟩

open Classical in
def repr (w : Place B.p) : ℕ → QPlace :=
  @Classical.epsilon (ℕ → QPlace) ⟨(exists_ofSeq_mem_prime (LimitField.ofField B.p D.K) w).choose⟩
    fun v => Place.ofSeq B.p v ∈ w.prime (LimitField.ofField B.p D.K)

theorem repr_spec (w : Place B.p) : Place.ofSeq B.p (repr D w) ∈ w.prime (LimitField.ofField B.p D.K) :=
  Classical.epsilon_spec (exists_ofSeq_mem_prime _ w)

theorem repr_smul {g : 𝔾 B.p} (hg : g ∈ LimitField.ofField B.p D.K) (w : Place B.p) :
    repr D (g • w) = repr D w := by
  have h : (g • w).prime (LimitField.ofField B.p D.K) = w.prime (LimitField.ofField B.p D.K) :=
    Place.prime_eq_of_mem ⟨g, hg, rfl⟩
  simp only [repr, h]

theorem repr_ofSeq (v : ℕ → QPlace) : ∀ᶠ n in NatHyperfilter, plK D (repr D (Place.ofSeq B.p v) n) = plK D (v n) :=
  eventually_placeBelow_eq_of_mem_prime D (repr_spec D _)

theorem repr_notMem {v : ℕ → QPlace} (hv : Place.ofSeq B.p v ∉ FamilyThroughAnchor.SR D) :
    Place.ofSeq B.p (repr D (Place.ofSeq B.p v)) ∉ FamilyThroughAnchor.SR D := by
  obtain ⟨g, hg, e⟩ := repr_spec D (Place.ofSeq B.p v)
  exact fun h => hv ((smul_mem_badPlaces_iff D hg).1 (e.symm ▸ h))

end ArtinGaloisProofs.SliceBaseFamily
