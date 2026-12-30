import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.SpecializationLeviOperators
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F8c_cheb
open ArtinSoluble ArtinSoluble.Main Filter Topology
open DworkFamily.St (Gal AbsGaloisRat)
open ArtinGalois.Fam (Base Datum Lies)

open scoped Classical in
def cs {A : DworkFamily.St.Fld} [NumberField A] (s : RamanujanSelberg.Pl A) : ℕ :=
  if h : ∃ v : QPlace, Lies v.ideal s then h.choose.char else 0

theorem char_lies {A : DworkFamily.St.Fld} [NumberField A] {v v' : QPlace} {s : RamanujanSelberg.Pl A}
    (h : Lies v.ideal s) (h' : Lies v'.ideal s) : v'.char = v.char := by
  apply QPlace.char_eq_of_mem (QPlace.char_prime v)
  have h1 : ((v.char : NumberField.RingOfIntegers A)) ∈ s.asIdeal := by
    rw [← h.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact QPlace.char_mem v
  rw [← h'.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
  exact h1

theorem cs_eq {A : DworkFamily.St.Fld} [NumberField A] {v : QPlace} {s : RamanujanSelberg.Pl A} (h : Lies v.ideal s) :
    v.char = cs s := by
  have he : ∃ v : QPlace, Lies v.ideal s := ⟨v, h⟩
  rw [cs, dif_pos he]
  exact char_lies he.choose_spec h

variable {B : Base} (D : Datum B)

def bd (n : ℕ) : ℕ := (∑ s ∈ D.S0, cs s) + ∑ i : Fin D.r, cs (D.q i n)

theorem cs_le_S0 {s : RamanujanSelberg.Pl D.F} (hs : s ∈ D.S0) (n : ℕ) : cs s ≤ bd D n :=
  (Finset.single_le_sum (f := fun s => cs s) (fun _ _ => Nat.zero_le _) hs).trans (Nat.le_add_right _ _)

theorem cs_le_q (i : Fin D.r) (n : ℕ) : cs (D.q i n) ≤ bd D n :=
  (Finset.single_le_sum (f := fun i => cs (D.q i n)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_left _ _)

theorem primeSet : IsPrimeSet (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D) (ArtinGalois.Fam.FamilyThroughAnchor.SR D) := by
  refine ⟨fun g hg w hw => ?_, ?_⟩
  · obtain ⟨a, u, ha, rfl, hc⟩ := hw
    exact ⟨g * a, u, mul_mem hg ha, (mul_smul g a _).symm, hc⟩
  · refine ((D.S0.finite_toSet.image fun s => (Germ.const (cs s) : Germ (NatHyperfilter : Filter ℕ) ℕ)).union
      (Set.finite_range fun i : Fin D.r => ((fun n => cs (D.q i n) : ℕ → ℕ) : Germ (NatHyperfilter : Filter ℕ) ℕ))).subset ?_
    rintro _ ⟨w, ⟨a, u, -, rfl, hc⟩, rfl⟩
    rw [Place.char_smul, Place.char_ofSeq]
    rcases hc with ⟨s, hs, hl⟩ | ⟨i, hl⟩
    · exact .inl ⟨s, hs, Germ.coe_eq.2 (.of_forall fun n => (cs_eq (hl n)).symm)⟩
    · exact .inr ⟨i, Germ.coe_eq.2 (hl.mono fun n h => (cs_eq h).symm)⟩

theorem ofSeq_notMem_of_lt_residueChar {v : ℕ → QPlace} (hb : ∀ n, bd D n < (v n).char) :
    Place.ofSeq B.p v ∉ ArtinGalois.Fam.FamilyThroughAnchor.SR D := by
  rintro ⟨a, u, -, he, hc⟩
  have hch : ∀ᶠ n in NatHyperfilter, (v n).char = (u n).char := by
    have := congrArg Place.char he
    rw [Place.char_smul, Place.char_ofSeq, Place.char_ofSeq] at this
    exact Germ.coe_eq.1 this
  rcases hc with ⟨s, hs, hl⟩ | ⟨i, hl⟩
  · obtain ⟨n, hn⟩ := hch.exists
    have := hb n
    rw [hn, cs_eq (hl n)] at this
    exact absurd (cs_le_S0 D hs n) (not_le.2 this)
  · obtain ⟨n, hn, h2⟩ := (hch.and hl).exists
    have := hb n
    rw [hn, cs_eq h2] at this
    exact absurd (cs_le_q D i n) (not_le.2 this)

theorem off {v : ℕ → QPlace} (hb : ∀ n, bd D n < (v n).char) :
    ArtinGalois.Fam.Off D (fun n => LayerFamilies.pl D.K (v n)) := by
  refine .of_forall fun n => ?_
  rintro ⟨u, hu, hov⟩
  rw [(LayerFamilies.place_lies_over_iff D.hFK).1 hov] at hu
  have hc := cs_eq (v := v n) (s := LayerFamilies.pl D.F (v n)) ⟨inferInstance, rfl⟩
  have := hb n
  rcases hu with h0 | h1
  · rw [hc] at this; exact absurd (cs_le_S0 D h0 n) (not_le.2 this)
  · simp only [Datum.AuxiliaryPlaceSet₂] at h1
    split_ifs at h1 with hn0
    · exact h1
    · obtain ⟨i, hi⟩ := h1
      rw [hc, ← hi] at this; exact absurd (cs_le_q D i n) (not_le.2 this)

theorem fieldSeq : Z.IsFieldSeq (ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK D) (fun _ => Gal D.K) := by
  intro s
  have ho : IsOpen (Gal D.K : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen _
  have hc : IsClosed (Gal D.K : Set AbsGaloisRat) := Subgroup.isClosed_of_isOpen _ ho
  show toAbsoluteGalois B.p (ofSeq B.p s) ∈ Gal D.K ↔ _
  rw [toAbsGaloisRat_ofSeq]
  exact ⟨fun h => (tendsto_ultralimit s).eventually (ho.mem_nhds h), fun h => hc.mem_of_tendsto (tendsto_ultralimit s) h⟩

theorem isFrob_inv_of_isFrob {v : QPlace} {ψ : AbsGaloisRat} (h : Z.IsFrob (Gal D.K) v ψ) : DworkFamily.St.IsFrob D.K v.ideal ψ⁻¹ := by
  obtain ⟨hm, φ0, hφ0, hi⟩ := h
  refine ⟨inv_mem hm, fun x => ?_⟩
  rw [LayerFamilies.qN_eq_absNorm_pl, LayerFamilies.absNorm_place]
  have h1 := LayerFamilies.frob_pow (g := φ0⁻¹) (q := v.char) hφ0 (Z.resDeg (Gal D.K) v) x
  set i := (φ0 ^ Z.resDeg (Gal D.K) v)⁻¹ * ψ
  have hψ : ψ⁻¹ = i⁻¹ * φ0⁻¹ ^ Z.resDeg (Gal D.K) v := by simp [i, inv_pow]
  have h2 := AddSubgroup.mem_inertia.1 (inv_mem hi) (φ0⁻¹ ^ Z.resDeg (Gal D.K) v • x)
  rw [hψ, mul_smul]
  have := add_mem h2 h1
  rw [sub_add_sub_cancel] at this
  exact this

end ArtinGaloisProofs.F8c_cheb
