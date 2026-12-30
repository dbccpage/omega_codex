import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.PointwiseColumnBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.NormBounds
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

def vv (u : RamanujanSelberg.Pl k) : RamanujanSelberg.Pl k := if Chosen u then u else conjOf u

theorem chosen_representativePlace (u : RamanujanSelberg.Pl k) : Chosen (vv u) := by
  unfold vv; split_ifs with h
  · exact h
  · exact (ArtinGaloisProofs.g1true.chosen_or u).resolve_left h

def vOf (u : RamanujanSelberg.Pl k) : (places k).V := (⟨vv u, chosen_representativePlace u⟩ : {w : RamanujanSelberg.Pl k // Chosen w})

theorem vOf_val' (u : RamanujanSelberg.Pl k) : (vOf u).1 = vv u := rfl

theorem eq_representativePlace_or_conj (u : RamanujanSelberg.Pl k) : u = vv u ∨ u = conjOf (vv u) := by
  unfold vv; split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (ArtinGaloisProofs.g1true.conjOf_conjOf u).symm

theorem vv_conjOf (u : RamanujanSelberg.Pl k) : vv (conjOf u) = vv u := by
  unfold vv
  by_cases h : Chosen u
  · by_cases h' : Chosen (conjOf u)
    · rw [if_pos h', if_pos h, ArtinGaloisProofs.g1true.conjOf_of_chosen h h']
    · rw [if_neg h', if_pos h, ArtinGaloisProofs.g1true.conjOf_conjOf]
  · have h' : Chosen (conjOf u) := (ArtinGaloisProofs.g1true.chosen_or u).resolve_left h
    rw [if_pos h', if_neg h]

theorem vv_eq_self_of_chosen {u : RamanujanSelberg.Pl k} (h : Chosen u) : vv u = u := by unfold vv; rw [if_pos h]

theorem vv_eq_iff_eq_or_eq_conjOf (u : RamanujanSelberg.Pl k) (v : RamanujanSelberg.Pl k) (hv : Chosen v) : vv u = v ↔ u = v ∨ u = conjOf v := by
  constructor
  · rintro rfl; exact eq_representativePlace_or_conj u
  · rintro (rfl | rfl)
    · exact vv_eq_self_of_chosen hv
    · rw [vv_conjOf, vv_eq_self_of_chosen hv]

theorem vOf_eq_iff (u : RamanujanSelberg.Pl k) (v : (places k).V) : vOf u = v ↔ u = v.1 ∨ u = conjOf v.1 := by
  rw [← vv_eq_iff_eq_or_eq_conjOf u v.1 v.2]
  constructor
  · intro h; rw [← h]; rfl
  · intro h; exact Subtype.ext h

theorem q_conj (u : RamanujanSelberg.Pl k) : RamanujanSelberg.q (conjOf u) = RamanujanSelberg.q u := by
  unfold RamanujanSelberg.q; rw [ArtinGaloisProofs.g1true.absNorm_conjOf]

theorem residueCard_representativePlace (u : RamanujanSelberg.Pl k) : RamanujanSelberg.q (vv u) = RamanujanSelberg.q u := by
  rcases eq_representativePlace_or_conj u with h | h
  · rw [← h]
  · conv_rhs => rw [h]
    rw [q_conj]

theorem q_pos' (u : RamanujanSelberg.Pl k) : 0 < RamanujanSelberg.q u := by
  unfold RamanujanSelberg.q; exact_mod_cast (lt_trans zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm u))

theorem q_one' (u : RamanujanSelberg.Pl k) : 1 ≤ RamanujanSelberg.q u := by
  unfold RamanujanSelberg.q; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm u).le

def above (v : (places k).V) : Finset (RamanujanSelberg.Pl k) := {v.1, conjOf v.1}

theorem prod_regroup (S : Finset (RamanujanSelberg.Pl k)) (c : ℤ) :
    ∏ u ∈ S, RamanujanSelberg.q u ^ c = ∏ v ∈ S.image vOf, RamanujanSelberg.q v.1 ^ (c * ((above v).filter (· ∈ S)).card) := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := vOf) (t := S.image vOf) (fun u hu => Finset.mem_image_of_mem _ hu)]
  refine Finset.prod_congr rfl fun v _ => ?_
  have hset : S.filter (fun u => vOf u = v) = (above v).filter (· ∈ S) := by
    ext u
    simp only [Finset.mem_filter, above, Finset.mem_insert, Finset.mem_singleton, vOf_eq_iff]
    tauto
  have hq : ∀ u ∈ (above v).filter (· ∈ S), RamanujanSelberg.q u ^ c = RamanujanSelberg.q v.1 ^ c := by
    intro u hu
    have : u ∈ above v := (Finset.mem_filter.1 hu).1
    simp only [above, Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · rw [h]
    · rw [h, q_conj]
  rw [hset, Finset.prod_congr rfl hq, Finset.prod_const, ← zpow_natCast, ← _root_.zpow_mul, mul_comm]

end ArtinGaloisProofs.SliceLevelBound
