import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InducedModules.Shapiro

noncomputable section

namespace PadicSections
namespace G
namespace QuotientSectionOrbits

open FiniteCoefficientResidues InducedModuleAugmentationCriterion ShapiroThroughQuotient

variable {l : ℕ} (D : SdDatum l) (N : Subgroup (DatumQuotientGroup D)) [N.Normal]

local notation3 "ρ " g:max => ((QuotientGroup.mk' (sdJ D) g : DatumQuotientGroup D) : DatumQuotientGroup D ⧸ N)
local notation3 "NP" => N.comap (QuotientGroup.mk' (sdJ D))

def sec (y : DatumQuotientGroup D ⧸ N) : D.E := Quotient.out (Quotient.out y : DatumQuotientGroup D)

theorem sec_spec (y : DatumQuotientGroup D ⧸ N) : ρ (sec D N y) = y := by
  unfold sec
  rw [QuotientGroup.mk'_apply, QuotientGroup.out_eq', QuotientGroup.out_eq']

theorem quotient_mk_generator_eq_one : (QuotientGroup.mk' (sdJ D) D.de : DatumQuotientGroup D) = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _
    (Subgroup.subset_normalClosure (Set.mem_singleton _)))

theorem quotient_de_eq_one : ρ D.de = 1 := by rw [quotient_mk_generator_eq_one]; rfl

theorem fin (hN : IsOpen (N : Set (DatumQuotientGroup D))) : Finite (DatumQuotientGroup D ⧸ N) :=
  Subgroup.quotient_finite_of_isOpen N hN

theorem isOpen_preimage_subgroup (hN : IsOpen (N : Set (DatumQuotientGroup D))) : IsOpen ((NP : Subgroup D.E) : Set D.E) :=
  hN.preimage QuotientGroup.continuous_mk

theorem rho_one_iff (x : D.E) : ρ x = 1 ↔ x ∈ NP := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_comap]

theorem rho_mul (x y : D.E) : ρ (x * y) = ρ x * ρ y := by
  rw [map_mul, QuotientGroup.mk_mul]

theorem rho_inv (x : D.E) : ρ (x⁻¹) = (ρ x)⁻¹ := by
  rw [map_inv, QuotientGroup.mk_inv]

theorem map_mem_zpowers_of_mem_topologicalClosure (hN : IsOpen (N : Set (DatumQuotientGroup D))) (g z : D.E)
    (hz : z ∈ (Subgroup.zpowers g).topologicalClosure) : ρ z ∈ Subgroup.zpowers (ρ g) := by
  let r : D.E →* DatumQuotientGroup D ⧸ N := (QuotientGroup.mk' N).comp (QuotientGroup.mk' (sdJ D))
  let K := (Subgroup.zpowers (r g)).comap r
  have hle : NP ≤ K := by
    intro x hx
    have : r x = 1 := (rho_one_iff D N x).2 hx
    show r x ∈ Subgroup.zpowers (r g)
    rw [this]; exact Subgroup.one_mem _
  have hKo : IsOpen (K : Set D.E) := Subgroup.isOpen_mono hle (isOpen_preimage_subgroup D N hN)
  have hKc : IsClosed (K : Set D.E) := Subgroup.isClosed_of_isOpen K hKo
  have hzK : Subgroup.zpowers g ≤ K := by
    rw [Subgroup.zpowers_le]; exact Subgroup.mem_zpowers _
  exact Subgroup.topologicalClosure_minimal _ hzK hKc hz

def st : Setoid (Option (Fin D.r) × D.E) where
  r := definesSamePlace (sdGen D) NP
  iseqv := by
    refine ⟨fun x => ⟨rfl, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨h1, h, hh, z, hz, e⟩
      refine ⟨h1.symm, h⁻¹, Subgroup.inv_mem _ hh, z⁻¹, ?_, ?_⟩
      · rw [← h1]; exact Subgroup.inv_mem _ hz
      · rw [e]; group
    · rintro x y w ⟨h1, h, hh, z, hz, e⟩ ⟨h1', h', hh', z', hz', e'⟩
      refine ⟨h1.trans h1', h' * h, Subgroup.mul_mem _ hh' hh, z * z', ?_, ?_⟩
      · exact Subgroup.mul_mem _ hz (by rw [h1]; exact hz')
      · rw [e', e]; group

theorem sim_q (hN : IsOpen (N : Set (DatumQuotientGroup D))) {i : Option (Fin D.r)} {y y' : DatumQuotientGroup D ⧸ N}
    (h : definesSamePlace (sdGen D) NP (i, (sec D N y)⁻¹) (i, (sec D N y')⁻¹)) :
    ∃ z ∈ Subgroup.zpowers (ρ (sdGen D i)), y' = z * y := by
  obtain ⟨-, h, hh, z, hz, e⟩ := h
  have e2 := congrArg (fun x => ρ x) e
  simp only [rho_mul, rho_inv, sec_spec, (rho_one_iff D N h).2 hh, one_mul] at e2
  refine ⟨(ρ z)⁻¹, Subgroup.inv_mem _ (map_mem_zpowers_of_mem_topologicalClosure D N hN _ z hz), ?_⟩
  rw [← inv_inv y', e2]; group

theorem hrep (q : Quotient (st D N)) :
    ∃ p : Option (Fin D.r) × (DatumQuotientGroup D ⧸ N), Quotient.mk (st D N) (p.1, (sec D N p.2)⁻¹) = q := by
  induction q using Quotient.inductionOn with
  | h x =>
    refine ⟨(x.1, (ρ x.2)⁻¹), Quotient.sound ?_⟩
    show definesSamePlace (sdGen D) NP _ _
    refine ⟨rfl, x.2 * sec D N (ρ x.2)⁻¹, ?_, 1, Subgroup.one_mem _, by group⟩
    rw [← rho_one_iff, rho_mul, sec_spec, mul_inv_cancel]

def placeRepresentative (q : Quotient (st D N)) : Option (Fin D.r) × D.E :=
  ((Classical.choose (hrep D N q)).1, (sec D N (Classical.choose (hrep D N q)).2)⁻¹)

theorem rep_class (q : Quotient (st D N)) : Quotient.mk (st D N) (placeRepresentative D N q) = q :=
  Classical.choose_spec (hrep D N q)

theorem finite_place_quotient (hN : IsOpen (N : Set (DatumQuotientGroup D))) : Finite (Quotient (st D N)) := by
  have := fin D N hN
  exact Finite.of_surjective (fun p : Option (Fin D.r) × (DatumQuotientGroup D ⧸ N) =>
    Quotient.mk (st D N) (p.1, (sec D N p.2)⁻¹)) (hrep D N)

open Classical in
def PlaceRepresentativeSystem (hN : IsOpen (N : Set (DatumQuotientGroup D))) : Finset (Option (Fin D.r) × D.E) :=
  @Finset.image _ _ _ (placeRepresentative D N) (@Finset.univ _ (@Fintype.ofFinite _ (finite_place_quotient D N hN)))

theorem mem_placeRepresentatives_iff (hN : IsOpen (N : Set (DatumQuotientGroup D))) (x : Option (Fin D.r) × D.E) :
    x ∈ PlaceRepresentativeSystem D N hN ↔ ∃ q, placeRepresentative D N q = x := by
  classical
  unfold PlaceRepresentativeSystem
  rw [Finset.mem_image]
  simp

theorem sdReps_placeRepresentatives (hN : IsOpen (N : Set (DatumQuotientGroup D))) : sdReps (sdGen D) NP (PlaceRepresentativeSystem D N hN) := by
  constructor
  · intro x
    refine ⟨placeRepresentative D N (Quotient.mk (st D N) x), (mem_placeRepresentatives_iff D N hN _).2 ⟨_, rfl⟩, ?_⟩
    exact Quotient.exact (rep_class D N _)
  · intro y hy y' hy' hyy
    obtain ⟨q, rfl⟩ := (mem_placeRepresentatives_iff D N hN _).1 hy
    obtain ⟨q', rfl⟩ := (mem_placeRepresentatives_iff D N hN _).1 hy'
    have : Quotient.mk (st D N) (placeRepresentative D N q) = Quotient.mk (st D N) (placeRepresentative D N q') :=
      Quotient.sound hyy
    rw [rep_class, rep_class] at this
    rw [this]

theorem snd_eq_inv_sec_of_mem_representatives (hN : IsOpen (N : Set (DatumQuotientGroup D))) {x : Option (Fin D.r) × D.E}
    (hx : x ∈ PlaceRepresentativeSystem D N hN) : ∃ y, x.2 = (sec D N y)⁻¹ := by
  obtain ⟨q, rfl⟩ := (mem_placeRepresentatives_iff D N hN _).1 hx
  exact ⟨_, rfl⟩

theorem rep_near (q : Quotient (st D N)) (x : Option (Fin D.r) × D.E)
    (hq : Quotient.mk (st D N) x = q) : definesSamePlace (sdGen D) NP (placeRepresentative D N q) x := by
  subst hq; exact Quotient.exact (rep_class D N _)

theorem none_inv_sec_mem_representatives (hN : IsOpen (N : Set (DatumQuotientGroup D))) (y : DatumQuotientGroup D ⧸ N) :
    ((none : Option (Fin D.r)), (sec D N y)⁻¹) ∈ PlaceRepresentativeSystem D N hN := by
  set q := Quotient.mk (st D N) ((none : Option (Fin D.r)), (sec D N y)⁻¹)
  have hn := rep_near D N q _ rfl
  have h1 : (placeRepresentative D N q).1 = none := hn.1
  have hr : placeRepresentative D N q = (none, (sec D N (Classical.choose (hrep D N q)).2)⁻¹) := by
    rw [← h1]; rfl
  rw [hr] at hn
  obtain ⟨z, hz, hzy⟩ := sim_q D N hN hn
  have : ρ (sdGen D none) = 1 := quotient_de_eq_one D N
  rw [this, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hz
  rw [hz, one_mul] at hzy
  rw [mem_placeRepresentatives_iff]
  exact ⟨q, by rw [hr, ← hzy]⟩

theorem exists_representative_in_zpowers_orbit (hN : IsOpen (N : Set (DatumQuotientGroup D))) (i : Fin D.r) (y' : DatumQuotientGroup D ⧸ N) :
    ∃ y, (some i, (sec D N y)⁻¹) ∈ PlaceRepresentativeSystem D N hN ∧ ∃ z ∈ Subgroup.zpowers (ρ (D.c i)), y' = z * y := by
  set q := Quotient.mk (st D N) (some i, (sec D N y')⁻¹)
  have hn := rep_near D N q _ rfl
  have h1 : (placeRepresentative D N q).1 = some i := hn.1
  have hr : placeRepresentative D N q = (some i, (sec D N (Classical.choose (hrep D N q)).2)⁻¹) := by
    rw [← h1]; rfl
  rw [hr] at hn
  obtain ⟨z, hz, hzy⟩ := sim_q D N hN hn
  exact ⟨_, by rw [mem_placeRepresentatives_iff, ← hr]; exact ⟨q, rfl⟩, z, hz, hzy⟩

theorem sum_placeRepresentatives (hN : IsOpen (N : Set (DatumQuotientGroup D))) [Fintype (DatumQuotientGroup D ⧸ N)] {B : Type} [AddCommGroup B]
    (F : Option (Fin D.r) × D.E → B) :
    ∑ x ∈ PlaceRepresentativeSystem D N hN, F x = ∑ y, F (none, (sec D N y)⁻¹) +
      ∑ x ∈ PlaceRepresentativeSystem D N hN, (if x.1 = none then 0 else F x) := by
  classical
  have hs : ∀ x, F x = (if x.1 = none then F x else 0) + (if x.1 = none then 0 else F x) := by
    intro x; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => hs x), Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  have hfe : (PlaceRepresentativeSystem D N hN).filter (fun x => x.1 = none) =
      Finset.univ.image (fun y => ((none : Option (Fin D.r)), (sec D N y)⁻¹)) := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_filter] at hx
      obtain ⟨y, hy⟩ := snd_eq_inv_sec_of_mem_representatives D N hN hx.1
      exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, Prod.ext hx.2.symm hy.symm⟩
    · intro hx
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_filter.2 ⟨none_inv_sec_mem_representatives D N hN y, rfl⟩
  rw [hfe, Finset.sum_image]
  intro a _ b _ hab
  have h2 : (sec D N a)⁻¹ = (sec D N b)⁻¹ := congrArg Prod.snd hab
  have h3 := congrArg (fun x => ρ x) (inv_injective h2)
  simp only [sec_spec] at h3
  exact h3

end QuotientSectionOrbits
end G
end PadicSections

end
