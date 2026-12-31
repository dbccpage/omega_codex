import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.RadicalStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.DiagonalElement
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AugmentationLimit
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)
open ArtinGalois.Fam

section gen
variable {p : ℕ} {O G : Type} [CommRing O] [CommGroup G] [TopologicalSpace G]

lemma aug_lim {x : ℕ → ArtinSoluble.Iwasawa O G} {τ : ArtinSoluble.Iwasawa O G} (h : IsIwasawaUltralimit p x τ) (j : ℕ) :
    ∀ᶠ n in NatHyperfilter₂, ArtinSoluble.Iwasawa.aug O G (x n) - ArtinSoluble.Iwasawa.aug O G τ ∈ Ideal.span {(p : O) ^ j} := by
  filter_upwards [h ⊤ j] with n hn
  set E := ArtinSoluble.Iwasawa.evalLevel (RingHom.id O) (1 : G →* Oˣ) (⊤ : OpenSubgroup G) (fun _ _ => rfl)
  have h1 := Ideal.mem_map_of_mem E hn
  rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast] at h1
  rw [ArtinSoluble.Iwasawa.aug_eq ⊤, ArtinSoluble.Iwasawa.aug_eq ⊤, ← map_sub, ← map_sub]
  exact h1
end gen

variable {B : Base}

lemma p_max (hO : CoefficientRingProperties) (c : Coef B) :
    ∃ (_ : IsLocalRing c.O), (∀ o : c.O, IsUnit o ↔ ‖(o : Ql B.p)‖ = 1) ∧ (B.p : c.O) ∈ IsLocalRing.maximalIdeal c.O := by
  obtain ⟨⟨_, hdvr, -, -, hunit, -⟩, -⟩ := hO B c
  refine ⟨inferInstance, hunit, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
  push_cast
  exact ArtinGaloisProofs.GroupRingAugmentation₂.norm_p_lt.ne

lemma unit_of_lim (hO : CoefficientRingProperties) {c : Coef B} {G : Type} [CommGroup G] [TopologicalSpace G]
    {x : ℕ → ArtinSoluble.Iwasawa c.O G} {τ : ArtinSoluble.Iwasawa c.O G} (h : IsIwasawaUltralimit B.p x τ)
    (hx : ∀ᶠ n in NatHyperfilter₂, IsUnit (ArtinSoluble.Iwasawa.aug c.O G (x n))) : IsUnit (ArtinSoluble.Iwasawa.aug c.O G τ) := by
  obtain ⟨_, -, hp⟩ := p_max hO c
  obtain ⟨n, hn1, hn2⟩ := ((aug_lim h 1).and hx).exists
  rw [pow_one, Ideal.mem_span_singleton'] at hn1
  obtain ⟨a, ha⟩ := hn1
  have hm : a * (B.p : c.O) ∈ IsLocalRing.maximalIdeal c.O := Ideal.mul_mem_left _ _ hp
  have e : ArtinSoluble.Iwasawa.aug c.O G τ = ArtinSoluble.Iwasawa.aug c.O G (x n) - a * B.p := by rw [ha]; ring
  rw [e]
  by_contra hne
  have h1 : ArtinSoluble.Iwasawa.aug c.O G (x n) - a * B.p ∈ IsLocalRing.maximalIdeal c.O := hne
  have h2 := Ideal.add_mem _ h1 hm
  rw [sub_add_cancel] at h2
  exact h2 hn2

lemma not_rad_of_unit (hO : CoefficientRingProperties) {c : Coef B} {G : Type} [CommGroup G] [TopologicalSpace G]
    {τ : ArtinSoluble.Iwasawa c.O G} (h : IsUnit (ArtinSoluble.Iwasawa.aug c.O G τ)) :
    τ ∉ (Ideal.span {(B.p : ArtinSoluble.Iwasawa c.O G)}).radical := by
  obtain ⟨_, -, hp⟩ := p_max hO c
  rintro ⟨k, hk⟩
  rw [Ideal.mem_span_singleton'] at hk
  obtain ⟨y, hy⟩ := hk
  have := congrArg (ArtinSoluble.Iwasawa.aug c.O G) hy
  rw [map_mul, map_natCast, map_pow] at this
  have hu : IsUnit (ArtinSoluble.Iwasawa.aug c.O G y * (B.p : c.O)) := this ▸ h.pow k
  exact hp (isUnit_of_mul_isUnit_right hu)

lemma norm_one_of {x : Ql B.p} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h1 : ‖(1 : Ql B.p)‖ = 1 := norm_one
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1) (by rw [h1]; exact h.ne)
  rw [sub_add_cancel, h1, max_eq_right h.le] at this
  exact this

end ArtinGaloisProofs.AugmentationLimit
