import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
noncomputable section
namespace ArtinSoluble.L.Fam
open Topology
variable {p : ℕ} [Fact p.Prime]

section
variable (B : Base p) [IsIso B] (L : LimitField p) [B.Over L.toSubgroup] (C : Coef p)

def triv : ℕ → Z.Form := (exists_trivial B L C).choose

theorem isLim_triv : IsLim B .one L (triv B L C) (pPlaces p) C := (exists_trivial B L C).choose_spec.1
theorem isPadicAvatar_triv (m : ℕ) : (triv B L C m).IsPadicAvatar B.ι 1 := (exists_trivial B L C).choose_spec.2 m
end

abbrev Values.Θ₁ {B : Base p} [IsIso B] (V : Values B .one) (L : LimitField p) [B.Over L.toSubgroup] (C : Coef p) (ν : Ch L)
    (S : Set (Place p)) [Fact (IsLevel L.toSubgroup S)] : Bool → (edge B L S).𝔸 C.WW := V.Θ (isLim_triv B L C).forms ν S

theorem level_up {L K : LimitField p} (h : L ≤ K) (S : Set (Place p)) [k : Fact (IsLevel K.toSubgroup S)] : Fact (IsLevel L.toSubgroup S) :=
  ⟨⟨⟨fun g hg => k.1.stable g (h hg), k.1.finite⟩, k.1.pPlaces_subset⟩⟩

variable (D : Setting p)

def br (b : Bool) : Ch D.K :=
  let ω : D.K.toSubgroup →* ℂ_[p]ˣ := (Units.map (Int.castRingHom ℂ_[p]).toMonoidHom).comp (D.ω.comp (Subgroup.subtype _))
  cond b ⟨ω, continuous_of_continuousAt_one ω <| Filter.EventuallyEq.continuousAt (y := 1) <| by
    filter_upwards [(D.Kω.isOpen.preimage continuous_subtype_val).mem_nhds (x := (1 : D.K.toSubgroup)) (one_mem D.Kω)] with g h
    simp [ω, (D.mem_Kω.1 h).2]⟩ 1

def RotationKernelField : LimitField p where
  carrier := {g | g ∈ D.K ∧ D.rot g = 0}
  one_mem' := ⟨one_mem _, (D.mem_K1.1 (one_mem _)).2⟩
  mul_mem' {g h} a b := ⟨mul_mem a.1 b.1, by simp [D.rot_mul g (D.K_le_F a.1) h (D.K_le_F b.1), a.2, b.2]⟩
  inv_mem' {g} a := ⟨inv_mem a.1, by
    simpa [a.2, (D.mem_K1.1 (one_mem _)).2] using (D.rot_mul g⁻¹ (D.K_le_F (inv_mem a.1)) g (D.K_le_F a.1)).symm⟩
  isOpen' := isOpen_iff_mem_nhds.2 fun g a => by
    filter_upwards [(D.K1.isOpen.preimage (continuous_const_mul g⁻¹)).mem_nhds (x := g) (by simp)] with h (k : g⁻¹ * h ∈ D.K1)
    exact ⟨by simpa using mul_mem a.1 (D.K1_le_K k),
      by simpa [a.2, (D.mem_K1.1 k).2] using D.rot_mul g (D.K_le_F a.1) _ (D.K_le_F (D.K1_le_K k))⟩

theorem rotationKernelField_le : RotationKernelField D ≤ D.K := fun _ h => h.1
instance : D.B.Over (RotationKernelField D).toSubgroup := D.isOver fun _ h => D.K_le_kF h.1
instance (S : Set (Place p)) [Fact (IsLevel D.K.toSubgroup S)] : Fact (IsLevel (RotationKernelField D).toSubgroup S) := level_up (rotationKernelField_le D) S

variable {A : Type} [CommRing A] [IsLocalRing A]

def Through {S : Set (Place p)} [Fact (IsLevel D.K.toSubgroup S)] (Z 𝓛 : Set (Place p)) (Θ : (edge D.B D.K S).𝔸 A) : Prop :=
  ∃ 𝔫 : Ideal ((edge D.B D.K S).𝔸 A), 𝔫.IsPrime ∧ (edge D.B D.K S).𝕀 A ≤ 𝔫 ∧ Θ ∉ 𝔫 ∧
    ∀ w (g : D.K.toSubgroup), w ∈ 𝓛 ∧ g.1 ∈ w.D ∨ w ∈ Z ∧ g.1 ∈ w.I → ((edge D.B D.K S).univ A (toCl _ S g)).1 - 1 ∈ 𝔫

def AtLarge (S 𝓛 : Set (Place p)) (P : ∀ T [Fact (IsLevel D.K.toSubgroup T)], Prop) : Prop :=
  ∃ (T : Set (Place p)) (_ : Fact (IsLevel D.K.toSubgroup T)), S ⊆ T ∧ Disjoint T 𝓛 ∧ (∀ w ∈ T \ S, D.Good w ∧ w.IsDeep D.K) ∧ P T

def PrimOne [IsIso D.B] (V : Values D.B .one) : Prop :=
  ∀ S 𝓛, IsLevel D.K.toSubgroup S → IsPrimeSet D.K.toSubgroup 𝓛 → Disjoint S 𝓛 → AtLarge D S 𝓛 fun T _ => ∀ C b t,
    Through D (S \ pPlaces p) 𝓛 (down D.B (rotationKernelField_le D) (subset_refl T) (.id _) (V.Θ₁ (RotationKernelField D) C (Ch.res (br D b) (rotationKernelField_le D)) T t))

end ArtinSoluble.L.Fam
