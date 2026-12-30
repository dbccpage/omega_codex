import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.KroneckerFunctionDefs
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open ArtinSoluble.Z.K (Af Pl idem box)
open ArtinSoluble.Z.K.Ad
variable {E k : Type} [Field E] [NumberField E] [Field k] (P : Set (Pl E))

def half : Submodule E (Af E) where
  carrier := {a | idem P * a = a}
  zero_mem' := mul_zero _
  add_mem' {a b} (ha : _ = _) (hb : _ = _) := show _ = _ by rw [mul_add, ha, hb]
  smul_mem' c a (ha : _ = _) := show _ = _ by rw [Algebra.mul_smul_comm, ha]

instance : One (half P) := ⟨idem P, Kron.idem_mul_self P⟩

theorem isClosed_half : IsClosed (half P : Set (Af E)) := isClosed_eq (continuous_const.mul continuous_id) continuous_id

instance : ContinuousConstSMul E (half P) := ⟨fun c => continuous_induced_rng.2 <|
  (continuous_const.mul continuous_subtype_val).congr fun a : half P => (Algebra.smul_def c a.1).symm⟩

def ball {m : E} (h : m ≠ 0) : OpenAddSubgroup (half P) :=
  OpenAddSubgroup.comap (.mk' (fun (a : half P) (_ : Unit) => a.1) fun _ _ => rfl) (continuous_pi fun _ => continuous_subtype_val)
    ⟨boxGrp Unit .univ m, (isClopen_box .univ 0 h).2⟩

instance : Tate (half P) where
  small N h := by
    obtain ⟨u, hu, s⟩ := (mem_nhds_subtype _ _ _).1 h
    obtain ⟨m, m0, t⟩ := (hasBasis_box (0 : Unit → Af E)).mem_iff.1 ((continuous_apply ()).continuousAt.preimage_mem_nhds hu)
    exact ⟨ball P (Nat.cast_ne_zero.2 m0), fun a ha => s (t (a := fun _ => a.1) ha)⟩
  large C c := by
    obtain ⟨m, m0, t⟩ := exists_subset_box (c.image (continuous_pi fun _ : Unit => continuous_subtype_val))
    exact ⟨ball P (inv_ne_zero (Nat.cast_ne_zero.2 m0)), ((Homeomorph.funUnique Unit (Af E)).symm.isClosedEmbedding.comp
      (isClosed_half P).isClosedEmbedding_subtypeVal).isCompact_preimage (isCompact_box 0 (m : E)⁻¹), fun a ha => t ⟨a, ha, rfl⟩⟩

variable {P} in
def ind {J : Type} (U : Set (J → Af E)) (y : (J → half P) × (J → half Pᶜ)) : k := U.indicator 1 fun i => (y.1 i).1 + (y.2 i).1

variable {P} in
def KernelData.IsOf {p : ℕ} {χ : Eˣ →* k} (D : KernelData E (half P) (half Pᶜ) k) (κ : Kron p 1 P χ) : Prop :=
  ∀ U, Kron.IsTest .univ U → D.μ (fun y => ind U (fun _ => y.1, fun _ => y.2)) = κ.c Unit [((1, ⊥), 0), ((1, ⊤), 0)] U

end ArtinAllFields.SphereSpectrum.PerfectRings
