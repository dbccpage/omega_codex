import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.LosTransfer

set_option autoImplicit false

open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.TameInertiaKernel

theorem inv_conj_mem_inertia₂ (P : Ideal Zb) (g u : G) (hu : u ∈ Ine (g • P)) : g⁻¹ * u * g ∈ Ine P := by
  unfold Ine at *
  intro y
  have h : u • g • y - g • y ∈ g • P := hu (g • y)
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h
  show _ ∈ P
  simpa [mul_smul, smul_sub] using h

section ker
variable {Xf : Type} [AddCommGroup Xf] (F : Fld) (a : G → Xf → Xf) (w : G → Xf)
  (hadd : ∀ g x y, a g (x + y) = a g x + a g y) (h1 : ∀ x, a 1 x = x)
  (hact : ∀ g ∈ Gal F, ∀ h ∈ Gal F, ∀ x, a (g * h) x = a g (a h x)) (hz : Z1 (Gal F) a w)
include hadd in
theorem a_zero (g : G) : a g 0 = 0 := by
  have h := hadd g 0 0
  rw [add_zero] at h
  simpa using h

include h1 hz in
theorem w_one : w 1 = 0 := by
  have h := hz 1 (one_mem _) 1 (one_mem _)
  rw [one_mul, h1] at h
  simpa using h

def Ker : Subgroup G where
  carrier := {u | u ∈ Gal F ∧ w u = 0 ∧ ∀ x, a u x = x}
  one_mem' := ⟨one_mem _, w_one F a w h1 hz, h1⟩
  mul_mem' := by
    intro u v hu hv
    refine ⟨mul_mem hu.1 hv.1, ?_, fun x => ?_⟩
    · rw [hz u hu.1 v hv.1, hu.2.1, hv.2.1, a_zero a hadd, add_zero]
    · rw [hact u hu.1 v hv.1, hv.2.2, hu.2.2]
  inv_mem' := by
    intro u hu
    have hi : u⁻¹ ∈ Gal F := inv_mem hu.1
    refine ⟨hi, ?_, fun x => ?_⟩
    · have h := hz u hu.1 u⁻¹ hi
      rw [mul_inv_cancel, w_one F a w h1 hz, hu.2.1, zero_add, hu.2.2] at h
      exact h.symm
    · have h := hact u hu.1 u⁻¹ hi x
      rw [mul_inv_cancel, h1, hu.2.2] at h
      exact h.symm

theorem ker_conj (h : G) (hh : h ∈ Gal F) (u : G) (hu : u ∈ Ker F a w hadd h1 hact hz) :
    h * u * h⁻¹ ∈ Ker F a w hadd h1 hact hz := by
  obtain ⟨huF, hw0, ha1⟩ := hu
  have hi : h⁻¹ ∈ Gal F := inv_mem hh
  have hhu : h * u ∈ Gal F := mul_mem hh huF
  refine ⟨mul_mem hhu hi, ?_, fun x => ?_⟩
  · rw [hz (h * u) hhu h⁻¹ hi, hz h hh u huF, hw0, a_zero a hadd, add_zero, hact h hh u huF, ha1,
      ← hz h hh h⁻¹ hi, mul_inv_cancel, w_one F a w h1 hz]
  · rw [hact (h * u) hhu h⁻¹ hi, hact h hh u huF, ha1, ← hact h hh h⁻¹ hi, mul_inv_cancel, h1]
end ker

end ArtinGaloisProofs.TameInertiaKernel

namespace ArtinGaloisProofs.TameLevelCocycles
open ArtinGaloisProofs.TameInertiaKernel

theorem tameUnr_holds : ArtinGaloisProofs.TameLevelCocycles.TameUnr := by
  unfold ArtinGaloisProofs.TameLevelCocycles.TameUnr
  intro p _ F ι Q m Xf _ a w hQ hk hadd h1 hact ha hz hw hτ
  obtain ⟨k, hk⟩ := hk
  obtain ⟨Na, ⟨hNa_fd, hNa_gal, hNa_unr⟩, hfa⟩ := ha
  obtain ⟨Nw, ⟨hNw_fd, hNw_gal, hNw_unr⟩, hfw⟩ := hw
  have : FiniteDimensional ℚ Na := hNa_fd
  have : FiniteDimensional ℚ Nw := hNw_fd
  have hGa : Gal Na ≤ Gal F := IntermediateField.fixingSubgroup_antitone hNa_gal.1
  have hbase : ∀ u ∈ Gal F, u ∈ Gal Na → u ∈ Gal Nw → u ∈ Ker F a w hadd h1 hact hz := by
    intro u hF hA hW
    refine ⟨hF, ?_, fun x => ?_⟩
    · have h := hfw 1 (one_mem _) u ⟨hF, hW⟩
      rw [one_mul] at h
      rw [h, w_one F a w h1 hz]
    · have h := hfa 1 (one_mem _) u ⟨hF, hA⟩
      rw [one_mul] at h
      rw [h, h1]
  have hLK : Gal (Na ⊔ Nw) ≤ Ker F a w hadd h1 hact hz := by
    intro u hu
    have hA : u ∈ Gal Na := IntermediateField.fixingSubgroup_antitone le_sup_left hu
    have hW : u ∈ Gal Nw := IntermediateField.fixingSubgroup_antitone le_sup_right hu
    exact hbase u (hGa hA) hA hW
  have hopen : IsOpen ((Ker F a w hadd h1 hact hz : Subgroup G) : Set G) :=
    Subgroup.isOpen_mono hLK (IntermediateField.fixingSubgroup_isOpen (Na ⊔ Nw))
  have hcl : IsClosed ((Ker F a w hadd h1 hact hz : Subgroup G) : Set G) :=
    (Ker F a w hadd h1 hact hz).isClosed_of_isOpen hopen
  have hGN : Gal (IntermediateField.fixedField (Ker F a w hadd h1 hact hz)) = Ker F a w hadd h1 hact hz :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨Ker F a w hadd h1 hact hz, hcl⟩
  have hav : ∀ i, ∀ v ∈ Ine (Q.P i) ⊓ Gal F, ∀ x, a v x = x := by
    intro i v hv x
    have hA : v ∈ Gal Na := hNa_unr (Q.P i) (hQ.max i).1 (hQ.max i).2 hv
    have h := hfa 1 (one_mem _) v ⟨hv.2, hA⟩
    rw [one_mul] at h
    rw [h, h1]
  have htame : ∀ i, ∀ v ∈ Ine (Q.P i) ⊓ Gal F, v ∈ Ker F a w hadd h1 hact hz := by
    intro i v hv
    refine ⟨hv.2, ?_, hav i v hv⟩
    obtain ⟨_, htg⟩ := hQ.tame i
    have hm := htg (Multiplicative Xf) (fun g => Multiplicative.ofAdd (w g)) ?_ ?_ ?_ v hv
    · rw [hτ i, ofAdd_zero, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hm
      simpa using hm
    · intro x hx y hy
      show Multiplicative.ofAdd (w (x * y)) = Multiplicative.ofAdd (w x) * Multiplicative.ofAdd (w y)
      rw [← ofAdd_add, hz x hx.2 y hy.2, hav i x hx]
    · refine ⟨Nw, hNw_fd, fun g hg u hu => ?_⟩
      show Multiplicative.ofAdd (w (g * u)) = Multiplicative.ofAdd (w g)
      rw [hfw g hg.2 u ⟨hu.1.2, hu.2⟩]
    · intro g _
      refine ⟨k, ?_⟩
      show Multiplicative.ofAdd (w g) ^ p ^ k = 1
      rw [← ofAdd_nsmul, hk, ofAdd_zero]
  refine ⟨IntermediateField.fixedField (Ker F a w hadd h1 hact hz), ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · have hle : IntermediateField.fixedField (Ker F a w hadd h1 hact hz) ≤ Na ⊔ Nw := by
      intro x hx
      rw [← InfiniteGalois.fixedField_fixingSubgroup (Na ⊔ Nw)]
      rw [IntermediateField.mem_fixedField_iff] at hx ⊢
      intro σ hσ
      exact hx σ (hLK hσ)
    exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
      (RingHom.injective (IntermediateField.inclusion hle).toRingHom)
  · intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ.1 x hx
  · intro g hg h hh
    rw [hGN] at hh ⊢
    exact ker_conj F a w hadd h1 hact hz g hg h hh
  · intro P hPm hPp u hu
    rw [hGN]
    by_cases hS : Q.S p F P
    · rcases hS with hp | ⟨i, g, hg, hPeq⟩
      · exact absurd hp hPp
      · subst hPeq
        have hv : g⁻¹ * u * g ∈ Ine (Q.P i) ⊓ Gal F :=
          ⟨inv_conj_mem_inertia₂ (Q.P i) g u hu.1, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) hu.2) hg⟩
        have h := ker_conj F a w hadd h1 hact hz g hg _ (htame i _ hv)
        simpa [mul_assoc] using h
    · exact hbase u hu.2 (hNa_unr P hPm hPp hu) (hNw_unr P hPm hS hu)
  · intro g hg u hu
    have hK : u ∈ Ker F a w hadd h1 hact hz := hGN ▸ hu.2
    rw [hz g hg u hu.1, hK.2.1, a_zero a hadd, add_zero]

end ArtinGaloisProofs.TameLevelCocycles
