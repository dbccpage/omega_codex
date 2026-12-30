import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1UpperBound.Statement
set_option autoImplicit false

open ArtinSoluble.P PadicHodge
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1UpperBound
noncomputable section

section Cls
variable {G M : Type} [Group G] [AddCommGroup M] {ρ : G → M →+ M} {H : Subgroup G}

theorem oneCoboundary_sub_refl (x : G → M) : ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x - x) := ⟨0, fun a _ => by simp⟩

theorem oneCoboundary_sub_symm {x y : G → M} (h : ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x - y)) : ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (y - x) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨-u, fun a ha => ?_⟩
  have e := hu a ha
  simp only [Pi.sub_apply, map_neg] at e ⊢
  calc y a - x a = -(x a - y a) := by abel
    _ = _ := by rw [e]; abel

theorem oneCoboundary_sub_trans {x y z : G → M} (h1 : ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x - y)) (h2 : ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (y - z)) :
    ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x - z) := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨u + v, fun a ha => ?_⟩
  have e1 := hu a ha
  have e2 := hv a ha
  simp only [Pi.sub_apply, map_add] at e1 e2 ⊢
  calc x a - z a = (x a - y a) + (y a - z a) := by abel
    _ = _ := by rw [e1, e2]; abel

theorem quot_map_inj {A B : Set (G → M)} (hAB : A ⊆ B) :
    Function.Injective (Quot.map (fun x : A => (⟨x.1, hAB x.2⟩ : B)) (fun _ _ h => h) :
      (Quot fun x y : A => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1)) → Quot fun x y : B => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1)) := by
  have eqv : Equivalence (fun x y : B => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1)) :=
    ⟨fun x => oneCoboundary_sub_refl x.1, fun h => oneCoboundary_sub_symm h, fun h1 h2 => oneCoboundary_sub_trans h1 h2⟩
  intro q1 q2 h
  induction q1 using Quot.ind
  induction q2 using Quot.ind
  apply Quot.sound
  exact (eqv.eqvGen_iff).1 (Quot.eqvGen_exact h)

theorem numClasses_mono {A B : Set (G → M)} (hAB : A ⊆ B)
    (hB : Finite (Quot fun x y : B => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1))) :
    ArtinSoluble.PoitouTate₃.numClasses ρ H A ≤ ArtinSoluble.PoitouTate₃.numClasses ρ H B :=
  Nat.card_le_card_of_injective _ (quot_map_inj hAB)

theorem finite_of_sub {A B : Set (G → M)} (hAB : A ⊆ B)
    (hB : Finite (Quot fun x y : B => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1))) :
    Finite (Quot fun x y : A => ArtinSoluble.PoitouTate₃.OneCoboundary ρ H (x.1 - y.1)) :=
  Finite.of_injective _ (quot_map_inj hAB)

end Cls

variable {p : ℕ} [Fact p.Prime]

theorem h0_pos (k : ℕ) (H : Subgroup (Γ p)) {m : ℕ} (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]) :
    0 < ArtinGalois.TateEulerIntegralRep.h0 p k H R := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold ArtinGalois.TateEulerIntegralRep.h0
  haveI : Nonempty (ArtinSoluble.PoitouTate₃.H0 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H) := ⟨⟨0, fun a _ => map_zero _⟩⟩
  exact Nat.card_pos

theorem h1_pos (hL : ArtinGalois.TateEulerIntegralRep.LevEq p) (hF : ArtinGalois.TateEulerCharacteristic.FinEuler p) {H : Subgroup (Γ p)} {m : ℕ}
    {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]} (hI : ArtinGalois.TateEulerIntegralRep.IntRep p H R) (k : ℕ) : 0 < ArtinGalois.TateEulerIntegralRep.h1 p k H R := by
  rw [hL hF H m R hI k]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  exact Nat.mul_pos (Nat.mul_pos (h0_pos k H R) (h0_pos k H _)) (by positivity)

theorem finite_z1 {k : ℕ} {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}
    (h : 0 < ArtinGalois.TateEulerIntegralRep.h1 p k H R) :
    Finite (Quot fun x y : {h | ArtinSoluble.PoitouTate₃.Z1 (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H h} =>
      ArtinSoluble.PoitouTate₃.OneCoboundary (ArtinGalois.TateEulerIntegralRep.modPrimePowAction p k H R) H (x.1 - y.1)) :=
  Nat.finite_of_card_ne_zero h.ne'

end
end ArtinGaloisProofs.TorsionH1UpperBound
