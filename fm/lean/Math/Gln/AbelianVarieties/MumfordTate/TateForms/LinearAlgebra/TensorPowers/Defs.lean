import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs02

open Matrix

namespace MumfordTateTateForms

def slotwiseTensorAction {n r : ℕ} {S : Type} [CommRing S] (M : Fin r → Matrix (Fin n) (Fin n) S) (v : (Fin r → Fin n) → S) :
    (Fin r → Fin n) → S := fun x => ∑ b : Fin r → Fin n, (∏ s, M s (x s) (b s)) * v b

noncomputable def lsub {n : ℕ} {S : Type} [CommRing S] (T : Matrix (Fin n) (Fin n) S) (f : MvPowerSeries (Fin n) S) :
    MvPowerSeries (Fin n) S :=
  f.subst fun a => (∑ b, T a b • MvPowerSeries.X b : MvPowerSeries (Fin n) S)

structure ShearCarrier (n : ℕ) {J : Type} [Fintype J] (j : J → ℕ) : Type 1 extends Carrier n j where
  slot : (i : J) × Fin (j i) ≃ ι
  θs : ∀ (S : Type) [CommRing S], (ι → Matrix (Fin n) (Fin n) S) →* Matrix R R S
  θ_eq : ∀ S [CommRing S] M, θ S M = θs S fun _ => M
  θs_A : ∀ S [CommRing S] M i a,
    θs S M * (A i a).map (Int.cast : ℤ → S) = (∑ b, M i b a • (A i b).map (Int.cast : ℤ → S)) * θs S M
  θs_zero : ∀ S [CommRing S] M r r', lv r = 0 ∨ lv r' = 0 → θs S M r r' = (1 : Matrix R R S) r r'
  θs_top : ∀ S [CommRing S] M (w : Idx n j → S), Function.extend top w 0 ᵥ* θs S M =
    Function.extend top (fun x => slotwiseTensorAction (fun s => (M (slot ⟨x.1, s⟩))ᵀ) (fun b => w ⟨x.1, b⟩) x.2) 0
  θs_col : ∀ S [CommRing S] M (w : Idx n j → S), θs S M *ᵥ Function.extend top w 0 =
    Function.extend top (fun x => slotwiseTensorAction (fun s => M (slot ⟨x.1, s⟩)) (fun b => w ⟨x.1, b⟩) x.2) 0
def ShearCarrierStatement : Prop := ∀ (n : ℕ) {J : Type} [Fintype J] (j : J → ℕ), Nonempty (ShearCarrier n j)

end MumfordTateTateForms
