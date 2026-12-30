import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.ThinRows

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule
open Filter (atTop Tendsto)
open Bound.Flat (Values)
open Words (Lat)

theorem pi_iSup {R N J ι : Type} [Ring R] [AddCommGroup N] [Module R N] [Finite J] (Z : ι → J → Submodule R N) :
    Submodule.pi .univ (⨆ i, Z i ·) = ⨆ i, Submodule.pi .univ (Z i) := by
  classical simpa only [← iSup_map_single, Submodule.map_iSup] using iSup_comm

theorem pi_sup {R N J : Type} [Ring R] [AddCommGroup N] [Module R N] [Finite J] (Z Y : J → Submodule R N) :
    Submodule.pi .univ (fun j => Z j ⊔ Y j) = Submodule.pi .univ Z ⊔ Submodule.pi .univ Y := by
  classical simp only [← iSup_map_single, Submodule.map_sup, iSup_sup_eq]

variable {K F P J N : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Offset} {f : P → ℝ} {X : Cross S f} {V : Values} [AddCommGroup N] [Module V.R N]
  {φ : F →+* Module.End V.R N}

variable (J r D₀ X φ) in
structure Blocks where
  rows : J → Rows S r D₀ (space V φ)
  G : P → ℝ
  flat : G ∈ X.flat
  m : ℕ
  (Z Z' : J → Submodule V.R N)
  le : Z' ≤ Z
  top (j : J) : Z j ≤ X.hi (rows j).bundle G
  stable (j : J) {c : ℕ} {a : F} : a ∈ X.degrees.sec c → (Z j).map (φ a) ≤ Z j ∧ (Z' j).map (φ a) ≤ Z' j

variable (J φ) in
def diagonal : F →+* Module.End V.R (J → N) := RingHom.comp ⟨⟨⟨(·.compLeft J), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ φ

namespace Blocks
variable (B : Blocks J r D₀ X φ)

def rel (j : J) : Submodule V.R N := X.lo (B.rows j).bundle B.m B.m B.G

variable [Fintype J] [Nonempty J]

def sum : Rows S r D₀ (space V (diagonal J φ)) := .pi B.rows fun _ => rfl

theorem hi_sum (G) : X.hi B.sum.bundle G = Submodule.pi .univ fun j => X.hi (B.rows j).bundle G := (pi_iSup (R := V.R) (N := N) ..).symm

theorem lo_sum : X.lo B.sum.bundle B.m B.m B.G = Submodule.pi .univ B.rel := by rw [Cross.lo, hi_sum, hi_sum]; exact (pi_sup (R := V.R) (N := N) ..).symm

abbrev box : Lat X.degrees := (X.thin B.sum.bundle B.flat).lat B.m B.m

theorem between {Z : J → _} (l : Z ≤ B.Z) (h : ∀ j {c a}, a ∈ X.degrees.sec c → (Z j).map (φ a) ≤ Z j) : B.box.Between (.pi .univ fun j => Z j ⊔ B.rel j) where
  lo := B.lo_sum.trans_le (pi_mono fun _ _ => le_sup_right)
  hi := (pi_mono fun j _ => sup_le ((l j).trans (B.top j)) (X.lo_le _)).trans ((Cross.Thin.hi_lat _).trans (B.hi_sum _)).ge
  stable s _ k j i := (Submodule.map_sup ..).trans_le (sup_le_sup (h j s) (X.keeps_lo (B.rows j).bundle s)) ⟨_, k j i, rfl⟩

theorem lower : B.box.Between (.pi .univ fun j => B.Z' j ⊔ B.rel j) := B.between B.le fun j _ _ s => (B.stable j s).2

theorem upper : B.lower.quot.Between (.pi .univ fun j => B.Z j ⊔ B.rel j) :=
  { B.between le_rfl fun j _ _ s => (B.stable j s).1 with lo := pi_mono fun j _ => sup_le_sup_right (B.le j) _ }

abbrev lat : Lat X.degrees := B.upper.sub

theorem lo_lat : B.lat.lo = .pi .univ fun j => B.Z' j ⊔ B.rel j := rfl
theorem hi_lat : B.lat.hi = .pi .univ fun j => B.Z j ⊔ B.rel j := B.upper.iSup_eq

theorem boxed : X.lo B.sum.bundle B.m B.m B.G ≤ B.lat.lo ∧ B.lat.hi ≤ X.hi B.sum.bundle B.G := ⟨B.lower.lo, B.hi_lat.trans_le (B.upper.hi.trans (Cross.Thin.hi_lat _).le)⟩

theorem isDeep [Serves K F] {I : Type*} {l : Filter I} {V : I → Values} {N : I → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module (V i).R (N i)] {φ : ∀ i, F →+* Module.End (V i).R (N i)}
    (B : ∀ i, Blocks J r D₀ X (φ i)) {a : ℝ} (deep : Tendsto (B · |>.m) l atTop) (bounded : ∀ᶠ i in l, (B i).m * ((B i).m * ∑ j, ((B i).rows j).u) ≤ a) :
    Lat.IsDeep l (B · |>.lat) {𝓐 | X.degrees.IsTame 𝓐} :=
  ((Boxes.isDeep (B · |>.flat) (fun i => X.thin (B i).sum.bundle (B i).flat) deep (bounded.mono fun _ h => ⟨le_rfl, h⟩)).quot (B · |>.lower)).sub (B · |>.upper)

end Blocks
end FormsAsCovers.Summit.Far.Boxes
