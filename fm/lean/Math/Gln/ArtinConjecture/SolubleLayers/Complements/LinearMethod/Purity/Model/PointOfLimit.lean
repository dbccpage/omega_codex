import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.LimitFormPoint
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.BaseChange.Limits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.JetExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Jets
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Model.Monotonicity
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Purity₂.Mod
open Fam LimitFormBaseChange
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {π : ℕ → Z.Form} {f : ℕ} {O : Coef p}

variable [IsIso D.B] (h : IsLim D.B D.basic D.K π D.pR O) (gen : Generic D.B D.basic D.K π f)

@[reducible] noncomputable def fields (C : Type) [NormedField C] : Fields p C where
  K := D.K
  Kω := D.Kω
  Kω_le := D.Kω_le_K
  index_Kω := dvd_of_eq <| Subgroup.index_eq_two_iff.2 ⟨⟨_, D.σ_mem_K⟩, fun b => by
    have h (g : D.K.toSubgroup) : g ∈ D.Kω.toSubgroup.subgroupOf D.K ↔ D.ω g = 1 := D.mem_Kω.trans (and_iff_right g.2)
    rw [h, h]
    rcases Int.units_eq_one_or (D.ω b) with e | e <;> simp [e]⟩
  seven_le := D.B.seven_le
  complex := D.K_complex
  locDeg w hw := le_trans (by have := D.B.seven_le; omega) (D.le_locDeg w hw)
  S₀ := D.pR
  level := h.level
  moves := exists_moves
  Ok := IsCuspidalGenericField D π f
  isOpen := IsCuspidalGenericField.isOpen
  reach := IsCuspidalGenericField.reach
  relIndexEqPowOfAdmissible := IsCuspidalGenericField.relIndexEqPow
  admissibleMono := IsCuspidalGenericField.mono h
  Wide := Wide D
  wide_mono w _ _ le sub M a b T c d := w M (le.trans a) b T c (sub.trans d)
  exists_wide k := exists_wide D ⟨_, k.isOpen⟩
  admissibleExtension := IsCuspidalGenericField.ext h gen

variable {C : Type} [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C]
  [CompleteSpace C] [NormedAlgebra (Ultra ℂ_[p]) C] [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {V : Values D.B D.basic} {𝔏 : Multivectors.Locals p}

theorem exists_of_lim (laws : V.Laws) (mv : HasMultivector₂ C V 𝔏) (prim : Prim D V h.forms) (mu : ∃ ζ : O.WW, IsPrimitiveRoot ζ p)
    (self : IsUp π D.K.toSubgroup π) {ϖ : LimitField p → ℕ → Z.Form} (e : ϖ D.K = π) :
    ∃ P : Point V 𝔏 (toC C O), P.toFields = fields h gen C ∧ ∀ L, IsUp π L.toSubgroup (ϖ L) → P.π L = ϖ L := by
  have ex (L : LimitField p) : ∃ σ, (IsUp π L.toSubgroup (ϖ L) → σ = ϖ L) ∧ (IsCuspidalGenericField D π f L → IsUp π L.toSubgroup σ) := by
    by_cases u : IsUp π L.toSubgroup (ϖ L)
    exacts [⟨_, fun _ => rfl, fun _ => u⟩, ⟨@Classical.epsilon _ ⟨π⟩ (IsUp π L.toSubgroup), (absurd · u), fun k => Classical.epsilon_spec k.cusp⟩]
  choose σ same up using ex
  obtain rfl : σ D.K = π := (same _ (e.symm ▸ self)).trans e
  obtain ⟨J, one⟩ := Multivectors.exists_jet C h (self.generic h .refl gen fun _ _ _ _ m => ⟨1, one_mem _, map_one _, mul_mem (one_mem _) (pow_mem m f)⟩)
  obtain ⟨c, hc⟩ := exists_cocycle (Multivectors.base D.basic 1 J.chars)
  have ex (L : LimitField p) (k : IsCuspidalGenericField D (σ D.K) f L) : ∃ η : BlockCharacters D.basic.N D.B L C, c.IsBlk 1 (Multivectors.base D.basic 1 η) ∧ ∀ [D.B.Over L.toSubgroup] b,
      Nonempty (Multivectors.Multivector C V 𝔏 ((up L k).isLim h k.reach).forms (Ch.res (br D b) k.reach.le) (toC C O) η) := by
    have := D.isOver (k.reach.le.trans D.K_le_kF)
    obtain ⟨J₁, one₁, hc⟩ := exists_jet_up h k.reach (up L k) gen k.keeps one hc
    exact ⟨_, hc, fun b => by rw [toC, ← one₁.ι]; exact mv L _ _ _ _ J₁ one₁ b⟩
  have (L : LimitField p) : Nonempty (BlockCharacters D.basic.N D.B L C) := ⟨1⟩
  choose! η blk mv using ex
  exact ⟨{
    toFields := fields h gen C, K_eq := rfl, Kω_eq := rfl, S₀_eq := rfl, laws, mu, prim, π := σ, η, c, E := (nonempty_space c).some
    admissible_K := ⟨D.K.isOpen, .refl, ⟨0, Subgroup.relIndex_eq_one.2 D.Kω_le_K⟩, ⟨_, self⟩,
      fun _ _ _ _ m => ⟨1, one_mem _, map_one _, mul_mem (one_mem _) (pow_mem m f)⟩⟩
    ι_eq := fun a z e => (congrArg (algebraMap _ C) e).trans (IsScalarTower.algebraMap_apply ..).symm
    lim := fun {L} k => (up L k).isLim h k.reach
    bc := fun {L N} a b le => by filter_upwards [(up L a).bc, (up N b).bc, (up L a).field.le (up N b).field le] using fun _ => .of_le
    wide := fun {L S} k l s w => w L le_rfl k.reach.le S l subset_rfl s
    isBlk := blk _
    mv := fun {L} _ k b => (mv L k b).some }, rfl, same⟩

end ArtinSoluble.L.Purity₂.Mod
