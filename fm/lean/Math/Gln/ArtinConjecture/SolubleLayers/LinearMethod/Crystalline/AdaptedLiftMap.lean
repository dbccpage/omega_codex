import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.FieldExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.Regularity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.OverconvergentEquations
open Filter Topology
namespace ArtinSoluble.L.Crys.Lift.Adapted
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {S' : Site p C A ν} {L L' : Lift p A ν} (h : L.Adapted S)
include h

theorem up (k : S.Below S') : L.Adapted S' := CrystallineNaturality.up h k

theorem exists_isMap : ∃ N : S.Comp L.U, L.IsMap N := CrystallineNaturality.exists_isMap h

theorem maps {χ : S.X} (g : χ ∈ S.gen) (η : S.H S.v →ₜ* Cˣ) (fin : IsOfFinOrder η) {w : ν → S.H S.v → A}
    (hw : ∀ j, w j ∈ coc (S.base S.v) fun g => (χ (S.π S.v g) * η g : C) • (S.ψ (S.v, j) g : A)) :
    ∃! c : ν → S.H S.v → A, (∀ i, c i (S.base S.v) = 0) ∧ L.Maps S (fun g => χ (S.π S.v g) * η g) w c ∧
      (fun g i => c i g) ∈ Blk.cocycles fun g : S.H S.v => (χ (S.π S.v g) * η g : C) • L.U g :=
  CrystallineNaturality.Good.maps (π := χ.comp (S.π S.v) * η) (χ := .id Cˣ) (w := w) h hw (CrystallineNaturality.good_mul g η fin)

theorem congr (h' : L'.Adapted S) {I : Ideal A} (l : L'.l = L.l) (u : ∀ (g : S.H S.v) i j, L'.U g i j - L.U g i j ∈ I)
    (x : ∀ i j, L'.X i j - L.X i j ∈ I.map (algebraMap A (Blk.Per p A))) {N : S.Comp L.U} {N' : S.Comp L'.U} (n : L.IsMap N)
    (n' : L'.IsMap N') {χ} (g : χ ∈ S.gen) {w : S.V A} (hw : ∀ b, w b ∈ S.Z b χ) (b t) : N'.m χ w b t - N.m χ w b t ∈ I :=
  CrystallineNaturality.m_congr h g n h' l u x n' hw b t

theorem isNat (F : S.Frames) (W : Witt p C) {N : S.Comp L.U} (n : L.IsMap N) : F.blocks.IsNat W.ι N where
  off _ g _ hw := CrystallineNaturality.m_off h g n hw
  hol _ sp P b w k := CrystallineNaturality.m_reg (w := fun χ => Pi.single b (w χ)) h F n sp fun c => by
    obtain ne | rfl := ne_or_eq c b
    exacts [by simp only [Pi.single_eq_of_ne ne]; exact .zero, by simpa only [Pi.single_eq_same]]
  bounded s i _ :=
    let ⟨d, α, α₀, f, k⟩ := CrystallineNaturality.bounded h F W n s i
    ⟨d, α, α₀, f, k.mono fun _ k g => (k g).1, 1, .const 1, one_ne_zero, k.mono fun _ k g _ => (k g).2⟩

end ArtinSoluble.L.Crys.Lift.Adapted
