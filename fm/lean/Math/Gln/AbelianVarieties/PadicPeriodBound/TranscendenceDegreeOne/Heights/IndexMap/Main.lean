import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.Carriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.IndexMap.LevelInduction

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
open Cx Ca
omit [Fact l.Prime] in
theorem exists_carrier₂ {v e u M R R' N} (z : CarrierHypotheses (c := c) v) (L : Lev v e u M R R') (q : ∀ᶠ j in c.UU, N j ∣ AuxiliaryLevelNumber (c := c) R' (2 * δ) j ∧ c.μ () j ≤ N j * c.τ j ^ 2) :
    ∃ y : c.S.X (c.SideAuxiliaryType (P v) e), Car u M (letterAtom v N (Uz δ)) y := by
  have := (level_ascent_mem_domain z q (2 * δ) le_rfl e u (LevelScaleCondition.mono L (by omega)) 0).2
  rw [show 2 * δ + 2 * δ % 2 = 2 * δ by omega, show 2 * δ - 2 * δ / 2 = δ by omega, ← kap_eq z.H z.I, kap, cell₃, point_eq_auxPoint, pp,
    ← pt_congr sm_unit ((pos_N (LevelScaleCondition.big z.I L q).1).mono fun j p => ⟨fun _ _ _ => rfl, fun _ _ _ => funext fun α => by
      simp only [Nat.sub_self, pow_zero, Nat.div_one, letterCount₂, Nat.div_eq_of_lt (Nat.mod_lt _ p)]⟩), pt_unit, box_comm, box_zero] at this
  exact this
theorem mapStmt_of (S : IndexMapProposition) (M₃ : IndexMapStatement) (J : JetProperty) (T : BasicLawsStatement) (U : MovesAndCarriersStatement) (G : PartsDef34) (Mo : CarrierOrthogonalityProperty) (O : CarrierOrthogonality) : TiesMapStatement := M₃.imp fun C₀ M₃ k A dg 𝒮 𝒮₁ => by
  filter_upwards [S k A dg 𝒮 𝒮₁, M₃ k A dg 𝒮 𝒮₁, J k A dg 𝒮 𝒮₁, T k A dg 𝒮 𝒮₁, U k A dg 𝒮 𝒮₁, G k A dg 𝒮 𝒮₁, Mo k A dg 𝒮 𝒮₁, O k A dg 𝒮 𝒮₁] with C S M₃ J T U G Mo O
    K₀ n g Φ K _ l δ Ax _ _ c e₁ e₂ e₃ e₄ e₅ _ _ N e₀ h₁ h₂ h₃ h₄ v e u M R R' N' I L q
  have z : CarrierHypotheses v := ⟨G _ _ _ c.toRc e₁ e₂ e₃ e₄, I, Mo _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I, O _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I,
    T _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I, U _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I⟩
  have S := S _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ v I
  have J := J _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅
  refine ⟨exists_carrier₂ z L q, fun y m d a s => ⟨fun b o Ψ i sd jt => ?_, M₃ _ _ _ _ _ _ _ _ c e₁ e₂ e₃ e₄ e₅ N e₀ h₁ h₂ h₃ h₄ v e u M R R' N' y m I L q d s⟩⟩
  have hC : 2 * c.h ≤ c.C := e₄ ▸ e₅
  have L₀ := (LevelScaleCondition.l0 L).2.2
  obtain ⟨et, r, E, ok, -⟩ := at_of s I hC L.1 sd jt a b
  obtain ⟨F, Or, -⟩ := J.at' v I e u M L.1 L₀ ⟨s.z, s.mem, o, m, Ψ, et, r, E, ok⟩
  obtain ⟨t, p, -⟩ := S.ex s _ o m (S.col i).1 Or ((m_num I hC L.1 a).mono fun _ a => a.1)
  obtain ⟨x, -, V, -⟩ := J.val _ s.mem _ e o Ψ jt F y y d.1.1 d.1.1
  refine ⟨t, x, ((S.col i).2 s o t).2 p, V, (S.car s _ o m Ψ t e u M _ _ y y x x (S.col i).1 L.1 L₀ sd jt a b p d d V V).trans_eq ?_⟩
  rw [S.atm s i N' (LevelScaleCondition.big I L q).1 (q.mono fun _ a => a.2), dist_self]

end TranscendenceDegreeOne.E
