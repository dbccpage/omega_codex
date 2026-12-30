import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.MultiplicityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.FoxTheta.SplittingReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.NearPoints.ClassClusters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.AlgebraicStableLattices

namespace AbsoluteGrothendieck.W80.Mult
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.W72 AbsoluteGrothendieck.W72.Sex AbsoluteGrothendieck.W72.Th AbsoluteGrothendieck.W72.Eta AbsoluteGrothendieck.W72.Step
  AbsoluteGrothendieck.W72.Fox
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def mpr_res {h : ℕ} (act : OpenInertiaAction p h) (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) : OpenInertiaAction p h where
  G := act.G ⊓ G
  G_open := act.G_open.inter hG
  hom := act.hom.comp (Subgroup.inclusion inf_le_left)

theorem mpr_in {h : ℕ} (act : OpenInertiaAction p h) (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
    {σ : padicInertiaSubgroup p} (hσ : σ ∈ act.G ⊓ G) : mpr_res act G hG σ = act σ := by
  show OpenInertiaAction.fn _ σ = OpenInertiaAction.fn _ σ
  unfold OpenInertiaAction.fn
  rw [dif_pos (show σ ∈ (mpr_res act G hG).G from hσ), dif_pos (Subgroup.mem_inf.mp hσ).1]
  rfl

theorem mpr_out {h : ℕ} (act : OpenInertiaAction p h) (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
    {σ : padicInertiaSubgroup p} (hσ : σ ∉ act.G ⊓ G) : mpr_res act G hG σ = 1 := by
  show OpenInertiaAction.fn _ σ = _
  unfold OpenInertiaAction.fn
  rw [dif_neg (show σ ∉ (mpr_res act G hG).G from hσ)]

theorem mpr_HT {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)} {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} (h : openActionHodgeTateData p d e act c up) (G : Subgroup (padicInertiaSubgroup p))
    (hG : IsOpen (G : Set (padicInertiaSubgroup p))) : openActionHodgeTateData p d e (mpr_res act G hG) c up := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun σ a ha => ?_, fun a => ?_, h3, h4, h5, fun σ hσ => ?_, fun σ hσ => ?_, h8⟩
  · by_cases hσ : σ ∈ act.G ⊓ G
    · rw [mpr_in act G hG hσ]; exact h1 σ a ha
    · rw [mpr_out act G hG hσ]; exact ha
  · have ho : IsOpen ((act.G ⊓ G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := act.G_open.inter hG
    have hc : IsClosed ((act.G ⊓ G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := Subgroup.isClosed_of_isOpen _ ho
    have e : (fun σ : padicInertiaSubgroup p => mpr_res act G hG σ a) = fun σ => if σ ∈ act.G ⊓ G then act σ a else a :=
      funext fun σ => by
        split_ifs with hσ
        · rw [mpr_in act G hG hσ]
        · rw [mpr_out act G hG hσ]; rfl
    rw [e]
    refine Continuous.if (fun σ hσ => ?_) (h2 a) continuous_const
    rw [show {x | x ∈ act.G ⊓ G} = ((act.G ⊓ G : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) from rfl,
      IsClopen.frontier_eq ⟨hc, ho⟩] at hσ
    exact absurd hσ (Set.notMem_empty _)
  · rw [mpr_in act G hG hσ]; exact h6 σ hσ.1
  · rw [mpr_in act G hG hσ]; exact h7 σ hσ.1

variable {X : Ctx p}

theorem mpr_pres {V : Subgroup X.F} {h : ℕ} {act : OpenInertiaAction p h} {ab : X.F → Fin h → ℤ_[p]} (hP : Pair p X.ρ V act ab)
    (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p))) : Pair p X.ρ V (mpr_res act G hG) ab :=
  ⟨fun _ hσ => hP.1 hσ.1, fun σ hσ => hP.2.1 σ hσ.1, hP.2.2.1, hP.2.2.2.1, fun σ hσ v hv i => by
    rw [mpr_in act G hG hσ]; exact hP.2.2.2.2 σ hσ.1 v hv i⟩

theorem mpr_keeps {M : Mod X} {k : ℕ} {W : Subgroup X.F} (hV : M.IsModPowerKernel k W) {act : OpenInertiaAction p M.h}
    (hP : Pair p X.ρ M.V act M.ab) (hint : ∀ σ (a : padicRationalSpace p M.h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) :
    actionPreservesSubgroup p X.ρ act.G W := by
  have hk : ∀ σ : X.H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ u ∈ W, X.ρ σ u ∈ W := by
    intro σ hσ u hu
    obtain ⟨hu1, hu2⟩ := (hV u).mp hu
    refine (hV _).mpr ⟨(hP.2.1 σ hσ u).mpr hu1, fun i => ?_⟩
    choose t ht using hu2
    refine ⟨⟨act σ (fun j => (t j : ℚ_[p])) i, hint _ _ (fun j => (t j).2) i⟩, Subtype.ext ?_⟩
    refine (hP.2.2.2.2 σ hσ u hu1 i).trans ?_
    have : (fun j => ((M.ab u j : ℤ_[p]) : ℚ_[p])) = (p : ℚ_[p]) ^ k • fun j => (t j : ℚ_[p]) :=
      funext fun j => by rw [ht j]; simp
    rw [this, map_smul]
    refine Eq.trans ?_ (PadicInt.coe_mul _ _).symm
    rw [PadicInt.coe_pow, PadicInt.coe_natCast]
    rfl
  exact fun σ hσ u => ⟨fun h => by simpa using hk σ⁻¹ (act.G.inv_mem hσ) _ h, hk σ hσ u⟩

theorem mpr_div {V W : Subgroup X.F} {h k : ℕ} {act : OpenInertiaAction p h} {ab ab0 : X.F → Fin h → ℤ_[p]}
    (hP : Pair p X.ρ V act ab) (hle : W ≤ V) (hk : actionPreservesSubgroup p X.ρ act.G W)
    (h0 : ∀ v ∈ W, (p : ℤ_[p]) ^ k • ab0 v = ab v) (h1 : ∀ a, ∃ v ∈ W, ab v = (p : ℤ_[p]) ^ k • a) :
    Pair p X.ρ W act ab0 := by
  have hp : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (NeZero.ne _)
  have hi : ∀ v ∈ W, ∀ i, (p : ℤ_[p]) ^ k * ab0 v i = ab v i := fun v hv i => congrFun (h0 v hv) i
  refine ⟨hP.1, hk, fun i => ⟨?_, fun x hx y hy => ?_⟩, fun a => ?_, fun σ hσ v hv i => ?_⟩
  · have he : IsClosedEmbedding fun x : ℤ_[p] => (p : ℤ_[p]) ^ k * x :=
      (continuous_const.mul continuous_id).isClosedEmbedding (mul_right_injective₀ hp)
    rw [he.isInducing.continuousOn_iff]
    exact ((hP.2.2.1 i).1.mono hle).congr fun v hv => hi v hv i
  · apply mul_left_cancel₀ hp
    simp only [mul_add]
    rw [hi _ (W.mul_mem hx hy), hi _ hx, hi _ hy]
    exact (hP.2.2.1 i).2 x (hle hx) y (hle hy)
  · obtain ⟨v, hv, e⟩ := h1 a
    exact ⟨v, hv, smul_right_injective _ hp ((h0 v hv).trans e)⟩
  · have e : ∀ u ∈ W, (fun j => ((ab u j : ℤ_[p]) : ℚ_[p])) =
        (p : ℚ_[p]) ^ k • fun j => ((ab0 u j : ℤ_[p]) : ℚ_[p]) := fun u hu =>
      funext fun j => by rw [← hi u hu]; simp
    have := hP.2.2.2.2 σ hσ v (hle hv) i
    rw [e v hv, map_smul, congrFun (e _ ((hk σ hσ v).mpr hv)) i] at this
    exact smul_right_injective _ (pow_ne_zero k (NeZero.ne (p : ℚ_[p]))) this

theorem mpr_onto {M : Mod X} {k : ℕ} {W : Subgroup X.F} (hV : M.IsModPowerKernel k W) (a : M.B) :
    ∃ v ∈ W, M.ab v = (p : ℤ_[p]) ^ k • a := by
  obtain ⟨v, hv, rfl⟩ := (isHom_and_surjective_abelianisation M).2 a
  have e : M.ab (v ^ p ^ k) = (p : ℤ_[p]) ^ k • M.ab v := by
    rw [isHom_apply_pow (isHom_and_surjective_abelianisation M).1 hv, ← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  exact ⟨_, (hV _).mpr ⟨M.V.pow_mem hv _, fun i => ⟨M.ab v i, by rw [e]; rfl⟩⟩, e⟩

theorem mpr_mod (hEx : GenusZeroDataExist p) (M MA M1 : Mod X) {k : ℕ} (hV : MA.IsModPowerKernel k M1.V) (hle : M1.V ≤ M.V)
    (h2 : ∀ v ∈ M1.V, ∃ a, (p : ℤ_[p]) ^ k • a = M.ab v) (h1 : ∀ a, ∃ v ∈ M1.V, M.ab v = (p : ℤ_[p]) ^ k • a) :
    ∃ ab0 D T, (∀ v ∈ M1.V, (p : ℤ_[p]) ^ k • ab0 v = M.ab v) ∧ IsMod X M1.V M.d M.e M1.R M1.b ab0 D T := by
  choose! ab0 h0 using h2
  obtain ⟨-, -, act, c, up, U, hP, -, hB⟩ := M.ex
  obtain ⟨-, -, actA, cA, upA, UA, hPA, -, hBA⟩ := MA.ex
  obtain ⟨D, T, hM⟩ := (hEx.2.2.2 X).2.1 M1.V M.d M.e M1.R M1.b (mpr_res act actA.G actA.G_open) ab0 c up M1.ex.1
    M1.ex.2.1 (mpr_div (mpr_pres hP _ _) hle (fun σ hσ => mpr_keeps hV hPA hBA.1.1 σ hσ.2) h0 h1)
    (mpr_HT hB.1 _ _)
  exact ⟨ab0, D, T, h0, hM⟩

end
end AbsoluteGrothendieck.W80.Mult
