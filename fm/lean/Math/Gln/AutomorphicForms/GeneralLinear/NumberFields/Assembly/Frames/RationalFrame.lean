import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Statement.RationalField
import Gln.AutomorphicForms.GeneralLinear.Assembly.Statement.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.SatakeParameterComparison
import Gln.GaussianModel.LanglandsGroup.Main
import Gln.GaussianModel.FiniteCovers.MainTheoremPart01
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.Main

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link
open LanglandsGroupStatements

variable {n : ℕ}

theorem isCusp_iff {φ : G ℚ n → ℂ} : IsCusp φ ↔ RamanujanBound.Statement.IsCuspForm φ := by
  have e : IsCuspidal φ ↔ RamanujanBound.Statement.IsCuspidal φ := by
    simp only [IsCuspidal, RamanujanBound.Statement.IsCuspidal, Main.SatakeParameterComparison.unipotent_eq]
  exact ⟨fun h => ⟨h.ne, h.cont, h.bdd, h.inv, e.1 h.cusp⟩, fun h => ⟨h.ne_zero, h.continuous, h.bounded, h.left, e.2 h.cuspidal⟩⟩

theorem hasSatake_iff {v : Pl ℚ} {φ : G ℚ n → ℂ} {α : Fin n → ℂ} : HasSatake v φ α ↔ RamanujanBound.Statement.HasSatake v φ α := by
  have e (ϖ : (v.adicCompletion ℚ)ˣ) (j : ℕ) : (RamanujanBound.Statement.heckeMatrix ϖ j : GL (Fin n) _) = blockScalarDiagonal j ϖ := by
    refine Units.ext (congrArg diagonal (funext fun a => ?_))
    exact apply_ite Units.val _ _ _
  refine ⟨fun h => ⟨h.unr, fun ϖ hϖ j h1 hj g => ?_⟩, fun h => ⟨h.unramified, fun ϖ hϖ j h1 hj g => ?_⟩⟩
  · rw [e]; exact h.eig ϖ hϖ j h1 hj g
  · have := h.hecke ϖ hϖ j h1 hj g
    rw [e] at this; exact this

def toRelease (f : Eigenform n) : FormsOfAllRanks.Statement.Eigenform n ℚ :=
  ⟨f.φ, f.S, f.α, isCusp_iff.1 f.cusp, fun v hv => hasSatake_iff.1 (f.sat v hv)⟩

def ofRelease (f : FormsOfAllRanks.Statement.Eigenform n ℚ) : Eigenform n :=
  ⟨f.φ, f.S, f.α, isCusp_iff.2 f.cusp, fun v hv => hasSatake_iff.2 (f.satake v hv)⟩

theorem hasShifts {χ : QuaternionForms.WeilReal → ℂ} {μ : Multiset ℂ} (h : FiniteCoverTheory.HasShifts χ μ) : HasShifts χ μ := by
  induction h with
  | one β => exact .one β
  | sign β => exact .sign β
  | induced β h => exact .induced β h
  | zero => exact .zero
  | add _ _ a b => exact .add a b

def completion {α : Nat.Primes → Multiset ℂ} {μ : Multiset ℂ} (c : FiniteCoverTheory.Completion α μ) : Completion α μ :=
  ⟨c.extra, c.norm_extra, c.poles, c.Q, c.Q_pos, c.η, c.norm_η, c.Ξ, c.entire, c.riemann, c.equation, c.hasProd⟩

def frame {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms} (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hR : Realised Q)
    (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f)
    {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
    (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (Λ : LanglandsGroupTheory.Labels N ℚ) {ι : QuaternionForms.WeilReal →ₜ* Z.carrier} {Fr : Nat.Primes → Z.carrier}
    (hFr : ∀ p, LanglandsGroupTheory.IsFrobenius N p (Fr p)) (hc : FiniteCoverTheory.Completes ι Fr) : Frame where
  Z := Z.carrier
  pos := Z.pos
  IsFrobenius := LanglandsGroupTheory.IsFrobenius N
  group := Λ.group
  index := Λ.index
  IsFrob := Λ.IsFrob
  prime := Λ.eventually_prime.mono fun _ h θ hθ =>
    let ⟨v, hv, _, hu⟩ := h θ hθ; ⟨v, Maass.Legs.mem_primesAbove.1 hv, hu⟩
  cover := fun n hn f => (hC n hn (toRelease f) L Θ Z N hE hA).2 Λ
  Rep := LanglandsGroupTheory.Represents Θ
  rep := fun _ h => ⟨Z, N, Λ, h⟩
  rep_tensor := fun _ _ a b => a.tensor b
  Cusp := Q.Form
  α := Q.α
  forms := fun _ h => FormsAsCovers.Close.exists_rational_forms hE hK h
  realised := fun π => let ⟨n, hn, f, h⟩ := hR π; ⟨n, hn, ofRelease f, h⟩
  ι := ι
  Fr := Fr
  frob := hFr
  pos_ι := hc.pos
  completes := fun π => let ⟨μ, h, ⟨c⟩⟩ := hc.out π; ⟨μ, hasShifts h, ⟨completion c⟩⟩

theorem nonempty_frame {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms} (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hR : Realised Q)
    (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f) : Nonempty Frame := by
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨Λ⟩ := (FiniteCoverTheory.Main.setting.labels hE hA hι ℚ).1
  obtain ⟨Fr, hFr, hc⟩ := hι
  exact ⟨frame hK hR hC hE hA Λ hFr hc⟩

end GeneralLinearForms.Link
