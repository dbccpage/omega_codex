import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroups

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime

noncomputable section
variable (p : ℕ) [Fact p.Prime]
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (BaseAtEveryPrime ArithAtEveryPrime)

def HasUniformSymmetricWeightsAtEveryPrime (B : BaseAtEveryPrime p) : Prop := ∃ s : ℤ → ℕ, SenWeightsSurfaceGroups.Unif p B.ρ s ∧ ∀ k : ℤ, s k = s (1 - k)

structure CtxAtEveryPrime extends BaseAtEveryPrime p where
  uf : HasUniformSymmetricWeightsAtEveryPrime p toBaseAtEveryPrime
  P : Up.L0.CtxAtEveryPrime p
  pr : P.F →* F
  pr_cont : Continuous pr
  pr_surjective₅ : Function.Surjective pr
  pr_ker : ∀ y : P.F, pr y = 1 ↔ y ∈ Up.L0.Rad P.x
  mem_H0_iff₂ : ∀ τ : padicInertiaSubgroup p, τ ∈ P.H0 ↔ τ ∈ H0
  pr_eq : ∀ (τ : P.H0) (τ' : H0), (τ : padicInertiaSubgroup p) = τ' → ∀ y : P.F, pr (P.ρ τ y) = ρ τ' (pr y)

instance instCoeOutCtxBaseAtEveryPrime : CoeOut (CtxAtEveryPrime p) (BaseAtEveryPrime p) := ⟨CtxAtEveryPrime.toBaseAtEveryPrime⟩
variable {p}

structure ModAtEveryPrime (X : CtxAtEveryPrime p) where
  V : Subgroup X.F
  up : Up.L0.ModAtEveryPrime X.P
  ab : X.F → Fin (up.d + 1 + up.e) → ℤ_[p]
  hV : ∀ y : X.P.F, y ∈ up.V ↔ X.pr y ∈ V
  hab : ∀ y ∈ up.V, up.ab y = ab (X.pr y)

namespace ModAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod
variable {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X)

abbrev d : ℕ := M.up.d

abbrev e : ℕ := M.up.e

abbrev FreeModuleRank₂ : ℕ := M.up.R

def R : ℕ := M.V.index * (2 * X.g - 2) + 1

abbrev h : ℕ := M.d + 1 + M.e

abbrev B : Type := Fin M.h → ℤ_[p]

def IsFull : Prop := Full p X.ρ M.V M.ab

def IsModPowerKernel (k : ℕ) (W : Subgroup X.F) : Prop := ∀ v, v ∈ W ↔ v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i

def Perfect : Prop := ∀ v ∈ M.V, v ∈ Cusp X.x → M.ab v = 0 → v = 1

def ClosedFormHasWeight (k : ℤ) (c : Fin M.h → ℂ_[p]) : Prop := (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V k

abbrev D : X.P.F → Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h := M.up.D

abbrev T : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicComplexPowerSeries p M.h) := M.up.T

abbrev lam : Fin M.h → ℂ_[p] := M.up.lam

def δ (r : Fin M.FreeModuleRank₂) : M.B := M.up.ab (M.up.b r)

def C : Submodule (padicIntMvPowerSeries p M.h) (Fin M.FreeModuleRank₂ → padicIntMvPowerSeries p M.h) :=
  Submodule.span (padicIntMvPowerSeries p M.h) (M.D '' (Up.L0.Rad X.P.x : Set X.P.F))

end ModAtEveryPrime

structure PtAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) where
  c : Fin (M.d + 1) → Fin M.h → ℂ_[p]
  c_wt : ∀ j, M.ClosedFormHasWeight 1 (c j)
  c_ind : LinearIndependent ℂ_[p] c
  G : GaussField₂ p (M.d + 1)

namespace PtAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Pt
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)

def up : Up.L0.PtAtEveryPrime M.up where
  c := z.c
  c_wt := by
    intro l
    obtain ⟨H, h1, h2, ⟨h3, h3'⟩, h4⟩ := z.c_wt l
    have hv : ∀ v : M.up.V, X.pr v ∈ M.V := fun v => (M.hV v).1 v.2
    have he : (fun v : M.up.V => form (z.c l) (M.up.ab v)) =
        (fun v : M.V => form (z.c l) (M.ab v)) ∘ fun v : M.up.V => (⟨X.pr v, hv v⟩ : M.V) :=
      funext fun v => by simp only [Function.comp, M.hab v v.2]
    refine ⟨H, h1, fun τ hτ => (X.mem_H0_iff₂ τ).2 (h2 hτ), ⟨?_, ?_⟩, ?_⟩
    · rw [he]
      exact h3.comp ((X.pr_cont.comp continuous_subtype_val).subtype_mk _)
    · intro u v
      have := h3' ⟨X.pr u, hv u⟩ ⟨X.pr v, hv v⟩
      simp only [Subgroup.coe_mul, ← map_mul] at this ⊢
      rw [M.hab _ (mul_mem u.2 v.2), M.hab _ u.2, M.hab _ v.2]
      exact this
    · intro σ hσ u hu
      have e := X.pr_eq σ ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ rfl u
      have := h4 ⟨σ, (X.mem_H0_iff₂ σ).1 σ.2⟩ hσ ⟨X.pr u, hv u⟩ (e ▸ (M.hV _).1 hu)
      simp only at this ⊢
      rw [M.hab _ hu, M.hab _ u.2, e]
      exact this
  c_ind := z.c_ind
  G := z.G

def β (a : M.B) : z.G.CC := ∑ j, z.G.θ j * z.G.io (form (z.c j) a)

def T0 : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (PowerSeries z.G.CC) := M.T.map (onS z.G.io z.β)

def T : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (PowerSeries z.G.CC) := M.up.LineGradedSenMatrix z.G z.β

def K (x : z.G.CC) : Submodule z.G.CC (Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) := KK z.β z.T M.δ x

def C : Submodule (PowerSeries z.G.CC) (Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) :=
  Submodule.span (PowerSeries z.G.CC)
    ((fun (y : X.P.F) (r : Fin M.FreeModuleRank₂) => onZ z.G.io z.β (M.D y r)) '' (Up.L0.Rad X.P.x : Set X.P.F))

def CuspSections₂ (x : z.G.CC) : Submodule z.G.CC (Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) := z.K x ⊓ z.C.restrictScalars z.G.CC

def m (x : z.G.CC) : ℕ := Module.finrank z.G.CC (z.K x) - Module.finrank z.G.CC (z.CuspSections₂ x)

def Cv (ψ : AddChar M.B z.G.CC) : Submodule z.G.CC (Fin M.FreeModuleRank₂ → z.G.CC) :=
  Submodule.span z.G.CC
    ((fun (y : X.P.F) (r : Fin M.FreeModuleRank₂) => val z.β ψ (onZ z.G.io z.β (M.D y r))) '' (Up.L0.Rad X.P.x : Set X.P.F))

def Cl (x : z.G.CC) : Prop := 0 < z.m x

def Reps (XX : Finset z.G.CC) : Prop :=
  (∀ x ∈ XX, z.Cl x) ∧ (∀ x ∈ XX, ∀ x' ∈ XX, Eqv z.β x x' → x = x') ∧ ∀ x, z.Cl x → ∃ x0 ∈ XX, Eqv z.β x0 x

def P (x : z.G.CC) : z.G.De → M.B := z.G.PP z.β x

def eta (x : z.G.CC) : Fin M.h → Fin (M.d + 1) → z.G.CC := z.G.hy (z.P x)

def E (x : z.G.CC) (j k : Fin (M.d + 1)) : z.G.CC := z.G.frm (z.c j) fun i => z.eta x i k

def Level : Prop := ∀ x, z.Cl x → z.eta x ≠ 0

def Grp (U : Subgroup (padicInertiaSubgroup p)) : Prop :=
  IsOpen (U : Set (padicInertiaSubgroup p)) ∧ U ≤ X.H0 ∧ actionPreservesSubgroup p X.ρ U M.V ∧
    ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ U → ∀ v ∈ M.V, ∀ j, form (z.c j) (M.ab (X.ρ u v)) =
      chi p ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

def Alg (A : ArithAtEveryPrime X.toBaseAtEveryPrime) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
    A.ρ1 u v ∈ M.V ∧ ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

def CuspValuedAtZeroSections (x : z.G.CC) : Submodule z.G.CC (Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) :=
  Submodule.span z.G.CC {w | w ∈ z.K x ∧ (fun r => PowerSeries.constantCoeff (w r)) ∈ z.Cv 1}

def CuspValuedAtTorsionSections (k : ℕ) (x : z.G.CC) : Submodule z.G.CC (Fin M.FreeModuleRank₂ → PowerSeries z.G.CC) :=
  Submodule.span z.G.CC {w | w ∈ z.K x ∧ ∀ ψ : AddChar M.B z.G.CC, (∀ a, ψ a ^ p ^ k = 1) →
    (fun r => val z.β ψ (w r)) ∈ z.Cv ψ}

def ky (x : z.G.CC) : ℕ := Module.finrank z.G.CC (z.CuspValuedAtZeroSections x) - Module.finrank z.G.CC (z.CuspSections₂ x)

def jk (k : ℕ) (x : z.G.CC) : ℕ := Module.finrank z.G.CC (z.CuspValuedAtTorsionSections k x) - Module.finrank z.G.CC (z.CuspSections₂ x)

def Sep (k : ℕ) (μ : ℝ) : Prop := ∀ κ κ', z.Cl κ → z.Cl κ' → ‖κ - κ'‖ ≤ μ →
  ∃ a : M.B, κ' = κ + z.β ((p : ℤ_[p]) ^ k • a)

def BlockHasPointAt (x : z.G.CC) (y : Fin (M.d + 1) → z.G.CC) : Prop :=
  z.eta x ≠ 0 ∧ ∀ k, ∃ la : z.G.CC, ∀ j, z.E x j k = la * y j

open Classical in
def etaAt (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC) (i : Fin M.h) (k : Fin (M.d + 1)) : z.G.CC :=
  ∑ x ∈ XX.filter (fun x => z.BlockHasPointAt x y), (z.m x : z.G.CC) * z.eta x i k

def IsVisiblePoint₂ (y : Fin (M.d + 1) → z.G.CC) : Prop := y ≠ 0 ∧ ∃ XX, z.Reps XX ∧ z.etaAt XX y ≠ 0

open Classical in
def scale (J : Set (Fin (M.d + 1))) (N : ℕ) : PtAtEveryPrime M where
  c := fun l => (if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) • z.c l
  c_wt := by
    intro l
    obtain ⟨H, h1, h2, h3, h4⟩ := z.c_wt l
    have hf : ∀ (t : ℂ_[p]) (a : M.B), form (t • z.c l) a = t * form (z.c l) a := by
      intro t a
      simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨H, h1, h2, ?_, ?_⟩
    · simp only [hf]
      exact (ContinuousPadicComplexHoms p M.V).smul_mem _ (show _ ∈ ContinuousPadicComplexHoms p M.V from h3)
    · intro σ hσ u hu
      have h5 := h4 σ hσ u hu
      have h6 : (σ : padicInertiaSubgroup p) • (if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) =
          (if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) := by
        split_ifs
        · exact smul_one ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)
        · exact (smul_pow' ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) _ _).trans (congrArg (· ^ N)
            (map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) p))
      have h7 : ∀ a b : ℂ_[p], (σ : padicInertiaSubgroup p) • (a * b) = (σ : padicInertiaSubgroup p) • a * (σ : padicInertiaSubgroup p) • b :=
        fun a b => smul_mul' ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) a b
      simp only [hf] at h5 ⊢
      rw [h5, h7, h6]
      ring
  c_ind := by
    have hp : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have h := z.c_ind.units_smul fun l => if l ∈ J then (1 : ℂ_[p]ˣ) else Units.mk0 (p : ℂ_[p]) hp ^ N
    convert h using 2 with l
    by_cases hl : l ∈ J <;> simp [hl, Units.smul_def]
  G := z.G

end PtAtEveryPrime

structure StepAtEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') where
  k : ℕ
  hV : M.IsModPowerKernel k M'.V
  π : M'.B →ₗ[ℤ_[p]] M.B
  hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)
  ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)
  hc : ∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a)
  φ : z.G.CC →+* z'.G.CC
  φ_norm : ∀ a, ‖φ a‖ = ‖a‖
  mapCompEmbedding : ∀ a, φ (z.G.io a) = z'.G.io a
  φ_θ : ∀ j, φ (z.G.θ j) = z'.G.θ (ι j)

namespace StepAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Step
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')

abbrev pt (N : ℕ) : PtAtEveryPrime M' := z'.scale (Set.range s.ι) N

def scale (N : ℕ) : StepAtEveryPrime z (s.pt N) where
  k := s.k
  hV := s.hV
  π := s.π
  hπ := s.hπ
  ι := s.ι
  hc := fun j a => by
    have h : (s.pt N).c (s.ι j) = z'.c (s.ι j) := by simp [PtAtEveryPrime.scale]
    rw [h]
    exact s.hc j a
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ

def πC (y : Fin M'.h → z'.G.CC) (i : Fin M.h) : z'.G.CC := ∑ i', z'.G.zp (s.π (Pi.single i' 1) i) * y i'

def Near (x' : z'.G.CC) (κ : z.G.CC) : Prop := z.Cl κ ∧ ∀ κ', z.Cl κ' → ‖x' - s.φ κ‖ ≤ ‖x' - s.φ κ'‖

def Clu (x' : z'.G.CC) (κ : z.G.CC) : Prop :=
  ∃ (κ0 : z.G.CC) (a : M.B), s.Near x' κ0 ∧ κ = κ0 + z.β ((p : ℤ_[p]) ^ s.k • a)

def Par (x' : z'.G.CC) (x : z.G.CC) : Prop := ∃ κ0, s.Near x' κ0 ∧ Eqv z.β κ0 x

open Classical in
def Fine (μ C : ℝ) : Prop :=
  0 < μ ∧ z.Sep s.k μ ∧ (∀ l, l ∉ Set.range s.ι → ∀ i, ‖z'.c l i‖ ≤ μ) ∧
  (∀ x', z'.Cl x' → ∃ κ, s.Near x' κ ∧ ‖x' - s.φ κ‖ ≤ μ) ∧
  (∀ XX', z'.Reps XX' → ∀ κ, z.Cl κ →
    ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), z'.m x' = z.m κ ∧
    ∑ x' ∈ XX'.filter (fun x' => s.Clu x' κ), z'.ky x' ≤ z.jk s.k κ) ∧
  ∀ x' x, z'.Cl x' → s.Par x' x →
    (∀ i j, ‖s.πC (fun i' => z'.eta x' i' (s.ι j)) i - s.φ (z.eta x i j)‖ ≤ μ) ∧
    (∀ i l, l ∉ Set.range s.ι → ‖s.πC (fun i' => z'.eta x' i' l) i‖ ≤ μ) ∧ ∀ i' l, ‖z'.eta x' i' l‖ ≤ C

def Blk {X1 : CtxAtEveryPrime p} {M1 M1' : ModAtEveryPrime X1} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'} (s1 : StepAtEveryPrime z1 z1')
    (N : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]) : Prop :=
  ∀ l j, (l ∈ Set.range s1.ι ↔ j ∉ Set.range s.ι) → N l j = 0

end StepAtEveryPrime

structure SymAtEveryPrime {X X1 : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) where
  φ : X.F → X1.F
  bij : Set.BijOn φ M.V M1.V
  mul : ∀ v ∈ M.V, ∀ w ∈ M.V, φ (v * w) = φ v * φ w
  cont : ContinuousOn φ M.V
  σ : padicAbsGaloisGroup p
  u : padicInertiaSubgroup p → X.F
  tw : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ X.H0 ∧ ContinuousOn u H ∧
    ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H → u τ ∈ M.V ∧ ∃ τ1 : X1.H0,
      ((τ1 : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = σ * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * σ⁻¹ ∧
      ∀ v ∈ M.V, X1.ρ τ1 (φ v) = φ (u τ * X.ρ τ v * (u τ)⁻¹)
  q : M.B ≃ₗ[ℤ_[p]] M1.B
  hq : ∀ v ∈ M.V, M1.ab (φ v) = q (M.ab v)

namespace SymAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Sym
variable {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1)

def Lat (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) (N : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) ℂ_[p]) : Prop :=
  (∀ l j, ‖N l j‖ ≤ 1) ∧
  (∃ N' : Matrix (Fin (M.d + 1)) (Fin (M1.d + 1)) ℂ_[p], (∀ j l, ‖N' j l‖ ≤ 1) ∧ N * N' = 1 ∧ N' * N = 1) ∧
  ∀ l a, form (z1.c l) (y.q a) = chi p y.σ * ∑ j, N l j * y.σ • form (z.c j) a

def Conj {M M1 : ModAtEveryPrime X} (y : SymAtEveryPrime M M1) (v : X.F) : Prop := y.σ = 1 ∧ ∀ w ∈ M.V, y.φ w = v * w * v⁻¹

end SymAtEveryPrime

structure TrAtEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (z : PtAtEveryPrime M) (z1 : PtAtEveryPrime M1) where
  y : SymAtEveryPrime M M1
  N : Matrix (Fin (M1.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  lat : y.Lat z z1 N
  γ : z.G.CC ≃+* z1.G.CC
  γ_norm : ∀ a, ‖γ a‖ = ‖a‖
  mapEmbeddingEqSmul : ∀ a, γ (z.G.io a) = z1.G.io (y.σ • a)
  γ_θ : ∀ j, γ (z.G.θ j) = ∑ l, z1.G.θ l * z1.G.io (N l j)
  a : Fin (M.d + 1) → ℂ_[p]
  ha : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ ∈ H, ∀ j,
    form (z.c j) (M.ab (y.u τ)) = chi p (τ : padicAbsGaloisGroup p) * (τ : padicAbsGaloisGroup p) • a j - a j

def TrAtEveryPrime.map {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1) (x : z.G.CC) :
    z1.G.CC := z1.G.io (chi p t.y.σ) * t.γ (x + ∑ j, z.G.θ j * z.G.io (t.a j))

namespace StepAtEveryPrime
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Step
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')

def Compat {X1 : CtxAtEveryPrime p} {M1 M1' : ModAtEveryPrime X1} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'} (s1 : StepAtEveryPrime z1 z1') (t : TrAtEveryPrime z z1)
    (t' : TrAtEveryPrime z' z1') : Prop :=
  t'.y.σ = t.y.σ ∧ (∀ v ∈ M'.V, t'.y.φ v = t.y.φ v) ∧ s.Blk s1 t'.N ∧ (∀ x, t'.γ (s.φ x) = s1.φ (t.γ x)) ∧
    ∀ j, t'.a (s.ι j) = t.a j

def Stab (W : Subgroup X.F) : Prop :=
  ∀ v ∈ W, ∃ (y : SymAtEveryPrime M' M') (N : Matrix (Fin (M'.d + 1)) (Fin (M'.d + 1)) ℂ_[p]),
    y.Conj v ∧ y.Lat z' z' N ∧ s.Blk s N

end StepAtEveryPrime

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.L0
