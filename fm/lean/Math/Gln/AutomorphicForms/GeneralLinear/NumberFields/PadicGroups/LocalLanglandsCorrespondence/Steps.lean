import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.Steps

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} (L : Pairs.Place v) (R : Family) (a : Weil t →ₜ* (kv v)ˣ) (ε : Constants) (par : Map v t)
variable (t) in
def St_constants : Prop := ∀ d (ι : Type) (U : Ultrafilter ι) (σ : ι → Weil t → ℂ) σ', (∀ i, Automorphic.IsChar d (σ i)) → Automorphic.IsChar d σ' → Tendsto σ U (𝓝 σ') →
  (∀ᶠ i in U, ∀ w : Weil t, QuaternionForms.WeilGroup.deg w.1 = 0 → σ i w = σ' w) → Tendsto (fun i => ε t (σ i)) U (𝓝 (ε t σ'))
def St_epsilon : Prop := ∀ n m, KeepsFactors ε par n m
def St_twists : Prop := KeepsDeterminants a par ∧ KeepsTwists a par
def St_separated : Prop := ∀ n m m' (h : m + m' = n) (π : Irr v n) τ τ' (x : ℝ), π.Embeds h τ τ' → Slopes (par τ) (Set.Iic x) → Slopes (par τ') (Set.Ioi x) → par π = par τ + par τ'
def St_pairing : Prop := (∀ n (π : Irr v n), ∃ π₀, π.IsContragredient π₀ ∧ ∀ π', π.IsContragredient π' ↔ π₀.Iso π') ∧ ∀ n m m' (h : m + m' = n) (π π' : Irr v n) x τ τ' σ σ',
  π.HasDatum L h x τ τ' → π.IsContragredient π' → τ.IsContragredient σ → τ'.IsContragredient σ' → π'.Embeds ((add_comm m' m).trans h) σ' σ
def St_duals : Prop := KeepsDuals par
variable (t)
def St_complete : Prop := ∀ n > 0, ∀ (e : Level v) (ν : GLv v n →₀ ℂ), (∀ M ∈ cuspModels t L R n, ∀ w ∈ M.W, IsCongruenceRightInvariant v e.1 w → act ν w 1 = 0) → ∀ w, Pairs.Left L.ψ w → IsCongruenceRightInvariant v e.1 w → act ν w 1 = 0
def St_converse : Prop := ∀ n > 0, ∀ A B : Space L (n + 1), A.Regular → B.Regular →
  (∀ M ∈ cuspModels t L R n, ∃ β P, ∀ C ∈ [A, B], Pairs.HasFactors L.μ L.ψ L.ϖ n.le_succ (C.pairData M.toSpace) β P) → A.W = B.W
def St_unique : Prop := Uniqueness
variable (v) in
def St_additive : Prop := ∀ (K' : Type) [Field K'] [NumberField K'] (t' : K' →+* PadicAlgCl p) v' (e : kv v ≃+* kv v'), SameCompletion t t' e →
  Weil t = Weil t' ∧ q v = q v' ∧ ∀ x, ‖e x‖ = ‖x‖ ∧ RankinSelbergDefinitions.psi (RankinSelbergDefinitions.ev v' (e x)) = RankinSelbergDefinitions.psi (RankinSelbergDefinitions.ev v x)
def St_artin : Prop := ∀ (K' : Type) [Field K'] [NumberField K'] (t' : K' →+* PadicAlgCl p) v' a' (e : kv v ≃+* kv v') (w : Weil t) (w' : Weil t'),
  SameCompletion t t' e → IsArtinMap t' v' a' → w.1 = w'.1 → (a' w').val = e (a w).val
def St_correspondence : Prop := Correspondence

end GeneralLinearForms.LocalBijection
