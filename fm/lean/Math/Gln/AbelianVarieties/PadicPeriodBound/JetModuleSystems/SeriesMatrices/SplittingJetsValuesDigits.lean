import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.ActionOnModularPoints
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.JetModules

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {b : Base} {ι κ μ ν : ExponentialSizeIndexSets b}
variable {V : Type} [Fintype V] {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {a a' a'' : MonomialBoxLevel b V}
  {φ : LaurentMatrixFamily V k κ ι} {t t' : PM k (Option V) κ ι} {D : ∀ j, MvPolynomial (Option V) (k j)}
variable {rp : ∀ j, PeriodBoundConeSystems.FieldMatrixRepresentation (F j) (k j)} {L : StableSubobjectLattices W rp b} (hL : L.Laws) {m : LevelwiseModuleStructure L} (v : m.ms.ValLaws (Option V)) {u : L.X (amb ι a)}
include v
variable (h : m.ms.Mod a.sd u)
include h
theorem split_jet {N : ℕ → Type} (nd : ∀ j, ν.ι j → N j) (od : ∀ j, ν.ι j → Option V → ℕ) (pt : ∀ j, N j → Option V → k j)
    (i : ∀ j x y, nd j x = nd j y → od j x = od j y → x = y) (cl : ∀ j y, ∀ o ≤ od j y, ∃ x, nd j y = nd j x ∧ od j x = o) {c : Mat k ν a.ix} (q : IsQuasiIsomorphism₂ c)
    (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, c j y x = ∏ v, (x v : ℕ).choose (od j y v) * pt j (nd j y) v ^ (x v - od j y v))
    (d : ∀ j, ν.ι j → ℕ) (z : ∀ j x y, nd j x = nd j y → d j x = d j y) :
    L.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 (L.op (kn ι c) u) = L.op (kn ι c) u := by
  choose ψ w p r using fun j => exists_jetModule (od := fun y => Finsupp.equivFunOnFinite.symm (od j y)) (fun x y s s' => i j x y s (Equiv.injective _ s'))
    (fun y o l => (cl j y o l).imp fun x s => ⟨s.1, Finsupp.ext (congrFun s.2)⟩) (pt j)
  rw [operator_eq_value_of_evaluationMatrix v h ψ q (e.mono fun j e => ⟨w j, Matrix.ext fun y x => (e y x).trans (r j _ y x).symm⟩)]
  exact graded_value_split v h ψ d (.of_forall fun j s y x n => z j _ _ (p j s y x n))
theorem split_ev (pt : ∀ j, ν.ι j → Option V → k j) {c : Mat k ν a.ix} (q : IsQuasiIsomorphism₂ c) (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, c j y x = ∏ v, pt j y v ^ (x v : ℕ))
    (d : ∀ j, ν.ι j → ℕ) : L.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 (L.op (kn ι c) u) = L.op (kn ι c) u :=
  split_jet v h (fun _ y => y) 0 pt (fun _ _ _ e _ => e) (fun _ y _ l => ⟨y, rfl, (le_antisymm l bot_le).symm⟩) q (by simpa using e) d fun _ _ _ => congrArg _
theorem splitting_digit (p : ℕ → ℕ) {c : Mat k a'.ix a.ix} (q : IsQuasiIsomorphism₂ c)
    (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, c j y x = ∏ v, (((x v : ℕ).choose (y v % p j) * ((y v : ℕ) / p j) ^ ((x v : ℕ) - (y v : ℕ) % p j) : ℕ) : k j))
    (d : ∀ j, (Option V → ℕ) → ℕ) : L.gr (ι := amb ι a') (fun j y => d j fun v => y.2 v / p j) 1 (L.op (kn ι c) u) = L.op (kn ι c) u :=
  split_jet v h (ν := a'.ix) (fun j y v => (y v : ℕ) / p j) (fun j y v => (y v : ℕ) % p j) (fun _ n v => n v)
    (fun j x y s s' => funext fun v => Fin.ext (by rw [← Nat.div_add_mod (x v) (p j), congrFun s v, congrFun s' v, Nat.div_add_mod]))
    (fun j y o l => by
      have w : ∀ v, p j = 0 ∨ o v < p j := fun v => (p j).eq_zero_or_pos.imp_right fun z => (l v).trans_lt (Nat.mod_lt _ z)
      exact ⟨fun v => ⟨o v + p j * (y v / p j), ((Nat.add_le_add_right (l v) _).trans_eq (Nat.mod_add_div _ _)).trans_lt (y v).2⟩,
        funext fun v => (w v).elim (fun z => by simp [z]) fun z => by simp [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt z), Nat.div_eq_of_lt z],
        funext fun v => (w v).elim (fun z => by simp [z]) fun z => by simp [Nat.mod_eq_of_lt z]⟩)
    q (by simpa using e) (fun j y => d j fun v => y v / p j) fun _ _ _ => congrArg _

end JetModuleSystems.S
