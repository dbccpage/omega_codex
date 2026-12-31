import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.OpenCell
import Gln.Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem continuous_realEval (w : InfinitePlace F) : Continuous (evR (S0 := S0) w) := (continuous_apply w).comp continuous_fst
theorem continuous_finiteEval (v : S0) : Continuous (evS v) := (continuous_apply v).comp continuous_snd
theorem semilocal_matrix_ext {ι : Type} {g h : Matrix ι ι (RR F S0)} (e : ∀ w, g.map (evR w) = h.map (evR w))
    (e' : ∀ v, g.map (evS v) = h.map (evS v)) : g = h := Matrix.ext fun i j =>
  Prod.ext (funext fun w => congrFun (congrFun (e w) i) j) (funext fun v => congrFun (congrFun (e' v) i) j)
def ofR (g : SAdicSymplecticGroup F S0 n) : Sp n (RR F S0) := ⟨Matrix.of fun i j => (fun w => (g.1 w).val i j, fun v => (g.2 v).val i j), by
  rw [SymplecticGroup.mem_iff]
  refine semilocal_matrix_ext (fun w => ?_) fun v => ?_
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J]
    exact SymplecticGroup.mem_iff.1 (g.1 w).2
  · rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J]
    exact SymplecticGroup.mem_iff.1 (g.2 v).2⟩
def toR : Sp n (RR F S0) ≃ₜ* SAdicSymplecticGroup F S0 n where
  toFun g := (fun w => spMap (evR w) g, fun v => spMap (evS v) g)
  invFun := ofR
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := Prod.ext (funext fun _ => spMap_mul _ g h) (funext fun _ => spMap_mul _ g h)
  continuous_toFun := (continuous_pi fun w => spMap_cont (continuous_realEval w)).prodMk
    (continuous_pi fun v => spMap_cont (continuous_finiteEval v))
  continuous_invFun := continuous_symplectic_of_entries fun i j => (continuous_pi fun w => (continuous_symplectic_entry i j).comp
    ((continuous_apply w).comp continuous_fst)).prodMk (continuous_pi fun v => (continuous_symplectic_entry i j).comp
    ((continuous_apply v).comp continuous_snd))
theorem symplecticSemilocalEquiv_fst (g : Sp n (RR F S0)) (w) : (toR g).1 w = spMap (evR w) g := rfl
theorem symplecticSemilocalEquiv_snd (g : Sp n (RR F S0)) (v) : (toR g).2 v = spMap (evS v) g := rfl
theorem symplecticSemilocalEquiv_siegelLevi (a : GL (Fin n) (RR F S0)) (a') : toR (mS a) = (mA (a, a')).1 :=
  Prod.ext (funext fun _ => spMap_siegelLevi _ a) (funext fun _ => spMap_siegelLevi _ a)
theorem symplecticSemilocalEquiv_siegelUnipotent (b : Sym n (RR F S0)) (b') : toR (nS b) = (AdelicThetaCover.nA b b').1 :=
  Prod.ext (funext fun _ => spMap_siegelUnipotent _ b) (funext fun _ => spMap_siegelUnipotent _ b)
theorem symplecticSemilocalEquiv_mem_radical {wt} {x : Sp n (RR F S0)} (hx : x ∈ unipotentRadicalSp wt (RR F S0)) :
    ((toR x, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 wt :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => spMap_mem_unipotentRadicalSp _ hx, fun _ => spMap_mem_unipotentRadicalSp _ hx, one_mem _⟩
theorem symplecticSemilocalEquiv_symm_mem_radical {wt} {x : GA F S0 n} (hx : x ∈ adelicUnipotentRadicalSp S0 wt) : toR.symm x.1 ∈ unipotentRadicalSp wt (RR F S0) := by
  obtain ⟨h1, h2, -⟩ := mem_adelicRadicalSp_iff.1 hx
  refine mem_unipotentRadicalSp.2 fun a b h => Prod.ext (funext fun w => ?_) (funext fun v => ?_)
  · refine (h1 w a b h).trans ?_
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
  · refine (h2 v a b h).trans ?_
    by_cases e : a = b <;> simp [Matrix.one_apply, e]
theorem unipotentCharacter_symplecticSemilocalEquiv (ψ : GlobalAddCharacter F S0) (x : Sp n (RR F S0)) :
    ψ.N ((toR x, 1) : GA F S0 n) = ψ.rr (genericCharacterArg (toSemilocalRing F S0 2⁻¹) x) := by
  rw [ψ.N_eq]
  have h1 : ∀ w, genericCharacterArg 2⁻¹ (spMap (evR w) x) = evR w (genericCharacterArg (toSemilocalRing F S0 2⁻¹) x) := fun w => by
    rw [← genericCharacterArg_spMap]; congr 1; simp [evR, toSemilocalRing, map_ofNat]
  have h2 : ∀ v, genericCharacterArg 2⁻¹ (spMap (evS v) x) = evS v (genericCharacterArg (toSemilocalRing F S0 2⁻¹) x) := fun w => by
    rw [← genericCharacterArg_spMap]; congr 1; simp [evS, toSemilocalRing, map_ofNat]
  simp only [symplecticSemilocalEquiv_fst, symplecticSemilocalEquiv_snd, h1, h2]
  have : genericCharacterArg (toFiniteAdelesAway F S0 2⁻¹) (1 : FiniteAdelicSymplecticGroup F S0 n) = 0 := by simpa using genericCharacterArg_siegelUnipotent (n := n) (toFiniteAdelesAway F S0 2⁻¹) 0
  rw [this]; simp; rfl
example : NormedCommRing (RR F S0) := inferInstance
example : CompleteSpace (RR F S0) := inferInstance
example : IsOpen (Cell n (RR F S0)) := Cell_open
end SymplecticTransfer.E5
