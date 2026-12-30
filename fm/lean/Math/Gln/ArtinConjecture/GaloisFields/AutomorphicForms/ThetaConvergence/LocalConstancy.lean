import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.ArchimedeanRegularity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ThetaRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs

section loc
variable {k : Type} [Field k] [NumberField k] {N : ℕ}

def pI : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k :=
  { toFun := fun a => a.1, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
def pF : RamanujanSelberg.Ad k →+* (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) :=
  { toFun := fun a => a.2, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem ad_ext {a b : RamanujanSelberg.Ad k} (h1 : pI a = pI b) (h2 : pF a = pF b) : a = b := Prod.ext h1 h2

def glueAdelicMatrix (A B : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k) :=
  Matrix.of fun i j => ((A i j).1, (B i j).2)

theorem glueAdelicMatrix_map_infinitePart (A B : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : (glueAdelicMatrix A B).map pI = A.map pI := rfl
theorem glueAdelicMatrix_map_finitePart (A B : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : (glueAdelicMatrix A B).map pF = B.map pF := rfl

theorem mat_ext {A B : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)} (h1 : A.map pI = B.map pI) (h2 : A.map pF = B.map pF) :
    A = B := by
  ext i j
  exact ad_ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem glueAdelicMatrix_mul (A B A' B' : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) : glueAdelicMatrix A B * glueAdelicMatrix A' B' = glueAdelicMatrix (A * A') (B * B') := by
  apply mat_ext
  · rw [Matrix.map_mul, glueAdelicMatrix_map_infinitePart, glueAdelicMatrix_map_infinitePart, glueAdelicMatrix_map_infinitePart, Matrix.map_mul]
  · rw [Matrix.map_mul, glueAdelicMatrix_map_finitePart, glueAdelicMatrix_map_finitePart, glueAdelicMatrix_map_finitePart, Matrix.map_mul]

theorem glueAdelicMatrix_one : glueAdelicMatrix (1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) 1 = 1 := by
  apply mat_ext <;> rfl

def glueAdelicUnit (A B : RamanujanSelberg.G k N) : RamanujanSelberg.G k N :=
  ⟨glueAdelicMatrix A.val B.val, glueAdelicMatrix (A⁻¹).val (B⁻¹).val, by rw [glueAdelicMatrix_mul, A.mul_inv, B.mul_inv, glueAdelicMatrix_one],
    by rw [glueAdelicMatrix_mul, A.inv_mul, B.inv_mul, glueAdelicMatrix_one]⟩

def IntegralFiniteAdeleSet : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) := {a | ∀ v, a v ∈ v.adicCompletionIntegers k}

theorem isOpen_integralFiniteAdeleSet : IsOpen (IntegralFiniteAdeleSet (k := k)) :=
  RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _

def CongruenceOpenNeighbourhood (L : ℕ) : Set (RamanujanSelberg.G k N) := {u | ∀ i j, algebraMap k (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) ((L : k)⁻¹) * ((u.val i j).2 - ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2) ∈ IntegralFiniteAdeleSet ∧
  ((u⁻¹).val i j).2 ∈ IntegralFiniteAdeleSet}

theorem isOpen_congruenceOpenNeighbourhood (L : ℕ) : IsOpen (CongruenceOpenNeighbourhood (k := k) (N := N) L) := by
  have e : CongruenceOpenNeighbourhood (k := k) (N := N) L = ⋂ i : Fin N, ⋂ j : Fin N,
      ((fun u : RamanujanSelberg.G k N => algebraMap k (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) ((L : k)⁻¹) * ((u.val i j).2 - ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2)) ⁻¹' IntegralFiniteAdeleSet) ∩
      ((fun u : RamanujanSelberg.G k N => ((u⁻¹).val i j).2) ⁻¹' IntegralFiniteAdeleSet) := by
    ext u; simp only [CongruenceOpenNeighbourhood, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]; rfl
  rw [e]
  have hs : Continuous (fun a : RamanujanSelberg.Ad k => a.2) := continuous_snd
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · have h1 : Continuous fun u : RamanujanSelberg.G k N => u.val i j := Units.continuous_val.matrix_elem i j
    exact isOpen_integralFiniteAdeleSet.preimage (continuous_const.mul (Continuous.sub (hs.comp h1) continuous_const))
  · have h1 : Continuous fun u : RamanujanSelberg.G k N => (u⁻¹).val i j := (Units.continuous_val.comp continuous_inv).matrix_elem i j
    exact isOpen_integralFiniteAdeleSet.preimage (hs.comp h1)

theorem one_mem_congruenceOpenNeighbourhood (L : ℕ) : (1 : RamanujanSelberg.G k N) ∈ CongruenceOpenNeighbourhood L := by
  intro i j
  refine ⟨?_, ?_⟩
  · intro v
    show ((algebraMap k (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) ((L : k)⁻¹) * (((1 : RamanujanSelberg.G k N).val i j).2 - ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2)) v) ∈ _
    rw [Units.val_one, sub_self, mul_zero]
    exact zero_mem _
  · intro v
    rw [inv_one, Units.val_one]
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq]; exact one_mem _
    · rw [Matrix.one_apply_ne h]; exact zero_mem _
end loc

section loc2
variable {k : Type} [Field k] [NumberField k] {N : ℕ}

theorem mem_integralGL_of_forall_mem_integers (v : RamanujanSelberg.Pl k) (g : GL (Fin N) (v.adicCompletion k))
    (h : ∀ a b, g.val a b ∈ v.adicCompletionIntegers k) (h' : ∀ a b, (g⁻¹).val a b ∈ v.adicCompletionIntegers k) :
    g ∈ RamanujanSelberg.KO v N := by
  refine ⟨⟨Matrix.of fun a b => ⟨_, h a b⟩, Matrix.of fun a b => ⟨_, h' a b⟩, ?_, ?_⟩, Units.ext (Matrix.ext fun a b => rfl)⟩
  all_goals
    refine Matrix.map_injective (f := ⇑(v.adicCompletionIntegers k).subtype) Subtype.val_injective
      ((Matrix.map_mul ..).trans (Eq.trans ?_ (Matrix.map_one _ (map_zero _) (map_one _)).symm))
  · exact g.mul_inv
  · exact g.inv_mul

theorem one_snd (i j : Fin N) (v : RamanujanSelberg.Pl k) :
    ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 v = (1 : Matrix (Fin N) (Fin N) (v.adicCompletion k)) i j := by
  by_cases h : i = j
  · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
  · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h]; rfl

theorem congruence_of_mem_congruenceOpenNeighbourhood {L : ℕ} (hL : 0 < L) {u : RamanujanSelberg.G k N} (hu : u ∈ CongruenceOpenNeighbourhood L) (v : RamanujanSelberg.Pl k) :
    cpt v u ∈ RamanujanSelberg.KO v N ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k) := by
  have hL0 : (L : v.adicCompletion k) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hLv : Valued.v (L : v.adicCompletion k) ≤ 1 := by
    have : (L : v.adicCompletion k) ∈ v.adicCompletionIntegers k := by
      exact natCast_mem (v.adicCompletionIntegers k) L
    exact (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).mp this
  have key : ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k) := by
    intro i j
    have h1 := (hu i j).1 v
    have e : (algebraMap k (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k) ((L : k)⁻¹) * ((u.val i j).2 - ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2)) v =
        (L : v.adicCompletion k)⁻¹ * (((cpt v u).val - 1) i j) := by
      rw [Matrix.sub_apply, ← one_snd i j v]
      show ((((L : k)⁻¹ : k) : v.adicCompletion k)) * ((u.val i j).2 v - ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) i j).2 v) = _
      congr 1
      change (algebraMap k (v.adicCompletion k) ((L : k)⁻¹)) = _
      rw [map_inv₀, map_natCast]
    rw [e, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, map_inv₀] at h1
    have hpos : (0 : WithZero (Multiplicative ℤ)) < Valued.v (L : v.adicCompletion k) := by
      rw [zero_lt_iff]; exact (map_ne_zero _).mpr hL0
    calc Valued.v (((cpt v u).val - 1) i j)
        = Valued.v (L : v.adicCompletion k) * ((Valued.v (L : v.adicCompletion k))⁻¹ * Valued.v (((cpt v u).val - 1) i j)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ Valued.v (L : v.adicCompletion k) * 1 := by gcongr
      _ = _ := mul_one _
  refine ⟨mem_integralGL_of_forall_mem_integers v _ (fun a b => ?_) (fun a b => ?_), key⟩
  · rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    have e : (cpt v u).val a b = ((cpt v u).val - 1) a b + (1 : Matrix (Fin N) (Fin N) (v.adicCompletion k)) a b := by
      rw [Matrix.sub_apply, sub_add_cancel]
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ((key a b).trans hLv) ?_)
    by_cases h : a = b
    · subst h; rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne h, map_zero]; exact zero_le
  · rw [← map_inv]
    exact (hu a b).2 v
end loc2

theorem locCst : ArtinGalois.AutomorphicHeckeAnalysis.Th.LocCst := by
  intro k _ _ N L F hL hLev hfin
  rw [continuous_iff_continuousAt]
  intro y0
  have hU : ∀ᶠ y in 𝓝 y0, y0⁻¹ * y ∈ CongruenceOpenNeighbourhood (k := k) (N := N) L := by
    have hc : Continuous (fun y : RamanujanSelberg.G k N => y0⁻¹ * y) := continuous_const.mul continuous_id
    have h1 : y0⁻¹ * y0 ∈ CongruenceOpenNeighbourhood (k := k) (N := N) L := by rw [inv_mul_cancel]; exact one_mem_congruenceOpenNeighbourhood L
    exact hc.continuousAt.preimage_mem_nhds ((isOpen_congruenceOpenNeighbourhood L).mem_nhds h1)
  refine ContinuousAt.congr (continuousAt_const (y := F y0)) ?_
  filter_upwards [hU] with y hy
  have hpI : (y0⁻¹ * glueAdelicUnit y0 y).val.map pI = 1 := by
    show (y0⁻¹.val * glueAdelicMatrix y0.val y.val).map pI = 1
    rw [Matrix.map_mul, glueAdelicMatrix_map_infinitePart, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hpF : (y0⁻¹ * glueAdelicUnit y0 y).val.map pF = (y0⁻¹ * y).val.map pF := by
    show (y0⁻¹.val * glueAdelicMatrix y0.val y.val).map pF = (y0⁻¹.val * y.val).map pF
    rw [Matrix.map_mul, glueAdelicMatrix_map_finitePart, ← Matrix.map_mul]
  have hcpt : ∀ v, cpt v (y0⁻¹ * glueAdelicUnit y0 y) = cpt v (y0⁻¹ * y) := by
    intro v; apply Units.ext; apply Matrix.ext; intro i j
    have := congrFun (congrFun hpF i) j
    exact congrArg (fun a : IsDedekindDomain.FiniteAdeleRing (𝓞 k) k => a v) this
  have h1 : F (y0 * (y0⁻¹ * glueAdelicUnit y0 y)) = F y0 := by
    refine hLev _ (fun i j => ?_) (fun v => by rw [hcpt]; exact congruence_of_mem_congruenceOpenNeighbourhood hL hy v) y0
    have := congrFun (congrFun hpI i) j
    rw [Matrix.one_apply] at this
    exact this
  rw [mul_inv_cancel_left] at h1
  rw [← h1]
  exact hfin _ _ (fun i j => rfl)

end ArtinGaloisProofs.ThetaRegularity
