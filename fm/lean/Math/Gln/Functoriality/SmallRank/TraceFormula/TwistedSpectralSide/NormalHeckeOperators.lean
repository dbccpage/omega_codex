import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.HilbertSpace
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBoundHypotheses
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.Multiplicativity
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.LevelSubgroup
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBound
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.CompactIdempotent
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w))
def K1 : Subgroup (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := (TwistedTraceFormula.J.J0 J).comap (e0 E (n + 1)).toMonoidHom
theorem mem_K1 {y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))} : y ∈ K1 J ↔ ∀ w, SimpleTraceFormula.cp w (e0 E (n + 1) y) ∈ J w :=
  Subgroup.mem_comap.trans TwistedTraceFormula.J.mem_J0
theorem K1_open (hJ : IsLevel J) : IsOpen (K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) :=
  (TwistedTraceFormula.J.J0_open (SimpleTraceFormula.soft _ _) hJ).preimage (e0 E (n + 1)).continuous
theorem K1_compact (hJ : IsLevel J) : IsCompact (K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) :=
  (e0 E (n + 1)).toHomeomorph.isCompact_preimage.2 (TwistedTraceFormula.J.J0_compact (SimpleTraceFormula.soft _ _) hJ)
def eps (x : SimpleTraceFormula.GF E (n + 1)) : ℂ := if ∀ w, SimpleTraceFormula.cp w x ∈ J w then 1 else 0
def hkF (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) (y : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) : ℂ :=
  (d.μf.real (K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))))⁻¹ • ψ (e0 E (n + 1) y)
theorem hkP_eq_hkF (V : Finset (Pl E)) (P : MvPolynomial (V × Fin (n + 1)) ℂ) :
    hkP d J V P = hkF d J (hP V P (eps J)) := by
  have : {y' | ∀ w, SimpleTraceFormula.cp w (e0 E (n + 1) y') ∈ J w} = (K1 J : Set (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)))) :=
    Set.ext fun y => (mem_K1 J).symm
  funext y
  simp only [hkP, hkF, this]
  rfl
theorem hkF_eps_eq_compactIdempotent : hkF d J (eps J) = S.CompactIdempotent.eK d.μf (K1 J) := by
  funext y
  simp only [hkF, eps, S.CompactIdempotent.eK, mem_K1]
theorem hkF_sum_translate {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → SimpleTraceFormula.GF E (n + 1)) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    hkF d J (fun x => ∑ i, c i * ψ (x * a i)) =
      fun y => ∑ i, c i * hkF d J ψ (y * (e0 E (n + 1)).symm (a i)) := by
  funext y
  simp only [hkF, map_mul, ContinuousMulEquiv.apply_symm_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
theorem FT_top_hP (V : Finset (Pl E)) (P : MvPolynomial (V × Fin (n + 1)) ℂ) : HeckeMultiplicativity₂.FT ⊤ (hP V P) := by
  refine HeckeMultiplicativity₂.heckePolynomial_subgroupProperty (fun p => ?_) P
  refine ⟨(HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (UnitaryTraceFormula.tk p.1.1 (n + 1) (p.2 + 1))⁻¹).toFinset, inferInstance, fun _ => 1,
    fun c => UnitaryTraceFormula.inc p.1.1 c.1.out, fun _ => trivial, fun ψ x => ?_⟩
  rw [HeckeMultiplicativity₂.hT_sum, ← Finset.sum_coe_sort]
  simp only [one_mul]
def RightLevelInvariantFunctions : Submodule ℂ (SimpleTraceFormula.GF E (n + 1) → ℂ) where
  carrier := {φ | ∀ j ∈ TwistedTraceFormula.J.J0 J, ∀ x, φ (x * j) = φ x}
  add_mem' ha hb j hj x := by simp [ha j hj x, hb j hj x]
  zero_mem' _ _ _ := rfl
  smul_mem' c φ h j hj x := by simp [h j hj x]
theorem hT_mem_rightInvariant {w : Pl E} (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (k : ℕ) {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : ψ ∈ RightLevelInvariantFunctions J) :
    UnitaryTraceFormula.hT w k ψ ∈ RightLevelInvariantFunctions J := fun j hj x => by
  have hj0 := TwistedTraceFormula.J.mem_J0.1 hj
  have hk0 : SimpleTraceFormula.cp w j ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := hJ ▸ hj0 w
  set k0 := SimpleTraceFormula.cp w j with hk0'
  set j' := (UnitaryTraceFormula.inc w k0)⁻¹ * j with hj'
  have e1 : SimpleTraceFormula.cp w j' = 1 := by
    rw [hj', map_mul, map_inv, (HeckeCommutation.inc_spec w k0).1, ← hk0', inv_mul_cancel]
  have e2 : j' ∈ TwistedTraceFormula.J.J0 J := TwistedTraceFormula.J.mem_J0.2 fun v => by
    rw [hj', map_mul, map_inv]
    exact (J v).mul_mem ((J v).inv_mem (HeckeMultiplicativity₂.inc_J (hJ.symm ▸ hk0) v)) (hj0 v)
  have comm : ∀ g, UnitaryTraceFormula.inc w g * j' = j' * UnitaryTraceFormula.inc w g := fun g => SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun v => by
    by_cases hv : v = w
    · subst hv; simp [(HeckeCommutation.inc_spec v g).1, e1]
    · simp [(HeckeCommutation.inc_spec w g).2 v hv]
  have s1 : ∀ y, UnitaryTraceFormula.hT w k ψ (y * j') = UnitaryTraceFormula.hT w k ψ y := fun y => by
    rw [HeckeMultiplicativity₂.hT_sum, HeckeMultiplicativity₂.hT_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc, ← comm, ← mul_assoc]; exact h j' e2 _
  have fx : ψ ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (HeckeCommutation.rr (HeckeCommutation.localInclusionHom w)) :=
    HeckeCommutation.fix_iff.2 fun g hg x => h _ (TwistedTraceFormula.J.mem_J0.2 (HeckeMultiplicativity₂.inc_J (hJ ▸ hg))) x
  have s2 := HeckeCommutation.fix_iff.1 (HeckeCommutation.Tk_mem_fixK k fx) k0 hk0 x
  rw [← HeckeCommutation.hT_eq] at s2
  have e3 : j = UnitaryTraceFormula.inc w k0 * j' := by rw [hj', mul_inv_cancel_left]
  rw [e3, ← mul_assoc, s1, s2]
theorem eps_mem_rightInvariant : eps J ∈ RightLevelInvariantFunctions J := fun j hj x => by
  have hj0 := TwistedTraceFormula.J.mem_J0.1 hj
  simp only [eps, map_mul]
  congr 1
  exact propext (forall_congr' fun w => (J w).mul_mem_cancel_right (hj0 w))
theorem hP_eps_mem_rightInvariant {V : Finset (Pl E)} (hJ : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (P : MvPolynomial (V × Fin (n + 1)) ℂ) :
    hP V P (eps J) ∈ RightLevelInvariantFunctions J :=
  HeckeMultiplicativity₂.hP_mem (S := RightLevelInvariantFunctions J) (fun p ψ hψ => hT_mem_rightInvariant J (hJ _ p.1.2) _ hψ) P (eps_mem_rightInvariant J)
theorem hkF_mul_right_of_mem_K1 {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ} (h : ψ ∈ RightLevelInvariantFunctions J) : ∀ k ∈ K1 J, ∀ y, hkF d J ψ (y * k) = hkF d J ψ y := by
  intro k hk y
  simp only [hkF, map_mul]
  exact congrArg _ (h _ (Subgroup.mem_comap.1 hk) _)
theorem hP_tr {V : Finset (Pl E)} (P : MvPolynomial (V × Fin (n + 1)) ℂ) : ∃ (ι : Type) (_ : Fintype ι)
    (c : ι → ℂ) (a : ι → SimpleTraceFormula.GF E (n + 1)), ∀ ψ, hP V P ψ = fun x => ∑ i, c i * ψ (x * a i) := by
  obtain ⟨ι, f, c, a, -, h⟩ := FT_top_hP V P
  exact ⟨ι, f, c, a, fun ψ => funext fun x => h ψ x⟩
theorem integrable_hkF_hP (hJ : IsLevel J) {V : Finset (Pl E)} (P : MvPolynomial (V × Fin (n + 1)) ℂ) :
    Integrable (hkF d J (hP V P (eps J))) d.μf := by
  have := d.hf
  obtain ⟨ι, f, c, a, h⟩ := hP_tr P
  rw [h, hkF_sum_translate, hkF_eps_eq_compactIdempotent]
  exact S.CompactIdempotent.tr_int d.μf c _ (S.CompactIdempotent.integrable_compactIdempotent d.μf (K1_open J hJ) (K1_compact J hJ))
end CompactIdempotent
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.CompactIdempotent
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
theorem op_hP (P : MvPolynomial (V × Fin (n + 1)) ℂ) {ι : Type} [Fintype ι] (c : ι → ℂ) (a : ι → SimpleTraceFormula.GF E (n + 1))
    (h : ∀ ψ, hP V P ψ = fun x => ∑ i, c i * ψ (x * a i)) {ψ : SimpleTraceFormula.GF E (n + 1) → ℂ}
    (hψ : Integrable (hkF d J ψ) d.μf) (v : (L2A d).E) :
    SimpleTraceFormula.Op (L2f d) d.μf (hkF d J (hP V P ψ)) v =
      SimpleTraceFormula.Op (L2f d) d.μf (hkF d J ψ) (∑ i, c i • (L2f d).ρ ((e0 E (n + 1)).symm (a i))⁻¹ v) := by
  have := d.hf
  rw [h, hkF_sum_translate]
  exact S.CompactIdempotent.op_tr (L2f d) d.μf c _ hψ v
theorem eps_W (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) : eps J ∈ RightInvariantFunctions₅ E (n + 1) V := fun w hw k hk x =>
  eps_mem_rightInvariant J _ (TwistedTraceFormula.J.mem_J0.2 (HeckeMultiplicativity₂.inc_J ((hV w hw).symm ▸ hk))) x
theorem op_mul (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (P Q : MvPolynomial (V × Fin (n + 1)) ℂ)
    (v : (L2A d).E) : SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V (P * Q)) v =
      SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V Q) (SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V P) v) := by
  have := d.hf
  obtain ⟨ι, f, c, a, h⟩ := hP_tr P
  have hm := (hpMul E (n + 1) V P Q (eps J) (eps_W hV)).2
  have he := S.CompactIdempotent.integrable_compactIdempotent d.μf (K1_open J hJ) (K1_compact J hJ)
  rw [hkP_eq_hkF, hkP_eq_hkF, hkP_eq_hkF, hm, op_hP d P c a h (integrable_hkF_hP d J hJ Q),
    op_hP d P c a h (by rw [hkF_eps_eq_compactIdempotent]; exact he), hkF_eps_eq_compactIdempotent,
    S.CompactIdempotent.op_abs (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) (integrable_hkF_hP d J hJ Q) (hkF_mul_right_of_mem_K1 d J (hP_eps_mem_rightInvariant J hV Q))]
theorem hkF_add (f g : SimpleTraceFormula.GF E (n + 1) → ℂ) : hkF d J (f + g) = hkF d J f + hkF d J g := by
  funext y; simp [hkF, smul_add]
theorem hkF_smul (a : ℂ) (f : SimpleTraceFormula.GF E (n + 1) → ℂ) : hkF d J (a • f) = a • hkF d J f := by
  funext y; simp only [hkF, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring
theorem op_add' (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (P Q : MvPolynomial (V × Fin (n + 1)) ℂ)
    (v : (L2A d).E) : SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V (P + Q)) v =
      SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V P) v + SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V Q) v := by
  obtain ⟨Ψ, hΨ⟩ := hp_rep (N := n + 1) V
  have e : hP V (P + Q) (eps J) = hP V P (eps J) + hP V Q (eps J) := by
    have := hΨ (P + Q) ⟨_, eps_W hV⟩
    rw [map_add, LinearMap.add_apply, Submodule.coe_add, ← hΨ, ← hΨ] at this
    exact this
  rw [hkP_eq_hkF, hkP_eq_hkF, hkP_eq_hkF, e, hkF_add, CochainOperators.op_add _ _ (integrable_hkF_hP d J hJ P) (integrable_hkF_hP d J hJ Q)]
  rfl
theorem op_C (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (a : ℂ) {v : (L2A d).E}
    (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) : SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V (MvPolynomial.C a)) v = a • v := by
  have := d.hf
  obtain ⟨Ψ, hΨ⟩ := hp_rep (N := n + 1) V
  have e : hP V (MvPolynomial.C a) (eps J) = a • eps J := by
    have := hΨ (MvPolynomial.C a) ⟨_, eps_W hV⟩
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply] at this
    exact this
  rw [hkP_eq_hkF, e, hkF_smul, hkF_eps_eq_compactIdempotent, CochainOperators.op_smul _ _ _ (S.CompactIdempotent.integrable_compactIdempotent d.μf (K1_open J hJ) (K1_compact J hJ))]
  exact congrArg (a • ·) (S.CompactIdempotent.op_fix (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) hv)
theorem fixed_of_mem_noncuspidalInvariantCochains {l : AlgebraicWeight₂ (A0 E n)} {x : GlobalCochainSpace d (dl l)} (hx : x ∈ NoncuspidalInvariantCochains d l J) (p) : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) (x p) :=
  fun k hk => by
    have := hx.1.2 (e0 E (n + 1) k) ((mem_K1 J).1 hk) p
    simpa using this
end S.CompactIdempotent
namespace S
theorem heckeP : HeckeP := by
  intro E _ _ n d l hU J hJ V hS hV P Q x hx
  refine ⟨PiLp.ext fun p => ?_, PiLp.ext fun p => ?_, fun a => PiLp.ext fun p => ?_⟩
  · rw [mul_comm P Q]
    exact CompactIdempotent.op_mul d hJ hV Q P (x p)
  · exact CompactIdempotent.op_add' d hJ hV P Q (x p)
  · exact CompactIdempotent.op_C d hJ hV a (CompactIdempotent.fixed_of_mem_noncuspidalInvariantCochains d hx p)
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.CompactIdempotent
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
theorem foldr_single {α β : Type} [DecidableEq α] (f : α → β → β) (p : α) (φ : β) (L : List α) (hL : L.Nodup) :
    L.foldr (fun q ψ => (f q)^[Finsupp.single p 1 q] ψ) φ = if p ∈ L then f p φ else φ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨ha, hL'⟩ := List.nodup_cons.1 hL
    rw [List.foldr_cons, ih hL']
    by_cases e : a = p
    · subst e; simp [ha]
    · have : Finsupp.single p 1 a = 0 := by rw [Finsupp.single_apply, if_neg (Ne.symm e)]
      rw [this, Function.iterate_zero, id]
      simp [Ne.symm e]
theorem hP_X {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {V : Finset (Pl E)} (p : V × Fin N) (φ : SimpleTraceFormula.GF E N → ℂ) :
    hP V (MvPolynomial.X p) φ = UnitaryTraceFormula.hT p.1.1 (p.2 + 1) φ := by
  rw [UnitaryTraceFormula.hP, MvPolynomial.support_X, Finset.sum_singleton, CompatibilityTheory.MvPolynomial.coeff_X, if_pos rfl, one_smul,
    foldr_single _ _ _ _ (Finset.nodup_toList _), if_pos (Finset.mem_toList.2 (Finset.mem_univ p))]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w))
def ρH : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) →* Module.End ℂ (L2A d).E where
  toFun x := { toFun := fun v => (L2f d).ρ x v, map_add' := fun a b => map_add _ a b,
               map_smul' := fun c a => map_smul _ c a }
  map_one' := LinearMap.ext fun v => by
    show (L2f d).ρ 1 v = v
    exact UnitaryContinuousRep.one (L2f d) v
  map_mul' a b := LinearMap.ext fun v => by
    show (L2f d).ρ (a * b) v = (L2f d).ρ a ((L2f d).ρ b v)
    exact UnitaryContinuousRep.mul (L2f d) a b v
theorem inc_one (w : Pl E) : UnitaryTraceFormula.inc w (1 : GLv (Fin (n + 1)) w) = 1 := map_one (HeckeCommutation.localInclusionHom w)
theorem inc_mul (w : Pl E) (a b : GLv (Fin (n + 1)) w) : UnitaryTraceFormula.inc w (a * b) = UnitaryTraceFormula.inc w a * UnitaryTraceFormula.inc w b :=
  map_mul (HeckeCommutation.localInclusionHom w) a b
def ρw (w : Pl E) : GLv (Fin (n + 1)) w →* Module.End ℂ (L2A d).E :=
  ((ρH d).comp (e0 E (n + 1)).symm.toMulEquiv.toMonoidHom).comp (HeckeCommutation.localInclusionHom w)
theorem ρw_eq (w : Pl E) (g : GLv (Fin (n + 1)) w) : ρw d w g = ρH d ((e0 E (n + 1)).symm (UnitaryTraceFormula.inc w g)) := rfl
theorem ρH_ap (x : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) (v : (L2A d).E) : ρH d x v = (L2f d).ρ x v := rfl
theorem ρw_ap (w : Pl E) (g : GLv (Fin (n + 1)) w) (v : (L2A d).E) :
    ρw d w g v = (L2f d).ρ ((e0 E (n + 1)).symm (UnitaryTraceFormula.inc w g)) v := by rw [ρw_eq, ρH_ap]
def Sw (w : Pl E) (g : GLv (Fin (n + 1)) w) : Module.End ℂ (L2A d).E :=
  UnitarySimilitudeShimura.hk (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (ρw d w) (HeckeCommutation.ind (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) g)
theorem Sw_apply_eq_sum (w : Pl E) (g : GLv (Fin (n + 1)) w) (v : (L2A d).E) :
    Sw d w g v = ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL w g).toFinset, ρw d w c.out v := HeckeCommutation.hecke_indicator_apply_eq_sum (ρw d w) (HeckeCommutation.finite_doubleCoset_integralGL w g) v
theorem decomp {w : Pl E} (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {j : SimpleTraceFormula.GF E (n + 1)} (hj : j ∈ TwistedTraceFormula.J.J0 J) :
    ∃ k0 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), ∃ j' ∈ TwistedTraceFormula.J.J0 J, j = UnitaryTraceFormula.inc w k0 * j' ∧ ∀ g, UnitaryTraceFormula.inc w g * j' = j' * UnitaryTraceFormula.inc w g := by
  have hj0 := TwistedTraceFormula.J.mem_J0.1 hj
  have hk0 : SimpleTraceFormula.cp w j ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)) := hJ ▸ hj0 w
  set j' := (UnitaryTraceFormula.inc w (SimpleTraceFormula.cp w j))⁻¹ * j with hj'
  have e1 : SimpleTraceFormula.cp w j' = 1 := by rw [hj', map_mul, map_inv, (HeckeCommutation.inc_spec w _).1, inv_mul_cancel]
  refine ⟨_, hk0, j', TwistedTraceFormula.J.mem_J0.2 fun v => ?_, by rw [hj', mul_inv_cancel_left], fun g => SimpleTraceFormula.Soft.finiteAdelicGL_ext_component _ _ fun v => ?_⟩
  · rw [hj', map_mul, map_inv]
    exact (J v).mul_mem ((J v).inv_mem (HeckeMultiplicativity₂.inc_J (hJ.symm ▸ hk0) v)) (hj0 v)
  · by_cases hv : v = w
    · subst hv; simp [(HeckeCommutation.inc_spec v g).1, e1]
    · simp [(HeckeCommutation.inc_spec w g).2 v hv]
theorem mem_fixK_of_fixed {w : Pl E} (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {v : (L2A d).E} (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) :
    v ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (ρw d w) :=
  UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.2 fun a ha => by
    rw [ρw_ap]
    exact hv _ ((mem_K1 J).2 fun u => by rw [ContinuousMulEquiv.apply_symm_apply]; exact HeckeMultiplicativity₂.inc_J (hJ ▸ ha) u)
theorem comm_of {w : Pl E} {x : GLv (Fin (n + 1)) w} {j' : SimpleTraceFormula.GF E (n + 1)} (h : UnitaryTraceFormula.inc w x * j' = j' * UnitaryTraceFormula.inc w x) :
    Commute (ρw d w x) (ρH d ((e0 E (n + 1)).symm j')) :=
  ((show Commute (UnitaryTraceFormula.inc w x) j' from h).map (e0 E (n + 1)).symm.toMulEquiv.toMonoidHom).map (ρH d)
theorem fixed_localDoubleCosetOperator {w : Pl E} (hJ : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (g : GLv (Fin (n + 1)) w) {v : (L2A d).E}
    (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) (Sw d w g v) := fun k hk => by
  obtain ⟨k0, hk0, j', hj', e, hc⟩ := decomp J hJ (TwistedTraceFormula.J.mem_J0.2 ((mem_K1 J).1 hk))
  have hk' : k = (e0 E (n + 1)).symm (UnitaryTraceFormula.inc w k0) * (e0 E (n + 1)).symm j' := by
    rw [← map_mul, ← e, ContinuousMulEquiv.symm_apply_apply]
  have hcomm := HeckeCommutation.hecke_commute_of_commute (ρw d w) (fun x => comm_of d (hc x))
    (HeckeCommutation.isHeckeFunction_indicator (HeckeCommutation.finite_doubleCoset_integralGL w g))
  have h1 : (L2f d).ρ ((e0 E (n + 1)).symm j') (Sw d w g v) = Sw d w g v := by
    have := LinearMap.congr_fun hcomm.eq v
    refine this.symm.trans (congrArg (Sw d w g) (hv _ ((mem_K1 J).2 fun u => by simpa using TwistedTraceFormula.J.mem_J0.1 hj' u)))
  have h2 := UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 (UnitarySimilitudeShimura.Hk.heckeOperator_mem_fixedVectors₃ (HeckeCommutation.isHeckeFunction_indicator (HeckeCommutation.finite_doubleCoset_integralGL w g)) (mem_fixK_of_fixed d J hJ hv)) k0 hk0
  rw [hk']
  exact (UnitaryContinuousRep.mul (L2f d) _ _ _).trans ((congrArg ((L2f d).ρ ((e0 E (n + 1)).symm (UnitaryTraceFormula.inc w k0))) h1).trans
    ((ρw_ap d w k0 _).symm.trans h2))
theorem S_comm {w w' : Pl E} (hw : J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (hw' : J w' = SymplecticTransfer.IntegralGLSubgroup w' (Fin (n + 1)))
    (g : GLv (Fin (n + 1)) w) (g' : GLv (Fin (n + 1)) w') {v : (L2A d).E} (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) :
    Sw d w g (Sw d w' g' v) = Sw d w' g' (Sw d w g v) := by
  by_cases h : w = w'
  · subst h
    exact HeckeCommutation.hk_ind_comm_of_mem_fixK _ LocalHarmonicAnalysis.GelfandKazhdan.trG LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.mul LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose.inv LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset
      (HeckeCommutation.finite_doubleCoset_integralGL w g) (HeckeCommutation.finite_doubleCoset_integralGL w g') (mem_fixK_of_fixed d J hw hv)
  · have hc : ∀ x y, Commute (ρw d w' y) (ρw d w x) := fun x y =>
      ((show Commute (UnitaryTraceFormula.inc w' y) (UnitaryTraceFormula.inc w x) from HeckeCommutation.inc_comm (Ne.symm h) y x).map
        (e0 E (n + 1)).symm.toMulEquiv.toMonoidHom).map (ρH d)
    have : Commute (Sw d w g) (Sw d w' g') := HeckeCommutation.hecke_commute_of_commute (ρw d w)
      (fun x => (HeckeCommutation.hecke_commute_of_commute (ρw d w') (hc x) (HeckeCommutation.isHeckeFunction_indicator (HeckeCommutation.finite_doubleCoset_integralGL w' g'))).symm)
      (HeckeCommutation.isHeckeFunction_indicator (HeckeCommutation.finite_doubleCoset_integralGL w g))
    exact LinearMap.congr_fun this.eq v
theorem sum_bi {w : Pl E} (f : GLv (Fin (n + 1)) w → ℂ)
    (hf : ∀ a ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), ∀ b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1)), ∀ g, f (a * g * b) = f g) (g0 : GLv (Fin (n + 1)) w) :
    ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL w g0).toFinset, f c.out = (HeckeCommutation.finite_doubleCoset_integralGL w g0).toFinset.card • f g0 := by
  refine (Finset.sum_congr rfl fun c hc => ?_).trans (Finset.sum_const _)
  obtain ⟨u, hu, rfl⟩ := (HeckeCommutation.finite_doubleCoset_integralGL w g0).mem_toFinset.1 hc
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (u * g0)
  rw [e]
  exact hf u hu k k.2 g0
end CompactIdempotent
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.CompactIdempotent
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
abbrev HeckeOperatorOnL2 (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E)) (p : V × Fin (n + 1)) :
    (L2A d).E →L[ℂ] (L2A d).E := SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V (MvPolynomial.X p))
abbrev tp {V : Finset (Pl E)} (p : V × Fin (n + 1)) : GLv (Fin (n + 1)) p.1.1 := UnitaryTraceFormula.tk p.1.1 (n + 1) (p.2 + 1)
theorem ρw_inv (w : Pl E) (g : GLv (Fin (n + 1)) w) (u : (L2A d).E) :
    ρw d w g⁻¹ u = (L2f d).ρ ((e0 E (n + 1)).symm (UnitaryTraceFormula.inc w g))⁻¹ u := by
  rw [ρw_ap, show UnitaryTraceFormula.inc w g⁻¹ = (UnitaryTraceFormula.inc w g)⁻¹ from map_inv (HeckeCommutation.localInclusionHom w) g, map_inv]
theorem inner_ρw (w : Pl E) (g : GLv (Fin (n + 1)) w) (u v : (L2A d).E) :
    ⟪ρw d w g⁻¹ u, v⟫_ℂ = ⟪u, ρw d w g v⟫_ℂ := by
  have h1 := ρw_inv d w g u
  have h2 := ρw_ap d w g v
  have h3 := S.CompactIdempotent.rho_inner (L2f d) ((e0 E (n + 1)).symm (UnitaryTraceFormula.inc w g)) u v
  exact (congrArg (fun z => ⟪z, v⟫_ℂ) h1).trans (h3.symm.trans (congrArg (fun z => ⟪u, z⟫_ℂ) h2.symm))
theorem hP_X_eq_sum_translate (p : V × Fin (n + 1)) (ψ : SimpleTraceFormula.GF E (n + 1) → ℂ) :
    hP V (MvPolynomial.X p) ψ = fun x => ∑ i : (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset,
      (1 : ℂ) * ψ (x * UnitaryTraceFormula.inc p.1.1 i.1.out) := by
  rw [hP_X]
  funext x
  rw [HeckeMultiplicativity₂.hT_sum]
  simp only [one_mul]
  exact (Finset.sum_coe_sort _ fun c : GLv (Fin (n + 1)) p.1.1 ⧸ SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin (n + 1)) => ψ (x * UnitaryTraceFormula.inc p.1.1 c.out)).symm
theorem sum_e1 (p : V × Fin (n + 1)) (u : (L2A d).E) :
    (∑ i : (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset, (1 : ℂ) •
      (L2f d).ρ ((e0 E (n + 1)).symm (UnitaryTraceFormula.inc p.1.1 i.1.out))⁻¹ u) =
      ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset, ρw d p.1.1 c.out⁻¹ u := by
  rw [← Finset.sum_coe_sort (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset
    fun c : GLv (Fin (n + 1)) p.1.1 ⧸ SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin (n + 1)) => ρw d p.1.1 c.out⁻¹ u]
  exact Finset.sum_congr rfl fun i _ => (one_smul _ _).trans (ρw_inv d _ _ _).symm
theorem T_form (hJ : IsLevel J) (p : V × Fin (n + 1)) (u : (L2A d).E) :
    HeckeOperatorOnL2 d J V p u = SimpleTraceFormula.Op (L2f d) d.μf (S.CompactIdempotent.eK d.μf (K1 J))
      (∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset, ρw d p.1.1 c.out⁻¹ u) := by
  have := d.hf
  have key := op_hP (J := J) d (MvPolynomial.X p) (ι := (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset)
    (fun _ => (1 : ℂ)) (fun i => UnitaryTraceFormula.inc p.1.1 i.1.out) (hP_X_eq_sum_translate p)
    (ψ := eps J) (by rw [hkF_eps_eq_compactIdempotent]; exact S.CompactIdempotent.integrable_compactIdempotent d.μf (K1_open J hJ) (K1_compact J hJ)) u
  rw [sum_e1, hkF_eps_eq_compactIdempotent] at key
  exact (congrArg (fun φ => SimpleTraceFormula.Op (L2f d) d.μf φ u) (hkP_eq_hkF d J V _)).trans key
section hil
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
theorem star_in (T : X →L[ℂ] X) (u v : X) : ⟪u, star T v⟫_ℂ = ⟪T u, v⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
theorem in_swap {a b v : X} (h : ⟪v, a⟫_ℂ = ⟪v, b⟫_ℂ) : ⟪a, v⟫_ℂ = ⟪b, v⟫_ℂ := by
  rw [← inner_conj_symm, h, inner_conj_symm]
theorem star_gen {ι : Type} (s : Finset ι) (T e : X →L[ℂ] X) (A B : ι → X → X) (v : X)
    (hv : ∀ x, ⟪v, e x⟫_ℂ = ⟪v, x⟫_ℂ) (hT : ∀ u, T u = e (∑ c ∈ s, A c u))
    (hAB : ∀ c u, ⟪A c u, v⟫_ℂ = ⟪u, B c v⟫_ℂ) : star T v = ∑ c ∈ s, B c v := by
  refine ext_inner_left ℂ fun u => ?_
  rw [star_in, hT, in_swap (hv _), sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun c _ => hAB c u
theorem eq_of_pair {a b : X} {A B f : ℂ} (hB : B ≠ 0) (h1 : ⟪a - (A / B) • b, a⟫_ℂ = A * f)
    (h2 : ⟪a - (A / B) • b, b⟫_ℂ = B * f) : a = (A / B) • b := by
  have h : ⟪a - (A / B) • b, a - (A / B) • b⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, h1, h2]
    field_simp
    ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h)
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} (ρ : Γ →* Module.End ℂ X)
  (hρ : ∀ g u v, ⟪ρ g⁻¹ u, v⟫_ℂ = ⟪u, ρ g v⟫_ℂ)
include hρ
theorem f_bi {u v : X} (hu : u ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ) (hv : v ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ) {a b : Γ} (ha : a ∈ K) (hb : b ∈ K) (g : Γ) :
    ⟪u, ρ (a * g * b) v⟫_ℂ = ⟪u, ρ g v⟫_ℂ := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hv b hb, ← hρ,
    UnitarySimilitudeShimura.Hk.mem_subgroupFixedVectors₂.1 hu _ (K.inv_mem ha)]
omit hρ
theorem sum_bi' (f : Γ → ℂ) (hf : ∀ a ∈ K, ∀ b ∈ K, ∀ g, f (a * g * b) = f g) {g0 : Γ} (h : (UnitaryTraceComparison.dc K g0).Finite) :
    ∑ c ∈ h.toFinset, f c.out = h.toFinset.card • f g0 := by
  refine (Finset.sum_congr rfl fun c hc => ?_).trans (Finset.sum_const _)
  obtain ⟨u, hu, rfl⟩ := h.mem_toFinset.1 hc
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (u * g0)
  rw [e]
  exact hf u hu k k.2 g0
include hρ
theorem pair_g {u v : X} (hu : u ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ) (hv : v ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ) {g0 : Γ} (h : (UnitaryTraceComparison.dc K g0).Finite) :
    ⟪u, ∑ c ∈ h.toFinset, ρ c.out v⟫_ℂ = h.toFinset.card • ⟪u, ρ g0 v⟫_ℂ := by
  rw [inner_sum]
  exact sum_bi' (fun g => ⟪u, ρ g v⟫_ℂ) (fun a ha b hb g => f_bi ρ hρ hu hv ha hb g) h
theorem pair_gi {u v : X} (hu : u ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ) (hv : v ∈ UnitarySimilitudeShimura.subgroupFixedVectors K ρ) {g0 : Γ} (h : (UnitaryTraceComparison.dc K g0⁻¹).Finite) :
    ⟪u, ∑ c ∈ h.toFinset, ρ c.out⁻¹ v⟫_ℂ = h.toFinset.card • ⟪u, ρ g0 v⟫_ℂ := by
  rw [inner_sum]
  have := sum_bi' (fun g => ⟪u, ρ g⁻¹ v⟫_ℂ) (fun a ha b hb g => by
    have e : (a * g * b)⁻¹ = b⁻¹ * g⁻¹ * a⁻¹ := by simp [mul_inv_rev, mul_assoc]
    show ⟪u, ρ (a * g * b)⁻¹ v⟫_ℂ = _
    rw [e]
    exact f_bi ρ hρ hu hv (K.inv_mem hb) (K.inv_mem ha) _) h
  simpa only [inv_inv] using this
omit hρ
end hil
theorem fixed_sub_smul {G : Type} [Group G] [TopologicalSpace G] {π : UnitaryContinuousRep G} {K : Subgroup G} {a b : π.E} (c : ℂ)
    (ha : S.CompactIdempotent.IsFixedBySubgroup₃ π K a) (hb : S.CompactIdempotent.IsFixedBySubgroup₃ π K b) : S.CompactIdempotent.IsFixedBySubgroup₃ π K (a - c • b) := fun k hk => by
  rw [map_sub, map_smul, ha k hk, hb k hk]
theorem fixed_heckeOperator_apply (hJ : IsLevel J) (p : V × Fin (n + 1)) (u : (L2A d).E) :
    S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) (HeckeOperatorOnL2 d J V p u) := fun k hk => by
  have := d.hf
  have h := S.CompactIdempotent.op_inv (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ)
    (∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset, ρw d p.1.1 c.out⁻¹ u) k hk
  rw [← T_form d hJ p u] at h
  exact h
theorem inner_E (hJ : IsLevel J) {v : (L2A d).E} (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) (x : (L2A d).E) :
    ⟪v, SimpleTraceFormula.Op (L2f d) d.μf (S.CompactIdempotent.eK d.μf (K1 J)) x⟫_ℂ = ⟪v, x⟫_ℂ := by
  have := d.hf
  exact S.CompactIdempotent.inner_op (L2f d) d.μf (K1_open J hJ) (K1_compact J hJ) hv x
theorem star_T (hJ : IsLevel J) (p : V × Fin (n + 1)) {v : (L2A d).E} (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) :
    star (HeckeOperatorOnL2 d J V p) v = Sw d p.1.1 (tp p)⁻¹ v :=
  (star_gen (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset (HeckeOperatorOnL2 d J V p) (SimpleTraceFormula.Op (L2f d) d.μf (S.CompactIdempotent.eK d.μf (K1 J)))
    (fun c u => ρw d p.1.1 c.out⁻¹ u) (fun c z => ρw d p.1.1 c.out z) v (inner_E d hJ hv) (T_form d hJ p)
    (fun c u => inner_ρw d _ _ _ _)).trans (Sw_apply_eq_sum d _ _ v).symm
theorem pair_S {w : Pl E} {u v : (L2A d).E} (hu : u ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (ρw d w))
    (hv : v ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (ρw d w)) (g : GLv (Fin (n + 1)) w) :
    ⟪u, Sw d w g v⟫_ℂ = (HeckeCommutation.finite_doubleCoset_integralGL w g).toFinset.card • ⟪u, ρw d w g v⟫_ℂ :=
  (congrArg (fun z => ⟪u, z⟫_ℂ) (Sw_apply_eq_sum d w g v)).trans (pair_g (ρw d w) (inner_ρw d w) hu hv (HeckeCommutation.finite_doubleCoset_integralGL w g))
theorem pair_T (hJ : IsLevel J) (p : V × Fin (n + 1)) {u v : (L2A d).E} (hu' : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) u)
    (hu : u ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin (n + 1))) (ρw d p.1.1))
    (hv : v ∈ UnitarySimilitudeShimura.subgroupFixedVectors (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin (n + 1))) (ρw d p.1.1)) :
    ⟪u, HeckeOperatorOnL2 d J V p v⟫_ℂ = (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset.card • ⟪u, ρw d p.1.1 (tp p) v⟫_ℂ := by
  have h := pair_gi (ρw d p.1.1) (inner_ρw d p.1.1) hu hv (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹)
  have h2 : ⟪u, HeckeOperatorOnL2 d J V p v⟫_ℂ = ⟪u, ∑ c ∈ (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset, ρw d p.1.1 c.out⁻¹ v⟫_ℂ :=
    (congrArg (fun z => ⟪u, z⟫_ℂ) (T_form d hJ p v)).trans (inner_E d hJ hu' _)
  exact h2.trans h
end CompactIdempotent
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.CompactIdempotent
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n)
  {J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)} {V : Finset (Pl E)}
theorem star_comm {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {Q T : X →L[ℂ] X}
    (hQ : IsSelfAdjoint Q) (h : ∀ v, Q (T v) = T (Q v)) (v : X) : Q (star T v) = star T (Q v) := by
  have hc : Q * T = T * Q := ContinuousLinearMap.ext h
  have hs := congrArg star hc
  rw [star_mul, star_mul, hQ.star_eq] at hs
  exact (DFunLike.congr_fun hs v).symm
def cf (p : V × Fin (n + 1)) : ℂ :=
  ((HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)⁻¹).toFinset.card : ℂ) / ((HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)).toFinset.card : ℂ)
theorem T_eq (hJ : IsLevel J) (p : V × Fin (n + 1)) (hw : J p.1.1 = SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin (n + 1))) {v : (L2A d).E}
    (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) : HeckeOperatorOnL2 d J V p v = cf p • Sw d p.1.1 (tp p) v := by
  have hB : ((HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)).toFinset.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨((tp p : GLv (Fin (n + 1)) p.1.1) : GLv (Fin (n + 1)) p.1.1 ⧸ SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin (n + 1))),
      (HeckeCommutation.finite_doubleCoset_integralGL p.1.1 (tp p)).mem_toFinset.2 ⟨1, one_mem _, by rw [one_mul]⟩⟩).ne'
  have hx : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) (HeckeOperatorOnL2 d J V p v - cf p • Sw d p.1.1 (tp p) v) :=
    fixed_sub_smul (π := L2f d) (cf p) (fixed_heckeOperator_apply d hJ p v) (fixed_localDoubleCosetOperator d J hw _ hv)
  have hxw := mem_fixK_of_fixed d J hw hx
  have hvw := mem_fixK_of_fixed d J hw hv
  exact eq_of_pair hB ((pair_T d hJ p hx hxw hvw).trans (nsmul_eq_mul _ _))
    ((pair_S d hxw hvw _).trans (nsmul_eq_mul _ _))
theorem normal (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (p q : V × Fin (n + 1)) {v : (L2A d).E}
    (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) :
    HeckeOperatorOnL2 d J V p (star (HeckeOperatorOnL2 d J V q) v) = star (HeckeOperatorOnL2 d J V q) (HeckeOperatorOnL2 d J V p v) := by
  have hp := hV _ p.1.2
  have hq := hV _ q.1.2
  have hS := fixed_localDoubleCosetOperator d J hq (tp q)⁻¹ hv
  have hS2 := fixed_localDoubleCosetOperator d J hp (tp p) hv
  have l1 : HeckeOperatorOnL2 d J V p (star (HeckeOperatorOnL2 d J V q) v) = cf p • Sw d p.1.1 (tp p) (Sw d q.1.1 (tp q)⁻¹ v) :=
    (congrArg (HeckeOperatorOnL2 d J V p) (star_T d hJ q hv)).trans (T_eq d hJ p hp hS)
  have l2 : star (HeckeOperatorOnL2 d J V q) (HeckeOperatorOnL2 d J V p v) = cf p • Sw d q.1.1 (tp q)⁻¹ (Sw d p.1.1 (tp p) v) :=
    (congrArg (fun z => star (HeckeOperatorOnL2 d J V q) z) (T_eq d hJ p hp hv)).trans
      ((map_smul (star (HeckeOperatorOnL2 d J V q)) _ _).trans (congrArg (cf p • ·) (star_T d hJ q hS2)))
  exact l1.trans ((congrArg (cf p • ·) (S_comm d J hp hq _ _ hv)).trans l2.symm)
theorem Fx_of_WJ {v : (L2A d).E} (hv : IsLevelInvariantL2 d J v) : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v := fun k hk => by
  have := hv (e0 E (n + 1) k) ((mem_K1 J).1 hk)
  simpa using this
theorem WJ_of_Fx {v : (L2A d).E} (hv : S.CompactIdempotent.IsFixedBySubgroup₃ (L2f d) (K1 J) v) : IsLevelInvariantL2 d J v := fun j hj =>
  hv _ ((mem_K1 J).2 fun w => by rw [ContinuousMulEquiv.apply_symm_apply]; exact hj w)
theorem Qc_T (p : V × Fin (n + 1)) (v : (L2A d).E) : CuspidalProjection d (HeckeOperatorOnL2 d J V p v) = HeckeOperatorOnL2 d J V p (CuspidalProjection d v) :=
  CochainOperators.integratedOperator_comm_of_commute (L2f d) d.μf (CuspidalProjection d) _ v fun y => Qc_comm d _ _
theorem Qc_sa : IsSelfAdjoint (CuspidalProjection d) := isSelfAdjoint_starProjection _
theorem star_globalCochainHeckeOperator_apply {l : AlgebraicWeight₂ (A0 E n)} (r : V × Fin (n + 1)) (x : GlobalCochainSpace d (dl l)) (i) :
    (star (Th d l J V r) x) i = star (HeckeOperatorOnL2 d J V r) (x i) :=
  congrArg (fun A : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l) => (A x) i) (star_opFin_eq_cwL d (δ := dl l) (hkP d J V (MvPolynomial.X r)))
theorem T_mem (hJ : IsLevel J) {l : AlgebraicWeight₂ (A0 E n)} (r : V × Fin (n + 1)) {x : GlobalCochainSpace d (dl l)} (hx : x ∈ NoncuspidalInvariantCochains d l J) :
    Th d l J V r x ∈ NoncuspidalInvariantCochains d l J :=
  cwL_mem_noncuspidalInvariantCochains d (T := HeckeOperatorOnL2 d J V r) (fun i g v => op_commute_jP d _ i g v) (Qc_T d r) (fun v _ => WJ_of_Fx d (fixed_heckeOperator_apply d hJ r v)) hx
theorem star_heckeOperator_mem_noncuspidalInvariant (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) {l : AlgebraicWeight₂ (A0 E n)} (r : V × Fin (n + 1))
    {x : GlobalCochainSpace d (dl l)} (hx : x ∈ NoncuspidalInvariantCochains d l J) : star (Th d l J V r) x ∈ NoncuspidalInvariantCochains d l J := by
  have h := cwL_mem_noncuspidalInvariantCochains d (T := star (HeckeOperatorOnL2 d J V r)) (fun i g v => star_op_commute_jP d _ i g v)
    (fun v => star_comm (Qc_sa d) (Qc_T d r) v)
    (fun v hv => WJ_of_Fx d ((star_T d hJ r (Fx_of_WJ d hv)).symm ▸ fixed_localDoubleCosetOperator d J (hV _ r.1.2) _ (Fx_of_WJ d hv))) hx
  have e : star (Th d l J V r) = cwL (IxC E n (dl l)) (star (HeckeOperatorOnL2 d J V r)) := star_opFin_eq_cwL d _
  rw [e]
  exact h
theorem T_comm (hJ : IsLevel J) (hV : ∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) (p q : V × Fin (n + 1)) (v : (L2A d).E) :
    HeckeOperatorOnL2 d J V p (HeckeOperatorOnL2 d J V q v) = HeckeOperatorOnL2 d J V q (HeckeOperatorOnL2 d J V p v) :=
  (op_mul d hJ hV (MvPolynomial.X q) (MvPolynomial.X p) v).symm.trans
    ((congrArg (fun P => SimpleTraceFormula.Op (L2f d) d.μf (hkP d J V P) v) (mul_comm _ _)).trans
      (op_mul d hJ hV (MvPolynomial.X p) (MvPolynomial.X q) v))
end S.CompactIdempotent
namespace S
theorem heckeN : HeckeN := by
  intro E _ _ n d l hU J hJ V hS hV p q x hx
  refine ⟨CompactIdempotent.T_mem d hJ p hx, CompactIdempotent.star_heckeOperator_mem_noncuspidalInvariant d hJ hV p hx, PiLp.ext fun i => ?_, PiLp.ext fun i => ?_⟩
  · exact CompactIdempotent.T_comm d hJ hV p q (x i)
  · exact (congrArg (CompactIdempotent.HeckeOperatorOnL2 d J V p) (CompactIdempotent.star_globalCochainHeckeOperator_apply d q x i)).trans ((CompactIdempotent.normal d hJ hV p q (CompactIdempotent.fixed_of_mem_noncuspidalInvariantCochains d hx i)).trans
      (CompactIdempotent.star_globalCochainHeckeOperator_apply d q (Th d l J V p x) i).symm)
end S
end TwistedTraceFormula
end
end
