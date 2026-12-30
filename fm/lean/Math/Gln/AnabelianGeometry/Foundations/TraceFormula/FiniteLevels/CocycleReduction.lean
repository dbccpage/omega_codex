import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.Statements
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import Gln.AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.DualCocycles

noncomputable section

namespace PadicSections
namespace G
namespace CocycleReductionModPower

open PadicSections.B PadicSections.G.CurveTraceFormula PadicSections.G.TraceFormulaParts PadicSections.G.FiniteLevelTraceDefs PadicSections.G.TraceFormulaFiniteLevelParts TensorProduct

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {O : Type} [CommRing O] {R : Type} [AddCommGroup R] [Module O R]

theorem dualBaseChangeRep_tmul (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (c : ℕ) (g : towerGaloisGroup₂ k L A l S)
    (a : O ⧸ Ideal.span {(l : O) ^ c}) (m : Module.Dual O R) :
    dualBaseChangeRep ρ c g (a ⊗ₜ[O] m) = a ⊗ₜ[O] dualRep ρ g m := by
  show (dualRep ρ g).baseChange _ (a ⊗ₜ[O] m) = _
  rw [LinearMap.baseChange_tmul]

theorem red_mem (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (c : ℕ) (z : Z1 ρ) :
    (fun g => (1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] z.1 g) ∈ ContinuousOneCocycles (dualBaseChangeRep ρ c) := by
  obtain ⟨hc, hcont⟩ := z.2
  refine ⟨fun g h => ?_, ?_⟩
  · show (1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] z.1 (g * h) =
      (1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] z.1 g +
        dualBaseChangeRep ρ c g ((1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] z.1 h)
    rw [hc g h, TensorProduct.tmul_add, dualBaseChangeRep_tmul]
  · obtain ⟨U, hUo, hU⟩ := hcont c
    refine ⟨U, hUo, fun u hu => ?_⟩
    obtain ⟨y, hy⟩ := (AdicTorsionModuleReduction.memSpan _ _).mp (hU u hu)
    show (1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] z.1 u = 0
    rw [hy]
    exact AdicTorsionModuleReduction.one_tmul_pow _ _ _

def red (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (c : ℕ) : Z1 ρ →ₗ[O] ContinuousOneCocycles (dualBaseChangeRep ρ c) where
  toFun z := ⟨_, red_mem ρ c z⟩
  map_add' a b := by
    apply Subtype.ext
    funext g
    simp [TensorProduct.tmul_add]
  map_smul' r a := by
    apply Subtype.ext
    funext g
    simp [TensorProduct.tmul_smul]

theorem red_apply (ρ : Representation O (towerGaloisGroup₂ k L A l S) R) (c : ℕ) (z : Z1 ρ)
    (g : towerGaloisGroup₂ k L A l S) :
    (red ρ c z).1 g = (1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] z.1 g := rfl

end


section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  [hl : Fact l.Prime] {S : Set (HPlace k L)} {O : Type} [CommRing O] [Algebra ℤ_[l] O]
  [Module.Finite ℤ_[l] O] {R : Type} [AddCommGroup R] [Module O R] [Module.Free O R]
  [Module.Finite O R]

theorem red_inj (hProL : PadicSections.G.CgProL l (towerGaloisGroup₂ k L A l S)) {d : ℕ} {x : Fin d → towerGaloisGroup₂ k L A l S}
    (hx : PadicSections.G.CgFreeOn l x) (ρ : Representation O (towerGaloisGroup₂ k L A l S) R)
    (hU : ∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O R)) (c : ℕ) :
    Function.Injective (LinearMap.liftBaseChange (O ⧸ Ideal.span {(l : O) ^ c}) (red ρ c)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  obtain ⟨z, rfl⟩ := AdicTorsionModuleReduction.one_tmul_surj _ t
  rw [LinearMap.liftBaseChange_tmul, one_smul] at ht
  have hz0 : ∀ g, z.1 g ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Module.Dual O R)) := by
    intro g
    apply AdicTorsionModuleReduction.mem_of_one_tmul
    have := congrFun (congrArg Subtype.val ht) g
    rw [red_apply] at this
    exact this
  choose w hw using fun i => (AdicTorsionModuleReduction.memSpan _ _).mp (hz0 (x i))
  obtain ⟨zz, hzz, hzx⟩ := DualCocycleUniqueness.lift hProL hx ρ hU w
  have hdiff : (z - ((l : O) ^ c) • (⟨zz, hzz⟩ : Z1 ρ)).1 = 0 := by
    apply DualCocycleUniqueness.cocycle_eq_zero_of_generators₂ hx.1 ρ _ (z - ((l : O) ^ c) • (⟨zz, hzz⟩ : Z1 ρ)).2
    intro i
    simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, hzx i, hw i,
      sub_self]
  have hzeq : z = ((l : O) ^ c) • (⟨zz, hzz⟩ : Z1 ρ) := by
    rw [← sub_eq_zero]
    exact Subtype.ext hdiff
  rw [hzeq]
  exact AdicTorsionModuleReduction.one_tmul_pow _ _ _

theorem red_surj (hProL : PadicSections.G.CgProL l (towerGaloisGroup₂ k L A l S)) {d : ℕ} {x : Fin d → towerGaloisGroup₂ k L A l S}
    (hx : PadicSections.G.CgFreeOn l x) (ρ : Representation O (towerGaloisGroup₂ k L A l S) R)
    (hU : ∀ c : ℕ, ∃ U : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (U : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ U, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O R)) (c : ℕ) :
    Function.Surjective (LinearMap.liftBaseChange (O ⧸ Ideal.span {(l : O) ^ c}) (red ρ c)) := by
  intro y
  obtain ⟨hyc, V, hVo, hVz⟩ := y.2
  choose v hv using fun i => AdicTorsionModuleReduction.one_tmul_surj (Ideal.span {(l : O) ^ c}) (y.1 (x i))
  obtain ⟨zz, hzz, hzx⟩ := DualCocycleUniqueness.lift hProL hx ρ hU v
  refine ⟨(1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] (⟨zz, hzz⟩ : Z1 ρ), ?_⟩
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  obtain ⟨hc', V', hV'o, hV'z⟩ := (red ρ c ⟨zz, hzz⟩).2
  apply Subtype.ext
  exact CocyclesIntoPrimaryModule.uniq (dualBaseChangeRep ρ c) x hx.1 _ _ hc' hyc (V ⊓ V') (hVo.inter hV'o)
    (fun u hu => by rw [hVz u hu.1, hV'z u hu.2])
    (fun i => by
      rw [red_apply, hv i]
      show (1 : O ⧸ Ideal.span {(l : O) ^ c}) ⊗ₜ[O] zz (x i) = _
      rw [hzx i])

end

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cocycleTraceModPower_holds : PadicSections.G.TraceFormulaFiniteLevelParts.CocycleTraceModPower := by
  intro k L A _ _ _ _ _ l _ S O _ _ _ _ _ R _ _ _ _ Q ph ρ Φ hH hPicZeroTorsionFree hFin T hT α hα c hc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hH
  obtain ⟨hProL, d, x, hx⟩ := galoisGroupFreeProL_holds k L A l S h1 h2 h3 h4 h5 h6 h7 h8
  have := hPicZeroTorsionFree
  have := hFin
  set f := LinearMap.liftBaseChange (O ⧸ Ideal.span {(l : O) ^ c}) (red ρ c) with hfdef
  set Tb := T.baseChange (O ⧸ Ideal.span {(l : O) ^ c}) with hTb
  have hsurj := red_surj hProL hx ρ h10 c
  have key : ∀ t g, (f (Tb t)).1 (α g) =
      ((Φ.symm : R →ₗ[O] R).dualMap.baseChange (O ⧸ Ideal.span {(l : O) ^ c})) ((f t).1 g) := by
    intro t g
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, Submodule.coe_zero, Pi.zero_apply, Pi.zero_apply, map_zero]
    | tmul a w =>
      rw [hTb, LinearMap.baseChange_tmul, hfdef, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply,
        Pi.smul_apply, map_smul, red_apply, red_apply, hT w g (α g) (hα g),
        LinearMap.baseChange_tmul]
    | add a b ha hb =>
      simp only [map_add, Submodule.coe_add, Pi.add_apply, ha, hb]
  let e := LinearEquiv.ofBijective f ⟨red_inj hProL hx ρ h10 c, hsurj⟩
  refine ⟨e.conj Tb, ?_, ?_⟩
  · intro z g
    obtain ⟨t, rfl⟩ := hsurj z
    have h1 : (e.conj Tb) (f t) = f (Tb t) := by
      rw [LinearEquiv.conj_apply_apply]
      show e (Tb (e.symm (e t))) = f (Tb t)
      rw [LinearEquiv.symm_apply_apply]
      rfl
    rw [h1]
    exact key t g
  · rw [LinearMap.trace_conj', hTb, LinearMap.trace_baseChange, Ideal.Quotient.algebraMap_eq]

end CocycleReductionModPower
end G
end PadicSections
