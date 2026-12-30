import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.HomomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Splitting

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem cupExtensionSnd_conj (L L' : locallyConstantHomsZMod p F) (x y : cupExtension p L L')
    (h1 : (L : F → ZMod p) (cupExtensionFst L L' y) = 0) (h2 : (L' : F → ZMod p) (cupExtensionFst L L' y) = 0) :
    cupExtensionSnd L L' (x⁻¹ * y * x) = cupExtensionSnd L L' y := by
  simp only [cupExtensionSnd_mul, cupExtensionSnd_inv, cupExtensionFst_mul, cupExtensionFst_inv, contHomZMod_map_mul, contHomZMod_map_inv, h1, h2]
  ring
end

theorem vertexVanishingHomsIsotropic_holds : vertexVanishingHomsIsotropic p := by
  intro F _ _ _ _ _ _ g a b hS k c V _ _ _ _ _ o t hT hV l hl l' hl'
  let L : locallyConstantHomsZMod p F := ⟨l, hl.1⟩
  let L' : locallyConstantHomsZMod p F := ⟨l', hl'.1⟩
  have het : ∀ (g : F) e, t (g • e) = g • t e := hT.2.2.2.1
  let r : MulAction.orbitRel.Quotient F V → V := fun ω => ω.out
  have hcov : ∀ w, ∃ ω, ∃ x : F, x • r ω = w := by
    intro w
    obtain ⟨x, hx⟩ := exists_smul_eq_orbitClass_out F w
    exact ⟨vertexOrbitClass F w, x⁻¹, by
      show x⁻¹ • Quotient.out (vertexOrbitClass F w) = w
      rw [← hx, inv_smul_smul]⟩
  have huniq : ∀ ω ω' (x : F), x • r ω = r ω' → ω = ω' := by
    intro ω ω' x hx
    have e1 : vertexOrbitClass F (r ω) = ω := Quotient.out_eq ω
    have e2 : vertexOrbitClass F (r ω') = ω' := Quotient.out_eq ω'
    rw [← e1, ← e2, ← hx, orbitClass_smul]
  have hl0 : ∀ (w : V) (y : F), y • w = w → l y = 0 := hl.2
  have hl0' : ∀ (w : V) (y : F), y • w = w → l' y = 0 := hl'.2
  let h : MulAction.orbitRel.Quotient F V → cupExtension p L L' → ZMod p := fun _ e => cupExtensionSnd L L' e
  have hh : ∀ ω, isLocallyConstantHomZMod p ((MulAction.stabilizer F (r ω)).comap (cupExtensionProj L L')) (h ω) := by
    intro ω
    refine ⟨(IsLocallyConstant.iff_continuous _).mpr ((continuous_cupExtensionSnd L L').comp continuous_subtype_val),
      fun x hx y hy => ?_⟩
    have hx' : cupExtensionFst L L' x • r ω = r ω := hx
    show cupExtensionSnd L L' (x * y) = cupExtensionSnd L L' x + cupExtensionSnd L L' y
    rw [cupExtensionSnd_mul]
    show _ + l (cupExtensionFst L L' x) * _ = _
    rw [hl0 _ _ hx', zero_mul, add_zero]
  have hfix : ∀ (i : Fin k) (y : cupExtension p L L'), y ∈ (Cyc (c i)).comap (cupExtensionProj L L') →
      cupExtensionFst L L' y • t (baseEdge c i) = t (baseEdge c i) := by
    intro i y hy
    rw [← het]
    exact congrArg t (smul_baseEdge_of_mem_cyc c i (cupExtensionFst L L' y) hy)
  obtain ⟨χ, -, hχadd, hχ⟩ := vertexPreimageHomsExtend_holds p F (cupExtension p L L') (cupExtensionProj L L') (continuous_cupExtensionProj L L')
    (cupExtensionProj_surjective L L') k c V o t hT _ r hcov huniq h hh (fun i ω ω' x x' _ _ y hy => by
      show cupExtensionSnd L L' (x⁻¹ * y * x) = cupExtensionSnd L L' (x'⁻¹ * y * x')
      rw [cupExtensionSnd_conj p L L' x y (hl0 _ _ (hfix i y hy)) (hl0' _ _ (hfix i y hy)),
        cupExtensionSnd_conj p L L' x' y (hl0 _ _ (hfix i y hy)) (hl0' _ _ (hfix i y hy))])
  obtain ⟨v⟩ := hV
  have hc1 : ∀ s, χ (cupExtensionMk L L' 1 s) = s := fun s =>
    hχ (vertexOrbitClass F v) _ (Subgroup.mem_comap.mpr (MulAction.mem_stabilizer_iff.mpr (one_smul F _)))
  exact centralRetractionKillsForm_holds p F g a b hS L L' χ hχadd hc1

def stdSymplecticFormZMod (g : ℕ) : ((Fin g → ZMod p) × (Fin g → ZMod p)) →ₗ[ZMod p]
    Module.Dual (ZMod p) ((Fin g → ZMod p) × (Fin g → ZMod p)) :=
  LinearMap.mk₂ (ZMod p) (fun x y => ∑ j, (x.1 j * y.2 j - x.2 j * y.1 j))
    (fun x x' y => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]; congr 1; ext j; ring)
    (fun s x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]; congr 1; ext j; ring)
    (fun x y y' => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      rw [← Finset.sum_add_distrib]; congr 1; ext j; ring)
    (fun s x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]; congr 1; ext j; ring)

theorem stdSymplecticFormZMod_apply (g : ℕ) (x y : (Fin g → ZMod p) × (Fin g → ZMod p)) :
    stdSymplecticFormZMod p g x y = ∑ j, (x.1 j * y.2 j - x.2 j * y.1 j) := rfl

theorem stdSymplecticFormZMod_injective (g : ℕ) : Function.Injective (stdSymplecticFormZMod p g) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h1 : ∀ j, x.1 j = 0 := by
    intro j
    have e := congrArg (fun φ => φ ((0 : Fin g → ZMod p), Pi.single j (1 : ZMod p))) hx
    simp only [stdSymplecticFormZMod_apply, LinearMap.zero_apply, Pi.zero_apply, mul_zero, sub_zero] at e
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at e
    simpa using e
  have h2 : ∀ j, x.2 j = 0 := by
    intro j
    have e := congrArg (fun φ => φ (Pi.single j (1 : ZMod p), (0 : Fin g → ZMod p))) hx
    simp only [stdSymplecticFormZMod_apply, LinearMap.zero_apply, Pi.zero_apply, mul_zero, zero_sub] at e
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)] at e
    simpa using e
  exact Prod.ext (funext h1) (funext h2)

theorem isotropic_le (g : ℕ) (W : Submodule (ZMod p) ((Fin g → ZMod p) × (Fin g → ZMod p)))
    (hW : ∀ x ∈ W, ∀ y ∈ W, stdSymplecticFormZMod p g x y = 0) : Module.finrank (ZMod p) W ≤ g := by
  have hmap : W.map (stdSymplecticFormZMod p g) ≤ W.dualAnnihilator := by
    rintro φ ⟨x, hx, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    exact fun y hy => hW x hx y hy
  have e1 : Module.finrank (ZMod p) (W.map (stdSymplecticFormZMod p g)) = Module.finrank (ZMod p) W :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (stdSymplecticFormZMod_injective p g) W)).symm
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have e3 := Submodule.finrank_mono hmap
  have e4 : Module.finrank (ZMod p) ((Fin g → ZMod p) × (Fin g → ZMod p)) = 2 * g := by
    simp [Module.finrank_prod, two_mul]
  omega

theorem vertexVanishingHomsDimLeGenus_holds : vertexVanishingHomsDimLeGenus p := by
  intro F _ _ _ _ _ _ g a b hS k c V _ _ _ _ _ o t hT hV
  let ι : homsVanishingOnStabilizers p F V →ₗ[ZMod p] (Fin g → ZMod p) × (Fin g → ZMod p) :=
    { toFun := fun χ => (fun j => (χ : F → ZMod p) (a j), fun j => (χ : F → ZMod p) (b j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro χ hχ
    have h1 : ∀ j, (χ : F → ZMod p) (a j) = 0 := fun j => congrFun (congrArg Prod.fst hχ) j
    have h2 : ∀ j, (χ : F → ZMod p) (b j) = 0 := fun j => congrFun (congrArg Prod.snd hχ) j
    ext x
    exact surfaceHom_eq_zero_of_generators p F g a b hS χ χ.2.1 h1 h2 x
  have e := LinearMap.finrank_range_of_inj hinj
  rw [← e]
  refine isotropic_le p g _ ?_
  rintro _ ⟨χ, rfl⟩ _ ⟨χ', rfl⟩
  exact vertexVanishingHomsIsotropic_holds p F g a b hS k c V o t hT hV χ χ.2 χ' χ'.2
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
