import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertModularForms.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.UnramifiedCMExtension
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SpectralIdentityClassForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SphericalComponents
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.Classes
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
section
open Matrix
noncomputable section
namespace HilbertGaloisRepresentation
namespace ContragredientRepresentation
variable {K : Type} [Field K] {n : ℕ}

def invTranspose₂ (a : GL (Fin n) K) : GL (Fin n) K :=
  ⟨(a⁻¹).valᵀ, a.valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩

theorem invTranspose_val₃ (a : GL (Fin n) K) : (invTranspose₂ a).val = (a⁻¹).valᵀ := rfl

theorem invTranspose_inv_val (a : GL (Fin n) K) : (invTranspose₂ a)⁻¹.val = a.valᵀ := rfl

def contragredientGL₂ {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin n) K) : Γ →* GL (Fin n) K where
  toFun g := invTranspose₂ (ρ g)
  map_one' := by ext1; simp [invTranspose_val₃]
  map_mul' a b := by ext1; simp [invTranspose_val₃, _root_.mul_inv_rev, transpose_mul]

theorem contragredientGL_val₂ {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin n) K) (g : Γ) :
    (contragredientGL₂ ρ g).val = (ρ g⁻¹).valᵀ := by
  simp [contragredientGL₂, invTranspose_val₃]

theorem charpoly_contragredientGL {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin n) K) (g : Γ) :
    (contragredientGL₂ ρ g).val.charpoly = (ρ g⁻¹).val.charpoly := by
  rw [contragredientGL_val₂, charpoly_transpose]

theorem continuous_contragredientGL {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace K]
    (ρ : Γ →* GL (Fin n) K) (h : Continuous fun g => (ρ g).val) : Continuous (contragredientGL₂ ρ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ contragredientGL₂ ρ) = (fun g => ((ρ g).val)ᵀ) ∘ fun g => g⁻¹ := by
      funext g; simp [contragredientGL_val₂]
    rw [this]
    exact (h.matrix_transpose).comp continuous_inv
  · show Continuous fun g => (invTranspose₂ (ρ g))⁻¹.val
    simp only [invTranspose_inv_val]
    exact h.matrix_transpose

abbrev B0 (K : Type) [Field K] (n : ℕ) : LinearMap.BilinForm K (Fin n → K) := Matrix.toBilin' 1

theorem B0_apply (x y : Fin n → K) : B0 K n x y = x ⬝ᵥ y := by
  simp [B0, Matrix.toBilin'_apply']

theorem standardBilinForm_nondegenerate : (B0 K n).Nondegenerate :=
  Matrix.Nondegenerate.toBilin' (Matrix.nondegenerate_of_det_ne_zero (by simp))

theorem B0_refl : (B0 K n).IsRefl := by
  intro x y h; rw [B0_apply] at *; rwa [dotProduct_comm]

theorem oo (W : Submodule K (Fin n → K)) : (B0 K n).orthogonal ((B0 K n).orthogonal W) = W :=
  (B0 K n).orthogonal_orthogonal standardBilinForm_nondegenerate B0_refl W

def oI : Submodule K (Fin n → K) ≃o (Submodule K (Fin n → K))ᵒᵈ where
  toFun W := OrderDual.toDual ((B0 K n).orthogonal W)
  invFun W := (B0 K n).orthogonal (OrderDual.ofDual W)
  left_inv W := oo W
  right_inv W := by
    show OrderDual.toDual _ = W
    rw [oo]; rfl
  map_rel_iff' {W W'} := by
    show (B0 K n).orthogonal W' ≤ (B0 K n).orthogonal W ↔ W ≤ W'
    constructor
    · intro h
      have := (B0 K n).orthogonal_le h
      rwa [oo, oo] at this
    · exact fun h => (B0 K n).orthogonal_le h

theorem isCompl_orthogonal_B0 {W W' : Submodule K (Fin n → K)} (h : IsCompl W W') :
    IsCompl ((B0 K n).orthogonal W) ((B0 K n).orthogonal W') := by
  have := (oI (K := K) (n := n)).isCompl h
  exact isCompl_toDual_iff.1 this

theorem mem_orth {W : Submodule K (Fin n → K)} {y : Fin n → K} :
    y ∈ (B0 K n).orthogonal W ↔ ∀ x ∈ W, x ⬝ᵥ y = 0 := by
  simp [LinearMap.BilinForm.mem_orthogonal_iff, B0_apply]

theorem orth_stable (M N : Matrix (Fin n) (Fin n) K) (hMN : N = Mᵀ) {W : Submodule K (Fin n → K)}
    (hW : ∀ x ∈ W, N *ᵥ x ∈ W) : ∀ y ∈ (B0 K n).orthogonal W, M *ᵥ y ∈ (B0 K n).orthogonal W := by
  intro y hy
  rw [mem_orth] at *
  intro x hx
  rw [dotProduct_mulVec, ← mulVec_transpose, ← hMN]
  exact hy _ (hW x hx)

theorem isSemisimple_contragredientGL_of_compl {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin 2) K)
    (H : ∀ V : Submodule K (Fin 2 → K), (∀ g, ∀ v ∈ V, (ρ g).val *ᵥ v ∈ V) →
      ∃ V', (∀ g, ∀ v ∈ V', (ρ g).val *ᵥ v ∈ V') ∧ IsCompl V V') :
    (rep (contragredientGL₂ ρ)).IsSemisimpleRepresentation := ⟨fun a => by
  have hV : ∀ g, ∀ v ∈ (B0 K 2).orthogonal a.toSubmodule, (ρ g).val *ᵥ v ∈ (B0 K 2).orthogonal a.toSubmodule :=
    fun g => orth_stable _ (contragredientGL₂ ρ g⁻¹).val (by rw [contragredientGL_val₂, inv_inv]) fun x hx => a.apply_mem_toSubmodule g⁻¹ hx
  obtain ⟨W', hW', hc⟩ := H _ hV
  let b : Subrepresentation (rep (contragredientGL₂ ρ)) := ⟨(B0 K 2).orthogonal W', fun g v hv =>
    orth_stable (contragredientGL₂ ρ g).val (ρ g⁻¹).val (by rw [contragredientGL_val₂, transpose_transpose]) (hW' g⁻¹) v hv⟩
  have hc' := isCompl_orthogonal_B0 hc
  rw [oo] at hc'
  exact ⟨b, disjoint_iff.2 (Subrepresentation.toSubmodule_injective hc'.inf_eq_bot),
    codisjoint_iff.2 (Subrepresentation.toSubmodule_injective hc'.sup_eq_top)⟩⟩

end ContragredientRepresentation
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField Classical
open NumberField IsDedekindDomain Polynomial
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace HilbertGaloisRepresentation
def WeightTwoConstituentExists : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (φ : GT.G F → ℂ), GT.IsCusp φ →
  (∀ (w : InfinitePlace F) (hw : w.IsReal), IsSmoothWeightTwoAt φ w hw) → ∃ π : Cusp F (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)) (ϖ : (v.adicCompletion F)ˣ) (a s : ℂ), Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
      (∀ (k : GL (Fin 2) (v.adicCompletionIntegers F)) g,
        φ (g * GT.jFin v (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype k)) = φ g) →
      (∀ g, GT.heckeT v ϖ φ g = a * φ g) → (∀ g, φ (g * GT.jFin v (GT.diag ϖ ϖ)) = s * φ g) →
      ∃ α : Fin 2 → ℂ, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧
        a = ((√(Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) * (α 0 + α 1) ∧ s = α 0 * α 1
def BrT : Prop := ∀ (K : Type) [Field K] [NumberField K] (k : CharactersWithLocalConditions.Fld) [NumberField k] (σ : k ≃+* K) (π : Cusp K (Fin 2)),
  QuaternionJacquetLanglands.IsWeightTwo π → ∃ π' : Cusp k (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π' ∧ ∀ v α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α → AutomorphicRepresentationsGL.HeckeM (π'.loc (AutomorphicRepresentationsGL.plE σ v)) α
end HilbertGaloisRepresentation
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer (rt)
section
variable {H H' X : Type} [Group H] [Group H'] [AddCommGroup X] [Module ℂ X]
abbrev pb (m : H →* H') (ρ : Rp H') : Rp H := ⟨ρ.Y, ρ.π.comp m⟩
theorem subquotient_pullback (m : H →* H') (m' : H' →* H) (h1 : ∀ g, m (m' g) = g) (h2 : ∀ g, m' (m g) = g)
    {P : Submodule ℂ (H' → X)} {P' : Submodule ℂ (H → X)} (hP : ∀ f ∈ P, f ∘ m ∈ P') {ρ : Rp H'}
    (h : AutomorphicComparison.IsSubquotientRep P ρ) : AutomorphicComparison.IsSubquotientRep P' (pb m ρ) := by
  obtain ⟨A, hA, hR, T, hT, hg⟩ := h
  have e1 : ∀ f : H' → X, (f ∘ m) ∘ m' = f := fun f => funext fun x => by simp [h1]
  have e2 : ∀ (f : H' → X) g, rt g (f ∘ m) = rt (m g) f ∘ m := fun f g => funext fun x => by simp [rt]
  refine ⟨A.map (LinearMap.funLeft ℂ X m), ?_, ?_, T ∘ₗ LinearMap.funLeft ℂ X m', ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩; exact hP f (hA hf)
  · rintro g _ ⟨f, hf, rfl⟩; exact ⟨rt (m g) f, hR _ _ hf, (e2 f g).symm⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨f, hf, rfl⟩ : y ∈ A.map T := hT ▸ Submodule.mem_top
    exact ⟨f ∘ m, ⟨f, hf, rfl⟩, congrArg T (e1 f)⟩
  · rintro g _ ⟨f, hf, rfl⟩
    show T ((rt g (f ∘ m)) ∘ m') = ρ.π (m g) (T ((f ∘ m) ∘ m'))
    rw [e2, e1, e1, hg _ _ hf]
end
section
variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] {v : Pl F} {v' : Pl F'}
  (c : Fv F v ≃+* Fv F' v') (hc : Isometry c)
include hc
theorem norm_c (x : Fv F v) : ‖c x‖ = ‖x‖ := hc.norm_map_of_map_zero (map_zero _) x
theorem comp_map_mem_induced_borel {n : ℕ} (z : Fin (borel n).r → ℂ) {f} (hf : f ∈ AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv (GLv _ v')) z) :
    f ∘ GeneralLinearGroup.map c.toRingHom ∈ AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv (GLv _ v)) z := by
  obtain ⟨h1, h2⟩ := SymplecticTransfer.mem_span_Ind.1 hf
  let m : GLv (Fin n) v →* GLv (Fin n) v' := GeneralLinearGroup.map c.toRingHom
  let m' : GLv (Fin n) v' →* GLv (Fin n) v := GeneralLinearGroup.map c.symm.toRingHom
  have hm : ∀ x, m (m' x) = x := fun x => by ext a b; simp [m, m']
  have hd : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (g : GLv ι v),
      ‖(GeneralLinearGroup.map c.toRingHom g).val.det‖ = ‖g.val.det‖ := fun g => by
    rw [show (GeneralLinearGroup.map c.toRingHom g).val.det = c g.val.det from (RingHom.map_det c.toRingHom g.val).symm, norm_c c hc]
  refine SymplecticTransfer.mem_span_Ind.2 ⟨?_, fun l p g hl => ?_⟩
  · have e : {h | rt h (f ∘ m) = f ∘ m} = m ⁻¹' {h | rt h f = f} := Set.ext fun h =>
      ⟨fun e => funext fun x => by simpa [rt, hm] using congrFun e (m' x), fun e => funext fun x => by
        simpa [rt] using congrFun e (m x)⟩
    show IsOpen {h | rt h (f ∘ m) = f ∘ m}
    rw [e]
    exact IsOpen.preimage (glmap_cont hc.continuous) h1
  · have q := h2 (fun i => GeneralLinearGroup.map c.toRingHom (l i)) (m p) (m g)
      ⟨fun a b hab => by
        show c (p.val a b) = 0
        rw [hl.1 a b hab, map_zero], fun i a b => by
        show c (p.val a.1 b.1) = c ((l i).val a b)
        rw [hl.2]⟩
    refine (congrArg f (map_mul m p g)).trans (q.trans ?_)
    simp only [hd]
    rfl
theorem heckeParameter_pullback {n : ℕ} (hq : SymplecticTransfer.qv v = SymplecticTransfer.qv v') {ρ : Rp (GLv (Fin n) v')} {α : Fin n → ℂ} (h : HeckeM ρ α) :
    HeckeM (pb (GeneralLinearGroup.map c.toRingHom) ρ) α := by
  obtain ⟨⟨y, y0, y1⟩, z, s, hz⟩ := h
  refine ⟨⟨y, y0, fun k hk => y1 _ ?_⟩, z, ?_, fun a => by rw [hq, hz]⟩
  · obtain ⟨i1, i2⟩ := SymplecticTransfer.mem_integralGL_iff_norm_det.1 hk
    refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
    · show ‖c (k.val i j)‖ ≤ 1
      rw [norm_c c hc]; exact i1 i j
    · rw [show (GeneralLinearGroup.map c.toRingHom k).val.det = c k.val.det from (RingHom.map_det c.toRingHom k.val).symm,
        norm_c c hc, i2]
  · refine subquotient_pullback _ (GeneralLinearGroup.map c.symm.toRingHom) (fun g => ?_) (fun g => ?_) (fun f hf => comp_map_mem_induced_borel c hc z hf) s
    · ext a b; simp
    · ext a b; simp
end
theorem heckeM_iso {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {ρ ρ' : Rp (GLv (Fin n) v)} (h : IsIsomorphicRep ρ ρ') {α : Fin n → ℂ}
    (H : HeckeM ρ α) : HeckeM ρ' α := by
  obtain ⟨e, he⟩ := h
  obtain ⟨⟨y, y0, y1⟩, z, ⟨A, hA, hR, T, hT, hg⟩, hz⟩ := H
  refine ⟨⟨e y, fun w => y0 (e.map_eq_zero_iff.1 w), fun k hk => by rw [← he, y1 k hk]⟩, z,
    ⟨A, hA, hR, e.toLinearMap ∘ₗ T, ?_, fun g f hf => ?_⟩, hz⟩
  · rw [Submodule.map_comp, hT, Submodule.map_top, LinearEquiv.range]
  · show e (T _) = _
    rw [hg _ _ hf, he]; rfl
theorem brT : BrT := fun K _ _ k _ σ π hw => by
  let π' : Cusp k (Fin 2) := ⟨_, isCusp_map_adelicTransport σ π.2⟩
  have e : π'.1 = π.1.map (LinearMap.funLeft ℂ ℂ (cjG σ)) := rfl
  refine ⟨π', ⟨GT.Tr.unitary_of_conjugate σ hw.1 e, fun w => ?_⟩, fun v α h => ?_⟩
  · obtain ⟨w, rfl⟩ := (rpE σ).surjective w
    let Θ : GA k (Fin 2) →* GA K (Fin 2) := (cjE σ).toMulEquiv.toMonoidHom
    have su : Function.Surjective Θ := (cjE σ).surjective
    have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ π'.1 := fun φ h => ⟨φ, h, rfl⟩
    obtain ⟨β, a, ε, a0, a1, a2, m⟩ := ((LocalHarmonicAnalysis.locAll.2.1 K 2 π).1 w).1 _ |>.2 rfl
    have hp : HasRealParameter (jR (rpE σ w)) π'.1 (π.parR w) :=
      ⟨β, a, ε, a0, a1, a2, Loc.maps_aut (.id _) (fun _ => rfl) (fun _ h => h) (fun X => ⟨X, fun _ => rfl⟩) Θ su
        (fun g => GT.Tr.cjG_jR_rpE σ w g) hV (fun _ h => h) (fun _ h => h) m⟩
    rw [← ((LocalHarmonicAnalysis.locAll.2.1 k 2 π').1 (rpE σ w)).1 _ |>.1 hp]
    exact hw.2 w
  · obtain ⟨c, c1, c2, c3⟩ := LocalHarmonicAnalysis.locAll.2.2.2 k K σ 2 π' π (plE σ v) v ((isConj_iff σ).2 rfl) (over_placeTransport σ v)
    exact heckeM_iso ((LocalHarmonicAnalysis.locAll.1 k 2 π' (plE σ v)).2.2.1 _ c3) (heckeParameter_pullback c c1 (Over.residue_card_eq_of_over (over_placeTransport σ v)).symm h)
end HilbertGaloisRepresentation
end
end
section
open NumberField IsDedekindDomain CharactersWithLocalConditions
open scoped Topology
noncomputable section
namespace HilbertGaloisRepresentation
namespace ContragredientRepresentation
section
open ArtinSatoTate.Tr
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))

def T : Gal(AlgebraicClosure F/F) →* G := (AlgEquiv.restrictScalarsHom ℚ).comp (cjM e E h).toMonoidHom

theorem T_apply (g : Gal(AlgebraicClosure F/F)) (x : Qb) : T e E h g x = E (g (E.symm x)) := rfl

theorem T_mem (g : Gal(AlgebraicClosure F/F)) : T e E h g ∈ CharactersWithLocalConditions.Gal L := by
  show T e E h g ∈ IntermediateField.fixingSubgroup L
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (cjM e E h g).commutes ⟨x, hx⟩

theorem T_surj (g : G) (hg : g ∈ CharactersWithLocalConditions.Gal L) : ∃ τ, T e E h τ = g := by
  refine ⟨(cjM e E h).symm (IntermediateField.fixingSubgroupEquiv L ⟨g, hg⟩), ?_⟩
  ext x
  show cjM e E h ((cjM e E h).symm _) x = g x
  rw [MulEquiv.apply_symm_apply]
  rfl

theorem T_cont : Continuous (T e E h) := by
  refine continuous_of_continuousAt_one (T e E h) ?_
  intro U hU
  have hU' : U ∈ 𝓝 (1 : G) := by simpa [ContinuousAt] using hU
  obtain ⟨M, fin, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU'
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℚ M).FG)
  have hO : (⋂ y ∈ S, (MulAction.stabilizer Gal(AlgebraicClosure F/F) (E.symm (y : Qb)) :
      Set Gal(AlgebraicClosure F/F))) ∈ 𝓝 1 :=
    (Filter.biInter_finset_mem S).2 fun y _ => (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset hO ?_)
  intro g hg
  show T e E h g ∈ U
  apply hM
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  have hg' : ∀ y ∈ S, g (E.symm (y : Qb)) = E.symm (y : Qb) := by
    intro y hy
    have := Set.mem_iInter₂.1 hg y hy
    simpa using this
  have key : ((T e E h g).toLinearMap ∘ₗ M.val.toLinearMap) = M.val.toLinearMap := by
    refine LinearMap.ext_on hS ?_
    intro y hy
    simp [T_apply, hg' y hy]
  intro x hx
  exact congrArg (fun f => f (⟨x, hx⟩ : M)) key

abbrev IntegersAlgebraicClosureEquiv : 𝓞 (AlgebraicClosure F) ≃+* Zb := RingOfIntegers.mapRingEquiv E

theorem T_smul (g : Gal(AlgebraicClosure F/F)) (x : Zb) : T e E h g • x = IntegersAlgebraicClosureEquiv E (g • (IntegersAlgebraicClosureEquiv E).symm x) := by
  apply RingOfIntegers.ext
  show E (g (E.symm (x : Qb))) = E (g (E.symm (x : Qb)))
  rfl

abbrev PrimeImageInClosure (P : Ideal (𝓞 (AlgebraicClosure F))) : Ideal Zb := P.comap (IntegersAlgebraicClosureEquiv E).symm

include h in
theorem under_Pm_eq {v : ArtinSatoTate.Pl F} {v' : ArtinSatoTate.Pl L} (hv : v' = plE (RingOfIntegers.mapRingEquiv e) v)
    (P : Ideal (𝓞 (AlgebraicClosure F))) (hl : P.LiesOver v.asIdeal) : (PrimeImageInClosure E P).under (𝓞 L) = v'.asIdeal := by
  subst hv
  apply Ideal.ext
  intro a
  show (IntegersAlgebraicClosureEquiv E).symm (algebraMap (𝓞 L) Zb a) ∈ P ↔ (RingOfIntegers.mapRingEquiv e).symm a ∈ v.asIdeal
  rw [mapRingEquiv_symm_algebraMap e E h, hl.over]
  rfl

theorem isMaximal_of_under_eq {v' : ArtinSatoTate.Pl L} (P' : Ideal Zb) [P'.IsPrime] (hu : P'.under (𝓞 L) = v'.asIdeal) : P'.IsMaximal := by
  have : v'.asIdeal.IsMaximal := v'.isMaximal
  refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := 𝓞 L) P' ?_
  show (P'.under (𝓞 L)).IsMaximal
  rw [hu]
  infer_instance

theorem pt_v {v' : ArtinSatoTate.Pl L} (P' : Ideal Zb) (hP : P'.IsMaximal) (hu : P'.under (𝓞 L) = v'.asIdeal) :
    (PolarisedDeformation.pt L P' hP).v = v' := HeightOneSpectrum.ext hu

theorem residueCard_eq_absNorm₁₁ {v' : ArtinSatoTate.Pl L} (P' : Ideal Zb) (hu : P'.under (𝓞 L) = v'.asIdeal) :
    GaloisComparison.qq L P' = Ideal.absNorm v'.asIdeal := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, GaloisComparison.qq, hu]

theorem T_mem_Ine_inf_Gal (P : Ideal (𝓞 (AlgebraicClosure F))) (g : Gal(AlgebraicClosure F/F))
    (hg : ∀ x : 𝓞 (AlgebraicClosure F), g • x - x ∈ P) : T e E h g ∈ Ine (PrimeImageInClosure E P) ⊓ CharactersWithLocalConditions.Gal L := by
  refine ⟨fun x => ?_, T_mem e E h g⟩
  rw [Submodule.mem_toAddSubgroup, Ideal.mem_comap, map_sub, T_smul, RingEquiv.symm_apply_apply]
  exact hg _

theorem T_frob {v : ArtinSatoTate.Pl F} {v' : ArtinSatoTate.Pl L} (hv : v' = plE (RingOfIntegers.mapRingEquiv e) v)
    (Φ : ArtinSatoTate.FrobAt (AlgebraicClosure F) v) : IsFrob L (PrimeImageInClosure E Φ.P) (T e E h Φ.σ) := by
  refine ⟨T_mem e E h _, fun x => ?_⟩
  have hq := residueCard_eq_absNorm₁₁ (PrimeImageInClosure E Φ.P) (under_Pm_eq e E h hv Φ.P Φ.lies)
  rw [GaloisComparison.qq] at hq
  rw [hq, norm_tr e hv, Ideal.mem_comap, map_sub, map_pow, T_smul, RingEquiv.symm_apply_apply]
  exact Φ.frob _

theorem l_notin {v : ArtinSatoTate.Pl F} (P : Ideal (𝓞 (AlgebraicClosure F))) (hl : P.LiesOver v.asIdeal) (p : ℕ)
    (hp : (p : 𝓞 F) ∉ v.asIdeal) : (p : Zb) ∉ PrimeImageInClosure E P := by
  intro hm
  rw [Ideal.mem_comap, map_natCast] at hm
  apply hp
  rw [hl.over]
  show algebraMap _ _ (p : 𝓞 F) ∈ P
  rwa [map_natCast]
end

theorem exists_pair (F : Type) [Field F] [NumberField F] : ∃ (L : Fld) (_ : NumberField L) (e : F ≃+* L)
    (E : AlgebraicClosure F ≃+* Qb), ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a) := by
  let f : F →ₐ[ℚ] Qb := IsAlgClosed.lift
  let L : Fld := f.fieldRange
  let e : F ≃+* L := (AlgEquiv.ofInjectiveField f).toRingEquiv
  have nf : NumberField L := NumberField.of_ringEquiv F L e
  let _ : Algebra F Qb := f.toRingHom.toAlgebra
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F Qb := ⟨inferInstance, inferInstance⟩
  let E := IsAlgClosure.equiv F (AlgebraicClosure F) Qb
  refine ⟨L, nf, e, E.toRingEquiv, fun a => ?_⟩
  exact E.commutes a

theorem placeEquiv_eq_mapRingEquiv {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (σ : L ≃+* F) (v : ArtinSatoTate.Pl F) :
    AutomorphicRepresentationsGL.plE σ v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv σ.symm) v := by
  apply HeightOneSpectrum.ext
  ext a
  exact Iff.rfl

end ContragredientRepresentation
end HilbertGaloisRepresentation
end
end
section
open NumberField IsDedekindDomain Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace HilbertGaloisRepresentation
namespace ContragredientRepresentation

theorem frobeniusPolynomial_eq {k : Fld} [NumberField k] (π : Cusp k (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) (α : Fin 2 → ℂ)
    (h : AutomorphicRepresentationsGL.HeckeM (π.loc (PolarisedDeformation.pt k P hP).v) α) (a s : ℂ) (ha : a = ((√(GaloisComparison.qq k P : ℝ) : ℝ) : ℂ) * (α 0 + α 1))
    (hs : s = α 0 * α 1) : unitaryFrobeniusPolynomial π P hP = X ^ 2 - C a * X + C ((GaloisComparison.qq k P : ℂ) * s) := by
  have hq : ((√(GaloisComparison.qq k P : ℝ) : ℝ) : ℂ) * ((√(GaloisComparison.qq k P : ℝ) : ℝ) : ℂ) = (GaloisComparison.qq k P : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  rw [unitaryFrobeniusPolynomial, AutomorphicTensorProduct.sat_of_hecke h, AutomorphicRepresentationsGL.ms, Multiset.map_map]
  change ∏ i : Fin 2, (X - C (((√(GaloisComparison.qq k P : ℝ) : ℝ) : ℂ) * α i)) = _
  rw [Fin.prod_univ_two, ha, hs, ← hq]
  simp only [map_mul, map_add]
  ring

section
variable {F : Type} [Field F] [NumberField F] {L : Fld} [NumberField L] (e : F ≃+* L)
  (E : AlgebraicClosure F ≃+* Qb)
  (h : ∀ a, E (algebraMap F (AlgebraicClosure F) a) = algebraMap L Qb (e a))
  {l : ℕ} [Fact l.Prime] (R : Rep 2 (Ol l))

def rho (hR : IsHom (CharactersWithLocalConditions.Gal L) R) : Gal(AlgebraicClosure F/F) →* GL (Fin 2) (Ql l) :=
  MonoidHom.mk' (fun τ => gen R (T e E h τ)) fun a b => by
    simp only [gen, map_mul, hR _ (T_mem e E h a) _ (T_mem e E h b)]

theorem rho_cont (hR : IsRep (CharactersWithLocalConditions.Gal L) R) : Continuous fun τ => (rho e E h R hR.1 τ).val :=
  hR.2.comp_continuous (T_cont e E h) (T_mem e E h)

theorem isSemisimple_contragredientGL_rho (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (hS : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (CharactersWithLocalConditions.Gal L) (gen R)) :
    (rep (contragredientGL₂ (rho e E h R hR))).IsSemisimpleRepresentation := by
  refine isSemisimple_contragredientGL_of_compl _ fun V hV => ?_
  obtain ⟨V', h1, h2⟩ := hS V fun g hg v hv => by
    obtain ⟨τ, rfl⟩ := T_surj e E h g hg
    exact hV τ v hv
  exact ⟨V', fun τ v hv => h1 _ (T_mem e E h τ) v hv, h2⟩

theorem dual_one (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (τ : Gal(AlgebraicClosure F/F)) (h1 : R (T e E h τ) = 1) :
    contragredientGL₂ (rho e E h R hR) τ = 1 := by
  have : rho e E h R hR τ = 1 := by
    show gen R (T e E h τ) = 1
    simp [gen, h1]
  show invTranspose₂ _ = 1
  rw [this]
  ext1
  simp [invTranspose_val₃]

theorem dual_poly (hR : IsHom (CharactersWithLocalConditions.Gal L) R) (τ : Gal(AlgebraicClosure F/F)) :
    (contragredientGL₂ (rho e E h R hR) τ).val.charpoly = (gen R (T e E h τ)⁻¹).val.charpoly := by
  rw [charpoly_contragredientGL, ← map_inv]
  rfl
end
end ContragredientRepresentation

open ContragredientRepresentation in
theorem main_of (g : WeightTwoHilbertGaloisRepExists) (ba : WeightTwoConstituentExists) (bt : BrT) : Main := by
  intro F _ _ _ φ l _ ι hc hw
  obtain ⟨π, hπ, hH⟩ := ba F φ hc hw
  obtain ⟨L, nf, e, E, h⟩ := exists_pair F
  have : IsTotallyReal L := IsTotallyReal.ofRingEquiv e
  obtain ⟨π', hπ', hT⟩ := bt F L e.symm π hπ
  obtain ⟨R, hR, hS, hF⟩ := g L π' l ι hπ'
  refine ⟨contragredientGL₂ (rho e E h R hR.1), continuous_contragredientGL _ (rho_cont e E h R hR), isSemisimple_contragredientGL_rho e E h R hR.1 hS,
    fun v ϖ a s hl hϖ hk hh hz => ?_⟩
  obtain ⟨α, hα, ha, hs⟩ := hH v ϖ a s hϖ hk hh hz
  have hα' := hT v α hα
  have hv : AutomorphicRepresentationsGL.plE e.symm v = ArtinSatoTate.Tr.plE (RingOfIntegers.mapRingEquiv e) v := placeEquiv_eq_mapRingEquiv e.symm v
  have hN : Ideal.absNorm (AutomorphicRepresentationsGL.plE e.symm v).asIdeal = Ideal.absNorm v.asIdeal := ArtinSatoTate.Tr.norm_tr e hv
  have key : ∀ (P : Ideal (𝓞 (AlgebraicClosure F))) (_ : P.IsPrime) (_ : P.LiesOver v.asIdeal),
      PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι L (PrimeImageInClosure E P) R (X ^ 2 - C a * X + C ((Ideal.absNorm v.asIdeal : ℂ) * s)) := by
    intro P hp hl'
    have hu := under_Pm_eq e E h hv P hl'
    have hm : (PrimeImageInClosure E P).IsMaximal := isMaximal_of_under_eq (PrimeImageInClosure E P) hu
    have hpv := pt_v (PrimeImageInClosure E P) hm hu
    have hq := residueCard_eq_absNorm₁₁ (PrimeImageInClosure E P) hu
    have h0 := hF (PrimeImageInClosure E P) hm (l_notin E P hl' l hl) (by rw [hpv]; exact hα'.1)
    rwa [frobeniusPolynomial_eq π' (PrimeImageInClosure E P) hm α (by rw [hpv]; exact hα') a s (by rw [hq, hN]; exact ha) hs, hq, hN] at h0
  refine ⟨fun P hp hl' τ hτ => ?_, fun Φ => ?_⟩
  · exact dual_one e E h R hR.1 τ ((key P hp hl').1 _ (T_mem_Ine_inf_Gal e E h P τ hτ))
  · rw [dual_poly]
    exact (key Φ.P Φ.prime Φ.lies).2 _ (T_frob e E h hv Φ)

end HilbertGaloisRepresentation
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.HilbertFormLemmas
section
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem iso_dec (h : k ≤ k') (P : Ideal Zb) (hP : P.IsMaximal) (hD : Dec P ⊓ Gal k ≤ Gal k') :
    ∃ e : (PolarisedDeformation.pt k P hP).K ≃+* (PolarisedDeformation.pt k' P hP).K, WeilDeligneTheory.F.Ex (AutomorphicRepresentationsGL.incl h) e.toRingHom := by
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k' P hP) ⟨h, rfl⟩
  have d := WeilDeligneTheory.locDeg (x := PolarisedDeformation.pt k P hP) (y := PolarisedDeformation.pt k' P hP) ⟨h, rfl⟩ hf
  have r : (PolarisedDeformation.pt k' P hP).D.relIndex (PolarisedDeformation.pt k P hP).D = 1 :=
    Subgroup.relIndex_eq_one.2 fun g hg => ⟨hg.1, hD hg⟩
  rw [r] at d
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, AutomorphicTensorProduct.surj_of_finrank_one f d⟩, ((WeilDeligneTheory.F.isExt_iff h).1 hf)⟩

theorem split (d : HilbertGaloisRepresentation.A.CMQuaternionData) {F : Fld} [NumberField F] [IsTotallyReal F] (hF : F ≤ d.F) (P : Ideal Zb)
    (hP : P.IsMaximal) (hD : Dec P ⊓ Gal F ≤ Gal d.K) : conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP := by
  have kp : F ≤ PolarisedDeformation.kp d.K := PolarisedDeformation.kb.maximalReal_eq_maximalReal d.K ▸ AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.le_realSubfield_of_isTotallyReal d.K (hF.trans d.le)
  have sp : PolarisedDeformation.Spl d.K P := fun g hg => hD ⟨hg.1, Gal_anti kp hg.2⟩
  have := (PolarisedDeformation.ke.spl_iff d.K P hP).1 sp
  intro e
  exact this ((UnitarySimilitudeShimura.ImaginaryQuadraticFields₂.cv_eq_cPl_apply (k := d.K) (d.placeUnder₈ P hP)).trans e)
end
section
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {K : Fld} [NumberField K]

theorem exists_unit_eq_symm_rootOfUnity {z : ℂˣ} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) : ∃ u : (Ol l)ˣ, ((u : Ol l) : Ql l) = ι.symm z := by
  have hy : (ι.symm z) ^ m = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hz, Units.val_one, map_one]
  have hn : ‖ι.symm z‖ = 1 := by
    have := congrArg norm hy
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 this
  let y : Ol l := ⟨ι.symm z, UnitarySimilitudeShimura.Cl.mem_Ol.2 hn.le⟩
  have : y ^ m = 1 := Subtype.ext (by simp [y, hy])
  exact ⟨(IsUnit.of_pow_eq_one this hm.ne').unit, rfl⟩

def th (ψ : Gal K →* ℂˣ) (g : G) : (Ol l)ˣ :=
  if h : g ∈ Gal K then Classical.epsilon fun u : (Ol l)ˣ => ((u : Ol l) : Ql l) = ι.symm ((ψ ⟨g, h⟩)⁻¹ : ℂˣ) else 1

theorem th_val {ψ : Gal K →* ℂˣ} {m : ℕ} (hm : 0 < m) (hψ : ∀ g, ψ g ^ m = 1) {g : G} (h : g ∈ Gal K) :
    ((th ι ψ g : Ol l) : Ql l) = ι.symm ((ψ ⟨g, h⟩)⁻¹ : ℂˣ) := by
  rw [th, dif_pos h]
  exact Classical.epsilon_spec (exists_unit_eq_symm_rootOfUnity ι hm (by rw [inv_pow, hψ, inv_one]))

theorem isCh_th {ψ : Gal K →* ℂˣ} {m : ℕ} (hm : 0 < m) (hψ : ∀ g, ψ g ^ m = 1) {N : Fld}
    [FiniteDimensional ℚ N] (hN : ∀ g : Gal K, (g : G) ∈ Gal N → ψ g = 1) : TensorProductLifting.IsCh (Gal K) (th ι ψ) := by
  refine ⟨fun a ha b hb => Units.ext (Subtype.ext ?_), fun g hg => ?_⟩
  · change ((th ι ψ (a * b) : Ol l) : Ql l) = ((th ι ψ a : Ol l) : Ql l) * ((th ι ψ b : Ol l) : Ql l)
    rw [th_val ι hm hψ (mul_mem ha hb), th_val ι hm hψ ha, th_val ι hm hψ hb, ← map_mul]
    congr 1
    rw [← Units.val_mul, ← mul_inv, ← map_mul]
    rfl
  · refine (continuousWithinAt_const : ContinuousWithinAt (fun _ : G => ((th ι ψ g : Ol l) : Ql l)) _ _).congr_of_eventuallyEq
      ?_ rfl
    have o : IsOpen ((fun h : G => g⁻¹ * h) ⁻¹' (Gal N : Set G)) :=
      (isOpen_Gal N).preimage (continuous_const.mul continuous_id)
    filter_upwards [nhdsWithin_le_nhds (o.mem_nhds (by simp [one_mem])), self_mem_nhdsWithin] with h h1 h2
    rw [th_val ι hm hψ h2, th_val ι hm hψ hg]
    have e : (⟨h, h2⟩ : Gal K) = ⟨g, hg⟩ * ⟨g⁻¹ * h, mul_mem (inv_mem hg) h2⟩ := by ext; simp
    rw [e, map_mul, hN ⟨g⁻¹ * h, mul_mem (inv_mem hg) h2⟩ h1, mul_one]

theorem th_ex (χ : AutomorphicRepresentationsGL.Hecke K) (hχ : IsOfFinOrder χ.χ) : ∃ θ : G → (Ol l)ˣ, TensorProductLifting.IsCh (Gal K) θ ∧
    (∃ m, 0 < m ∧ ∀ g, θ g ^ m = 1) ∧ ∀ (P : Ideal Zb) (hP : P.IsMaximal) (w : (PolarisedDeformation.pt K P hP).W),
      ι ((θ w : Ol l) : Ql l) = ((χ.loc (PolarisedDeformation.pt K P hP).v (WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) w))⁻¹ : ℂˣ) := by
  obtain ⟨r, r0, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 hχ
  obtain ⟨ψ, N, hN, hψN, a⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.exists_artinCharacter_of_finite_order LocalCoefficients.wlf χ r0 fun x => by
    simpa using DFunLike.congr_fun hr x
  obtain ⟨m, hm, hψ⟩ := AutomorphicRepresentationsGL.finOrd hN hψN
  refine ⟨th ι ψ, isCh_th ι hm hψ hψN, ⟨m, hm, fun g => Units.ext (Subtype.ext ?_)⟩, fun P hP w => ?_⟩
  · by_cases h : g ∈ Gal K
    · change ((th ι ψ g : Ol l) : Ql l) ^ m = 1
      rw [th_val ι hm hψ h, ← map_pow, ← Units.val_pow_eq_pow_val, inv_pow, hψ, inv_one, Units.val_one, map_one]
    · simp [th, h]
  · have hw := PolarisedDeformation.hv.W_gal hP w.2
    rw [th_val ι hm hψ hw, RingEquiv.apply_symm_apply, PolarisedDeformation.hv.artin_local_reciprocity_apply (AutomorphicRepresentationsGL.cont_fin hN hψN) a hP w hw]
end
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ) {K : Fld} [NumberField K] {P : Ideal Zb}

theorem semi_tw {R : Rep 2 (Ol l)} (θ : G → (Ol l)ˣ) (h : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (TensorProductLifting.tw R θ)) := fun V hV => by
  obtain ⟨V', h1, h2⟩ := h V fun g hg v hv => by
    have := hV g hg v hv
    rw [AutomorphicRepresentationsGL.gen_tw, Matrix.smul_mulVec] at this
    exact (V.smul_mem_iff (by simp)).1 this
  refine ⟨V', fun g hg v hv => ?_, h2⟩
  rw [AutomorphicRepresentationsGL.gen_tw, Matrix.smul_mulVec]
  exact V'.smul_mem _ (h1 g hg v hv)

theorem gen_pow {R : Rep 2 (Ol l)} (hR : IsRep (Gal K) R) {g : G} (hg : g ∈ Gal K) (k : ℕ) :
    gen R (g ^ k) = gen R g ^ k := by
  have one : R 1 = 1 := by
    have := hR.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact mul_eq_left.1 this.symm
  induction k with
  | zero => simp [gen, one]
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    simp only [gen, hR.1 _ (pow_mem hg k) _ hg, map_mul]

theorem tr_map (M : Matrix (Fin 2) (Fin 2) (Ql l)) : (M.map ι).trace = ι M.trace := by
  simp [Matrix.trace_fin_two]

theorem charpoly_weil_eq_polyOf {R : Rep 2 (Ol l)} (hR : IsRep (Gal K) R) {hP : P.IsMaximal} (β : Fin 2 → (PolarisedDeformation.pt K P hP).Kˣ →* ℂˣ)
    (hT : ∀ g : (PolarisedDeformation.pt K P hP).W, ι (gen R g).val.trace = ∑ a, (β a (WeilDeligneTheory.weilReciprocityMap _ g) : ℂ)) (g : (PolarisedDeformation.pt K P hP).W)
    (b : Fin 2 → ℂ) (hb : ∀ a, (β a (WeilDeligneTheory.weilReciprocityMap _ g) : ℂ) = b a) :
    ((gen R g).val.map ι).charpoly = AutomorphicRepresentationsGL.polyOf (Finset.univ.val.map b) := by
  have hg : (g : G) ∈ Gal K := PolarisedDeformation.hv.W_gal hP g.2
  set A := (gen R g).val.map ι with hA
  have tr : ∀ k : ℕ, (A ^ k).trace = ∑ a, b a ^ k := fun k => by
    have e1 : A ^ k = ((gen R (g ^ k : (PolarisedDeformation.pt K P hP).W)).val).map ι := by
      have : ((g ^ k : (PolarisedDeformation.pt K P hP).W) : G) = (g : G) ^ k := by simp
      rw [this, gen_pow hR hg k, Units.val_pow_eq_pow_val, hA]
      exact (map_pow (ι.toRingHom.mapMatrix) _ k).symm
    rw [e1, tr_map, hT, map_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_pow, Units.val_pow_eq_pow_val, hb]
  have roots : A.charpoly.roots = Finset.univ.val.map b := AutomorphicRepresentationsGL.psum_inj fun k => by
    rw [← AutomorphicRepresentationsGL.tr_pow, tr, Multiset.map_map]
    rfl
  rw [AutomorphicRepresentationsGL.charpoly_eq_polyOf_roots A, roots]

theorem unip {A : Matrix (Fin 2) (Fin 2) ℂ} (h2 : (A - 1) ^ 2 = 0) {e : ℕ} (he : 0 < e) (h : A ^ e = 1) : A = 1 := by
  set N := A - 1 with hN
  have hA : A = 1 + N := by simp [hN]
  have nn : N * N = 0 := by rwa [sq] at h2
  have pw : ∀ k : ℕ, A ^ k = 1 + (k : ℂ) • N := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, hA]
      simp only [mul_add, add_mul, mul_one, one_mul, Matrix.smul_mul, nn, smul_zero, add_zero, Nat.cast_succ, add_smul,
        one_smul]
      abel
  have := pw e
  rw [h] at this
  have z : (e : ℂ) • N = 0 := by simpa using this.symm
  have n0 : N = 0 := (smul_eq_zero.1 z).resolve_left (by exact_mod_cast he.ne')
  rw [hA, n0, add_zero]

theorem frob_tr {R : Rep 2 (Ol l)} (hR : IsRep (Gal K) R) {hP : P.IsMaximal} (β : Fin 2 → (PolarisedDeformation.pt K P hP).Kˣ →* ℂˣ)
    (hT : ∀ g : (PolarisedDeformation.pt K P hP).W, ι (gen R g).val.trace = ∑ a, (β a (WeilDeligneTheory.weilReciprocityMap _ g) : ℂ))
    (hu : ∀ a (u : (PolarisedDeformation.pt K P hP).Kˣ), ‖(u : (PolarisedDeformation.pt K P hP).K)‖ = 1 → β a u = 1)
    (hf : ∀ g ∈ Ine P ⊓ Gal K, ∃ e, 0 < e ∧ gen R g ^ e = 1) :
    PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R (AutomorphicRepresentationsGL.polyOf (Finset.univ.val.map fun a => (β a (SymplecticTransfer.unif (PolarisedDeformation.pt K P hP).v) : ℂ))) := by
  have := hP
  have Rc := WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity WeilDeligneTheory.weil
  refine ⟨fun g hg => ?_, fun φ hφ => ?_⟩
  · have hW : g ∈ (PolarisedDeformation.pt K P hP).W := WeilDeligneTheory.localInertiaGroup_le_weilGroup hg
    have d0 : WeilDeligneTheory.deg K P g = 0 := (WeilDeligneTheory.deg_eq_zero hW).2 hg
    have n1 : ‖((WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) ⟨g, hW⟩ : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K)‖ = 1 := by
      have := SymplecticTransfer.norm_of_val (PolarisedDeformation.pt K P hP).v ((Rc.val (PolarisedDeformation.pt K P hP) ⟨g, hW⟩).trans (congrArg _ d0))
      simpa using this
    have cp := charpoly_weil_eq_polyOf ι hR β hT ⟨g, hW⟩ (fun _ => 1) fun a => by rw [hu a _ n1, Units.val_one]
    obtain ⟨e, he, hge⟩ := hf g hg
    set A := (gen R g).val.map ι with hA
    have ch : A.charpoly = (X - C 1) ^ 2 := by
      refine cp.trans ?_
      simp [AutomorphicRepresentationsGL.polyOf, sq]
    have h2 : (A - 1) ^ 2 = 0 := by
      have := Matrix.aeval_self_charpoly A
      rw [ch] at this
      simpa using this
    have hAe : A ^ e = 1 := by
      have : (gen R g).val ^ e = 1 := by rw [← Units.val_pow_eq_pow_val, hge, Units.val_one]
      rw [hA]
      have e2 := map_pow (ι.toRingHom.mapMatrix) (gen R g).val e
      rw [this, map_one] at e2
      exact e2.symm
    have A1 := unip h2 he hAe
    refine Units.ext (Matrix.ext fun i j => Subtype.ext ?_)
    have := congrFun (congrFun A1 i) j
    rw [hA] at this
    have e3 : ι ((gen R g).val i j) = ι ((1 : Matrix (Fin 2) (Fin 2) (Ql l)) i j) := by
      rw [Matrix.map_apply] at this
      rw [this]
      by_cases c : i = j <;> simp [Matrix.one_apply, c]
    have e4 := ι.injective e3
    by_cases c : i = j <;> simpa [gen, Matrix.one_apply, c] using e4
  · have hW : φ ∈ (PolarisedDeformation.pt K P hP).W := WeilDeligneTheory.mem_weilGroup_of_isFrob hφ
    let w₀ : (PolarisedDeformation.pt K P hP).W := ⟨φ, hW⟩
    have n0 : ‖((WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) w₀ : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K)‖ = SymplecticTransfer.qv (PolarisedDeformation.pt K P hP).v ^ (1 : ℤ) :=
      SymplecticTransfer.norm_of_val (PolarisedDeformation.pt K P hP).v ((Rc.val _ w₀).trans (congrArg _ (WeilDeligneTheory.deg_frob hφ)))
    have n1 : ‖((WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt K P hP) w₀ * SymplecticTransfer.unif (PolarisedDeformation.pt K P hP).v : (PolarisedDeformation.pt K P hP).Kˣ) : (PolarisedDeformation.pt K P hP).K)‖ = 1 := by
      rw [Units.val_mul, norm_mul, n0, SymplecticTransfer.norm_unif, zpow_one, mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ _)]
    have hb : ∀ a, (β a (WeilDeligneTheory.weilReciprocityMap _ w₀⁻¹) : ℂ) = (β a (SymplecticTransfer.unif (PolarisedDeformation.pt K P hP).v) : ℂ) := fun a => by
      have e1 := hu a _ n1
      rw [map_mul] at e1
      rw [map_inv, map_inv, eq_inv_of_mul_eq_one_right e1]
    have := charpoly_weil_eq_polyOf ι hR β hT w₀⁻¹ _ hb
    rw [← this, ← Matrix.charpoly_map]
    rfl

end HilbertGaloisRepresentation.HilbertFormLemmas
end
end
section
open scoped NumberField Classical
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial
open LocalHarmonicAnalysis.LinkedSegments (cl supp dm)
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.HilbertFormLemmas
section
theorem univ_val_map_fin_two {α : Type*} (f : Fin 2 → α) : Finset.univ.val.map f = ({f 0, f 1} : Multiset α) := by
  simp [Fin.univ_val_map, List.ofFn_succ]
  rfl

theorem completionEquiv_property_symm {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : AdelicSymplecticBasics.Pl K} {w : AdelicSymplecticBasics.Pl L}
    {c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w} (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c.symm :=
  ⟨fun a => by rw [← h.nrm (c.symm a), RingEquiv.apply_symm_apply], h.q.symm⟩

theorem order_eq_of_norm_eq_zpow (x : WeilDeligneTheory.Pt) (u : x.Kˣ) (n : ℤ) (h : ‖(u : x.K)‖ = SymplecticTransfer.qv x.v ^ (-n)) : WeilDeligneTheory.E.F.od u = n := by
  have e := SymplecticTransfer.norm_of_val x.v (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ u)
  rw [h] at e
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ x.v) (SymplecticTransfer.one_lt_residueCard₇ x.v).ne' e
  simpa using this.symm

theorem nu_unit (x : WeilDeligneTheory.Pt) (s : ℂ) (u : x.Kˣ) (h : ‖(u : x.K)‖ = 1) : BaseChangeAndInduction.nu x s u = 1 := by
  have := order_eq_of_norm_eq_zpow x u 0 (by simpa using h)
  exact Units.ext (by rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, this]; simp)

theorem nu_unif (x : WeilDeligneTheory.Pt) (s : ℂ) : ((BaseChangeAndInduction.nu x s (SymplecticTransfer.unif x.v) : ℂˣ) : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-s) := by
  have := order_eq_of_norm_eq_zpow x (SymplecticTransfer.unif x.v) 1 (by rw [SymplecticTransfer.norm_unif, zpow_neg, zpow_one])
  rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, this]
  simp

variable (d : HilbertGaloisRepresentation.A.CMQuaternionData)

abbrev cw (χ : Hecke d.K) (P : Ideal Zb) (hP : P.IsMaximal) : BaseChangeAndInduction.Chr (PolarisedDeformation.pt d.K P hP) := χ.loc (d.placeUnder₈ P hP)

theorem loc_data (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) {π' : Cusp d.F (Fin 2)} (hu : π'.Unitary) (χ : Hecke d.K)
    {P : Ideal Zb} {hP : P.IsMaximal} (e : (PolarisedDeformation.pt d.F P hP).K ≃+* (PolarisedDeformation.pt d.K P hP).K) (tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e)
    (hs : (π'.loc (PolarisedDeformation.pt d.F P hP).v).Sph) : ∃ z : Fin 2 → ℂ, (∀ a, |(z a).re| < 1 / 2) ∧
      AutomorphicTensorProduct.sat (π'.loc (PolarisedDeformation.pt d.F P hP).v) = Finset.univ.val.map (fun a => (SymplecticTransfer.qv (PolarisedDeformation.pt d.F P hP).v : ℂ) ^ (-(z a))) ∧
      supp (cl (x := PolarisedDeformation.pt d.K P hP) (QuaternionJacquetLanglands.locU χ e (π'.loc (PolarisedDeformation.pt d.F P hP).v))) =
        Finset.univ.val.map fun a => BaseChangeAndInduction.ch (cw d χ P hP * BaseChangeAndInduction.nu (PolarisedDeformation.pt d.K P hP) (z a)) := by
  obtain ⟨Z, hZ, hb, hsat⟩ := BaseChangeAndInduction.QuadraticBaseChangeDatum.sph_supp hG hE hu hs
  have dm2 : dm (AutomorphicTensorProduct.localComponentClass π' (PolarisedDeformation.pt d.F P hP).v) = 2 := BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent π' _
  have pos : 0 < dm (AutomorphicTensorProduct.localComponentClass π' (PolarisedDeformation.pt d.F P hP).v) := by rw [dm2]; exact two_pos
  have card := PolarisedDeformation.kb.card_of_supp pos Z hZ
  rw [dm2] at card
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 card
  refine ⟨![a, b], fun i => hb _ ?_, ?_, ?_⟩
  · fin_cases i <;> simp
  · rw [hsat, univ_val_map_fin_two]
    simp
    rfl
  · let x := WeilDeligneTheory.ptV d.F (PolarisedDeformation.pt d.F P hP).v
    let y := PolarisedDeformation.pt d.K P hP
    let c : y.K ≃+* x.K := e.symm
    have tc : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c := completionEquiv_property_symm tp
    have e1 : cl (x := y) (QuaternionJacquetLanglands.locU χ e (π'.loc (PolarisedDeformation.pt d.F P hP).v)) =
        BaseChangeAndInduction.tw (x := y) (cw d χ P hP) (BaseChangeAndInduction.pull c.toRingHom (AutomorphicTensorProduct.localComponentClass π' (PolarisedDeformation.pt d.F P hP).v)) := by
      have p := BaseChangeAndInduction.pull_cl (x := x) (y := y) c.toRingHom (π'.loc (PolarisedDeformation.pt d.F P hP).v)
      have t := BaseChangeAndInduction.tw_cl (x := y) (cw d χ P hP) (BaseChangeAndInduction.pR c.toRingHom (π'.loc (PolarisedDeformation.pt d.F P hP).v))
      exact t.symm.trans (congrArg (BaseChangeAndInduction.tw _) p.symm)
    have dmp : 0 < dm (BaseChangeAndInduction.pull c.toRingHom (AutomorphicTensorProduct.localComponentClass π' (PolarisedDeformation.pt d.F P hP).v)) := by rw [BaseChangeAndInduction.rank_pull_class tc]; exact pos
    rw [e1, BaseChangeAndInduction.supp_tw (x := y) (χ := cw d χ P hP) (AutomorphicRepresentationsGL.Hecke.loc_cont χ _) dmp, BaseChangeAndInduction.supp_pull tc pos, hZ]
    simp only [Multiset.map_map, Function.comp_apply]
    have f : ∀ t : ℂ, BaseChangeAndInduction.tw (x := y) (cw d χ P hP) (BaseChangeAndInduction.pull c.toRingHom (BaseChangeAndInduction.ch (BaseChangeAndInduction.nu x t))) =
        BaseChangeAndInduction.ch (cw d χ P hP * BaseChangeAndInduction.nu y t) := fun t => by
      rw [BaseChangeAndInduction.pull_character_class, BaseChangeAndInduction.nu_pull tc, BaseChangeAndInduction.twist_charClass]
    refine (Multiset.map_congr rfl fun t _ => f t).trans ?_
    rw [univ_val_map_fin_two]
    rfl
end
end HilbertGaloisRepresentation.HilbertFormLemmas

namespace HilbertGaloisRepresentation
namespace HilbertFormLemmas
variable {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)

theorem pow_fin {r₀ : Rep 2 (Ol l)} {θ : G → (Ol l)ˣ} {g : G} {e m : ℕ} (h1 : r₀ g ^ e = 1) (h2 : θ g ^ m = 1) :
    gen (TensorProductLifting.tw r₀ θ) g ^ (e * m) = 1 := by
  have c1 : ((θ g : Ol l) : Ql l) ^ m = 1 := by
    have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) h2
    simpa using this
  have g1 : (gen r₀ g).val ^ e = 1 := by
    have : gen r₀ g ^ e = 1 := by simp only [gen, ← map_pow, h1, map_one]
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  refine Units.ext ?_
  have c2 : ((θ g : Ol l) : Ql l) ^ (e * m) = 1 := by rw [mul_comm, pow_mul, c1, one_pow]
  rw [Units.val_pow_eq_pow_val, AutomorphicRepresentationsGL.gen_tw, _root_.smul_pow, c2, pow_mul, g1, one_pow, one_smul, Units.val_one]

theorem frob_at (d : A.CMQuaternionData) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) {F : Fld} [NumberField F] [IsTotallyReal F] (hF : F ≤ d.F)
    {π : Cusp F (Fin 2)} {π' : Cusp d.F (Fin 2)} (hu : π'.Unitary)
    (hs : ∀ w, (π.loc (AutomorphicTensorProduct.und hF w)).Sph → (π'.loc w).Sph ∧
      AutomorphicTensorProduct.sat (π'.loc w) = (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und hF w))).map (· ^ AutomorphicTensorProduct.fd hF w))
    {σ : Submodule ℂ (QuaternionJacquetLanglands.FiniteAdelicGL2 d.F → ℂ)} (hL : ∀ v, QuaternionJacquetLanglands.Loc σ v (π'.loc v)) (χ : Hecke d.K)
    {r₀ : Rep 2 (Ol l)} (hr : IsRep (Gal d.K) r₀) {θ : G → (Ol l)ˣ} (hθ : TensorProductLifting.IsCh (Gal d.K) θ) {m : ℕ} (hm : 0 < m)
    (hθm : ∀ g, θ g ^ m = 1)
    (hθ2 : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (w : (PolarisedDeformation.pt d.K P hP).W),
      ι ((θ w : Ol l) : Ql l) = ((χ.loc (PolarisedDeformation.pt d.K P hP).v (WeilDeligneTheory.weilReciprocityMap (PolarisedDeformation.pt d.K P hP) w))⁻¹ : ℂˣ))
    (hl : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (l : Zb) ∉ P → ∀ τ : Rp (GLv (Fin 2) (d.placeUnder₈ P hP)),
      conjPlace d.K (d.placeUnder₈ P hP) ≠ d.placeUnder₈ P hP → QuaternionJacquetLanglands.IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) τ →
      ∀ ξ : Fin 2 → BaseChangeAndInduction.Chr (PolarisedDeformation.pt d.K P hP), (∀ a, Continuous (ξ a)) →
        supp (cl (x := PolarisedDeformation.pt d.K P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (ξ a)) →
        (∀ a b, ξ a ≠ ξ b * BaseChangeAndInduction.nu _ 1) → (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal d.K, r₀ g ^ e = 1) ∧
          ∀ g : (PolarisedDeformation.pt d.K P hP).W, ι (gen r₀ g).val.trace = ∑ a, WeilDeligneTheory.chQ _ (ξ a * BaseChangeAndInduction.nu _ (-1 / 2)) g)
    (P : Ideal Zb) (hP : P.IsMaximal) (nl : (l : Zb) ∉ P) (hD : Dec P ⊓ Gal F ≤ Gal d.K)
    (hS : (π.loc (PolarisedDeformation.pt F P hP).v).Sph) : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι d.K P (TensorProductLifting.tw r₀ θ) (unitaryFrobeniusPolynomial π P hP) := by
  have hD1 : Dec P ⊓ Gal F ≤ Gal d.F := hD.trans (Gal_anti d.le)
  have hD2 : Dec P ⊓ Gal d.F ≤ Gal d.K := fun g hg => hD ⟨hg.1, Gal_anti hF hg.2⟩
  obtain ⟨e₂, he₂⟩ := iso_dec hF P hP hD1
  obtain ⟨e₁, he₁⟩ := iso_dec d.le P hP hD2
  have s₂ : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl hF) (PolarisedDeformation.pt F P hP).v (PolarisedDeformation.pt d.F P hP).v e₂ := he₂
  have s₁ : BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl d.le) (PolarisedDeformation.pt d.F P hP).v (PolarisedDeformation.pt d.K P hP).v e₁ := he₁
  have f₂ := BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso s₂
  have u₂ := BaseChangeAndInduction.placeUnder_eq_of_splE s₂
  have tp₁ : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e₁ := BaseChangeAndInduction.splE_incl s₁ (BaseChangeAndInduction.SupportCharacterSeparation.residueDegree_of_localIso s₁)
  have tp₂ : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e₂ := BaseChangeAndInduction.splE_incl s₂ f₂
  obtain ⟨ps, es⟩ := hs (PolarisedDeformation.pt d.F P hP).v (by rw [u₂]; exact hS)
  rw [u₂, f₂] at es
  simp only [pow_one, Multiset.map_id'] at es
  obtain ⟨z, hz, hsz, hsupp⟩ := loc_data d hG hE hu χ e₁ tp₁ ps
  have lu : QuaternionJacquetLanglands.IsSplitPlaceComponent d.F σ χ (d.placeUnder₈ P hP) (QuaternionJacquetLanglands.locU χ e₁ (π'.loc (PolarisedDeformation.pt d.F P hP).v)) :=
    ⟨_, e₁, _, he₁, hL _, rfl⟩
  obtain ⟨⟨e, he, hp⟩, ht⟩ := hl P hP nl _ (split d hF P hP hD) lu (fun a => cw d χ P hP * BaseChangeAndInduction.nu _ (z a))
    (fun a => (AutomorphicRepresentationsGL.Hecke.loc_cont χ _).mul (WeilDeligneTheory.E.continuous_normQuasicharacter (z a))) hsupp fun a b h =>
    PolarisedDeformation.kc.no_link (x := PolarisedDeformation.pt d.K P hP) (a := BaseChangeAndInduction.nu _ (z a)) (b := BaseChangeAndInduction.nu _ (z b)) (hz a) (hz b) (fun _ => rfl) (fun _ => rfl)
      (mul_left_cancel (a := cw d χ P hP) (h.trans (mul_assoc (cw d χ P hP) _ _)))
  have fr := frob_tr ι (AutomorphicRepresentationsGL.rep_tw hr hθ) (hP := hP) (fun a => BaseChangeAndInduction.nu _ (z a) * BaseChangeAndInduction.nu _ (-1 / 2)) (fun g => by
      rw [AutomorphicRepresentationsGL.gen_tw, Matrix.trace_smul, smul_eq_mul, map_mul, hθ2 P hP g, ht g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero_coe]
      simp only [MonoidHom.mul_apply, Units.val_mul, Units.val_inv_eq_inv_val]
      have := (cw d χ P hP (WeilDeligneTheory.weilReciprocityMap _ g)).ne_zero
      field_simp
      rfl)
    (fun a u hn => by simp only [MonoidHom.mul_apply, nu_unit _ _ u hn, mul_one])
    fun g hg => ⟨e * m, mul_pos he hm, pow_fin (hp g hg) (hθm g)⟩
  have q1 : SymplecticTransfer.qv (PolarisedDeformation.pt d.F P hP).v = SymplecticTransfer.qv (PolarisedDeformation.pt d.K P hP).v := tp₁.q
  have q2 : (GaloisComparison.qq F P : ℝ) = SymplecticTransfer.qv (PolarisedDeformation.pt d.K P hP).v := by
    rw [← q1, ← tp₂.q, SymplecticTransfer.qv, PolarisedDeformation.ka.absNorm_pt]
  have q0 : 0 ≤ SymplecticTransfer.qv (PolarisedDeformation.pt d.K P hP).v := (SymplecticTransfer.residueCard_pos₃ _).le
  have sq : ((√(GaloisComparison.qq F P : ℝ) : ℝ) : ℂ) = (SymplecticTransfer.qv (PolarisedDeformation.pt d.K P hP).v : ℂ) ^ (-(-1 / 2 : ℂ)) := by
    rw [q2, Real.sqrt_eq_rpow, Complex.ofReal_cpow q0]
    norm_num
  have poly : unitaryFrobeniusPolynomial π P hP = AutomorphicRepresentationsGL.polyOf (Finset.univ.val.map fun a =>
      (((BaseChangeAndInduction.nu (PolarisedDeformation.pt d.K P hP) (z a) * BaseChangeAndInduction.nu (PolarisedDeformation.pt d.K P hP) (-1 / 2)) (SymplecticTransfer.unif (PolarisedDeformation.pt d.K P hP).v) : ℂˣ) : ℂ)) := by
    rw [unitaryFrobeniusPolynomial, ← es, hsz, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp_apply, MonoidHom.mul_apply, Units.val_mul]
    rw [nu_unif, nu_unif, q1, sq, mul_comm]
  rw [poly]
  exact fr

end HilbertFormLemmas

theorem locK (gu : A.UnitaryGaloisCompatibilityAwayFromL) (bc : QuaternionJacquetLanglands.WeightTwoTotallyRealBaseChangeCuspidal) (ji : QuaternionJacquetLanglands.GL2ToQuaternionTransfer) (ue : QuaternionJacquetLanglands.UnitaryCharacterExtension) (ur : QuaternionJacquetLanglands.RestrictionToUnitaryGroup) (hG : BaseChangeAndInduction.Glob) (hE : BaseChangeAndInduction.LocalExponentBounds) :
    GaloisRepOverSplitCMField := by
  intro F _ _ d π l _ ι hF hπ hl
  obtain ⟨π', hπ', -, -, hs, -⟩ := bc F d.F hF π hπ
  obtain ⟨σ, hc, h1, hj⟩ := ji d.F d.Q d.one_lt π' hπ'
  have co : ∀ a : d.F, ((algebraMap d.F d.K a : d.K) : Qb) = a := fun _ => rfl
  obtain ⟨χ, hp⟩ := (ue d.F d.K d.C d.Q co d.two).2 σ hc
  have fo : IsOfFinOrder χ.χ := (ur d.F d.K d.C d.Q co d.two σ χ hc hp).2.2.2.2.2.2.2.1
  obtain ⟨θ, hθ, ⟨m, hm, hθm⟩, hθ2⟩ := HilbertFormLemmas.th_ex ι χ fo
  obtain ⟨r₀, hr, hss, -, hl0⟩ := gu d l ι σ χ hc hp h1 hl
  exact ⟨TensorProductLifting.tw r₀ θ, AutomorphicRepresentationsGL.rep_tw hr hθ, HilbertFormLemmas.semi_tw θ hss, fun P hP nl hD hS =>
    HilbertFormLemmas.frob_at ι d hG hE hF hπ'.1 hs hj.2 χ hr hθ hm hθm hθ2
      (fun P hP nl τ c lu => ((hl0 P hP nl).2 τ c lu).2) P hP nl hD hS⟩

end HilbertGaloisRepresentation
end
end
