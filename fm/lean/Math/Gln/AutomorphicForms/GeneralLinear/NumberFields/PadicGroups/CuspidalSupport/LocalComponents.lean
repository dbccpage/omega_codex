import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.LocalArtinMap.ReciprocityLaws
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.CasselmanCriteria
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.JacquetEmbedding
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.IrreducibleSubquotients
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.SlopeDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.LocalComponentModel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalBijection (Irr)
open GeneralLinearForms.GodementJacquet (bl)
open GeneralLinearForms.Pairs (Place)

namespace IrreducibleLocalComponents
open LocalBijection hiding lower
open Cuspidal (Eff Irred)
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {m m₁ m₂ : ℕ} {p : Nat.Primes} {t : K →+* PadicAlgCl p}

omit [AdeleTopologyProperties K] in
theorem absDet_eq (h : GLv v m) (x : ℝ) : absDet h x = absPow x (GeneralLinearGroup.det h) := by rw [absPow_ofReal]; rfl

omit [AdeleTopologyProperties K] in
theorem blockDiag_eq_leviEmbedding (a : GLv v m₁) (b : GLv v m₂) : bl a b = bd rfl (a, b) := Units.ext (by simp [bl, bd_val, blockMatrix₂, blockIndexEquiv₂])

theorem isJacquet {τ : Irr v (m₁ + m₂)} {σ σ'} {h : m₂ + m₁ = m₁ + m₂} (H : τ.Embeds h σ' σ) : IsJacquet τ σ σ' := by
  obtain ⟨ℓ, ne, H⟩ := H
  have e g a b y (B : Blocks h (swapUnit v h * g * (swapUnit v h)⁻¹) b a) : ℓ (τ.ρ (swapUnit v h) (τ.ρ g y)) = levi σ' σ b a (ℓ (τ.ρ (swapUnit v h) y)) := by
    simpa using H _ _ _ (τ.ρ (swapUnit v h) y) B
  have s : Function.Surjective (τ.ρ (swapUnit v h)) := fun y => ⟨τ.ρ (swapUnit v h)⁻¹ y, by simp⟩
  refine ⟨(TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ ℓ ∘ₗ τ.ρ (swapUnit v h), (TensorProduct.comm ..).surjective.comp (((s_simple v).onto _ _ _ h _ _ _ ℓ H ne).comp s),
    fun x => LinearMap.ext fun y => ?_, fun a b y => ?_⟩
  · have : lower x ∈ LocalBijection.lower m₁ := mem_lower.2 fun a b c => by
      rw [lower, put, toGL]
      split_ifs with u <;> simp_all [one_apply]
      omega
    simp [e _ 1 1 y (blocks_one_one.2 ((swapUnit_upper h).2 this)), levi]
  · have := e (bl a b) a b y (by rw [blockDiag_eq_leviEmbedding, swapUnit_bd]; exact blocks_bd h b a)
    simp [this, levi_eq, sqrtDelta_eq, modulus, absDet_eq, mul_comm, TensorProduct.map_comm]

abbrev irr {f : Form K} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GLv v f.n) V} {i} (c : IsComponent f π i) : Irr v f.n :=
  ⟨⟨V, π, ((GodementJacquetLocalFactors.free K).1.adm f v V π i c).1⟩, f.pos, c.irr⟩

def inl : Weil t →* CompletionLanglandsSubgroup t := .mk' (fun w => ⟨(w.1, 1), w.2⟩) fun _ _ => Subtype.ext (Prod.ext rfl (mul_one _).symm)
omit [NumberField K] [AdeleTopologyProperties K] in
theorem eff_inl {φ : CompletionLanglandsSubgroup t → ℂ} (h : Eff φ) : Eff (φ ∘ inl) := h.imp fun _ a => a.comp _ ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)

theorem irred (hp : PlaceOf t v) {φ : CompletionLanglandsSubgroup t → ℂ} {y : ℝ} (e : Eff φ) (n : NoMonodromy φ) (h : Irred (nu y * φ)) : Irred (φ ∘ inl) := by
  have s x {θ : CompletionLanglandsSubgroup t → ℂ} (a : Eff θ) z : Eff (Finsupp.single (x : ℝ) θ z) := by
    rw [Finsupp.single_apply]; split_ifs; exacts [a, Cuspidal.eff_zero]
  have := (s_slopes hp).2 (s y e) (s 0 h.1) (by simp [BoundedParameterInverseRoots.nu_zero, -Finsupp.single_mul])
  rw [← (((Finsupp.single_eq_single_iff ..).1 this).resolve_right fun z => Cuspidal.UnitaryCharacterTheory.ne_zero h z.2).2] at h
  obtain ⟨ι, s, c, g, a, b⟩ := h.2
  refine ⟨eff_inl e, ι, s, c, fun i => ⟨(g i).1.1, (g i).2⟩, a, fun x y => (Finset.sum_congr rfl fun i _ => ?_).trans (b (inl x) (inl y))⟩
  simp only [Pi.mul_apply, Pi.star_apply, Function.comp_apply]
  rw [n (inl _) (inl x * g i * inl y) rfl]
end IrreducibleLocalComponents
open IrreducibleLocalComponents LocalBijection

theorem s_inputs (K : Type) [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] : St_inputs K := by
  intro res k fa R ⟨_, A, H⟩
  obtain ⟨H, pl, -⟩ := H K
  have r := (H k).1.parameters.1
  replace res := res K R k r
  refine ⟨fun v m τ => or_iff_not_imp_left.2 fun h => ?_, fun v m τ h => ?_, fun p t v g x τ hp h ⟨π, i, c, e⟩ => ?_, fa, fun n hn φ φ' hφ hφ' v V V' _ _ _ _ π π' i i' p t c c' hp e => ?_⟩
  · obtain ⟨μ, ψ, s⟩ := RankinSelbergComponentFactors.standard v
    obtain ⟨ϖ, hϖ⟩ := exists_unif v
    obtain ⟨L, -⟩ := Pairs.exists_place s hϖ
    simp only [(s_decay L).supercuspidal, not_forall, not_not] at h
    obtain ⟨m₂, c, a, b, h⟩ := h
    obtain ⟨m₁, rfl⟩ := Nat.exists_eq_add_of_le' b.le
    obtain ⟨σ', σ, h, -⟩ := s_jacquet L _ m₂ m₁ (add_comm ..) τ c a (by omega) h
    exact ⟨m₁, m₂, rfl, σ, σ', isJacquet h⟩
  · obtain ⟨p, t, hp⟩ := pl v
    obtain ⟨par, B, G⟩ := res p t v hp
    obtain ⟨-, x, h⟩ := (B.supercuspidal τ).1 h
    obtain ⟨_, φ, hφ, i, c, -⟩ := G.discrete _ ((B.discrete _).2 (B.twist _ _ x (τ.twist_twist _ (continuous_absHom x)) ▸ h))
    refine ⟨φ, hφ, -x, _, i, c, fun g => LinearMap.ext fun y => ?_⟩
    rw [absDet_eq, ofReal_neg, absPow_neg]
    exact (inv_smul_smul₀ (absPow_ne_zero _ _) _).symm
  · obtain ⟨par, B, G⟩ := res p t v hp
    have tw : (irr c).Twist τ (absHom x) := ⟨.refl .., fun g y => by rw [e, absDet_eq]; rfl⟩
    obtain ⟨n, y, h⟩ := G.compatible (irr c) _ ⟨_, _, i, c, rfl⟩ ▸ (B.supercuspidal _).1 ((tw.supercuspidal (continuous_absHom x)).2 h)
    exact ⟨irred hp ⟨_, r.char p t _ _ (ArtinMapAndLocalConstantLaws.has_sat (CuspWhittakerModels.eigen c))⟩ n h, fun g hg => n ⟨g, hg⟩ ⟨(g.1, 1), hg⟩ rfl⟩
  · obtain ⟨par, B, G⟩ := res p t v hp
    exact (B.injective (irr c) (irr c' :)).1 ((G.compatible _ _ ⟨_, _, i, c, rfl⟩).trans ((funext fun g : CompletionLanglandsSubgroup t => e g g.2).trans (G.compatible (irr c') _ ⟨_, _, i', c', rfl⟩).symm))

end GeneralLinearForms.Deligne
