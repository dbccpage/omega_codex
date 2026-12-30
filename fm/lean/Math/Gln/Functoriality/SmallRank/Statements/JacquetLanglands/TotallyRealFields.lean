import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.HolomorphicFormsSubspace
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConvolutionOperators
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.ParallelWeightTwo
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.OneDimensionalConstituents
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Gln.Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.IteratedIntegration
section
open NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace QuaternionJacquetLanglands
def ForAllQuaternionDegreeGtOne (P : ∀ (F : Type) [Field F] [NumberField F], Quat F → Prop) : Prop :=
  ForAllTotallyRealQuaternion fun F _ _ Q => 1 < Module.finrank ℚ F → P F Q
def GlobalJacquetLanglands : Prop := ForAllQuaternionDegreeGtOne fun _ _ _ Q => ∀ σ, Const Q.Γ σ → ¬ FactorsThroughDet σ → ∃ π, IsJacquetLanglandsTransfer σ π
def JacquetLanglandsIso : Prop := ForAllQuaternionDegreeGtOne fun F _ _ Q => ∀ π : Cusp F (Fin 2), IsWeightTwo π → ∃ σ, Const Q.Γ σ ∧ ¬ FactorsThroughDet σ ∧ IsJacquetLanglandsTransfer σ π
def QuaternionMultiplicityOne : Prop := ForAllQuaternionDegreeGtOne fun _ _ _ Q => ∀ σ σ', Const Q.Γ σ → Const Q.Γ σ' → ¬ FactorsThroughDet σ →
  (∀ᶠ v in cofinite, ∃ ρ, Loc σ v ρ ∧ Loc σ' v ρ) → σ = σ'
theorem GlobalJacquetLanglands.gj (h : GlobalJacquetLanglands) : QuaternionToGL2Transfer := fun F _ _ Q d => h F Q d
theorem JacquetLanglandsIso.ji (h : JacquetLanglandsIso) : GL2ToQuaternionTransfer := fun F _ _ Q d => h F Q d
theorem QuaternionMultiplicityOne.m1 (h : QuaternionMultiplicityOne) : M1 := fun F _ _ Q d => h F Q d
def DeterminantForms {F : Type} [Field F] [NumberField F] (Q : Quat F) : Submodule ℂ (FiniteAdelicGL2 F → ℂ) :=
  FormsOfOpenLevel Q.Γ ℂ ⊓ Submodule.span ℂ {f | ∀ g g' : FiniteAdelicGL2 F, g.val.det = g'.val.det → f g = f g'}
def JacquetLanglandsIsomorphism : Prop := ForAllQuaternionDegreeGtOne fun F _ _ Q => (∃ T : SHa F →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ), Function.Injective T ∧
    Disjoint (LinearMap.range T) (DeterminantForms Q) ∧ LinearMap.range T ⊔ DeterminantForms Q = FormsOfOpenLevel Q.Γ ℂ ∧
    ∀ (φ φ' : SHa F) h, φ'.1 = SymplecticTransfer.rt (iF F h) φ.1 → T φ' = SymplecticTransfer.rt h (T φ)) ∧
  ∀ (A : FormsOfOpenLevel Q.Γ ℂ →ₗ[ℂ] FormsOfOpenLevel Q.Γ ℂ), (∀ (f f' : FormsOfOpenLevel Q.Γ ℂ) h, f'.1 = SymplecticTransfer.rt h f.1 → (A f').1 = SymplecticTransfer.rt h (A f).1) →
    ∀ W : Submodule ℂ (FiniteAdelicGL2 F → ℂ), (∀ f ∈ W, ∀ h, SymplecticTransfer.rt h f ∈ W) → ∀ f : FormsOfOpenLevel Q.Γ ℂ, f.1 ∈ W → (A f).1 ∈ W
end QuaternionJacquetLanglands
end
end
section
open AutomorphicRepresentationsGL (Cusp)
namespace QuaternionJacquetLanglands
def UnitaryCentralCharacter : Prop := ForAllTotallyReal fun F _ _ => ∀ π : Cusp F (Fin 2), IsWeightTwo π → ∀ v α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α → ‖α 0 * α 1‖ = 1
end QuaternionJacquetLanglands
end
section
open scoped Classical
open AutomorphicComparison (Rp)
noncomputable section
namespace QuaternionJacquetLanglands.CorrespondenceIsomorphism
section gen
variable {G H H' : Type} [Group G] [Group H] [Group H'] (i : G →* H) (i' : G →* H')
def IsRightTranslationStable₂ (W : Submodule ℂ (H → ℂ)) : Prop := ∀ g, ∀ f ∈ W, SymplecticTransfer.rt (i g) f ∈ W
def IsMinimalStableSubspace₂ (W : Submodule ℂ (H → ℂ)) : Prop := W ≠ ⊥ ∧ IsRightTranslationStable₂ i W ∧ ∀ W' ≤ W, IsRightTranslationStable₂ i W' → W' = ⊥ ∨ W' = W
def IsNonzeroEquivariantMap (e : (H → ℂ) →ₗ[ℂ] (H' → ℂ)) (W : Submodule ℂ (H → ℂ)) (W' : Submodule ℂ (H' → ℂ)) : Prop :=
  (∀ x ∈ W, e x ∈ W') ∧ (∃ x ∈ W, e x ≠ 0) ∧ ∀ g, ∀ x ∈ W, e (SymplecticTransfer.rt (i g) x) = SymplecticTransfer.rt (i' g) (e x)
def Iso (W : Submodule ℂ (H → ℂ)) (W' : Submodule ℂ (H' → ℂ)) : Prop := ∃ e, IsNonzeroEquivariantMap i i' e W W'
variable {i i'}
theorem rightTranslation_add (h : H) (a b : H → ℂ) : SymplecticTransfer.rt h (a + b) = SymplecticTransfer.rt h a + SymplecticTransfer.rt h b := rfl
theorem rightTranslation_smul (h : H) (c : ℂ) (a : H → ℂ) : SymplecticTransfer.rt h (c • a) = c • SymplecticTransfer.rt h a := rfl
theorem rightTranslation_zero (h : H) : SymplecticTransfer.rt h (0 : H → ℂ) = 0 := rfl
def rtL (h : H) : (H → ℂ) →ₗ[ℂ] (H → ℂ) := ⟨⟨SymplecticTransfer.rt h, rightTranslation_add h⟩, rightTranslation_smul h⟩
theorem isRightTranslationStable_inf {W W' : Submodule ℂ (H → ℂ)} (a : IsRightTranslationStable₂ i W) (b : IsRightTranslationStable₂ i W') : IsRightTranslationStable₂ i (W ⊓ W') :=
  fun g f hf => ⟨a g f hf.1, b g f hf.2⟩
theorem isRightTranslationStable_sup {W W' : Submodule ℂ (H → ℂ)} (a : IsRightTranslationStable₂ i W) (b : IsRightTranslationStable₂ i W') : IsRightTranslationStable₂ i (W ⊔ W') := fun g => by
  have : W ⊔ W' ≤ (W ⊔ W').comap (rtL (i g)) := sup_le (fun x hx => (le_sup_left : W ≤ W ⊔ W') (a g x hx))
    (fun x hx => (le_sup_right : W' ≤ W ⊔ W') (b g x hx))
  exact this
theorem isRightTranslationStable_sSup {S : Set (Submodule ℂ (H → ℂ))} (h : ∀ W ∈ S, IsRightTranslationStable₂ i W) : IsRightTranslationStable₂ i (sSup S) := fun g => by
  have : sSup S ≤ (sSup S).comap (rtL (i g)) := sSup_le fun W hW x hx => (le_sSup hW : W ≤ sSup S) (h W hW g x hx)
  exact this
theorem inj_on {W : Submodule ℂ (H → ℂ)} {W' : Submodule ℂ (H' → ℂ)} {e} (hW : IsMinimalStableSubspace₂ i W) (he : IsNonzeroEquivariantMap i i' e W W')
    {x : H → ℂ} (hx : x ∈ W) (h : e x = 0) : x = 0 := by
  obtain ⟨-, ⟨x0, m0, n0⟩, c⟩ := he
  have st : IsRightTranslationStable₂ i (W ⊓ LinearMap.ker e) := fun g f hf => ⟨hW.2.1 g f hf.1, by
    rw [SetLike.mem_coe, LinearMap.mem_ker, c g f hf.1, LinearMap.mem_ker.1 hf.2]; exact rightTranslation_zero _⟩
  rcases hW.2.2 _ inf_le_left st with e0 | e0
  · have : x ∈ W ⊓ LinearMap.ker e := ⟨hx, h⟩
    rw [e0] at this; simpa using this
  · have : x0 ∈ W ⊓ LinearMap.ker e := by rw [e0]; exact m0
    exact absurd this.2 n0
theorem map_min {W : Submodule ℂ (H → ℂ)} {W' : Submodule ℂ (H' → ℂ)} {e} (hW : IsMinimalStableSubspace₂ i W) (he : IsNonzeroEquivariantMap i i' e W W') :
    IsMinimalStableSubspace₂ i' (W.map e) := by
  obtain ⟨m, ⟨x0, m0, n0⟩, c⟩ := id he
  refine ⟨fun h => n0 ?_, ?_, fun W'' hle st => ?_⟩
  · have : e x0 ∈ W.map e := ⟨x0, m0, rfl⟩
    rw [h] at this; simpa using this
  · rintro g f ⟨x, hx, rfl⟩; exact ⟨_, hW.2.1 g x hx, c g x hx⟩
  · have s0 : IsRightTranslationStable₂ i (W ⊓ W''.comap e) := fun g f hf => ⟨hW.2.1 g f hf.1, by
      show e _ ∈ W''; rw [c g f hf.1]; exact st g _ hf.2⟩
    rcases hW.2.2 _ inf_le_left s0 with e0 | e0
    · left; rw [eq_bot_iff]; intro y hy
      obtain ⟨x, hx, rfl⟩ := hle hy
      have : x ∈ W ⊓ W''.comap e := ⟨hx, hy⟩
      rw [e0] at this; simp [(Submodule.mem_bot ℂ).1 this]
    · right; refine le_antisymm hle ?_
      rintro y ⟨x, hx, rfl⟩
      have : x ∈ W ⊓ W''.comap e := by rw [e0]; exact hx
      exact this.2
theorem map_eq {W : Submodule ℂ (H → ℂ)} {W' : Submodule ℂ (H' → ℂ)} {e} (hW : IsMinimalStableSubspace₂ i W) (hW' : IsMinimalStableSubspace₂ i' W')
    (he : IsNonzeroEquivariantMap i i' e W W') : W.map e = W' := by
  have h := map_min hW he
  rcases hW'.2.2 _ (by rintro _ ⟨x, hx, rfl⟩; exact he.1 x hx) h.2.1 with e0 | e0
  · exact absurd e0 h.1
  · exact e0
theorem disj_step {σ P τ : Submodule ℂ (H → ℂ)} (hσ : IsMinimalStableSubspace₂ i σ) (hP : IsRightTranslationStable₂ i P) (hτ : IsMinimalStableSubspace₂ i τ) (hd : Disjoint σ P)
    (hn : ¬ Iso i i σ τ) : Disjoint σ (P ⊔ τ) := by
  by_contra hnd
  have hle : σ ≤ P ⊔ τ := by
    rcases hσ.2.2 (σ ⊓ (P ⊔ τ)) inf_le_left (isRightTranslationStable_inf hσ.2.1 (isRightTranslationStable_sup hP hτ.2.1)) with e0 | e0
    · exact absurd (disjoint_iff.2 e0) hnd
    · exact inf_eq_left.1 e0
  have hτP : Disjoint τ P := by
    rcases hτ.2.2 (τ ⊓ P) inf_le_left (isRightTranslationStable_inf hτ.2.1 hP) with e0 | e0
    · exact disjoint_iff.2 e0
    · have h1 : σ ≤ P := by rwa [sup_eq_left.2 (inf_eq_left.1 e0)] at hle
      exact absurd (eq_bot_iff.2 (hd le_rfl h1)) hσ.1
  have hk : LinearMap.ker (P.mkQ ∘ₗ τ.subtype) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : (x : H → ℂ) ∈ P := by simpa using hx
    exact Subtype.ext ((Submodule.disjoint_def.1 hτP) _ x.2 h1)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  let p : (H → ℂ) →ₗ[ℂ] (H → ℂ) := τ.subtype ∘ₗ r ∘ₗ P.mkQ
  have p0 : ∀ x ∈ P, p x = 0 := fun x hx => by
    have : P.mkQ x = 0 := by simpa using hx
    simp [p, this]
  have p1 : ∀ x ∈ τ, p x = x := fun x hx => by
    have := LinearMap.congr_fun hr ⟨x, hx⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at this
    show ((r (P.mkQ x) : τ) : H → ℂ) = x
    rw [this]
  have p2 : ∀ a ∈ P, ∀ b ∈ τ, p (a + b) = b := fun a ha b hb => by rw [map_add, p0 a ha, p1 b hb, zero_add]
  refine hn ⟨p, fun x _ => (r _).2, ?_, fun g x hx => ?_⟩
  · obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ.1
    refine ⟨x, hx, fun h => x0 ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hx)
    rw [p2 a ha b hb] at h
    subst h
    rw [add_zero] at hx ⊢
    exact (Submodule.disjoint_def.1 hd) _ hx ha
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hx)
    rw [p2 a ha b hb, rightTranslation_add, p2 _ (hP g a ha) _ (hτ.2.1 g b hb)]
theorem iso_of_le {σ : Submodule ℂ (H → ℂ)} {S : Set (Submodule ℂ (H → ℂ))} (hσ : IsMinimalStableSubspace₂ i σ) (hS : ∀ τ ∈ S, IsMinimalStableSubspace₂ i τ)
    (hle : σ ≤ sSup S) : ∃ τ ∈ S, Iso i i σ τ := by
  by_contra hn
  simp only [not_exists, not_and] at hn
  have key : ∀ s : Finset (Submodule ℂ (H → ℂ)), (s : Set _) ⊆ S → Disjoint σ (s.sup id) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s _ ih =>
      intro hs
      have h1 : (s : Set _) ⊆ S := fun x hx => hs (by simp [Finset.mem_coe.1 hx])
      have h2 : a ∈ S := hs (by simp)
      have h3 : IsRightTranslationStable₂ i (s.sup id) := by
        rw [Finset.sup_id_eq_sSup]; exact isRightTranslationStable_sSup fun W hW => (hS W (h1 hW)).2.1
      rw [Finset.sup_insert, sup_comm]
      exact disj_step hσ h3 (hS a h2) (ih h1) (hn a h2)
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hσ.1
  obtain ⟨T, hT, hm⟩ := Submodule.mem_sSup_iff_exists_finset.1 (hle hx)
  rw [← Finset.sup_eq_iSup] at hm
  exact x0 ((Submodule.disjoint_def.1 (key T hT)) x hx hm)
theorem indep {ι : Type} {t : ι → Submodule ℂ (H → ℂ)} (ht : ∀ a, IsMinimalStableSubspace₂ i (t a)) (hn : ∀ a b, Iso i i (t a) (t b) → a = b) :
    iSupIndep t := by
  intro a
  by_contra hnd
  have hs : ⨆ j, ⨆ (_ : j ≠ a), t j = sSup (t '' {j | j ≠ a}) := by rw [sSup_image]; rfl
  rw [hs] at hnd
  have st : IsRightTranslationStable₂ i (sSup (t '' {j | j ≠ a})) := isRightTranslationStable_sSup (by rintro _ ⟨j, -, rfl⟩; exact (ht j).2.1)
  have hle : t a ≤ sSup (t '' {j | j ≠ a}) := by
    rcases (ht a).2.2 _ inf_le_left (isRightTranslationStable_inf (ht a).2.1 st) with e0 | e0
    · exact absurd (disjoint_iff.2 e0) hnd
    · exact inf_eq_left.1 e0
  obtain ⟨_, ⟨j, hj, rfl⟩, h⟩ := iso_of_le (ht a) (by rintro _ ⟨j, -, rfl⟩; exact ht j) hle
  exact hj (hn _ _ h).symm
end gen
section glue
variable {ι V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
theorem glue {t : ι → Submodule ℂ V} {s : ι → Submodule ℂ V'} (ht : iSupIndep t) (hs : iSupIndep s)
    (e : ∀ a, t a ≃ₗ[ℂ] s a) : ∃ T : V →ₗ[ℂ] V', (∀ a (x : t a), T x = e a x) ∧ (∀ x ∈ ⨆ a, t a, T x = 0 → x = 0) ∧
      (⨆ a, t a).map T = ⨆ a, s a := by
  let c1 := DFinsupp.lsum ℕ (M := fun a => t a) fun a => (t a).subtype
  let c2 := DFinsupp.lsum ℕ (M := fun a => s a) fun a => (s a).subtype
  have i1 : Function.Injective c1 := ht.dfinsupp_lsum_injective
  have i2 : Function.Injective c2 := hs.dfinsupp_lsum_injective
  let E := DFinsupp.mapRange.linearEquiv e
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective c1 (LinearMap.ker_eq_bot.2 i1)
  have hr' : ∀ y, r (c1 y) = y := fun y => LinearMap.congr_fun hr y
  let T : V →ₗ[ℂ] V' := c2 ∘ₗ E.toLinearMap ∘ₗ r
  have hT : ∀ y, T (c1 y) = c2 (E y) := fun y => by simp [T, hr']
  have h1 : ∀ a (x : t a), T x = e a x := fun a x => by
    have e1 : c1 (DFinsupp.single a x) = x := by simp [c1]
    rw [← e1, hT]
    simp [c2, E]
  refine ⟨T, h1, fun x hx h => ?_, ?_⟩
  · rw [Submodule.iSup_eq_range_dfinsupp_lsum] at hx
    obtain ⟨y, rfl⟩ := hx
    have h2 := hT y
    have e2 : E y = 0 := i2 (by rw [map_zero, ← h2]; exact h)
    have : y = 0 := E.injective (by rw [e2, map_zero])
    rw [this, map_zero]
  · rw [Submodule.map_iSup]
    refine iSup_congr fun a => le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [show T x = T ((⟨x, hx⟩ : t a) : V) from rfl, h1]; exact (e a _).2
    · intro y hy
      refine ⟨((e a).symm ⟨y, hy⟩ : t a), ((e a).symm ⟨y, hy⟩).2, ?_⟩
      rw [h1]; simp
end glue
section gen2
variable {G H H' : Type} [Group G] [Group H] [Group H'] {i : G →* H} {i' : G →* H'}
theorem iso_equiv {W : Submodule ℂ (H → ℂ)} {W' : Submodule ℂ (H' → ℂ)} {e} (hW : IsMinimalStableSubspace₂ i W) (hW' : IsMinimalStableSubspace₂ i' W')
    (he : IsNonzeroEquivariantMap i i' e W W') : ∃ E : W ≃ₗ[ℂ] W', ∀ x : W, (E x : H' → ℂ) = e x := by
  have b : Function.Bijective (e.restrict he.1) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (inj_on hW he x.2 (congrArg Subtype.val hx)), fun y => ?_⟩
    have : (y : H' → ℂ) ∈ W.map e := by rw [map_eq hW hW' he]; exact y.2
    obtain ⟨x, hx, h⟩ := this
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  exact ⟨LinearEquiv.ofBijective _ b, fun x => rfl⟩
theorem exists_equivariant_iso_iSup {ι : Type} {t : ι → Submodule ℂ (H → ℂ)} {s : ι → Submodule ℂ (H' → ℂ)} (ht : ∀ a, IsMinimalStableSubspace₂ i (t a))
    (hs : ∀ a, IsMinimalStableSubspace₂ i' (s a)) (h : ∀ a, Iso i i' (t a) (s a)) (nt : ∀ a b, Iso i i (t a) (t b) → a = b)
    (ns : ∀ a b, Iso i' i' (s a) (s b) → a = b) : ∃ T : (H → ℂ) →ₗ[ℂ] (H' → ℂ), (∀ x ∈ ⨆ a, t a, T x = 0 → x = 0) ∧
      (⨆ a, t a).map T = ⨆ a, s a ∧ ∀ g, ∀ x ∈ ⨆ a, t a, T (SymplecticTransfer.rt (i g) x) = SymplecticTransfer.rt (i' g) (T x) := by
  choose e he using h
  choose E hE using fun a => iso_equiv (ht a) (hs a) (he a)
  obtain ⟨T, h1, h2, h3⟩ := glue (indep ht nt) (indep hs ns) E
  refine ⟨T, h2, h3, fun g x hx => ?_⟩
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    have e1 := h1 a ⟨x, hx⟩
    have e2 := h1 a ⟨_, (ht a).2.1 g x hx⟩
    simp only [hE] at e1 e2
    rw [e2, e1]; exact (he a).2.2 g x hx
  | zero => rw [rightTranslation_zero, map_zero]; exact (rightTranslation_zero _).symm
  | add x y _ _ a b => rw [rightTranslation_add, map_add, a, b, map_add]; rfl
theorem iso_range_of_RIso {ρ ρ' : Rp G} {j : ρ.Y →ₗ[ℂ] (H → ℂ)} {j' : ρ'.Y →ₗ[ℂ] (H' → ℂ)} (hj : Function.Injective j)
    (hj' : Function.Injective j') (e1 : ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (i g) (j y))
    (e2 : ∀ g y, j' (ρ'.π g y) = SymplecticTransfer.rt (i' g) (j' y)) {W : Submodule ℂ (H → ℂ)} {W' : Submodule ℂ (H' → ℂ)}
    (r : LinearMap.range j = W) (r' : LinearMap.range j' = W') (h0 : W ≠ ⊥) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') : Iso i i' W W' := by
  obtain ⟨ε, he⟩ := h
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective j (LinearMap.ker_eq_bot.2 hj)
  have hl' : ∀ y, l (j y) = y := fun y => LinearMap.congr_fun hl y
  subst r r'
  refine ⟨j' ∘ₗ ε.toLinearMap ∘ₗ l, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩; exact ⟨_, by simp [hl']; rfl⟩
  · obtain ⟨x, ⟨y, rfl⟩, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    refine ⟨_, ⟨y, rfl⟩, fun h => x0 ?_⟩
    simp only [LinearMap.comp_apply, hl', LinearEquiv.coe_coe] at h
    have : y = 0 := ε.injective (hj' (by simpa using h))
    simp [this]
  · rintro g _ ⟨y, rfl⟩
    rw [← e1]
    simp only [LinearMap.comp_apply, hl', LinearEquiv.coe_coe, he, e2]
theorem has_map {K : Type} [Group K] {κ : K →* G} {a : K →* H} {b : K →* H'} (ha : ∀ g, a g = i (κ g))
    (hb : ∀ g, b g = i' (κ g)) {ρ : Rp K} {W : Submodule ℂ (H → ℂ)} {W' : Submodule ℂ (H' → ℂ)} {e}
    (hW : IsMinimalStableSubspace₂ i W) (he : IsNonzeroEquivariantMap i i' e W W') (h : Has a W ρ) : Has b W' ρ := by
  obtain ⟨k, k0, km, ke⟩ := h
  refine ⟨e ∘ₗ k, fun h0 => k0 (LinearMap.ext fun y => inj_on hW he (km y) (LinearMap.congr_fun h0 y)), fun y => he.1 _ (km y),
    fun g y => ?_⟩
  simp only [LinearMap.comp_apply, ke, ha, hb]
  exact he.2.2 _ _ (km y)
end gen2
end QuaternionJacquetLanglands.CorrespondenceIsomorphism
end
end
section
open scoped Classical
open Filter NumberField
set_option linter.unusedSectionVars false
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (IsIsomorphicRep Cusp)
noncomputable section
namespace QuaternionJacquetLanglands.CorrespondenceIsomorphism
structure Hy : Prop where
  gj : GlobalJacquetLanglands
  ji : JacquetLanglandsIso
  m1 : QuaternionMultiplicityOne
  hss : HolomorphicFormsSemisimple
  d1 : WeightTwoOfHolomorphic
  d2 : HolomorphicOfWeightTwo
  d3 : HolomorphicConstituents
  ss : FormsAdmissibleSemisimple
  auxCorrespondenceHypothesis : FlG
  smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃
  one : One
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {Q : Quat F}
abbrev idG (F : Type) [Field F] [NumberField F] : FiniteAdelicGL2 F →* FiniteAdelicGL2 F := MonoidHom.id _
theorem isMinimalStableSubspace_of_constituent {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : IsMinimalStableSubspace₂ (idG F) σ := h.2
theorem isMinimalStableSubspace_of_holomorphicConstituent {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH τ) : IsMinimalStableSubspace₂ (iF F) τ := h.2
section hyp
variable (P : Hy)
include P
theorem exists_model_of_holomorphic_constituent {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) : ∃ (τ : Rp (FiniteAdelicGL2 F)) (j : τ.Y →ₗ[ℂ] (AdelicGL2₂ F → ℂ)),
    Function.Injective j ∧ LinearMap.range j = π.1 ⊓ SHa F ∧ (∀ g y, j (τ.π g y) = SymplecticTransfer.rt (iF F g) (j y)) ∧
    τ.Good ∧ SymplecticTransfer.Admis τ.π ∧ ∀ (w : Pl F) (ρ : Rp (GLv (Fin 2) w)), ρ.Good →
      Has ((iF F).comp (localToFiniteAdelicGL2 w)) (π.1 ⊓ SHa F) ρ → IsLocalComponentOfRep τ w ρ := by
  obtain ⟨hc, -⟩ := (P.d3 F).2.1 π ne
  obtain ⟨τ, j, i, r, e, g, a⟩ := (P.hss F).2.2.2.2 _ hc
  refine ⟨τ, j, i, r, e, g, a, fun w ρ hg hh => HolomorphicFormsSubspace.localComponent_iff_top.2 ?_⟩
  obtain ⟨_, k, k0, -, ke⟩ := HolomorphicFormsSubspace.localComponent_comap_of_has i e (le_of_eq r.symm) (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) hg hh
  exact ⟨hg, k, k0, fun _ => trivial, ke⟩
theorem pi_uniq {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hg : ρ.Good)
    (hh : Has ((iF F).comp (localToFiniteAdelicGL2 w)) (π.1 ⊓ SHa F) ρ) : IsIsomorphicRep ρ (π.loc w) := by
  obtain ⟨τ, j, -, -, -, g, a, hl⟩ := exists_model_of_holomorphic_constituent P ne
  obtain ⟨-, h2⟩ := (P.d3 F).2.1 π ne
  exact ((P.auxCorrespondenceHypothesis F τ g a).2.1 w ρ (hl w ρ hg hh)).2.2.1 _ (hl w _ (h2 w).1 (h2 w).2)
theorem loc_uniq {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) {w : Pl F} {ρ ρ' : Rp (GLv (Fin 2) w)}
    (a : Loc σ w ρ) (b : Loc σ w ρ') : IsIsomorphicRep ρ ρ' := by
  obtain ⟨⟨τ, j, -, hg, hA, -, hl⟩, -⟩ := (P.ss F Q).2.2.2 σ h
  exact ((P.auxCorrespondenceHypothesis F τ hg hA).2.1 w ρ ((hl w ρ).1 a)).2.2.1 ρ' ((hl w ρ').1 b)
theorem comps {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : ∃ ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w), ∀ w, Loc σ w (ρ w) := by
  obtain ⟨⟨τ, j, -, hg, hA, -, hl⟩, -⟩ := (P.ss F Q).2.2.2 σ h
  obtain ⟨⟨ρ, h1, -⟩, -⟩ := P.auxCorrespondenceHypothesis F τ hg hA
  exact ⟨ρ, fun w => (hl w _).2 (h1 w)⟩
theorem isWeightTwo_of_inf_ne_bot {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) : IsWeightTwo π := by
  obtain ⟨φ, hφ, φ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨K, -, hK⟩ := ((P.hss F).2.1 φ).1 hφ.2
  exact P.d1 F π φ (HolomorphicFormsSubspace.holomorphic_of_mem_holomorphicForms hK) φ0 hφ.1
theorem link {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {π : Cusp F (Fin 2)} (hσ : Const Q.Γ σ) (hJ : ∀ v, Loc σ v (π.loc v))
    (ne : π.1 ⊓ SHa F ≠ ⊥) : Iso (iF F) (idG F) (π.1 ⊓ SHa F) σ := by
  obtain ⟨τ, j, ij, rj, ej, g, a, hl⟩ := exists_model_of_holomorphic_constituent P ne
  obtain ⟨-, h2⟩ := (P.d3 F).2.1 π ne
  obtain ⟨⟨τ', j', ⟨ij', rj', ej'⟩, hg, hA, -, hl'⟩, -⟩ := (P.ss F Q).2.2.2 σ hσ
  have l1 : ∀ w, IsLocalComponentOfRep τ w (π.loc w) := fun w => hl w (π.loc w) (h2 w).1 (h2 w).2
  have l2 : ∀ w, IsLocalComponentOfRep τ' w (π.loc w) := fun w => (hl' w (π.loc w)).1 (hJ w)
  have : IsIsomorphicRep τ τ' := ((P.auxCorrespondenceHypothesis F τ g a).2.2 (fun w => π.loc w) l1).2 τ' hg hA l2
  have ej2 : ∀ g y, j' (τ'.π g y) = SymplecticTransfer.rt (idG F g) (j' y) := ej'
  exact iso_range_of_RIso (i := iF F) (i' := idG F) ij ij' ej ej2 rj rj' ne this
theorem iso_pi {π π' : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) (ne' : π'.1 ⊓ SHa F ≠ ⊥)
    (h : Iso (iF F) (iF F) (π.1 ⊓ SHa F) (π'.1 ⊓ SHa F)) : π = π' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨hc, hl⟩ := (P.d3 F).2.1 π ne
  exact P.smo F 2 π π' (Eventually.of_forall fun w => pi_uniq P ne' (hl w).1
    (has_map (κ := localToFiniteAdelicGL2 w) (fun _ => rfl) (fun _ => rfl) (isMinimalStableSubspace_of_holomorphicConstituent hc) he (hl w).2))
theorem const_iso (hf : 1 < Module.finrank ℚ F) {σ σ' : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (h' : Const Q.Γ σ')
    (h0 : ¬ FactorsThroughDet σ) (hi : Iso (idG F) (idG F) σ σ') : σ = σ' := by
  obtain ⟨e, he⟩ := hi
  obtain ⟨ρ, hρ⟩ := comps P h
  exact P.m1 F Q hf σ σ' h h' h0 (Eventually.of_forall fun w => ⟨ρ w, hρ w, (hρ w).1,
    has_map (κ := localToFiniteAdelicGL2 w) (i := idG F) (i' := idG F) (fun _ => rfl) (fun _ => rfl) (isMinimalStableSubspace_of_constituent h) he (hρ w).2⟩)
end hyp
end QuaternionJacquetLanglands.CorrespondenceIsomorphism
end
end
section
open scoped Classical
open Filter NumberField
set_option linter.unusedSectionVars false
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (IsIsomorphicRep Cusp)
noncomputable section
namespace QuaternionJacquetLanglands.CorrespondenceIsomorphism
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem sb_SF (Q : Quat F) : IsRightTranslationStable₂ (idG F) (FormsOfOpenLevel Q.Γ ℂ) := fun g _ hf => QuaternionInnerProduct.rt_mem_SF_complex Q.Γ hf g
variable (F) in
def FX : Submodule ℂ (FiniteAdelicGL2 F → ℂ) where
  carrier := {f | ∀ g : FiniteAdelicGL2 F, g.val.det = 1 → SymplecticTransfer.rt g f = f}
  add_mem' ha hb g hg := by rw [rightTranslation_add, ha g hg, hb g hg]
  zero_mem' _ _ := rightTranslation_zero _
  smul_mem' c f hf g hg := by rw [rightTranslation_smul, hf g hg]
theorem inv_det (h : FiniteAdelicGL2 F) : (h⁻¹).val.det * h.val.det = 1 := by
  rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp
theorem sb_FX : IsRightTranslationStable₂ (idG F) (FX F) := fun h f hf g hg => by
  have hd : (h⁻¹ * g * h).val.det = 1 := by
    simp only [Units.val_mul, Matrix.det_mul, hg, mul_one]; exact inv_det h
  funext x
  have e := congrFun (hf (h⁻¹ * g * h) hd) (x * h)
  show f (x * g * idG F h) = f (x * idG F h)
  have e2 : x * h * (h⁻¹ * g * h) = x * g * h := by group
  have e3 : f (x * h * (h⁻¹ * g * h)) = f (x * h) := e
  rw [e2] at e3; exact e3
theorem mem_of_factors_through_det {f : FiniteAdelicGL2 F → ℂ} (hf : ∀ g g' : FiniteAdelicGL2 F, g.val.det = g'.val.det → f g = f g') : f ∈ FX F := fun g hg => by
  funext x
  exact hf (x * g) x (by simp [Matrix.det_mul, hg])
theorem apply_eq_of_det_eq_of_mem {f : FiniteAdelicGL2 F → ℂ} (hf : f ∈ FX F) (g g' : FiniteAdelicGL2 F) (h : g.val.det = g'.val.det) : f g = f g' := by
  have hd : (g'⁻¹ * g).val.det = 1 := by
    simp only [Units.val_mul, Matrix.det_mul, h]; exact inv_det g'
  have e : f (g' * (g'⁻¹ * g)) = f g' := congrFun (hf _ hd) g'
  rwa [mul_inv_cancel_left] at e
theorem oneDimensional_source_of_equivariantMap {σ τ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {e} (hσ : IsMinimalStableSubspace₂ (idG F) σ) (he : IsNonzeroEquivariantMap (idG F) (idG F) e σ τ) (h : FactorsThroughDet τ) :
    FactorsThroughDet σ := fun f hf g hg => by
  have c : e (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (e f) := he.2.2 g f hf
  have m : SymplecticTransfer.rt g f ∈ σ := hσ.2.1 g f hf
  have : SymplecticTransfer.rt g f - f = 0 := inj_on hσ he (sub_mem m hf) (by
    rw [map_sub, sub_eq_zero, c]; exact h _ (he.1 f hf) g hg)
  exact sub_eq_zero.1 this
theorem oneDimensional_target_of_equivariantMap {σ τ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {e} (hσ : IsMinimalStableSubspace₂ (idG F) σ) (hτ : IsMinimalStableSubspace₂ (idG F) τ)
    (he : IsNonzeroEquivariantMap (idG F) (idG F) e σ τ) (h : FactorsThroughDet σ) : FactorsThroughDet τ := by
  rw [← map_eq hσ hτ he]
  rintro _ ⟨x, hx, rfl⟩ g hg
  have c : e (SymplecticTransfer.rt g x) = SymplecticTransfer.rt g (e x) := he.2.2 g x hx
  rw [← c, h x hx g hg]
theorem rightTranslation_heckeCharacterDet (μ : AutomorphicRepresentationsGL.Hecke F) (g : FiniteAdelicGL2 F) : SymplecticTransfer.rt g (chD μ) = chD μ g • chD μ := by
  funext x
  show ((μ.χ (1, Matrix.GeneralLinearGroup.det (x * g)) : ℂˣ) : ℂ) =
    ((μ.χ (1, Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) * ((μ.χ (1, Matrix.GeneralLinearGroup.det x) : ℂˣ) : ℂ)
  have e : ((1, Matrix.GeneralLinearGroup.det (x * g)) : AutomorphicRepresentationsGL.IdeleGroup₃ F) =
      (1, Matrix.GeneralLinearGroup.det g) * (1, Matrix.GeneralLinearGroup.det x) := by
    rw [Prod.mk_mul_mk, one_mul, map_mul, mul_comm]
  rw [e, map_mul, Units.val_mul]
variable (Q : Quat F)
abbrev N0 : Submodule ℂ (FiniteAdelicGL2 F → ℂ) := sSup {σ | Const Q.Γ σ ∧ ¬ FactorsThroughDet σ}
abbrev N1 : Submodule ℂ (FiniteAdelicGL2 F → ℂ) := sSup {σ | Const Q.Γ σ ∧ FactorsThroughDet σ}
variable {Q} (P : Hy)
include P
theorem determinantForms_eq : DeterminantForms Q = N1 Q := by
  apply le_antisymm
  · have h1 : DeterminantForms Q ≤ FormsOfOpenLevel Q.Γ ℂ ⊓ FX F := inf_le_inf_left _ (Submodule.span_le.2 fun f hf => mem_of_factors_through_det hf)
    have st : IsRightTranslationStable₂ (idG F) (FormsOfOpenLevel Q.Γ ℂ ⊓ FX F) := isRightTranslationStable_inf (sb_SF Q) sb_FX
    refine h1.trans (((P.ss F Q).2.2.1 _ inf_le_left st).1.trans (sSup_le fun σ h => le_sSup ⟨h.1, ?_⟩))
    exact fun f hf g hg => (h.2 hf).2 g hg
  · refine sSup_le fun σ h => le_inf h.1.1 fun f hf => Submodule.subset_span fun g g' e => ?_
    exact apply_eq_of_det_eq_of_mem (fun g hg => h.2 f hf g hg) g g' e
theorem sup_eq_formsOfOpenLevel : N0 Q ⊔ N1 Q = FormsOfOpenLevel Q.Γ ℂ := by
  apply le_antisymm
  · exact sup_le (sSup_le fun σ h => h.1.1) (sSup_le fun σ h => h.1.1)
  · refine ((P.ss F Q).2.2.1 _ le_rfl (sb_SF Q)).1.trans (sSup_le fun σ h => ?_)
    by_cases h0 : FactorsThroughDet σ
    · exact (le_sSup ⟨h.1, h0⟩ : σ ≤ N1 Q).trans le_sup_right
    · exact (le_sSup ⟨h.1, h0⟩ : σ ≤ N0 Q).trans le_sup_left
theorem disj : Disjoint (N0 Q) (N1 Q) := by
  by_contra hnd
  have s0 : IsRightTranslationStable₂ (idG F) (N0 Q) := isRightTranslationStable_sSup (i := idG F) fun W h => (isMinimalStableSubspace_of_constituent h.1).2.1
  have s1 : IsRightTranslationStable₂ (idG F) (N1 Q) := isRightTranslationStable_sSup (i := idG F) fun W h => (isMinimalStableSubspace_of_constituent h.1).2.1
  have l0 : N0 Q ≤ FormsOfOpenLevel Q.Γ ℂ := sSup_le fun σ h => h.1.1
  have st : IsRightTranslationStable₂ (idG F) (N0 Q ⊓ N1 Q) := isRightTranslationStable_inf s0 s1
  have hW := ((P.ss F Q).2.2.1 (N0 Q ⊓ N1 Q) (inf_le_left.trans l0) st).1
  have : ∃ σ, Const Q.Γ σ ∧ σ ≤ N0 Q ⊓ N1 Q := by
    by_contra hn
    have e : {σ | Const Q.Γ σ ∧ σ ≤ N0 Q ⊓ N1 Q} = ∅ := Set.eq_empty_of_forall_notMem fun σ h => hn ⟨σ, h⟩
    rw [e, sSup_empty] at hW
    exact hnd (disjoint_iff.2 (eq_bot_iff.2 hW))
  obtain ⟨σ, c, hσ⟩ := this
  obtain ⟨τ0, ⟨c0, n0⟩, e0, he0⟩ := iso_of_le (i := idG F) (isMinimalStableSubspace_of_constituent c) (S := {σ | Const Q.Γ σ ∧ ¬ FactorsThroughDet σ})
    (fun τ h => isMinimalStableSubspace_of_constituent h.1) (hσ.trans inf_le_left)
  obtain ⟨τ1, ⟨c1, n1⟩, e1, he1⟩ := iso_of_le (i := idG F) (isMinimalStableSubspace_of_constituent c) (S := {σ | Const Q.Γ σ ∧ FactorsThroughDet σ})
    (fun τ h => isMinimalStableSubspace_of_constituent h.1) (hσ.trans inf_le_right)
  exact n0 (oneDimensional_target_of_equivariantMap (isMinimalStableSubspace_of_constituent c) (isMinimalStableSubspace_of_constituent c0) he0 (oneDimensional_source_of_equivariantMap (isMinimalStableSubspace_of_constituent c) he1 n1))
theorem clause1 (hf : 1 < Module.finrank ℚ F) : ∃ T : SHa F →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ), Function.Injective T ∧
    Disjoint (LinearMap.range T) (DeterminantForms Q) ∧ LinearMap.range T ⊔ DeterminantForms Q = FormsOfOpenLevel Q.Γ ℂ ∧
    ∀ (φ φ' : SHa F) h, φ'.1 = SymplecticTransfer.rt (iF F h) φ.1 → T φ' = SymplecticTransfer.rt h (T φ) := by
  let ι := {π : Cusp F (Fin 2) // IsWeightTwo π}
  have ne : ∀ a : ι, a.1.1 ⊓ SHa F ≠ ⊥ := fun a => P.d2 F a.1 a.2
  choose s hc h0 hJ using fun a : ι => P.ji F Q hf a.1 a.2
  let t : ι → Submodule ℂ (AdelicGL2₂ F → ℂ) := fun a => a.1.1 ⊓ SHa F
  have mt : ∀ a, IsMinimalStableSubspace₂ (iF F) (t a) := fun a => isMinimalStableSubspace_of_holomorphicConstituent ((P.d3 F).2.1 a.1 (ne a)).1
  have ms : ∀ a, IsMinimalStableSubspace₂ (idG F) (s a) := fun a => isMinimalStableSubspace_of_constituent (hc a)
  have hi : ∀ a, Iso (iF F) (idG F) (t a) (s a) := fun a => link P (hc a) (hJ a).2 (ne a)
  have nt : ∀ a b, Iso (iF F) (iF F) (t a) (t b) → a = b := fun a b h => Subtype.ext (iso_pi P (ne a) (ne b) h)
  have ns : ∀ a b, Iso (idG F) (idG F) (s a) (s b) → a = b := fun a b h => by
    have e : s a = s b := const_iso P hf (hc a) (hc b) (h0 a) h
    refine Subtype.ext (P.smo F 2 _ _ (Eventually.of_forall fun w => loc_uniq P (hc a) ((hJ a).2 w) ?_))
    rw [e]; exact (hJ b).2 w
  obtain ⟨T, i1, i2, i3⟩ := exists_equivariant_iso_iSup mt ms hi nt ns
  have et : ⨆ a, t a = SHa F := by
    refine le_antisymm (iSup_le fun a => inf_le_right) ?_
    refine ((P.hss F).2.2.2.1 (SHa F) le_rfl (P.hss F).1).1.trans (sSup_le fun τ h => ?_)
    obtain ⟨π, e⟩ := (P.d3 F).1 τ h.1
    have n : π.1 ⊓ SHa F ≠ ⊥ := e ▸ h.1.2.1
    rw [e]; exact le_iSup t ⟨π, isWeightTwo_of_inf_ne_bot P n⟩
  have es : ⨆ a, s a = N0 Q := by
    refine le_antisymm (iSup_le fun a => le_sSup ⟨hc a, h0 a⟩) (sSup_le fun σ h => ?_)
    obtain ⟨π, hπ⟩ := P.gj F Q hf σ h.1 h.2
    have e : σ = s ⟨π, hπ.1⟩ := P.m1 F Q hf σ _ h.1 (hc _) h.2
      (Eventually.of_forall fun v => ⟨π.loc v, hπ.2 v, (hJ ⟨π, hπ.1⟩).2 v⟩)
    rw [e]; exact le_iSup s _
  have er : LinearMap.range (T ∘ₗ (SHa F).subtype) = N0 Q := by
    rw [LinearMap.range_comp, Submodule.range_subtype, ← et, i2, es]
  have hφ : ∀ φ : SHa F, φ.1 ∈ ⨆ a, t a := fun φ => by rw [et]; exact φ.2
  refine ⟨T ∘ₗ (SHa F).subtype, (injective_iff_map_eq_zero _).2 fun φ h => Subtype.ext (i1 φ.1 (hφ φ) h), ?_, ?_, ?_⟩
  · rw [er, determinantForms_eq P]; exact disj P
  · rw [er, determinantForms_eq P]; exact sup_eq_formsOfOpenLevel P
  · intro φ φ' h e
    show T φ'.1 = SymplecticTransfer.rt h (T φ.1)
    rw [e]; exact i3 h φ.1 (hφ φ)
theorem clause2 (hf : 1 < Module.finrank ℚ F) (A : FormsOfOpenLevel Q.Γ ℂ →ₗ[ℂ] FormsOfOpenLevel Q.Γ ℂ)
    (hA : ∀ (f f' : FormsOfOpenLevel Q.Γ ℂ) h, f'.1 = SymplecticTransfer.rt h f.1 → (A f').1 = SymplecticTransfer.rt h (A f).1)
    (W : Submodule ℂ (FiniteAdelicGL2 F → ℂ)) (hW : ∀ f ∈ W, ∀ h, SymplecticTransfer.rt h f ∈ W) (f : FormsOfOpenLevel Q.Γ ℂ) (hfW : f.1 ∈ W) : (A f).1 ∈ W := by
  obtain ⟨e, he⟩ := LinearMap.exists_extend ((FormsOfOpenLevel Q.Γ ℂ).subtype ∘ₗ A)
  have he' : ∀ x : FormsOfOpenLevel Q.Γ ℂ, e x.1 = (A x).1 := fun x => LinearMap.congr_fun he x
  have st : ∀ g, ∀ y ∈ FormsOfOpenLevel Q.Γ ℂ, SymplecticTransfer.rt g y ∈ FormsOfOpenLevel Q.Γ ℂ := sb_SF Q
  have key : ∀ σ, Const Q.Γ σ → ∀ x ∈ σ, e x ∈ σ := by
    intro σ c x hx
    by_cases z : ∃ y ∈ σ, e y ≠ 0
    swap
    · have : e x = 0 := by_contra fun h => z ⟨x, hx, h⟩
      rw [this]; exact zero_mem _
    have eq : ∀ g, ∀ y ∈ σ, e (SymplecticTransfer.rt g y) = SymplecticTransfer.rt g (e y) := fun g y hy => by
      have := hA ⟨y, c.1 hy⟩ ⟨SymplecticTransfer.rt g y, st g y (c.1 hy)⟩ g rfl
      rw [← he', ← he'] at this
      exact this
    have ie : IsNonzeroEquivariantMap (idG F) (idG F) e σ (σ.map e) := ⟨fun y hy => ⟨y, hy, rfl⟩, z, eq⟩
    have mm : IsMinimalStableSubspace₂ (idG F) (σ.map e) := map_min (i := idG F) (isMinimalStableSubspace_of_constituent c) ie
    have lf : σ.map e ≤ FormsOfOpenLevel Q.Γ ℂ := by
      rintro _ ⟨y, hy, rfl⟩
      rw [show e y = (A ⟨y, c.1 hy⟩).1 from he' ⟨y, c.1 hy⟩]; exact (A _).2
    have c' : Const Q.Γ (σ.map e) := ⟨lf, mm⟩
    by_cases h0 : FactorsThroughDet σ
    · obtain ⟨μ, -, hs⟩ := ((P.one F Q).2.2 σ c).1 h0
      have cm : chD μ ∈ σ := by rw [hs]; exact Submodule.mem_span_singleton_self _
      have hc : e (chD μ) ∈ σ := by
        rw [hs]
        refine Submodule.mem_span_singleton.2 ⟨e (chD μ) 1, funext fun g => ?_⟩
        have h1 := eq g _ cm
        rw [rightTranslation_heckeCharacterDet, map_smul] at h1
        have h2 : chD μ g * e (chD μ) 1 = e (chD μ) (1 * g) := congrFun h1 1
        rw [one_mul] at h2
        rw [← h2]; exact mul_comm _ _
      rw [hs] at hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul]; exact σ.smul_mem r hc
    · have e1 : σ = σ.map e := const_iso P hf c c' h0 ⟨e, ie⟩
      have : e x ∈ σ.map e := ⟨x, hx, rfl⟩
      rwa [← e1] at this
  have hle := ((P.ss F Q).2.2.1 (W ⊓ FormsOfOpenLevel Q.Γ ℂ) inf_le_right (isRightTranslationStable_inf (i := idG F) (fun g y hy => hW y hy g) (sb_SF Q))).1
  have h3 : W ⊓ FormsOfOpenLevel Q.Γ ℂ ≤ W.comap e := hle.trans (sSup_le fun σ h x hx => (h.2 (key σ h.1 x hx)).1)
  have h4 : e f.1 ∈ W := h3 ⟨hfW, f.2⟩
  rwa [he' f] at h4
omit P
theorem iso_main (gj : GlobalJacquetLanglands) (ji : JacquetLanglandsIso) (m1 : QuaternionMultiplicityOne) (hss : HolomorphicFormsSemisimple) (d1 : WeightTwoOfHolomorphic) (d2 : HolomorphicOfWeightTwo) (d3 : HolomorphicConstituents) (ss : FormsAdmissibleSemisimple) (flg : FlG)
    (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) (one : One) : JacquetLanglandsIsomorphism := by
  intro F _ _ _ Q hf
  have P : Hy := ⟨gj, ji, m1, hss, d1, d2, d3, ss, flg, smo, one⟩
  exact ⟨clause1 P hf, fun A hA W hW f hfW => clause2 P hf A hA W hW f hfW⟩
end QuaternionJacquetLanglands.CorrespondenceIsomorphism
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Quaternion
noncomputable section
namespace QuaternionJacquetLanglands.AdelicQuaternionEmbedding
variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [Algebra F D]
  (e : M.FiniteAdeles F ⊗[F] D ≃ₐ[M.FiniteAdeles F] Matrix (Fin 2) (Fin 2) (M.FiniteAdeles F))
def iota : D →ₐ[F] Matrix (Fin 2) (Fin 2) (M.FiniteAdeles F) :=
  ((e.restrictScalars F).toAlgHom).comp Algebra.TensorProduct.includeRight
theorem iota_apply (d : D) : iota e d = e (1 ⊗ₜ d) := rfl
instance nontrivialFiniteAdeles : Nontrivial (M.FiniteAdeles F) := by
  obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (AutomorphicRepresentationsGL.ev v).domain_nontrivial
include e in
theorem finrank_D : Module.finrank F D = 4 := by
  have h1 : Module.finrank (M.FiniteAdeles F) (M.FiniteAdeles F ⊗[F] D) = Module.finrank F D := Module.finrank_baseChange
  have h2 := e.toLinearEquiv.finrank_eq
  rw [h1] at h2
  rw [h2, Module.finrank_matrix]
  simp
theorem span_top : Submodule.span (M.FiniteAdeles F) (Set.range (iota e)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨t, rfl⟩ := e.surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a d =>
    have : a ⊗ₜ[F] d = a • ((1 : M.FiniteAdeles F) ⊗ₜ[F] d) := by simp [TensorProduct.smul_tmul']
    rw [this, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
def mkQ (hc : Algebra.IsCentral F D) (hψ : ∀ τ : F →+* ℝ, ∃ ψ : D →+* ℍ[ℝ], ∀ a, ψ (algebraMap F D a) = τ a) : Quat F where
  D := D
  central := hc
  dim := finrank_D e
  ι := iota e
  span := span_top e
  φ := fun w => (hψ (AutomorphicRepresentationsGL.reE w)).choose
  φ_alg := fun w a => (hψ (AutomorphicRepresentationsGL.reE w)).choose_spec a
section fix
variable {H : Type} [Group H]
def rightTranslationStabilizer (f : H → ℂ) : Subgroup H where
  carrier := {k | ∀ g, f (g * k) = f g}
  mul_mem' {a b} ha hb g := by rw [← mul_assoc, hb, ha]
  one_mem' g := by simp
  inv_mem' {a} ha g := by
    have := ha (g * a⁻¹)
    rw [inv_mul_cancel_right] at this
    exact this.symm
theorem isOpen_rightTranslationStabilizer [TopologicalSpace H] [ContinuousMul H] {f : H → ℂ} {K : Subgroup H} (hK : IsOpen (K : Set H))
    (h : ∀ k ∈ K, ∀ g, f (g * k) = f g) : IsOpen {k | ∀ g, f (g * k) = f g} :=
  Subgroup.isOpen_mono (H₁ := K) (H₂ := rightTranslationStabilizer f) h hK
end fix
variable (hc : Algebra.IsCentral F D) (hψ : ∀ τ : F →+* ℝ, ∃ ψ : D →+* ℍ[ℝ], ∀ a, ψ (algebraMap F D a) = τ a)
theorem mem_Gam {γ : FiniteAdelicGL2 F} (h : γ ∈ (mkQ e hc hψ).Γ) : ∃ d : D, γ.val = e (1 ⊗ₜ d) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨u.val, rfl⟩
theorem Gam_mem {γ : FiniteAdelicGL2 F} {d : D} (h : γ.val = e (1 ⊗ₜ d)) : γ ∈ (mkQ e hc hψ).Γ := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [TensorProduct.tmul_zero, map_zero] at h
    exact γ.ne_zero h
  refine ⟨(Units.mk0 d hd : D ˣ), Units.ext ?_⟩
  exact h.symm
theorem quaternionForms_eq_formsOfOpenLevel : M.QuaternionicForms e = FormsOfOpenLevel (mkQ e hc hψ).Γ ℂ := by
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup₂_le fun K hK f hf => Submodule.subset_span ⟨?_, ?_⟩)
  · rintro f ⟨hs, hi⟩
    refine Submodule.mem_iSup_of_mem (rightTranslationStabilizer f) (Submodule.mem_iSup_of_mem (show IsOpen ((rightTranslationStabilizer f : Subgroup (FiniteAdelicGL2 F)) : Set (FiniteAdelicGL2 F)) from hs) ?_)
    refine ⟨fun γ h x => ?_, fun k hk x => hk x⟩
    obtain ⟨d, hd⟩ := mem_Gam e hc hψ h
    exact hi d γ hd x
  · exact isOpen_rightTranslationStabilizer (K := K) hK hf.2
  · intro d γ h g
    exact hf.1 γ (Gam_mem e hc hψ h) g
theorem SN_eq_SN_mkQ : M.QuaternionicNormForms e = DeterminantForms (mkQ e hc hψ) := by
  show M.QuaternionicForms e ⊓ _ = FormsOfOpenLevel _ ℂ ⊓ _
  rw [quaternionForms_eq_formsOfOpenLevel e hc hψ]
end QuaternionJacquetLanglands.AdelicQuaternionEmbedding
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (LG opR)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (IsIsomorphicRep Fixes Iw Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
structure Hy : Prop where
  key : KeyProposition
  iwahoriBruhat : SimpleTraceFormula.IwahoriBruhatDecomposition
  soft : SimpleTraceFormula.AdelicGroupProperties
  auxHypothesis : FlG
  smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃
  ss : FormsAdmissibleSemisimple
  bnd : QuaternionSatakeParameters
  hss : HolomorphicFormsSemisimple
  d1 : WeightTwoOfHolomorphic
  d2 : HolomorphicOfWeightTwo
  d3 : HolomorphicConstituents
  one : One
  js : RankinSelbergTheory.JacquetShalikaBound₂
  sha : RankinSelbergTheory.Sha
  ucc : UnitaryCentralCharacter
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
structure Env (Q : Quat F) where
  V₁ : Rp (FiniteAdelicGL2 F)
  V₂ : Rp (FiniteAdelicGL2 F)
  j₁ : V₁.Y →ₗ[ℂ] (AdelicGL2₂ F → ℂ)
  j₂ : V₂.Y →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ)
  ε : ℂ
  hε : ‖ε‖ = 1
  n1 : Nice V₁
  n2 : Nice V₂
  i1 : Function.Injective j₁
  r1 : LinearMap.range j₁ = SHa F
  e1 : ∀ g y, j₁ (V₁.π g y) = SymplecticTransfer.rt (iF F g) (j₁ y)
  m2 : Model (FormsOfOpenLevel Q.Γ ℂ) V₂ j₂
  t : TraceIdentityClause V₁ V₂ ε
variable {Q : Quat F}
theorem three {P : Pl F → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∃ u u' v, u ≠ u' ∧ u ≠ v ∧ u' ≠ v ∧ P u ∧ P u' ∧ P v := by
  have : Infinite (Pl F) := inferInstance
  obtain ⟨a, ha⟩ := h.exists
  obtain ⟨b, hb, hab⟩ := (h.and (eventually_cofinite_ne a)).exists
  obtain ⟨c, hc, hca, hcb⟩ := (h.and ((eventually_cofinite_ne a).and (eventually_cofinite_ne b))).exists
  exact ⟨a, b, c, hab.symm, hca.symm, hcb.symm, ha, hb, hc⟩
section sides
variable (E : Env Q)
theorem min_const {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : IsMinimalStableSubspace (MonoidHom.id (FiniteAdelicGL2 F)) σ := h.2
theorem le_r2 {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : σ ≤ LinearMap.range E.j₂ := by
  rw [E.m2.2.1]; exact h.1
theorem isIrreducibleSubrep_comap_of_constituent {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : IsIrreducibleSubrep E.V₂ (σ.comap E.j₂) :=
  irr_comap (i := MonoidHom.id _) E.m2.1 E.m2.2.2 (le_r2 E h) (min_const h)
theorem const2 {W : Submodule ℂ E.V₂.Y} (h : IsIrreducibleSubrep E.V₂ W) : Const Q.Γ (W.map E.j₂) :=
  ⟨by rw [← E.m2.2.1]; exact LinearMap.map_le_range, irr_map (i := MonoidHom.id _) E.m2.1 E.m2.2.2 h⟩
theorem loc2 {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hl : Loc σ w ρ) :
    IsLocalComponentOfSubrep E.V₂ (σ.comap E.j₂) w ρ :=
  localComponent_comap_of_has (i := MonoidHom.id _) E.m2.1 E.m2.2.2 (le_r2 E h) (ι := localToFiniteAdelicGL2 w) (fun _ => rfl) hl.1 hl.2
theorem localComponent_map_of_isLocalComponentOfSubrep {W : Submodule ℂ E.V₂.Y} {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hl : IsLocalComponentOfSubrep E.V₂ W w ρ) :
    Loc (W.map E.j₂) w ρ :=
  good_and_has_map_of_localComponent (i := MonoidHom.id _) E.m2.1 E.m2.2.2 (ι := localToFiniteAdelicGL2 w) (fun _ => rfl) hl
theorem map_comap2 {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : (σ.comap E.j₂).map E.j₂ = σ := by
  rw [Submodule.map_comap_eq, inf_eq_right.2 (le_r2 E h)]
theorem min_constH {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH τ) : IsMinimalStableSubspace (iF F) τ := h.2
theorem le_r1 {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH τ) : τ ≤ LinearMap.range E.j₁ := by
  rw [E.r1]; exact h.1
theorem isIrreducibleSubrep_comap_of_holomorphicConstituent {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH τ) : IsIrreducibleSubrep E.V₁ (τ.comap E.j₁) :=
  irr_comap E.i1 E.e1 (le_r1 E h) (min_constH h)
theorem constH1 {W : Submodule ℂ E.V₁.Y} (h : IsIrreducibleSubrep E.V₁ W) : ConstH (W.map E.j₁) :=
  ⟨by rw [← E.r1]; exact LinearMap.map_le_range, irr_map E.i1 E.e1 h⟩
end sides
section comps
variable (P : Hy)
include P
theorem loc_uniq {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) {w : Pl F} {ρ ρ' : Rp (GLv (Fin 2) w)}
    (a : Loc σ w ρ) (b : Loc σ w ρ') : IsIsomorphicRep ρ ρ' := by
  obtain ⟨⟨τ, j, -, hg, hA, -, hl⟩, -⟩ := (P.ss F Q).2.2.2 σ h
  exact ((P.auxHypothesis F τ hg hA).2.1 w ρ ((hl w ρ).1 a)).2.2.1 ρ' ((hl w ρ').1 b)
theorem comps {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : ∃ ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w),
    (∀ w, Loc σ w (ρ w)) ∧ (∀ w, SymplecticTransfer.Admis (ρ w).π) ∧ ∀ᶠ w in cofinite, (ρ w).Sph := by
  obtain ⟨⟨τ, j, -, hg, hA, -, hl⟩, -⟩ := (P.ss F Q).2.2.2 σ h
  obtain ⟨⟨ρ, h1, h2⟩, h3, -⟩ := P.auxHypothesis F τ hg hA
  exact ⟨ρ, fun w => (hl w _).2 (h1 w), fun w => (h3 w _ (h1 w)).1, h2⟩
theorem exists_model_of_holomorphic_constituent {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) : ∃ (τ : Rp (FiniteAdelicGL2 F)) (j : τ.Y →ₗ[ℂ] (AdelicGL2₂ F → ℂ)),
    τ.Good ∧ SymplecticTransfer.Admis τ.π ∧ ∀ (w : Pl F) (ρ : Rp (GLv (Fin 2) w)), ρ.Good →
      Has ((iF F).comp (localToFiniteAdelicGL2 w)) (π.1 ⊓ SHa F) ρ → IsLocalComponentOfRep τ w ρ := by
  obtain ⟨hc, -⟩ := (P.d3 F).2.1 π ne
  obtain ⟨τ, j, i, r, e, g, a⟩ := (P.hss F).2.2.2.2 _ hc
  refine ⟨τ, j, g, a, fun w ρ hg hh => localComponent_iff_top.2 ?_⟩
  obtain ⟨_, k, k0, -, ke⟩ := localComponent_comap_of_has i e (le_of_eq r.symm) (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) hg hh
  exact ⟨hg, k, k0, fun _ => trivial, ke⟩
theorem pi_uniq {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hg : ρ.Good)
    (hh : Has ((iF F).comp (localToFiniteAdelicGL2 w)) (π.1 ⊓ SHa F) ρ) : IsIsomorphicRep ρ (π.loc w) := by
  obtain ⟨τ, j, g, a, hl⟩ := exists_model_of_holomorphic_constituent P ne
  obtain ⟨-, h2⟩ := (P.d3 F).2.1 π ne
  exact ((P.auxHypothesis F τ g a).2.1 w ρ (hl w ρ hg hh)).2.2.1 _ (hl w _ (h2 w).1 (h2 w).2)
theorem pi_comps {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) :
    (∀ w, SymplecticTransfer.Admis (π.loc w).π) ∧ ∀ᶠ w in cofinite, (π.loc w).Sph := by
  obtain ⟨τ, j, g, a, hl⟩ := exists_model_of_holomorphic_constituent P ne
  obtain ⟨-, h2⟩ := (P.d3 F).2.1 π ne
  obtain ⟨⟨ρ, h1, h3⟩, h4, -⟩ := P.auxHypothesis F τ g a
  refine ⟨fun w => (h4 w _ (hl w _ (h2 w).1 (h2 w).2)).1, ?_⟩
  filter_upwards [h3] with w hw
  exact sph_iso hw ((h4 w _ (h1 w)).2.2.1 _ (hl w _ (h2 w).1 (h2 w).2))
theorem to_pi (E : Env Q) {u : Pl F} {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)} {W : Submodule ℂ E.V₁.Y} (h : IsIrreducibleSubrep E.V₁ W)
    (hl : ∀ w ≠ u, IsLocalComponentOfSubrep E.V₁ W w (ρ w)) : ∃ π : Cusp F (Fin 2), IsWeightTwo π ∧ W.map E.j₁ = π.1 ⊓ SHa F ∧ π.1 ⊓ SHa F ≠ ⊥ ∧
      ∀ w ≠ u, IsIsomorphicRep (ρ w) (π.loc w) := by
  have hc := constH1 E h
  obtain ⟨π, e⟩ := (P.d3 F).1 _ hc
  have ne : π.1 ⊓ SHa F ≠ ⊥ := e ▸ hc.2.1
  obtain ⟨φ, hφ, φ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨K, -, hK⟩ := ((P.hss F).2.1 φ).1 hφ.2
  refine ⟨π, P.d1 F π φ (holomorphic_of_mem_holomorphicForms hK) φ0 hφ.1, e, ne, fun w hw => ?_⟩
  obtain ⟨g, hh⟩ := good_and_has_map_of_localComponent E.i1 E.e1 (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) (hl w hw)
  exact pi_uniq P ne g (e ▸ hh)
theorem one_place (E : Env Q) {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)}
    (hl : ∀ w, Loc σ w (ρ w)) (hA : ∀ w, SymplecticTransfer.Admis (ρ w).π) (hs : ∀ᶠ w in cofinite, (ρ w).Sph) {u v : Pl F}
    (huv : u ≠ v) (hu : (ρ u).Sph) (hv : (ρ v).Sph) {α : Fin 2 → ℂ} (h1 : AutomorphicRepresentationsGL.HeckeM (ρ v) α)
    (h2 : ‖α 0 * α 1‖ = 1) (h3 : ∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v) :
    ∃ π : Cusp F (Fin 2), IsWeightTwo π ∧ π.1 ⊓ SHa F ≠ ⊥ ∧ ∀ w ≠ u, IsIsomorphicRep (ρ w) (π.loc w) := by
  obtain ⟨n, c1, c2⟩ := step P.key P.iwahoriBruhat P.soft E.hε E.n1 E.n2 E.t huv ρ (fun w _ => ⟨(hl w).1, hA w⟩) hs hv h1 h2 h3
  have pos := cnt_pos c2 (isIrreducibleSubrep_comap_of_constituent E h) (fun w _ => loc2 E h (hl w)) (loc2 E h (hl u)) (fixes_iwahori_of_spherical₂ hu)
  obtain ⟨W, hW, hWl⟩ := cnt_get c1 pos
  obtain ⟨π, a, -, b, c⟩ := to_pi P E hW hWl
  exact ⟨π, a, b, c⟩
theorem exists_jacquetLanglandsTransfer (E : Env Q) {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (h0 : ¬ FactorsThroughDet σ) : ∃ π, IsJacquetLanglandsTransfer σ π := by
  obtain ⟨ρ, hl, hA, hs⟩ := comps P h
  obtain ⟨u, u', v, huu, huv, hu'v, hu, hu', hv⟩ := three hs
  obtain ⟨α, a1, a2, a3⟩ := P.bnd F Q σ v (ρ v) h h0 (hl v) hv
  obtain ⟨π, w1, n1, i1⟩ := one_place P E h hl hA hs huv hu hv a1 a2 a3
  obtain ⟨π', w2, n2, i2⟩ := one_place P E h hl hA hs hu'v hu' hv a1 a2 a3
  have e : π = π' := P.smo F 2 π π' (by
    filter_upwards [eventually_cofinite_ne u, eventually_cofinite_ne u'] with w b1 b2
    exact representationIso_trans (representationIso_symm (i1 w b1)) (i2 w b2))
  subst e
  refine ⟨π, w1, fun w => ⟨((P.d3 F).2.1 π n1).2 w |>.1, ?_⟩⟩
  by_cases hw : w = u
  · subst hw; exact has_iso (hl w).2 (i2 w huu)
  · exact has_iso (hl w).2 (i1 w hw)
end comps
end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (IsIsomorphicRep Fixes Iw Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem det_localEmbedding_eq_one {w : Pl F} (h : GLv (Fin 2) w) (hd : h.val.det = 1) : (localToFiniteAdelicGL2 w h).val.det = 1 := by
  have e : GeneralLinearGroup.det h = 1 := Units.ext hd
  have d := QuaternionJacquetLanglands.OneDimensionalForms.det_localEmbeddingGL2 w h
  rw [e] at d
  have h2 : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w 1).2 = 1 := congrArg Prod.snd (AutomorphicRepresentationsGL.jIH w).map_one
  rw [h2] at d
  exact congrArg Units.val d
theorem det_one_acts_trivially_of_oneDimensional {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : FactorsThroughDet σ) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hl : Loc σ w ρ)
    {g : GLv (Fin 2) w} (hd : g.val.det = 1) (y : ρ.Y) : ρ.π g y = y := by
  obtain ⟨hg, k, k0, km, ke⟩ := hl
  have hk : LinearMap.ker k = ⊥ := (hg.2.2 (LinearMap.ker k) (fun a ξ hξ => by
    rw [LinearMap.mem_ker, ke, LinearMap.mem_ker.1 hξ]; rfl)).resolve_right fun e => k0 (LinearMap.ker_eq_top.1 e)
  apply LinearMap.ker_eq_bot.1 hk
  rw [ke, h (k y) (km y) _ (det_localEmbedding_eq_one g hd)]
theorem covBy_fin_two : (0 : Fin 2) ⋖ 1 ∧ ¬ (0 : Fin 2) ⋖ 0 ∧ ¬ (1 : Fin 2) ⋖ 0 ∧ ¬ (1 : Fin 2) ⋖ 1 :=
  ⟨⟨by decide, fun c h1 h2 => by revert c; decide⟩, fun h => absurd h.lt (by decide),
    fun h => absurd h.lt (by decide), fun h => absurd h.lt (by decide)⟩
theorem supA_nv (w : Pl F) (x : Fv F w) : SymplecticTransfer.supA (nv w x).val = x := by
  obtain ⟨a, b, c, d⟩ := covBy_fin_two
  simp only [SymplecticTransfer.supA, Fin.sum_univ_two]
  rw [if_neg b, if_pos a, if_neg c, if_neg d]
  simp [nv]
theorem localUnipotent_unitriangular₂ (w : Pl F) (x : Fv F w) : SymplecticTransfer.UniT (nv w x) := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp [nv] at h ⊢
theorem det_nv (w : Pl F) (x : Fv F w) : (nv w x).val.det = 1 := by simp [nv, det_fin_two]
theorem not_triv (hS : RankinSelbergTheory.Sha) (π : Cusp F (Fin 2)) {w : Pl F}
    (ht : ∀ g : GLv (Fin 2) w, g.val.det = 1 → ∀ y, (π.loc w).π g y = y) : False := by
  obtain ⟨ψ, c, n⟩ := exists_psi w
  obtain ⟨-, W, ⟨Λ, hΛ, y, rfl⟩, W0⟩ := hS F 2 π w ψ two_pos c n
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 n
  have : ∃ g, Λ ((π.loc w).π g y) ≠ 0 := by
    by_contra hh; exact W0 (funext fun g => by_contra fun h => hh ⟨g, h⟩)
  obtain ⟨g, hg⟩ := this
  have e := hΛ (nv w x) (localUnipotent_unitriangular₂ w x) ((π.loc w).π g y)
  rw [ht _ (det_nv w x), supA_nv] at e
  have h1 : (ψ x : ℂ) = 1 := by
    have : (1 - (ψ x : ℂ)) * Λ ((π.loc w).π g y) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · linear_combination -h
    · exact absurd h hg
  exact hx (Circle.ext (by simpa using h1))
variable {Q : Quat F} (P : Hy)
include P
theorem not_oneDimensional_of_cuspidal_components {s : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {π : Cusp F (Fin 2)} {u : Pl F}
    (hL : ∀ w ≠ u, Loc s w (π.loc w)) : ¬ FactorsThroughDet s := fun h => by
  have : Infinite (Pl F) := inferInstance
  obtain ⟨w, hw⟩ := (eventually_cofinite_ne u).exists
  exact not_triv P.sha π fun g hd y => det_one_acts_trivially_of_oneDimensional h (hL w hw) hd y
theorem not_oneDimensional_of_eventually_common_component {σ σ' : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (h0 : ¬ FactorsThroughDet σ)
    (hc : ∀ᶠ v in cofinite, ∃ ρ, Loc σ v ρ ∧ Loc σ' v ρ) : ¬ FactorsThroughDet σ' := fun h1 => by
  have : Infinite (Pl F) := inferInstance
  obtain ⟨v, ρ, a, b⟩ := hc.exists
  obtain ⟨hg, k, k0, km, ke⟩ := a
  exact k0 (LinearMap.ext fun y => ((P.one F Q).2.2 σ h).2.1 h0 v _ (km y) fun g hd => by
    rw [← ke, det_one_acts_trivially_of_oneDimensional h1 b hd y])
theorem hecke_bound {π : Cusp F (Fin 2)} (hw : IsWeightTwo π) (hs : ∀ᶠ w in cofinite, (π.loc w).Sph)
    (hg : ∀ w, (π.loc w).Good) {v : Pl F} (hv : (π.loc v).Sph) :
    ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ ∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v := by
  have ex : ∀ w, (π.loc w).Sph → ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α := fun w h => RankinSelbergTheory.hecke_ex (hg w) h
  let α' : Pl F → Fin 2 → ℂ := fun w => if h : (π.loc w).Sph then (ex w h).choose else 0
  have hα : ∀ w, (π.loc w).Sph → AutomorphicRepresentationsGL.HeckeM (π.loc w) (α' w) := fun w h => by
    simp only [α', dif_pos h]; exact (ex w h).choose_spec
  let S := (eventually_cofinite.1 hs).toFinset
  have sat : RankinSelbergTheory.Sat π S α' := fun w hw => hα w (by simpa [S] using hw)
  exact ⟨α' v, hα v hv, (P.js F 2 π S α' two_pos hw.1 sat).1 v (by simpa [S] using hv)⟩
theorem exists_jacquetLanglandsTransfer_source_of_isWeightTwo (E : Env Q) {π : Cusp F (Fin 2)} (hw : IsWeightTwo π) : ∃ σ, Const Q.Γ σ ∧ ¬ FactorsThroughDet σ ∧ IsJacquetLanglandsTransfer σ π := by
  have ne := P.d2 F π hw
  obtain ⟨hc, hl⟩ := (P.d3 F).2.1 π ne
  obtain ⟨hA, hs⟩ := pi_comps P ne
  obtain ⟨u, -, v, -, huv, -, hu, -, hv⟩ := three hs
  obtain ⟨α, a1, a3⟩ := hecke_bound P hw hs (fun w => (hl w).1) hv
  obtain ⟨n, c1, c2⟩ := step P.key P.iwahoriBruhat P.soft E.hε E.n1 E.n2 E.t huv (fun w => π.loc w)
    (fun w _ => ⟨(hl w).1, hA w⟩) hs hv a1 (P.ucc F π hw v α a1) a3
  have l1 : ∀ w, IsLocalComponentOfSubrep E.V₁ ((π.1 ⊓ SHa F).comap E.j₁) w (π.loc w) := fun w =>
    localComponent_comap_of_has E.i1 E.e1 (le_r1 E hc) (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) (hl w).1 (hl w).2
  have pos := cnt_pos c1 (isIrreducibleSubrep_comap_of_holomorphicConstituent E hc) (fun w _ => l1 w) (l1 u) (fixes_iwahori_of_spherical₂ hu)
  obtain ⟨W, hW, hWl⟩ := cnt_get c2 pos
  have hσ : Const Q.Γ (W.map E.j₂) := const2 E hW
  have hL : ∀ w ≠ u, Loc (W.map E.j₂) w (π.loc w) := fun w h => localComponent_map_of_isLocalComponentOfSubrep E (hWl w h)
  have h0 : ¬ FactorsThroughDet (W.map E.j₂) := not_oneDimensional_of_cuspidal_components P hL
  obtain ⟨π', hJ⟩ := exists_jacquetLanglandsTransfer P E hσ h0
  have e : π' = π := P.smo F 2 π' π (by
    filter_upwards [eventually_cofinite_ne u] with w hw
    exact loc_uniq P hσ (hJ.2 w) (hL w hw))
  exact ⟨_, hσ, h0, e ▸ hJ⟩
def dI (π : Cusp F (Fin 2)) (u : Pl F) : ℕ :=
  Module.finrank ℂ (Representation.invariants ((π.loc u).π.comp (Iw u 2).subtype))
theorem count_eq_and_pos_of_spherical (E : Env Q) {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) {u : Pl F} (hu : (π.loc u).Sph) {n : ℕ}
    (c : Cnt E.V₁ u (fun w => π.loc w) n) : n = dI π u ∧ 0 < dI π u := by
  obtain ⟨hc, hl⟩ := (P.d3 F).2.1 π ne
  have l1 : ∀ w, IsLocalComponentOfSubrep E.V₁ ((π.1 ⊓ SHa F).comap E.j₁) w (π.loc w) := fun w =>
    localComponent_comap_of_has E.i1 E.e1 (le_r1 E hc) (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) (hl w).1 (hl w).2
  have pos := cnt_pos c (isIrreducibleSubrep_comap_of_holomorphicConstituent E hc) (fun w _ => l1 w) (l1 u) (fixes_iwahori_of_spherical₂ hu)
  obtain ⟨I, _, τ, a, ind, h1, h2, h3, rfl⟩ := c
  have eqτ : ∀ i, (τ i).map E.j₁ = π.1 ⊓ SHa F := fun i => by
    obtain ⟨π', -, e, -, r⟩ := to_pi P E (h1 i).1 (h1 i).2.1
    have : π' = π := P.smo F 2 π' π (by
      filter_upwards [eventually_cofinite_ne u] with w hw
      exact representationIso_symm (r w hw))
    rw [e, this]
  have ia : ∀ i, IsIsomorphicRep (a i) (π.loc u) := fun i => by
    obtain ⟨g, hh⟩ := good_and_has_map_of_localComponent E.i1 E.e1 (ι := (iF F).comp (localToFiniteAdelicGL2 u)) (fun _ => rfl) (h1 i).2.2.1
    exact pi_uniq P ne g (eqτ i ▸ hh)
  have sub : Subsingleton I := ⟨fun i i' => ind.injective (fun i => (h1 i).1.1)
    (Submodule.map_injective_of_injective E.i1 ((eqτ i).trans (eqτ i').symm))⟩
  have : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    simp at pos
  obtain ⟨i⟩ := this
  have e := finrank_iso (Iw u 2) (ia i)
  have e2 := Fintype.sum_subsingleton (fun i => Module.finrank ℂ (Representation.invariants ((a i).π.comp (Iw u 2).subtype))) i
  exact ⟨e2.trans e, lt_of_lt_of_eq (h3 i) e⟩
theorem m1_of (E : Env Q) {σ σ' : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (h' : Const Q.Γ σ') (h0 : ¬ FactorsThroughDet σ)
    (hc : ∀ᶠ v in cofinite, ∃ ρ, Loc σ v ρ ∧ Loc σ' v ρ) : σ = σ' := by
  have h0' : ¬ FactorsThroughDet σ' := not_oneDimensional_of_eventually_common_component P h h0 hc
  obtain ⟨π, hJ⟩ := exists_jacquetLanglandsTransfer P E h h0
  obtain ⟨π', hJ'⟩ := exists_jacquetLanglandsTransfer P E h' h0'
  have e : π = π' := P.smo F 2 π π' (by
    filter_upwards [hc] with v hv
    obtain ⟨ρ, a, b⟩ := hv
    exact representationIso_trans (loc_uniq P h (hJ.2 v) a) (loc_uniq P h' b (hJ'.2 v)))
  subst e
  have ne := P.d2 F π hJ.1
  obtain ⟨hA, hs⟩ := pi_comps P ne
  have hl := ((P.d3 F).2.1 π ne).2
  obtain ⟨u, -, v, -, huv, -, hu, -, hv⟩ := three hs
  obtain ⟨α, a1, a3⟩ := hecke_bound P hJ.1 hs (fun w => (hl w).1) hv
  obtain ⟨n, c1, c2⟩ := step P.key P.iwahoriBruhat P.soft E.hε E.n1 E.n2 E.t huv (fun w => π.loc w)
    (fun w _ => ⟨(hl w).1, hA w⟩) hs hv a1 (P.ucc F π hJ.1 v α a1) a3
  obtain ⟨e1, dpos⟩ := count_eq_and_pos_of_spherical P E ne hu c1
  obtain ⟨I, _, τ, a, ind, g1, g2, g3, e2⟩ := c2
  have ia : ∀ i, IsIsomorphicRep (a i) (π.loc u) := fun i => by
    have hσi := const2 E (g1 i).1
    have hL : ∀ w ≠ u, Loc ((τ i).map E.j₂) w (π.loc w) := fun w hw => localComponent_map_of_isLocalComponentOfSubrep E ((g1 i).2.1 w hw)
    obtain ⟨π₂, hJ₂⟩ := exists_jacquetLanglandsTransfer P E hσi (not_oneDimensional_of_cuspidal_components P hL)
    have e3 : π₂ = π := P.smo F 2 π₂ π (by
      filter_upwards [eventually_cofinite_ne u] with w hw
      exact loc_uniq P hσi (hJ₂.2 w) (hL w hw))
    have := loc_uniq P hσi (localComponent_map_of_isLocalComponentOfSubrep E (g1 i).2.2.1) (hJ₂.2 u)
    rwa [e3] at this
  have sum : n = Fintype.card I * dI π u := by
    rw [e2, Finset.sum_congr rfl fun i _ => finrank_iso (Iw u 2) (ia i)]
    simp [dI]
  have cI : Fintype.card I = 1 :=
    Nat.eq_of_mul_eq_mul_right dpos (by rw [← sum, one_mul, e1])
  obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.1 cI
  have hle : ∀ s : Submodule ℂ (FiniteAdelicGL2 F → ℂ), Const Q.Γ s → (∀ w, Loc s w (π.loc w)) → s.comap E.j₂ = τ i0 := fun s hs hL => by
    have h1 := g2 _ (π.loc u) (isIrreducibleSubrep_comap_of_constituent E hs) (fun w _ => loc2 E hs (hL w)) (loc2 E hs (hL u)) (fixes_iwahori_of_spherical₂ hu)
    have h2 : s.comap E.j₂ ≤ τ i0 := h1.trans (iSup_le fun i => by rw [hi0 i])
    rcases (g1 i0).1.2.2 _ h2 (isIrreducibleSubrep_comap_of_constituent E hs).2.1 with e | e
    · exact absurd e (isIrreducibleSubrep_comap_of_constituent E hs).1
    · exact e
  rw [← map_comap2 E h, ← map_comap2 E h', hle σ h hJ.2, hle σ' h' hJ'.2]
omit P
theorem main (key : KeyProposition) (traceIdentityOnModels_of : TraceIdentityOnModels) (hss : HolomorphicFormsSemisimple) (d1 : WeightTwoOfHolomorphic) (d2 : HolomorphicOfWeightTwo) (d3 : HolomorphicConstituents) (bnd : QuaternionSatakeParameters) (ss : FormsAdmissibleSemisimple) (flg : FlG)
    (one : One) (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) (js : RankinSelbergTheory.JacquetShalikaBound₂) (sha : RankinSelbergTheory.Sha) (ucc : UnitaryCentralCharacter) (iwahoriBruhat : SimpleTraceFormula.IwahoriBruhatDecomposition) (soft : SimpleTraceFormula.AdelicGroupProperties) :
    GlobalJacquetLanglands ∧ JacquetLanglandsIso ∧ QuaternionMultiplicityOne := by
  have P : Hy := ⟨key, iwahoriBruhat, soft, flg, smo, ss, bnd, hss, d1, d2, d3, one, js, sha, ucc⟩
  have env : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : Quat F), 1 < Module.finrank ℚ F →
      Nonempty (Env Q) := fun F _ _ _ Q d => by
    obtain ⟨V₁, V₂, j₁, j₂, ε, a, b, c, d', e, f, g, h⟩ := traceIdentityOnModels_of F d Q
    exact ⟨⟨V₁, V₂, j₁, j₂, ε, a, b, c, d', e, f, g, h⟩⟩
  exact ⟨fun F _ _ _ Q d σ h h0 => let ⟨E⟩ := env F Q d; exists_jacquetLanglandsTransfer P E h h0,
    fun F _ _ _ Q d π hw => let ⟨E⟩ := env F Q d; exists_jacquetLanglandsTransfer_source_of_isWeightTwo P E hw,
    fun F _ _ _ Q d σ σ' h h' h0 hc => let ⟨E⟩ := env F Q d; m1_of P E h h' h0 hc⟩
end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped SimpleTraceFormula
noncomputable section
namespace QuaternionJacquetLanglands.AdelicQuaternionEmbedding
open GT GT.Cus
open AutomorphicRepresentationsGL hiding IsCusp
variable {K : Type} [Field K] [NumberField K] {e : G K ≃ₜ* AdelicGLTwo₄ K} (hE : IsE e)
def AdeleUnipotentRadicalHomeomorph : Ad K ≃ₜ adelicUnipotentRadical K (Fin 2) wt where
  toFun x := ⟨e (n x), n_rad hE x⟩
  invFun u := (e.symm u.1).val 0 1
  left_inv x := by simp [n]
  right_inv u := Subtype.ext (by
    have h : e (e.symm u.1) ∈ adelicUnipotentRadical K (Fin 2) wt := by
      rw [e.apply_symm_apply]; exact u.2
    show e (n _) = _
    rw [← eq_n hE h, e.apply_symm_apply])
  continuous_toFun := (e.continuous.comp n_cont).subtype_mk _
  continuous_invFun := (SymplecticTransfer.gl_entry_cont 0 1).comp (e.symm.continuous.comp continuous_subtype_val)
theorem adeleUnipotentRadicalHomeomorph_add (x y : Ad K) : AdeleUnipotentRadicalHomeomorph hE (x + y) = AdeleUnipotentRadicalHomeomorph hE x * AdeleUnipotentRadicalHomeomorph hE y :=
  Subtype.ext (by
    show e (n (x + y)) = e (n x) * e (n y)
    rw [n_add, map_mul])
theorem sc_gl {R : Type} [CommRing R] (z : Rˣ) (x : GL (Fin 2) R) :
    GeneralLinearGroup.scalar _ z * x = x * GeneralLinearGroup.scalar _ z :=
  Units.ext (Matrix.scalar_commute (z : R) (fun _ => Commute.all _ _) x.val).eq
theorem sc_comm (z : IdeleGroup₃ K) (g : AdelicGLTwo₄ K) : scA z * g = g * scA z :=
  Prod.ext (Prod.ext (funext fun _ => sc_gl _ _) (funext fun _ => sc_gl _ _)) (sc_gl _ _)
theorem gam_mem (c : ℝ) {g : AdelicGLTwo₄ K} (h : g ∈ SimpleTraceFormula.Gam K 2 c) : ∃ (γ : GL (Fin 2) K) (k : ℤ), g = rationalToAdelicGL₄ K _ γ * scA (aI c) ^ k := by
  have : (Subgroup.zpowers (scA (aI c) : AdelicGLTwo₄ K)).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hn
    have := ((show Commute (scA (aI c) : AdelicGLTwo₄ K) g from sc_comm _ g).zpow_left k).eq
    rw [← this, mul_inv_cancel_right]
    exact hn⟩
  rw [← SetLike.mem_coe, SimpleTraceFormula.Gam, Subgroup.mul_normal] at h
  obtain ⟨_, ⟨γ, rfl⟩, _, h, rfl⟩ := h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  exact ⟨γ, k, rfl⟩
def pf : AdelicGLTwo₄ K →* GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := MonoidHom.snd _ _
def pr (w : RP K) : AdelicGLTwo₄ K →* GL (Fin 2) ℝ :=
  (Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
theorem pf_s (c : ℝ) : pf (scA (aI c) : AdelicGLTwo₄ K) = 1 := by
  show GeneralLinearGroup.scalar (Fin 2) (1 : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) = 1
  exact map_one _
theorem realComponent_scalar_eq_scalar_exp (w : RP K) (c : ℝ) :
    pr w (scA (aI c) : AdelicGLTwo₄ K) = GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (Real.exp c) (Real.exp_ne_zero c)) := rfl
include hE in
theorem key [IsTotallyReal K] (a : Ad K) (γ : GL (Fin 2) K) (k : ℤ)
    (h : e (n a) = rationalToAdelicGL₄ K _ γ * scA (aI (Real.log 2)) ^ k) : k = 0 := by
  have h2 := congrArg pf h
  rw [map_mul, map_zpow, pf_s, _root_.one_zpow, mul_one] at h2
  obtain ⟨b, h3⟩ : ∃ b : AutomorphicRepresentationsGL.FiniteAdeles₄ K, n b = GeneralLinearGroup.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) γ :=
    ⟨_, (map_n (RingHom.snd (InfiniteAdeleRing K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) a).symm.trans (((hE _).2.2).symm.trans h2)⟩
  have h00 : algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (γ.val 0 0) = 1 := by
    have := congrArg (fun g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => g.val 0 0) h3
    simpa [n] using this.symm
  have g00 : γ.val 0 0 = 1 := (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).injective (by rw [h00, map_one])
  have h10 : algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (γ.val 1 0) = 0 := by
    have := congrArg (fun g : GL (Fin 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) => g.val 1 0) h3
    simpa [n] using this.symm
  have g10 : γ.val 1 0 = 0 := (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)).injective (by rw [h10, map_zero])
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  let w' : RP K := ⟨w, IsTotallyReal.isReal w⟩
  have h1 := congrArg (pr w') h
  rw [map_mul, map_zpow, realComponent_scalar_eq_scalar_exp, ← map_zpow] at h1
  obtain ⟨b', h4⟩ : ∃ b' : ℝ, n b' = GeneralLinearGroup.map (reE w') γ *
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (Real.exp (Real.log 2)) (Real.exp_ne_zero _) ^ k) :=
    ⟨_, (map_n ((ringEquivRealOfIsReal w'.2).toRingHom.comp (evI w'.1)) a).symm.trans (((hE _).1 w').symm.trans h1)⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝˣ, u = Units.mk0 (Real.exp (Real.log 2)) (Real.exp_ne_zero _) ^ k := ⟨_, rfl⟩
  rw [← hu] at h4
  have hv : (u : ℝ) = 2 ^ k := by
    rw [hu, Units.val_zpow_eq_zpow_val, Units.val_mk0, Real.exp_log two_pos]
  have h5 := congrArg (fun g : GL (Fin 2) ℝ => g.val 0 0) h4
  simp [n, g00, Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.scalar] at h5
  rw [← h5] at hv
  exact zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num) (by simpa using hv.symm)
include hE in
theorem mem_principalSubgroup_iff_unipotent_mem_lattice [IsTotallyReal K] (a : Ad K) :
    a ∈ AdeleRing.principalSubgroup (𝓞 K) K ↔ AdeleUnipotentRadicalHomeomorph hE a ∈ (ΓA K).subgroupOf (adelicUnipotentRadical K (Fin 2) wt) := by
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨b, rfl⟩
    refine Subgroup.mem_sup_left ⟨n b, ?_⟩
    show _ = e (n _)
    rw [← Iso.e_rat hE, map_n]
  · intro h
    obtain ⟨γ, k, hk⟩ := gam_mem _ h
    have hk' : e (n a) = _ := hk
    obtain rfl := key hE a γ k hk'
    rw [zpow_zero, mul_one] at hk'
    have h2 : GeneralLinearGroup.map (algebraMap K (Ad K)) γ = n a := e.injective ((Iso.e_rat hE γ).trans hk'.symm)
    refine ⟨γ.val 0 1, ?_⟩
    have := congrArg (fun g : G K => g.val 0 1) h2
    simpa [n] using this
def eU : (adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2)) ≃ₜ* adelicUnipotentRadical K (Fin 2) wt where
  toFun u := AdeleUnipotentRadicalHomeomorph hE ((Phi hE).symm u)
  invFun u := Phi hE ((AdeleUnipotentRadicalHomeomorph hE).symm u)
  left_inv u := by simp
  right_inv u := by simp
  map_mul' u v := by
    obtain ⟨a, rfl⟩ := (Phi hE).surjective u
    obtain ⟨b, rfl⟩ := (Phi hE).surjective v
    rw [← Phi_add, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, adeleUnipotentRadicalHomeomorph_add]
  continuous_toFun := (AdeleUnipotentRadicalHomeomorph hE).continuous.comp (Phi hE).symm.continuous
  continuous_invFun := (Phi hE).continuous.comp (AdeleUnipotentRadicalHomeomorph hE).symm.continuous
include hE in
theorem exists_quotientMeasure_unipotentRadical [IsTotallyReal K] : ∃ ν E, SymplecticTransfer.IsQ (ΓA K) (adelicUnipotentRadical K (Fin 2) wt) ν E := by
  have : BorelSpace (AdelicGLTwo₄ K) := ⟨rfl⟩
  obtain ⟨ν, E, q⟩ := GT.LocalEmbeddingComparison.exQ (K := K)
  have hm : ∀ u : (adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2)), u.1 ∈ Γ1 K (Fin 2) ↔ (eU hE u).1 ∈ ΓA K := fun u => by
    obtain ⟨a, rfl⟩ := (Phi hE).surjective u
    have h1 := Phi_mem hE (Iso.e_rat hE) a
    have h2 := mem_principalSubgroup_iff_unipotent_mem_lattice hE a
    rw [Subgroup.mem_subgroupOf] at h1 h2
    refine h1.symm.trans (h2.trans ?_)
    show _ ↔ (AdeleUnipotentRadicalHomeomorph hE ((Phi hE).symm (Phi hE a))).1 ∈ _
    rw [Homeomorph.symm_apply_apply]
  obtain ⟨ν', E', q', -⟩ := SimpleTraceFormula.CuspidalSpectrum.exists_quotientMeasure_transport (eU hE) hm q
  exact ⟨ν', E', q'⟩
include hE in
theorem cusp_to [IsTotallyReal K] {ψ : AdelicGLTwo₄ K → ℂ} (cont : Continuous ψ) (inv : ∀ γ g, ψ (rationalToAdelicGL₄ K _ γ * g) = ψ g)
    (hc : SymplecticTransfer.Cuspidal (ΓA K) (SimpleTraceFormula.AdelicUnipotentRadicals K 2) ψ) (μ : Measure (Ad K)) [μ.IsAddHaarMeasure] (D : Set (Ad K))
    (hD : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) D μ) (g : AdelicGLTwo₄ K) :
    ∫ x in D, ψ (e (n x) * g) ∂μ = 0 := by
  have : BorelSpace (AdelicGLTwo₄ K) := ⟨rfl⟩
  have : BorelSpace (Ad K) := ⟨rfl⟩
  obtain ⟨ν, E, q⟩ := exists_quotientMeasure_unipotentRadical hE
  have h0 := hc _ ⟨0, ⟨1, by decide⟩, rfl⟩ ν E q g
  obtain ⟨hν, hF, -, -⟩ := q
  obtain ⟨μ₀, a1, a2, a3⟩ := transfer (AdeleUnipotentRadicalHomeomorph hE) (adeleUnipotentRadicalHomeomorph_add hE) (AdeleRing.principalSubgroup (𝓞 K) K)
    ((ΓA K).subgroupOf _) (mem_principalSubgroup_iff_unipotent_mem_lattice hE) ν E hν hF
  have f0 : ∫ x in AdeleUnipotentRadicalHomeomorph hE ⁻¹' E, ψ (e (n x) * g) ∂μ₀ = 0 :=
    (a3.setIntegral_preimage_emb (AdeleUnipotentRadicalHomeomorph hE).measurableEmbedding (fun u => ψ (u.1 * g)) E).trans h0
  refine (sanDom K).2 μ₀ μ _ D a2 hD |>.2.2 _ (cont.comp ((e.continuous.comp n_cont).mul continuous_const))
    (fun a x => ?_) f0
  rw [n_add, map_mul, ← map_n, Iso.e_rat hE, mul_assoc]
  exact inv _ _
include hE in
theorem cusp_from [IsTotallyReal K] {ψ : AdelicGLTwo₄ K → ℂ}
    (hc : ∀ (μ : Measure (Ad K)) [μ.IsAddHaarMeasure] (D : Set (Ad K)),
      IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) D μ → ∀ g, ∫ x in D, ψ (e (n x) * g) ∂μ = 0) :
    SymplecticTransfer.Cuspidal (ΓA K) (SimpleTraceFormula.AdelicUnipotentRadicals K 2) ψ := by
  rintro U ⟨c, ⟨b, hb⟩, rfl⟩ ν E ⟨hν, hF, -, -⟩ g
  obtain rfl : c = 0 := by omega
  have : BorelSpace (AdelicGLTwo₄ K) := ⟨rfl⟩
  have : BorelSpace (Ad K) := ⟨rfl⟩
  obtain ⟨μ, a1, a2, a3⟩ := transfer (AdeleUnipotentRadicalHomeomorph hE) (adeleUnipotentRadicalHomeomorph_add hE) (AdeleRing.principalSubgroup (𝓞 K) K)
    ((ΓA K).subgroupOf _) (mem_principalSubgroup_iff_unipotent_mem_lattice hE) ν E hν hF
  refine (a3.setIntegral_preimage_emb (AdeleUnipotentRadicalHomeomorph hE).measurableEmbedding _ E).symm.trans ?_
  exact hc μ _ a2 g
end QuaternionJacquetLanglands.AdelicQuaternionEmbedding
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped SimpleTraceFormula
noncomputable section
namespace QuaternionJacquetLanglands.AdelicQuaternionEmbedding
open GT GT.Cus
open AutomorphicRepresentationsGL hiding IsCusp
open QuaternionJacquetLanglands.TensorFunctionIntegrals
variable {F : Type} [Field F] [NumberField F] {e : G F ≃ₜ* AdelicGLTwo₄ F} (hE : IsE e)
theorem rot_ex (θ : ℝ) : rot θ = GT.ex !![0, 1; -1, 0] θ := Units.ext (AutomorphicRepresentationsGL.CM.exp_W θ).symm
theorem scalarExp_eq_diag (s : ℝ) : dg s 0 = GT.diag (Units.mk0 (Real.exp (s / 2)) (Real.exp_ne_zero _))
    (Units.mk0 (Real.exp (s / 2)) (Real.exp_ne_zero _)) := Units.ext (by
  show !![Real.exp (s / 2 + 0), 0; 0, Real.exp (s / 2 - 0)] = !![Real.exp (s / 2), 0; 0, Real.exp (s / 2)]
  simp)
theorem rot_pi : rot Real.pi = GT.diag (-1) (-1) := Units.ext (by
  show !![Real.cos Real.pi, Real.sin Real.pi; -Real.sin Real.pi, Real.cos Real.pi] = !![((-1 : ℝˣ) : ℝ), 0; 0, ((-1 : ℝˣ) : ℝ)]
  simp)
theorem inv_all (Φ : AdelicGL2₂ F → ℂ) (t : RP F → RealGL2) (h : ∀ w g, Φ (g * jR w (t w)) = Φ g) (g : AdelicGL2₂ F) :
    Φ (g * ((t, 1), 1)) = Φ g := by
  classical
  have : ∀ S : Finset (RP F), ∀ g, Φ (g * ((fun w => if w ∈ S then t w else 1, 1), 1)) = Φ g := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g
      have : (((fun w => if w ∈ (∅ : Finset (RP F)) then t w else 1, 1), 1) : AdelicGL2₂ F) = 1 := by
        refine Prod.ext (Prod.ext (funext fun w => ?_) rfl) rfl
        simp
      rw [this, mul_one]
    | insert a S ha ih =>
      intro g
      have : (((fun w => if w ∈ insert a S then t w else 1, 1), 1) : AdelicGL2₂ F) =
          jR a (t a) * ((fun w => if w ∈ S then t w else 1, 1), 1) := by
        refine Prod.ext (Prod.ext (funext fun w => ?_) ?_) ?_
        · by_cases c : w = a
          · subst c
            simp [jR, ha]
          · simp [jR, c]
        · simp [jR]
        · simp [jR]
      rw [this, ← mul_assoc, ih, h]
  simpa using this Finset.univ g
include hE in
theorem map_finiteInclusion_eq_finiteEmbedding (h : FiniteAdelicGL2 F) : e (M.finiteAdelicInclusionGL2 F h) = iF F h := by
  refine Iso.e_ext hE _ _ (fun w => ?_) (fun w => ?_) ?_
  · refine (Iso.map_emb_one _ _ (fun x => ?_) h).trans rfl
    exact map_zero (ringEquivRealOfIsReal w.2)
  · refine (Iso.map_emb_one _ _ (fun x => ?_) h).trans rfl
    exact map_zero (ringEquivComplexOfIsComplex w.2)
  · exact Iso.map_emb_self _ _ (fun x => rfl) h
include hE in
theorem e_sym (g : AdelicGL2₂ F) (w : RP F) (x : RealGL2) :
    e.symm (g * jR w x) = e.symm g * jInf w.1 (ringEquivRealOfIsReal w.2) x := by
  rw [← Iso.e_re hE, map_mul, e.symm_apply_apply]
include hE in
theorem lie_eq (φ : G F → ℂ) (w : RP F) (X) (g : AdelicGL2₂ F) :
    AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X (fun g => φ (e.symm g)) g = GT.lie (jInf w.1 (ringEquivRealOfIsReal w.2)) X φ (e.symm g) := by
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, GT.lie, e_sym hE]
  rfl
variable [SimpleTraceFormula.LG (AdelicGL2₂ F)] [Countable (ΓA F)] [IsTotallyReal F]
include hE
theorem hol_of {φ : G F → ℂ} (hφ : GT.IsCusp φ) (h2 : ∀ w hw, M.IsHolomorphicWeightTwoAt φ w hw) : Hol fun g => φ (e.symm g) where
  cont := hφ.cont.comp e.symm.continuous
  inv γ g := by
    show φ (e.symm (rationalToAdelicGL₄ F _ γ * g)) = φ (e.symm g)
    rw [← Iso.e_rat hE, map_mul, e.symm_apply_apply]
    exact hφ.inv γ _
  cen s g := by
    rw [realCenter_mul_comm]
    refine inv_all (fun g => φ (e.symm g)) (fun w => dg (s w) 0) (fun w g => ?_) g
    show φ (e.symm (g * jR w (dg (s w) 0))) = _
    rw [e_sym hE, scalarExp_eq_diag]
    exact (h2 w.1 w.2).2.2.2 _ _
  bdd := by
    obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  cusp := cusp_from hE fun μ _ D hD g => by
    refine Eq.trans ?_ (hφ.cusp μ D hD (e.symm g))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show φ (e.symm (e (n x) * g)) = _
    rw [map_mul, e.symm_apply_apply]
  wt w g θ := by
    show φ (e.symm (g * jR w (rot θ))) = _ * φ (e.symm g)
    rw [e_sym hE, rot_ex]
    simpa using (h2 w.1 w.2).2.1 θ (e.symm g)
  sm w g := by
    obtain ⟨Φ, h1, h3⟩ := (h2 w.1 w.2).1 (e.symm g)
    exact ⟨Φ, h1, fun h => by
      show φ (e.symm (g * jR w h)) = _
      rw [e_sym hE]
      exact h3 h⟩
  hol w := funext fun g => by
    have := (h2 w.1 w.2).2.2.1 (e.symm g)
    simp only [dS, lie_eq hE, Pi.zero_apply]
    rw [this]
    ring
end QuaternionJacquetLanglands.AdelicQuaternionEmbedding
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped SimpleTraceFormula
noncomputable section
namespace QuaternionJacquetLanglands.AdelicQuaternionEmbedding
open GT GT.Cus
open AutomorphicRepresentationsGL hiding IsCusp
open QuaternionJacquetLanglands.TensorFunctionIntegrals
variable {F : Type} [Field F] [NumberField F] {e : G F ≃ₜ* AdelicGLTwo₄ F} (hE : IsE e)
theorem diag_pos (z : ℝˣ) (hz : 0 < (z : ℝ)) : GT.diag z z = dg (2 * Real.log z) 0 := by
  rw [scalarExp_eq_diag]
  have : Units.mk0 (Real.exp (2 * Real.log z / 2)) (Real.exp_ne_zero _) = z := Units.ext (by
    rw [Units.val_mk0, mul_div_cancel_left₀ _ (two_ne_zero), Real.exp_log hz])
  rw [this]
theorem diag_neg (z : ℝˣ) : GT.diag z z = GT.diag (-z) (-z) * rot Real.pi := by
  rw [rot_pi]
  refine Units.ext ?_
  show !![(z : ℝ), 0; 0, (z : ℝ)] = !![((-z : ℝˣ) : ℝ), 0; 0, ((-z : ℝˣ) : ℝ)] * !![((-1 : ℝˣ) : ℝ), 0; 0, ((-1 : ℝˣ) : ℝ)]
  simp [Matrix.mul_fin_two]
variable [SimpleTraceFormula.LG (AdelicGL2₂ F)] [Countable (ΓA F)] [IsTotallyReal F] {ψ : AdelicGL2₂ F → ℂ}
theorem holomorphic_mul_scalarExp (h : Hol ψ) (w : RP F) (s : ℝ) (g : AdelicGL2₂ F) : ψ (g * jR w (dg s 0)) = ψ g := by
  rw [jR_dg_eq_zI, ← realCenter_mul_comm]
  exact h.cen _ _
theorem hol_sc (h : Hol ψ) (w : RP F) (z : ℝˣ) (g : AdelicGL2₂ F) : ψ (g * jR w (GT.diag z z)) = ψ g := by
  have pos : ∀ (z : ℝˣ), 0 < (z : ℝ) → ∀ g, ψ (g * jR w (GT.diag z z)) = ψ g := fun z hz g => by
    rw [diag_pos z hz]
    exact holomorphic_mul_scalarExp h w _ g
  rcases lt_or_gt_of_ne z.ne_zero with c | c
  · rw [diag_neg, map_mul, ← mul_assoc, h.wt w, pos _ (by simpa using c)]
    have : cexp (((2 : ℤ) : ℂ) * (Real.pi : ℂ) * I) = 1 := by
      simpa using Complex.exp_two_pi_mul_I
    rw [this, one_mul]
  · exact pos z c g
include hE in
theorem lie_eq2 (w : RP F) (X) (g : G F) :
    GT.lie (jInf w.1 (ringEquivRealOfIsReal w.2)) X (fun g => ψ (e g)) g = AutomorphicRepresentationsGL.lieDerivativeAlong (jR w) X ψ (e g) := by
  simp only [AutomorphicRepresentationsGL.lieDerivativeAlong, GT.lie, map_mul, Iso.e_re hE]
  rfl
include hE in
theorem s2_of (h : Hol ψ) (K : Subgroup (FiniteAdelicGL2 F)) (hK : IsOpen (K : Set (FiniteAdelicGL2 F)))
    (hf : ∀ k ∈ K, ∀ g, ψ (g * iF F k) = ψ g) (hc : ∀ z : (Ad F)ˣ, ∃ c, ∀ g, ψ (e (diag z z) * g) = c * ψ g) (hne : ψ ≠ 0) :
    GT.IsCusp (fun g => ψ (e g)) ∧ M.Smooth (M.finiteAdelicInclusionGL2 F) (fun g => ψ (e g)) ∧ ∀ w hw, M.IsHolomorphicWeightTwoAt (fun g => ψ (e g)) w hw := by
  refine ⟨⟨h.cont.comp e.continuous, fun γ g => ?_, fun z => ?_, ?_, fun μ _ D hD g => ?_, ?_⟩, ?_, fun w hw => ?_⟩
  · show ψ (e (_ * g)) = _
    rw [map_mul, Iso.e_rat hE]
    exact h.inv γ _
  · obtain ⟨c, hc⟩ := hc z
    exact ⟨c, fun g => by
      show ψ (e (_ * g)) = _
      rw [map_mul]
      exact hc _⟩
  · obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => hC _⟩
  · refine Eq.trans ?_ (cusp_to hE h.cont h.inv h.cusp μ D hD (e g))
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ψ (e (_ * g)) = _
    rw [map_mul]
  · intro h0
    refine hne (funext fun g => ?_)
    simpa using congrFun h0 (e.symm g)
  · refine Subgroup.isOpen_mono (H₁ := K) (H₂ := (rightTranslationStabilizer fun g => ψ (e g)).comap (M.finiteAdelicInclusionGL2 F)) (fun k hk g => ?_) hK
    show ψ (e (g * M.finiteAdelicInclusionGL2 F k)) = ψ (e g)
    rw [map_mul, map_finiteInclusion_eq_finiteEmbedding hE]
    exact hf k hk _
  · let w' : RP F := ⟨w, hw⟩
    have hj : ∀ x g, ψ (e (g * jInf w (ringEquivRealOfIsReal hw) x)) = ψ (e g * jR w' x) := fun x g => by
      rw [map_mul, Iso.e_re hE w' x]
    refine ⟨fun g => ?_, fun θ g => ?_, fun g => ?_, fun z g => ?_⟩
    · obtain ⟨Φ, h1, h3⟩ := h.sm w' (e g)
      exact ⟨Φ, h1, fun x => (hj x g).trans (h3 x)⟩
    · refine (hj _ g).trans ?_
      rw [← rot_ex, h.wt w' (e g) θ]
      simp
    · have := congrFun (h.hol w') (e g)
      simp only [dS, Pi.zero_apply] at this
      rw [lie_eq2 hE w', lie_eq2 hE w']
      linear_combination 2 * this
    · exact (hj _ g).trans (hol_sc h w' z (e g))
theorem sc_diag (u : ℝˣ) : GeneralLinearGroup.scalar (Fin 2) u = GT.diag u u := Units.ext (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.scalar, GT.diag])
theorem noC : IsEmpty (CP F) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal w.1)⟩
theorem cen_red (h : Hol ψ) (z : IdeleGroup₃ F) (g : AdelicGL2₂ F) :
    ψ (scA z * g) = ψ (g * iF F (GeneralLinearGroup.scalar (Fin 2) z.2)) := by
  have := noC (F := F)
  have e1 : (scA z : AdelicGL2₂ F) = iF F (GeneralLinearGroup.scalar (Fin 2) z.2) *
      ((fun w => GeneralLinearGroup.scalar (Fin 2) (z.1.1 w), 1), 1) := by
    refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => isEmptyElim w)) ?_
    · simp [scA, iF]
    · simp [scA, iF]
  rw [sc_comm, e1, ← mul_assoc]
  refine inv_all ψ _ (fun w g => ?_) _
  rw [sc_diag]
  exact hol_sc h w _ g
end QuaternionJacquetLanglands.AdelicQuaternionEmbedding
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.AdelicQuaternionEmbedding
open GT GT.Cus
open AutomorphicRepresentationsGL hiding IsCusp
open QuaternionJacquetLanglands.TensorFunctionIntegrals
variable {F : Type} [Field F] [NumberField F] {e : G F ≃ₜ* AdelicGLTwo₄ F} (hE : IsE e)
theorem finiteEmbedding_scalar_mul_comm (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (g : FiniteAdelicGL2 F) :
    iF F (GeneralLinearGroup.scalar (Fin 2) z) * iF F g = iF F g * iF F (GeneralLinearGroup.scalar (Fin 2) z) := by
  rw [← map_mul, ← map_mul, sc_gl]
def RightTranslationLinearMap (s : AdelicGL2₂ F) : (AdelicGL2₂ F → ℂ) →ₗ[ℂ] (AdelicGL2₂ F → ℂ) := LinearMap.funLeft ℂ ℂ (· * s)
theorem rightTranslationLinearMap_apply (s : AdelicGL2₂ F) (x : AdelicGL2₂ F → ℂ) : RightTranslationLinearMap s x = SymplecticTransfer.rt s x := rfl
variable [SimpleTraceFormula.LG (AdelicGL2₂ F)] [Countable (ΓA F)] [IsTotallyReal F]
theorem holomorphic_of_mem_holomorphicSpace {x : AdelicGL2₂ F → ℂ} (hx : x ∈ SHa F) : Hol x := by
  have : SHa F ≤ HolomorphicFormSubmodule F := iSup₂_le fun K _ => Submodule.span_le.2 fun φ h => h.1
  exact this hx
theorem schur (hSt : Stab (SHa F)) (hA : ∀ φ, φ ∈ SHa F ↔ ∃ K, IsCompactOpenSubgroup K ∧ φ ∈ HolomorphicFormsOfLevel K)
    (hB : ∀ (K : Subgroup (FiniteAdelicGL2 F)) φ, IsOpen (K : Set (FiniteAdelicGL2 F)) → (φ ∈ HolomorphicFormsOfLevel K ↔ φ ∈ SHa F ∧ ∀ k ∈ K, SymplecticTransfer.rt (iF F k) φ = φ))
    (hF : ∀ K : Subgroup (FiniteAdelicGL2 F), IsCompactOpenSubgroup K → FiniteDimensional ℂ (HolomorphicFormsOfLevel K)) {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (hτ : ConstH τ)
    (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : ∃ c : ℂ, ∀ x ∈ τ, SymplecticTransfer.rt (iF F (GeneralLinearGroup.scalar (Fin 2) z)) x = c • x := by
  obtain ⟨hle, hne, hst, hirr⟩ := hτ
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨K, hK, hφK⟩ := (hA φ).1 (hle hφ)
  have hsz := finiteEmbedding_scalar_mul_comm z
  have hss := hSt (GeneralLinearGroup.scalar (Fin 2) z)
  have hst' := hst (GeneralLinearGroup.scalar (Fin 2) z)
  generalize iF F (GeneralLinearGroup.scalar (Fin 2) z) = s at hsz hss hst' ⊢
  have fd := hF K hK
  have : FiniteDimensional ℂ ↥(τ ⊓ HolomorphicFormsOfLevel K) := Submodule.finiteDimensional_inf_right _ _
  have hmap : ∀ x ∈ τ ⊓ HolomorphicFormsOfLevel K, RightTranslationLinearMap s x ∈ τ ⊓ HolomorphicFormsOfLevel K := fun x hx =>
    ⟨hst' x hx.1, (hB K _ hK.1).2 ⟨hss x (hle hx.1), fun k hk => by
      have := ((hB K x hK.1).1 hx.2).2 k hk
      funext g
      show x (g * iF F k * s) = x (g * s)
      rw [mul_assoc, ← hsz, ← mul_assoc]
      exact congrFun this (g * s)⟩⟩
  have : Nontrivial ↥(τ ⊓ HolomorphicFormsOfLevel K) := ⟨⟨⟨φ, hφ, hφK⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((RightTranslationLinearMap s).restrict hmap)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv1 : RightTranslationLinearMap s v.1 = c • v.1 := congrArg Subtype.val hv.apply_eq_smul
  have hv0 : v.1 ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hker : ∀ x, x ∈ LinearMap.ker (RightTranslationLinearMap s - c • LinearMap.id) ↔ RightTranslationLinearMap s x = c • x := fun x => by
    simp [LinearMap.mem_ker, sub_eq_zero]
  have hWs : Stab (τ ⊓ LinearMap.ker (RightTranslationLinearMap s - c • LinearMap.id)) := fun g x hx => ⟨hst g x hx.1, (hker _).2 (by
    have h1 := (hker x).1 hx.2
    funext y
    have h2 := congrFun h1 (y * iF F g)
    show x (y * s * iF F g) = c * x (y * iF F g)
    rw [mul_assoc, hsz, ← mul_assoc]
    exact h2)⟩
  refine ⟨c, fun x hx => ?_⟩
  rcases hirr _ inf_le_left hWs with h | h
  · exfalso
    have : v.1 ∈ τ ⊓ LinearMap.ker (RightTranslationLinearMap s - c • LinearMap.id) := ⟨v.2.1, (hker _).2 hv1⟩
    rw [h] at this
    exact hv0 this
  · have : x ∈ τ ⊓ LinearMap.ker (RightTranslationLinearMap s - c • LinearMap.id) := by
      rw [h]
      exact hx
    exact (hker x).1 this.2
def PullbackAlongGroupEquiv (e : G F ≃ₜ* AdelicGLTwo₄ F) : (AdelicGL2₂ F → ℂ) ≃ₗ[ℂ] (G F → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ e.toMulEquiv.toEquiv
theorem Le_apply (x : AdelicGL2₂ F → ℂ) (g : G F) : PullbackAlongGroupEquiv e x g = x (e g) := rfl
include hE in
theorem le1 : M.S2 F ≤ (SHa F).map (PullbackAlongGroupEquiv e).toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro φ ⟨c, sm, h2⟩
  refine ⟨fun g => φ (e.symm g), ?_, funext fun g => ?_⟩
  · refine Submodule.mem_iSup_of_mem ((rightTranslationStabilizer φ).comap (M.finiteAdelicInclusionGL2 F)) (Submodule.mem_iSup_of_mem
      (show IsOpen (((rightTranslationStabilizer φ).comap (M.finiteAdelicInclusionGL2 F) : Subgroup (FiniteAdelicGL2 F)) : Set (FiniteAdelicGL2 F)) from sm)
      (Submodule.subset_span ⟨hol_of hE c h2, fun k hk g => ?_⟩))
    show φ (e.symm (g * iF F k)) = φ (e.symm g)
    rw [← map_finiteInclusion_eq_finiteEmbedding hE, map_mul, e.symm_apply_apply]
    exact hk _
  · show φ (e.symm (e g)) = φ g
    rw [e.symm_apply_apply]
include hE in
theorem le2 (hH : HolomorphicFormsSemisimple) (hF : HolomorphicFormsFiniteDimensional) : (SHa F).map (PullbackAlongGroupEquiv e).toLinearMap ≤ M.S2 F := by
  obtain ⟨hSt, hA, hB, hC, -⟩ := hH F
  refine Submodule.map_le_iff_le_comap.2 (((hC _ le_rfl hSt).1).trans (sSup_le ?_))
  rintro τ ⟨hτ, -⟩ x hx
  by_cases x0 : x = 0
  · subst x0
    exact (Submodule.comap _ _).zero_mem
  obtain ⟨K, hK, hxK⟩ := (hA x).1 (hτ.1 hx)
  refine Submodule.subset_span (s2_of hE (holomorphic_of_mem_holomorphicSpace (hτ.1 hx)) K hK.1
    (fun k hk g => congrFun (((hB K x hK.1).1 hxK).2 k hk) g) (fun z => ?_) x0)
  obtain ⟨c, hc⟩ := schur hSt hA hB (hF F) hτ (LocalEmbeddingComparison.zI z).2
  exact ⟨c, fun g => by
    rw [LocalEmbeddingComparison.e_diag hE, cen_red (holomorphic_of_mem_holomorphicSpace (hτ.1 hx))]
    exact congrFun (hc x hx) g⟩
end QuaternionJacquetLanglands.AdelicQuaternionEmbedding
theorem QuaternionJacquetLanglands.AdelicQuaternionEmbedding.jl (hI : JacquetLanglandsIsomorphism) (hH : HolomorphicFormsSemisimple) (hF : HolomorphicFormsFiniteDimensional) (hS : SimpleTraceFormula.AdelicGroupProperties) : M.JacquetLanglandsWeightTwo := by
  intro F _ _ _ D _ _ hc e hfin hψ
  have := (hS F 2).lgA
  have := (hS F 2).cnt (Real.log 2)
  obtain ⟨hA, hB⟩ := hI F (AdelicQuaternionEmbedding.mkQ e hc hψ) hfin
  have hSD := AdelicQuaternionEmbedding.quaternionForms_eq_formsOfOpenLevel e hc hψ
  have hSN := AdelicQuaternionEmbedding.SN_eq_SN_mkQ e hc hψ
  have hE : GT.IsE (GT.Iso.e : GT.G F ≃ₜ* GT.AdelicGLTwo₄ F) := GT.Iso.e_isE
  have hmap := le_antisymm (AdelicQuaternionEmbedding.le2 hE hH hF) (AdelicQuaternionEmbedding.le1 hE)
  refine ⟨?_, ?_⟩
  · obtain ⟨T, t1, t2, t3, t4⟩ := hA
    let L : SHa F ≃ₗ[ℂ] M.S2 F := ((AdelicQuaternionEmbedding.PullbackAlongGroupEquiv GT.Iso.e).submoduleMap (SHa F)).trans (LinearEquiv.ofEq _ _ hmap)
    have hr : LinearMap.range (T ∘ₗ L.symm.toLinearMap) = LinearMap.range T :=
      LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)
    refine ⟨T ∘ₗ L.symm.toLinearMap, t1.comp L.symm.injective, ?_, ?_, ?_⟩
    · rw [hr, hSN]; exact t2
    · rw [hr, hSN, hSD]; exact t3
    · intro φ φ' h hh x
      have ha : ∀ b : M.S2 F, ∀ y, (L.symm b).1 y = b.1 (GT.Iso.e.symm y) := fun b y => by
        have : (L (L.symm b)).1 (GT.Iso.e.symm y) = b.1 (GT.Iso.e.symm y) := by rw [L.apply_symm_apply]
        refine Eq.trans ?_ this
        show _ = (L.symm b).1 (GT.Iso.e (GT.Iso.e.symm y))
        rw [GT.Iso.e.apply_symm_apply]
      have := t4 (L.symm φ) (L.symm φ') h (funext fun y => by
        show _ = (L.symm φ).1 (y * iF F h)
        rw [ha, ha, hh, map_mul, ← AdelicQuaternionEmbedding.map_finiteInclusion_eq_finiteEmbedding hE, GT.Iso.e.symm_apply_apply])
      exact congrFun this x
  · have key : ∀ S : Submodule ℂ (FiniteAdelicGL2 F → ℂ), S = FormsOfOpenLevel (AdelicQuaternionEmbedding.mkQ e hc hψ).Γ ℂ → ∀ (A : S →ₗ[ℂ] S),
        (∀ (f f' : S) h, (∀ x, f'.1 x = f.1 (x * h)) → ∀ x, (A f').1 x = (A f).1 (x * h)) →
        ∀ W : Submodule ℂ (FiniteAdelicGL2 F → ℂ), (∀ f ∈ W, ∀ h, (fun x => f (x * h)) ∈ W) → ∀ f : S, f.1 ∈ W → (A f).1 ∈ W := by
      rintro _ rfl A hA' W hW f hf
      exact hB A (fun f f' h e' => funext (hA' f f' h (fun x => congrFun e' x))) W hW f hf
    exact key _ hSD
end
end
