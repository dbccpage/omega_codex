import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.FundamentalGroupType.Projectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.DualBasis

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ Module
variable {k n : ℕ} {S : NodalGraphShape k n} {D : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (D v)]
  [∀ v : Fin (S.r + 1), TopologicalSpace (D v)] [∀ v : Fin (S.r + 1), IsTopologicalGroup (D v)]
  {F : Type} [Group F] [TopologicalSpace F] {y : ∀ v : Fin (S.r + 1), S.Fa v → D v}
  {α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v} {i : ∀ v : Fin (S.r + 1), D v →* F} {t : Fin k → F}

abbrev generatorValueSpace (p : ℕ) (S : NodalGraphShape k n) : Type := (∀ v : Fin (S.r + 1), Fin (S.gv v) → ZMod p) ×
  (∀ v : Fin (S.r + 1), Fin (S.gv v) → ZMod p) × (GraphFlag k n → ZMod p) × (Fin k → ZMod p) × ZMod p

def generatorValuesOfCharacter (y : ∀ v : Fin (S.r + 1), S.Fa v → D v) (α β : ∀ v : Fin (S.r + 1), Fin (S.gv v) → D v)
    (i : ∀ v : Fin (S.r + 1), D v →* F) (t : Fin k → F) :
    (CurveSurfaceGroup.fr_L p F × (Fin (S.r + 1) → ZMod p)) →ₗ[ZMod p] generatorValueSpace p S where
  toFun w := (fun v j => w.1.1 (i v (α v j)), fun v j => w.1.1 (i v (β v j)), fun c => w.1.1 (flagGroupGenerator y i c),
    fun e => w.1.1 (t e) - w.2 (S.vt e) + w.2 (S.vo e), w.2 0)
  map_add' w w' := by ext <;> simp <;> ring
  map_smul' c w := by ext <;> simp <;> ring

def vertexEdgeSumMap (p : ℕ) [Fact p.Prime] (S : NodalGraphShape k n) :
    generatorValueSpace p S →ₗ[ZMod p] (Fin (S.r + 1) → ZMod p) × (Fin k → ZMod p) where
  toFun w := (fun v => ∑ j, w.2.2.1 (S.ev v j).1, fun e => w.2.2.1 (Sum.inl (e, false)) + w.2.2.1 (Sum.inl (e, true)))
  map_add' w w' := by ext <;> simp [Finset.sum_add_distrib] <;> ring
  map_smul' c w := by ext <;> simp [Finset.mul_sum] <;> ring

def characterToMonoidHom (f : CurveSurfaceGroup.fr_L p F) : F →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun z => Multiplicative.ofAdd (f.1 z)) fun a c => by rw [f.2.1, ofAdd_add]

theorem hom_lc (f : CurveSurfaceGroup.fr_L p F) : IsLocallyConstant (characterToMonoidHom f) := f.2.2.comp Multiplicative.ofAdd

theorem vertexEdgeSumMap_surjective (hF : Flow_Cut) (hS : S.IsStableConnectedWithLeg) : Function.Surjective (vertexEdgeSumMap p S) := by
  rintro ⟨a, c⟩
  obtain ⟨lam, l1, l2, -⟩ := hF k n S _ a c (Pi.single ⟨0, hS.1⟩ (∑ v, a v - ∑ e, c e)) hS
    (by rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _), add_sub_cancel])
  exact ⟨(0, 0, lam, 0, 0), Prod.ext (funext l1) (funext l2)⟩

theorem generatorValuesOfCharacter_injective (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) : Function.Injective (generatorValuesOfCharacter (p := p) y α β i t) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, q⟩ h
  simp only [generatorValuesOfCharacter, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff, Pi.zero_apply] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := hom_eq_and_conjugator_eq_one_of_generators hV hU (grp_zmod_pgroup p) (characterToMonoidHom f) 1 (fun v => Multiplicative.ofAdd (q v)) (hom_lc f)
    (IsLocallyConstant.const 1) (congrArg Multiplicative.ofAdd h5) (by simp [characterToMonoidHom, h1]) (by simp [characterToMonoidHom, h2])
    (by simp [characterToMonoidHom, h3]) fun e => by
      rw [MonoidHom.one_apply, mul_one, ← ofAdd_neg, ← ofAdd_add]
      exact congrArg Multiplicative.ofAdd (by linear_combination h4 e)
  exact Prod.ext (Subtype.ext (funext fun z => DFunLike.congr_fun this.1 z)) (funext fun v => congrFun this.2 v)

theorem T_range (hV : ProPVertexGroupsMarked p y α β) (hU : IsProPFundamentalGroup p y i t) :
    LinearMap.range (generatorValuesOfCharacter (p := p) y α β i t) = LinearMap.ker (vertexEdgeSumMap p S) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply le_antisymm
  · rintro _ ⟨⟨f, q⟩, rfl⟩
    exact Prod.ext (funext fun v => sum_character_flagGroupGenerator_eq_zero hV (characterToMonoidHom f) v) (funext fun e => toAdd_edge_flags_add_eq_zero hU (characterToMonoidHom f) e)
  · rintro ⟨a, b, ξ, s, x⟩ h
    have h1 : ∀ v, ∑ j, ξ (S.ev v j).1 = 0 := congrFun (congrArg Prod.fst h)
    have h2 : ∀ e, ξ (Sum.inl (e, false)) + ξ (Sum.inl (e, true)) = 0 := congrFun (congrArg Prod.snd h)
    obtain ⟨ψ, q, a1, a2, a3, a4, a5, a6⟩ := exists_hom_of_values_on_generators hV hU (grp_zmod_pgroup p)
      (fun v j => Multiplicative.ofAdd (a v j)) (fun v j => Multiplicative.ofAdd (b v j))
      (fun c => Multiplicative.ofAdd (ξ c)) (fun e => Multiplicative.ofAdd (s e))
      (fun v => by rw [surfaceRelation_comm_eq_prod, ← ofAdd_sum, h1, ofAdd_zero])
      (fun e => by rw [mul_inv_cancel_comm, ← ofAdd_add, h2, ofAdd_zero])
    refine ⟨(⟨fun z => (ψ z).toAdd, fun a c => by simp only [map_mul, toAdd_mul], a1.comp Multiplicative.toAdd⟩,
      fun v => (q v).toAdd + x), ?_⟩
    ext <;> simp [generatorValuesOfCharacter, a2, a3, a4, a5, a6]
    ring

end
end AbsoluteGrothendieck.NodalDataConverse
