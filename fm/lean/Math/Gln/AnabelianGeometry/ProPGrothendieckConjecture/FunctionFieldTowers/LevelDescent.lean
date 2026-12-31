import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.SubfieldDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q]

def dn_res {F K : Type} [Field F] [Field K] [Algebra F K] (N : IntermediateField F K) (τ : RingAut K)
    (h : ∀ z, τ z ∈ N ↔ z ∈ N) : RingAut N where
  toFun z := ⟨τ z, (h z).2 z.2⟩
  invFun z := ⟨τ.symm z, (h _).1 (by rw [RingEquiv.apply_symm_apply]; exact z.2)⟩
  left_inv z := Subtype.ext (τ.symm_apply_apply z)
  right_inv z := Subtype.ext (τ.apply_symm_apply z)
  map_mul' x y := Subtype.ext (map_mul τ x.1 y.1)
  map_add' x y := Subtype.ext (map_add τ x.1 y.1)

theorem dn_level (hGA' : TowerGaloisCorrespondence k' Q) (hG : LinearDisjointnessGluing k k' Q) {ι : k →+* k'} {T : BranchedGaloisCover k Q} {U : BranchedGaloisCover k' Q} {J : T.KK →+* U.KK}
    (hE : T.Ext ι U J) (K1 : IntermediateField k' U.KK)
    (hK : ∀ (σ : k' ≃+* k') τ, U.LiesOverWithActionFixing σ τ 1 ∅ → ∀ z ∈ K1, τ z ∈ K1)
    (V : Subgroup Q) (hV : IsOpen (V : Set Q)) (y : U.KK) (hy : y ∈ K1) (hyV : ∀ d ∈ V, U.af d y = y) :
    y ∈ adjoin k' (J '' {z | J z ∈ K1 ∧ ∀ d ∈ V, T.af d z = z}) := by
  by_cases hb : y ∈ (⊥ : IntermediateField k' U.KK)
  · exact (bot_le : ⊥ ≤ adjoin k' _) hb
  obtain ⟨hfx, hlev, -, -⟩ := hGA' U
  obtain ⟨-, g2, -, g4, -⟩ := hG ι T T U U J J hE hE
  obtain ⟨⟨n, hn⟩, -⟩ := hlev V hV
  have g4V := g4 V hV
  have hN := hfx V
  generalize fx k' U.af V = N at hn g4V hN
  let y' : N := ⟨y, (hN y).2 hyV⟩
  let E : IntermediateField k' N := K1.comap N.val
  let L : Subfield N := J.fieldRange.comap N.val.toRingHom
  let c : Subfield N := (algebraMap k' N).fieldRange
  let Γ : Set (RingAut N) := {γ | ∃ (σ : k' ≃+* k') (τ : RingAut U.KK), U.LiesOverWithActionFixing σ τ 1 ∅ ∧ (∀ z, τ (J z) = J z) ∧
    ∀ z : N, (γ z).1 = τ z.1}
  have hfin : FiniteDimensional E N := (finiteDimensional_and_genus_of_subfield_ne_bot (M' := E) hn ⟨y', hy⟩ fun h => hb <| by
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 h
    exact IntermediateField.mem_bot.2 ⟨x, congrArg Subtype.val hx⟩).1
  haveI : FiniteDimensional E.toSubfield N := hfin
  have ht : c ⊔ Subfield.closure (L : Set N) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have h1 : w.1 ∈ (adjoin k' (J '' fx k T.af V)).toSubfield := by rw [← g4V]; exact w.2
    rw [adjoin_toSubfield] at h1
    have h2 : Subfield.closure (Set.range (algebraMap k' U.KK) ∪ J '' fx k T.af V) ≤
        (c ⊔ Subfield.closure (L : Set N)).map N.val.toRingHom := by
      rw [Subfield.closure_le]
      rintro _ (⟨x, rfl⟩ | ⟨z, hz, rfl⟩)
      · exact ⟨algebraMap k' N x, (le_sup_left : c ≤ _) ⟨x, rfl⟩, rfl⟩
      · have : J z ∈ N := by rw [g4V]; exact subset_adjoin _ _ ⟨z, hz, rfl⟩
        exact ⟨⟨J z, this⟩, (le_sup_right : Subfield.closure (L : Set N) ≤ _) (Subfield.subset_closure ⟨z, rfl⟩), rfl⟩
    obtain ⟨w', hw', e⟩ := h2 h1
    rwa [← (Subtype.ext e : w' = w)]
  have key := eq_sup_inf_fixed_of_stable L c E.toSubfield Γ (L : Set N) (fun _ h => h) ht (by rintro _ ⟨x, rfl⟩; exact E.algebraMap_mem x)
    (fun z => ⟨by
      rintro ⟨x, hx⟩ γ ⟨σ, τ, -, h1, h2⟩
      refine Subtype.ext ?_
      have hx' : J x = z.1 := hx
      rw [h2, ← hx', h1], fun h => by
      refine g2 z.1 fun σ τ h0 h1 => ?_
      have hk : ∀ w, τ w ∈ N ↔ w ∈ N := fun w => by
        rw [hN, hN]
        refine forall₂_congr fun d _ => ?_
        have := h0.2.1 d w
        rw [MulAut.one_apply] at this
        rw [← this]
        exact τ.injective.eq_iff
      exact congrArg Subtype.val (h (dn_res N τ hk) ⟨σ, τ, h0, h1, fun _ => rfl⟩)⟩)
    (by
      rintro γ ⟨σ, τ, h0, -, h2⟩ z hz
      have : (γ z).1 ∈ K1 := by rw [h2]; exact hK σ τ h0 _ hz
      exact this)
  have h3 : c ⊔ (E.toSubfield ⊓ L) ≤
      (adjoin k' (J '' {z | J z ∈ K1 ∧ ∀ d ∈ V, T.af d z = z})).toSubfield.comap N.val.toRingHom := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (adjoin k' _).algebraMap_mem x
    · rintro w ⟨h1, x, hx⟩
      have hx' : J x = w.1 := hx
      refine subset_adjoin k' _ ⟨x, ⟨by rw [hx']; exact h1, fun d hd => J.injective ?_⟩, hx⟩
      rw [hE.eqv, hx']
      exact (hN _).1 w.2 d hd
  rw [← key] at h3
  exact h3 (show y' ∈ E.toSubfield from hy)

end ProPGrothendieck
