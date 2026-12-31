import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.GluedExtension.ConjugatedMaps

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] {k n : ℕ} {S : NodalGraphShape k n}
  {B : Fin (S.r + 1) → Type} [∀ v : Fin (S.r + 1), Group (B v)] {pr : ∀ v : Fin (S.r + 1), B v →* Γ}
  {y : ∀ v : Fin (S.r + 1), S.Fa v → (pr v).ker} {Q : ∀ e : Fin k, Subgroup (B (S.vt e) × B (S.vo e))}
  {F : Type} [Group F] {i : ∀ v : Fin (S.r + 1), (pr v).ker →* F} {t : Fin k → F}
variable {H : Type} [Group H] (A : am_H pr Q H)
variable [TopologicalSpace Γ] [T2Space Γ] [∀ v : Fin (S.r + 1), TopologicalSpace (B v)]
  [∀ v : Fin (S.r + 1), IsTopologicalGroup (B v)] [∀ v : Fin (S.r + 1), CompactSpace (B v)]
  [∀ v : Fin (S.r + 1), T2Space (B v)]
  [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
variable [TopologicalSpace H]

omit [∀ v : Fin (S.r + 1), T2Space (B v)] in
theorem am_act (hpr : ∀ v, Continuous (pr v)) (hP : ProP p F) (hU : IsProPFundamentalGroup p y i t) (hV : ProPUniversalProperty p y i t)
    (hK : am_K Q i t) (hy : ∀ e, ((y _ (S.ft e) : B _), (y _ (S.fo e) : B _)⁻¹) ∈ Q e)
    (hβ : ∀ v, Continuous (A.β v)) (hη : ∀ e, Continuous (A.η e)) :
    ∃ (ρ : H →* MulAut F) (q : H → Fin (S.r + 1) → F), (Continuous fun z : H × F => ρ z.1 z.2) ∧
      (∀ v, Continuous fun h => q h v) ∧ (∀ h, q h 0 = 1) ∧
      (∀ h, Over i t (am_φ A i h) (am_s A i t h) (ρ h).toMonoidHom (q h)) ∧
      (∀ g h v, q (g * h) v = ρ g (q h v) * q g v) ∧
      (∀ (h : A.σ.ker) (f : F), ρ h f = i 0 (am_b A 0 h) * f * (i 0 (am_b A 0 h))⁻¹) ∧
      ∀ (h : A.σ.ker) (v : Fin (S.r + 1)), q h v = i 0 (am_b A 0 h) * (i v (am_b A v h))⁻¹ := by
  have : ∀ v, CompactSpace (pr v).ker := fun v =>
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage (hpr v) : IsClosed ((pr v).ker : Set (B v))).isCompact
  have hφ : ∀ v, Continuous fun z : H × (pr v).ker => am_φ A i z.1 v z.2 := fun v =>
    (hU.1 v).comp (Continuous.subtype_mk ((((hβ v).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).mul ((hβ v).comp continuous_fst).inv) _)
  have hs : ∀ e, Continuous fun h => am_s A i t h e := fun e =>
    (((hU.1 _).comp (Continuous.subtype_mk ((hβ _).mul (continuous_fst.comp (hη e)).inv) _)).mul
      continuous_const).mul
      ((hU.1 _).comp (Continuous.subtype_mk ((hβ _).mul (continuous_snd.comp (hη e)).inv) _)).inv
  have hE := fun h => hV F hP (am_φ A i h) (am_s A i t h)
    (fun v => by
      have := (hφ v).comp (Continuous.prodMk_right h)
      exact this) (am_cmp A hK hy h)
  choose a ha hu using hE
  have hm : ∀ g h, ((a g).1.comp (a h).1, fun v => (a g).1 ((a h).2 v) * (a g).2 v) = a (g * h) := fun g h =>
    hu _ _ ⟨(ha g).1.comp (ha h).1, by simp [(ha g).2.1, (ha h).2.1], am_over_mul A (ha g).2.2 (ha h).2.2⟩
  have hk : ∀ h : A.σ.ker, ((MulAut.conj (i 0 (am_b A 0 h))).toMonoidHom,
      fun v => i 0 (am_b A 0 h) * (i v (am_b A v h))⁻¹) = a h := fun h =>
    hu _ _ ⟨(continuous_const.mul continuous_id).mul continuous_const, mul_inv_cancel _, am_over_ker A hK h _⟩
  have hm1 : ∀ g h f, (a (g * h)).1 f = (a g).1 ((a h).1 f) := fun g h f => by rw [← hm]; rfl
  have h1 : ∀ f, (a 1).1 f = f := fun f => by
    have := hk 1
    rw [OneMemClass.coe_one] at this
    rw [← this]
    simp
  let ρ : H →* MulAut F := MonoidHom.mk' (fun h =>
    { toFun := (a h).1
      invFun := (a h⁻¹).1
      left_inv := fun f => by rw [← hm1, inv_mul_cancel, h1]
      right_inv := fun f => by rw [← hm1, mul_inv_cancel, h1]
      map_mul' := map_mul _ }) fun g h => MulEquiv.ext (hm1 g h)
  obtain ⟨c1, c2⟩ := am_par hP hU (am_φ A i) (am_s A i t) (fun h => (a h).1) (fun h => (a h).2) hφ hs
    (am_cmp A hK hy) (fun h => (ha h).1) (fun h => (ha h).2.1) fun h => (ha h).2.2
  refine ⟨ρ, fun h => (a h).2, c1, c2, fun h => (ha h).2.1, fun h => (ha h).2.2, fun g h v => ?_, fun h f => ?_,
    fun h v => ?_⟩
  · exact (congrFun (congrArg Prod.snd (hm g h)) v).symm
  · change (a h).1 f = _
    rw [← hk]; rfl
  · exact (congrFun (congrArg Prod.snd (hk h)) v).symm

theorem am_desc {H B E : Type} [Group H] [TopologicalSpace H] [CompactSpace H] [Group B] [TopologicalSpace B]
    [T2Space B] [Group E] [TopologicalSpace E] (b : H →* B) (hb : Continuous b) (hs : Function.Surjective b)
    (u : H →* E) (hu : Continuous u) (hk : ∀ h, b h = 1 → u h = 1) :
    ∃ J : B →* E, Continuous J ∧ ∀ h, J (b h) = u h := by
  let J : B →* E := b.liftOfSurjective hs ⟨u, hk⟩
  have hJ : ∀ h, J (b h) = u h := fun h => b.liftOfRightInverse_comp_apply _ _ _ h
  refine ⟨J, (hb.isClosedMap.isQuotientMap hb hs).continuous_iff.2 ?_, hJ⟩
  rwa [show J ∘ b = u from funext hJ]

end
end AbsoluteGrothendieck.NodalDataConverse
