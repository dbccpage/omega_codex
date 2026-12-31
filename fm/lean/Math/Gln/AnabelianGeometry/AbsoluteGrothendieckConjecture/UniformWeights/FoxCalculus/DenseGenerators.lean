import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.SemidirectProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.Basic

namespace AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def leftTranslationRep (G : Type) [Group G] : Representation (ZMod p) G (G → ZMod p) where
  toFun x :=
    { toFun := fun f z => f (x⁻¹ * z)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext z
    simp
  map_mul' x x' := by
    apply LinearMap.ext
    intro f
    funext z
    simp [Module.End.mul_apply, mul_assoc]

def semidirectPairEquivProd {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M]
    (r : Representation (ZMod p) G M) : semidirectPair p r ≃ M × G where
  toFun s := (s.m, s.y)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem finite_and_isPGroup_semidirect {G M : Type} [Group G] [AddCommGroup M] [Module (ZMod p) M] [Finite G] [Finite M]
    (r : Representation (ZMod p) G M) (hM : ∃ k : ℕ, Nat.card M = p ^ k) (hG : IsPGroup p G) :
    Finite (semidirectPair p r) ∧ IsPGroup p (semidirectPair p r) := by
  haveI : Finite (semidirectPair p r) := Finite.of_equiv _ (semidirectPairEquivProd p r).symm
  refine ⟨inferInstance, ?_⟩
  obtain ⟨k, hk⟩ := hM
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := p)).mp hG
  apply IsPGroup.of_card (n := k + n)
  rw [Nat.card_congr (semidirectPairEquivProd p r), Nat.card_prod, hk, hn, pow_add]

theorem isLocallyConstant_quotient_mk_of_isOpen {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (N : Subgroup Γ)
    [N.Normal] (hN : IsOpen (N : Set Γ)) : IsLocallyConstant (QuotientGroup.mk' N : Γ → Γ ⧸ N) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro c
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N c
  have e : (QuotientGroup.mk' N : Γ → Γ ⧸ N) ⁻¹' {QuotientGroup.mk' N x} =
      (fun z => x⁻¹ * z) ⁻¹' (N : Set Γ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply, SetLike.mem_coe]
    rw [eq_comm, QuotientGroup.eq]
  rw [e]
  exact hN.preimage (continuous_const_mul x⁻¹)

section
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ]

theorem finite_and_isPGroup_quotient_of_proP (hP : ProP p Γ) (N : Subgroup Γ) [N.Normal] (hN : IsOpen (N : Set Γ)) :
    Finite (Γ ⧸ N) ∧ IsPGroup p (Γ ⧸ N) := by
  haveI : Finite (Γ ⧸ N) := N.quotient_finite_of_isOpen hN
  obtain ⟨n, hn⟩ := hP N hN inferInstance
  exact ⟨inferInstance, IsPGroup.of_card (n := n) (by rw [← Subgroup.index_eq_card]; exact hn)⟩

theorem eq_top_of_isClosed_of_surface_generators_mem {g : ℕ} {a b : Fin g → (⊤ : Subgroup Γ)} (hP : ProP p Γ) (hS : SurfSys p ⊤ g a b)
    (H : Subgroup Γ) (hH : IsClosed (H : Set Γ)) (ha : ∀ j, (a j : Γ) ∈ H)
    (hb : ∀ j, (b j : Γ) ∈ H) : H = ⊤ := by
  classical
  rw [eq_top_iff]
  intro y _
  by_contra hy
  have hU : IsOpen {z : Γ | y * z ∉ H} := hH.isOpen_compl.preimage (continuous_const_mul y)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU (by simpa using hy)
  let N' : Subgroup Γ := N.toOpenSubgroup.toSubgroup
  have : N'.Normal := N.isNormal'
  have hNo : IsOpen (N' : Set Γ) := N.toOpenSubgroup.isOpen'
  obtain ⟨hGf, hGp⟩ := finite_and_isPGroup_quotient_of_proP p hP N' hNo
  let G := Γ ⧸ N'
  let K : Subgroup G := H.map (QuotientGroup.mk' N')
  let r := leftTranslationRep p G
  obtain ⟨hPf, hPp⟩ := finite_and_isPGroup_semidirect p r ⟨Nat.card G, by rw [Nat.card_fun, Nat.card_zmod]⟩ hGp
  let f₀ : G → ZMod p := fun z => if z ∈ K then 1 else 0
  let u : semidirectPair p r := ⟨f₀, 1⟩
  have hconj : ∀ x : G, u * ⟨0, x⟩ * u⁻¹ = ⟨f₀ - r x f₀, x⟩ := by
    intro x
    refine semidirectPair.ext ?_ ?_
    · show f₀ + r 1 0 + r (1 * x) (-(r 1⁻¹ f₀)) = f₀ - r x f₀
      simp [sub_eq_add_neg]
    · show (1 : G) * x * 1⁻¹ = x
      simp
  let s₀ : G →* semidirectPair p r := crossedHomSection r (fun _ => 0) (fun _ _ => by simp)
  let π : (⊤ : Subgroup Γ) →* G := (QuotientGroup.mk' N').comp (⊤ : Subgroup Γ).subtype
  let t₁ : (⊤ : Subgroup Γ) →* semidirectPair p r := s₀.comp π
  let t₂ : (⊤ : Subgroup Γ) →* semidirectPair p r := (MulAut.conj u).toMonoidHom.comp t₁
  have hπl : IsLocallyConstant π := (isLocallyConstant_quotient_mk_of_isOpen N' hNo).comp_continuous continuous_subtype_val
  have h1l : IsLocallyConstant t₁ := hπl.comp s₀
  have h2l : IsLocallyConstant t₂ := h1l.comp (fun s => u * s * u⁻¹)
  have hfix : ∀ x ∈ K, r x f₀ = f₀ := by
    intro x hx
    funext z
    show f₀ (x⁻¹ * z) = f₀ z
    simp only [f₀]
    rw [Subgroup.mul_mem_cancel_left K (K.inv_mem hx)]
  have hK : ∀ z : (⊤ : Subgroup Γ), (z : Γ) ∈ H → t₂ z = t₁ z := by
    intro z hz
    show u * ⟨0, π z⟩ * u⁻¹ = ⟨0, π z⟩
    rw [hconj, hfix (π z) (Subgroup.mem_map_of_mem _ hz), sub_self]
  obtain ⟨t, -, hu⟩ := hS.2.2 (semidirectPair p r) hPp (fun j => t₁ (a j)) (fun j => t₁ (b j))
    (by rw [prod_commutator_map t₁ a b, hS.2.1, map_one])
  have e1 := hu t₁ ⟨h1l, fun _ => rfl, fun _ => rfl⟩
  have e2 := hu t₂ ⟨h2l, fun j => hK _ (ha j), fun j => hK _ (hb j)⟩
  have e := congrArg (fun s : semidirectPair p r => s.m (π ⟨y, Subgroup.mem_top y⟩))
    (DFunLike.congr_fun (e2.trans e1.symm) ⟨y, Subgroup.mem_top y⟩)
  have e' : (f₀ - r (π ⟨y, Subgroup.mem_top y⟩) f₀) (π ⟨y, Subgroup.mem_top y⟩) = 0 := by
    have h := e
    simp only [t₂, t₁, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h
    rw [show s₀ (π ⟨y, Subgroup.mem_top y⟩) = ⟨0, π ⟨y, Subgroup.mem_top y⟩⟩ from rfl, hconj] at h
    exact h
  have hr1 : r (π ⟨y, Subgroup.mem_top y⟩) f₀ (π ⟨y, Subgroup.mem_top y⟩) = 1 := by
    show f₀ ((π ⟨y, Subgroup.mem_top y⟩)⁻¹ * π ⟨y, Subgroup.mem_top y⟩) = 1
    rw [inv_mul_cancel]
    simp [f₀, K.one_mem]
  rw [Pi.sub_apply, hr1, sub_eq_zero] at e'
  have hyK : π ⟨y, Subgroup.mem_top y⟩ ∈ K := by
    by_contra h
    simp only [f₀, h, if_false] at e'
    exact zero_ne_one e'
  obtain ⟨h, hhH, hh⟩ := Subgroup.mem_map.mp hyK
  have hn : y⁻¹ * h ∈ N' := QuotientGroup.eq.mp hh.symm
  have := hN hn
  simp only [Set.mem_ofPred_eq, mul_inv_cancel_left] at this
  exact this hhH
end

end
end AbsoluteGrothendieck.UniformWeights.HasFoxDerivativePresentation
