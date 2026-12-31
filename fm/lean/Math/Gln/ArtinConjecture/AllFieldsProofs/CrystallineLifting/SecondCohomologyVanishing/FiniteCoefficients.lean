import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.LocalDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GlobalDuality
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.TatePairingDefs
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath.FiniteModuleSecondCohomology
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p}

theorem cs (K : LimitField p) (w : Place p) : CompactSpace (Tate.Loc K.toSubgroup w) :=
  isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact

theorem ext1 {X : Type} {f : Tate.Loc K.toSubgroup w → X} (hf : IsLocallyConstant f) :
    ∃ F : 𝔾 p → X, PoitouTate₃.IsContinuousCochain1 F ∧ ∀ a : Tate.Loc K.toSubgroup w, F a = f a := by
  have := cs K w
  obtain ⟨U, hU⟩ := Selmer.uniform_right (T := Unit) (hf.comp_continuous continuous_fst)
  obtain ⟨r, rf, rH, re⟩ := PoitouTate₃.exists_rep (w.D ⊓ K.toSubgroup) U
  refine ⟨fun x => f ⟨r x, rH x⟩, ⟨U, fun a j hj => ?_⟩, fun a => ?_⟩
  · exact congrArg f (Subtype.ext (rf a j hj))
  · have h : (a : 𝔾 p)⁻¹ * r a ∈ U.toSubgroup := QuotientGroup.eq.1 (re a a.2).symm
    simpa using hU (a⁻¹ * ⟨r a, rH a⟩) h a ()

theorem ext2 {X : Type} {f : Tate.Loc K.toSubgroup w → Tate.Loc K.toSubgroup w → X}
    (hf : IsLocallyConstant (Function.uncurry f)) :
    ∃ F : 𝔾 p → 𝔾 p → X, PoitouTate₃.IsContinuousCochain2 F ∧ ∀ a b : Tate.Loc K.toSubgroup w, F a b = f a b := by
  have := cs K w
  obtain ⟨U, hU⟩ := Selmer.uniform_right hf
  obtain ⟨V, hV⟩ := Selmer.uniform_right (hf.comp_continuous continuous_swap)
  obtain ⟨r, rf, rH, re⟩ := PoitouTate₃.exists_rep (w.D ⊓ K.toSubgroup) (U ⊓ V)
  refine ⟨fun x y => f ⟨r x, rH x⟩ ⟨r y, rH y⟩, ⟨U ⊓ V, fun a j hj => funext fun y => ?_, fun x a j hj => ?_⟩,
    fun a b => ?_⟩
  · exact congrArg (f · _) (Subtype.ext (rf a j hj))
  · exact congrArg (f _) (Subtype.ext (rf a j hj))
  · have k : ∀ c : Tate.Loc K.toSubgroup w, (c : 𝔾 p)⁻¹ * r c ∈ (U ⊓ V).toSubgroup :=
      fun c => QuotientGroup.eq.1 (re c c.2).symm
    have h1 := hU (a⁻¹ * ⟨r a, rH a⟩) (k a).1 a ⟨r b, rH b⟩
    have h2 := hV (b⁻¹ * ⟨r b, rH b⟩) (k b).2 b a
    rw [mul_inv_cancel_left] at h1 h2
    exact h1.trans h2

def Sol {L M : Type} [Group L] [TopologicalSpace L] [AddCommGroup M] (act : L → M →+ M) (σ : L → L → M) : Set (L → M) :=
  {τ | IsLocallyConstant τ ∧ ∀ a b, σ a b = act a (τ b) - τ (a * b) + τ a}

theorem level {M : Type} [AddCommGroup M] [Finite M] (t : IsTorsionKilledByPow p M) (act : Tate.Loc K.toSubgroup w → M →+ M)
    (ha : IsLocallyConstant act) (h1 : ∀ x, act 1 x = x) (hm : ∀ a b x, act (a * b) x = act a (act b x))
    (σ : Tate.Loc K.toSubgroup w → Tate.Loc K.toSubgroup w → M) (hs : IsLocallyConstant (Function.uncurry σ))
    (hz : ∀ a b d, act a (σ b d) - σ (a * b) d + σ a (b * d) - σ a b = 0)
    (hk : ∀ (A : Type) [AddCommGroup A], IsTorsionKilledByPow p A → ∀ φ : M →+ A,
      (∀ (g : Tate.Loc K.toSubgroup w) x, φ (act g x) = pmul (ArtinSoluble.eps p g : ℤ_[p]) (φ x)) → ∀ a b, φ (σ a b) = 0) :
    (Sol act σ).Finite ∧ (Sol act σ).Nonempty := by
  classical
  have := cs K w
  obtain ⟨n, hn⟩ := t
  obtain ⟨ρ, sρ, eρ⟩ := ext1 ha
  obtain ⟨ρi, sρi, eρi⟩ := ext1 (ha.comp_continuous continuous_inv)
  obtain ⟨C, sC, eC⟩ := ext2 hs
  have tA := IsTorsionKilledByPow.zmod (p := p) n
  let ρ' : 𝔾 p → (M →+ ZMod (p ^ n)) →+ (M →+ ZMod (p ^ n)) := fun g =>
    AddMonoidHom.mk' (fun f => (PoitouTate₃.tw (PoitouTate₃.epsL p) (ZMod (p ^ n)) g).comp (f.comp (ρi g))) fun _ _ => by ext; simp
  have sρ' : PoitouTate₃.IsContinuousCochain1 ρ' := PoitouTate₃.IsContinuousCochain1.comp₂ PoitouTate₃.isContinuousCochain1_twist sρi fun (T : ZMod (p ^ n) →+ ZMod (p ^ n)) (R : M →+ M) =>
    AddMonoidHom.mk' (fun f : M →+ ZMod (p ^ n) => T.comp (f.comp R)) fun _ _ => by ext; simp
  have i1 : ∀ a : Tate.Loc K.toSubgroup w, ∀ x, act a⁻¹ (act a x) = x := fun a x => by
    rw [← hm, inv_mul_cancel, h1]
  have d : PoitouTate₃.IsDual (PoitouTate₃.epsL p) (w.D ⊓ K.toSubgroup) ρ ρ' AddMonoidHom.eval := {
    left := ⟨‹_›, ⟨n, hn⟩, sρ,
      ⟨fun x => (DFunLike.congr_fun (eρ 1) x).trans (h1 x), fun a ha' b hb x => by
        rw [show ρ a = _ from eρ ⟨a, ha'⟩, show ρ b = _ from eρ ⟨b, hb⟩,
          show ρ (a * b) = _ from eρ (⟨a, ha'⟩ * ⟨b, hb⟩), hm]⟩⟩
    right := ⟨DFunLike.finite _, ⟨n, fun f => AddMonoidHom.ext fun x => by
        rw [AddMonoidHom.smul_apply]; simp⟩, sρ',
      ⟨fun f => AddMonoidHom.ext fun x => by
        show PoitouTate₃.tw _ _ 1 (f (ρi 1 x)) = f x
        rw [show ρi 1 = _ from eρi 1]
        simp [PoitouTate₃.tw, h1, pmul_one tA],
      fun a ha' b hb f => AddMonoidHom.ext fun x => by
        show PoitouTate₃.tw _ _ (a * b) (f (ρi (a * b) x)) = PoitouTate₃.tw _ _ a (PoitouTate₃.tw _ _ b (f (ρi b (ρi a x))))
        rw [show ρi a = _ from eρi ⟨a, ha'⟩, show ρi b = _ from eρi ⟨b, hb⟩,
          show ρi (a * b) = _ from eρi (⟨a, ha'⟩ * ⟨b, hb⟩)]
        simp [PoitouTate₃.tw, pmul_mul tA]
        rw [← hm, ← mul_inv_rev]
        rfl⟩⟩
    tors := tA
    cyclic := inferInstance
    equiv := fun g hg x y => by
      show PoitouTate₃.tw _ _ g (y (ρi g (ρ g x))) = _
      rw [show ρ g = _ from eρ ⟨g, hg⟩, show ρi g = _ from eρi ⟨g, hg⟩, Function.comp_apply, i1]
      rfl
    sepLeft := fun x hx => PoitouTate₃.eq_zero_of_hom (n := p ^ n) hn x hx
    sepRight := fun _ h => AddMonoidHom.ext h }
  have zC : PoitouTate₃.Z2 ρ (w.D ⊓ K.toSubgroup) C := ⟨sC, fun a ha' b hb e he => by
    rw [PoitouTate₃.d2, show ρ a = _ from eρ ⟨a, ha'⟩, show C b e = _ from eC ⟨b, hb⟩ ⟨e, he⟩,
      show C (a * b) e = _ from eC (⟨a, ha'⟩ * ⟨b, hb⟩) ⟨e, he⟩,
      show C a (b * e) = _ from eC ⟨a, ha'⟩ (⟨b, hb⟩ * ⟨e, he⟩), show C a b = _ from eC ⟨a, ha'⟩ ⟨b, hb⟩]
    exact hz _ _ _⟩
  obtain ⟨u, su, hu⟩ := (PoitouTate₃.localDuality_limitField K w).two d zC fun y hy => by
    have e : ∀ g : Tate.Loc K.toSubgroup w, ∀ x, y (act g x) = pmul (ArtinSoluble.eps p g : ℤ_[p]) (y x) := fun g x => by
      conv_lhs => rw [← hy g g.2]
      show PoitouTate₃.tw _ _ (g : 𝔾 p) (y (ρi g (act g x))) = _
      rw [eρi g, Function.comp_apply, i1]
      rfl
    have zero : PoitouTate₃.Z2 (PoitouTate₃.tw (PoitouTate₃.epsL p) (ZMod (p ^ n))) (w.D ⊓ K.toSubgroup) (fun a b => y (C a b)) :=
      ⟨sC.comp _, fun a ha' b hb x hx => by
        simp only [PoitouTate₃.d2, show C b x = _ from eC ⟨b, hb⟩ ⟨x, hx⟩,
          show C (a * b) x = _ from eC (⟨a, ha'⟩ * ⟨b, hb⟩) ⟨x, hx⟩,
          show C a (b * x) = _ from eC ⟨a, ha'⟩ (⟨b, hb⟩ * ⟨x, hx⟩), show C a b = _ from eC ⟨a, ha'⟩ ⟨b, hb⟩,
          hk _ tA y e, map_zero, sub_zero, add_zero]⟩
    refine ((PoitouTate₃.isInvL K w).eq_zero tA zero).2 ⟨fun _ => 0, PoitouTate₃.IsContinuousCochain1.const 0, fun a ha' b hb => ?_⟩
    show y (C a b) = _
    rw [show C a b = _ from eC ⟨a, ha'⟩ ⟨b, hb⟩, hk _ tA y e]
    simp [PoitouTate₃.d1]
  let τ : Tate.Loc K.toSubgroup w → M := fun a => u a
  have hτ : τ ∈ Sol act σ := ⟨su.isLocallyConstant.comp_continuous continuous_subtype_val, fun a b => by
    have := hu a a.2 b b.2
    rw [eC a b] at this
    rw [this, PoitouTate₃.d1, eρ a]
    rfl⟩
  refine ⟨?_, τ, hτ⟩
  have c0 : Nat.card (PoitouTate₃.resSet (w.D ⊓ K.toSubgroup) {h | PoitouTate₃.Z1 ρ (w.D ⊓ K.toSubgroup) h}) ≠ 0 := by
    rw [PoitouTate₃.eulerL w d]
    have := d.right.finite
    have : Nonempty (PoitouTate₃.H0 ρ' (w.D ⊓ K.toSubgroup)) := ⟨⟨0, fun a _ => map_zero _⟩⟩
    exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') Nat.card_pos.ne'
  have fin := Set.finite_coe_iff.1 (Nat.finite_of_card_ne_zero c0)
  refine (fin.image fun h : Tate.Loc K.toSubgroup w → M => τ + h).subset fun x hx => ⟨x - τ, ?_, add_sub_cancel τ x⟩
  obtain ⟨F, sF, eF⟩ := ext1 (hx.1.comp₂ hτ.1 (· - ·))
  refine ⟨F, ⟨sF, fun a ha' b hb => ?_⟩, funext eF⟩
  rw [show F a = _ from eF ⟨a, ha'⟩, show F b = _ from eF ⟨b, hb⟩, show F (a * b) = _ from eF (⟨a, ha'⟩ * ⟨b, hb⟩),
    show ρ a = _ from eρ ⟨a, ha'⟩, map_sub]
  have e := (hx.2 ⟨a, ha'⟩ ⟨b, hb⟩).symm.trans (hτ.2 ⟨a, ha'⟩ ⟨b, hb⟩)
  rw [← sub_eq_zero] at e ⊢
  exact (neg_eq_zero.1 ((by abel_nf : _ = _).trans e))

end ArtinAllFieldsProofs.CrystallinePath.FiniteModuleSecondCohomology
end
