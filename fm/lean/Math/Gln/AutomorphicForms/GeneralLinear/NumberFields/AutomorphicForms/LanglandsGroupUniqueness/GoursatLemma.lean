import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Lemmas

open Filter Topology Matrix Function
open GaussianFoundations.Lie (IsLie)
open ModelCorollaries.Statement (Rep)

namespace GeneralLinearForms.Unique
namespace AdjointP
variable {G G' : Cpt}

theorem goursat (P : Subgroup (G × G')) (k : IsClosed (P : Set (G × G'))) (N : Subgroup G) (N' : Subgroup G') [N.Normal] [N'.Normal]
    (c : IsClosed (N : Set G)) (c' : IsClosed (N' : Set G')) (s : ∀ g, ∃ g', (g, g') ∈ P) (s' : ∀ g', ∃ g, (g, g') ∈ P) (n : ∀ p ∈ P, p.1 ∈ N ↔ p.2 ∈ N') :
    ∃ e : G ⧸ N ≃ₜ* G' ⧸ N', ∀ p ∈ P, e (QuotientGroup.mk p.1) = QuotientGroup.mk p.2 := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 k.isCompact
  let a : P →* G ⧸ N := (QuotientGroup.mk' N).comp ((MonoidHom.fst G G').comp P.subtype)
  let b : P →* G' ⧸ N' := (QuotientGroup.mk' N').comp ((MonoidHom.snd G G').comp P.subtype)
  have ca : Continuous a := QuotientGroup.continuous_mk.comp (continuous_fst.comp continuous_subtype_val)
  have cb : Continuous b := QuotientGroup.continuous_mk.comp (continuous_snd.comp continuous_subtype_val)
  have sa : Surjective a := QuotientGroup.forall_mk.2 fun g => (s g).elim fun g' h => ⟨⟨_, h⟩, rfl⟩
  have sb : Surjective b := QuotientGroup.forall_mk.2 fun g => (s' g).elim fun g' h => ⟨⟨_, h⟩, rfl⟩
  have ker : a.ker = b.ker := Subgroup.ext fun p => (QuotientGroup.eq_one_iff _).trans ((n p p.2).trans (QuotientGroup.eq_one_iff _).symm)
  let e : G ⧸ N ≃* G' ⧸ N' := (QuotientGroup.quotientKerEquivOfSurjective a sa).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq ker).trans (QuotientGroup.quotientKerEquivOfSurjective b sb))
  have he (p : P) : e (a p) = b p := by
    have : (QuotientGroup.quotientKerEquivOfSurjective a sa).symm (a p) = QuotientGroup.mk p := (MulEquiv.symm_apply_eq _).2 rfl
    simp only [e, MulEquiv.trans_apply, this]; rfl
  refine ⟨⟨e, (ca.isClosedMap.isQuotientMap ca sa).continuous_iff.2 (cb.congr fun p => (he p).symm),
    (cb.isClosedMap.isQuotientMap cb sb).continuous_iff.2 (ca.congr fun p => ?_)⟩, fun p m => he ⟨p, m⟩⟩
  exact ((MulEquiv.symm_apply_eq e).2 (he p).symm).symm

theorem isClosed_cen {Γ : Cpt} (γ : G →ₜ* Γ) : IsClosed (IdentityComponentCentre γ : Set G) := (isClosed_continuousHomKer γ).inter (Set.isClosed_centralizer _)
end AdjointP

theorem s_adjoint (h33 : St_full) (h38 : St_limit) : St_adjoint := fun G G' Γ _ γ γ' S h => by
  obtain ⟨Φ, ⟨-, φ, hφ⟩, al⟩ := h38 G G' Γ γ γ' S h
  have one := (h33 G G' Γ γ γ' S h).1
  have cj (g : G) (x : componentMapKernel γ) : g * x * g⁻¹ ∈ componentMapKernel γ := Subgroup.Normal.conj_mem inferInstance _ x.2 g
  let P : Subgroup (G × G') :=
    { carrier := {p | γ p.1 = γ' p.2 ∧ ∀ x : componentMapKernel γ, (φ ⟨_, cj p.1 x⟩).1 = p.2 * φ x * p.2⁻¹}
      one_mem' := ⟨by simp, fun x => by simp⟩
      mul_mem' := fun {p q} a b => ⟨by simp [a.1, b.1], fun x => by
        have := a.2 ⟨_, cj q.1 x⟩
        rw [b.2] at this
        simpa [mul_assoc] using this⟩
      inv_mem' := fun {p} a => ⟨by simp [a.1], fun x => by
        have := a.2 ⟨_, cj p.1⁻¹ x⟩
        simp only [inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, Subtype.coe_eta] at this
        simp [this, mul_assoc]⟩ }
  have k : IsClosed (P : Set (G × G')) := (isClosed_eq (by fun_prop) (by fun_prop)).inter (by
    show IsClosed {p : G × G' | ∀ x : componentMapKernel γ, (φ ⟨_, cj p.1 x⟩).1 = p.2 * φ x * p.2⁻¹}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_subtype_val.comp (φ.continuous.comp (Continuous.subtype_mk (by fun_prop) _))) (by fun_prop))
  have CP (C : Subgroup (G × G')) (l : Φ ≤ C) (i : Inside C S) : C ≤ P := fun p m => ⟨h.2.2.1.same _ _ (i p m), fun x => by
    have := C.mul_mem (l ((hφ _).2 ⟨⟨_, cj p.1 x⟩, rfl⟩)) (C.inv_mem (C.mul_mem (C.mul_mem m (l ((hφ _).2 ⟨x, rfl⟩))) (C.inv_mem m)))
    exact mul_inv_eq_one.1 ((one _ _ (i _ this)).1 (mul_inv_cancel _))⟩
  have s (g) : ∃ g', S g g' ∧ (g, g') ∈ P := by
    obtain ⟨C, l, i, g', m⟩ := al g
    exact ⟨g', i _ m, CP C l i m⟩
  have ΦP : Φ ≤ P := (al 1).elim fun C c => c.1.trans (CP C c.1 c.2.1)
  obtain ⟨e, he⟩ := AdjointP.goursat P k (IdentityComponentCentre γ) (IdentityComponentCentre γ') (AdjointP.isClosed_cen γ) (AdjointP.isClosed_cen γ') (fun g => (s g).imp fun _ => And.right)
    (fun g' => by
      obtain ⟨g, e⟩ := h.1.1 (γ' g')
      obtain ⟨y, -, m⟩ := s g
      have q : y⁻¹ * g' ∈ componentMapKernel γ' := by rw [mem_continuousHomKer_iff, map_mul, map_inv, ← e, ← show γ g = γ' y from m.1, inv_mul_cancel]
      have := P.mul_mem m (ΦP ((hφ _).2 ⟨φ.symm ⟨_, q⟩, rfl⟩))
      exact ⟨_, by simpa using this⟩)
    (fun p m => and_congr (by simp only [Subgroup.coe_toSubmonoid, SetLike.mem_coe, mem_continuousHomKer_iff, show γ p.1 = γ' p.2 from m.1]) ⟨fun c y hy => by
      obtain ⟨x, e⟩ := φ.surjective ⟨y, hy⟩
      have := m.2 x
      rw [show (⟨_, cj p.1 x⟩ : componentMapKernel γ) = x from Subtype.ext (by simp [← c x x.2]), e] at this
      exact eq_mul_inv_iff_mul_eq.1 this, fun c y hy => by
      have := m.2 ⟨y, hy⟩
      rw [← c _ (φ ⟨y, hy⟩).2, mul_inv_cancel_right] at this
      exact (mul_inv_eq_iff_eq_mul.1 (congrArg Subtype.val (φ.injective (Subtype.ext this)))).symm⟩)
  exact ⟨e, fun g => (s g).imp fun g' m => ⟨m.1, he _ m.2⟩⟩

end GeneralLinearForms.Unique
