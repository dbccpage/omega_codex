import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open ProPGrothendieck.FW

namespace Average

section trace
variable {Γ R V V' : Type*} [Group Γ] (H : Subgroup Γ) [Fintype (Γ ⧸ H)] [AddCommGroup V]
  [AddCommGroup V']

section ring
variable [CommRing R] [Module R V] [Module R V'] (ρ : Representation R Γ V)
  (ρ' : Representation R Γ V')

def relativeTrace : Module.End R (V →ₗ[R] V') := ∑ q : Γ ⧸ H, ρ.linHom ρ' q.out

theorem relativeTrace_apply (f : V →ₗ[R] V') (v : V) :
    relativeTrace H ρ ρ' f v = ∑ q : Γ ⧸ H, ρ' q.out (f (ρ q.out⁻¹ v)) := by
  simp [relativeTrace]

theorem relativeTrace_comm {f : V →ₗ[R] V'} (hf : ∀ h ∈ H, ∀ v, f (ρ h v) = ρ' h (f v)) (g : Γ)
    (v : V) : relativeTrace H ρ ρ' f (ρ g v) = ρ' g (relativeTrace H ρ ρ' f v) := by
  rw [relativeTrace_apply, relativeTrace_apply, map_sum]
  refine (Fintype.sum_bijective _ (MulAction.bijective g) _ _ fun q => ?_).symm
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H (g • q.out)
  rw [MulAction.Quotient.mk_smul_out] at hh
  simp [hh, hf _ (H.inv_mem h.2)]

end ring

variable [Field R] [CharZero R] [Module R V]

theorem exists_isCompl (ρ : Representation R Γ V) {W W' : Submodule R V}
    (hW : ∀ g, W.map (ρ g) ≤ W) (hW' : ∀ h ∈ H, W'.map (ρ h) ≤ W') (hc : IsCompl W W') :
    ∃ W'' : Submodule R V, (∀ g, W''.map (ρ g) ≤ W'') ∧ IsCompl W W'' := by
  obtain ⟨p, hp, hp'⟩ : ∃ p : V →ₗ[R] V, (∀ x : W, p x = x) ∧ ∀ x : W', p x = 0 :=
    ⟨.ofIsCompl hc W.subtype 0, fun _ => by simp, fun _ => by simp⟩
  simp only [Subtype.forall] at hp hp'
  have hsplit (v : V) : ∃ x ∈ W, ∃ y ∈ W', x + y = v :=
    Submodule.mem_sup.1 (hc.sup_eq_top.ge Submodule.mem_top)
  have hmem (v : V) : p v ∈ W := by
    obtain ⟨x, hx, y, hy, rfl⟩ := hsplit v
    rwa [map_add, hp x hx, hp' y hy, add_zero]
  have hcomm : ∀ h ∈ H, ∀ v, p (ρ h v) = ρ h (p v) := fun h hh v => by
    obtain ⟨x, hx, y, hy, rfl⟩ := hsplit v
    simp [hp x hx, hp' y hy, hp _ (hW h ⟨x, hx, rfl⟩), hp' _ (hW' h hh ⟨y, hy, rfl⟩)]
  have hproj : LinearMap.IsProj W ((Fintype.card (Γ ⧸ H) : R)⁻¹ • relativeTrace H ρ ρ p) := by
    refine ⟨fun v => ?_, fun v hv => ?_⟩ <;> rw [LinearMap.smul_apply, relativeTrace_apply]
    · exact W.smul_mem _ (W.sum_mem fun q _ => hW _ ⟨_, hmem _, rfl⟩)
    · simp [fun g => hp _ (hW g ⟨v, hv, rfl⟩), ← Nat.cast_smul_eq_nsmul R]
  refine ⟨_, fun g => ?_, hproj.isCompl⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.smul_apply, relativeTrace_comm H ρ ρ hcomm, ← map_smul]
  exact (congrArg (ρ g) hv).trans (map_zero _)

end trace

variable {k : Type} [Field k]

theorem exists_finiteIndex [CharZero k] [Algebra.IsAlgebraic ℚ k] (Γ : Subgroup (RingAut k))
    (S : Finset k) : ∃ H : Subgroup Γ, H.FiniteIndex ∧ ∀ g, g ∈ H ↔ ∀ c ∈ S, g.1 c = c := by
  refine ⟨⨅ c ∈ S, MulAction.stabilizer Γ c, Subgroup.finiteIndex_iInf' _ fun c _ => ⟨?_⟩,
    fun g => by simp only [Subgroup.mem_iInf]; rfl⟩
  rw [MulAction.index_stabilizer]
  refine Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self c)
    (((minpoly ℚ c).rootSet_finite k).subset ?_)
  rintro _ ⟨g, rfl⟩
  exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c),
    minpoly.aeval_algHom ℚ g.1.toRingHom.toRatAlgHom c⟩

def galoisGroup (X : Fam k) : Subgroup (RingAut k) where
  carrier := {g | ∃ u, X.Ga g u}
  one_mem' := ⟨_, galoisAction_one₂ X⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, galoisAction_mul₂ h h'⟩
  inv_mem' := fun ⟨_, h⟩ => exists_galoisAction_inv h

theorem exists_representation {X : Fam k} {Γ : Subgroup (RingAut k)} (hΓ : Γ ≤ galoisGroup X)
    {l w : ℕ} [Fact l.Prime] {b : (Fin w → ℚ_[l]) →+ X.T} (hb : Fam.Bs b) :
    ∃ (α : Representation ℤ Γ X.T) (ρ : Representation ℚ_[l] Γ (Fin w → ℚ_[l])),
      (∀ g : Γ, X.Ga g (α g).toAddMonoidHom) ∧ ∀ g, Fam.On b b (α g).toAddMonoidHom (ρ g) := by
  choose u hu using fun g : Γ => (hΓ g.2 : ∃ u, X.Ga g u)
  choose M hM using fun g => exists_on hb hb (u g)
  have hone : u 1 = .id _ := galoisAction_torsion_unique (hu 1) (galoisAction_one₂ X)
  have hmul (g h) : u (g * h) = (u g).comp (u h) := galoisAction_torsion_unique (hu _) (galoisAction_mul₂ (hu g) (hu h))
  exact ⟨⟨⟨fun g => (u g).toIntLinearMap, congrArg AddMonoidHom.toIntLinearMap hone⟩,
      fun g h => congrArg AddMonoidHom.toIntLinearMap (hmul g h)⟩,
    ⟨⟨M, on_unique hb (hM 1) (hone ▸ on_id)⟩,
      fun g h => on_unique hb (hM _) (hmul g h ▸ on_comp (hM g) (hM h))⟩, hu, hM⟩

theorem semisimple (hF : FaltingsNearOne) : F1 := by
  intro k _ _ _ X Y l _ w w' b b' hb hb' W hW
  obtain ⟨S, hS⟩ := hF k X Y l w w' b b' hb hb'
  let Γ := galoisGroup X ⊓ galoisGroup Y
  obtain ⟨α, ρ, hα, hρ⟩ := exists_representation (Γ := Γ) inf_le_left hb
  obtain ⟨α', ρ', hα', hρ'⟩ := exists_representation (Γ := Γ) inf_le_right hb'
  obtain ⟨H, _, hH⟩ := exists_finiteIndex Γ S
  have := Fintype.ofFinite (Γ ⧸ H)
  obtain ⟨W', hW', hc⟩ := (hS S subset_rfl).1 W
    fun M ⟨u, ⟨g, _, hu, hu'⟩, hM⟩ => hW M ⟨g, _, _, hu, hu', hM⟩
  obtain ⟨W'', hW'', hc'⟩ := exists_isCompl H ρ
    (fun g => hW (ρ g, ρ' g) ⟨g, _, _, hα g, hα' g, hρ g, hρ' g⟩)
    (fun g hg => hW' (ρ g, ρ' g) ⟨(_, _), ⟨g, (hH g).1 hg, hα g, hα' g⟩, hρ g, hρ' g⟩) hc
  refine ⟨W'', ?_, hc'⟩
  rintro M ⟨g, u, u', hu, hu', hM, -⟩
  let γ : Γ := ⟨g, ⟨u, hu⟩, u', hu'⟩
  rw [galoisAction_torsion_unique hu (hα γ)] at hM
  rw [on_unique hb hM (hρ γ)]
  exact hW'' γ

theorem tate (hC : Correspondences) (hF : FaltingsNearOne) : F2 := by
  intro k _ _ _ X Y l _ w w' b b' hb hb' N hN
  have := IsAlgClosure.isAlgClosed ℚ (K := k)
  obtain ⟨S, hS⟩ := hF k X Y l w w' b b' hb hb'
  let Γ := galoisGroup X ⊓ galoisGroup Y
  obtain ⟨α, ρ, hα, hρ⟩ := exists_representation (Γ := Γ) inf_le_left hb
  obtain ⟨α', ρ', hα', hρ'⟩ := exists_representation (Γ := Γ) inf_le_right hb'
  obtain ⟨H, _, hH⟩ := exists_finiteIndex Γ S
  have := Fintype.ofFinite (Γ ⧸ H)
  have hspan := (hS S subset_rfl).2 N fun M ⟨u, ⟨g, _, hu, hu'⟩, hM⟩ => hN M ⟨g, _, _, hu, hu', hM⟩
  have hcomm (g v) : N (ρ g v) = ρ' g (N v) :=
    LinearMap.congr_fun (hN (ρ g, ρ' g) ⟨g, _, _, hα g, hα' g, hρ g, hρ' g⟩) v
  have htrace : relativeTrace H ρ ρ' N = (Fintype.card (Γ ⧸ H) : ℚ_[l]) • N :=
    LinearMap.ext fun v => by simp [relativeTrace_apply, hcomm, Nat.cast_smul_eq_nsmul]
  have hcard : (Fintype.card (Γ ⧸ H) : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← Submodule.smul_mem_iff _ hcard, ← htrace]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span _ hspan)
  rintro _ ⟨M, ⟨φ, hφ, hequiv, hM⟩, rfl⟩
  have hsum : (relativeTrace H α α' φ.toIntLinearMap).toAddMonoidHom =
      ∑ q : Γ ⧸ H, (α' q.out).toAddMonoidHom.comp (φ.comp (α q.out⁻¹).toAddMonoidHom) :=
    AddMonoidHom.ext fun x => by
      rw [AddMonoidHom.finsetSum_apply]
      exact relativeTrace_apply H α α' _ x
  refine ⟨(relativeTrace H α α' φ.toIntLinearMap).toAddMonoidHom, ?_, fun g u u' hu hu' => ?_,
    fun v => ?_⟩
  · rw [hsum]
    exact Finset.sum_induction _ Fam.Mx (hC k X Y).add (hC k X Y).zero
      fun q _ => (hC k X Y).conj q.out _ _ φ (hα q.out⁻¹) (hα' q.out) hφ
  · let γ : Γ := ⟨g, ⟨u, hu⟩, u', hu'⟩
    rw [galoisAction_torsion_unique hu (hα γ), galoisAction_torsion_unique hu' (hα' γ)]
    exact AddMonoidHom.ext (relativeTrace_comm H α α' (f := φ.toIntLinearMap)
      (fun h hh => DFunLike.congr_fun (hequiv (_, _) ⟨h, (hH h).1 hh, hα h, hα' h⟩)) γ)
  · rw [hsum, relativeTrace_apply, map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun q _ => on_comp (hρ' q.out) (on_comp hM (hρ q.out⁻¹)) v

end Average

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
