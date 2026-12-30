import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.LinearMapsModInner
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {k Ω E : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} [ha : Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : (Ω ≃ₐ[L] Ω) →* E}
omit [IsTopologicalGroup E] [T2Space E] in
theorem index_In_eq_zero_of_fgD (x0 : X0) (H : fgD p P C j) : (InnerActingElements p L C).index = 0 := by
  obtain ⟨p2, -, sp, f, d, c, -, -, -, ⟨x, y, n⟩, -⟩ := H
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C Fact.out] at n
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ L, Algebra.IsAlgebraic k A ∧ ∀ x ∈ L, IsAlgebraic k x → x ∈ A := ⟨L ⊓ algebraicClosure k Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, m⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars k = L := ⟨extendScalars le, rfl⟩
  subst m
  have : Algebra.IsAlgebraic M Ω := ha
  have : Algebra.EssFiniteType k M := essFiniteType_iff.2 f
  have := finite_of_isAlgebraic_of_essFiniteType k A M
  have g := hn_ge (K := k) M
  have e : InnerActingElements p (M.restrictScalars k) C = InnerActingElements p M C :=
    congrArg₂ (fun G N : Subgroup (Ω ≃ₐ[M] Ω) => G ⊔ Subgroup.closure {s | ∀ u ∈ G, s * u * s⁻¹ * u⁻¹ ∈ N}) g (maxProPUnramifiedKernel_restrictScalars_map M C p)
  refine (congrArg Subgroup.index e).trans (x0 p A Ω M C p2 (vs_holds₂ p k A (fg_top_iff.2 inferInstance) sp) ⟨essFiniteType_iff.1 (.of_comp k A M),
    by rw [← d, klT, klT, ← trdeg_add_eq k A, trdeg_eq_zero (R := k), zero_add],
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars k)⟩, rfl⟩, ‹_›, c⟩
    ⟨⟨x.1, g.le x.2⟩, ⟨y.1, g.le y.2⟩, fun o => n ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge _).subtype_injective).1 ((maxProPUnramifiedKernel_restrictScalars_map (K := k) M C p).ge ⟨_, o, rfl⟩))⟩).2.1
variable (j) in
def xcU (s : Ω ≃ₐ[L] Ω) (θ : Ω ≃ₐ[k] Ω) : Prop := (∀ x, IsAlgebraic k x → θ x = x) ∧ ∀ u ∈ ProPGrothendieck.Ge L, ∃ w ∈ ProPGrothendieck.Ge L, (∀ x, θ (w x) = u (θ x)) ∧ j w = j s * j u * (j s)⁻¹
omit [CharZero k] [IsAlgClosed Ω] ha [IsTopologicalGroup E] [T2Space E] in
theorem mem_NuS_of_map_eq_one (H : fgD p P C j) (u : ProPGrothendieck.Ge L) (e : j u = 1) : u ∈ NuS L C {p} :=
  (sInf_le_sInf fun _ o => ⟨o.1, o.2.1, fun q a b => (o.2.2.1 q a b).symm ▸ H.pP, o.2.2.2⟩ : NuS L C P ≤ NuS L C {p})
    ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge L).subtype_injective).1 (H.jk.le e))
theorem Sa_mul_of_xcU (H : fgD p P C j) {s θ θ'} (a : xcU j s θ) (b : xcU j s⁻¹ θ') : ActsTriviallyOnProGroup {p} L C (θ.toRingEquiv * s.toRingEquiv) := by
  obtain ⟨t3, t4⟩ := a
  obtain ⟨t1, t2⟩ := b
  have n := Ge_normal₃ L
  have fx := fg_rig H (θ' * θ) (fun x m => by rw [AlgEquiv.mul_apply, t3 x m, t1 x m]) fun u m => by
    obtain ⟨w', a1, a2, a3⟩ := t2 u m
    obtain ⟨w, -, a4, a5⟩ := t4 w' a1
    exact ⟨w, fun x => by simp only [AlgEquiv.mul_apply, a4, a2], by rw [a5, a3, map_inv]; group⟩
  obtain ⟨η, e⟩ : ∃ η : Ω ≃ₐ[L] Ω, ∀ x, η x = θ' (θ x) := ⟨.ofRingEquiv (f := (θ' * θ).toRingEquiv) fun z => fx z z.2, fun _ => rfl⟩
  rintro ⟨u, m⟩
  obtain ⟨v, v1, v2, -⟩ := t2 _ (n.conj_mem _ (n.conj_mem u m s) η)
  have v3 : ∀ x, v (θ x) = θ ((s * u * s⁻¹) x) := fun x => θ'.injective (by rw [v2, ← e, ← e]; simp)
  obtain ⟨y, -, y1, y2⟩ := t4 v v1
  obtain rfl : y = s * u * s⁻¹ := AlgEquiv.ext fun x => θ.injective ((y1 x).trans (v3 x))
  obtain ⟨w, w1, w2, w3⟩ := t4 u m
  refine ⟨⟨v, v1⟩, ⟨_, n.conj_mem' w w1 s⟩, fun x => ⟨?_, ?_⟩, mem_NuS_of_map_eq_one H _ ?_, mem_NuS_of_map_eq_one H _ ?_⟩
  · change v (θ (s x)) = θ (s (u x))
    simp [v3]
  · change u (θ (s x)) = θ (s ((s⁻¹ * w * s) x))
    simp [w2]
  · simp only [map_mul, map_inv, mul_left_inj, mul_right_inj] at y2
    simp [y2]
  · simp [w3, mul_assoc]
theorem not_forall_exists_lift_of_index_ne_zero (x0 : X0) (x3 : X3) (H : fgD p P C j) (Γ : Subgroup (Ω ≃ₐ[L] Ω)) (i : Γ.index ≠ 0) : ¬ ∀ s : Γ, ∃ θ, xcU j s.1 θ := by
  intro h
  choose θ h using h
  have n := Ge_normal₃ L
  obtain ⟨T, hT⟩ := x3 p P k Ω L C H.p2 H.pP ⟨k, _, Algebra.id k, inferInstance, H.sp⟩ H.fg H.tr H.fin H.ab
  choose τ t1 t2 using fun s : Γ => hT s.1.toRingEquiv (θ s) (fun x m => s.1.commutes ⟨x, m⟩)
    (fun x => ⟨fun m => s.1.symm_apply_apply x ▸ isAlgebraic_algEquiv_apply L s.1.symm m, isAlgebraic_algEquiv_apply L s.1⟩) (h s).1 (Sa_mul_of_xcU H (h s) (h s⁻¹))
  have key : ∀ s s' : Γ, τ s = τ s' → s'.1⁻¹ * s.1 ∈ InnerActingElements p L C := fun s s' e => by
    obtain ⟨g, hg⟩ : ∃ g : Ω ≃ₐ[L] Ω, ∀ x, θ s' (g x) = θ s x := ⟨.ofRingEquiv (f := ((θ s')⁻¹ * θ s).toRingEquiv) fun z =>
      (θ s').symm_apply_eq.2 ((t2 s z z.2).trans (e ▸ (t2 s' z z.2).symm)), fun x => (θ s').apply_symm_apply _⟩
    have g1 : g ∈ ProPGrothendieck.Ge L := (hs_mem _).2 fun x m => (θ s').injective (by rw [hg, (h s).1 x m, (h s').1 x m])
    have : s'.1⁻¹ * g * s.1 ∈ InnerActingElements p L C := Subgroup.mem_sup_right (Subgroup.subset_closure fun u m => by
      obtain ⟨w, -, w1, w2⟩ := (h s).2 u m
      obtain ⟨w', -, w3, w4⟩ := (h s').2 u m
      have q : g * w = w' * g := AlgEquiv.ext fun x => (θ s').injective (by simp only [AlgEquiv.mul_apply, hg, w1, w3])
      have q := congrArg j q
      rw [map_mul, map_mul, w2, w4] at q
      rw [← proSigmaKernel_singleton_eq_maxProPUnramifiedKernel L C Fact.out]
      refine ⟨⟨_, mul_mem (n.conj_mem u m _) (inv_mem m)⟩, mem_NuS_of_map_eq_one H _ ?_, rfl⟩
      simp only [map_mul, map_inv]
      calc _ = (j s')⁻¹ * (j g * (j s * j u * (j s)⁻¹)) * (j g)⁻¹ * j s' * (j u)⁻¹ := by group
        _ = 1 := by rw [q]; group)
    simpa [mul_assoc] using mul_mem this (Subgroup.mem_sup_left (n.conj_mem' _ (inv_mem g1) s.1) : _ ∈ InnerActingElements p L C)
  have : Finite (Γ ⧸ (InnerActingElements p L C).subgroupOf Γ) := Finite.of_injective (β := T) (fun q => ⟨τ q.out, t1 _⟩) fun a b e => by
    rw [← a.out_eq, ← b.out_eq]
    exact ((QuotientGroup.eq (a := b.out) (b := a.out)).2 (Subgroup.mem_subgroupOf.2 (key _ _ (congrArg Subtype.val e)))).symm
  have r : (InnerActingElements p L C).relIndex Γ ≠ 0 := Subgroup.index_ne_zero_of_finite
  have d := Subgroup.index_dvd_of_le (inf_le_left : InnerActingElements p L C ⊓ Γ ≤ _)
  rw [index_In_eq_zero_of_fgD x0 H, zero_dvd_iff, ← Subgroup.relIndex_mul_index inf_le_right, Subgroup.inf_relIndex_right] at d
  exact mul_ne_zero r i d
end ProPGrothendieck.HyperbolicCurves
