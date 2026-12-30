import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.Existence

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.ModelsAndCentres
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {k Ω E : Type} [Field k] [Field Ω] [Algebra k Ω] {L : IntermediateField k Ω}
theorem place_comap_algEquiv₄ {V : ValuationSubring Ω} (v : ProPGrothendieck.IsPlaceTrivialOnConstants k V) (a : Ω ≃ₐ[k] Ω) : ProPGrothendieck.IsPlaceTrivialOnConstants k (V.comap (a : Ω →+* Ω)) :=
  ⟨fun e => v.1 (top_unique fun x _ => a.apply_symm_apply x ▸ (e.ge trivial : a.symm x ∈ V.comap (a : Ω →+* Ω))), fun x m => v.2 (a x) (m.algHom a.toAlgHom)⟩
theorem fg_ge (a : Ω ≃ₐ[k] Ω) (h : ∀ z ∈ L, a z ∈ L) : ∀ u ∈ ProPGrothendieck.Ge L, hsC a h u ∈ ProPGrothendieck.Ge L := fun _ m =>
  (hs_mem _).2 fun _ o => a.symm_apply_eq.2 ((hs_mem _).1 m _ (o.algHom a.toAlgHom))
variable [CharZero k] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : (Ω ≃ₐ[L] Ω) →* E}
  (H : fgD p P C j) (a : Ω ≃ₐ[k] Ω) (h : ∀ z ∈ L, a z ∈ L)
include H
omit [CharZero k] [IsAlgClosed Ω] [IsTopologicalGroup E] [T2Space E] in
theorem fg_nu (c : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → (V.comap (a : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C → V.comap (algebraMap L Ω) ∈ C) {u v} (e : j u = j v) : j (hsC a h u) = j (hsC a h v) := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul] at e
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
  obtain ⟨n, m, o⟩ := H.jk.le e
  rw [← o]
  refine H.jk.ge ⟨⟨_, fg_ge a h _ n.2⟩, ?_, rfl⟩
  rw [klE] at m ⊢
  refine klA (((hsC a h).comp (ProPGrothendieck.Ge L).subtype).codRestrict _ fun u => fg_ge a h _ u.2) (((hsC_cont _ h).comp continuous_subtype_val).subtype_mk _)
    (J' := klJ L C) (J := klJ L C) (P := P) (t := n) (fun u ⟨V, v1, v2, v3⟩ => ⟨_, place_comap_algEquiv₄ v1 a, mt (c V v1) v2, fun x o => ?_⟩) m
  have := v3 _ o
  change (V.comap (a : Ω →+* Ω)).valuation (a.symm (u.1 (a x)) - x) < 1
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀] at this ⊢
  simpa [sub_eq_zero, a.symm_apply_eq] using this
variable (h' : ∀ z ∈ L, a.symm z ∈ L) (S : Set Ω) (s1 : ∀ e : Ω ≃ₐ[L] Ω, ∀ x ∈ S, e x ∈ S) (s2 : ∀ x ∈ S, a x = x) (B : Finset Ω)
  (b : ∀ g : Ω ≃ₐ[L] Ω, (∀ x ∈ B, g x = x) → (∀ x ∈ S, g x = x) → ∃ t ∈ ProPGrothendieck.Ge L, ∀ v ∈ ProPGrothendieck.Ge L, j v * j (t * g) = j (t * g) * j v)
include h' s1 s2 b
theorem fg_one (c : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → (V.comap (a : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C → V.comap (algebraMap L Ω) ∈ C) :
    ∃ θ : Ω ≃ₐ[k] Ω, (∀ x, IsAlgebraic k x → θ x = x) ∧ ∀ u ∈ ProPGrothendieck.Ge L, ∃ w ∈ ProPGrothendieck.Ge L, (∀ x, θ (w x) = u (θ x)) ∧ j w = j (hsC a h u) := by
  classical
  refine fg_ex H _ (hsC_cont a h) (fg_ge a h) (fun v m => ⟨_, fg_ge _ h' v m, AlgEquiv.ext fun x => by simp [hsC_ap]⟩)
    (fun u e => by simpa using fg_nu H a h c (e.trans (map_one j).symm)) (B ∪ B.image a) fun e o => b _ (fun x m => a.symm_apply_eq.2 ?_) fun x m => a.symm_apply_eq.2 ?_
  · change e (a (e.symm x)) = a x
    rw [e.symm_apply_eq.2 (o x (Finset.mem_union_left _ m)).symm, o _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))]
  · change e (a (e.symm x)) = a x
    rw [s2 _ (s1 e.symm x m), s2 x m, e.apply_symm_apply]
include h in
theorem fg_two (c : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → ((V.comap (a : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C ↔ V.comap (algebraMap L Ω) ∈ C)) : ∃ θ : Ω ≃ₐ[k] Ω, (∀ x, IsAlgebraic k x → θ x = x) ∧
    ∀ u ∈ ProPGrothendieck.Ge L, ∃ v ∈ ProPGrothendieck.Ge L, ∃ w ∈ ProPGrothendieck.Ge L, (∀ x, v (θ (a x)) = θ (a (u x)) ∧ u (θ (a x)) = θ (a (w x))) ∧ j v = j u ∧ j w = j u := by
  have c1 := fun V v => (c V v).1
  have c2 : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → (V.comap (a.symm : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C → V.comap (algebraMap L Ω) ∈ C := fun V v m => by
    convert (c _ (place_comap_algEquiv₄ v a.symm)).2 m using 2
    ext x
    simp
  obtain ⟨θ', t1, t2⟩ := fg_one H a h h' S s1 s2 B b c1
  obtain ⟨θ, t3, t4⟩ := fg_one H a.symm h' h S s1 (fun x m => a.symm_apply_eq.2 (s2 x m).symm) B b c2
  have i1 : ∀ u, hsC a h (hsC a.symm h' u) = u := fun u => AlgEquiv.ext fun x => by simp [hsC_ap]
  have i2 : ∀ u, hsC a.symm h' (hsC a h u) = u := fun u => AlgEquiv.ext fun x => by simp [hsC_ap]
  have al : ∀ x, IsAlgebraic k x → (θ' * θ) x = x := fun x m => by rw [AlgEquiv.mul_apply, t3 x m, t1 x m]
  have fx := fg_rig H (θ' * θ) al fun u m => by
    obtain ⟨w', a1, a2, a3⟩ := t2 u m
    obtain ⟨w, -, a4, a5⟩ := t4 w' a1
    exact ⟨w, fun x => by simp only [AlgEquiv.mul_apply, a4, a2], a5.trans ((fg_nu H _ h' c2 a3).trans (congrArg j (i2 u)))⟩
  obtain ⟨η, e⟩ : ∃ η : Ω ≃ₐ[L] Ω, ∀ x, η x = θ' (θ x) := ⟨.ofRingEquiv (f := (θ' * θ).toRingEquiv) fun z => fx z z.2, fun _ => rfl⟩
  refine ⟨θ, t3, fun u m => ?_⟩
  obtain ⟨v, v1, v2, -⟩ := t2 _ ((Ge_normal₃ L).conj_mem _ (fg_ge _ h' u m) η)
  have v3 : ∀ x, v (θ x) = θ (hsC a.symm h' u x) := fun x => θ'.injective (by rw [v2, ← e, ← e]; simp)
  obtain ⟨y, -, y1, y2⟩ := t4 v v1
  obtain rfl : y = hsC a.symm h' u := AlgEquiv.ext fun x => θ.injective ((y1 x).trans (v3 x))
  obtain ⟨w, w1, w2, w3⟩ := t4 u m
  refine ⟨v, v1, _, fg_ge a h w w1, fun x => ⟨by simp [v3, hsC_ap], by simp [hsC_ap, w2]⟩, ?_, (fg_nu H a h c1 w3).trans (congrArg j (i1 u))⟩
  simpa only [i1] using (fg_nu H a h c1 y2).symm
end ProPGrothendieck.HyperbolicCurves
