import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart09.Statement

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.V
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
theorem exists_induced_perm_hom {Γ U Q I : Type} [Group Γ] [Group U] [MulAction Γ Q] (σ : U →* Equiv.Perm I) (u : Γ → Q → U) (h : ∀ e' e c, u (e' * e) c = u e' (e • c) * u e c) : ∃ σ' : Γ →* Equiv.Perm (Q × I), ∀ e x, σ' e x = (e • x.1, σ (u e x.1) x.2) :=
  ⟨@MulAction.toPermHom Γ _ _ { smul := fun e x => (e • x.1, σ (u e x.1) x.2), one_smul := fun x => Prod.ext (one_smul _ x.1) (show σ (u 1 x.1) x.2 = _ by rw [show u 1 x.1 = 1 by simpa using h 1 1 x.1, map_one]; rfl), mul_smul := fun e' e x => Prod.ext (mul_smul e' e x.1) (show σ (u _ x.1) x.2 = _ by rw [h, map_mul]; rfl) }, fun _ _ => rfl⟩
section
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F] (γ γ' : ConstantPreservingAutomorphisms κ F)
theorem in_im [IsAlgClosed κ] {C : IntermediateField κ F} (h : Cv C ∅) : ∃ D : IntermediateField κ F, Cv D ∅ ∧ ∀ z, γ.1.1 z ∈ D ↔ z ∈ C :=
  have := h.2.2.2.1; ⟨im γ.1.1 (g := γ.1.2) γ.2 C, curve_image_ringEquiv _ ((trdeg_eq_of_isAlgebraic_intermediate C).symm.trans h.2.1) h, fun _ => im_mem⟩
theorem in_b {a : RingAut F} {s t : RingAut κ} (h : ∀ c, a (algebraMap κ F c) = algebraMap κ F (s c)) (e : γ'.1.2 * s = t * γ.1.2) : ∃ b : ConstantPreservingAutomorphisms κ F, b.1.2 = t ∧ ∀ z, b.1.1 (γ.1.1 z) = γ'.1.1 (a z) :=
  ⟨γ' * ⟨(a, s), h⟩ * γ⁻¹, mul_inv_eq_of_eq_mul e, fun z => by simp⟩
end
theorem in_ev {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {U : OpenSubgroup Γ} {g : Γ ⧸ U.toSubgroup → Γ} {u : Γ → _ → U} {c} (g1 : g c = c) (hu : ∀ e c, u e c = (g (e • c))⁻¹ * (e * g c)) {P : U → Prop}
    (h : ∀ᶠ v in nhds 1, P v) : ∀ᶠ e in nhds 1, e • c = c ∧ P (u e c) := by
  filter_upwards [(show Continuous fun e => (g c)⁻¹ * (e * g c) by fun_prop).continuousAt.eventually_mem (by rw [one_mul, inv_mul_cancel]; exact U.isOpen.isOpenMap_subtype_val.image_mem_nhds h)] with e ⟨v, w, y⟩
  have s : e • c = c := (congrArg (e • ·) g1.symm).trans ((QuotientGroup.eq.2 (y ▸ v.2)).symm.trans g1)
  exact ⟨s, (Subtype.ext (by rw [hu, s, y]) : v = u e c) ▸ w⟩
theorem in_holds : CoefficientExtensionByZero := by
  intro p _ K κ Γ _ _ _ _ _ _ _ _ π _ _ U F _ _ _ r C ρ ⟨σ, a, h1, h2⟩
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  let π' := (MulSemiringAction.toRingAut (κ ≃ₐ[K] κ) κ).comp π
  have : ∀ c : Γ ⧸ U.toSubgroup, ∃ (g : Γ) (γ : ConstantPreservingAutomorphisms κ F), g = c ∧ γ.1.2 = π' g ∧ (c = (1 : Γ) → g = 1 ∧ γ = 1) := fun c => (em (c = (1 : Γ))).elim (fun e => ⟨1, 1, e.symm, (map_one π').symm, fun _ => ⟨rfl, rfl⟩⟩) fun n =>
    (ex_holds κ F (π' c.out)).1.elim fun γ h => ⟨_, ⟨(γ, _), h⟩, c.out_eq, rfl, fun e => (n e).elim⟩
  choose g γ g1 g2 g3 using this
  obtain ⟨g3, g4⟩ := g3 _ rfl
  obtain ⟨u, hu⟩ : ∃ u : Γ → _ → U, ∀ e c, u e c = (g (e • c))⁻¹ * (e * g c) := ⟨fun e c => ⟨_, QuotientGroup.eq.1 ((g1 _).trans (congrArg (e • ·) (g1 c).symm))⟩, fun _ _ => rfl⟩
  have u1 : ∀ e' e c, u (e' * e) c = u e' (e • c) * u e c := fun e' e c => Subtype.ext (by simp [hu, mul_smul, mul_assoc])
  obtain ⟨σ', s1⟩ := exists_induced_perm_hom σ u u1
  choose D cv d using fun x : (Γ ⧸ U.toSubgroup) × Fin r => in_im (γ x.1) (h1 x.2).1
  choose b b1 b0 using fun e (x : (Γ ⧸ U.toSubgroup) × Fin r) => in_b (γ x.1) (γ (e • x.1)) (a := a (u e x.1) x.2) (s := π' (u e x.1)) (t := π' e) (h2 _ _).1 (by rw [g2, g2, ← map_mul, ← map_mul, hu, mul_inv_cancel_left])
  have c3 : ∀ e x z, (b e x).1.1 z ∈ D (σ' e x) ↔ z ∈ D x := fun e x z => by
    obtain ⟨z, rfl⟩ := (γ x.1).1.1.surjective z
    rw [b0, s1]
    exact (d (e • x.1, σ (u e x.1) x.2) _).trans (((h2 (u e x.1) x.2).2.1 z).trans (d x z).symm)
  have c4 : ∀ e e' x, ∀ z ∈ D x, (b (e' * e) x).1.1 z = (b e' (σ' e x)).1.1 ((b e x).1.1 z) := fun e e' x z o => by
    obtain ⟨z, rfl⟩ := (γ x.1).1.1.surjective z
    rewrite [b0, b0, s1, u1, ((h1 x.2).2 z ((d x z).1 o)).2, mul_smul]
    exact (b0 e' (e • x.1, σ (u e x.1) x.2) _).symm
  have c5 : ∀ x, ∀ z ∈ D x, ∀ᶠ e in nhds 1, σ' e x = x ∧ (b e x).1.1 z = z := fun x z o => by
    obtain ⟨z, rfl⟩ := (γ x.1).1.1.surjective z
    exact (in_ev (g1 x.1) hu (eventually_nhds_one_fixed_of_isOpen (p := p) (Ω := κ) ((h1 x.2).2 z ((d x z).1 o)))).mono fun e ⟨s, w⟩ => ⟨(s1 _ _).trans (Prod.ext s w.1), by rw [b0, s, w.2]⟩
  have c1 : ∀ e x c, (b e x).1.2 c = π e c := fun e x c => by rw [b1]; rfl
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have g5 : ∀ z, (γ (1 : Γ)).1.1 z = z := fun z => by rw [g4]; rfl
  refine (exists_retract_intertwining_of_sy (p := p) cv c1 c3 c4 c5).imp fun n => .imp fun C' => .imp fun ρ' k => (k.2.2 r C (Prod.mk (1 : Γ)) (Prod.mk_right_injective _) fun j =>
    IntermediateField.ext fun z => (d ((1 : Γ), j) z).symm.trans (by rw [g5])).imp fun i => .imp fun q h => ⟨k.1, fun e => ?_, fun e o => (h.2.2 e).1 fun j j' t => o ?_⟩
  · have t : e.1 • ((1 : Γ) : Γ ⧸ U.toSubgroup) = (1 : Γ) := QuotientGroup.eq.2 (by simp)
    have v : u e (1 : Γ) = e := Subtype.ext (by rw [hu, t, g3, inv_one, one_mul, mul_one])
    refine (congrArg (q ∘ₗ ·) ((h.2.2 e).2 _ _ _ _ (h2 e) (fun j => RingEquiv.ext fun z => ?_) fun j => by rw [s1, t, v]).2).trans (congrArg (· ∘ₗ ρ e) h.1)
    have := b0 e ((1 : Γ), j) z
    rwa [t, v, g5, g5] at this
  simpa using QuotientGroup.eq.1 (congrArg Prod.fst ((s1 e _).symm.trans t))
end ProPGrothendieck.MonodromyTensorLemmas.V
