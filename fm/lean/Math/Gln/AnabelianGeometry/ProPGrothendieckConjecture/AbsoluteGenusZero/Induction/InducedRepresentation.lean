import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Induction.GroupData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.CosetSums
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.SemilinearExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero.N
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] [IsAlgClosed F] {C C' C'' : IntermediateField Ω F}
variable (p) in
abbrev CompleteCurveHomSpan (C : IntermediateField Ω F) := Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel C ∅ p : Set (Ge C)))
omit [IsAlgClosed Ω] [IsAlgClosed F] in
theorem in_adj (a : ConstantPreservingAutomorphisms Ω F) {s s' : Set F} (h : ∀ z ∈ s, a.1.1 z ∈ s') {z} (m : z ∈ adjoin Ω s) : a.1.1 z ∈ adjoin Ω s' := by
  induction m using adjoin_induction with
  | mem x e => exact subset_adjoin _ _ (h x e)
  | algebraMap x => exact a.2 x ▸ IntermediateField.algebraMap_mem _ _
  | add x z _ _ i j => exact map_add a.1.1 x z ▸ add_mem i j
  | inv x _ i => exact map_inv₀ a.1.1 x ▸ inv_mem i
  | mul x z _ _ i j => exact map_mul a.1.1 x z ▸ mul_mem i j
omit [IsAlgClosed F] in
theorem exists_geometric_conj_ringAut (a : RingAut F) (h : ∀ z, a z ∈ C' → z ∈ C) (u : Ge C) : ∃ w : Ge C', ∀ z, w.1 (a z) = a (u.1 z) :=
  (ge_fix (a * u.1.toRingEquiv * a⁻¹) fun z m => (congrArg a (u.1.commutes ⟨a.symm z, h _ ((a.apply_symm_apply z).symm ▸ m)⟩)).trans (a.apply_symm_apply z)).imp
    fun _ e z => (e _).symm.trans (congrArg (fun y => a (u.1 y)) (a.symm_apply_apply z))
omit [IsAlgClosed Ω] [IsAlgClosed F] in
theorem in_inv {R : Type} {a : RingAut F} {l : Ge C → R} {l' : Ge C' → R} (h : CarriesFunctionTo a l l') : CarriesFunctionTo ⇑a⁻¹ l' l := fun u v e =>
  (h v u fun z => a.symm_apply_eq.1 ((e _).symm.trans (congrArg v.1 (a.symm_apply_apply z)))).symm
omit [IsAlgClosed F] in
theorem transport_unique {R : Type} {a : RingAut F} (h : ∀ z ∈ C, a z ∈ C') {l : Ge C → R} {l' l'' : Ge C' → R} (i : CarriesFunctionTo a l l') (j : CarriesFunctionTo a l l'') : l' = l'' := funext fun v => by
  obtain ⟨u, e⟩ := exists_geometric_conj_ringAut (C' := C) a⁻¹ (fun z m => a.apply_symm_apply z ▸ h _ m) v
  exact (in_inv i v u e).symm.trans (in_inv j v u e)
omit [IsAlgClosed F] in
theorem in_cmp {a b c : RingAut F} (h : ∀ z, a z ∈ C' → z ∈ C) (e : ∀ z ∈ C, c z = b (a z)) {l : CompleteCurveHomSpan p C} {l' : Ge C' → ℂ_[p]} {l'' : Ge C'' → ℂ_[p]} (i : CarriesFunctionTo a l.1 l') (j : CarriesFunctionTo b l' l'') : CarriesFunctionTo c l.1 l'' := fun u v k => by
  obtain ⟨n, w⟩ := ge_fix (C := C) ((b * a)⁻¹ * c) fun z m => (b * a).symm_apply_eq.2 (e z m)
  replace w : ∀ z, c z = b (a (n.1 z)) := fun z => (b * a).symm_apply_eq.1 (w z)
  obtain ⟨x, y⟩ := exists_geometric_conj_ringAut a h (n * u * n⁻¹)
  refine (j x v (a.surjective.forall.2 (n.1.surjective.forall.2 fun z => ?_))).trans ((i _ x y).trans (hc_apply_conj (mem_hc_of_mem_span l) n u))
  rw [y, ← w, k, w]
  exact congrArg (fun t => b (a (n.1 (u.1 t)))) (n.1.symm_apply_apply z).symm
theorem in_mv (hC : Cv C ∅) (hC' : Cv C' ∅) (a : ConstantPreservingAutomorphisms Ω F) (ha : ∀ z ∈ C, a.1.1 z ∈ C') : ∃ (r : Ge C' → Ge C) (τ : CompleteCurveHomSpan p C →ₗ[ℂ_[p]] CompleteCurveHomSpan p C'), (∀ l, (τ l).1 = l.1 ∘ r) ∧
    (∀ u z, a.1.1 ((r u).1 z) = u.1 (a.1.1 z)) ∧ (∀ l ∈ PadicH1OfSubfield p C, l ∘ r ∈ PadicH1OfSubfield p C') ∧ ∀ l, CarriesFunctionTo a.1.1 l.1 (τ l).1 := by
  have := hC.2.2.2.1
  have := hC'.2.2.2.1
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom (M := C) (M' := C') ((a.1.1.toRingHom.comp (algebraMap C F)).codRestrict C' fun z => ha z.1 z.2) a.1.1.toRingHom fun _ => rfl
  let r : Ge C' →* Ge C := (r0.comp (Ge C').subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed C _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, a.1.1 ((r u).1 z) = u.1 (a.1.1 z) := fun u z => hr u.1 z
  exact ⟨r, (LinearMap.funLeft ℂ_[p] ℂ_[p] r).restrict fun l m => let ⟨q1, q2, q3⟩ := hc_mem.1 m
      hc_mem.2 ⟨q1.comp h1, fun x y => (congrArg l (r.map_mul x y)).trans (q2 _ _), fun u o => q3 _ (ge_nu a r h1 h3 u o)⟩, fun _ => rfl, h3,
    fun l m => let ⟨q1, q2, q3⟩ := h1_mem.1 m; h1_mem.2 ⟨q1.comp h1, fun x y => (congrArg l (r.map_mul x y)).trans (q2 _ _), fun u o => q3 _ (ge_nu a r h1 h3 u o)⟩,
    fun l u v e => congrArg l.1 (Subtype.ext (AlgEquiv.ext fun z => a.1.1.injective ((h3 v z).trans (e z))))⟩
omit [IsAlgClosed F] in
theorem isCurve_adjoin_of_trdeg_eq_one (h : Algebra.trdeg Ω F = 1) {t : Set F} (f : t.Finite) {u} (m : u ∈ adjoin Ω t) (n : u ∉ Set.range (algebraMap Ω F)) : Cv (adjoin Ω t) ∅ :=
  have := trdeg_eq_one_and_isAlgebraic_of_transcendental_mem h (adjoin Ω t) m fun x => n (exists_algebraMap_eq_of_isAlgClosed x)
  ⟨fg_adjoin_of_finite f, this.1, eq_bot_of_isAlgClosed_of_isAlgebraic _, this.2, Set.finite_empty⟩
theorem in_sum {R Γ H I : Type} {W : I → Type} [Field R] [Group Γ] [AddCommGroup H] [Module R H] [Fintype I] [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)] (η : Γ →* End R H) (g : I → Γ) (β : ∀ i, W i →ₗ[R] H) :
    ∃ S : (∀ i, W i) →ₗ[R] H, (S = 0 → ∀ i x, β i x = 0) ∧ ∀ (σ : Equiv.Perm I) (e : Γ) (l l' : ∀ i, W i), (∀ i, β _ (l' (σ i)) = η ((g (σ i))⁻¹ * (e * g i)) (β i (l i))) → S l' = η e (S l) := by
  classical
  refine ⟨∑ i, η (g i) ∘ₗ β i ∘ₗ LinearMap.proj i, fun z i x => ?_, fun σ e l l' h => ?_⟩
  · have := congrArg (η (g i)⁻¹) (DFunLike.congr_fun z (Pi.single i x))
    rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ n => by simp [Pi.single_eq_of_ne n]) (by simp)] at this
    simpa [← End.mul_apply, ← map_mul] using this
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, LinearMap.proj_apply]
  exact (Fintype.sum_equiv σ _ _ fun i => by rw [h, ← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left]).symm
theorem in_rho {Γ : Type} [Group Γ] {r : ℕ} {C : Fin r → IntermediateField Ω F} (cC : ∀ i, Cv (C i) ∅) (σ : Γ →* Equiv.Perm (Fin r)) (a : Γ → Fin r → ConstantPreservingAutomorphisms Ω F) (a3 : ∀ e i z, (a e i).1.1 z ∈ C (σ e i) ↔ z ∈ C i)
    (a4 : ∀ e e' i, ∀ z ∈ C i, (a (e' * e) i).1.1 z = (a e' (σ e i)).1.1 ((a e i).1.1 z)) : ∃ ρ : Γ →* End ℂ_[p] (CurveHomProduct p C), ∀ e l i, CarriesFunctionTo (a e i).1.1 (l i).1 (ρ e l (σ e i)).1 := by
  choose _ τ _ _ _ hτ using fun e j => in_mv (p := p) (cC _) (cC j) (a e ((σ e).symm j)) fun z m => by
    have := (a3 e _ z).2 m
    rwa [(σ e).apply_symm_apply] at this
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Γ → End ℂ_[p] (CurveHomProduct p C), ∀ e l i j, j = σ e i → CarriesFunctionTo (a e i).1.1 (l i).1 (ρ e l j).1 := ⟨fun e => LinearMap.pi fun j => τ e j ∘ₗ LinearMap.proj _, fun e l i j w => by
    obtain rfl := (σ e).symm_apply_eq.2 w
    exact hτ e j _⟩
  refine ⟨⟨⟨ρ, LinearMap.ext fun l => funext fun i => Subtype.ext ?_⟩, fun e' e => LinearMap.ext fun l => funext ((σ (e' * e)).surjective.forall.2 fun i => Subtype.ext ?_)⟩, fun e l i => hρ e l i _ rfl⟩
  · have w : ∀ z ∈ C i, (a 1 i).1.1 z = (1 : RingAut F) ((1 : RingAut F) z) := fun z m => (a 1 i).1.1.injective (by simpa using (a4 1 1 i z m).symm)
    have v : CarriesFunctionTo (1 : RingAut F) (l i).1 (l i).1 := fun u v e => congrArg _ (Subtype.ext (AlgEquiv.ext e))
    exact transport_unique (fun z m => (w z m).symm ▸ m) (hρ 1 l i i (by simp)) (in_cmp (fun _ => id) w v v)
  · exact transport_unique (fun z => (a3 _ i z).2) (hρ _ l i _ rfl) (in_cmp (fun z => (a3 e i z).1) (a4 e e' i) (hρ e l i _ rfl) (hρ e' _ _ _ (by simp)))
theorem in_ind {Γ H : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] (π : Γ →* RingAut Ω) (η : Γ →* End ℂ_[p] H) (op : ∀ c, ∀ᶠ e in nhds 1, π e c = c)
    (U : Subgroup Γ) (o : IsOpen (U : Set Γ)) {t : Set F} (f : t.Finite) (cv : Cv (adjoin Ω t) ∅) (S₀ : CompleteCurveHomSpan p (adjoin Ω t) →ₗ[ℂ_[p]] H) (s0 : S₀ ≠ 0)
    (hs : ∀ u : U, ∃ s : ConstantPreservingAutomorphisms Ω F, s.1.2 = π u ∧ (∀ z ∈ t, s.1.1 z = z) ∧ ∀ l l', CarriesFunctionTo s.1.1 l.1 l'.1 → S₀ l' = η u (S₀ l)) :
    ∃ (r : ℕ) (C : Fin r → IntermediateField Ω F) (ρ : Γ →* End ℂ_[p] (CurveHomProduct p C)) (S : CurveHomProduct p C →ₗ[ℂ_[p]] H), IsSmoothCurveAction₂ C (π ·) ρ ∧ S ≠ 0 ∧ ∀ e, S ∘ₗ ρ e = η e ∘ₗ S := by
  classical
  have := U.quotient_finite_of_isOpen o
  obtain ⟨r, ⟨φ⟩⟩ := Finite.exists_equiv_fin (Γ ⧸ U)
  obtain ⟨σ, g, hu, hσ⟩ : ∃ (σ : Γ →* Equiv.Perm (Fin r)) (g : Fin r → Γ), (∀ e i, (g (σ e i))⁻¹ * (e * g i) ∈ U) ∧ ∀ i, ∀ᶠ e in nhds 1, σ e i = i :=
    ⟨φ.permCongrHom.toMonoidHom.comp (MulAction.toPermHom Γ _), fun i => (φ.symm i).out, fun e i => QuotientGroup.eq.1 (by
      rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]; exact φ.symm_apply_apply _), fun i => by
      filter_upwards [(show Continuous fun e => (e * (φ.symm i).out)⁻¹ * (φ.symm i).out by fun_prop).continuousAt.eventually_mem (o.mem_nhds (by simp))] with e m
      have := QuotientGroup.eq.2 m
      rw [QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out] at this
      exact φ.eq_symm_apply.1 this⟩
  choose s s1 s2 s3 using hs
  choose γ hγ using fun i => show ∃ γ : ConstantPreservingAutomorphisms Ω F, γ.1.2 = π (g i) from (ex_holds Ω F (π (g i))).1.elim fun γ h => ⟨⟨(γ, _), h⟩, rfl⟩
  have := cv.2.2.2.1
  obtain ⟨x, hx⟩ := (trdeg_ne_zero_iff.1 (cv.2.1 ▸ one_ne_zero)).transcendental
  let C := fun i => adjoin Ω ((γ i).1.1 '' t)
  have c1 : ∀ i, ∀ z ∈ adjoin Ω t, (γ i).1.1 z ∈ C i := fun i z => in_adj _ fun z => Set.mem_image_of_mem _
  have c2 : ∀ i, ∀ z ∈ C i, (γ i)⁻¹.1.1 z ∈ adjoin Ω t := fun i z => in_adj _ (by rintro _ ⟨z, m, rfl⟩; exact ((γ i).1.1.symm_apply_apply z).symm ▸ m)
  have cC : ∀ i, Cv (C i) ∅ := fun i => isCurve_adjoin_of_trdeg_eq_one (trdeg_eq_of_isAlgebraic_intermediate (adjoin Ω t) ▸ cv.2.1) (f.image _) (c1 i x x.2) fun ⟨c, e⟩ => hx (isAlgebraic_iff.2 (by
    rw [← (γ i).1.1.symm_apply_eq.2 e, show (γ i).1.1.symm _ = _ from (γ i)⁻¹.2 c]; exact isAlgebraic_algebraMap _))
  obtain ⟨a, ha⟩ : ∃ a : Γ → Fin r → ConstantPreservingAutomorphisms Ω F, ∀ e i, a e i = γ (σ e i) * s ⟨_, hu e i⟩ * (γ i)⁻¹ := ⟨_, fun _ _ => rfl⟩
  have a1 : ∀ e i c, (a e i).1.1 (algebraMap Ω F c) = algebraMap Ω F (π e c) := fun e i c => by
    rw [(a e i).2, show (a e i).1.2 = π e by simp [ha, hγ, s1, mul_assoc]]
  have a0 : ∀ e i z, (a e i).1.1 ((γ i).1.1 z) = (γ (σ e i)).1.1 ((s ⟨_, hu e i⟩).1.1 z) := fun e i z => by simp [ha]
  have a2 : ∀ e i, ∀ z ∈ t, (a e i).1.1 ((γ i).1.1 z) = (γ (σ e i)).1.1 z := fun e i z m => by rw [a0, s2 _ z m]
  have a3 : ∀ e i z, (a e i).1.1 z ∈ C (σ e i) ↔ z ∈ C i := fun e i z => ⟨fun m => (a e i).1.1.symm_apply_apply z ▸ in_adj (a e i)⁻¹ (by
    rintro _ ⟨z, m, rfl⟩; exact ⟨z, m, (a e i).1.1.eq_symm_apply.2 (a2 e i z m)⟩) m, in_adj _ (by rintro _ ⟨z, m, rfl⟩; exact ⟨z, m, (a2 e i z m).symm⟩)⟩
  have a4 : ∀ e e' i, ∀ z ∈ C i, (a (e' * e) i).1.1 z = (a e' (σ e i)).1.1 ((a e i).1.1 z) := fun e e' i => ringAut_eq_of_mem_adjoin _ ((a e' (σ e i)).1.1 * (a e i).1.1) _
    (by rintro _ ⟨z, m, rfl⟩; rw [RingAut.mul_apply, a2 _ _ z m, a2 _ _ z m, a2 _ _ z m, map_mul]; rfl) fun c => by rw [RingAut.mul_apply, a1, a1, a1, map_mul]; rfl
  obtain ⟨ρ, hρ⟩ := in_rho (p := p) cC σ a a3 a4
  choose _ β _ _ _ hβ using fun i => in_mv (p := p) (cC i) cv (γ i)⁻¹ (c2 i)
  obtain ⟨S, u, v⟩ := in_sum η g fun i => S₀ ∘ₗ β i
  refine ⟨r, C, ρ, S, ⟨σ, fun e i => (a e i).1.1, fun i => ⟨cC i, fun z m => ⟨isOpen_stabilizer_of_eventually σ (fun e i => (a e i).1.1) i z (fun e e' => a4 e e' i z m) ((hσ i).and ?_),
      fun e e' => a4 e e' i z m⟩⟩, fun e i => ⟨a1 e i, a3 e i, fun l => hρ e l i⟩⟩, fun z => s0 (LinearMap.ext fun l => ?_), fun e => LinearMap.ext fun l => v (σ e) e l (ρ e l) fun i => s3 ⟨_, hu e i⟩ (β i (l i)) (β _ (ρ e l (σ e i))) ?_⟩
  · exact eventually_eq_of_mem_adjoin _ (fun e => (a e i).1.1) (fun _ => 1) _ (by rintro _ ⟨z, m, rfl⟩; exact (hσ i).mono fun e w => by rw [a2 _ _ z m, w]; rfl) (fun c => (op c).mono fun e w => by rw [a1, w]; rfl) z m
  · obtain ⟨_, δ, -, -, -, hδ⟩ := in_mv (p := p) cv (cC (φ ↑(1 : Γ))) _ (c1 _)
    exact (congrArg S₀ (Subtype.ext (transport_unique (c2 _) (in_inv (hδ l)) (hβ _ _)))).trans (u z _ (δ l))
  have v := in_inv (hβ i (l i))
  rw [show ((γ i)⁻¹.1.1)⁻¹ = (γ i).1.1 from inv_inv (γ i).1.1] at v
  have c3 : ∀ z, (γ i).1.1 z ∈ C i → z ∈ adjoin Ω t := fun z m => (γ i).1.1.symm_apply_apply z ▸ c2 i _ m
  exact in_cmp (a := (a e i).1.1 * (γ i).1.1) (fun z m => c3 z ((a3 e i _).1 m)) (fun z _ => (γ (σ e i)).1.1.eq_symm_apply.2 (a0 e i z).symm) (in_cmp c3 (fun _ _ => rfl) v (hρ e l i)) (hβ (σ e i) (ρ e l (σ e i)))
end ProPGrothendieck.AbsoluteGenusZero
