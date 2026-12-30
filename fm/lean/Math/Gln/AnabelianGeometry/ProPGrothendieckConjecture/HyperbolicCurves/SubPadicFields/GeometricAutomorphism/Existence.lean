import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.TrivialCentre

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.ModelsAndCentres
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {k Ω E : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : (Ω ≃ₐ[L] Ω) →* E}
theorem fg_ex (H : fgD p P C j) (σ : (Ω ≃ₐ[L] Ω) →* Ω ≃ₐ[L] Ω) (c : Continuous σ) (s1 : ∀ u ∈ ProPGrothendieck.Ge L, σ u ∈ ProPGrothendieck.Ge L) (s2 : ∀ v ∈ ProPGrothendieck.Ge L, ∃ u ∈ ProPGrothendieck.Ge L, σ u = v)
    (s3 : ∀ u, j u = 1 → j (σ u) = 1) (B : Finset Ω) (b : ∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → ∃ t ∈ ProPGrothendieck.Ge L, ∀ v ∈ ProPGrothendieck.Ge L, j v * j (t * (σ e * e⁻¹)) = j (t * (σ e * e⁻¹)) * j v) :
    ∃ θ : Ω ≃ₐ[k] Ω, (∀ x, IsAlgebraic k x → θ x = x) ∧ ∀ u ∈ ProPGrothendieck.Ge L, ∃ w ∈ ProPGrothendieck.Ge L, (∀ x, θ (w x) = u (θ x)) ∧ j w = j (σ u) := by
  have := hs_gal L
  have n0 := Ge_normal₃ L
  have := n0.map j H.js
  obtain ⟨Z, n1, z1, z2⟩ : ∃ Z : Subgroup (Ω ≃ₐ[L] Ω), Z.Normal ∧ IsClosed (Z : Set (Ω ≃ₐ[L] Ω)) ∧ ∀ u, u ∈ Z ↔ ∀ v ∈ ProPGrothendieck.Ge L, j v * j u = j u * j v :=
    ⟨(Subgroup.centralizer ((ProPGrothendieck.Ge L).map j : Set E)).comap j, inferInstance, (Set.isClosed_centralizer _).preimage H.jc, fun u => ⟨fun h v m => h _ ⟨v, m, rfl⟩, by
      rintro h _ ⟨v, m, rfl⟩
      exact h v m⟩⟩
  obtain ⟨R1, c1, r1⟩ := fg_cl _ (isClosed_Ge L) (MonoidHom.fst _ (Ω ≃ₐ[L] Ω)) (MonoidHom.snd _ _) continuous_fst continuous_snd
  obtain ⟨R2, c2, r2⟩ := fg_cl _ z1 (σ.comp (MonoidHom.fst _ (Ω ≃ₐ[L] Ω))) (MonoidHom.snd _ _) (c.comp continuous_fst) continuous_snd
  obtain ⟨R, c3, r⟩ : ∃ R : Subgroup ((Ω ≃ₐ[L] Ω) × Ω ≃ₐ[L] Ω), IsClosed (R : Set ((Ω ≃ₐ[L] Ω) × Ω ≃ₐ[L] Ω)) ∧ ∀ x, x ∈ R ↔ x.1⁻¹ * x.2 ∈ ProPGrothendieck.Ge L ∧ (σ x.1)⁻¹ * x.2 ∈ Z :=
    ⟨R1 ⊓ R2, c1.inter c2, fun x => and_congr (r1 x) (r2 x)⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 c3.isCompact
  have d : ∀ u ∈ ProPGrothendieck.Ge L, (u, σ u) ∈ R := fun u m => (r _).2 ⟨mul_mem (inv_mem m) (s1 u m), by simp⟩
  have d' : ∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → ∃ t ∈ ProPGrothendieck.Ge L, (e, t⁻¹ * e) ∈ R := fun e h => by
    obtain ⟨t, m, w⟩ := b e h
    refine ⟨t, m, (r _).2 ⟨by simpa [mul_assoc] using n0.conj_mem' _ (inv_mem m) e, ?_⟩⟩
    simpa [mul_assoc] using n1.conj_mem' _ (inv_mem ((z2 _).2 w)) e
  have op : ∀ U : Subgroup (Ω ≃ₐ[L] Ω), (∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → e ∈ U) → IsOpen (U : Set (Ω ≃ₐ[L] Ω)) := fun U h =>
    U.isOpen_of_mem_nhds (Filter.mem_of_superset ((isOpen_fixing_finset B).mem_nhds (x := 1) fun _ _ => rfl) h)
  let J := (MonoidHom.fst _ _).comp R.subtype
  have j1 : ∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → e ∈ J.range := fun e h => let ⟨t, _, w⟩ := d' e h; ⟨⟨_, w⟩, rfl⟩
  obtain ⟨M, m⟩ : ∃ M : IntermediateField k Ω, ∀ z, z ∈ M ↔ ∀ g ∈ J.range, g z = z := ⟨(fixedField J.range).restrictScalars k, mem_fixedField_iff _⟩
  have h : L ≤ M := fun z w => (m z).2 fun g _ => g.commutes ⟨z, w⟩
  have := hs_alg h
  have tr := (hs_tr L).symm.trans H.tr
  have f : M.FG := by
    have h' : L ≤ L ⊔ adjoin k (B : Set Ω) := le_sup_left
    have := hs_alg h'
    have := hs_gal (L ⊔ adjoin k (B : Set Ω))
    refine dn_fg (fun z w => ?_) (fg_sup H.fg ⟨B, rfl⟩) tr
    obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (L ⊔ adjoin k (B : Set Ω) :)) z).2 fun s => (m z).1 w (hsC 1 h' s) (j1 _ fun x o =>
      s.commutes ⟨x, (le_sup_right : _ ≤ L ⊔ adjoin k (B : Set Ω)) (subset_adjoin _ _ o)⟩)
    exact e ▸ y.2
  have hr : ∀ s, hsC 1 h s ∈ J.range := fun s => rep_fix _ (J.range.isClosed_of_isOpen (op _ j1)) _ fun x w => s.commutes ⟨x, (m x).2 w⟩
  obtain ⟨φ, f1, f2⟩ := hs_via (hsC 1 h) J (j.comp ((MonoidHom.snd _ _).comp R.subtype)) (hsC_cont _ _) (continuous_fst.comp continuous_subtype_val)
    (H.jc.comp (continuous_snd.comp continuous_subtype_val)) hr fun x e => by
      obtain ⟨a1, a2⟩ := (r _).1 x.2
      rw [show x.1.1 = 1 from e] at a1 a2
      exact H.ct _ (by simpa using a1) ((z2 _).1 (by simpa using a2))
  have up : ∀ x : R, ∃ s, hsC 1 h s = x.1.1 ∧ φ s = j x.1.2 := fun x => ⟨hsU x.1.1 fun z w => (m z).1 w _ ⟨x, rfl⟩, rfl, f2 _ x rfl⟩
  obtain ⟨g, θ, t1, t2, t3⟩ := (fg_hs H h f φ f1 (Subgroup.isOpen_mono (by
      rintro _ ⟨_, ⟨x, w, rfl⟩, rfl⟩
      exact (up ⟨x, w⟩).imp fun _ o => o.2) (fg_op H (R.map (.snd _ _)) (op _ fun e o => by
        obtain ⟨t, a, w⟩ := d' e o
        obtain ⟨u, a', rfl⟩ := s2 t a
        exact ⟨_, mul_mem (d u a') w, by simp⟩)))
    (fun s e => by
      obtain ⟨n, -, o⟩ := H.jk.le e
      exact (f2 s ⟨_, d (hsC 1 h s) (o ▸ n.2)⟩ rfl).trans (s3 _ e)) fun s => let ⟨x, e⟩ := hr s; ⟨x.1.2, f2 s x e.symm, e ▸ ((r _).1 x.2).1⟩).exists
  let η := AlgEquiv.ofBijective θ (dn_bij tr θ)
  have al : ∀ x, IsAlgebraic k x → η x = x := fun x w => t1 ⟨x, mem_algebraicClosure_iff.2 w⟩
  refine ⟨η, al, fun u w => ?_⟩
  obtain ⟨s, rfl, e⟩ := up ⟨_, d u w⟩
  have q : ∀ x, η (hsC η (fun z o => show θ z ∈ M from t2 ⟨z, o⟩ ▸ (g _).2) s x) = s (η x) := fun x => η.apply_symm_apply _
  exact ⟨_, (hs_mem _).2 fun x o => η.injective ((q x).trans (by rw [al x o]; exact (hs_mem _).1 w x o)), q, (t3 s _ q).trans e⟩
end ProPGrothendieck.HyperbolicCurves
