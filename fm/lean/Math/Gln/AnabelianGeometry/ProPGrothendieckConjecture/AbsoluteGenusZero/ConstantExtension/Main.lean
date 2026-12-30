import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.Lemmas

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Filter Topology

section
variable {R V V' H H' : Type} [Field R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H']
  (Φ : V ≃ₗ[R] V') (φ : H' ≃ₗ[R] H)
theorem commute_conj_and_intertwining {ε ρ : Module.End R V} {B : Set (H →ₗ[R] V)} {η : Module.End R H} {η' : Module.End R H'} (he : ∀ l, φ (η' l) = η (φ l))
    (h : Commute ε ρ ∧ ∀ T ∈ B, T ∘ₗ η = ρ ∘ₗ T) :
    Commute (Φ.conj ε) (Φ.conj ρ) ∧ ∀ T ∈ (fun T => Φ.toLinearMap ∘ₗ T ∘ₗ φ.toLinearMap) '' B, T ∘ₗ η' = Φ.conj ρ ∘ₗ T := by
  refine ⟨(Φ.conj_comp ρ ε).symm.trans ((congrArg Φ.conj h.1.eq).trans (Φ.conj_comp ε ρ)), ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  refine LinearMap.ext fun l => ?_
  have := LinearMap.congr_fun (h.2 T hT) (φ l)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, he] at this ⊢
  rw [this]

theorem conj_idempotent_range_eq_iSup {ε : Module.End R V} {B : Set (H →ₗ[R] V)} {Z : Subfield R} {S S'} (hS : ∀ x ∈ S, Φ.conj x ∈ S')
    (h : ε ∈ Submodule.span Z S ∧ ε * ε = ε ∧ ε ≠ 0 ∧ ε.range = ⨆ T ∈ B, T.range) : Φ.conj ε ∈ Submodule.span Z S' ∧ Φ.conj ε * Φ.conj ε = Φ.conj ε ∧
      Φ.conj ε ≠ 0 ∧ (Φ.conj ε).range = ⨆ T ∈ (fun T => Φ.toLinearMap ∘ₗ T ∘ₗ φ.toLinearMap) '' B, T.range := by
  obtain ⟨h3, h4, h5, h6⟩ := h
  refine ⟨?_, (Φ.conj_comp ε ε).symm.trans (congrArg Φ.conj h4), fun h => h5 (Φ.conj.map_eq_zero_iff.1 h), ?_⟩
  · clear h4 h5 h6
    induction h3 using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hS x hx)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul c x _ h => rw [show Φ.conj (c • x) = c • Φ.conj x from Φ.conj.map_smul c.1 x]; exact Submodule.smul_mem _ _ h
  · rw [iSup_image, LinearEquiv.conj_apply, LinearMap.range_comp_of_range_eq_top _ Φ.symm.range, LinearMap.range_comp, h6]
    simp only [Submodule.map_iSup, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
end

theorem mo_conj_image_constantExtension {p : ℕ} [Fact p.Prime] {k k' K F Γ Γ' H H' : Type} [Field k] [Field k'] [IsAlgClosed k'] [Field K] [Field F] [Algebra k K] [Algebra k' F] {n : ℕ}
    [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H'] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    {C : Fin n → IntermediateField k K} {D : Fin n → IntermediateField k' F} (ι : k →+* k') (J : K →+* F) (r : ∀ i, Ge (D i) →* Ge (C i))
    (Φ : CurveHomProduct p C ≃ₗ[ℂ_[p]] CurveHomProduct p D) (hD : ∀ i, D i = adjoin k' (J '' C i)) (jv : ∀ i, Cv (D i) ∅) (rc : ∀ i, Continuous (r i)) (rs : ∀ i, Function.Surjective (r i))
    (re : ∀ i u z, J ((r i u).1 z) = u.1 (J z)) (hΦ : ∀ l i x, (Φ l i).1 x = (l i).1 (r i x))
    (ex : ∀ (a : RingAut K) (g0 : k → k) (g : RingAut k'), Function.Surjective g0 → (∀ c, a (algebraMap k K c) = algebraMap k K (g0 c)) → (∀ c, ι (g0 c) = g (ι c)) →
      ∃ A : RingAut F, (∀ z, A (J z) = J (a z)) ∧ ∀ c, A (algebraMap k' F c) = algebraMap k' F (g c))
    {π : Γ → k → k} {η : Γ →* Module.End ℂ_[p] H} {Z ε B} (φ : H' ≃ₗ[ℂ_[p]] H) (mo : IsCurveMotiveRealization C π η Z ε B) (f : Γ' →* Γ) (π' : Γ' →* RingAut k') (η' : Γ' →* Module.End ℂ_[p] H')
    (fc : Continuous f) (po : ∀ z, IsOpen {γ | π' γ z = z}) (pe : ∀ γ y, ι (π (f γ) y) = π' γ (ι y)) (he : ∀ γ l, φ (η' γ l) = η (f γ) (φ l)) :
    IsCurveMotiveRealization D (fun γ => π' γ) η' Z (Φ.conj ε) ((fun T => Φ.toLinearMap ∘ₗ T ∘ₗ φ.toLinearMap) '' B) := by
  obtain ⟨σ, a, ρ, h1, h2, h3⟩ := mo
  have one : ∀ i, ∀ z ∈ C i, a 1 i z = z := fun i z hz => by
    have := ((h1 i).2 z hz).2 1 1
    rw [mul_one, map_one, Equiv.Perm.one_apply] at this
    exact (a 1 i).injective this.symm
  have sj : ∀ (_ : Fin n) e, Function.Surjective (π e) := fun i e c => ⟨π e⁻¹ c, (algebraMap k K).injective (by
    have := ((h1 i).2 _ ((C i).algebraMap_mem c)).2 e⁻¹ e
    rw [mul_inv_cancel, one i _ ((C i).algebraMap_mem c), ((h2 _).1 _).1, ((h2 _).1 _).1] at this
    exact this.symm)⟩
  choose A a1 a2 using fun γ i => ex (a (f γ) i) (π (f γ)) (π' γ) (sj i _) ((h2 _).1 i).1 (pe γ)
  refine ⟨σ.comp f, A, fun γ => Φ.conj (ρ (f γ)), fun i => ⟨jv i, fun z hz => ?_⟩,
    fun γ => ⟨symmetry_extends_constantExtension J r Φ hD re hΦ (h2 _).1 _ _ (a1 γ) (a2 γ), commute_conj_and_intertwining Φ φ (he γ) (h2 _).2⟩,
    conj_idempotent_range_eq_iSup Φ φ (conj_mem_correspondences J r Φ hD rc rs re hΦ fun b => ex b.toRingEquiv id 1 Function.surjective_id b.commutes fun _ => rfl) h3⟩
  · rw [hD] at hz
    have co : ∀ e e', A (e' * e) i z = A e' (σ.comp f e i) (A e i z) := fun e e' =>
      ringAut_eq_of_mem_adjoin (A (e' * e) i) (A e' (σ.comp f e i) * A e i) _ (by
        rintro _ ⟨y, hy, rfl⟩
        rw [RingAut.mul_apply, a1, a1, a1, map_mul, ((h1 i).2 y hy).2]; rfl)
        (fun c => by rw [RingAut.mul_apply, a2, a2, a2, map_mul]; rfl) z hz
    have ev : ∀ y ∈ C i, ∀ᶠ e in 𝓝 (1 : Γ'), σ (f e) i = i ∧ a (f e) i y = y := fun y hy =>
      (((h1 i).2 y hy).1.preimage fc).mem_nhds (show σ (f 1) i = i ∧ a (f 1) i y = y by rw [map_one, map_one]; exact ⟨rfl, one i y hy⟩)
    refine ⟨isOpen_stabilizer_of_eventually (σ.comp f) (fun e i => A e i) i z co (((ev 0 (zero_mem _)).mono fun _ h => h.1).and
      (eventually_eq_of_mem_adjoin _ (fun e => A e i) (fun _ => 1) _ ?_ (fun c => ?_) z hz)), co⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (ev y hy).mono fun e h => by rw [a1, h.2]; rfl
    · have : ∀ᶠ e in 𝓝 (1 : Γ'), π' e c = c := (po c).mem_nhds (show π' 1 c = c by rw [map_one]; rfl)
      exact this.mono fun e h => by rw [a2, h]; rfl

theorem of_bv (bv : HomsConstantFieldExtension) : MotiveConstantFieldExtension := by
  intro p _ Ω Γ H H' _ _ _ _ _ _ _ _ π η Z ι φ _ ⟨K, _, _, _, n, C, ε, B, mo⟩
  obtain ⟨F, _, _, _, J, jc, jv, ex⟩ := exists_constant_extension_trdeg_one (K := K) ι
  obtain ⟨D, hD⟩ : ∃ D : Fin n → IntermediateField (PadicAlgCl p) F, ∀ i, D i = adjoin _ (J '' C i) := ⟨_, fun _ => rfl⟩
  have cv : ∀ i, Cv (C i) ∅ := by
    obtain ⟨_, _, _, h, -⟩ := mo
    exact fun i => (h i).1
  have dv : ∀ i, Cv (D i) ∅ := fun i => by rw [hD]; exact jv _ (cv i)
  choose r rc rs re rb using fun i => bv p Ω K F ι J (C i) (D i) jc (cv i) (dv i) (hD i)
  choose Φ hΦ using fun i => exists_linearEquiv_span_of_bijOn (r i) (rs i) (rb i)
  exact ⟨F, _, _, ‹_›, n, D, _, _, fun Γ' _ _ _ => mo_conj_image_constantExtension ι J r (LinearEquiv.piCongrRight Φ) hD dv rc rs re (fun l i x => hΦ i (l i) x) ex φ mo⟩

theorem motiveConstantFieldExtension_of (bv : HomsConstantFieldExtension) (_ex : SubfieldMapExtension) : MotiveConstantFieldExtension := of_bv bv
end ProPGrothendieck.AbsoluteGenusZero
