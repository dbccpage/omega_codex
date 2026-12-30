import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Lemmas.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part19
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.EigenvaluesFromCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem descent_along_open_surjective_hom {Γ Δ M : Type} [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ] [AddCommGroup M] [Module ℚ_[p] M] {π : Γ →* RingAut (Qb p)} {g : Γ →* End ℚ_[p] M} (φ : Δ →* Γ) (s : Surjective φ) (o : ∀ U ∈ 𝓝 1, φ '' U ∈ 𝓝 1) (h : IsCutOutOfCurves₂ (π.comp φ) (g.comp φ)) : IsCutOutOfCurves₂ π g :=
  let ⟨Ω, _, _, _, r, k, Ψ, a, b, ⟨J, c⟩, d⟩ := h
  ⟨Ω, _, _, ‹_›, r, k, Ψ, a, b, ⟨J, mem_of_superset (o _ c) (by rintro _ ⟨γ, u, rfl⟩; exact u)⟩, fun X x => s.forall.2 (d X x)⟩
theorem ker_aeval_prod_le_iSup_eigenspace {K H : Type} [Field K] [AddCommGroup H] [Module K H] (D : End K H) (s : Finset K) : (aeval D (∏ μ ∈ s, (X - C μ))).ker ≤ ⨆ μ ∈ s, D.eigenspace μ := by
  classical
  induction s using Finset.induction with
  | empty => intro x o; simpa using o
  | insert a s n ih =>
    rw [Finset.prod_insert n, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime D (.prod_right fun μ m => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (ne_of_mem_of_not_mem m n).symm).isUnit), Finset.iSup_insert]
    exact sup_le_sup (fun x o => End.mem_eigenspace_iff.2 (by simpa [sub_eq_zero] using o)) ih
theorem eq_zero_of_sum_conj_equiv_eq_zero {K A B V W : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] {k : ℕ} {T : Fin k → B →ₗ[K] V} (e : A ≃ₗ[K] B) (Φ : V ≃ₗ[K] W)
    (t : ∀ v : Fin k → B, ∑ l, T l (v l) = 0 → v = 0) (v : Fin k → A) (o : ∑ l, ((fun T => Φ.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap) ∘ T) l (v l) = 0) : v = 0 :=
  funext fun l => e.map_eq_zero_iff.1 (congrFun (t (fun l => e (v l)) (Φ.map_eq_zero_iff.1 ((map_sum Φ ..).trans o))) l)
theorem range_sub_one_eq_top_of_geom_sum_eq_zero {A : Type} [AddCommGroup A] [Module ℂ_[p] A] [FiniteDimensional ℂ_[p] A] {Z : End ℂ_[p] A} (z : ∑ i ∈ Finset.range p, Z ^ i = 0) : (Z - 1).range = ⊤ :=
  LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun v o => by simpa [fun i => (End.pow_apply _ i v).trans (iterate_fixed (sub_eq_zero.1 o) i), hp.1.ne_zero, ← Nat.cast_smul_eq_nsmul ℂ_[p]] using LinearMap.congr_fun z v))
theorem j5_c {Ω Δ A H : Type} [Field Ω] [IsAlgClosed Ω] [Group Δ] [TopologicalSpace Δ] [AddCommGroup A] [Module ℂ_[p] A] [AddCommGroup H] [Module ℂ_[p] H] (ι : Ω →+* Qb p) {ϖ : Δ → Ω → Ω} {η : Δ →* End ℂ_[p] H} {Z} (e : A ≃ₗ[ℂ_[p]] H)
    (si : ∀ W : Submodule ℂ_[p] H, (∀ t, ∀ x ∈ W, η t x ∈ W) → W = ⊥ ∨ W = ⊤) (mt : IsCutOutOfCurves ϖ η Z) : ∃ (L : Type) (_ : Field L) (_ : Algebra (Qb p) L) (_ : IsAlgClosed L) (r : ℕ) (D : Fin r → IntermediateField (Qb p) L) (ε : _) (k : ℕ) (T : Fin k → A →ₗ[ℂ_[p]] CurveHomProduct p D),
      (∀ v : Fin k → A, ∑ l, T l (v l) = 0 → v = 0) ∧ ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (f : Γ →* Δ) (π : Γ →* RingAut (Qb p)) (η' : Γ →* End ℂ_[p] A), Continuous f → (∀ z, IsOpen {γ | π γ z = z}) →
        (∀ γ y, ι (ϖ (f γ) y) = π γ (ι y)) → (∀ γ l, e (η' γ l) = η (f γ) (e l)) → IsCurveMotiveRealization D (fun γ => π γ) η' Z ε (Set.range T) := by
  obtain ⟨L, _, _, _, r, C, ε, B, σ, a, ρ, h1, h2, h3, h4, h5, h6⟩ := mt
  obtain ⟨L', _, _, _, J, jc, jv, ex⟩ := exists_constant_extension_trdeg_one (K := L) ι
  obtain ⟨D, hD⟩ : ∃ D : Fin r → IntermediateField (PadicAlgCl p) L', ∀ i, D i = IntermediateField.adjoin _ (J '' C i) := ⟨_, fun _ => rfl⟩
  have dv : ∀ i, Cv (D i) ∅ := fun i => by rw [hD]; exact jv _ (h1 i).1
  choose s rc rs re rb using fun i => homsConstantFieldExtension_of completeCurveMapsFreeValues_holds p Ω L L' ι J (C i) (D i) jc (h1 i).1 (dv i) (hD i)
  choose Φ hΦ using fun i => exists_linearEquiv_span_of_bijOn (s i) (rs i) (rb i)
  have := vc_module_finite (p := p) dv
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : CurveHomProduct p C ≃ₗ[ℂ_[p]] CurveHomProduct p D, ∀ l i x, (Ψ l i).1 x = (l i).1 (s i x) := ⟨.piCongrRight Φ, fun l i x => hΦ i (l i) x⟩
  have := Ψ.symm.finiteDimensional
  obtain ⟨k, T, t1, t2, t3⟩ := mc_in si fun γ => (h2 γ).2.2
  have mo : IsCurveMotiveRealization C ϖ η Z ε (Set.range T) := ⟨σ, a, ρ, h1, fun γ => ⟨(h2 γ).1, (h2 γ).2.1, by rintro _ ⟨l, rfl⟩; exact (h2 γ).2.2 _ (t1 l)⟩, h3, h4, h5,
      h6.trans (le_antisymm (iSup₂_le fun V v => (t3 V v).trans iSup_range.ge) (biSup_mono (by rintro _ ⟨l, rfl⟩; exact t1 l)))⟩
  exact ⟨L', _, _, ‹_›, r, D, _, k, _, eq_zero_of_sum_conj_equiv_eq_zero e Ψ t2, fun Γ _ _ _ f π η' a b c d => Set.range_comp _ T ▸ mo_conj_image_constantExtension ι J s Ψ hD dv rc rs re hΨ ex e mo f π η' a b c d⟩
set_option maxHeartbeats 400000 in
theorem j5_b (mq : CutOutDescentToPadics) {Ω Θ Γ Δ A H M : Type} [Field Ω] [IsAlgClosed Ω] [Group Θ] [TopologicalSpace Θ] [IsTopologicalGroup Θ] [T2Space Θ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
    [AddCommGroup A] [Module ℂ_[p] A] [FiniteDimensional ℂ_[p] A] [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup M] [Module ℚ_[p] M] (ι : Ω →+* Qb p) {ϖ : Θ → Ω → Ω} {φ : Γ →* Θ} {F : Δ →* Θ} {π : Γ →* RingAut (Qb p)} {g : Γ →* End ℚ_[p] M}
    {ω : Θ →* End ℂ_[p] A} {η : Θ →* End ℂ_[p] H} {δ : Γ} {θ : ℂ_[p]} {m : ℕ} {Z} (e : (ω (φ δ⁻¹)).eigenspace θ ≃ₗ[ℂ_[p]] H) (R : M →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] A) (fc : Continuous φ) (f1 : Continuous F) (f2 : Surjective F) (po : ∀ z, IsOpen {γ | π γ z = z})
    (pe : ∀ γ y, ι (ϖ (φ γ) y) = π γ (ι y)) (πδ : π δ = 1) (pd : IsPrimitiveRoot θ (p ^ (m + 1))) (sp : ⨆ μ : {μ : ℂ_[p] // IsPrimitiveRoot μ (p ^ (m + 1))}, (ω (φ δ⁻¹)).eigenspace μ = ⊤)
    (hR : ∀ μ, IsPrimitiveRoot μ (p ^ (m + 1)) → ∃ (τ : ℂ_[p] ≃+* ℂ_[p]) (R : A ≃+ A), Continuous τ ∧ Continuous τ.symm ∧ τ θ = μ ∧ (∀ a x, R (a • x) = τ a • R x) ∧ ∀ γ x, R (ω γ x) = ω γ (R x))
    (ee : ∀ (t : Θ) x, ((e.symm.conjAlgEquiv ℂ_[p]) (η t) x).1 = ω t x) (z0 : ∑ i ∈ Finset.range p, (ω (φ δ⁻¹) ^ p ^ m) ^ i = 0) (si : ∀ W : Submodule ℂ_[p] H, (∀ t, ∀ x ∈ W, η t x ∈ W) → W = ⊥ ∨ W = ⊤)
    (zl : Z ≤ (IntermediateField.adjoin ℚ {θ}).toSubfield) (mt : IsCutOutOfCurves (fun e => ϖ (F e)) (η.comp F) Z) (li : ∀ n (v : Fin n → M), LinearIndependent ℚ_[p] v → LinearIndependent ℂ_[p] (R ∘ v)) (eq : ∀ γ v, R (g γ v) = ω (φ γ) (R v))
    (tp : ∀ v, v ∈ Submodule.span ℂ_[p] (Set.range R)) : IsCutOutOfCurves₂ π g := by
  obtain ⟨L', _, _, _, r, D, ε, k, T, t2, mo⟩ := j5_c ι e (fun W w => si W (f2.forall.2 w)) mt
  let Λ := (φ.comp (.fst Γ Δ)).eqLocus (F.comp (.snd _ _))
  let u := (MonoidHom.fst _ _).comp Λ.subtype
  have su : Surjective u := fun γ => (f2 (φ γ)).elim fun x o => ⟨⟨(γ, x), o.symm⟩, rfl⟩
  obtain ⟨δ, rfl⟩ := su δ
  obtain ⟨ε', k, U, mo, inj⟩ := mc_main (ω := (ω.comp φ).comp u) (δ := δ⁻¹) (NeZero.ne _) pd sp (fun μ o => (hR μ o).imp fun _ => Exists.imp fun _ o => ⟨o.1, o.2.1, o.2.2.1, o.2.2.2.1, fun _ => o.2.2.2.2 _⟩)
    (η := (e.symm.conjAlgEquiv ℂ_[p]).toAlgHom.toMonoidHom.comp ((η.comp φ).comp u)) (fun γ => ee _) zl
    (mo Λ ((MonoidHom.snd _ _).comp Λ.subtype) (π.comp u) _ (continuous_snd.comp continuous_subtype_val)
      (fun z => (po z).preimage (continuous_fst.comp continuous_subtype_val)) (fun γ y => (congrArg (fun t : Θ => ι (ϖ t y)) γ.2.symm).trans (pe _ y)) fun γ l => (e.apply_symm_apply _).trans (congrArg (η · (e l)) γ.2))
    t2
  have zz : (ω.comp φ).comp u (δ⁻¹ ^ p ^ m) = ω (φ (u δ)⁻¹) ^ p ^ m := map_pow ..
  refine descent_along_open_surjective_hom u su (fun V v => ?_) (mq p Λ _ A L' (π.comp u) (g.comp u) _ R (δ⁻¹ ^ p ^ m) r D ε' k U mo inj li (fun γ => eq _) (by simp [πδ]) (by rw [zz, ← sub_eq_zero, ← geom_sum_mul, z0, zero_mul]) ((top_unique fun v _ => tp v).trans (Eq.symm ?_)))
  · obtain ⟨W, w, q⟩ := (mem_nhds_subtype ..).1 v
    obtain ⟨W₁, w1, W₂, w2, w⟩ := mem_nhds_prod_iff.1 w
    filter_upwards [w1, (fc.tendsto' 1 _ ((map_one φ).trans (map_one F).symm)) ((MonoidHom.isOpenQuotientMap_of_isQuotientMap (f1.isClosedMap.isQuotientMap f1 f2)).isOpenMap.image_mem_nhds w2)] with γ a ⟨x, b, c⟩
    exact ⟨⟨(γ, x), c.symm⟩, q (w ⟨a, b⟩), rfl⟩
  exact zz ▸ range_sub_one_eq_top_of_geom_sum_eq_zero z0
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
