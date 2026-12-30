import Gln.GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Ideals

noncomputable section
namespace FiniteCoverTheory.Join
open GaussianFoundations.SlidingFunctions NumberField IsDedekindDomain Filter Topology Statement

theorem continuous_aut {K E G : Type} [Field K] [Field E] [Algebra K E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : G →* E ≃ₐ[K] E) (h : ∀ x, ∀ᶠ g in 𝓝 1, f g x = x) : Continuous f := by
  refine continuous_of_continuousAt_one f fun s m => ?_
  obtain ⟨M, _, le⟩ := (krullTopology_mem_nhds_one_iff K E s).1 (map_one f ▸ m)
  let b := Module.finBasis K M
  refine mem_map.2 ((eventually_all.2 fun i => h (b i)).mono fun g e => le fun x => ?_)
  exact LinearMap.congr_fun (b.ext (f₁ := (f g).toLinearMap ∘ₗ M.val.toLinearMap) (f₂ := M.val.toLinearMap) e) x

theorem eventually_fixes {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] (x : E) : ∀ᶠ σ : E ≃ₐ[K] E in 𝓝 1, σ x = x :=
  (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (one_mem _)

variable {F : Type} [Field F] [NumberField F] {k : IntermediateField ℚ Qbar} [NumberField k] (e : k ≃+* F)

variable (F) in
theorem exists_subfield : ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k), Nonempty (k ≃+* F) :=
  have e := (AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] Qbar)).toRingEquiv
  ⟨(IsAlgClosed.lift : F →ₐ[ℚ] Qbar).fieldRange, .of_ringEquiv F _ e, ⟨e.symm⟩⟩

def under : HeightOneSpectrum (𝓞 F) ≃ HeightOneSpectrum (𝓞 k) := (HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv e)).symm

theorem asIdeal_under (v) : (under e v).asIdeal = v.asIdeal.comap (RingOfIntegers.mapRingHom e.toRingHom) := rfl

theorem normOf_under (v) : normOf (under e v) = v.asIdeal.absNorm :=
  Nat.card_congr (Ideal.quotientEquiv _ _ (RingOfIntegers.mapRingEquiv e)
    (Ideal.map_comap_of_surjective _ (RingOfIntegers.mapRingEquiv e).surjective _).symm).toEquiv

def Identifies (g : GaloisGroup F ≃ₜ* k.fixingSubgroup) : Prop := ∀ (v : HeightOneSpectrum (𝓞 F)) σ (n : ℕ),
  (∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ • x - x ^ n ∈ 𝔓) ↔
    ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver (under e v).asIdeal ∧ ∀ x, (g σ).1 • x - x ^ n ∈ 𝔓

theorem exists_identifies : ∃ g, Identifies e g := by
  have : IsAlgClosure k Qbar := ⟨inferInstance, inferInstance⟩
  obtain ⟨φ, ext⟩ : ∃ φ : Qbar ≃+* AlgebraicClosure F, ∀ x : k, φ x = algebraMap F _ (e x) :=
    ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Qbar (AlgebraicClosure F) e⟩
  let g : GaloisGroup F ≃* k.fixingSubgroup := {
    toFun σ := ⟨.ofRingEquiv (f := φ.trans (σ.toRingEquiv.trans φ.symm)) (by simp), fun x => φ.symm_apply_eq.2 (by simp [ext])⟩
    invFun σ := .ofRingEquiv (f := φ.symm.trans (σ.1.toRingEquiv.trans φ)) (e.surjective.forall.2 fun x => by simpa [← ext] using σ.2 x)
    left_inv σ := by ext; simp
    right_inv σ := by ext; simp
    map_mul' σ τ := by ext; simp }
  have apply σ x : (g σ).1 x = φ.symm (σ (φ x)) := rfl
  refine ⟨⟨g, continuous_induced_rng.2 (continuous_aut ((Subgroup.subtype _).comp g.toMonoidHom) fun x => ?_),
    continuous_aut g.symm.toMonoidHom fun x => ?_⟩, fun v σ n => ?_⟩
  · exact (eventually_fixes (φ x)).mono fun σ h => φ.symm_apply_eq.2 h
  · exact ((continuous_subtype_val.tendsto 1).eventually (eventually_fixes (φ.symm x))).mono fun σ h => φ.eq_symm_apply.1 h
  let ψ := RingOfIntegers.mapRingEquiv φ
  have smul x : ψ ((g σ).1 • x) = σ • ψ x := RingOfIntegers.ext (φ.apply_symm_apply _)
  have map y : ψ (algebraMap (𝓞 k) _ y) = algebraMap _ _ (RingOfIntegers.mapRingEquiv e y) := RingOfIntegers.ext (ext y)
  change _ ↔ ∃ 𝔓 : Ideal (𝓞 Qbar), _ ∧ _ ∧ ∀ x, (g σ).1 • x - x ^ n ∈ 𝔓
  rw [(show Function.Surjective (Ideal.comap ψ) from fun I => ⟨_, Ideal.comap_map_of_bijective ψ ψ.bijective⟩).exists]
  refine exists_congr fun 𝔓 => and_congr ⟨fun _ => inferInstance, fun _ => ?_⟩ (and_congr ?_ (ψ.surjective.forall.trans (by simp [smul])))
  · rw [← Ideal.map_comap_of_surjective ψ ψ.surjective 𝔓]; infer_instance
  · simp only [Ideal.liesOver_iff, SetLike.ext_iff, Ideal.mem_comap, map]
    exact (RingOfIntegers.mapRingEquiv e).surjective.forall

variable {e} {g : GaloisGroup F ≃ₜ* k.fixingSubgroup} {d : ℕ} {K : Type} [Field K] {v : HeightOneSpectrum (𝓞 F)}

theorem Identifies.hasPolynomial_iff (h : Identifies e g) (r : k.fixingSubgroup → GL (Fin d) K) {P} : HasPolynomial (r ∘ g) v P ↔
    (∀ σ, InInertiaAt (under e v) σ → r σ = 1) ∧ ∀ σ, IsFrobAt (under e v) σ → (r σ).1.charpoly = P := by
  have one σ := h v σ 1
  simp only [pow_one] at one
  simp only [g.surjective.forall, InInertiaAt, IsFrobAt, ← one, normOf_under, ← h v, HasPolynomial]
  exact ⟨fun h => ⟨fun σ ⟨_, a, b, c⟩ => (h _ a b σ).1 c, fun σ ⟨_, a, b, c⟩ => (h _ a b σ).2 c⟩,
    fun h _ a b σ => ⟨fun c => h.1 σ ⟨_, a, b, c⟩, fun c => h.2 σ ⟨_, a, b, c⟩⟩⟩

theorem Identifies.hasPolynomial (h : Identifies e g) (r : k.fixingSubgroup →* GL (Fin d) K) (un : ∀ σ, InInertiaAt (under e v) σ → r σ = 1) {σ}
    (frob : IsFrobAt (under e v) σ) : HasPolynomial (r ∘ g) v (r σ).1.charpoly := by
  refine (h.hasPolynomial_iff r).2 ⟨un, fun τ f => ?_⟩
  obtain ⟨x, i⟩ := Systems.Ideals.isFrobAt_exists_conj frob f
  have := un _ i
  rw [map_mul, map_inv, inv_mul_eq_one] at this
  rw [← this, map_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Units.val_mul, ← map_mul, inv_mul_cancel_left]

end FiniteCoverTheory.Join
