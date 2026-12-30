import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.PrimeIdeals
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂.FiniteCoverBranch
open RankInduction₂.Purity₃ TensorProduct
variable {R Λ O k L B 𝔅 : Type} [CommRing R] [CommRing Λ] [CommRing O] [Field k] [Ring B] [Ring 𝔅] [Algebra O 𝔅]

theorem ev_comp (φ : R →+* Λ) (g : Λ →+* O) (ρ : L → 𝔅) (f) : ev g ρ (MonoidAlgebra.mapRingHom _ φ f) = ev (g.comp φ) ρ f := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp only [RingHom.map_zero]
  | add _ _ a b => simp only [RingHom.map_add, a, b]
  | single w r => rw [MonoidAlgebra.mapRingHom_single, ModuleAnnihilators.ev_single, ModuleAnnihilators.ev_single]; rfl

variable (R O) in
theorem exists_prime {X : Type} [Ring X] [IsNoetherianRing R] [Algebra R B] (Φ : X →+* B) (v : X →+* 𝔅) (le : ∀ Q, Φ Q = 0 → v Q = 0) {𝒮 : Submonoid 𝔅} (z : 0 ∉ 𝒮) :
    ∃ 𝔪 : PrimeSpectrum R, ∀ s ∈ 𝒮, s ∉ Submodule.span O (v '' {Q | Φ Q ∈ 𝔪.1 • (⊤ : Submodule R B)}) := by
  by_contra! H
  obtain ⟨Z, h⟩ := PrimeSpectrum.exists_primeSpectrum_prod_le R ⊥
  obtain ⟨s, m, e⟩ := (Z.map PrimeSpectrum.asIdeal).prod_induction (fun J => ∃ s ∈ 𝒮, s ∈ Submodule.span O (v '' {Q | Φ Q ∈ J • (⊤ : Submodule R B)}))
    (fun I J ⟨s, a, b⟩ ⟨t, c, d⟩ => ⟨s * t, mul_mem a c, by
      refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul b d))
      rintro _ ⟨_, ⟨a, s, rfl⟩, _, ⟨b, t, rfl⟩, rfl⟩
      refine ⟨a * b, ?_, v.map_mul ..⟩
      rw [Set.mem_setOf, Φ.map_mul, Submodule.mul_smul]
      refine Submodule.smul_induction_on (x := Φ a) s (fun r h x _ => ?_) fun _ _ a b => by rw [add_mul]; exact add_mem a b
      rw [smul_mul_assoc]; exact Submodule.smul_mem_smul h (Submodule.smul_top_le_comap_smul_top J (.mulLeft R x) t)⟩)
    ⟨1, one_mem _, Submodule.subset_span ⟨1, by simp⟩⟩ (Multiset.forall_mem_map_iff.2 fun _ _ => H _)
  rw [le_bot_iff.1 h, Submodule.bot_smul, Submodule.span_eq_bot.2 (Set.forall_mem_image.2 (by exact le)), Submodule.mem_bot] at e
  exact z (e ▸ m)

theorem exists_branch [IsAlgClosed k] [Algebra k B] [IsLocalRing R] {φ : R →+* Λ} (fin : φ.Finite) (flat : φ.Flat) {g : R →+* k} {ρ : L → B} {f : Λ →+* O} {v : L → 𝔅}
    (le : kerOf g ρ ≤ kerOf (f.comp φ) v) {𝒮 : Submonoid 𝔅} (z : 0 ∉ 𝒮) : ∃ x : Λ →+* k, x.comp φ = g ∧ ∀ s ∈ 𝒮, s ∉ Submodule.span O (ev f v '' {Q | ev x ρ Q = 0}) := by
  algebraize [φ, g]
  have : Module.Free R Λ := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, ⟨b⟩⟩ : ∃ r, Nonempty (Module.Basis (Fin r) R Λ) := ⟨_, ⟨Module.finBasis R Λ⟩⟩
  obtain ⟨A, _, _, ι, c, sq, bc⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (ι : Λ →+* A) (c : Module.Basis (Fin r) k A), (∀ a, ι (φ a) = algebraMap k A (g a)) ∧ ∀ i, ι (b i) = c i :=
    ⟨k ⊗[R] Λ, inferInstance, inferInstance, Algebra.TensorProduct.includeRight.toRingHom, b.baseChange k, Algebra.TensorProduct.includeRight.commutes, by simp⟩
  have := Module.Finite.of_basis c
  have := IsNoetherianRing.of_finite k A
  obtain ⟨Φ, e⟩ : ∃ Φ : Pol Λ L →+* A ⊗[k] B, ∀ w a, Φ (.single w a) = ι a ⊗ₜ FreeMonoid.lift ρ w := ⟨ev ι fun l => 1 ⊗ₜ ρ l, fun w a => by
    rw [ModuleAnnihilators.ev_single, tmul_eq_smul_one_tmul]
    exact congrArg _ (FreeMonoid.hom_map_lift (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toMonoidHom ρ w).symm⟩
  obtain ⟨⟨𝔪, _⟩, H⟩ := exists_prime A O Φ (ev f v) (fun Q => by
    obtain ⟨q, s, t⟩ : ∃ q : Fin r → Pol R L, Φ Q = ∑ i, c i ⊗ₜ ev g ρ (q i) ∧ ev f v Q = ∑ i, f (b i) • ev (f.comp φ) v (q i) := by
      induction Q using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add _ _ h h' => obtain ⟨⟨q, s⟩, q', t⟩ := And.intro h h'; exact ⟨q + q', by simp only [RingHom.map_add, s, t, Pi.add_apply, tmul_add, smul_add, Finset.sum_add_distrib, and_self]⟩
      | single w a =>
        obtain ⟨d, rfl⟩ : ∃ d : Fin r → R, ∑ i, φ (d i) * b i = a := ⟨_, b.sum_repr a⟩
        refine ⟨fun i => .single w (d i), ?_, ?_⟩ <;> simp only [e, ModuleAnnihilators.ev_single] <;> simp only [map_sum, map_mul]
        · simp only [sq, bc, ← Algebra.smul_def, sum_tmul, smul_tmul]
        · simp only [Finset.sum_smul, smul_smul, RingHom.comp_apply, mul_comm]
    refine fun h => t.trans (Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (le ?_))
    simpa [Finsupp.single_apply] using congrArg (fun x => TensorProduct.lid k B ((c.coord i).rTensor B x)) (s.symm.trans h)) z
  let j : A ⧸ 𝔪 →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ 𝔪)) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  obtain ⟨ξ, m⟩ : ∃ ξ : A →ₐ[k] k, ∀ a, a - algebraMap k A (ξ a) ∈ 𝔪 :=
    ⟨j.comp (Ideal.Quotient.mkₐ k 𝔪), fun a => Ideal.Quotient.eq.1 ((show Function.Injective j from AlgEquiv.injective _) (j.commutes _).symm)⟩
  have key (Q) : Φ Q - 1 ⊗ₜ ev (ξ.toRingHom.comp ι) ρ Q ∈ 𝔪 • (⊤ : Submodule A (A ⊗[k] B)) := by
    induction Q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ s t => rw [RingHom.map_add, RingHom.map_add, tmul_add, add_sub_add_comm]; exact add_mem s t
    | single w a => rw [e, ModuleAnnihilators.ev_single, ← smul_tmul, ← sub_tmul, tmul_eq_smul_one_tmul, ← Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem_smul (m _) trivial
  exact ⟨ξ.toRingHom.comp ι, RingHom.ext fun a => (congrArg ξ (sq a)).trans (ξ.commutes _), fun s a h => H s a <| Submodule.span_mono (Set.image_mono fun Q (z : _ = _) => by
    have := key Q; rwa [z, tmul_zero, sub_zero] at this) h⟩

end ArtinAllFields.EF.BlockStep₂.FiniteCoverBranch
