import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentationCount.SchurLemma
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1f

section main
variable {ι Γ : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, FiniteDimensional ℂ (V i)]

theorem alg_top (A : Subalgebra ℂ (∀ i, Module.End ℂ (V i))) (ρ : ∀ i, Γ → Module.End ℂ (V i))
    (hnt : ∀ i, Nontrivial (V i))
    (hgen : ∀ g, (fun i => ρ i g : ∀ i, Module.End ℂ (V i)) ∈ A)
    (hirr : ∀ i (S : Submodule ℂ (V i)), (∀ g, ∀ a ∈ S, ρ i g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdist : ∀ i j, i ≠ j → ∀ T : V i →ₗ[ℂ] V j, (∀ g a, T (ρ i g a) = ρ j g (T a)) → T = 0) :
    A = ⊤ := by
  have hsm : ∀ (a : A) (m : ∀ i, V i) i, (a • m) i = (a : ∀ i, Module.End ℂ (V i)) i (m i) :=
    fun _ _ _ => rfl
  have hc : ∀ (c : ℂ) (m : ∀ i, V i), (algebraMap ℂ A c) • m = c • m := by
    intro c m; funext i; rw [hsm]; simp [Algebra.algebraMap_eq_smul_one]
  have hg : ∀ g j (v : V j), (⟨_, hgen g⟩ : A) • Pi.single j v = Pi.single j (ρ j g v) := by
    intro g j v; funext k; rw [hsm]
    by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsmul : ∀ (c : ℂ) j (v : V j), (Pi.single j (c • v) : ∀ i, V i) = c • (Pi.single j v : ∀ i, V i) := by
    intro c j v; funext k; by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  let N : ι → Submodule A (∀ i, V i) := fun i =>
    { carrier := {m | ∀ j, j ≠ i → m j = 0}
      add_mem' := by intro a b ha hb j hj; simp [ha j hj, hb j hj]
      zero_mem' := by intro j _; rfl
      smul_mem' := by intro a m hm j hj; show (a • m) j = 0; rw [hsm, hm j hj, map_zero] }
  have hpi : ∀ i m, m ∈ N i → m = Pi.single i (m i) := by
    intro i m hm; funext j; by_cases h : j = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; exact hm j h
  have hsing : ∀ i (v : V i), Pi.single i v ∈ N i := by
    intro i v j hj; exact Pi.single_eq_of_ne hj v
  have hatom : ∀ i, IsAtom (N i) := by
    intro i
    haveI := hnt i
    refine ⟨fun h => ?_, fun b hb => ?_⟩
    · obtain ⟨v, hv⟩ := exists_ne (0 : V i)
      have h1 : Pi.single i v ∈ N i := hsing i v
      rw [h, Submodule.mem_bot] at h1
      exact hv (by simpa using congrFun h1 i)
    · let S : Submodule ℂ (V i) :=
        { carrier := {v | Pi.single i v ∈ b}
          add_mem' := by intro a c ha hc; show Pi.single i (a + c) ∈ b; rw [Pi.single_add]; exact b.add_mem ha hc
          zero_mem' := by show Pi.single i 0 ∈ b; rw [Pi.single_zero]; exact b.zero_mem
          smul_mem' := by
            intro c v hv; show Pi.single i (c • v) ∈ b; rw [hsmul, ← hc]; exact b.smul_mem _ hv }
      rcases hirr i S (fun g a ha => by
        show Pi.single i (ρ i g a) ∈ b; rw [← hg]; exact b.smul_mem _ ha) with h | h
      · rw [eq_bot_iff]; intro m hm
        have hm' := hpi i m (hb.1 hm)
        have : m i ∈ S := by show Pi.single i (m i) ∈ b; rw [← hm']; exact hm
        rw [h, Submodule.mem_bot] at this
        rw [Submodule.mem_bot, hm', this, Pi.single_zero]
      · exfalso; apply hb.2; intro m hm
        rw [hpi i m hm]
        have : m i ∈ S := h ▸ Submodule.mem_top
        exact this
  haveI : IsSemisimpleModule A (∀ i, V i) := by
    apply IsSemisimpleModule.of_sSup_simples_eq_top
    rw [eq_top_iff]; intro m _
    rw [← Finset.univ_sum_single m]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    exact Submodule.mem_sSup_of_mem (isSimpleModule_iff_isAtom.2 (hatom i)) (hsing i (m i))
  have hstr := endo_diag A ρ hnt hgen hirr hdist
  rw [eq_top_iff]; intro T _
  let f : Module.End (Module.End A (∀ i, V i)) (∀ i, V i) :=
    { toFun := fun m i => T i (m i)
      map_add' := by intro a b; funext i; simp
      map_smul' := by
        intro φ m
        obtain ⟨c, hcφ⟩ := hstr φ
        funext i
        simp only [RingHom.id_apply, Module.End.smul_def]
        rw [hcφ, hcφ, map_smul] }
  let s : Finset (∀ i, V i) := Finset.univ.image (Module.finBasis ℂ (∀ i, V i))
  obtain ⟨r, hr⟩ := jacobson_density (R := A) f s
  let F1 : (∀ i, V i) →ₗ[ℂ] (∀ i, V i) := LinearMap.pi (fun i => T i ∘ₗ LinearMap.proj i)
  let F2 : (∀ i, V i) →ₗ[ℂ] (∀ i, V i) :=
    LinearMap.pi (fun i => (r : ∀ i, Module.End ℂ (V i)) i ∘ₗ LinearMap.proj i)
  have hF : F1 = F2 := by
    apply (Module.finBasis ℂ (∀ i, V i)).ext
    intro k
    have := hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    exact this
  have hT : T = (r : ∀ i, Module.End ℂ (V i)) := by
    funext i; ext v
    have := congrArg (fun F : (∀ i, V i) →ₗ[ℂ] (∀ i, V i) => F (Pi.single i v) i) hF
    simpa [F1, F2] using this
  rw [hT]; exact r.2

theorem span_eq_top (ρ : ∀ i, Γ → Module.End ℂ (V i)) (hnt : ∀ i, Nontrivial (V i))
    (hmul : ∀ g h, ∃ k, ∀ i, ρ i k = ρ i g * ρ i h) (hone : ∃ k, ∀ i, ρ i k = 1)
    (hirr : ∀ i (S : Submodule ℂ (V i)), (∀ g, ∀ a ∈ S, ρ i g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdist : ∀ i j, i ≠ j → ∀ T : V i →ₗ[ℂ] V j, (∀ g a, T (ρ i g a) = ρ j g (T a)) → T = 0) :
    Submodule.span ℂ (Set.range fun g : Γ => (fun i => ρ i g : ∀ i, Module.End ℂ (V i))) = ⊤ := by
  set R := Set.range fun g : Γ => (fun i => ρ i g : ∀ i, Module.End ℂ (V i)) with hR
  let Sm : Submonoid (∀ i, Module.End ℂ (V i)) :=
    { carrier := R
      mul_mem' := by
        rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
        obtain ⟨k, hk⟩ := hmul g h
        exact ⟨k, funext hk⟩
      one_mem' := by obtain ⟨k, hk⟩ := hone; exact ⟨k, funext hk⟩ }
  have hAle : Subalgebra.toSubmodule (Algebra.adjoin ℂ R) ≤ Submodule.span ℂ R := by
    rw [Algebra.adjoin_eq_span]
    apply Submodule.span_mono
    intro x hx
    exact (Submonoid.closure_le (S := Sm)).2 (fun y hy => hy) hx
  have hA := alg_top (Algebra.adjoin ℂ R) ρ hnt (fun g => Algebra.subset_adjoin ⟨g, rfl⟩) hirr hdist
  rw [eq_top_iff]; intro T _
  exact hAle (show T ∈ Algebra.adjoin ℂ R by rw [hA]; trivial)

theorem sum_sq_le (ρ : ∀ i, Γ → Module.End ℂ (V i)) (hnt : ∀ i, Nontrivial (V i))
    (hmul : ∀ g h, ∃ k, ∀ i, ρ i k = ρ i g * ρ i h) (hone : ∃ k, ∀ i, ρ i k = 1)
    (hirr : ∀ i (S : Submodule ℂ (V i)), (∀ g, ∀ a ∈ S, ρ i g a ∈ S) → S = ⊥ ∨ S = ⊤)
    (hdist : ∀ i j, i ≠ j → ∀ T : V i →ₗ[ℂ] V j, (∀ g a, T (ρ i g a) = ρ j g (T a)) → T = 0)
    (S : Finset Γ) (hS : ∀ g, ∃ s ∈ S, ∃ c : ℂ, ∀ i, ρ i g = c • ρ i s) :
    ∑ i, Module.finrank ℂ (V i) ^ 2 ≤ S.card := by
  have htop := span_eq_top ρ hnt hmul hone hirr hdist
  let img : Finset (∀ i, Module.End ℂ (V i)) := S.image (fun g i => ρ i g)
  have hle : (⊤ : Submodule ℂ (∀ i, Module.End ℂ (V i))) ≤ Submodule.span ℂ (img : Set _) := by
    rw [← htop]; apply Submodule.span_le.2; rintro _ ⟨g, rfl⟩
    obtain ⟨s, hs, c, hc⟩ := hS g
    have e : (fun i => ρ i g : ∀ i, Module.End ℂ (V i)) = c • (fun i => ρ i s) := funext hc
    show (fun i => ρ i g : ∀ i, Module.End ℂ (V i)) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp only [img, Finset.coe_image]; exact ⟨s, hs, rfl⟩))
  have h1 : Module.finrank ℂ (∀ i, Module.End ℂ (V i)) = ∑ i, Module.finrank ℂ (V i) ^ 2 := by
    rw [Module.finrank_pi_fintype]; congr 1; funext i; rw [Module.finrank_linearMap, sq]
  have hsp : Submodule.span ℂ (img : Set (∀ i, Module.End ℂ (V i))) = ⊤ := eq_top_iff.2 hle
  have h2 : Module.finrank ℂ (∀ i, Module.End ℂ (V i)) ≤ img.card := by
    have h3 := finrank_span_finset_le_card (R := ℂ) img
    unfold Set.finrank at h3
    rw [hsp, LinearEquiv.finrank_eq Submodule.topEquiv] at h3
    exact h3
  rw [← h1]; exact h2.trans Finset.card_image_le

end main
end ArtinGaloisProofs.a5_e1f
