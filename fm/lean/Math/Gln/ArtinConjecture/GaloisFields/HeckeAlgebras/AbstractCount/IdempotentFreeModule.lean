import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MonoidAlgebra IsLocalRing

namespace ArtinGaloisProofs.EigenspaceRankAlgebra

section
variable {O Δ : Type} [CommRing O] [IsLocalRing O] [Group Δ] [Finite Δ] {p : ℕ} [Fact p.Prime] {d : ℕ}

noncomputable def eps : MonoidAlgebra O Δ →ₐ[O] ResidueField O :=
  MonoidAlgebra.lift O (ResidueField O) Δ 1

theorem eps_of (g : Δ) : eps (O := O) (MonoidAlgebra.of O Δ g) = 1 := by
  simp [eps]

variable [Finite (ResidueField O)] (hp : (p : ResidueField O) = 0) (hΔ : IsPGroup p Δ)
include hp hΔ

theorem top_of_red (S : Submodule (MonoidAlgebra O Δ) (Fin d → MonoidAlgebra O Δ))
    (h : ∀ v : Fin d → ResidueField O, ∃ x ∈ S, ∀ i, eps (x i) = v i) : S = ⊤ := by
  let M := Fin d → MonoidAlgebra O Δ
  let k := ResidueField O
  have hfin : Module.Finite O (MonoidAlgebra O Δ) := inferInstance
  have key : ∀ φ : M →ₗ[O] k, (∀ x ∈ S, φ x = 0) → φ = 0 := by
    let X := {φ : M →ₗ[O] k // ∀ x ∈ S, φ x = 0}
    have : Finite (M →ₗ[O] k) := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := O) (M := M)
      exact Finite.of_injective (fun φ (m : s) => φ m) fun φ ψ hh => LinearMap.ext_on hs fun m hm => congrFun hh ⟨m, hm⟩
    let act : MulAction Δ X :=
      { smul := fun g φ => ⟨φ.1.comp (DistribSMul.toLinearMap O M (MonoidAlgebra.of O Δ g⁻¹)), fun x hx =>
          φ.2 _ (S.smul_mem _ hx)⟩
        one_smul := fun φ => Subtype.ext <| LinearMap.ext fun x => by
          show φ.1 (MonoidAlgebra.of O Δ 1⁻¹ • x) = φ.1 x
          rw [inv_one, map_one, one_smul]
        mul_smul := fun a b φ => Subtype.ext <| LinearMap.ext fun x => by
          show φ.1 (MonoidAlgebra.of O Δ (a * b)⁻¹ • x) =
            φ.1 (MonoidAlgebra.of O Δ b⁻¹ • (MonoidAlgebra.of O Δ a⁻¹ • x))
          rw [mul_inv_rev, map_mul, mul_smul] }
    by_contra hne
    push Not at hne
    obtain ⟨φ, hφ, hφ0⟩ := hne
    let N : AddSubgroup (M →ₗ[O] k) :=
      { carrier := {φ | ∀ x ∈ S, φ x = 0}
        add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
        zero_mem' := fun x _ => rfl
        neg_mem' := fun ha x hx => by simp [ha x hx] }
    have hdvd : p ∣ Nat.card X := by
      have ho : addOrderOf (⟨φ, hφ⟩ : N) = p := by
        refine addOrderOf_eq_prime (Subtype.ext <| LinearMap.ext fun x => ?_) fun e => hφ0 (congrArg Subtype.val e)
        show p • φ x = 0
        rw [nsmul_eq_mul, hp, zero_mul]
      have := addOrderOf_dvd_natCard (⟨φ, hφ⟩ : N)
      rwa [ho] at this
    obtain ⟨⟨ψ, hψ⟩, hfix, hne⟩ := hΔ.exists_fixed_point_of_prime_dvd_card_of_fixed_point X hdvd
      (a := ⟨0, fun _ _ => rfl⟩) (fun g => rfl)
    have inv : ∀ (a : MonoidAlgebra O Δ) (x : M), ψ (a • x) = eps a * ψ x := by
      intro a x
      induction a using MonoidAlgebra.induction_on with
      | of g =>
        rw [eps_of, one_mul]
        have := congrArg (fun z : X => z.1 x) (hfix g⁻¹)
        change ψ (MonoidAlgebra.of O Δ g⁻¹⁻¹ • x) = ψ x at this
        rwa [inv_inv] at this
      | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_mul]
      | smul r a ha => rw [smul_assoc, map_smul, ha, map_smul, smul_mul_assoc]
    let w : Fin d → k := fun i => ψ (Pi.single i 1)
    have form : ∀ x : M, ψ x = ∑ i, eps (x i) * w i := by
      intro x
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => inv _ _
    have hw : w = 0 := by
      funext i
      obtain ⟨x, hx, hxv⟩ := h (Pi.single i 1)
      have := hψ x hx
      rw [form] at this
      simpa [hxv, Pi.single_apply] using this
    exact hne (Subtype.ext (LinearMap.ext fun x => by simp [form, hw]))
  let S' : Submodule O M := S.restrictScalars O
  have hS : S' = ⊤ := by
    by_contra hne
    have hle : ¬ (⊤ : Submodule O M) ≤ S' ⊔ maximalIdeal O • ⊤ := fun hle =>
      hne <| top_le_iff.1 <| Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
        (maximalIdeal_le_jacobson ⊥) hle
    let Q := S' ⊔ maximalIdeal O • (⊤ : Submodule O M)
    let q : M →ₗ[O] M ⧸ Q := Q.mkQ
    have tors : Module.IsTorsionBySet O (M ⧸ Q) (maximalIdeal O : Set O) := by
      intro y a
      obtain ⟨x, rfl⟩ := Q.mkQ_surjective y
      rw [← map_smul]
      exact (Submodule.Quotient.mk_eq_zero Q).2 (Submodule.mem_sup_right (Submodule.smul_mem_smul a.2 trivial))
    let _ : Module (ResidueField O) (M ⧸ Q) := tors.module
    have : IsScalarTower O (ResidueField O) (M ⧸ Q) := tors.isScalarTower
    obtain ⟨x, hx⟩ : ∃ x, q x ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hle fun x _ => (Submodule.Quotient.mk_eq_zero Q).1 (hh x)
    obtain ⟨f, hf⟩ : ∃ f : Module.Dual (ResidueField O) (M ⧸ Q), f (q x) ≠ 0 := by
      by_contra hh
      push Not at hh
      exact hx ((Module.forall_dual_apply_eq_zero_iff _ _).1 hh)
    refine hf (LinearMap.congr_fun (key ((f.restrictScalars O).comp q) fun y hy => ?_) x)
    show f (q y) = 0
    rw [show q y = 0 from (Submodule.Quotient.mk_eq_zero Q).2 (Submodule.mem_sup_left (show y ∈ S' from hy))]
    exact map_zero f
  exact eq_top_iff.2 fun x _ => (show x ∈ S' from hS ▸ Submodule.mem_top)

theorem free_range (e : (Fin d → MonoidAlgebra O Δ) →ₗ[MonoidAlgebra O Δ] (Fin d → MonoidAlgebra O Δ))
    (he : e ∘ₗ e = e) : ∃ (r : ℕ) (f : (Fin r → MonoidAlgebra O Δ) →ₗ[MonoidAlgebra O Δ] (Fin d → MonoidAlgebra O Δ)),
      Function.Injective f ∧ LinearMap.range f = LinearMap.range e := by
  let M := Fin d → MonoidAlgebra O Δ
  let k := ResidueField O
  have hee : ∀ x, e (e x) = e x := fun x => LinearMap.congr_fun he x
  let π : M →ₗ[O] (Fin d → k) :=
    LinearMap.pi fun i => (eps : MonoidAlgebra O Δ →ₐ[O] k).toLinearMap.comp (LinearMap.proj i)
  have hπ : ∀ (a : MonoidAlgebra O Δ) (x : M), π (a • x) = eps a • π x := fun a x => funext fun i =>
    map_mul eps a (x i)
  have hsurj : Function.Surjective π := fun v => by
    choose c hc using fun i => Ideal.Quotient.mk_surjective (v i)
    exact ⟨fun i => algebraMap O _ (c i), funext fun i => (AlgHom.commutes (eps : MonoidAlgebra O Δ →ₐ[O] k) (c i)).trans (hc i)⟩
  let W : Submodule k (Fin d → k) :=
    { carrier := π '' LinearMap.range e
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, add_mem hx hy, map_add π x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero π⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨algebraMap O (MonoidAlgebra O Δ) c • x, Submodule.smul_mem _ _ hx, by rw [hπ, AlgHom.commutes]; rfl⟩ }
  let W₂ : Submodule k (Fin d → k) :=
    { carrier := π '' LinearMap.ker e
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, add_mem hx hy, map_add π x y⟩
      zero_mem' := ⟨0, zero_mem _, map_zero π⟩
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact ⟨algebraMap O (MonoidAlgebra O Δ) c • x, Submodule.smul_mem _ _ hx, by rw [hπ, AlgHom.commutes]; rfl⟩ }
  let b := Module.finBasis k W
  let b₂ := Module.finBasis k W₂
  choose u hu hub using fun i => (b i).2
  choose v hv hvb using fun i => (b₂ i).2
  let Φ : (Fin (Module.finrank k W) ⊕ Fin (Module.finrank k W₂) → MonoidAlgebra O Δ) →ₗ[MonoidAlgebra O Δ] M :=
    Fintype.linearCombination (MonoidAlgebra O Δ) (Sum.elim u v)
  have Φs : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    refine top_of_red hp hΔ _ fun z => ?_
    let L : Submodule k (Fin d → k) :=
      Submodule.span k (Set.range fun j => π (Sum.elim u v j))
    have hL : z ∈ L := by
      have hW : W ≤ L := by
        intro w hw
        have : w ∈ Submodule.span k (Set.range fun i => (b i : Fin d → k)) := by
          rw [show (Set.range fun i => (b i : Fin d → k)) = W.subtype '' Set.range b from Set.range_comp _ _,
            Submodule.span_image, b.span_eq]
          simpa using hw
        refine Submodule.span_mono ?_ this
        rintro _ ⟨i, rfl⟩
        exact ⟨Sum.inl i, hub i⟩
      have hW₂ : W₂ ≤ L := by
        intro w hw
        have : w ∈ Submodule.span k (Set.range fun i => (b₂ i : Fin d → k)) := by
          rw [show (Set.range fun i => (b₂ i : Fin d → k)) = W₂.subtype '' Set.range b₂ from Set.range_comp _ _,
            Submodule.span_image, b₂.span_eq]
          simpa using hw
        refine Submodule.span_mono ?_ this
        rintro _ ⟨i, rfl⟩
        exact ⟨Sum.inr i, hvb i⟩
      obtain ⟨x, rfl⟩ := hsurj z
      rw [← add_sub_cancel (e x) x, map_add]
      exact add_mem (hW ⟨e x, ⟨x, rfl⟩, rfl⟩) (hW₂ ⟨x - e x, by simp [hee], rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hL
    choose c' hc' using fun j => Ideal.Quotient.mk_surjective (c j)
    refine ⟨Φ fun j => algebraMap O _ (c' j), LinearMap.mem_range_self _ _, fun i => congrFun (show π (Φ fun j => algebraMap O _ (c' j)) = z from ?_) i⟩
    rw [← hc]
    simp only [Φ, Fintype.linearCombination_apply, map_sum, hπ, AlgHom.commutes]
    exact Finset.sum_congr rfl fun j _ => by rw [← hc' j]; rfl
  have card : Module.finrank k W + Module.finrank k W₂ ≤ d := by
    have hd : Disjoint W W₂ := by
      rw [Submodule.disjoint_def]
      intro w hw hw2
      obtain ⟨x, hx, rfl⟩ := hw
      obtain ⟨y, hy, hxy⟩ := hw2
      obtain ⟨x', rfl⟩ := hx
      have red : ∀ z : M, π z = 0 → π (e z) = 0 := by
        intro z hz
        conv_lhs => rw [pi_eq_sum_univ' z]
        simp only [map_sum, map_smul, hπ]
        exact Finset.sum_eq_zero fun i _ => by rw [show eps (z i) = 0 from congrFun hz i, zero_smul]
      have := red (e x' - y) (by rw [map_sub, hxy, sub_self])
      rwa [map_sub e, LinearMap.mem_ker.1 hy, hee, sub_zero] at this
    have := Submodule.finrank_add_finrank_le_of_disjoint hd
    simpa using this
  have Φi : Function.Injective Φ := by
    let j : Fin (Module.finrank k W) ⊕ Fin (Module.finrank k W₂) → Fin d :=
      fun i => Fin.castLE card (finSumFinEquiv i)
    have hj : Function.Surjective (LinearMap.funLeft O (MonoidAlgebra O Δ) j) :=
      LinearMap.funLeft_surjective_of_injective _ _ j ((Fin.castLE_injective card).comp finSumFinEquiv.injective)
    have inj := OrzechProperty.injective_of_surjective_endomorphism ((Φ.restrictScalars O).comp (LinearMap.funLeft O (MonoidAlgebra O Δ) j))
      (Φs.comp hj)
    intro x y hxy
    obtain ⟨x, rfl⟩ := hj x
    obtain ⟨y, rfl⟩ := hj y
    exact congrArg _ (inj hxy)
  let ι : (Fin (Module.finrank k W) → MonoidAlgebra O Δ) →ₗ[MonoidAlgebra O Δ]
      (Fin (Module.finrank k W) ⊕ Fin (Module.finrank k W₂) → MonoidAlgebra O Δ) :=
    { toFun := fun a => Sum.elim a 0
      map_add' := fun a a' => by ext (i | i) <;> simp
      map_smul' := fun c a => by ext (i | i) <;> simp }
  refine ⟨_, Φ.comp ι, Φi.comp fun a a' hh => funext fun i => congrFun hh (Sum.inl i), le_antisymm ?_ ?_⟩
  · rintro _ ⟨a, rfl⟩
    simp only [LinearMap.comp_apply, Φ, ι, Fintype.linearCombination_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (hu i)
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := Φs (e x)
    refine ⟨fun i => a (Sum.inl i), ?_⟩
    have := congrArg e ha
    simp only [Φ, Fintype.linearCombination_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add,
      map_sum, map_smul, fun i => LinearMap.mem_ker.1 (hv i), smul_zero, Finset.sum_const_zero, add_zero, hee] at this
    simp only [LinearMap.comp_apply, Φ, ι, Fintype.linearCombination_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by
      obtain ⟨y, hy⟩ := hu i
      rw [← hy, hee]

end
end ArtinGaloisProofs.EigenspaceRankAlgebra
