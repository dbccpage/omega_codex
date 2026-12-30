import Mathlib
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
def FixesVector (π : Representation ℂ G V) (H : Subgroup G) (v : V) : Prop := ∀ h ∈ H, π h v = v
def CosetSum₄ (π : Representation ℂ G V) (K H : Subgroup G) (v : V) : V :=
  ∑ᶠ q : K ⧸ H.subgroupOf K, π ((Quotient.out q : K) : G) v
variable {π : Representation ℂ G V} {K H L : Subgroup G} {v : V}

theorem rep (hv : FixesVector π H v) (k : K) :
    π ((Quotient.out (QuotientGroup.mk k : K ⧸ H.subgroupOf K) : K) : G) v = π k v := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) k
  rw [hh, Subgroup.coe_mul, map_mul, Module.End.mul_apply, hv _ (Subgroup.mem_subgroupOf.1 h.2)]

theorem map_cosetSum₃ (hf : Finite (K ⧸ H.subgroupOf K)) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) : f (CosetSum₄ π K H v) = ∑ᶠ q : K ⧸ H.subgroupOf K, f (π ((Quotient.out q : K) : G) v) :=
  f.toAddMonoidHom.map_finsum (Set.toFinite _)

def avL (π : Representation ℂ G V) (K H : Subgroup G) (hf : Finite (K ⧸ H.subgroupOf K)) : Module.End ℂ V :=
  haveI := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  ∑ q : K ⧸ H.subgroupOf K, π ((Quotient.out q : K) : G)

theorem cosetSumLinear_apply (hf : Finite (K ⧸ H.subgroupOf K)) (w : V) : avL π K H hf w = CosetSum₄ π K H w := by
  haveI := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  rw [avL, LinearMap.sum_apply, CosetSum₄, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

theorem cosetSum_invariant (hf : Finite (K ⧸ H.subgroupOf K)) (hv : FixesVector π H v) {k : G} (hk : k ∈ K) :
    π k (CosetSum₄ π K H v) = CosetSum₄ π K H v := by
  rw [map_cosetSum₃ hf]
  refine finsum_eq_of_bijective _ (MulAction.bijective (⟨k, hk⟩ : K)) fun q => ?_
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [MulAction.Quotient.smul_mk, rep hv, smul_eq_mul, Subgroup.coe_mul, map_mul, Module.End.mul_apply]

theorem cosetSum_apply_of_comm (hf : Finite (K ⧸ H.subgroupOf K)) (hc : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a)
    (hv : FixesVector π H v) {k : G} (hk : k ∈ K) : CosetSum₄ π K H (π k v) = CosetSum₄ π K H v := by
  conv_rhs => rw [← cosetSum_invariant hf hv hk, map_cosetSum₃ hf]
  refine finsum_congr fun q => ?_
  rw [← Module.End.mul_apply, ← map_mul, hc _ (Quotient.out q).2 _ hk, map_mul, Module.End.mul_apply]

theorem map_cosetSum_of_invariant {W : Type*} [AddCommGroup W] [Module ℂ W] (hf : Finite (K ⧸ H.subgroupOf K))
    (f : V →ₗ[ℂ] W) (h : ∀ k ∈ K, f (π k v) = f v) :
    f (CosetSum₄ π K H v) = ((H.subgroupOf K).index : ℂ) • f v := by
  rw [map_cosetSum₃ hf, finsum_congr fun q => h _ (Quotient.out q).2]
  haveI := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card,
    Nat.cast_smul_eq_nsmul]

theorem cosetSum_of_fixed (hf : Finite (K ⧸ H.subgroupOf K)) (hv : FixesVector π K v) :
    CosetSum₄ π K H v = ((H.subgroupOf K).index : ℂ) • v :=
  map_cosetSum_of_invariant hf LinearMap.id fun k hk => hv k hk

theorem cosetSum_trans (h1 : Finite (K ⧸ H.subgroupOf K)) (h2 : Finite (H ⧸ L.subgroupOf H)) (hHK : H ≤ K) (hLH : L ≤ H)
    (hv : FixesVector π L v) : CosetSum₄ π K H (CosetSum₄ π H L v) = CosetSum₄ π K L v := by
  let φ : (K ⧸ H.subgroupOf K) × (H ⧸ L.subgroupOf H) → K ⧸ L.subgroupOf K :=
    fun p => QuotientGroup.mk ((Quotient.out p.1 : K) * ⟨(Quotient.out p.2 : H), hHK (Quotient.out p.2).2⟩)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev] at h
      have ea : a = a' := by
        rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' a', QuotientGroup.eq, Subgroup.mem_subgroupOf]
        have := H.mul_mem (H.mul_mem (Quotient.out b).2 (hLH h)) (H.inv_mem (Quotient.out b').2)
        simpa [mul_assoc] using this
      subst ea
      refine Prod.ext rfl ?_
      simp only
      rw [← QuotientGroup.out_eq' b, ← QuotientGroup.out_eq' b', QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa [mul_assoc] using h
    · intro q
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) (Quotient.out q)
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul (L.subgroupOf H) (⟨(h : K), Subgroup.mem_subgroupOf.1 h.2⟩⁻¹ : H)
      refine ⟨(QuotientGroup.mk (Quotient.out q), QuotientGroup.mk (⟨(h : K), Subgroup.mem_subgroupOf.1 h.2⟩⁻¹ : H)), ?_⟩
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      simp only [φ, hl, hh]
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa [mul_assoc] using L.inv_mem (Subgroup.mem_subgroupOf.1 l.2)
  haveI : Finite (K ⧸ L.subgroupOf K) := Finite.of_surjective φ hφ.2
  haveI := Fintype.ofFinite (K ⧸ H.subgroupOf K)
  haveI := Fintype.ofFinite (H ⧸ L.subgroupOf H)
  haveI := Fintype.ofFinite (K ⧸ L.subgroupOf K)
  simp only [CosetSum₄, finsum_eq_sum_of_fintype, map_sum]
  rw [← hφ.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [φ, rep hv, Subgroup.coe_mul, map_mul, Module.End.mul_apply]

theorem cosetSum_conj₂ (g : G) (hf : Finite (K ⧸ H.subgroupOf K)) (hv : FixesVector π H v) :
    π g (CosetSum₄ π K H v) = CosetSum₄ π (K.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom) (π g v) := by
  have hv' : FixesVector π (H.map (MulAut.conj g).toMonoidHom) (π g v) := by
    rintro _ ⟨h, hh, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply, hv h hh]
  rw [map_cosetSum₃ hf]
  refine finsum_eq_of_bijective
    (fun q : K ⧸ H.subgroupOf K => QuotientGroup.mk (⟨g * (Quotient.out q : K) * g⁻¹,
      Subgroup.mem_map.2 ⟨_, (Quotient.out q).2, by simp⟩⟩ : K.map (MulAut.conj g).toMonoidHom)) ?_ fun q => ?_
  · constructor
    · intro a b h
      have h := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
      obtain ⟨k, hk, e⟩ := Subgroup.mem_map.1 h
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      suffices k = ((Quotient.out a : K) : G)⁻¹ * (Quotient.out b : K) by simpa [← this] using hk
      apply (MulAut.conj g).injective
      simp only [MulEquiv.coe_toMonoidHom] at e
      replace e : MulAut.conj g k = (g * ((Quotient.out a : K) : G) * g⁻¹)⁻¹ * (g * ((Quotient.out b : K) : G) * g⁻¹) := e
      rw [e, MulAut.conj_apply]; group
    · intro q
      obtain ⟨k, hk, e⟩ := Subgroup.mem_map.1 (Quotient.out q).2
      refine ⟨QuotientGroup.mk ⟨k, hk⟩, ?_⟩
      conv_rhs => rw [← QuotientGroup.out_eq' q]
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf K) ⟨k, hk⟩
      refine Subgroup.mem_map.2 ⟨(h : K)⁻¹, H.inv_mem (Subgroup.mem_subgroupOf.1 h.2), ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at e
      show g * ((h : K) : G)⁻¹ * g⁻¹ =
        (g * ((Quotient.out (QuotientGroup.mk (⟨k, hk⟩ : K) : K ⧸ H.subgroupOf K) : K) : G) * g⁻¹)⁻¹ * _
      rw [hh, Subgroup.coe_mul, ← e]; group
  · rw [rep hv', ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

theorem fin_open [TopologicalSpace G] [IsTopologicalGroup G] {C U J : Subgroup G} (hC : IsCompact (C : Set G))
    (hU : IsOpen (U : Set G)) (hJ : J ≤ C) (hH : J ⊓ U ≤ H) : Finite (J ⧸ H.subgroupOf J) := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC
  haveI := Subgroup.quotient_finite_of_isOpen (U.subgroupOf C) (hU.preimage continuous_subtype_val)
  haveI : Finite (J ⧸ (J ⊓ U).subgroupOf J) := by
    refine Finite.of_injective (fun q => (QuotientGroup.mk ⟨_, hJ (Quotient.out q).2⟩ : C ⧸ U.subgroupOf C)) fun a b h => ?_
    have h := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact ⟨(_ : J).2, by simpa using h⟩
  refine Finite.of_surjective
    (fun q : J ⧸ (J ⊓ U).subgroupOf J => (QuotientGroup.mk (Quotient.out q) : J ⧸ H.subgroupOf J)) fun q => ?_
  refine ⟨QuotientGroup.mk (Quotient.out q), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((J ⊓ U).subgroupOf J) (Quotient.out q)
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  simp only [hh]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simpa [mul_assoc] using H.inv_mem (hH h.2)

theorem eig {J U : Subgroup G} (hf : Finite (J ⧸ U.subgroupOf J)) (ψ : G → ℂ)
    (hm : ∀ g ∈ J, ∀ h ∈ J, ψ (g * h) = ψ g * ψ h) (hn : ∀ g ∈ J, ψ g ≠ 0) {a : V}
    (hU : ∀ h ∈ J, h ∈ U → π h a = ψ h • a) {W : Type*} [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (hfa : ∀ g ∈ J, f (π g a) = ψ g • f a) : ∃ w, (∀ g ∈ J, π g w = ψ g • w) ∧ f w = f a := by
  haveI := Fintype.ofFinite (J ⧸ U.subgroupOf J)
  let t : J → V := fun k => (ψ k)⁻¹ • π k a
  have ht : ∀ k : J, t (Quotient.out (QuotientGroup.mk k : J ⧸ U.subgroupOf J)) = t k := fun k => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf J) k
    simp only [t, hh, Subgroup.coe_mul, map_mul, Module.End.mul_apply,
      hU _ (h : J).2 (Subgroup.mem_subgroupOf.1 h.2), map_smul, hm _ k.2 _ (h : J).2, smul_smul]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (hn _ (h : J).2), mul_one]
  have hN : (Fintype.card (J ⧸ U.subgroupOf J) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨(Fintype.card (J ⧸ U.subgroupOf J) : ℂ)⁻¹ • ∑ q : J ⧸ U.subgroupOf J, t (Quotient.out q), fun g hg => ?_, ?_⟩
  · rw [map_smul, smul_comm (ψ g), map_sum, Finset.smul_sum (r := ψ g)]
    congr 1
    refine Fintype.sum_bijective _ (MulAction.bijective (⟨g, hg⟩ : J)) _ _ fun q => ?_
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_mk, ht]
    simp only [t, smul_eq_mul, Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_smul,
      hm _ hg _ (Quotient.out q).2, smul_smul]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (hn g hg), one_mul]
  · simp only [map_smul, map_sum, t, hfa _ (Subtype.coe_prop _), smul_smul, inv_mul_cancel₀ (hn _ (Subtype.coe_prop _)),
      one_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN, one_smul]

end ArtinGaloisProofs.f41
