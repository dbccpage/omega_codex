import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.OrdinaryLine.Lemmas
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace ArtinAllFieldsLemmas.JO3_d11_LineSpan
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {J : Subgroup G}

def op (π : Representation ℂ G V) (J : Subgroup G) (g : G) : Module.End ℂ V :=
  π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) J g)

theorem op_zero {g : G} (hi : ¬ (MulAction.orbit J (g : G ⧸ J)).Finite) : op π J g = 0 := by
  rw [op, ArithmeticGroupCohomology.dbl, finsum_mem_eq_zero_of_infinite, map_zero]
  intro hf
  apply hi
  refine hf.subset fun c hc => ⟨hc, ?_⟩
  simp [Function.mem_support]

theorem op_sum {g : G} (hf : (MulAction.orbit J (g : G ⧸ J)).Finite) (m : V) :
    op π J g m = ∑ c ∈ hf.toFinset, π c.out m := by
  rw [op, ArithmeticGroupCohomology.dbl, finsum_mem_eq_finite_toFinset_sum _ hf, map_sum, LinearMap.sum_apply]
  simp [Representation.asAlgebraHom_single]

variable {y : V}

theorem rep_eq (hy : ∀ j ∈ J, π j y = y) (g : G) : π (g : G ⧸ J).out y = π g y := by
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul J g
  rw [hj, map_mul, Module.End.mul_apply, hy j.1 j.2]

theorem rep_smul (hy : ∀ j ∈ J, π j y = y) (g : G) (c : G ⧸ J) : π (g • c).out y = π g (π c.out y) := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rw [MulAction.Quotient.smul_mk, rep_eq hy, smul_eq_mul, map_mul, Module.End.mul_apply]

theorem sum_mem_of_inv (S : Submodule ℂ V) {ι : Type} (X : Finset ι) (φ : ι → G ⧸ J) (ψ : G ⧸ J → V)
    (hO : ∀ p ∈ X, ∀ hf : (MulAction.orbit J (φ p)).Finite, ∑ d ∈ hf.toFinset, ψ d ∈ S)
    (hA : ∀ j : J, ∃ a : ι → ι, Set.InjOn a X ∧ ∀ p ∈ X, a p ∈ X ∧ φ (a p) = j • φ p) :
    ∑ p ∈ X, ψ (φ p) ∈ S := by
  set n : G ⧸ J → ℕ := fun c => (X.filter fun p => φ p = c).card
  set Y := X.image φ
  have hle : ∀ (j : J) c, n c ≤ n (j • c) := fun j c => by
    obtain ⟨a, ai, ha⟩ := hA j
    refine Finset.card_le_card_of_injOn a (fun p hp => ?_) (ai.mono fun p hp => ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨(ha p hp.1).1, by rw [(ha p hp.1).2, hp.2]⟩
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
      exact hp.1
  have heq : ∀ (j : J) c, n (j • c) = n c := fun j c =>
    le_antisymm (by simpa using hle j⁻¹ (j • c)) (hle j c)
  have hst : ∀ c ∈ Y, ∀ d ∈ MulAction.orbit J c, d ∈ Y := by
    rintro c hc _ ⟨j, rfl⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨a, -, ha⟩ := hA j
    exact Finset.mem_image.2 ⟨a p, (ha p hp).1, (ha p hp).2⟩
  let O : G ⧸ J → Finset (G ⧸ J) := fun c => Y.filter fun d => d ∈ MulAction.orbit J c
  have e1 : ∑ p ∈ X, ψ (φ p) = ∑ c ∈ Y, (n c : ℂ) • ψ c := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem φ hp)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const,
      Nat.cast_smul_eq_nsmul]
  have e2 : ∑ c ∈ Y, ((n c : ℂ) / (O c).card) • ∑ d ∈ O c, ψ d = ∑ c ∈ Y, (n c : ℂ) • ψ c := by
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm' (t' := Y) (s' := O) (fun c d => ?_)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have : ∀ c ∈ O d, ((n c : ℂ) / (O c).card) • ψ d = ((n d : ℂ) / (O d).card) • ψ d := fun c hc => by
        obtain ⟨j, rfl⟩ := (Finset.mem_filter.1 hc).2
        have : O (j • d) = O d := Finset.filter_congr fun e _ => by rw [MulAction.orbit_smul]
        rw [this, heq]
      rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 1
      have : (O d).Nonempty := ⟨d, Finset.mem_filter.2 ⟨hd, MulAction.mem_orbit_self d⟩⟩
      field_simp [Nat.cast_ne_zero.2 this.card_pos.ne']
    · simp only [O, Finset.mem_filter]
      constructor
      · rintro ⟨hc, hd, h⟩
        exact ⟨⟨hc, MulAction.mem_orbit_symm.1 h⟩, hd⟩
      · rintro ⟨⟨hc, h⟩, hd⟩
        exact ⟨hc, hd, MulAction.mem_orbit_symm.1 h⟩
  rw [e1, ← e2]
  refine S.sum_mem fun c hc => S.smul_mem _ ?_
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
  have hf : (MulAction.orbit J (φ p)).Finite := Y.finite_toSet.subset (hst _ hc)
  have : O (φ p) = hf.toFinset := by
    ext d
    simp only [O, Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hst _ hc d h, h⟩⟩
  rw [this]
  exact hO p hp hf

variable {K : Subgroup G}

def orbitSpan₃ (π : Representation ℂ G V) (K : Subgroup G) (y : V) : Submodule ℂ V :=
  Submodule.span ℂ ((fun k => π k y) '' (K : Set G))

theorem op_mem (hy : ∀ j ∈ J, π j y = y) (hn : ∀ k ∈ K, ∀ j ∈ J, k * j * k⁻¹ ∈ J) (hJK : J ≤ K) (hy0 : y ≠ 0)
    (g k : G) (hk : k ∈ K) (s : G) (c : ℂ) (hc : c ≠ 0) (hs : op π J s y = c • y)
    (hd : ∀ a ∈ K, ∃ b ∈ K, ∃ t : G, ∃ j ∈ J, g * a * s = b * t * j ∧ ∃ e : ℂ, op π J t y = e • y) :
    op π J g (π k y) ∈ orbitSpan₃ π K y := by
  have hn' : ∀ k ∈ K, ∀ j ∈ J, k⁻¹ * j * k ∈ J := fun k hk j hj => by
    simpa using hn k⁻¹ (inv_mem hk) j hj
  by_cases hg : (MulAction.orbit J (g : G ⧸ J)).Finite
  swap
  · rw [op_zero hg]; simp
  have hsf : (MulAction.orbit J (s : G ⧸ J)).Finite := by
    by_contra h
    rw [op_zero h] at hs
    exact smul_ne_zero hc hy0 hs.symm
  let φ : (G ⧸ J) × (G ⧸ J) → G ⧸ J := fun p => (p.1.out * k) • p.2
  have key : c • op π J g (π k y) = ∑ p ∈ hg.toFinset ×ˢ hsf.toFinset, π (φ p).out y := by
    rw [← map_smul, ← map_smul, ← hs, op_sum hg, Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [op_sum hsf, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [rep_smul hy, map_mul, Module.End.mul_apply]
  have hmem : c • op π J g (π k y) ∈ orbitSpan₃ π K y := by
    rw [key]
    refine sum_mem_of_inv (J := J) _ _ φ (fun d => π d.out y) (fun p hp hf => ?_) (fun j => ?_)
    · simp only [Finset.mem_product, Set.Finite.mem_toFinset] at hp
      obtain ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩ := hp
      obtain ⟨j1, e1⟩ := QuotientGroup.mk_out_eq_mul J ((i1 : G) * g)
      have h1' : p.1.out = (i1 : G) * g * j1 := by
        rw [← e1, ← h1]; rfl
      obtain ⟨b, hb, t, j3, hj3, e3, e, he⟩ :=
        hd (j1 * k * i2) (mul_mem (mul_mem (hJK j1.2) hk) (hJK i2.2))
      have hφ : φ p = i1 • ((b * t : G) : G ⧸ J) := by
        show (p.1.out * k) • p.2 = _
        rw [h1', ← h2]
        show ((((i1 : G) * g * j1 * k) * ((i2 : G) * s) : G) : G ⧸ J) = (((i1 : G) * (b * t) : G) : G ⧸ J)
        rw [QuotientGroup.eq]
        have : (i1 : G) * g * j1 * k * ((i2 : G) * s) = i1 * (b * t) * j3 := by
          rw [mul_assoc (i1 : G) (b * t), ← e3]; group
        rw [this]
        simp [mul_assoc, hj3]
      have himg : MulAction.orbit J (φ p) = (fun x => b • x) '' MulAction.orbit J (t : G ⧸ J) := by
        rw [hφ, MulAction.orbit_smul]
        ext x
        constructor
        · rintro ⟨i, rfl⟩
          refine ⟨(⟨_, hn' b hb i i.2⟩ : J) • (t : G ⧸ J), ⟨_, rfl⟩, ?_⟩
          show ((b * (b⁻¹ * i * b * t) : G) : G ⧸ J) = (((i : G) * (b * t) : G) : G ⧸ J)
          congr 1; group
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
          refine ⟨⟨_, hn b hb i i.2⟩, ?_⟩
          show ((((b * i * b⁻¹) * (b * t)) : G) : G ⧸ J) = ((b * ((i : G) * t) : G) : G ⧸ J)
          congr 1; group
      have htf : (MulAction.orbit J (t : G ⧸ J)).Finite :=
        Set.Finite.of_finite_image (himg ▸ hf) (MulAction.injective b).injOn
      have : hf.toFinset = htf.toFinset.image fun x => b • x := by
        apply Finset.coe_injective; simp [himg]
      rw [this, Finset.sum_image (MulAction.injective b).injOn]
      simp only [rep_smul hy]
      rw [← map_sum, ← op_sum htf, he, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, hb, rfl⟩)
    · let m : G ⧸ J → G := fun h => k⁻¹ * ((j • h).out⁻¹ * j * h.out) * k
      have hm : ∀ h, m h ∈ J := fun h => hn' k hk _ <| by
        have : (((j • h).out : G) : G ⧸ J) = (((j : G) * h.out : G) : G ⧸ J) := by
          rw [QuotientGroup.out_eq']
          conv_lhs => rw [← QuotientGroup.out_eq' h]
          rfl
        simpa [mul_assoc] using QuotientGroup.eq.1 this
      refine ⟨fun p => (j • p.1, m p.1 • p.2), ?_, fun p hp => ⟨?_, ?_⟩⟩
      · rintro ⟨a, x⟩ _ ⟨a', x'⟩ _ h
        obtain ⟨e1, e2⟩ := Prod.mk.inj h
        obtain rfl := MulAction.injective j e1
        simpa using e2
      · simp only [Finset.mem_product, Set.Finite.mem_toFinset] at hp ⊢
        exact ⟨MulAction.mem_orbit_of_mem_orbit j hp.1,
          MulAction.mem_orbit_of_mem_orbit (⟨_, hm p.1⟩ : J) hp.2⟩
      · show ((j • p.1).out * k) • (m p.1 • p.2) = (j : G) • ((p.1.out * k) • p.2)
        rw [← mul_smul, ← mul_smul]
        congr 1
        simp only [m]; group
  simpa [smul_smul, hc] using Submodule.smul_mem (orbitSpan₃ π K y) c⁻¹ hmem

end ArtinAllFieldsLemmas.JO3_d11_LineSpan
