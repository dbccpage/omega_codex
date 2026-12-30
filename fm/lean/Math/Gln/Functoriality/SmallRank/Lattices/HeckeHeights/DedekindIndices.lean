import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.LatticeHeightDescent

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set Module

variable {O : Type} [CommRing O] [IsDedekindDomain O] {V : Type} [AddCommGroup V] [Module O V]

lemma fg_of_le_of_fg {A B : Submodule O V} (hB : B.FG) (h : A ≤ B) : A.FG := hB.of_le h

lemma alg_finrank_mono_of_fg {A B : Submodule O V} (hB : B.FG) (h : A ≤ B) : finrank O A ≤ finrank O B := by
  have : Module.Finite O B := Module.Finite.iff_fg.mpr hB
  exact Submodule.finrank_mono h

lemma alg_finrank_modular {A B : Submodule O V} (hA : A.FG) (hB : B.FG) :
    finrank O ↥(A ⊔ B) + finrank O ↥(A ⊓ B) = finrank O A + finrank O B := by
  have : Module.Finite O A := Module.Finite.iff_fg.mpr hA
  have : Module.Finite O B := Module.Finite.iff_fg.mpr hB
  have : Module.Finite O ↥(A ⊔ B) := Module.Finite.iff_fg.mpr (hA.sup hB)
  have : Module.Finite O ↥(A ⊓ B) := Module.Finite.iff_fg.mpr (hA.of_le inf_le_left)
  have h := Submodule.rank_sup_add_rank_inf_eq A B
  rw [← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank, ← finrank_eq_rank] at h
  exact_mod_cast h

lemma exists_le_finrank_eq {M : Submodule O V} (hM : M.FG) (k : ℕ) (hk : k ≤ finrank O M) :
    ∃ E ≤ M, finrank O E = k := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hk
  have h2 : LinearIndependent O (M.subtype ∘ f) := hf.map' _ M.ker_subtype
  refine ⟨Submodule.span O (range (M.subtype ∘ f)), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (f i).2
  · rw [finrank_span_eq_card h2, Fintype.card_fin]

variable [Module.IsTorsionFree O V]

lemma eq_bot_of_fg_of_finrank_eq_zero {A : Submodule O V} (hA : A.FG) (h : finrank O A = 0) : A = ⊥ := by
  have : Module.Finite O A := Module.Finite.iff_fg.mpr hA
  exact Submodule.finrank_eq_zero.mp h

lemma rk_le_of_smul {M N : Submodule O V} {a : O} (ha : a ≠ 0) (h : ∀ x ∈ M, a • x ∈ N)
    (hN : N.FG) : M.FG ∧ finrank O M ≤ finrank O N := by
  have : Module.Finite O N := Module.Finite.iff_fg.mpr hN
  let f : M →ₗ[O] N := (a • (LinearMap.id : V →ₗ[O] V)).restrict h
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (smul_right_injective V ha (congrArg Subtype.val hxy))
  exact ⟨Module.Finite.iff_fg.mp (Module.Finite.of_injective f hf),
    LinearMap.finrank_le_finrank_of_injective hf⟩

lemma finrank_ideal_smul_of_fg {p : Ideal O} (hp : p ≠ ⊥) {M : Submodule O V} (hM : M.FG) :
    finrank O ↥(p • M) = finrank O M := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  exact le_antisymm (alg_finrank_mono_of_fg hM Submodule.smul_le_right)
    (rk_le_of_smul ha0 (fun x hx => Submodule.smul_mem_smul ha hx)
      (hM.of_le Submodule.smul_le_right)).2

lemma alg_split {Λ Λ₁ : Submodule O V} (hΛ : Λ.FG) (h1 : Λ₁ ≤ Λ)
    (hs : ∀ M, Λ₁ ≤ M → M ≤ Λ → finrank O M = finrank O Λ₁ → M ≤ Λ₁) :
    ∃ Λ₂ : Submodule O V, Λ₁ ⊓ Λ₂ = ⊥ ∧ Λ₁ ⊔ Λ₂ = Λ := by
  have : Module.Finite O Λ := Module.Finite.iff_fg.mpr hΛ
  let N : Submodule O Λ := Λ₁.comap Λ.subtype
  have hsat : ∀ (a : O) (x : V), a ≠ 0 → x ∈ Λ → a • x ∈ Λ₁ → x ∈ Λ₁ := by
    intro a x ha hx hax
    have hle : Λ₁ ⊔ O ∙ x ≤ Λ := sup_le h1 ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    refine hs _ le_sup_left hle (le_antisymm (rk_le_of_smul ha ?_ (hΛ.of_le h1)).2
      (alg_finrank_mono_of_fg (hΛ.of_le hle) le_sup_left))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    intro y hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [smul_add, smul_comm]
    exact add_mem (Λ₁.smul_mem _ hu) (Λ₁.smul_mem _ hax)
  have : Module.IsTorsionFree O (Λ ⧸ N) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun a x hax => ?_
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hax
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hsat a y ha y.2 hax
  have : Module.FinitePresentation O (Λ ⧸ N) := Module.finitePresentation_of_finite _ _
  have : Module.Projective O (Λ ⧸ N) := Module.Flat.projective_of_finitePresentation
  obtain ⟨g, hg⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  have hg' : ∀ y, N.mkQ (g y) = y := fun y => LinearMap.congr_fun hg y
  refine ⟨(LinearMap.range g).map Λ.subtype, ?_, le_antisymm (sup_le h1 ?_) ?_⟩
  · rw [eq_bot_iff]
    rintro _ ⟨hx, _, ⟨y, rfl⟩, rfl⟩
    have : y = 0 := by
      rw [← hg' y, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hx
    simp [this]
  · exact Submodule.map_subtype_le _ _
  · intro x hx
    have h2 : (⟨x, hx⟩ : Λ) - g (N.mkQ ⟨x, hx⟩) ∈ N := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hg', sub_self]
    exact Submodule.mem_sup.mpr ⟨_, h2, _, ⟨_, ⟨N.mkQ ⟨x, hx⟩, rfl⟩, rfl⟩, by simp⟩

def idealInverseSubmodule (p : Ideal O) (M : Submodule O V) : Submodule O V where
  carrier := {x | ∀ y ∈ p, y • x ∈ M}
  add_mem' := fun h1 h2 y hy => by rw [smul_add]; exact add_mem (h1 y hy) (h2 y hy)
  zero_mem' := fun y _ => by simp
  smul_mem' := fun c x h y hy => by rw [smul_comm]; exact M.smul_mem c (h y hy)

lemma fg_idealInv_submodule {p : Ideal O} (hp : p ≠ ⊥) {M : Submodule O V} (hM : M.FG) : (idealInverseSubmodule p M).FG := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  exact (rk_le_of_smul (M := idealInverseSubmodule p M) ha0 (fun x hx => hx a ha) hM).1

omit [Module.IsTorsionFree O V] in
lemma smul_idealInv_submodule (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Module K V]
    [IsScalarTower O K V] {p : Ideal O} (hp : p ≠ ⊥) (M : Submodule O V) : p • idealInverseSubmodule p M = M := by
  refine le_antisymm (Submodule.smul_le.mpr fun y hy x hx => hx y hy) fun x hx => ?_
  have h1 : (p : FractionalIdeal (nonZeroDivisors O) K) * (p : FractionalIdeal _ K)⁻¹ = 1 :=
    FractionalIdeal.coe_ideal_mul_inv p hp
  have h2 : (1 : K) ∈ (p : FractionalIdeal (nonZeroDivisors O) K) * (p : FractionalIdeal _ K)⁻¹ := by
    rw [h1]; exact FractionalIdeal.one_mem_one _
  have h3 : ∀ r ∈ (p : FractionalIdeal (nonZeroDivisors O) K) * (p : FractionalIdeal _ K)⁻¹,
      r • x ∈ p • idealInverseSubmodule p M := by
    intro r hr
    refine FractionalIdeal.mul_induction_on hr (fun i hi j hj => ?_)
      (fun a b ha hb => by rw [add_smul]; exact add_mem ha hb)
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hi
    rw [mul_smul, algebraMap_smul]
    refine Submodule.smul_mem_smul ha fun y hy => ?_
    have h4 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem _ hy) hj
    rw [h1] at h4
    obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).mp h4
    rw [← algebraMap_smul K y, ← mul_smul, ← hz, algebraMap_smul]
    exact M.smul_mem z hx
  simpa using h3 1 h2

lemma alg_ext (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Module K V]
    [IsScalarTower O K V] {p : Ideal O} (hp : p ≠ ⊥) {Λ Λ₁ : Submodule O V} (hΛ : Λ.FG)
    (h1 : Λ₁ ≤ Λ) (hs : ∀ M, Λ₁ ≤ M → M ≤ Λ → finrank O M = finrank O Λ₁ → M ≤ Λ₁) :
    ∃ Λ' : Submodule O V, Λ'.FG ∧ Λ ≤ Λ' ∧ Λ = Λ₁ ⊔ p • Λ' ∧ Λ₁ ⊓ p • Λ' ≤ p • Λ₁ := by
  obtain ⟨Λ₂, h2, h3⟩ := alg_split hΛ h1 hs
  have e : p • (Λ₁ ⊔ idealInverseSubmodule p Λ₂) = p • Λ₁ ⊔ Λ₂ := by rw [Submodule.smul_sup, smul_idealInv_submodule K hp]
  refine ⟨Λ₁ ⊔ idealInverseSubmodule p Λ₂, (hΛ.of_le h1).sup (fg_idealInv_submodule hp (hΛ.of_le (h3 ▸ le_sup_right))), ?_, ?_, ?_⟩
  · rw [← h3]; exact sup_le_sup_left (fun x hx y _ => Λ₂.smul_mem y hx) _
  · rw [e, ← sup_assoc, sup_eq_left.mpr (Submodule.smul_le_right : p • Λ₁ ≤ Λ₁), h3]
  · rw [e, inf_comm, sup_inf_assoc_of_le _ Submodule.smul_le_right, inf_comm Λ₂, h2, sup_bot_eq]

variable [Module.Free ℤ O] [Module.Finite ℤ O]

lemma alg_q1 {p : Ideal O} (hm : p.IsMaximal) (hp : p ≠ ⊥) : 1 < Ideal.absNorm p := by
  have h1 : Ideal.absNorm p ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h2 : Ideal.absNorm p ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hm.ne_top
  omega

lemma relIndex_smul_eq_absNorm_pow {p : Ideal O} (hm : p.IsMaximal) {M : Submodule O V} (hM : M.FG) :
    ri (p • M) M = Ideal.absNorm p ^ finrank O M := by
  have : Module.Finite O M := Module.Finite.iff_fg.mpr hM
  have e1 : (p • M).toAddSubgroup.addSubgroupOf M.toAddSubgroup =
      (p • (⊤ : Submodule O M)).toAddSubgroup := by
    ext x; exact (Submodule.mem_smul_top_iff p M x).symm
  let e2 : (O ⧸ p) ≃ₗ[O] p.ResidueField := LinearEquiv.ofBijective
    (IsScalarTower.toAlgHom O (O ⧸ p) p.ResidueField).toLinearMap
    p.bijective_algebraMap_quotient_residueField
  let e3 : (M ⧸ (p • (⊤ : Submodule O M))) ≃ₗ[O] p.Fiber M :=
    (TensorProduct.quotTensorEquivQuotSMul M p).symm ≪≫ₗ TensorProduct.congr e2 (.refl _ _)
  have h1 : ri (p • M) M = Nat.card (M ⧸ (p • (⊤ : Submodule O M))) := by
    unfold ri AddSubgroup.relIndex; rw [e1]; rfl
  rw [h1, Nat.card_congr e3.toEquiv, Module.natCard_eq_pow_finrank (K := p.ResidueField),
    Ideal.finrank_fiber_eq_finrank, ← Nat.card_congr e2.toEquiv]
  rfl

lemma alg_gap {p : Ideal O} (hm : p.IsMaximal) (hp : p ≠ ⊥) {A B : Submodule O V} (hB : B.FG)
    (h1 : p • B ≤ A) (h2 : A < B) : Ideal.absNorm p ≤ ri A B := by
  obtain ⟨x, hxB, hxA⟩ := SetLike.exists_of_lt h2
  have h0 : ri A B ≠ 0 := by
    intro h
    have := submoduleRelIndex_mul_relIndex h1 h2.le
    rw [h, mul_zero, relIndex_smul_eq_absNorm_pow hm hB] at this
    exact (pow_pos (by have := alg_q1 hm hp; omega) _).ne this
  let f : O →ₗ[O] V := LinearMap.toSpanSingleton O V x
  have e : A.comap f = p := (hm.eq_of_le (by
    intro h
    have : (1 : O) ∈ A.comap f := by rw [h]; trivial
    exact hxA (by simpa [f] using this))
    (fun y hy => h1 (Submodule.smul_mem_smul hy hxB))).symm
  have h3 : Ideal.absNorm p = (A.toAddSubgroup.comap f.toAddMonoidHom).relIndex ⊤ := by
    rw [AddSubgroup.relIndex_top_right, ← e]; rfl
  rw [h3, AddSubgroup.relIndex_comap]
  refine AddSubgroup.relIndex_le_of_le_right ?_ h0
  rintro _ ⟨y, _, rfl⟩
  exact B.smul_mem y hxB

end CellEstimates.ExpPolynomialsAndLatticeHeights
