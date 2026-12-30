import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.CharacterTwistStatement
section

namespace LiftingRingComputation

open Representation

universe u

variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

theorem irr_iff (ρ : Representation C G V) : ρ.IsIrreducible ↔ (∃ v : V, v ≠ 0) ∧
    ∀ U : Submodule C V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun U hU => ?_⟩
    · by_contra hc
      push Not at hc
      refine (bot_ne_top (α := Subrepresentation ρ)) (Subrepresentation.ext ?_)
      ext v
      simp [hc v]
    · rcases eq_bot_or_eq_top (⟨U, fun g v hv => hU g v hv⟩ : Subrepresentation ρ) with h | h
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  · rintro ⟨⟨v, hv⟩, h⟩
    have : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h => hv (by
      have h1 : (⊥ : Submodule C V) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have : v ∈ (⊥ : Submodule C V) := by rw [h1]; trivial
      simpa using this)⟩
    refine ⟨fun U => ?_⟩
    rcases h U.toSubmodule (fun g v hv => U.apply_mem_toSubmodule g hv) with h | h
    · exact Or.inl (Subrepresentation.ext h)
    · exact Or.inr (Subrepresentation.ext h)

theorem eig_mem {ι X : Type*} (T : X → V →ₗ[C] V) (χ : ι → X → C)
    (hd : ∀ i j, i ≠ j → ∃ x, χ i x ≠ χ j x) (U : Submodule C V) (hU : ∀ x, ∀ v ∈ U, T x v ∈ U)
    (s : Finset ι) : ∀ b : ι → V, (∀ i x, T x (b i) = χ i x • b i) → ∑ i ∈ s, b i ∈ U →
      ∀ i ∈ s, b i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro b hb hs
    have key : ∀ i ∈ s, b i ∈ U := by
      intro i hi
      obtain ⟨x, hx⟩ := hd i j (fun h => hj (h ▸ hi))
      have h1 : ∑ k ∈ s, (χ k x - χ j x) • b k ∈ U := by
        have := U.sub_mem (hU x _ hs) (U.smul_mem (χ j x) hs)
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj] at this
        simpa [hb, sub_smul] using this
      have h2 := ih (fun k => (χ k x - χ j x) • b k)
        (fun k y => by rw [map_smul, hb, smul_comm]) h1 i hi
      exact (U.smul_mem_iff (sub_ne_zero.2 hx)).1 h2
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_insert hj] at hs
      exact (U.add_mem_iff_left (U.sum_mem key)).1 hs
    · exact key i hi

noncomputable def tr (ρ : Representation C G V) (H : Subgroup G) (v : V) (q : G ⧸ H) : V :=
  ρ q.out v

theorem app_ne {ρ : Representation C G V} {v : V} (hv : v ≠ 0) (g : G) : ρ g v ≠ 0 := fun h =>
  hv (by have := congrArg (ρ g⁻¹) h; simpa using this)

section Eig
variable {ρ : Representation C G V} {I H : Subgroup G} [hI : I.Normal] {v : V} {ψ : G → C}

theorem eig_tr (he : ∀ a ∈ I, ρ a v = ψ a • v) (w : G) (a : I) :
    ρ a (ρ w v) = ψ (w⁻¹ * a * w) • ρ w v := by
  have := he _ (hI.conj_mem' _ a.2 w)
  rw [← map_smul, ← this, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2; group

theorem eig_dist (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹)) (q q' : G ⧸ H) (h : q ≠ q') :
    ∃ a : I, ψ (q.out⁻¹ * a * q.out) ≠ ψ (q'.out⁻¹ * a * q'.out) := by
  obtain ⟨a, ha, hne⟩ := hd (q'.out⁻¹ * q.out) (fun hm => h (by
    rw [← q.out_eq', ← q'.out_eq']; exact (QuotientGroup.eq.2 hm).symm))
  refine ⟨⟨q.out * a * q.out⁻¹, hI.conj_mem _ ha _⟩, ?_⟩
  convert hne using 2 <;> group

theorem tr_mem (he : ∀ a ∈ I, ρ a v = ψ a • v) (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹))
    (U : Submodule C V) (hU : ∀ a ∈ I, ∀ v ∈ U, ρ a v ∈ U) (s : Finset (G ⧸ H)) (c : G ⧸ H → C)
    (hs : ∑ q ∈ s, c q • tr ρ H v q ∈ U) : ∀ q ∈ s, c q • tr ρ H v q ∈ U :=
  eig_mem (fun a : I => ρ a) (fun (q : G ⧸ H) (a : I) => ψ (q.out⁻¹ * a * q.out)) (eig_dist hd) U
    (fun a => hU a a.2) s _ (fun q a => by
      rw [map_smul, tr, eig_tr he, smul_comm]) hs

theorem linearIndependent_translates_of_distinct_characters (hv : v ≠ 0) (he : ∀ a ∈ I, ρ a v = ψ a • v)
    (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹)) : LinearIndependent C (tr ρ H v) := by
  rw [linearIndependent_iff']
  intro s c hs q hq
  have := tr_mem he hd ⊥ (by simp) s c (by simp [hs]) q hq
  rw [Submodule.mem_bot, smul_eq_zero] at this
  exact this.resolve_right (app_ne hv _)

theorem irr_of_basis (hv : v ≠ 0) (he : ∀ a ∈ I, ρ a v = ψ a • v)
    (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹)) (b : Module.Basis (G ⧸ H) C V)
    (hb : ∀ q, b q = tr ρ H v q) : ρ.IsIrreducible := by
  rw [irr_iff]
  refine ⟨⟨v, hv⟩, fun U hU => ?_⟩
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff U).1 h
  have h1 : ∑ q ∈ (b.repr w).support, b.repr w q • tr ρ H v q = w := by
    conv_rhs => rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
    simp [hb]
  obtain ⟨q, hq⟩ : (b.repr w).support.Nonempty := by simpa using hw0
  have h2 := tr_mem he hd U (fun a _ => hU a) _ _ (h1.symm ▸ hw) q hq
  have h3 := hU q.out⁻¹ _ ((U.smul_mem_iff (Finsupp.mem_support_iff.1 hq)).1 h2)
  have h4 : v ∈ U := by simpa [tr] using h3
  rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
  rintro _ ⟨q, rfl⟩
  rw [hb]
  exact hU _ _ h4

theorem exists_basis (hv : v ≠ 0) (he : ∀ a ∈ I, ρ a v = ψ a • v)
    (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹)) (h0 : H.index ≠ 0)
    (hV : Module.finrank C V = H.index) :
    ∃ b : Module.Basis (G ⧸ H) C V, ∀ q, b q = tr ρ H v q := by
  have : H.FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (G ⧸ H)
  have hc : Fintype.card (G ⧸ H) = Module.finrank C V := by
    rw [hV, Subgroup.index, Nat.card_eq_fintype_card]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank (linearIndependent_translates_of_distinct_characters hv he hd) hc, fun q => by simp⟩

end Eig

section Ind
variable {H : Subgroup G} (θ : H →* Cˣ)

open Classical in
noncomputable def subgroupCharacterZeroExt (g : G) : C := if h : g ∈ H then θ ⟨g, h⟩ else 0

theorem subgroupCharacterZeroExt_coe (h : H) : subgroupCharacterZeroExt θ h = θ h := by simp [subgroupCharacterZeroExt]

theorem subgroupCharacterZeroExt_mul_left (h : H) (g : G) : subgroupCharacterZeroExt θ (h * g) = θ h * subgroupCharacterZeroExt θ g := by
  unfold subgroupCharacterZeroExt
  by_cases hg : g ∈ H
  · rw [dif_pos hg, dif_pos (H.mul_mem h.2 hg), ← Units.val_mul, ← map_mul]; rfl
  · rw [dif_neg hg, dif_neg (by simpa [H.mul_mem_cancel_left h.2] using hg), mul_zero]

theorem subgroupCharacterZeroExt_mul_right (h : H) (g : G) : subgroupCharacterZeroExt θ (g * h) = θ h * subgroupCharacterZeroExt θ g := by
  unfold subgroupCharacterZeroExt
  by_cases hg : g ∈ H
  · rw [dif_pos hg, dif_pos (H.mul_mem hg h.2), mul_comm, ← Units.val_mul, ← map_mul]; rfl
  · rw [dif_neg hg, dif_neg (by simpa [H.mul_mem_cancel_right h.2] using hg), mul_zero]

theorem mem_ind (f : G → C) : f ∈ coindV H.subtype (characterRep θ) ↔
    ∀ (h : H) g, f (h * g) = θ h * f g := by
  simp [mem_coindV, characterRep, twist]

theorem ind_apply (g : G) (f : coindV H.subtype (characterRep θ)) (x : G) :
    (Ind H θ g f).1 x = f.1 (x * g) := rfl

noncomputable def f0 : coindV H.subtype (characterRep θ) := ⟨subgroupCharacterZeroExt θ, (mem_ind θ _).2 (subgroupCharacterZeroExt_mul_left θ)⟩

theorem f0_ne : f0 θ ≠ 0 := fun h => by
  have : subgroupCharacterZeroExt θ (1 : H) = 0 := congrFun (congrArg Subtype.val h) _
  rw [subgroupCharacterZeroExt_coe] at this
  exact (θ 1).ne_zero this

theorem f0_eig (h : H) : Ind H θ h (f0 θ) = (θ h : C) • f0 θ :=
  Subtype.ext (funext fun x => subgroupCharacterZeroExt_mul_right θ h x)

theorem ind_dim (h0 : H.index ≠ 0) : Module.Finite C (coindV H.subtype (characterRep θ)) ∧
    Module.finrank C (coindV H.subtype (characterRep θ)) ≤ H.index := by
  have : H.FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (G ⧸ H)
  let l : coindV H.subtype (characterRep θ) →ₗ[C] (G ⧸ H → C) :=
    (LinearMap.funLeft C C (fun q : G ⧸ H => q.out⁻¹)).comp (Submodule.subtype _)
  have hl : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    have h1 : f.1 (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹ = 0 := congrFun hf _
    have h2 := (mem_ind θ _).1 f.2 h (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹
    rw [h1, hh] at h2
    simpa using h2
  refine ⟨Module.Finite.of_injective l hl, ?_⟩
  simpa [Subgroup.index] using LinearMap.finrank_le_finrank_of_injective hl

theorem equiv_ind {ρ : Representation C G V} (hρ : ρ.IsIrreducible) {v : V}
    (he : ∀ h : H, ρ h v = (θ h : C) • v) (b : Module.Basis (G ⧸ H) C V)
    (hb : ∀ q, b q = tr ρ H v q) (h0 : H.index ≠ 0) : Nonempty (ρ.Equiv (Ind H θ)) := by
  have : H.FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (G ⧸ H)
  let l : V →ₗ[C] C := b.constr C (fun q => subgroupCharacterZeroExt θ q.out)
  have hl : ∀ g, l (ρ g v) = subgroupCharacterZeroExt θ g := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    have h1 : l (b (QuotientGroup.mk g)) = subgroupCharacterZeroExt θ (g * h) := by
      rw [← hh]; exact b.constr_basis C _ _
    rw [hb, tr, hh, map_mul, Module.End.mul_apply, he, map_smul, map_smul, subgroupCharacterZeroExt_mul_right] at h1
    exact mul_left_cancel₀ (θ h).ne_zero h1
  have hl2 : ∀ (h : H) w, l (ρ h w) = θ h * l w := by
    intro h w
    have : l ∘ₗ ρ h = (θ h : C) • l := b.ext fun q => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hb, tr, smul_eq_mul]
      rw [← Module.End.mul_apply, ← map_mul, hl, hl, subgroupCharacterZeroExt_mul_left]
    exact LinearMap.congr_fun this w
  let F : V →ₗ[C] coindV H.subtype (characterRep θ) :=
    { toFun := fun w => ⟨fun g => l (ρ g w), (mem_ind θ _).2 fun h g => by
        rw [map_mul, Module.End.mul_apply, hl2]⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let F' : ρ.IntertwiningMap (Ind H θ) := F.intertwiningMap_of_isIntertwiningMap _ _ fun g w => by
    ext x
    rw [ind_apply]
    simp [F]
  have hinj : Function.Injective F' := by
    refine (IsIrreducible.injective_or_eq_zero F').resolve_right fun h => ?_
    have h1 : F' v = 0 := by rw [h]; rfl
    have h2 : l (ρ ((1 : H) : G) v) = 0 := congrFun (congrArg Subtype.val h1) _
    rw [hl, subgroupCharacterZeroExt_coe] at h2
    exact (θ 1).ne_zero h2
  obtain ⟨hf, hle⟩ := ind_dim θ h0
  have := Module.Finite.of_basis b
  have hV : Module.finrank C V = H.index := by
    rw [Module.finrank_eq_card_basis b, Subgroup.index, Nat.card_eq_fintype_card]
  have hge := LinearMap.finrank_le_finrank_of_injective (f := F) hinj
  exact ⟨F'.ofBijective ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) (by omega)).1 hinj⟩⟩

end Ind

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Representation

universe u

theorem unitSquare : UnitSquare.{u} := by
  intro O L _ _ _ _ _ _ ϖ y a hp h2 ha
  obtain ⟨b, rfl⟩ : ∃ b : O, algebraMap O L b = a :=
    IsIntegrallyClosed.isIntegral_iff.1
      (IsIntegral.of_pow two_pos (ha ▸ isIntegral_algebraMap))
  rw [← map_pow] at ha
  have hb : b ^ 2 = 1 + ϖ * y := IsFractionRing.injective O L ha
  obtain ⟨t, ht⟩ := h2
  obtain ⟨z, hz⟩ : ϖ ∣ b - 1 := hp.dvd_of_dvd_pow (n := 2)
    ⟨y + t * (1 - b), by linear_combination hb + (1 - b) * ht⟩
  refine ⟨t * z + z ^ 2, mul_left_cancel₀ hp.ne_zero ?_⟩
  have : b = 1 + ϖ * z := by linear_combination hz
  subst this
  linear_combination -hb + ϖ * z * ht

variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

theorem twist_apply (ρ : Representation C G V) (χ : G →* Cˣ) (g : G) (v : V) :
    twist ρ χ g v = (χ g : C) • ρ g v := rfl

theorem subgroupCharacterZeroExt_mul_ne_conj_of_distinct {I H : Subgroup G} {θ : H →* Cˣ} (hd : Distinct I H θ) (χ : G →* Cˣ) :
    ∀ w ∉ H, ∃ a ∈ I, subgroupCharacterZeroExt θ a * χ a ≠ subgroupCharacterZeroExt θ (w * a * w⁻¹) * χ (w * a * w⁻¹) := by
  intro w hw
  obtain ⟨a, b, ha, hb, hne⟩ := hd w hw
  refine ⟨a, ha, fun h => hne ?_⟩
  have : χ (w * a * w⁻¹) = χ a := by simp [mul_comm]
  rw [this, ← hb, subgroupCharacterZeroExt_coe, subgroupCharacterZeroExt_coe] at h
  exact Units.ext (mul_right_cancel₀ (χ a).ne_zero h)

theorem rigid_basis {I H : Subgroup G} [I.Normal] {θ : H →* Cˣ} (hIH : I ≤ H)
    (hd : Distinct I H θ) (h0 : H.index ≠ 0) (ρ : Representation C G V) (v : V) (χ : G →* Cˣ)
    (hV : Module.finrank C V = H.index) (hv : v ≠ 0)
    (he : ∀ h : H, (h : G) ∈ I → ρ h v = ((θ h : C) * (χ h : C)) • v) :
    ρ.IsIrreducible ∧ ∃ b : Module.Basis (G ⧸ H) C V, ∀ q, b q = tr ρ H v q := by
  have he' : ∀ a ∈ I, ρ a v = (fun a => subgroupCharacterZeroExt θ a * χ a) a • v := fun a ha => by
    have := he ⟨a, hIH ha⟩ ha
    rwa [← subgroupCharacterZeroExt_coe] at this
  obtain ⟨b, hb⟩ := exists_basis hv he' (subgroupCharacterZeroExt_mul_ne_conj_of_distinct hd χ) h0 hV
  exact ⟨irr_of_basis hv he' (subgroupCharacterZeroExt_mul_ne_conj_of_distinct hd χ) b hb, b, hb⟩

theorem move {H : Subgroup G} {θ : H →* Cˣ} {ρ : Representation C G V} {v : V}
    (he : ∀ h : H, ρ h v = (θ h : C) • v) (g : G) (q : G ⧸ H) :
    ∃ h : H, ρ g (tr ρ H v q) = (θ h : C) • tr ρ H v (g • q) := by
  have : (g • q).out⁻¹ * (g * q.out) ∈ H := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    conv_lhs => rw [← q.out_eq']
    rfl
  refine ⟨⟨_, this⟩, ?_⟩
  rw [tr, tr, ← map_smul, ← he, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
    ← map_mul]
  congr 2
  simp

theorem mackey : Mackey.{u} := by
  intro C G _ _ m I H _ _ θ hm hH hIH hθ hd
  classical
  subst hH
  have h0 : H.index ≠ 0 := hm.pos.ne'
  have : H.FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (G ⧸ H)
  have hsq : ∀ h, (θ h : C) * θ h = 1 := fun h => by
    have := DFunLike.congr_fun hθ h
    rw [← Units.val_mul, ← sq]; exact congrArg Units.val this
  have heI : ∀ a ∈ I, Ind H θ a (f0 θ) = (fun a => subgroupCharacterZeroExt θ a * (1 : G →* Cˣ) a) a • f0 θ :=
    fun a ha => by simpa [subgroupCharacterZeroExt, hIH ha] using f0_eig θ ⟨a, hIH ha⟩
  obtain ⟨hfin, hle⟩ := ind_dim θ h0
  have hdim : Module.finrank C (coindV H.subtype (characterRep θ)) = H.index := by
    have := (linearIndependent_translates_of_distinct_characters (f0_ne θ) heI (subgroupCharacterZeroExt_mul_ne_conj_of_distinct hd 1)).fintype_card_le_finrank
    rw [← Nat.card_eq_fintype_card] at this
    exact le_antisymm hle this
  obtain ⟨b, hb⟩ := exists_basis (f0_ne θ) heI (subgroupCharacterZeroExt_mul_ne_conj_of_distinct hd 1) h0 hdim
  let B := Matrix.toBilin b (1 : Matrix (G ⧸ H) (G ⧸ H) C)
  have hB : ∀ q q', B (b q) (b q') = if q = q' then 1 else 0 := fun q q' => by
    have : LinearMap.BilinForm.toMatrix b B = 1 := by simp [B]
    rw [← LinearMap.BilinForm.toMatrix_apply b, this, Matrix.one_apply]
  have hBi : IsInvariantForm (Ind H θ) B := by
    intro g
    have : B.compl₁₂ (Ind H θ g) (Ind H θ g) = B := LinearMap.BilinForm.ext_basis b fun q q' => by
      obtain ⟨h, hh⟩ := move (f0_eig θ) g q
      obtain ⟨h', hh'⟩ := move (f0_eig θ) g q'
      rw [← hb, ← hb] at hh hh'
      by_cases e : q = q'
      · subst e
        simp [hh, hB, hsq]
      · simp [hh, hh', hB, e]
    exact fun x y => congr($this x y)
  have hdet : ∀ g, LinearMap.det (Ind H θ g) ^ 2 = 1 := fun g => by
    have h1 : B.comp (Ind H θ g) (Ind H θ g) = B := by ext x y; exact hBi g x y
    have h2 := congrArg (fun X => (LinearMap.BilinForm.toMatrix b X).det) h1
    simp only [LinearMap.BilinForm.toMatrix_comp b b, B, LinearMap.BilinForm.toMatrix_toBilin,
      Matrix.mul_one, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one,
      LinearMap.det_toMatrix] at h2
    rw [sq, h2]
  have hdc : ∀ g, (detChar (Ind H θ) g : C) = LinearMap.det (Ind H θ g) := fun g => rfl
  have hiff : ∀ B', IsInvariantForm (Ind H θ) B' ↔ IsInvariantForm (inducedTwistDet H θ) B' := fun B' => by
    refine forall₃_congr fun g x y => ?_
    simp only [inducedTwistDet, twist_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hdc]
    rw [← mul_assoc, ← sq, hdet, one_mul]
  refine ⟨hdim, ?_, ⟨B, (hiff B).1 hBi, ?_, ?_, fun B' hB' => ?_, hiff⟩, fun g => ?_, ?_, ?_⟩
  · refine (rigid_basis hIH hd h0 _ (f0 θ) (detChar (Ind H θ)) hdim (f0_ne θ) fun h _ => ?_).1
    rw [inducedTwistDet, twist_apply, f0_eig, smul_smul, mul_comm]
  · refine ⟨fun x y => ?_⟩
    simp [B, Matrix.toBilin_apply, Matrix.one_apply, mul_comm]
  · exact LinearMap.BilinForm.nondegenerate_of_det_ne_zero _ b (by simp [B])
  · have hi := (hiff B').2 hB'
    refine ⟨B' (f0 θ) (f0 θ), LinearMap.BilinForm.ext_basis b fun q q' => ?_⟩
    by_cases e : q = q'
    · subst e
      simp only [LinearMap.smul_apply, hB, if_true, smul_eq_mul, mul_one]
      rw [hb]; exact hi _ _ _
    · obtain ⟨a, ha⟩ := eig_dist (subgroupCharacterZeroExt_mul_ne_conj_of_distinct hd 1) q q' e
      have h1 := hi a (b q) (b q')
      have hm : ∀ w : G, w⁻¹ * a * w ∈ H := fun w =>
        hIH (Subgroup.Normal.conj_mem' inferInstance _ a.2 w)
      rw [hb, hb, tr, tr, eig_tr heI, eig_tr heI] at h1
      simp only [MonoidHom.one_apply, Units.val_one, mul_one, subgroupCharacterZeroExt, hm, dif_pos, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at h1 ha
      simp only [LinearMap.smul_apply, hB, e, if_false, smul_eq_mul, mul_zero]
      rw [hb, hb, tr, tr]
      by_contra hne
      rw [← mul_assoc, mul_eq_right₀ hne] at h1
      apply ha
      have := hsq ⟨_, hm q'.out⟩
      exact mul_left_cancel₀ (Units.ne_zero _) (h1.trans this.symm)
  · have : inducedTwistDet H θ g = (detChar (Ind H θ) g : C) • Ind H θ g := rfl
    obtain ⟨k, hk⟩ := hm
    rw [this, LinearMap.det_smul, hdim, hdc, hk, ← pow_succ, show 2 * k + 1 + 1 = 2 * (k + 1) by
      ring, pow_mul, hdet, one_pow]
  · intro V _ _ ρ v hV hv he
    obtain ⟨hirr, b, hb⟩ := rigid_basis hIH hd h0 ρ v 1 hV hv (fun h _ => by simpa using he h)
    exact equiv_ind θ hirr he b hb h0
  · intro V _ _ ρ v χ hV hv he
    exact (rigid_basis hIH hd h0 ρ v χ hV hv he).1

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Module

universe u

namespace Dyadic

variable {F Ω W : Type u} [Field F] [Field Ω] [Algebra F Ω] [Group W] {m : ℕ}
  (D : Dyadic F Ω W m)

theorem val_lt (σ : Ω ≃ₐ[F] Ω) {a : Ω} (ha : D.𝒪.valuation a < 1) :
    D.𝒪.valuation (σ a) < 1 := by
  by_contra h
  rcases eq_or_ne a 0 with rfl | h0
  · simp at h
  have h1 : (σ a)⁻¹ ∈ D.𝒪 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 h)
  have h2 := D.stable σ.symm _ h1
  rw [map_inv₀, AlgEquiv.symm_apply_apply, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at h2
  exact absurd ha (not_lt.2 h2)

theorem mul_lt {a b : Ω} (ha : D.𝒪.valuation a < 1) (hb : b ∈ D.𝒪) :
    D.𝒪.valuation (a * b) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((D.𝒪.valuation_le_one_iff b).2 hb)) ha

theorem unit_sq {β y : Ω} (hβ : β ∈ D.L) (hy : y ∈ D.𝒪) (h : β ^ 2 = 1 + algebraMap F Ω D.ϖ * y) :
    D.𝒪.valuation y < 1 := by
  have h1 := D.mul_lt D.ϖ_lt hy
  have hβO : β ∈ D.𝒪 := by
    rw [← ValuationSubring.valuation_le_one_iff, ← pow_le_one_iff (two_ne_zero), ← map_pow, h]
    exact Valuation.map_add_le _ (by simp) h1.le
  have h2 : D.𝒪.valuation (β - 1) < 1 := by
    rw [← pow_lt_one_iff (two_ne_zero), ← map_pow,
      show (β - 1) ^ 2 = algebraMap F Ω D.ϖ * y + 2 * (1 - β) by linear_combination h]
    exact Valuation.map_add_lt _ h1 (D.mul_lt D.two (sub_mem (one_mem _) hβO))
  have h3 := D.unif _ (sub_mem hβ (one_mem _)) h2
  have h4 : D.𝒪.valuation (β + 1) < 1 := by
    rw [show β + 1 = β - 1 + 2 by ring]
    exact Valuation.map_add_lt _ h2 D.two
  have h5 : algebraMap F Ω D.ϖ * y = (β - 1) * (β + 1) := by linear_combination -h
  have h6 := congrArg D.𝒪.valuation h5
  rw [map_mul, map_mul] at h6
  have hp : 0 < D.𝒪.valuation (algebraMap F Ω D.ϖ) := zero_lt_iff.2 (by simpa using D.ϖ_ne)
  have h7 : D.𝒪.valuation (algebraMap F Ω D.ϖ) * D.𝒪.valuation y ≤
      D.𝒪.valuation (algebraMap F Ω D.ϖ) * D.𝒪.valuation (β + 1) := by
    rw [h6]; gcongr
  exact lt_of_le_of_lt (le_of_mul_le_mul_left h7 hp) h4

theorem α_ne : D.α ≠ 0 := fun h => by
  have h1 := D.mul_lt D.ϖ_lt D.xO
  have h2 : algebraMap F Ω D.ϖ * D.x = -1 := by
    have := D.sq
    rw [h] at this
    linear_combination -this
  simp [h2] at h1

theorem pm {σ : Ω ≃ₐ[F] Ω} (h : σ ∈ D.K.fixingSubgroup) : σ D.α = D.α ∨ σ D.α = -D.α := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, D.sq, map_add, map_one, map_mul, AlgEquiv.commutes,
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ D.xK]

variable [CharZero F] [IsGalois F Ω]

theorem index_K : D.K.fixingSubgroup.index = m :=
  (IntermediateField.finrank_eq_fixingSubgroup_index _ D.K).symm.trans D.deg

theorem res_ne (hm : m.Prime) (ho : Odd m) {σ : Ω ≃ₐ[F] Ω} (hσ : σ ∉ D.K.fixingSubgroup) :
    ¬ D.𝒪.valuation (σ D.x - D.x) < 1 := by
  intro h
  let S : Subgroup (Ω ≃ₐ[F] Ω) :=
    { carrier := {τ | D.𝒪.valuation (τ D.x - D.x) < 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        have := Valuation.map_add_lt _ (D.val_lt a hb) ha
        simpa using this
      inv_mem' := fun {a} ha => by
        have := D.val_lt a⁻¹ ha
        change D.𝒪.valuation _ < 1
        rw [Valuation.map_sub_swap]
        simpa using this }
  have hle : D.K.fixingSubgroup ≤ S := fun τ hτ => by
    change D.𝒪.valuation (τ D.x - D.x) < 1
    simp [(IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ _ D.xK]
  have hS : S = ⊤ := by
    rcases (Nat.dvd_prime hm).1 (D.index_K ▸ Subgroup.index_dvd_of_le hle) with h1 | h1
    · exact Subgroup.index_eq_one.1 h1
    · have h2 := Subgroup.relIndex_mul_index hle
      rw [h1, D.index_K, mul_eq_right₀ hm.ne_zero, Subgroup.relIndex_eq_one] at h2
      exact absurd (h2 h) hσ
  have := D.normalK
  have : FiniteDimensional F D.K := Module.finite_of_finrank_pos (by rw [D.deg]; exact hm.pos)
  have : IsGalois F D.K := ⟨⟩
  have h1 := congrArg (algebraMap D.K Ω) (trace_eq_sum_automorphisms (K := F) (⟨D.x, D.xK⟩ : D.K))
  rw [← IsScalarTower.algebraMap_apply, map_sum] at h1
  have h2 : D.𝒪.valuation (∑ g : D.K ≃ₐ[F] D.K,
      (algebraMap D.K Ω (g ⟨D.x, D.xK⟩) - D.x)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun g _ => ?_
    rw [← AlgEquiv.liftNormal_commutes g Ω]
    exact (show g.liftNormal Ω ∈ S from hS ▸ trivial)
  obtain ⟨k, hk⟩ := ho
  rw [Finset.sum_sub_distrib, ← h1, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, D.deg.trans hk] at h2
  have h3 := Valuation.map_add_lt _ h2 (D.mul_lt D.two (mul_mem (natCast_mem D.𝒪 k) D.xO))
  refine D.xk (Algebra.trace F D.K ⟨D.x, D.xK⟩) ?_
  rw [Valuation.map_sub_swap]
  convert h3 using 2
  simp only [nsmul_eq_mul]
  push_cast
  ring

end Dyadic

theorem lemma11 : InducedTwistIrreducibleOrthogonal.{u} := by
  intro F Ω W C _ _ _ _ _ _ _ m D hm ho h2
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  have hα : -D.α ≠ D.α := fun h => D.α_ne (by linear_combination -h / 2)
  have hK : D.K.fixingSubgroup.Normal := by
    have := D.normalK
    exact (InfiniteGalois.normal_iff_isGalois _).2 ⟨⟩
  have hL : D.L.fixingSubgroup.Normal := by
    have := D.normalL
    exact (InfiniteGalois.normal_iff_isGalois _).2 ⟨⟩
  have hLK : D.L.fixingSubgroup ≤ D.K.fixingSubgroup := IntermediateField.fixingSubgroup_le D.le
  let θ : (D.K.fixingSubgroup.comap D.ι) →* Cˣ :=
    { toFun := fun h => if D.ι h D.α = D.α then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        rcases D.pm a.2 with ha | ha <;> rcases D.pm b.2 with hb | hb <;> simp [ha, hb, hα] }
  have hθ : ∀ h : D.K.fixingSubgroup.comap D.ι,
      (D.ι h D.α = D.α ∧ θ h = 1) ∨ (D.ι h D.α = -D.α ∧ θ h = -1) := fun h => by
    rcases D.pm h.2 with ha | ha <;> simp [θ, ha, hα]
  have hne : (1 : Cˣ) ≠ -1 := fun h => h2 (by
    have := congrArg Units.val h
    simp only [Units.val_one, Units.val_neg] at this
    linear_combination this)
  have hidx : (D.K.fixingSubgroup.comap D.ι).index = m := by
    rw [Subgroup.index_comap]
    have hdv := Subgroup.relIndex_dvd_index_of_normal D.K.fixingSubgroup D.ι.range
    rw [D.index_K] at hdv
    refine ((Nat.dvd_prime hm).1 hdv).resolve_left fun h => ?_
    obtain ⟨w, hw⟩ := D.frob
    exact hw (Subgroup.relIndex_eq_one.1 h ⟨w, rfl⟩)
  have hd : Distinct (D.L.fixingSubgroup.comap D.ι) _ θ := by
    intro w hw
    by_contra hc
    push Not at hc
    have hmem : D.α * (D.ι w)⁻¹ D.α ∈ D.L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup D.L, IntermediateField.mem_fixedField_iff]
      intro τ hτ
      obtain ⟨a, rfl⟩ := D.inertia hτ
      have ha : a ∈ D.K.fixingSubgroup.comap D.ι := hLK hτ
      have hb : w * a * w⁻¹ ∈ D.K.fixingSubgroup.comap D.ι :=
        Subgroup.Normal.conj_mem inferInstance _ ha w
      have he := hc ⟨a, ha⟩ ⟨_, hb⟩ hτ rfl
      have hw' : D.ι a ((D.ι w)⁻¹ D.α) = (D.ι w)⁻¹ (D.ι (w * a * w⁻¹) D.α) := by simp
      rw [map_mul, hw']
      rcases hθ ⟨a, ha⟩ with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;>
        rcases hθ ⟨_, hb⟩ with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [h1, h4]
      · exact absurd (h3.symm.trans (he.trans h5)) hne
      · exact absurd (h5.symm.trans (he.symm.trans h3)) hne
      · rw [h1, h4]; simp
    have hx' := D.stable (D.ι w)⁻¹ _ D.xO
    have hϖ := (D.𝒪.valuation_le_one_iff _).1 D.ϖ_lt.le
    have h3 := D.unit_sq (y := D.x + (D.ι w)⁻¹ D.x + algebraMap F Ω D.ϖ * (D.x * (D.ι w)⁻¹ D.x))
      hmem (add_mem (add_mem D.xO hx') (mul_mem hϖ (mul_mem D.xO hx'))) (by
        rw [mul_pow, ← map_pow, D.sq, map_add, map_one, map_mul, AlgEquiv.commutes]; ring)
    refine D.res_ne hm ho (σ := (D.ι w)⁻¹) (fun h => hw (by simpa using h)) ?_
    have h4 := Valuation.map_sub_lt _ (Valuation.map_sub_lt _ h3
      (D.mul_lt D.ϖ_lt (mul_mem D.xO hx'))) (D.mul_lt D.two D.xO)
    convert h4 using 2
    ring
  refine ⟨θ, hθ, hidx, hd, mackey C W m _ _ θ ho hidx (Subgroup.comap_mono hLK) ?_ hd⟩
  ext h
  rcases hθ h with ⟨-, h1⟩ | ⟨-, h1⟩ <;> simp [h1]

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Representation Module

universe u

variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

theorem span_tr {ρ : Representation C G V} (hρ : ρ.IsIrreducible) {v : V} (hv : v ≠ 0)
    (T : Submodule C V) (hT : ∀ g, ρ g v ∈ T) : T = ⊤ := by
  rcases ((irr_iff ρ).1 hρ).2 (Submodule.span C (Set.range fun g => ρ g v)) (fun g w hw => by
    have : (Submodule.span C (Set.range fun g => ρ g v)).map (ρ g) ≤
        Submodule.span C (Set.range fun g => ρ g v) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨g * x, by simp⟩
    exact this ⟨w, hw, rfl⟩) with h | h
  · have : ρ 1 v ∈ Submodule.span C (Set.range fun g => ρ g v) := Submodule.subset_span ⟨1, rfl⟩
    rw [h] at this
    exact absurd (by simpa using this) hv
  · rw [eq_top_iff, ← h, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact hT x

theorem cliff_line {m : ℕ} {ρ : Representation C G V} (N : Subgroup G) [hN : N.Normal]
    (hm : m.Prime) (hV : finrank C V = m) (hρ : ρ.IsIrreducible) :
    Representation.IsIrreducible (ρ.comp N.subtype) ∨
      ∃ v : V, v ≠ 0 ∧ ∀ a ∈ N, ∃ c : C, ρ a v = c • v := by
  classical
  have : Module.Finite C V := Module.finite_of_finrank_pos (hV ▸ hm.pos)
  obtain ⟨v₀, hv₀⟩ := ((irr_iff ρ).1 hρ).1
  let St : Submodule C V → Prop := fun U => ∀ a ∈ N, ∀ v ∈ U, ρ a v ∈ U
  have hex : ∃ d, ∃ U, St U ∧ U ≠ ⊥ ∧ finrank C U = d :=
    ⟨_, ⊤, fun _ _ _ _ => trivial, (Submodule.ne_bot_iff _).2 ⟨v₀, trivial, hv₀⟩, rfl⟩
  obtain ⟨U, hU, hU0, hd⟩ := Nat.find_spec hex
  have hmin : ∀ U', St U' → U' ≠ ⊥ → finrank C U ≤ finrank C U' := fun U' h1 h2 =>
    hd ▸ Nat.find_min' hex ⟨U', h1, h2, rfl⟩
  have hpos : 0 < finrank C U := by
    rw [Nat.pos_iff_ne_zero]
    exact fun h => hU0 (Submodule.finrank_eq_zero.1 h)
  have hex2 : ∃ k, ∃ T, St T ∧ finrank C U ∣ finrank C T ∧ m - finrank C T = k :=
    ⟨_, ⊥, fun _ _ _ h => by simp_all, by simp, rfl⟩
  obtain ⟨T, hT, hdv, hk⟩ := Nat.find_spec hex2
  have hle : ∀ g, U.map (ρ g) ≤ T := by
    intro g
    by_contra hc
    have hS : St (U.map (ρ g)) := by
      rintro a ha _ ⟨w, hw, rfl⟩
      refine ⟨_, hU _ (hN.conj_mem' _ ha g) _ hw, ?_⟩
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2; group
    have hr : finrank C (U.map (ρ g)) = finrank C U :=
      (Submodule.equivMapOfInjective _ ((injective_iff_map_eq_zero _).2 fun x hx => by
        by_contra h; exact app_ne h g hx) U).finrank_eq.symm
    have hbot : T ⊓ U.map (ρ g) = ⊥ := by
      by_contra hb
      have h1 := hmin (T ⊓ U.map (ρ g))
        (fun a ha v hv => Submodule.mem_inf.2 ⟨hT a ha v hv.1, hS a ha v hv.2⟩) hb
      have h2 := Submodule.eq_of_le_of_finrank_le (inf_le_right : T ⊓ U.map (ρ g) ≤ _) (hr ▸ h1)
      exact hc (h2 ▸ inf_le_left)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq T (U.map (ρ g))
    rw [hbot, finrank_bot, hr, add_zero] at h3
    have h4 := Nat.find_min' hex2 ⟨T ⊔ U.map (ρ g), fun a ha v hv => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.add_mem_sup (hT a ha x hx) (hS a ha y hy),
      h3 ▸ dvd_add hdv dvd_rfl, rfl⟩
    have h5 := Submodule.finrank_le (T ⊔ U.map (ρ g))
    omega
  obtain ⟨v, hvU, hv⟩ := (Submodule.ne_bot_iff U).1 hU0
  have hTt : T = ⊤ := span_tr hρ hv T fun g => hle g ⟨v, hvU, rfl⟩
  rw [hTt, finrank_top, hV] at hdv
  rcases (Nat.dvd_prime hm).1 hdv with h | h
  · refine Or.inr ⟨v, hv, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvU⟩ : U)
      (fun h => hv (congrArg Subtype.val h))).1 h ⟨_, hU a ha v hvU⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · refine Or.inl ((irr_iff _).2 ⟨⟨v, hv⟩, fun U' hU' => ?_⟩)
    by_cases hb : U' = ⊥
    · exact Or.inl hb
    have := hmin U' (fun a ha => hU' ⟨a, ha⟩) hb
    exact Or.inr (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by omega)))

theorem cliff_eig {m : ℕ} {ρ : Representation C G V} (N : Subgroup G) [hN : N.Normal]
    (hm : m.Prime) (hV : finrank C V = m) (hρ : ρ.IsIrreducible) {v : V} (hv : v ≠ 0)
    (he : ∀ a ∈ N, ∃ c : C, ρ a v = c • v) :
    (∀ n ∈ N, ∃ c : C, ∀ v, ρ n v = c • v) ∨
      ∃ (H : Subgroup G) (χ : H →* Cˣ), N ≤ H ∧ H.index = m ∧
        (∀ h : H, ρ h v = (χ h : C) • v) ∧ Nonempty (ρ.Equiv (Ind H χ)) := by
  classical
  have : Module.Finite C V := Module.finite_of_finrank_pos (hV ▸ hm.pos)
  choose! ψ he using he
  let H : Subgroup G :=
    { carrier := {w | ∀ a ∈ N, ψ a = ψ (w * a * w⁻¹)}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy a ha => by
        rw [hy a ha, hx _ (hN.conj_mem _ ha y)]; congr 1; group
      inv_mem' := fun {x} hx a ha => by
        rw [hx _ (hN.conj_mem _ ha x⁻¹)]; congr 1; group }
  have hd : ∀ w ∉ H, ∃ a ∈ N, ψ a ≠ ψ (w * a * w⁻¹) := fun w hw => by
    by_contra hc
    push Not at hc
    exact hw hc
  have hNH : N ≤ H := fun n hn a ha => by
    have h1 := he _ (hN.conj_mem _ ha n)
    have h2 : ρ (n * a * n⁻¹) v = ψ a • v := by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, he _ (N.inv_mem hn),
        map_smul, he _ ha, smul_comm, map_smul, ← he _ (N.inv_mem hn)]
      simp
    exact smul_left_injective C hv (h2.symm.trans h1)
  let W : Submodule C V :=
    { carrier := {w | ∀ a ∈ N, ρ a w = ψ a • w}
      add_mem' := fun hx hy a ha => by rw [map_add, hx a ha, hy a ha, smul_add]
      zero_mem' := by simp
      smul_mem' := fun c x hx a ha => by rw [map_smul, hx a ha, smul_comm] }
  have hW : ∀ h ∈ H, ∀ w ∈ W, ρ h w ∈ W := fun h hh w hw a ha => by
    have := H.inv_mem hh a ha
    rw [inv_inv] at this
    rw [this]
    exact eig_tr hw h ⟨a, ha⟩
  have hfin : Finite (G ⧸ H) := (linearIndependent_translates_of_distinct_characters hv he hd).finite
  have := Fintype.ofFinite (G ⧸ H)
  let F : (G ⧸ H → W) →ₗ[C] V :=
    ∑ q : G ⧸ H, (ρ q.out) ∘ₗ W.subtype ∘ₗ LinearMap.proj q
  have hF : ∀ c, F c = ∑ q : G ⧸ H, ρ q.out (c q) := fun c => by simp [F]
  have hinj : Function.Injective F := (injective_iff_map_eq_zero _).2 fun c hc => by
    ext q
    have := eig_mem (fun a : N => ρ a) (fun (q : G ⧸ H) (a : N) => ψ (q.out⁻¹ * a * q.out))
      (eig_dist hd) ⊥ (by simp) Finset.univ (fun q => ρ q.out (c q))
      (fun q a => eig_tr (c q).2 _ a) (by rw [← hF, hc]; trivial) q (Finset.mem_univ _)
    by_contra h
    exact app_ne h _ this
  have hsurj : LinearMap.range F = ⊤ := span_tr hρ hv _ fun g => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    refine ⟨Pi.single (QuotientGroup.mk g) ⟨_, hW _ (H.inv_mem h.2) v he⟩, ?_⟩
    rw [hF, Finset.sum_eq_single (QuotientGroup.mk g) (fun q _ hq => by simp [hq]) (by simp)]
    simp [hh]
  have hdim : H.index * finrank C W = m := by
    have := (LinearEquiv.ofBijective F ⟨hinj, LinearMap.range_eq_top.1 hsurj⟩).finrank_eq
    rw [hV, Module.finrank_pi_fintype] at this
    simpa [Subgroup.index] using this
  rcases (Nat.dvd_prime hm).1 (Dvd.intro _ hdim) with h | h
  · left
    have : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h, one_mul] at hdim; omega)
    exact fun n hn => ⟨ψ n, fun w => (show w ∈ W from this ▸ trivial) n hn⟩
  · right
    have h1 : finrank C W = 1 := by
      rw [h] at hdim
      exact (mul_eq_left₀ hm.ne_zero).1 hdim
    have h2 : ∀ h : H, ∃ c : C, ρ h v = c • v := fun h => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, he⟩ : W)
        (fun h => hv (congrArg Subtype.val h))).1 h1 ⟨_, hW h h.2 v he⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    choose c hc using h2
    let χ : H →* C :=
      { toFun := c
        map_one' := smul_left_injective C hv (by simp [← hc])
        map_mul' := fun x y => smul_left_injective C hv (by
          simp only [← hc]
          rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hc, map_smul, hc, smul_smul,
            mul_comm]) }
    obtain ⟨b, hb⟩ := exists_basis hv he hd (h ▸ hm.ne_zero) (hV.trans h.symm)
    exact ⟨H, χ.toHomUnits, hNH, h, hc, equiv_ind _ hρ hc b hb (h ▸ hm.ne_zero)⟩

theorem clifford : Clifford.{u} := by
  intro C G V _ _ _ _ m ρ N _ hm hV hρ
  rcases cliff_line N hm hV hρ with h | ⟨v, hv, he⟩
  · exact Or.inl h
  rcases cliff_eig N hm hV hρ hv he with h | ⟨H, χ, h1, h2, -, h3⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨H, χ, h1, h2, h3⟩)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Representation Module NumberField Topology

universe u

theorem no_cm (F M : Type u) [Field F] [NumberField F] [IsTotallyReal F] [Field M] [Algebra F M]
    [FiniteDimensional F M] (h : Odd (finrank F M)) (M₀ : Subfield M) [CharZero M₀] :
    ¬ IsCMField M₀ := by
  classical
  intro hc
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hφ := IsTotallyReal.complexEmbedding_isReal φ
  let _ : Algebra F ℂ := φ.toAlgebra
  let cj : ℂ →ₐ[F] ℂ :=
    { starRingEnd ℂ with commutes' := fun x => congr($(ComplexEmbedding.isReal_iff.1 hφ) x) }
  have hinv : Function.Involutive (fun f : M →ₐ[F] ℂ => cj.comp f) := fun f => by
    ext x; simp [cj]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1)
    (σ := hinv.toPerm) (by
      rw [AlgHom.card]
      exact fun h2 => (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 h2))
    (by ext g x; simp [sq, cj])
  have := hc.to_isTotallyComplex
  refine IsTotallyComplex.complexEmbedding_not_isReal ((f : M →+* ℂ).comp M₀.subtype) ?_
  rw [ComplexEmbedding.isReal_iff]
  ext x
  exact congr($hf x)

theorem matRep_apply {C G : Type u} [Field C] [Group G] {m : ℕ} (r : G →* GL (Fin m) C) (s : G)
    (v : Fin m → C) : matRep r s v = (r s).val.mulVec v := by
  simp [matRep]

theorem lemma12 : SelfDualPrimeRankStrongIrreducibility.{u} := by
  intro F C _ _ _ _ _ _ _ m r ε HT hm hodd hr hε hirr hnd hres hscal hSerre L hL
  have hno : ∀ E : IntermediateField F (AlgebraicClosure F), FiniteDimensional F E →
      ¬ ∀ s ∈ E.fixingSubgroup, ∃ c : C, ∀ v, matRep r s v = c • v := fun E hE h => by
    obtain ⟨a, ha⟩ := hscal E hE h
    rw [← hres E hE, ha] at hnd
    have := Multiset.nodup_iff_count_le_one.1 hnd a
    have := hm.two_le
    simp at *
    omega
  have hnorm : ∀ E : IntermediateField F (AlgebraicClosure F), Normal F E →
      E.fixingSubgroup.Normal := fun E hE =>
    (InfiniteGalois.normal_iff_isGalois E).2 ⟨⟩
  let L' := IntermediateField.normalClosure F L (AlgebraicClosure F)
  have hN := hnorm L' inferInstance
  have hle : L'.fixingSubgroup ≤ L.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le (IntermediateField.le_normalClosure L)
  have hV : finrank C (Fin m → C) = m := by simp
  rcases cliff_line L'.fixingSubgroup hm hV hirr with h | ⟨v, hv, he⟩
  · rw [irr_iff] at h ⊢
    exact ⟨h.1, fun U hU => h.2 U fun g => hU ⟨g, hle g.2⟩⟩
  exfalso
  rcases cliff_eig L'.fixingSubgroup hm hV hirr hv he with h | ⟨H, χ, h1, h2, h3, -⟩
  · exact hno L' inferInstance h
  have hop : IsOpen (H : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) :=
    Subgroup.isOpen_mono h1 L'.fixingSubgroup_isOpen
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField F (AlgebraicClosure F), M.fixingSubgroup = H :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hop⟩⟩
  have hM : FiniteDimensional F M := (InfiniteGalois.isOpen_iff_finite M).1 hop
  have hdeg : finrank F M = m := (IntermediateField.finrank_eq_fixingSubgroup_index _ M).trans h2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hi : v i ≠ 0 := hi
  let f : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → C := fun s => matRep r s v i / v i
  have hf : Continuous f := by
    simp only [f, matRep_apply, Matrix.mulVec, dotProduct, div_eq_mul_inv]
    exact (continuous_finsetSum _ fun j _ => (hr i j).mul continuous_const).mul continuous_const
  have hfχ : ∀ s : M.fixingSubgroup, f s = χ s := fun s => by simp [f, h3, hi]
  obtain ⟨k, hk⟩ := hSerre M χ v hM (fun M₀ _ => no_cm F M (hdeg ▸ hodd) M₀)
    (by simp only [← hfχ]; exact hf.comp continuous_subtype_val) hv h3
  obtain ⟨n, hn, hk⟩ := isOfFinOrder_iff_pow_eq_one.1 hk
  let f' : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → C := fun s => f s * (ε s : C) ^ (-k)
  have hf' : Continuous f' := hf.mul (hε.zpow₀ _ fun s => Or.inl (ε s).ne_zero)
  have hpow : ∀ s : M.fixingSubgroup, f' s ^ n = 1 := fun s => by
    have := congrArg Units.val (DFunLike.congr_fun hk s)
    simpa [f', hfχ] using this
  have hfin : {c : C | c ^ n = 1 ∧ c ≠ 1}.Finite := by
    classical
    refine (Polynomial.nthRoots n (1 : C)).toFinset.finite_toSet.subset fun c hc => ?_
    simpa [Polynomial.mem_nthRoots hn] using hc.1
  have hnb : (M.fixingSubgroup : Set _) ∩ f' ⁻¹' {c : C | c ^ n = 1 ∧ c ≠ 1}ᶜ ∈ 𝓝 1 := by
    refine (hop.inter (hfin.isClosed.isOpen_compl.preimage hf')).mem_nhds ⟨one_mem _, ?_⟩
    simp [f', f, hi]
  obtain ⟨E, hE, hEn, hsub⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).1 hnb
  have := hnorm E hEn
  have heE : ∀ s ∈ E.fixingSubgroup, matRep r s v = (fun s => (ε s : C) ^ k) s • v := by
    intro s hs
    obtain ⟨h4, h5⟩ := hsub hs
    have h6 : f' s = 1 := by
      by_contra h
      exact h5 ⟨hpow ⟨s, h4⟩, h⟩
    have h7 : f s = (ε s : C) ^ k := by
      simp only [f', zpow_neg] at h6
      exact (mul_inv_eq_one₀ (zpow_ne_zero _ (ε s).ne_zero)).1 h6
    exact (h3 ⟨s, h4⟩).trans (by rw [← hfχ, h7])
  refine hno E hE fun s hs => ⟨(ε s : C) ^ k, fun w => ?_⟩
  have := span_tr hirr hv (Module.End.eigenspace (matRep r s) ((ε s : C) ^ k)) fun g => by
    rw [Module.End.mem_eigenspace_iff, eig_tr heE g ⟨s, hs⟩]
    have : ε (g⁻¹ * s * g) = ε s := by simp [mul_comm]
    simp only [this]
  exact Module.End.mem_eigenspace_iff.1 (this ▸ Submodule.mem_top)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

universe u

theorem mackey_instance : ∃ (H : Subgroup (RegularWreathProduct ℤˣ (Multiplicative (ZMod 3))))
    (θ : H →* ℚˣ), H.Normal ∧ H.index = 3 ∧ θ ^ 2 = 1 ∧ Distinct H H θ := by
  let c : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom
  refine ⟨RegularWreathProduct.rightHom.ker,
    { toFun := fun h => c (h.1.left 1)
      map_one' := by simp
      map_mul' := fun a b => by
        have : a.1.right = 1 := a.2
        simp [this] }, inferInstance, ?_, ?_, fun w hw => ?_⟩
  · rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 fun q => ⟨⟨1, q⟩, rfl⟩]
    simp
  · ext h
    simp [← map_pow, Int.units_sq]
  · have hw' : w.right ≠ 1 := hw
    have ha : (⟨Pi.mulSingle 1 (-1), 1⟩ : RegularWreathProduct ℤˣ (Multiplicative (ZMod 3))) ∈
        RegularWreathProduct.rightHom.ker := rfl
    refine ⟨⟨_, ha⟩, ⟨_, Subgroup.Normal.conj_mem inferInstance _ ha w⟩, ha, rfl, fun h => ?_⟩
    have := congrArg Units.val h
    simp [c, Pi.mulSingle_apply, hw'] at this
    norm_num at this

theorem all1 : UnitSquare.{u} ∧ Mackey.{u} ∧ InducedTwistIrreducibleOrthogonal.{u} ∧ Clifford.{u} ∧ SelfDualPrimeRankStrongIrreducibility.{u} :=
  ⟨unitSquare, mackey, lemma11, clifford, lemma12⟩

end LiftingRingComputation

end
