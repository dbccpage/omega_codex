import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.DiagonalEnds.SubdivisionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedDiagonalPullback
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem pow_assoc_self {R : Type} [CommRing R] [IsDomain R] {u : R} (h0 : u ≠ 0) (hu : ¬ IsUnit u) {k : ℕ}
    (h : Associated u (u ^ k)) : k = 1 := by
  rcases k with _ | k
  · exact absurd (associated_one_iff_isUnit.1 (by simpa using h)) hu
  rcases k with _ | k
  · rfl
  exfalso
  obtain ⟨w, hw⟩ := h
  have e : (w : R) = u * u ^ k := mul_left_cancel₀ h0 (by rw [hw]; ring)
  exact hu (isUnit_of_mul_isUnit_left (e ▸ w.isUnit))

theorem pow_assoc_unit {R : Type} [CommMonoid R] {u a : R} (hu : ¬ IsUnit u) (ha : IsUnit a) {k : ℕ}
    (h : Associated a (u ^ k)) : k = 0 := by
  by_contra hk
  exact hu ((isUnit_pow_iff hk).1 (h.isUnit ha))

theorem red_inclusion {E E₁ : PadicCoeffField p} (hEE : E ≤ E₁) (ψ₁ : SpecialFibreComponents E₁) (r : IntegersTensorAinf E) :
    PadicHodge.red ψ₁ (tensorAinfInclusion hEE r) = PadicHodge.red (ψ₁.comp (inc hEE)) r := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a x => simp [PadicHodge.red, PadicHodge.tensorAinfInclusion]

section
variable {𝒦 E 𝒦₁ E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]
  [FiniteDimensional ℚ_[p] 𝒦₁] [FiniteDimensional ℚ_[p] E₁]

theorem u_ne (X : DistinguishedElementData 𝒦 E) : ¬ IsUnit X.u := fun h => by
  have := (PadicHodge.integerTilt_isUnit_iff_tiltNorm_eq_one X.u).1 h
  exact X.u1.ne this

theorem count_one (hEE : E ≤ E₁) (X : DistinguishedElementData 𝒦 E) (X₁ : DistinguishedElementData 𝒦₁ E₁) {d : ℕ} (b : SgK 𝒦 E × Fin d ≃ SgK 𝒦₁ E₁)
    (hdiff : ∀ τ (c c' : Fin d), c ≠ c' → X₁.j (b (τ, c)) ≠ X₁.j (b (τ, c')))
    (hprod : ∀ τ, Associated (tensorAinfInclusion hEE (X.ξ τ)) (∏ c, X₁.ξ (b (τ, c))))
    (ψ₁ : SpecialFibreComponents E₁) (τ : SgK 𝒦 E) :
    (Finset.univ.filter fun c => X₁.j (b (τ, c)) = ψ₁).card = if X.j τ = ψ₁.comp (inc hEE) then 1 else 0 := by
  have h1 := (hprod τ).map (PadicHodge.red ψ₁)
  rw [red_inclusion, map_prod] at h1
  have h2 : Associated (∏ c, PadicHodge.red ψ₁ (X₁.ξ (b (τ, c))))
      (∏ c, if X₁.j (b (τ, c)) = ψ₁ then X₁.u else 1) := by
    refine Associated.prod _ _ _ fun c _ => ?_
    split_ifs with h
    · rw [← h]; exact X₁.act _
    · exact associated_one_iff_isUnit.2 (X₁.inact _ _ (Ne.symm h))
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one] at h2
  have h3 := h1.trans h2
  have hle : (Finset.univ.filter fun c => X₁.j (b (τ, c)) = ψ₁).card ≤ 1 :=
    Finset.card_le_one.2 fun c hc c' hc' => by
      by_contra hne
      exact hdiff τ c c' hne ((Finset.mem_filter.1 hc).2.trans (Finset.mem_filter.1 hc').2.symm)
  split_ifs with h
  · rw [← h] at h3
    have h4 := (X.act τ).symm.trans h3
    refine le_antisymm hle (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
    rw [h0, pow_zero] at h4
    exact u_ne X (associated_one_iff_isUnit.1 h4)
  · exact pow_assoc_unit (u_ne X₁) (X.inact τ _ (Ne.symm h)) h3

theorem exists_embedding_component_eq (X : DistinguishedElementData 𝒦 E) (ψ : SpecialFibreComponents E) : ∃ τ, X.j τ = ψ := by
  by_contra h
  push Not at h
  have := (X.prod.map (PadicHodge.red ψ)).isUnit (by
    rw [map_prod]; exact IsUnit.prod_iff.2 fun τ _ => X.inact τ ψ (Ne.symm (h τ)))
  rw [← PadicHodge.O.ainfInclusion_eq_one_tmul, PadicHodge.O.reduction_ainfInclusion, PadicHodge.c0_xi, PadicHodge.integerTilt_isUnit_iff_tiltNorm_eq_one, PadicHodge.tiltNorm_neg, PadicHodge.tiltNorm_pFlat₄] at this
  exact PadicHodge.norm_p_lt.ne this
end

theorem divNat_finProdFinEquiv₂ {N d : ℕ} (x : Fin N × Fin d) : (finProdFinEquiv x).divNat = x.1 := by
  have h := finProdFinEquiv_symm_apply (finProdFinEquiv x)
  rw [Equiv.symm_apply_apply] at h
  exact (congrArg Prod.fst h).symm

theorem modNat_finProdFinEquiv₂ {N d : ℕ} (x : Fin N × Fin d) : (finProdFinEquiv x).modNat = x.2 := by
  have h := finProdFinEquiv_symm_apply (finProdFinEquiv x)
  rw [Equiv.symm_apply_apply] at h
  exact (congrArg Prod.snd h).symm

section
variable {𝒦 E 𝒦₁ E₁ : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]
  [FiniteDimensional ℚ_[p] 𝒦₁] [FiniteDimensional ℚ_[p] E₁]

omit [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] [FiniteDimensional ℚ_[p] 𝒦₁]
  [FiniteDimensional ℚ_[p] E₁] in
theorem lam_sub {N d : ℕ} (b : SgK 𝒦 E × Fin d ≃ SgK 𝒦₁ E₁) (st : Fin N → SgK 𝒦 E × ℕ) (n : ℕ)
    (τ : SgK 𝒦 E) (c : Fin d) (l : Fin n) : lamOfK n (stSub b st) (b (τ, c)) l = lamOfK n st τ l := by
  unfold lamOfK stSub
  rw [Finset.card_filter, Finset.card_filter]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [divNat_finProdFinEquiv₂, modNat_finProdFinEquiv₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [b.injective.eq_iff, Prod.mk.injEq]
  by_cases h : (st i).1 = τ ∧ l.val < (st i).2
  · simp [h]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c' _ => if_neg fun h' => h ⟨h'.1.1, h'.2⟩

theorem sum_sub {N d : ℕ} (b : SgK 𝒦 E × Fin d ≃ SgK 𝒦₁ E₁) (st : Fin N → SgK 𝒦 E × ℕ) (n : ℕ)
    {J J₁ : Type} (j : SgK 𝒦 E → J) (j₁ : SgK 𝒦₁ E₁ → J₁) (res : J₁ → J)
    (hcount : ∀ ψ₁ τ, (Finset.univ.filter fun c => j₁ (b (τ, c)) = ψ₁).card = if j τ = res ψ₁ then 1 else 0)
    (ψ₁ : J₁) (l : Fin n) :
    ∑ τ₁ ∈ Finset.univ.filter (fun τ₁ => j₁ τ₁ = ψ₁), lamOfK n (stSub b st) τ₁ l =
      ∑ τ ∈ Finset.univ.filter (fun τ => j τ = res ψ₁), lamOfK n st τ l := by
  rw [Finset.sum_filter, Finset.sum_filter, ← b.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [lam_sub]
  have hc := hcount ψ₁ τ
  rw [Finset.card_filter] at hc
  rw [show (∑ c, if j₁ (b (τ, c)) = ψ₁ then lamOfK n st τ l else 0) =
      lamOfK n st τ l * ∑ c, if j₁ (b (τ, c)) = ψ₁ then 1 else 0 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp, hc]
  split_ifs <;> simp

theorem cs_sub (hEE : E ≤ E₁) (X : DistinguishedElementData 𝒦 E) (X₁ : DistinguishedElementData 𝒦₁ E₁) {N d n : ℕ} (b : SgK 𝒦 E × Fin d ≃ SgK 𝒦₁ E₁)
    (st : Fin N → SgK 𝒦 E × ℕ) (w : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n))
    (hcount : ∀ ψ₁ τ, (Finset.univ.filter fun c => X₁.j (b (τ, c)) = ψ₁).card =
      if X.j τ = ψ₁.comp (inc hEE) then 1 else 0) (ψ₁ : SpecialFibreComponents E₁) :
    PhiModuleTheory.P.A1.cs (X₁.sf n (stSub b st)) (activeSteps X₁ (stSub b st)) (wSub hEE w) ψ₁ =
      PhiModuleTheory.P.A1.cs (X.sf n st) (activeSteps X st) w (ψ₁.comp (inc hEE)) := by
  funext l
  simp only [PhiModuleTheory.P.A1.cs, PadicHodge.TriangularMinors.cT, PadicHodge.TriangularMinors.cn]
  congr 1
  rw [Finset.card_filter, Finset.card_filter]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [activeSteps, wSub, stSub, DistinguishedElementData.sf, divNat_finProdFinEquiv₂, modNat_finProdFinEquiv₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := hcount ψ₁ (st i).1
  rw [Finset.card_filter] at hc
  by_cases hR : (((w (ψ₁.comp (inc hEE)) i)⁻¹ l : Fin n) : ℕ) < (st i).2
  · simp only [hR, and_true]
    rw [show (∑ c, if ψ₁ = X₁.j (b ((st i).1, c)) then 1 else 0) =
        ∑ c, if X₁.j (b ((st i).1, c)) = ψ₁ then 1 else 0 from
      Finset.sum_congr rfl fun c _ => by simp only [eq_comm], hc]
    simp only [eq_comm]
  · have hR' : ¬ ((((w (ψ₁.comp (inc hEE)) i).symm l : Fin n) : ℕ) < (st i).2) := hR
    simp [hR']
end

theorem step_lift {n : ℕ} {J J₁ : Type} [Finite J₁] (p : ℕ) (prev : J → J) (prev₁ : J₁ → J₁) (res : J₁ → J)
    (hres : ∀ z, res (prev₁ z) = prev (res z)) (hsurj : Function.Surjective prev₁)
    (hinj₁ : Function.Injective prev₁) (hinj : Function.Injective prev) (hf : ∀ ψ, prev ψ ≠ ψ)
    {Λ r r' : J → Fin n → ℤ} (h : PhiModuleTheory.P.Step p prev Λ r r') :
    Relation.ReflTransGen (PhiModuleTheory.P.Step p prev₁ fun z => Λ (res z)) (fun z => r (res z)) (fun z => r' (res z)) := by
  have := Fintype.ofFinite J₁
  obtain ⟨h1, h2, ψ, ψ', x, y, hp, hxy, rfl⟩ := h
  have hne : ψ ≠ ψ' := fun e => hf ψ' (hp.trans e)
  set v := PhiModuleTheory.P.root x y
  set r' : J → Fin n → ℤ := r + Pi.single ψ v - Pi.single ψ' ((p : ℤ) • v) with hr'
  set F' := Finset.univ.filter fun z => res z = ψ'
  let R : Finset J₁ → J₁ → Fin n → ℤ := fun A z =>
    r (res z) + (if z ∈ A.image prev₁ then v else 0) - (if z ∈ A then (p : ℤ) • v else 0)
  have himg : ∀ A ⊆ F', ∀ z, z ∈ A.image prev₁ → res z = ψ := fun A hA z hz => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    rw [hres, (Finset.mem_filter.1 (hA ha)).2, hp]
  have hval : ∀ A ⊆ F', ∀ z, R A z = r (res z) ∨
      R A z = r' (res z) := by
    intro A hA z
    simp only [R, hr', Pi.add_apply, Pi.sub_apply]
    by_cases h' : res z = ψ'
    · have hz : z ∉ A.image prev₁ := fun hz => hne ((himg A hA z hz).symm.trans h')
      rw [if_neg hz, h', Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)]
      by_cases hzA : z ∈ A
      · right; rw [if_pos hzA] <;> try abel
      · left; rw [if_neg hzA] <;> try abel
    · have hzA : z ∉ A := fun hz => h' (Finset.mem_filter.1 (hA hz)).2
      rw [if_neg hzA, Pi.single_eq_of_ne h']
      by_cases hψ : res z = ψ
      · rw [hψ, Pi.single_eq_same]
        by_cases hz : z ∈ A.image prev₁
        · right; rw [if_pos hz] <;> try abel
        · left; rw [if_neg hz] <;> try abel
      · have hz : z ∉ A.image prev₁ := fun hz => hψ (himg A hA z hz)
        left; simp [hz]
  have hin : ∀ A ⊆ F', ∀ z, PhiModuleTheory.P.InP (Λ (res z)) (R A z) := fun A hA z => by
    rcases hval A hA z with e | e <;> rw [e]
    · exact h1 _
    · exact h2 _
  have h0 : R ∅ = fun z => r (res z) := by funext z; simp [R]
  have hF : R F' = fun z => r' (res z) := by
    funext z
    simp only [R, hr', Pi.add_apply, Pi.sub_apply]
    by_cases h' : res z = ψ'
    · have hz : z ∉ F'.image prev₁ := fun hz => hne ((himg F' subset_rfl z hz).symm.trans h')
      have hzF : z ∈ F' := Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩
      rw [if_neg hz, if_pos hzF, h', Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)]
      try simp
    · have hzF : z ∉ F' := fun hz => h' (Finset.mem_filter.1 hz).2
      rw [if_neg hzF, Pi.single_eq_of_ne h']
      by_cases hψ : res z = ψ
      · obtain ⟨a, rfl⟩ := hsurj z
        have ha : res a = ψ' := hinj (by rw [← hres, hψ, hp])
        have hz : prev₁ a ∈ F'.image prev₁ :=
          Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
        rw [if_pos hz, hψ, Pi.single_eq_same]
        try simp
      · have hz : z ∉ F'.image prev₁ := fun hz => hψ (himg F' subset_rfl z hz)
        rw [if_neg hz, Pi.single_eq_of_ne hψ]
        try simp
  have hstep : ∀ A ⊆ F', ∀ a ∈ F', a ∉ A →
      PhiModuleTheory.P.Step p prev₁ (fun z => Λ (res z)) (R A) (R (insert a A)) := by
    intro A hA a ha haA
    have hA' : insert a A ⊆ F' := Finset.insert_subset ha hA
    refine ⟨hin A hA, hin _ hA', prev₁ a, a, x, y, rfl, hxy, ?_⟩
    have hne' : prev₁ a ≠ a := fun e => by
      have e1 : res (prev₁ a) = ψ := by rw [hres, (Finset.mem_filter.1 ha).2, hp]
      rw [e] at e1
      exact hne (e1.symm.trans (Finset.mem_filter.1 ha).2)
    have hpa : prev₁ a ∉ A.image prev₁ := fun hz => by
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hz
      exact haA (hinj₁ e ▸ hb)
    funext z
    simp only [R, Finset.image_insert, Finset.mem_insert, Pi.add_apply, Pi.sub_apply]
    rw [Pi.single_apply, Pi.single_apply]
    by_cases hz1 : z = prev₁ a
    · have hzi : z ∉ A.image prev₁ := hz1 ▸ hpa
      have hza : z ≠ a := hz1 ▸ hne'
      rw [if_pos hz1, if_neg hza, if_pos (Or.inl hz1), if_neg hzi]
      by_cases hzA : z ∈ A
      · rw [if_pos (Or.inr hzA), if_pos hzA] <;> try abel
      · rw [if_neg (not_or.2 ⟨hza, hzA⟩), if_neg hzA] <;> try abel
    · by_cases hza : z = a
      · have hzA : z ∉ A := hza ▸ haA
        rw [if_neg hz1, if_pos hza, if_pos (Or.inl hza), if_neg hzA]
        by_cases hzi : z ∈ A.image prev₁
        · rw [if_pos (Or.inr hzi), if_pos hzi] <;> try abel
        · rw [if_neg (not_or.2 ⟨hz1, hzi⟩), if_neg hzi] <;> try abel
      · rw [if_neg hz1, if_neg hza] <;> try abel
        simp only [hz1, hza, false_or]
        try simp
  have hchain : ∀ A ⊆ F', Relation.ReflTransGen (PhiModuleTheory.P.Step p prev₁ fun z => Λ (res z)) (R ∅) (R A) := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; exact Relation.ReflTransGen.refl
    | insert a A haA ih =>
      intro hA
      have hA' : A ⊆ F' := (Finset.subset_insert a A).trans hA
      exact (ih hA').tail (hstep A hA' a (hA (Finset.mem_insert_self a A)) haA)
  rw [← h0, ← hF]
  exact hchain F' subset_rfl

theorem chain_lift {n : ℕ} {J J₁ : Type} [Finite J₁] (p : ℕ) (prev : J → J) (prev₁ : J₁ → J₁) (res : J₁ → J)
    (hres : ∀ z, res (prev₁ z) = prev (res z)) (hsurj : Function.Surjective prev₁)
    (hinj₁ : Function.Injective prev₁) (hinj : Function.Injective prev) (hf : ∀ ψ, prev ψ ≠ ψ)
    {Λ r r' : J → Fin n → ℤ} (h : Relation.ReflTransGen (PhiModuleTheory.P.Step p prev Λ) r r') :
    Relation.ReflTransGen (PhiModuleTheory.P.Step p prev₁ fun z => Λ (res z)) (fun z => r (res z)) (fun z => r' (res z)) :=
  h.lift' (fun r z => r (res z)) fun _ _ hs => step_lift p prev prev₁ res hres hsurj hinj₁ hinj hf hs

theorem prevComponent_restrict {E E₁ : PadicCoeffField p} (hEE : E ≤ E₁) (ψ₁ : SpecialFibreComponents E₁) :
    (frobeniusInvComponent ψ₁).comp (inc hEE) = frobeniusInvComponent (ψ₁.comp (inc hEE)) := AlgHom.ext fun _ => rfl

theorem injective_prevComponent {E : PadicCoeffField p} : Function.Injective (frobeniusInvComponent : SpecialFibreComponents E → SpecialFibreComponents E) := fun _ _ e =>
  AlgHom.ext fun a => (frobeniusEquiv (Fl p) p).symm.injective (congrArg (fun f : SpecialFibreComponents E => f a) e)
end ArtinAllFieldsProofs.UnramifiedDiagonalPullback
