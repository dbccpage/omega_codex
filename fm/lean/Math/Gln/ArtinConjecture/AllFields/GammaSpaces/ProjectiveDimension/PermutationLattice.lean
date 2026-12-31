import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.Koszul
import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.PrimePowerGroups
open CategoryTheory Limits Finset
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension

variable {k : Type} [Field k] {X Λ G : Type} [Fintype X] [CommGroup Λ] [Group G] (V : Type) [AddCommGroup V] [Module k V] {t : X → Λ}

lemma exists_deg (ht : Function.Bijective fun m : X → ℤ => ∏ x, t x ^ m x) (z : X) :
    ∃ d : Λ → ℤ, (∀ v, d (v * t z) = d v + 1) ∧ ∀ x ≠ z, ∀ v, d (v * t x) = d v := by
  classical
  let e := Equiv.ofBijective _ ht
  have this (v x) : e.symm (v * t x) = e.symm v + Pi.single x 1 := by
    obtain ⟨m, rfl⟩ := e.surjective v
    rw [e.symm_apply_apply, e.symm_apply_eq]
    simp [e, zpow_add, prod_mul_distrib, Pi.single_apply, -mul_ite]
  exact ⟨(e.symm · z), by simp [this], fun x h => by simp [this, h]⟩

variable (k) in
def dif (a : Λ) : (Λ → V) →ₗ[k] Λ → V := LinearMap.funLeft k V (· * a) - .id

@[simp] lemma dif_apply (a : Λ) (h v) : dif k V a h v = h (v * a) - h v := rfl

lemma isKoszul_dif (ht : Function.Bijective fun m : X → ℤ => ∏ x, t x ^ m x) : IsKoszul fun x => dif k V (t x) := by
  refine ⟨fun x z h => funext fun v => by simp only [dif_apply, mul_right_comm v (t x)]; abel, fun z => ?_⟩
  obtain ⟨d, d1, d2⟩ := exists_deg ht z
  obtain ⟨S, hS⟩ : ∃ S : ℤ → (ℤ → V) →ₗ[k] V, ∀ n f, S (n + 1) f - S n f = f n := by
    refine ⟨fun n => ∑ i ∈ Ico 0 n, LinearMap.proj i - ∑ i ∈ Ico n 0, LinearMap.proj i, fun n f => ?_⟩
    rcases le_or_gt 0 n with h | h
    · simp [← insert_Ico_right_eq_Ico_add_one h, Ico_eq_empty_of_le h, Ico_eq_empty_of_le (show 0 ≤ n + 1 by omega)]
    · simp [← insert_Ico_add_one_left_eq_Ico h, Ico_eq_empty_of_le h.le, Ico_eq_empty_of_le (show n + 1 ≤ 0 by omega)]
  obtain ⟨J, hJ⟩ : ∃ J : (Λ → V) →ₗ[k] Λ → V, ∀ h v, J h v = S (d v) fun n => h (v * t z ^ (n - d v)) :=
    ⟨LinearMap.pi fun v => S (d v) ∘ₗ LinearMap.funLeft k V fun n => v * t z ^ (n - d v), fun _ _ => rfl⟩
  refine ⟨J, fun h => funext fun v => ?_, fun x hx h e => funext fun v => ?_⟩
  · have this (n) : v * t z * t z ^ (n - (d v + 1)) = v * t z ^ (n - d v) := by group
    simp [hJ, d1, this, hS]
  · have this (w) : h (v * t x * w) = h (v * w) := by rw [mul_right_comm]; exact sub_eq_zero.1 (congrFun e _)
    simp [hJ, d2 x hx, this]

theorem hasInjectiveDimensionLT_of_higman [Fintype G] (φ : G →* MulAut Λ) (ht : Function.Bijective fun m : X → ℤ => ∏ x, t x ^ m x)
    (hφ : ∀ g x, ∃ y, φ g (t x) = t y) (Z : RepresentationDiagram k (Λ ⋊[φ] G)) (h : HigmanCondition₂ (MonoidHom.comp (rho Z) SemidirectProduct.inr)) :
    HasInjectiveDimensionLT Z (Fintype.card X + 1) := by
  have inj : Function.Injective t := fun x z e => by
    by_contra h
    obtain ⟨d, d1, d2⟩ := exists_deg ht z
    have := d2 x h 1
    rw [e, d1] at this
    omega
  choose σ hσ using hφ
  obtain ⟨_, hX⟩ : ∃ _ : MulAction (Λ ⋊[φ] G) X, ∀ (γ : Λ ⋊[φ] G) x, t (γ • x) = φ γ.right (t x) :=
    ⟨{ smul γ := σ γ.right
       one_smul x := inj (show t (σ _ x) = _ by simp [← hσ])
       mul_smul a b x := inj (show t (σ _ x) = t (σ _ (σ _ x)) by simp [← hσ]) }, fun _ _ => (hσ _ _).symm⟩
  obtain ⟨_, hΛ⟩ : ∃ _ : MulAction (Λ ⋊[φ] G) Λ, ∀ (γ : Λ ⋊[φ] G) (v : Λ), γ • v = γ.left * φ γ.right v :=
    ⟨{ smul γ v := γ.left * φ γ.right v
       one_smul v := show 1 * φ 1 v = v by simp
       mul_smul a b v := congrArg SemidirectProduct.left (mul_assoc a b ⟨v, 1⟩) }, fun _ _ => rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation k (Λ ⋊[φ] G) (Λ → und Z), ∀ γ h v, ρ γ h v = rho Z γ (h (γ⁻¹ • v)) :=
    ⟨{ toFun γ := (rho Z γ).compLeft _ ∘ₗ LinearMap.funLeft k _ (γ⁻¹ • ·)
       map_one' := LinearMap.ext fun _ => funext fun _ => by simp
       map_mul' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [mul_smul] }, fun _ _ _ => rfl⟩
  refine (isKoszul_dif (und Z) ht).injDim ρ ?_ (fun γ x h => funext fun v => ?_) Z (LinearMap.pi fun _ => .id)
    (fun γ v => funext fun _ => by simp [hρ]) (fun a b e => congrFun e 1) fun h => ⟨fun e => ⟨h 1, funext fun v => ?_⟩, ?_⟩
  · obtain ⟨θ, hθ⟩ := h
    obtain ⟨μ, hμ⟩ : ∃ μ : (Λ ⋊[φ] G → Λ → und Z) →ₗ[k] Λ → und Z, ∀ H v, μ H v = ∑ g, rho Z ⟨v, g⟩ (θ (rho Z ⟨v, g⟩⁻¹ (H ⟨v, g⟩ v))) :=
      ⟨LinearMap.pi fun v => ∑ g, rho Z ⟨v, g⟩ ∘ₗ θ ∘ₗ rho Z ⟨v, g⟩⁻¹ ∘ₗ LinearMap.proj (φ := fun _ => und Z) v ∘ₗ
        LinearMap.proj (φ := fun _ => Λ → und Z) ⟨v, g⟩, fun H v => by rw [LinearMap.pi_apply, LinearMap.sum_apply]; rfl⟩
    refine ⟨μ, fun h => funext fun v => ?_, fun γ H => funext fun v => ?_⟩
    · simpa [hμ] using congrArg (rho Z (.inl v)) (hθ (rho Z (.inl v)⁻¹ (h v)))
    · obtain ⟨v, rfl⟩ := MulAction.surjective γ v
      simp only [hμ, hρ, map_sum, inv_smul_smul]
      refine (Fintype.sum_equiv (Equiv.mulLeft γ.right) _ _ fun g => ?_).symm
      rw [show (⟨γ • v, Equiv.mulLeft γ.right g⟩ : Λ ⋊[φ] G) = γ * ⟨v, g⟩ by rw [hΛ]; rfl]
      generalize (⟨v, g⟩ : Λ ⋊[φ] G) = a
      simp
  · simp only [dif_apply, hρ, map_sub, hΛ, hX, map_mul, mul_assoc]
  · let H : Subgroup Λ :=
      { carrier := {a | ∀ v, h (v * a) = h v}
        one_mem' := by simp
        mul_mem' ha hb v := by rw [← mul_assoc, hb, ha]
        inv_mem' ha v := by rw [← ha, inv_mul_cancel_right] }
    have : v ∈ H := by
      obtain ⟨m, rfl⟩ := ht.2 v
      exact prod_mem fun x _ => H.zpow_mem (fun v => sub_eq_zero.1 (congrFun (e x) v)) _
    simpa using (this 1).symm
  · rintro ⟨v, rfl⟩ x; ext; simp

variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] {V} {Γ : Type} [Group Γ]

lemma higmanCondition_iff_fixed_eq_norm (ρ : Representation k Γ V) [Fintype G] (u : G →* Γ) {g : G} (gen : ∀ x, x ∈ Subgroup.zpowers g) :
    HigmanCondition₂ (MonoidHom.comp ρ u) ↔ ∀ a, ρ.linHom ρ (u g) a = a → ∃ θ, (∑ j ∈ range (orderOf g), ρ.linHom ρ (u g) ^ j) θ = a := by
  have nm : ∑ j ∈ range (orderOf g), ρ.linHom ρ (u g) ^ j = ∑ γ, ρ.linHom ρ (u γ) := by simp [sum_cyclic gen]
  rw [nm]
  refine ⟨fun ⟨θ, h⟩ a ha => ⟨a ∘ₗ θ, LinearMap.ext fun v => ?_⟩, fun h => ?_⟩
  · have h1 (γ) : ρ.linHom ρ (u γ) a = a := by
      obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (gen γ)
      simp only [map_pow, Module.End.pow_apply, Function.iterate_fixed ha]
    have h2 (γ v) : ρ (u γ) (a v) = a (ρ (u γ) v) := by simpa using LinearMap.congr_fun (h1 γ) (ρ (u γ) v)
    simpa [h2] using congrArg a (h v)
  · obtain ⟨θ, h⟩ := h .id (by ext; simp)
    exact ⟨θ, fun v => by simpa using LinearMap.congr_fun h v⟩

lemma norm_of_norm (s : Module.End k V) (n : ℕ) (h : ∀ a, (s ^ p ^ n) a = a → ∃ b, (∑ j ∈ range p, (s ^ p ^ n) ^ j) b = a) (a) (ha : s a = a) :
    ∃ b, (∑ j ∈ range (p ^ (n + 1)), s ^ j) b = a := by
  have e := geom_eq (p := p) k (s ^ p ^ n) 1
  rw [pow_one, ← sub_one_pow k, ← pow_mul] at e
  have h (a) (ha : ((s - 1) ^ p ^ n) a = 0) := e ▸ h a (by rw [sub_one_pow k] at ha; exact sub_eq_zero.1 ha)
  have ha : (s - 1) a = 0 := sub_eq_zero.2 ha
  rw [geom_eq k, pow_succ p]
  generalize s - 1 = T at h ha
  have h1 : 0 < p ^ n := Nat.pos_of_neZero _
  have h2 : p ^ n * 2 ≤ p ^ n * p := Nat.mul_le_mul_left _ hp.out.two_le
  rw [Nat.mul_sub_one] at h
  generalize p ^ n * p = q at *
  generalize p ^ n = m at *
  have c (i j l) (e : i + j = l) (x) : (T ^ i) ((T ^ j) x) = (T ^ l) x := by rw [← e, pow_add]; rfl
  rw [← pow_one T] at ha
  obtain ⟨b, rfl⟩ := h a (by rw [← c (m - 1) 1 m (by omega), ha, map_zero])
  obtain ⟨z, hz⟩ := h ((T ^ (q - 2 * m + 1)) b) (by rw [c _ _ (1 + (q - m)) (by omega), ← c _ _ _ rfl, ha])
  exact ⟨z, by rw [← c (m - 1) (q - m) _ (by omega), hz, c _ _ (q - m) (by omega)]⟩

instance finite_zpowers_inr [Finite G] (φ : G →* MulAut Λ) (g : G) : Finite (Subgroup.zpowers (SemidirectProduct.inr g : Λ ⋊[φ] G)) :=
  (MonoidHom.isOfFinOrder _ (isOfFinOrder_of_finite g)).finite_zpowers

lemma higmanCondition_of_projective_restriction [Fintype G] (u : G →* Γ) (Z : RepresentationDiagram k Γ) (h : Projective (u.toFunctor ⋙ Z)) : HigmanCondition₂ (MonoidHom.comp (rho Z) u) :=
  (projective_iff_higman (Z := u.toFunctor ⋙ Z)).1 h

lemma higmanCondition_of_projective_cyclic [Fintype G] (u : G →* Γ) {g : G} (gen : ∀ x, x ∈ Subgroup.zpowers g) {n : ℕ} (ord : orderOf g = p ^ n)
    (hu : Function.Injective u) (Z : RepresentationDiagram k Γ) (c : Γ) (hc : c = u (g ^ p ^ (n - 1))) (h : Projective (cyc c ⋙ Z)) :
    HigmanCondition₂ (MonoidHom.comp (rho Z) u) := by
  rw [higmanCondition_iff_fixed_eq_norm _ _ gen, ord]
  rcases n with _ | n
  · simp
  rw [Nat.add_sub_cancel] at hc
  have : Fintype (Subgroup.zpowers c) := @Fintype.ofFinite _ (hc ▸ u.isOfFinOrder (isOfFinOrder_of_finite _) : IsOfFinOrder c).finite_zpowers
  have H := (higmanCondition_iff_fixed_eq_norm (rho Z) (Subgroup.zpowers c).subtype (g := ⟨c, Subgroup.mem_zpowers c⟩)
    fun ⟨_, m, e⟩ => ⟨m, Subtype.ext e⟩).1 (higmanCondition_of_projective_restriction _ Z h)
  have oc : orderOf c = p := by
    rw [hc, orderOf_injective _ hu, orderOf_pow_of_dvd (NeZero.ne _) (by rw [ord]; exact pow_dvd_pow p n.le_succ), ord,
      pow_succ, Nat.mul_div_cancel_left _ (Nat.pos_of_neZero _)]
  rw [Subgroup.orderOf_mk, oc, show (Subgroup.zpowers c).subtype ⟨c, Subgroup.mem_zpowers c⟩ = _ from hc, map_pow, map_pow] at H
  exact norm_of_norm _ n H

theorem injDim_of_cyc {n : ℕ} (φ : Multiplicative (ZMod (p ^ n)) →* MulAut Λ) (ht : Function.Bijective fun m : X → ℤ => ∏ x, t x ^ m x)
    (hφ : ∀ g x, ∃ y, φ g (t x) = t y) (Z : RepresentationDiagram k (Λ ⋊[φ] _))
    (h : Projective (cyc (SemidirectProduct.inr (.ofAdd ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)))) ⋙ Z)) :
    HasInjectiveDimensionLT Z (Fintype.card X + 1) := by
  refine hasInjectiveDimensionLT_of_higman φ ht hφ Z ?_
  obtain ⟨g, pw, ord⟩ : ∃ g : Multiplicative (ZMod (p ^ n)), (∀ m : ℕ, .ofAdd (m : ZMod (p ^ n)) = g ^ m) ∧ orderOf g = p ^ n :=
    ⟨.ofAdd 1, fun m => by rw [← ofAdd_nsmul, nsmul_one], by simp⟩
  exact higmanCondition_of_projective_cyclic (p := p) (g := g) SemidirectProduct.inr (fun x => ⟨(x.toAdd.val : ℕ), by simp only [zpow_natCast, ← pw]; simp⟩) ord
    SemidirectProduct.inr_injective Z _ (congrArg _ (pw _)) h

end ArtinAllFields.GammaSpaceModel.FiniteProjectiveDimension
