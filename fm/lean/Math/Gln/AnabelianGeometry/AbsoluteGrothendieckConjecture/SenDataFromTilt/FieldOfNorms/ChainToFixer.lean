import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.FaithfulnessFromChain

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section

attribute [-instance] UniformSpace.Completion.instSMul

variable {p : ℕ} [Fact p.Prime]

section Gen

variable {Fx : Type} [Field Fx] [MulSemiringAction (baseGaloisGroup p) Fx]

variable (Fx) in
def fixedSubmonoidOfField (K : Subgroup (baseGaloisGroup p)) : Submonoid Fx where
  carrier := {x | isFixedBySubgroup p K x}
  one_mem' := fun g _ => smul_one g
  mul_mem' := fun {a b} ha hb g hg => by rw [smul_mul', ha g hg, hb g hg]

def smulCharOfField (K : Subgroup (baseGaloisGroup p)) (g : baseGaloisGroup p) : fixedSubmonoidOfField Fx K →* Fx where
  toFun x := g • (x : Fx)
  map_one' := by simp only [OneMemClass.coe_one, smul_one]
  map_mul' x y := by simp only [Submonoid.coe_mul, smul_mul']

def smulCompCharOfField {X : Type} [MulOneClass X] (g : baseGaloisGroup p) (c : X →* Fx) : X →* Fx :=
  (MulSemiringAction.toRingHom (baseGaloisGroup p) Fx g).toMonoidHom.comp c

theorem smulCompCharOfField_apply {X : Type} [MulOneClass X] (g : baseGaloisGroup p) (c : X →* Fx) (x : X) :
    smulCompCharOfField g c x = g • c x := rfl

theorem smulCompCharOfField_chi (K : Subgroup (baseGaloisGroup p)) (g h : baseGaloisGroup p) :
    smulCompCharOfField g (smulCharOfField (Fx := Fx) K h) = smulCharOfField K (g * h) := by
  ext x
  show g • h • (x : Fx) = (g * h) • (x : Fx)
  rw [mul_smul]

theorem smulCompCharOfField_inv {X : Type} [MulOneClass X] (g : baseGaloisGroup p) (c : X →* Fx) :
    smulCompCharOfField g⁻¹ (smulCompCharOfField g c) = c := by
  ext x
  simp only [smulCompCharOfField_apply, inv_smul_smul]

theorem faith_coreX {K A : Subgroup (baseGaloisGroup p)} {S : Finset (baseGaloisGroup p)}
    (hKA : K ≤ A) (hA0 : A ≤ cyclotomicCharKer p) (hS0 : ∀ s ∈ S, s ∈ cyclotomicCharKer p)
    (hS : ∀ g ∈ cyclotomicCharKer p, ∃ s ∈ S, s⁻¹ * g ∈ K)
    (hfaith : ∀ g ∈ cyclotomicCharKer p, g ∉ K → ∃ W : Fx, isFixedBySubgroup p K W ∧ g • W ≠ W)
    {σ : baseGaloisGroup p} (hσ0 : σ ∈ cyclotomicCharKer p) (hσA : σ ∉ A) :
    ∃ x : Fx, isFixedBySubgroup p A x ∧ σ • x ≠ x := by
  classical
  have heq : ∀ g ∈ cyclotomicCharKer p, ∀ g' ∈ cyclotomicCharKer p,
      smulCharOfField (Fx := Fx) K g = smulCharOfField K g' → g⁻¹ * g' ∈ K := by
    intro g hg g' hg' he
    by_contra hn
    obtain ⟨W, hW, hne⟩ := hfaith _ ((cyclotomicCharKer p).mul_mem ((cyclotomicCharKer p).inv_mem hg) hg') hn
    have h1 : g • W = g' • W :=
      congrArg (fun c : fixedSubmonoidOfField Fx K →* Fx => c (⟨W, hW⟩ : fixedSubmonoidOfField Fx K)) he
    apply hne
    rw [mul_smul, ← h1, inv_smul_smul]
  have heq' : ∀ g g', g⁻¹ * g' ∈ K → smulCharOfField (Fx := Fx) K g = smulCharOfField K g' := by
    intro g g' hk
    ext x
    show g • (x : Fx) = g' • (x : Fx)
    have : g' = g * (g⁻¹ * g') := by group
    rw [this, mul_smul, x.2 _ hk]
  set X := (S.filter (· ∈ A)).image (smulCharOfField (Fx := Fx) K) with hXdef
  have hmapX : ∀ h ∈ A, ∀ c ∈ X, smulCompCharOfField h c ∈ X := by
    intro h hh c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hc
    rw [Finset.mem_filter] at hs
    rw [smulCompCharOfField_chi]
    obtain ⟨s'', hs'', hk⟩ := hS (h * s) ((cyclotomicCharKer p).mul_mem (hA0 hh) (hA0 hs.2))
    refine Finset.mem_image.2 ⟨s'', Finset.mem_filter.2 ⟨hs'', ?_⟩, heq' _ _ hk⟩
    have : s'' = h * s * (s''⁻¹ * (h * s))⁻¹ := by group
    rw [this]
    exact A.mul_mem (A.mul_mem hh hs.2) (A.inv_mem (hKA hk))
  have hfixA : ∀ y : fixedSubmonoidOfField Fx K, isFixedBySubgroup p A (∑ c ∈ X, c y) := by
    intro y h hh
    rw [Finset.smul_sum]
    refine Finset.sum_nbij' (smulCompCharOfField h) (smulCompCharOfField h⁻¹) (hmapX h hh)
      (hmapX _ (A.inv_mem hh)) (fun c _ => smulCompCharOfField_inv h c) (fun c _ => ?_) (fun c _ => rfl)
    simpa using smulCompCharOfField_inv h⁻¹ c
  by_contra hcon
  push Not at hcon
  have hT : ∀ y : fixedSubmonoidOfField Fx K, σ • (∑ c ∈ X, c y) = ∑ c ∈ X, c y :=
    fun y => hcon _ (hfixA y)
  set Y := X.image (smulCompCharOfField σ) with hYdef
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro c hcX hcY
    obtain ⟨c', hc', hc'e⟩ := Finset.mem_image.1 hcY
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hcX
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hc'
    rw [Finset.mem_filter] at hs hs'
    rw [smulCompCharOfField_chi] at hc'e
    have hk := heq _ (hS0 _ hs.1) _ ((cyclotomicCharKer p).mul_mem hσ0 (hS0 _ hs'.1)) hc'e.symm
    apply hσA
    have : σ = s * (s⁻¹ * (σ * s')) * s'⁻¹ := by group
    rw [this]
    exact A.mul_mem (A.mul_mem hs.2 (hKA hk)) (A.inv_mem hs'.2)
  have hinj : Set.InjOn (smulCompCharOfField (Fx := Fx) (X := fixedSubmonoidOfField Fx K) σ) X := by
    intro c _ c' _ he
    rw [← smulCompCharOfField_inv σ c, he, smulCompCharOfField_inv]
  have hY : ∀ y : fixedSubmonoidOfField Fx K, ∑ c ∈ Y, c y = ∑ c ∈ X, c y := by
    intro y
    rw [hYdef, Finset.sum_image hinj, ← hT y, Finset.smul_sum]
    rfl
  obtain ⟨s0, hs0, hs0k⟩ := hS 1 (cyclotomicCharKer p).one_mem
  have hs0A : s0 ∈ A := by
    have := A.inv_mem (hKA hs0k)
    simpa using this
  have hX0 : smulCharOfField K s0 ∈ X := Finset.mem_image.2 ⟨s0, Finset.mem_filter.2 ⟨hs0, hs0A⟩, rfl⟩
  have hli := linearIndependent_monoidHom (fixedSubmonoidOfField Fx K) Fx
  rw [linearIndependent_iff'] at hli
  have := hli (X ∪ Y) (fun c => if c ∈ X then (-1 : Fx) else 1) ?_ _
    (Finset.mem_union_left _ hX0)
  · simp [hX0] at this
  · funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_union hdisj]
    have e1 : ∑ c ∈ X, (if c ∈ X then (-1 : Fx) else 1) * c y = -∑ c ∈ X, c y := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun c hc => by rw [if_pos hc, neg_one_mul])
    have e2 : ∑ c ∈ Y, (if c ∈ X then (-1 : Fx) else 1) * c y = ∑ c ∈ Y, c y :=
      Finset.sum_congr rfl (fun c hc => by rw [if_neg (Finset.disjoint_right.1 hdisj hc), one_mul])
    rw [e1, e2, hY y, neg_add_cancel]

end Gen

variable (p) in
def existsChainToFixer : Prop :=
  ∀ H1 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) →
    ∃ (M : Set ℂ_[p]) (k : ℕ) (H : ℕ → Subgroup (baseGaloisGroup p)) (σ : ℕ → baseGaloisGroup p) (m : ℕ → ℕ),
      H 0 = cyclotomicCharKer p ∧ H k ≤ H1 ∧
      (∀ g, g ∈ H k ↔ g ∈ cyclotomicCharKer p ∧ ∀ y ∈ M, g • y = y) ∧
      ∀ i < k, (m i).Prime ∧ isCyclicQuotientBy p (H i) (H (i + 1)) (σ i) (m i) ∧ σ i ∉ H (i + 1)

theorem chainC_of (h : existsChainToFixer p) : existsPrimeIndexChain p := by
  intro H1 hH1
  obtain ⟨M, k, H, σ, m, h0, hk, hM, hst⟩ := h H1 hH1
  refine ⟨k, H, σ, m, h0, hk, fun i hi => ⟨(hst i hi).1, (hst i hi).2.1, ?_⟩⟩
  have hc : ∀ i < k, isCyclicQuotientBy p (H i) (H (i + 1)) (σ i) (m i) := fun i hi => (hst i hi).2.1
  have hanti := le_of_isCyclicQuotientBy_chain hc
  have hle0 : ∀ j ≤ k, H j ≤ cyclotomicCharKer p := fun j hj => by
    rw [← h0]; exact hanti 0 j (Nat.zero_le _) hj
  obtain ⟨S, hS0, hS⟩ := chain_reps hc k le_rfl
  rw [h0] at hS0 hS
  have hfaith : ∀ g ∈ cyclotomicCharKer p, g ∉ H k →
      ∃ W : ℂ_[p], isFixedBySubgroup p (H k) W ∧ g • W ≠ W := by
    intro g hg hgk
    have : ¬ ∀ y ∈ M, g • y = y := fun hall => hgk ((hM g).2 ⟨hg, hall⟩)
    push Not at this
    obtain ⟨y, hyM, hy⟩ := this
    exact ⟨y, fun τ hτ => ((hM τ).1 hτ).2 y hyM, hy⟩
  have hσ0 : σ i ∈ cyclotomicCharKer p := hle0 i hi.le (hst i hi).2.1.2.1
  exact faith_coreX (hanti (i + 1) k hi le_rfl) (hle0 (i + 1) hi) hS0 hS hfaith hσ0
    (hst i hi).2.2

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
