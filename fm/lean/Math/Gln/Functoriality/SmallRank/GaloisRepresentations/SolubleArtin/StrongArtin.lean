import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.MonomialObjects
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.Parts.Part01
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.GaloisBrauerInduction
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PointCharacters
section
open scoped Classical
open SymmetricPowerDeduction SymmetricPowerDeduction.GlobalParameters₂ MulAction WeilDeligneTheory.Br
noncomputable section
namespace SolubleTowers.MonomialStrongArtin
variable {Γ : Type} [Group Γ]

def PP (A : Subgroup Γ) [Fintype A] (l : A →* ℂˣ) : (Γ → ℂ) →+ (Γ → ℂ) :=
  AddMonoidHom.mk' (fun f g => (Nat.card A : ℂ)⁻¹ * ∑ a : A, (((l a)⁻¹ : ℂˣ) : ℂ) * f (g * a)) fun a b => by
    funext g; simp [mul_add, Finset.sum_add_distrib]
section
variable {A : Subgroup Γ} [Fintype A] {l : A →* ℂˣ}
lemma isotypicProjection_apply (f : Γ → ℂ) (g : Γ) :
    PP A l f g = (Nat.card A : ℂ)⁻¹ * ∑ a : A, (((l a)⁻¹ : ℂˣ) : ℂ) * f (g * a) := rfl
lemma isotypicProjection_mul_right (f : Γ → ℂ) (g : Γ) (a : A) : PP A l f (g * a) = l a * PP A l f g := by
  rw [isotypicProjection_apply, isotypicProjection_apply, mul_left_comm, Finset.mul_sum _ _ (l a : ℂ), ← Equiv.sum_comp (Equiv.mulLeft a)
    fun b => (l a : ℂ) * ((((l b)⁻¹ : ℂˣ) : ℂ) * f (g * b))]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [mul_assoc, mul_comm (l b : ℂ)⁻¹]
lemma PP_eq_self_of_equivariant (f : Γ → ℂ) (h : ∀ g (a : A), f (g * a) = l a * f g) : PP A l f = f := by
  funext g
  have : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [isotypicProjection_apply, h, this]
lemma extendByZero_mul_left₂ {K : Subgroup Γ} (χ : K →* ℂˣ) (k : K) (y : Γ) : extendCharacterByZero K χ (k * y) = χ k * extendCharacterByZero K χ y := by
  by_cases h : y ∈ K
  · rw [extendCharacterByZero, extendCharacterByZero, dif_pos h, dif_pos (K.mul_mem k.2 h), ← Units.val_mul, ← map_mul]; rfl
  · rw [extendCharacterByZero, extendCharacterByZero, dif_neg h, dif_neg (by rwa [K.mul_mem_cancel_left k.2]), mul_zero]

lemma isotypicProjection_extendByZero [Finite Γ] [A.Normal] (hl : ∀ x (a b : A), (b : Γ) = x⁻¹ * a * x → l b = l a)
    (K : Subgroup Γ) (χ : K →* ℂˣ) : PP A l (extendCharacterByZero K χ) = 0 ∨ ∃ ψ : ↥(K ⊔ A) →* ℂˣ, ∀ y,
      PP A l (extendCharacterByZero K χ) y * Nat.card ↥(K ⊔ A) = Nat.card K * extendCharacterByZero _ ψ y := by
  set F := PP A l (extendCharacterByZero K χ) with hF
  have h1 : ∀ (k : K) y, F (k * y) = χ k * F y := fun k y => by
    simp only [hF, isotypicProjection_apply, mul_assoc, extendByZero_mul_left₂, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∀ (a : A) y, F (a * y) = l a * F y := fun a y => by
    have ha : y⁻¹ * a * y ∈ A := by simpa using ‹A.Normal›.conj_mem a a.2 y⁻¹
    rw [← hl y a ⟨_, ha⟩ rfl, ← isotypicProjection_mul_right]; congr 1; simp [mul_assoc]
  have dec : ∀ y ∈ K ⊔ A, ∃ (k : K) (a : A), y = k * a := fun y hy => by
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hy
    obtain ⟨k, hk, a, ha, rfl⟩ := hy
    exact ⟨⟨k, hk⟩, ⟨a, ha⟩, rfl⟩
  have h3 : ∀ y ∈ K ⊔ A, ∀ z, F (y * z) * F 1 = F y * F z := fun y hy z => by
    obtain ⟨k, a, rfl⟩ := dec y hy
    have := h2 a 1
    rw [mul_one] at this
    rw [mul_assoc, h1, h1, h2, this]; ring
  have h4 : ∀ y ∉ K ⊔ A, F y = 0 := fun y hy => by
    rw [hF, isotypicProjection_apply, Finset.sum_eq_zero fun a _ => ?_, mul_zero]
    rw [extendCharacterByZero, dif_neg fun e => hy ?_, mul_zero]
    exact ((K ⊔ A).mul_mem_cancel_right (Subgroup.mem_sup_right a.2)).1 (Subgroup.mem_sup_left e)
  by_cases h0 : F 1 = 0
  · refine .inl (funext fun y => ?_)
    by_cases hy : y ∈ K ⊔ A
    · obtain ⟨k, a, rfl⟩ := dec y hy
      have := h2 a 1
      rw [mul_one] at this
      rw [h1, this, h0]; simp
    · exact h4 y hy
  let ψ : ↥(K ⊔ A) →* ℂ := ⟨⟨fun y => F y / F 1, div_self h0⟩, fun y z => by
    show F (y * z) / F 1 = F y / F 1 * (F z / F 1)
    field_simp; exact h3 y y.2 z⟩
  refine .inr ⟨ψ.toHomUnits, fun y => ?_⟩
  have hc : F 1 * Nat.card ↥(K ⊔ A) = Nat.card K := by
    have e1 : F 1 = (Nat.card A : ℂ)⁻¹ * Nat.card (K.subgroupOf A) := by
      rw [hF, isotypicProjection_apply, Finset.sum_congr rfl (g := fun a : A => if a ∈ K.subgroupOf A then 1 else 0) fun a _ => ?_]
      · simp [Fintype.card_subtype]
      · by_cases ha : (a : Γ) ∈ K
        · have e : (χ ⟨a, ha⟩ : ℂ) = l a := mul_right_cancel₀ h0 ((h1 ⟨a, ha⟩ 1).symm.trans (h2 a 1))
          rw [one_mul, extendCharacterByZero, dif_pos ha, e, if_pos (Subgroup.mem_subgroupOf.2 ha)]; simp
        · rw [one_mul, extendCharacterByZero, dif_neg ha, if_neg (by rwa [Subgroup.mem_subgroupOf])]; simp
    have e2 : Nat.card (K.subgroupOf A) = Nat.card (A.subgroupOf K) := Nat.card_congr
      ⟨fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩, fun a => ⟨⟨a.1.1, a.2⟩, a.1.2⟩, fun _ => rfl, fun _ => rfl⟩
    have e3 := (A.subgroupOf K).card_mul_index
    have e4 := (A.subgroupOf (K ⊔ A)).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv] at e4
    have e5 : (A.subgroupOf (K ⊔ A)).index = (A.subgroupOf K).index := Subgroup.relIndex_sup_right K A
    have hA : (Nat.card A : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    rw [e1, e2, ← e3, ← e4, e5]; push_cast; field_simp
  by_cases hy : y ∈ K ⊔ A
  · rw [extendCharacterByZero, dif_pos hy, ← hc]
    show _ = _ * (F y / F 1)
    field_simp
  · rw [h4 y hy, extendCharacterByZero, dif_neg hy]; simp

lemma PP_mem_MonP_of_mem_Mon [Finite Γ] [A.Normal] (hl : ∀ x (a b : A), (b : Γ) = x⁻¹ * a * x → l b = l a)
    {f : Γ → ℂ} (hf : f ∈ Mon Γ) : PP A l f ∈ MonomialCharacterSpan Γ (A ≤ ·) := by
  have := Fintype.ofFinite Γ
  refine (AddSubgroup.closure_le ((MonomialCharacterSpan Γ (A ≤ ·)).comap (PP A l))).2 ?_ hf
  rintro _ ⟨K, χ, -, rfl⟩
  show PP A l _ ∈ MonomialCharacterSpan Γ (A ≤ ·)
  have hK : (Nat.card K : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have key : ∀ g, PP A l (indChar K χ) g * Nat.card K = ∑ x, PP A l (extendCharacterByZero K χ) (x⁻¹ * g * x) := fun g => by
    have e : ∀ g, indChar K χ g * Nat.card K = ∑ x, extendCharacterByZero K χ (x⁻¹ * g * x) := fun g =>
      (cs_mul K (extendCharacterByZero K χ) (fun h hh y => extendCharacterByZero_conj χ hh y) g).trans (finsum_eq_sum_of_fintype _)
    simp only [isotypicProjection_apply, ← Finset.mul_sum]
    rw [mul_assoc, Finset.sum_mul]
    simp only [mul_assoc _ _ (Nat.card K : ℂ), e, Finset.mul_sum _ _ (((l _)⁻¹ : ℂˣ) : ℂ)]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Fintype.sum_equiv (MulAut.conjNormal x⁻¹ : MulAut A).toEquiv _ _ fun a => ?_
    have : l ((MulAut.conjNormal x⁻¹ : MulAut A).toEquiv a) = l a := hl x _ _ (by simp)
    rw [this]; congr 2; simp [mul_assoc]
  rcases isotypicProjection_extendByZero hl K χ with h | ⟨ψ, h⟩
  · convert AddSubgroup.zero_mem _
    funext g
    simpa [h, hK] using key g
  · refine AddSubgroup.subset_closure ⟨K ⊔ A, ψ, le_sup_right, funext fun g => ?_⟩
    have hL : (Nat.card ↥(K ⊔ A) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    have e : indChar _ ψ g * Nat.card ↥(K ⊔ A) = ∑ x, extendCharacterByZero _ ψ (x⁻¹ * g * x) :=
      (cs_mul _ (extendCharacterByZero _ ψ) (fun h hh y => extendCharacterByZero_conj ψ hh y) g).trans (finsum_eq_sum_of_fintype _)
    refine mul_right_cancel₀ hK (mul_right_cancel₀ hL ?_)
    rw [key, Finset.sum_mul, mul_right_comm, e, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [h, mul_comm]
end

lemma ind_mem' [Finite Γ] (A H : Subgroup Γ) (hA : A ≤ H) (F : Γ → ℂ) (h0 : ∀ g ∉ H, F g = 0)
    (h : (fun g : H => F g) ∈ MonomialCharacterSpan H (A.subgroupOf H ≤ ·)) : cs H F ∈ MonomialCharacterSpan Γ (A ≤ ·) := by
  have := Fintype.ofFinite Γ
  let Φ : (H → ℂ) →+ (Γ → ℂ) := AddMonoidHom.mk' (fun f => cs H (ex H f)) fun a b => by
    funext g
    simp only [cs, finsum_eq_sum_of_fintype, Pi.add_apply, ← Finset.sum_add_distrib, ex]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have h1 : MonomialCharacterSpan H (A.subgroupOf H ≤ ·) ≤ (MonomialCharacterSpan Γ (A ≤ ·)).comap Φ := (AddSubgroup.closure_le _).2 (by
    rintro _ ⟨K, χ, hK, rfl⟩
    obtain ⟨χ', e⟩ := ind_trans H K χ
    exact AddSubgroup.subset_closure ⟨_, χ', fun a ha => ⟨⟨a, hA ha⟩, hK ha, rfl⟩, e⟩)
  have : F = ex H fun g : H => F g := funext fun g => by
    by_cases hg : g ∈ H <;> simp [ex, hg, h0]
  rw [this]; exact h1 h

attribute [local instance] act
theorem tr_mem' [Finite Γ] {d : ℕ} (A : Subgroup Γ) [A.Normal] (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (σ : Γ → Matrix (Fin d) (Fin d) ℂ) (hσ : ∀ a b, σ (a * b) = σ a * σ b) :
    (fun g => (σ g).trace) ∈ MonomialCharacterSpan Γ (A ≤ ·) := by
  have := Fintype.ofFinite A
  obtain ⟨hf, hs⟩ := finsum_isotypicProjector (σ := σ) hc
  have := Fintype.ofFinite (A →* ℂˣ)
  have hm : ∀ l : A →* ℂˣ, ∀ a, ∀ b ∈ stabilizer Γ l,
      σ (a * b) * pr A σ l = σ a * pr A σ l * (σ b * pr A σ l) := fun l a b hb => by
    have := isotypicProjector_conj hσ l b
    rw [mem_stabilizer_iff.1 hb] at this
    rw [mul_assoc, ← mul_assoc (pr A σ l), ← this, mul_assoc, isotypicProjector_mul_isotypicProjector hσ, if_pos rfl, hσ, mul_assoc]
  have := orbit_mem (MonomialCharacterSpan Γ (A ≤ ·)) (fun (l : A →* ℂˣ) g => (σ g * pr A σ l).trace) (fun x l g => by
    rw [← tr_conj hσ, isotypicProjector_conj hσ l x, mul_assoc (pr _ _ _), ← hσ, mul_inv_cancel, isotypicProjector_mul_one hσ]) fun l => ?_
  · convert this using 1
    funext g
    rw [finsum_eq_sum_of_fintype] at hs ⊢
    rw [← Matrix.trace_sum, ← Finset.mul_sum, hs, ← hσ, mul_one]
  have hee : pr A σ l * pr A σ l = pr A σ l := by rw [isotypicProjector_mul_isotypicProjector hσ, if_pos rfl]
  have hA : A ≤ stabilizer Γ l := fun a ha => by
    rw [mem_stabilizer_iff]; ext b
    rw [act_apply]; congr 2
    ext; simp [mul_assoc, ← hc a ha b b.2]
  refine ind_mem' _ _ hA _ (fun g hg => ?_) ?_
  · rw [← hee, ← mul_assoc, isotypicProjector_conj hσ, mul_assoc, Matrix.trace_mul_comm, mul_assoc, isotypicProjector_mul_isotypicProjector hσ,
      if_neg fun e => hg e.symm]; simp
  have := Fintype.ofFinite (A.subgroupOf (stabilizer Γ l))
  let l' := l.comp (Subgroup.subgroupOfEquivOfLe hA).toMonoidHom
  have := PP_mem_MonP_of_mem_Mon (l := l') (fun x a b e => by
    have := act_apply x.1 l ⟨a.1.1, a.2⟩
    rw [mem_stabilizer_iff.1 x.2] at this
    refine Eq.trans ?_ this.symm
    show l _ = l _
    congr 1; ext; simpa using congrArg Subtype.val e)
    (tr_mem _ (stabilizer Γ l) rfl (fun g => σ g * pr A σ l) fun a b => hm l a b b.2)
  rwa [PP_eq_self_of_equivariant _ fun g a => ?_] at this
  rw [Subgroup.coe_mul, hσ, mul_assoc, mul_isotypicProjector hσ l ⟨a.1.1, a.2⟩, mul_smul_comm, Matrix.trace_smul]
  rfl
end SolubleTowers.MonomialStrongArtin
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
def CommOn {F : Fld} {n : ℕ} (M : Fld) (ρ : Gal F →* Mat n ℂ) : Prop := ∀ a b : Gal F, (a : G) ∈ Gal M → (b : G) ∈ Gal M → ρ a * ρ b = ρ b * ρ a
def PP (F M : Fld) [NumberField F] : Prop := ∀ (n : ℕ) (ρ : Gal F →* Mat n ℂ), HasFiniteLevel₅ ρ → Irred ρ → CommOn M ρ → ∃ π : CF F, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ)
def SolubleStepInductionHypothesis (n : ℕ) : Prop := ∀ (F M : Fld) [NumberField F] [NumberField M], IsTowerOverCMField F → SolStep F M → F.relfinrank M < n → PP F M
structure Cfg where
  F : Fld
  M : Fld
  F₁ : Fld
  [nF : NumberField F]
  [nM : NumberField M]
  [n₁ : NumberField F₁]
  p : ℕ
  s : G
  σ : F₁ ≃+* F₁
  η : Hecke F
  C : CycExt F F₁ p s σ η
  pp : p.Prime
  tc : IsTowerOverCMField F
  sol : SolStep F M
  le : F₁ ≤ M
attribute [instance] Cfg.nF Cfg.nM Cfg.n₁
structure PrimeWithFrobenius (F : Fld) where
  P : Ideal Zb
  hP : P.IsMaximal
  g : Gal F
  mem : (g : G) ∈ WW F P
  dg : deg F P g = -1
abbrev PrimeWithFrobenius.v {F : Fld} [NumberField F] (w : PrimeWithFrobenius F) : AutomorphicTensorProduct.Pl F := (PolarisedDeformation.pt F w.P w.hP).v
abbrev RelativeGaloisSubgroup (F L : Fld) : Subgroup (Gal F) := (Gal L).subgroupOf (Gal F)
def Cfg.sys (c : Cfg) : Sys (Gal c.F) where
  p := c.p
  A := RelativeGaloisSubgroup c.F c.M
  η := c.C.eta.choose
  Lv := {N | ∃ L : Fld, FiniteDimensional ℚ L ∧ GalOver c.F L ∧ N = RelativeGaloisSubgroup c.F L}
  Pl := PrimeWithFrobenius c.F
  Fr w := w.g
  In w := (Ine w.P).subgroupOf _
  Ne w w' := w.v ≠ w'.v
  Y := CF c.F
  sat y w := satI {y} w.v
  Dn y θ := y.f.Unitary ∧ ∃ Y, WBC c.C.le {y} Y ∧ MatchesAlmostEverywhere₂ Y (subgroupExtendByZero₃ θ)
def ForallConfigurationsUnderInduction (P : Cfg → Prop) : Prop := ∀ (n : ℕ), SolubleStepInductionHypothesis n → ∀ c : Cfg, c.F.relfinrank c.M ≤ n → P c
def ForallConfigurationsGivenLowerDegree (P Q : Cfg → Prop) : Prop := ∀ (n : ℕ), (∀ c : Cfg, c.F.relfinrank c.M ≤ n → P c) → ∀ c : Cfg, c.F.relfinrank c.M ≤ n → Q c
section
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]
def chO (c : Coc Γ X) (H : Subgroup Γ) (x : X) (g : Γ) : ℂ := ∑ᶠ y, if (∃ h ∈ H, h • x = y) ∧ g • y = y then (c.1 g y : ℂ) else 0
def Coc.comp {Γ' : Type} [Group Γ'] (f : Γ' →* Γ) (c : Coc Γ X) : letI := MulAction.compHom X f; Coc Γ' X :=
  letI := MulAction.compHom X f; ⟨fun g x => c.1 (f g) x, fun g h x => by show c.1 (f (g * h)) x = _; rw [map_mul]; exact c.2 _ _ x⟩
end
def inc {F F' : Fld} (h : F ≤ F') : Gal F' →* Gal F := Subgroup.inclusion (IntermediateField.fixingSubgroup_le h)
def MonomialRepresentationOfCocycle : Prop := ∀ (F K M L : Fld) (X : Type) [MulAction (Gal F) X] [Finite X] (c : Coc (Gal F) X) (x : X), F ≤ K → K ≤ M → GalOver F M →
  FiniteDimensional ℚ L → c.Kill (RelativeGaloisSubgroup F L) → Fix X (RelativeGaloisSubgroup F M) → Chf K (subgroupExtendByZero₃ c.ch) ∧ ∃ (n : ℕ) (ρ : Gal K →* Mat n ℂ), HasFiniteLevel₅ ρ ∧ CommOn M ρ ∧
    (∀ g ∈ Gal K, WeilDeligneTheory.ch ρ g = subgroupExtendByZero₃ (chO c (RelativeGaloisSubgroup F K) x) g) ∧ (c.Reg (RelativeGaloisSubgroup F M) → Irred ρ)
def Mono : Prop := ∀ (Γ : Type) [Group Γ] (A : Subgroup Γ) [A.Normal] [A.FiniteIndex] (n : ℕ) (ρ : Γ →* Mat n ℂ), ρ.ker.FiniteIndex →
  (∀ a ∈ A, ∀ b ∈ A, ρ a * ρ b = ρ b * ρ a) → ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (c : ∀ i, Coc Γ (Γ ⧸ H i)),
    (∀ i, A ≤ H i ∧ (c i).Kill (A ⊓ ρ.ker)) ∧ ∀ g, (ρ g).trace = ∑ i, (m i : ℂ) * (c i).ch g
def BrauerInductionGalois : Prop := ∀ (F L : Fld) [NumberField F] [NumberField L], GalOver F L → ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (K : I → Fld)
  (χ : ∀ i, Gal (K i) →* ℂˣ), (∀ i, F ≤ K i ∧ K i ≤ L ∧ SolStep (K i) L ∧ ∀ g : Gal (K i), (g : G) ∈ Gal L → χ i g = 1) ∧
  ∀ θ : G → ℂ, Chf F θ → (∀ i, Chf (K i) (θ * subgroupExtendByZero₃ fun g => (χ i g : ℂ)) ∧
    Chf F (induceCharacter (Gal F) (Gal (K i)) (restrictConjCharacter (Gal (K i)) 1 (θ * subgroupExtendByZero₃ fun g => (χ i g : ℂ))))) ∧
    ∀ g ∈ Gal F, θ g = ∑ i, (m i : ℂ) * induceCharacter (Gal F) (Gal (K i)) (restrictConjCharacter (Gal (K i)) 1 (θ * subgroupExtendByZero₃ fun g => (χ i g : ℂ))) g
def VAg : Prop := ∀ (F : Fld) [NumberField F], (∀ θ θ', Chf F θ → Chf F θ' → Chf F (θ + θ') ∧ Chf F (θ * θ') ∧ Chf F fun g => θ g⁻¹) ∧
  (∀ (I : Type) [Fintype I] (m : I → ℤ) (θ : I → G → ℂ) θ', (∀ i, IsVirtuallyAutomorphic F (θ i)) → (∀ g ∈ Gal F, θ' g = ∑ i, (m i : ℂ) * θ i g) → IsVirtuallyAutomorphic F θ') ∧
  (∀ (A : Isob F) θ, Chf F θ → MatchesAlmostEverywhere₂ A θ → IsVirtuallyAutomorphic F θ) ∧
  ∀ (n : ℕ) (ρ : Gal F →* Mat n ℂ), HasFiniteLevel₅ ρ → ∃ (I : Type) (_ : Fintype I) (d : I → ℕ) (r : ∀ i, Gal F →* Mat (d i) ℂ),
    (∀ i, Irred (r i) ∧ ∀ g, ρ g = 1 → r i g = 1) ∧ WeilDeligneTheory.ch ρ = ∑ i, WeilDeligneTheory.ch (r i)
def EqualOrbitSums : Prop := ∀ (Y I : Type) [Fintype I] (T : Y → Y) (p : ℕ) (A : Multiset Y) (z : I → Y), 0 < p → (∀ y, T^[p] y = y) →
  ∑ j ∈ Finset.range p, A.map T^[j] = ∑ j ∈ Finset.range p, (Finset.univ.val.map z).map T^[j] →
  ∃ e : I → ℕ, A = Finset.univ.val.map fun i => T^[e i] (z i)
def AxB : Prop := ∀ c : Cfg, c.sys.Base ∧ c.sys.Res ∧ c.sys.MarkedCharactersExist
def AxE : Prop := ForallConfigurationsUnderInduction fun c => c.sys.DescentExists ∧ c.sys.DescentUniqueUpToTwist ∧ c.sys.Inv
def AxP : Prop := ∀ c : Cfg, c.sys.DescentUniqueUpToTwist → (c.sys.All fun X _ e => ¬ Trs X c.sys.η.ker → ∃ y, c.sys.Dn y e.ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)) → c.sys.Pw
def AxI : Prop := ForallConfigurationsUnderInduction fun c => c.sys.All fun X _ e => ¬ Trs X c.sys.η.ker → ∃ y, c.sys.Dn y e.ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)
def TensorDescentOfExists : Prop := ForallConfigurationsUnderInduction fun c => c.sys.DescentExists → c.sys.TensorDescent
def Kap : Prop := ∀ (F L : Fld) [NumberField F] (T : Finset (AutomorphicTensorProduct.Pl F)) (z : AutomorphicTensorProduct.Pl F → ℂˣ), FiniteDimensional ℚ L → GalOver F L →
  (∀ v ∈ T, IsOfFinOrder (z v)) → ∃ (F' : Fld) (κ : Gal F →* ℂˣ), SolStep F F' ∧ (∀ g : Gal F, (g : G) ∈ Gal F' ↔ κ g = 1) ∧
    (∀ g ∈ Gal F, ∃ h ∈ Gal F', h⁻¹ * g ∈ Gal L) ∧
    ∀ P hP, (PolarisedDeformation.pt F P hP).v ∈ T → ∀ g : Gal F, (g : G) ∈ WW F P → κ g = z (PolarisedDeformation.pt F P hP).v ^ (-deg F P g)
def Up : Prop := ∀ (c : Cfg) (F' L : Fld) [NumberField F'] (h : c.F ≤ F'), SolStep c.F F' → FiniteDimensional ℚ L → GalOver c.F L → c.M ≤ L →
  (∀ g ∈ Gal c.F, ∃ h ∈ Gal F', h⁻¹ * g ∈ Gal L) → ∃ (c' : Cfg) (h' : c.F ≤ c'.F), c'.F = F' ∧ c'.p = c.p ∧
    c'.F.relfinrank c'.M ≤ c.F.relfinrank c.M ∧ c'.sys.η = c.sys.η.comp (inc h') ∧ c'.sys.A = c.sys.A.comap (inc h') ∧
    ∀ (X : Type) [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X), e.Kill (RelativeGaloisSubgroup c.F L) → c.sys.Ok e → Trs X c.sys.η.ker →
      letI := MulAction.compHom X (inc h')
      c'.sys.Ok (e.comp (inc h')) ∧ Trs X c'.sys.η.ker ∧ ∀ y, c.sys.Dn y e.ch → ∃ y', c'.sys.Dn y' (e.comp (inc h')).ch ∧
        ∀ w, SphI {y} (und h' w) → satI {y'} w = (satI {y} (und h' w)).map (· ^ fd h' w)
def Ref : Prop := ∀ c : Cfg, c.sys.All fun X _ e => (∀ y w, c.sys.Dn y e.ch → c.sys.Good e w → SphI {y} w.v ∧
    (c.sys.η w.g = 1 → IsEigenvalueMultiset (c.sys.sat y w) e.ch w.g)) ∧
  (∀ y (j : ℕ), c.sys.Dn y e.ch → ∃ y', c.sys.Dn y' e.ch ∧ ∀ w, c.sys.Good e w →
    c.sys.sat y' w = (c.sys.sat y w).map ((c.sys.η w.g : ℂ) ^ j * ·)) ∧
  (Trs X c.sys.η.ker → ∀ (L : Fld) (T : Finset (AutomorphicTensorProduct.Pl c.F)), FiniteDimensional ℚ L → GalOver c.F L → ∃ w : PrimeWithFrobenius c.F, w.v ∉ T ∧
    Ine w.P ⊓ Gal c.F ≤ Gal L ∧ c.sys.Good e w ∧ c.sys.η w.g ≠ 1 ∧ e.ch w.g ≠ 0)
def MtE : Prop := ∀ (F : Fld) [NumberField F], (∀ P, P.IsMaximal → ∃ w : PrimeWithFrobenius F, w.P = P) ∧
  (∀ (L : Fld), FiniteDimensional ℚ L → ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal L) ∧
  (∀ T : Finset (AutomorphicTensorProduct.Pl F), ∃ B : Finset ℕ, ∀ P hP, Off B P → (PolarisedDeformation.pt F P hP).v ∉ T) ∧
  ∀ (A : Isob F) (θ : Gal F → ℂ), Chf F (subgroupExtendByZero₃ θ) → (∀ w : PrimeWithFrobenius F, MatchesSatakeAt A (subgroupExtendByZero₃ θ) w.P w.hP → IsEigenvalueMultiset (satI A w.v) θ w.g) ∧
    (AutomorphicTensorProduct.Unit A → (∃ B : Finset ℕ, ∀ w : PrimeWithFrobenius F, Off B w.P → IsEigenvalueMultiset (satI A w.v) θ w.g) → MatchesAlmostEverywhere₂ A (subgroupExtendByZero₃ θ)) ∧
    ∀ w w' : PrimeWithFrobenius F, w.v = w'.v → (∀ g ∈ LocalInertiaGroup F w.P, subgroupExtendByZero₃ θ g = θ 1) → ∀ j : ℕ, θ (w.g ^ j) = θ (w'.g ^ j)
def T9 (c : Cfg) : Prop := ∀ (X : Type) [MulAction (Gal c.F) X] (φ : Coc (Gal c.F) X), c.sys.Adm φ → c.sys.Ok (φ ^ c.p) →
  Trs X c.sys.η.ker → ∃ y, c.sys.Dn y (φ ^ c.p).ch ∧ ∀ w, c.sys.Good φ w → (c.sys.sat y w).sum = (φ ^ c.p).ch w.g
def TransitiveCocycleAutomorphic (c : Cfg) : Prop := ∀ (X : Type) [MulAction (Gal c.F) X] (φ : Coc (Gal c.F) X), c.sys.Adm φ → c.sys.Ok (φ ^ c.p) →
  Trs X c.sys.η.ker → ∃ y : CF c.F, c.sys.Dn y (φ ^ c.p).ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ (φ ^ c.p).ch)
def AllCocyclesAutomorphic (c : Cfg) : Prop := c.sys.All fun X _ e => ∃ y : CF c.F, MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)
def TransitiveVirtuallyAutomorphic (c : Cfg) : Prop := ∀ (X : Type) [MulAction (Gal c.F) X] (e : Coc (Gal c.F) X), c.sys.Adm e → Trs X (⊤ : Subgroup (Gal c.F)) →
  IsVirtuallyAutomorphic c.F (subgroupExtendByZero₃ e.ch)
def M9 : Prop := ∀ c : Cfg, c.sys.Ax → c.sys.TwoPlaceComparison → T9 c
def TransitiveAutomorphyStep : Prop := ForallConfigurationsGivenLowerDegree (fun c => c.sys.Ax ∧ T9 c) TransitiveCocycleAutomorphic
def AllCocyclesAutomorphyStep : Prop := ForallConfigurationsGivenLowerDegree (fun c => c.sys.Ax ∧ TransitiveCocycleAutomorphic c ∧
  c.sys.All fun X _ e => ¬ Trs X c.sys.η.ker → ∃ y, c.sys.Dn y e.ch ∧ MatchesAlmostEverywhere₂ {y} (subgroupExtendByZero₃ e.ch)) AllCocyclesAutomorphic
def VirtualAutomorphyStep : Prop := ∀ c : Cfg, c.sys.Ax → AllCocyclesAutomorphic c → TransitiveVirtuallyAutomorphic c
def M4 : Prop := (∀ c : Cfg, TransitiveVirtuallyAutomorphic c → PP c.F c.M) ∧ ∀ (F : Fld) [NumberField F], PP F F
def SolubleStepInductionAllDegrees : Prop := ∀ n, SolubleStepInductionHypothesis n
def Sol {F : Fld} {n : ℕ} (ρ : Gal F →* Mat n ℂ) : Prop := Group.IsSolvable (Gal F ⧸ ρ.ker)
def StrongArtinTotallyComplex : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ), IsTowerOverCMField F → HasFiniteLevel₅ ρ → Sol ρ → ∃ A : Isob F, MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)
def StrongArtinTower : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ), Tow F → HasFiniteLevel₅ ρ → Sol ρ → ∃ A : Isob F, MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)
def Rad {F : Fld} [NumberField F] {n : ℕ} (ρ : Gal F →* Mat n ℂ) : Prop := ∃ N : Subgroup (Gal F), N.Normal ∧ ρ.ker ≤ N ∧
  Group.IsSolvable (N ⧸ ρ.ker.subgroupOf N) ∧ ∀ (v : InfinitePlace F) (c : Gal F), WeilDeligneTheory.IsConjAt F v c → c ∈ N
def StrongArtinSolubleTotallyReal : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ), IsTotallyReal F → HasFiniteLevel₅ ρ → Irred ρ → Rad ρ →
  ∃ π : CF F, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ)
def ArtinInfinityTypeOfMatching : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (ρ : Gal F →* Mat n ℂ) (A : Isob F), HasFiniteLevel₅ ρ → MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ) →
  (Adm F ∧ Sol ρ) ∨ (IsTotallyReal F ∧ Rad ρ) → ∀ φ, isobaricInfinitesimalCharacter A φ = Multiset.replicate n 0
end SolubleTowers
end
end
section
open scoped Classical Matrix
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace MonomialRepresentations
open WeilDeligneTheory CharactersWithLocalConditions

section mon
variable {Γ Γ' X : Type} [Group Γ] [Group Γ'] [MulAction Γ X] [Fintype X]

lemma monomialCocycle_one₂ (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have := c.cocycle_mul₂ 1 1 x
  simpa using this

def mon (f : Γ' →* Γ) (c : Coc Γ X) (S : Set X) (hS : ∀ g, ∀ y ∈ S, f g • y ∈ S) : Γ' →* Matrix S S ℂ where
  toFun g := Matrix.of fun y z => if (y : X) = f g • (z : X) then (c.1 (f g) z : ℂ) else 0
  map_one' := by
    ext y z
    simp [Matrix.one_apply, monomialCocycle_one₂, Subtype.ext_iff]
  map_mul' g h := by
    ext y z
    simp only [Matrix.mul_apply, Matrix.of_apply, map_mul]
    rw [Finset.sum_eq_single (⟨f h • (z : X), hS h _ z.2⟩ : S)]
    · simp only [if_true, mul_smul, c.cocycle_mul₂]
      split_ifs <;> simp
    · intro b _ hb
      have : ¬ ((b : X) = f h • (z : X)) := fun e => hb (Subtype.ext e)
      simp [this]
    · simp

lemma mon_apply (f : Γ' →* Γ) (c : Coc Γ X) (S : Set X) (hS) (g : Γ') (y z : S) :
    mon f c S hS g y z = if (y : X) = f g • (z : X) then (c.1 (f g) z : ℂ) else 0 := rfl

lemma mon_trace (f : Γ' →* Γ) (c : Coc Γ X) (S : Set X) (hS) (g : Γ') :
    (mon f c S hS g).trace = ∑ y : S, if f g • (y : X) = y then (c.1 (f g) y : ℂ) else 0 :=
  Finset.sum_congr rfl fun y _ => by
    simp only [Matrix.diag_apply, mon_apply]
    exact if_congr eq_comm rfl rfl

lemma sum_set {S : Set X} (φ : X → ℂ) : ∑ y : S, φ y = ∑ y, if y ∈ S then φ y else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) φ).symm
end mon

lemma irr_aux {H : Type} [Group H] {n : ℕ} (ρ : H →* Mat n ℂ) (hn : 0 < n)
    (hD : ∀ i j, i ≠ j → ∃ (a : H) (d : Fin n → ℂ), ρ a = Matrix.diagonal d ∧ d i ≠ d j)
    (hT : ∀ i j, ∃ g, ρ g j i ≠ 0 ∧ ∀ k, k ≠ j → ρ g k i = 0) : Irred ρ := by
  refine ⟨hn, fun V hV => ?_⟩
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  have key : ∀ S : Finset (Fin n), i ∉ S → ∃ w ∈ V, w i ≠ 0 ∧ ∀ z ∈ S, w z = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨v, hv, hi, by simp⟩
    | insert y S hy ih =>
      intro hiS
      simp only [Finset.mem_insert, not_or] at hiS
      obtain ⟨w, hw, hwi, hwS⟩ := ih hiS.2
      obtain ⟨a, d, had, hd⟩ := hD i y hiS.1
      have hval : ∀ z, (ρ a *ᵥ w - d y • w) z = (d z - d y) * w z := fun z => by
        simp [had, Matrix.mulVec_diagonal, sub_mul]
      refine ⟨ρ a *ᵥ w - d y • w, V.sub_mem (hV a w hw) (V.smul_mem _ hw), ?_, ?_⟩
      · rw [hval]
        exact mul_ne_zero (sub_ne_zero.2 hd) hwi
      · intro z hz
        rw [hval]
        rcases Finset.mem_insert.1 hz with rfl | hz
        · simp
        · simp [hwS z hz]
  obtain ⟨w, hw, hwi, hw0⟩ := key (Finset.univ.erase i) (by simp)
  have hs : (Pi.single i 1 : Fin n → ℂ) ∈ V := by
    have : (Pi.single i 1 : Fin n → ℂ) = (w i)⁻¹ • w := by
      funext z
      by_cases hz : z = i
      · subst hz
        simp [hwi]
      · simp [hz, hw0 z (by simp [hz])]
    rw [this]
    exact V.smul_mem _ hw
  have hall : ∀ j, (Pi.single j 1 : Fin n → ℂ) ∈ V := fun j => by
    obtain ⟨g, hg, hk⟩ := hT i j
    have h1 := hV g _ hs
    have : (Pi.single j 1 : Fin n → ℂ) = (ρ g j i)⁻¹ • (ρ g *ᵥ Pi.single i 1) := by
      funext z
      rw [Matrix.mulVec_single_one]
      by_cases hz : z = j
      · subst hz
        simp [hg]
      · simp [hz, hk z hz]
    rw [this]
    exact V.smul_mem _ h1
  refine eq_top_iff.2 fun u _ => ?_
  have : u = ∑ j, u j • (Pi.single j 1 : Fin n → ℂ) := by
    funext z
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact V.sum_mem fun j _ => V.smul_mem _ (hall j)

lemma fin_rep {H ι : Type} [Group H] [Fintype ι] [DecidableEq ι] (ρ : H →* Matrix ι ι ℂ) :
    ∃ (n : ℕ) (ρ' : H →* Mat n ℂ) (e : Fin n ≃ ι), n = Fintype.card ι ∧ (∀ g i j, ρ' g i j = ρ g (e i) (e j)) ∧
      (∀ g, ρ g = 1 → ρ' g = 1) ∧ (∀ g, (ρ' g).trace = (ρ g).trace) ∧
      ∀ a b, ρ a * ρ b = ρ b * ρ a → ρ' a * ρ' b = ρ' b * ρ' a := by
  let e := Fintype.equivFin ι
  refine ⟨_, (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom.comp ρ, e.symm, rfl, fun _ _ _ => rfl,
    fun g hg => by simp [hg], fun g => ?_, fun a b h => ?_⟩
  · simp only [Matrix.trace]
    exact Equiv.sum_comp e.symm fun i => ρ g i i
  · let φ : Matrix ι ι ℂ →* Mat (Fintype.card ι) ℂ := (Matrix.reindexAlgEquiv ℂ ℂ e).toMonoidHom
    exact (map_mul φ _ _).symm.trans ((congrArg φ h).trans (map_mul φ _ _))

lemma mon_diag {Γ Γ' X : Type} [Group Γ] [Group Γ'] [MulAction Γ X] [Fintype X] (f : Γ' →* Γ) (c : Coc Γ X) (S : Set X) (hS)
    (g : Γ') (h : ∀ x : X, f g • x = x) : mon f c S hS g = Matrix.diagonal fun y : S => (c.1 (f g) y : ℂ) := by
  ext y z
  rw [mon_apply, Matrix.diagonal_apply, h]
  by_cases e : y = z
  · simp [e]
  · simp [e, Subtype.ext_iff.not.1 e]

lemma extendByZero_coe₄ {A : Type} [Zero A] {H : Subgroup G} (f : H → A) (g : H) : subgroupExtendByZero₃ f (g : G) = f g := by
  simp [subgroupExtendByZero₃]

section main
variable {F K M L : Fld} {X : Type} [MulAction (Gal F) X] [Fintype X] (c : Coc (Gal F) X)

theorem rep_on (hK : F ≤ K) (hM : K ≤ M) (hL : FiniteDimensional ℚ L) (hk : c.Kill (RelativeGaloisSubgroup F L)) (hf : Fix X (RelativeGaloisSubgroup F M))
    (S : Set X) (hS : ∀ g, ∀ y ∈ S, inc hK g • y ∈ S) :
    ∃ (n : ℕ) (ρ : Gal K →* Mat n ℂ) (e : Fin n ≃ S), n = Fintype.card S ∧
      (∀ g i j, ρ g i j = mon (inc hK) c S hS g (e i) (e j)) ∧ HasFiniteLevel₅ ρ ∧ CommOn M ρ ∧
      ∀ g, (ρ g).trace = ∑ y : S, if inc hK g • (y : X) = y then (c.1 (inc hK g) y : ℂ) else 0 := by
  obtain ⟨n, ρ, e, h0, h1, h2, h3, h4⟩ := fin_rep (mon (inc hK) c S hS)
  refine ⟨n, ρ, e, h0, h1, ⟨L, hL, fun g hg => h2 g ?_⟩, fun a b ha hb => h4 a b ?_,
    fun g => by rw [h3, mon_trace]⟩
  · ext y z
    have := hk (inc hK g) (Subgroup.mem_subgroupOf.2 hg) z
    rw [mon_apply, Matrix.one_apply, this.1, this.2]
    simp [Subtype.ext_iff]
  · have hd : ∀ a : Gal K, (a : G) ∈ Gal M → ∀ x : X, inc hK a • x = x :=
      fun a ha x => hf (inc hK a) (Subgroup.mem_subgroupOf.2 ha) x
    rw [mon_diag _ c S hS a (hd a ha), mon_diag _ c S hS b (hd b hb), Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg _ (funext fun _ => mul_comm _ _)
end main

theorem monI : MonomialRepresentationOfCocycle := by
  intro F K M L X _ _ c x hK hM hG hL hk hf
  cases nonempty_fintype X
  have hu : ∀ g, ∀ y ∈ (Set.univ : Set X), inc hK g • y ∈ (Set.univ : Set X) := fun _ _ _ => trivial
  obtain ⟨n, ρ, e, -, -, h1, -, h3⟩ := rep_on c hK hM hL hk hf Set.univ hu
  refine ⟨⟨n, ρ, h1, fun g => ?_⟩, ?_⟩
  · rw [h3, show (g : G) = ((inc hK g : Gal F) : G) from rfl, extendByZero_coe₄, Coc.ch,
      finsum_eq_sum_of_fintype, sum_set (fun y => if inc hK g • y = y then (c.1 (inc hK g) y : ℂ) else 0)]
    simp
  let S : Set X := {y | ∃ h ∈ RelativeGaloisSubgroup F K, h • x = y}
  have hS : ∀ g, ∀ y ∈ S, inc hK g • y ∈ S := by
    rintro g _ ⟨h, hh, rfl⟩
    exact ⟨inc hK g * h, mul_mem (Subgroup.mem_subgroupOf.2 g.2) hh, mul_smul _ _ _⟩
  obtain ⟨n, ρ, e, h0, h1, hF, hC, h3⟩ := rep_on c hK hM hL hk hf S hS
  refine ⟨n, ρ, hF, hC, fun g hg => ?_, fun hR => ?_⟩
  · have hg' : (g : G) ∈ Gal F := IntermediateField.fixingSubgroup_le hK hg
    have : WeilDeligneTheory.ch ρ g = (ρ ⟨g, hg⟩).trace := extendByZero_coe₄ (fun g => (ρ g).trace) ⟨g, hg⟩
    have e0 : subgroupExtendByZero₃ (chO c (RelativeGaloisSubgroup F K) x) g = chO c (RelativeGaloisSubgroup F K) x (inc hK ⟨g, hg⟩) := extendByZero_coe₄ _ (inc hK ⟨g, hg⟩)
    rw [this, h3, e0, chO, finsum_eq_sum_of_fintype, sum_set (fun y => if inc hK ⟨g, hg⟩ • y = y then (c.1 (inc hK ⟨g, hg⟩) y : ℂ) else 0)]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases a : y ∈ S
    · have a' : ∃ h ∈ RelativeGaloisSubgroup F K, h • x = y := a
      simp only [if_pos a, a', true_and]
    · have a' : ¬ ∃ h ∈ RelativeGaloisSubgroup F K, h • x = y := a
      simp only [if_neg a, a', false_and, if_false]
  · have hx : x ∈ S := ⟨1, one_mem _, one_smul _ _⟩
    have lift : ∀ h ∈ RelativeGaloisSubgroup F K, ∃ g : Gal K, inc hK g = h := fun h hh =>
      ⟨⟨h, Subgroup.mem_subgroupOf.1 hh⟩, rfl⟩
    refine irr_aux ρ ?_ (fun i j hij => ?_) (fun i j => ?_)
    · rw [h0]
      exact Fintype.card_pos_iff.2 ⟨⟨x, hx⟩⟩
    · have hne : ((e i : S) : X) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
      obtain ⟨a, ha, hac⟩ : ∃ a ∈ RelativeGaloisSubgroup F M, c.1 a (e i) ≠ c.1 a (e j) := by
        by_contra hc
        push Not at hc
        exact hne (hR _ _ hc)
      have ha' : (a : G) ∈ Gal K := IntermediateField.fixingSubgroup_le hM (Subgroup.mem_subgroupOf.1 ha)
      obtain ⟨g, rfl⟩ := lift a (Subgroup.mem_subgroupOf.2 ha')
      refine ⟨g, fun i => (c.1 (inc hK g) (e i) : ℂ), ?_, fun h => hac (Units.val_injective h)⟩
      ext i' j'
      rw [h1, mon_diag _ c S hS g (hf _ ha), Matrix.diagonal_apply, Matrix.diagonal_apply]
      simp [e.injective.eq_iff]
    · obtain ⟨h₁, m₁, e₁⟩ := (e i).2
      obtain ⟨h₂, m₂, e₂⟩ := (e j).2
      obtain ⟨g, hg⟩ := lift (h₂ * h₁⁻¹) (mul_mem m₂ (inv_mem m₁))
      have key : ((e j : S) : X) = inc hK g • ((e i : S) : X) := by
        rw [hg, ← e₁, ← e₂, smul_smul, inv_mul_cancel_right]
      refine ⟨g, ?_, fun k hk' => ?_⟩
      · rw [h1, mon_apply, if_pos key]
        exact Units.ne_zero _
      · rw [h1, mon_apply, if_neg]
        rw [← key]
        exact fun h => hk' (e.injective (Subtype.ext h))

end MonomialRepresentations
end SolubleTowers
end
end
section
open scoped Classical Matrix Kronecker
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
namespace MonomialRepresentations
open WeilDeligneTheory CharactersWithLocalConditions

lemma exists_common_finite_level {H : Subgroup G} {A B : Type} [Monoid A] [Monoid B] {χ : H →* A} {χ' : H →* B} (h : HasFiniteLevel₅ χ) (h' : HasFiniteLevel₅ χ') :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : H, (g : G) ∈ Gal N → χ g = 1 ∧ χ' g = 1 := by
  obtain ⟨N, a, b⟩ := h
  obtain ⟨N', a', b'⟩ := h'
  exact ⟨N ⊔ N', IntermediateField.finiteDimensional_sup N N', fun g hg =>
    ⟨b g (IntermediateField.fixingSubgroup_le le_sup_left hg),
      b' g (IntermediateField.fixingSubgroup_le le_sup_right hg)⟩⟩

variable {F : Fld}

lemma isGaloisCharacter_add {θ θ' : G → ℂ} (h : Chf F θ) (h' : Chf F θ') : Chf F (θ + θ') := by
  obtain ⟨n, ρ, a, b⟩ := h
  obtain ⟨n', ρ', a', b'⟩ := h'
  obtain ⟨N, hN, hg⟩ := exists_common_finite_level a a'
  obtain ⟨m, σ, e, -, -, h2, h3, -⟩ := fin_rep (directSum₃ ρ ρ')
  refine ⟨m, σ, ⟨N, hN, fun g hg' => h2 g ?_⟩, fun g => ?_⟩
  · simp [directSum₃, (hg g hg').1, (hg g hg').2]
  · rw [h3, Pi.add_apply, b, b']
    simp [directSum₃, Matrix.trace]

lemma isGaloisCharacter_mul {θ θ' : G → ℂ} (h : Chf F θ) (h' : Chf F θ') : Chf F (θ * θ') := by
  obtain ⟨n, ρ, a, b⟩ := h
  obtain ⟨n', ρ', a', b'⟩ := h'
  obtain ⟨N, hN, hg⟩ := exists_common_finite_level a a'
  obtain ⟨m, σ, e, -, -, h2, h3, -⟩ := fin_rep (kron ρ ρ')
  refine ⟨m, σ, ⟨N, hN, fun g hg' => h2 g ?_⟩, fun g => ?_⟩
  · simp [kron, (hg g hg').1, (hg g hg').2]
  · rw [h3, Pi.mul_apply, b, b']
    exact (Matrix.trace_kronecker _ _).symm

lemma isGaloisCharacter_dual {θ : G → ℂ} (h : Chf F θ) : Chf F fun g => θ g⁻¹ := by
  obtain ⟨n, ρ, ⟨N, hN, hk⟩, b⟩ := h
  refine ⟨n, dualMatrixRep₅ ρ, ⟨N, hN, fun g hg => ?_⟩, fun g => ?_⟩
  · have : ρ g⁻¹ = 1 := hk _ (inv_mem hg)
    simp [dualMatrixRep₅, this]
  · have := b g⁻¹
    simpa [dualMatrixRep₅] using this

lemma isGaloisCharacter_zero : Chf F 0 :=
  ⟨0, 1, ⟨⊥, inferInstance, fun _ _ => rfl⟩, fun g => by simp⟩

variable [NumberField F]

lemma matchesAlmostEverywhere_zero_zero : MatchesAlmostEverywhere₂ (0 : AutomorphicTensorProduct.Isob F) 0 :=
  ⟨fun π h => by simp at h, ∅, fun P hP _ g _ => by simp [AutomorphicTensorProduct.satI]⟩

def virtuallyAutomorphicCharacters (hA : MtA) (F : Fld) [NumberField F] : AddSubgroup (G → ℂ) where
  carrier := {θ | IsVirtuallyAutomorphic F θ}
  add_mem' := by
    rintro θ θ' ⟨X, Y, a, b, h1, h2, h3, h4, h5⟩ ⟨X', Y', a', b', h1', h2', h3', h4', h5'⟩
    refine ⟨X + X', Y + Y', a + a', b + b', isGaloisCharacter_add h1 h1', isGaloisCharacter_add h2 h2',
      (hA F X X' a a' h3).2.2.2.1 h3', (hA F Y Y' b b' h4).2.2.2.1 h4', fun g hg => ?_⟩
    simp only [Pi.add_apply, h5 g hg, h5' g hg]
    ring
  zero_mem' := ⟨0, 0, 0, 0, isGaloisCharacter_zero, isGaloisCharacter_zero, matchesAlmostEverywhere_zero_zero, matchesAlmostEverywhere_zero_zero, fun _ _ => by simp⟩
  neg_mem' := by
    rintro θ ⟨X, Y, a, b, h1, h2, h3, h4, h5⟩
    exact ⟨Y, X, b, a, h2, h1, h4, h3, fun g hg => by simp [h5 g hg]⟩

lemma virtuallyAutomorphic_congr {θ θ' : G → ℂ} (h : IsVirtuallyAutomorphic F θ) (e : ∀ g ∈ Gal F, θ' g = θ g) : IsVirtuallyAutomorphic F θ' := by
  obtain ⟨X, Y, a, b, h1, h2, h3, h4, h5⟩ := h
  exact ⟨X, Y, a, b, h1, h2, h3, h4, fun g hg => (e g hg).trans (h5 g hg)⟩

lemma sum_char_apply_eq_sum_trace {I : Type} [Fintype I] {d : I → ℕ} (r : ∀ i, Gal F →* Mat (d i) ℂ) (g : Gal F) :
    (∑ i, WeilDeligneTheory.ch (r i)) g = ∑ i, (r i g).trace := by
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => extendByZero_coe₄ (fun g => (r i g).trace) g

theorem dec_fin {n : ℕ} (ρ : Gal F →* Mat n ℂ) : ∃ (I : Type) (_ : Fintype I) (d : I → ℕ) (r : ∀ i, Gal F →* Mat (d i) ℂ),
    (∀ i, Irred (r i) ∧ ∀ g, ρ g = 1 → r i g = 1) ∧ WeilDeligneTheory.ch ρ = ∑ i, WeilDeligneTheory.ch (r i) := by
  have hc : Coef (LeftInvariantFunctions ℂ ρ.ker) ρ := coef_leftInvariantFunctions_iff.2 fun u hu => hu
  obtain ⟨Ms, m1, m2, -⟩ := IsCharacterWithCoeffsIn.dec (A := LeftInvariantFunctions ℂ ρ.ker) n (trc ρ) ⟨ρ, hc, rfl⟩
  have hi : ∀ i : Fin Ms.toList.length, ∃ (d : ℕ) (r : Gal F →* Mat d ℂ), Coef (LeftInvariantFunctions ℂ ρ.ker) r ∧ Irred r ∧
      Ms.toList.get i = trc r := fun i => m1 _ (Multiset.mem_toList.1 (List.get_mem _ _))
  choose d r c1 c2 c3 using hi
  refine ⟨_, inferInstance, d, r, fun i => ⟨c2 i, fun g hg => coef_leftInvariantFunctions_iff.1 (c1 i) g hg⟩, ?_⟩
  have hs : trc ρ = ∑ i, trc (r i) := by
    rw [← m2, ← Multiset.sum_toList, ← List.sum_ofFn (f := fun i => trc (r i))]
    congr 1
    refine List.ext_get (by simp) fun k a b => ?_
    simpa using c3 ⟨k, a⟩
  funext g
  by_cases hg : g ∈ Gal F
  · rw [show g = ((⟨g, hg⟩ : Gal F) : G) from rfl, sum_char_apply_eq_sum_trace]
    have := congrFun hs ⟨g, hg⟩
    rw [Finset.sum_apply] at this
    exact (extendByZero_coe₄ (fun g => (ρ g).trace) ⟨g, hg⟩).trans this
  · simp [Finset.sum_apply, WeilDeligneTheory.ch, subgroupExtendByZero₃, hg]

theorem vAg (hA : MtA) : VAg := by
  intro F _
  refine ⟨fun θ θ' h h' => ⟨isGaloisCharacter_add h h', isGaloisCharacter_mul h h', isGaloisCharacter_dual h⟩, fun I _ m θ θ' h e => ?_,
    fun A θ h hm => ⟨A, 0, θ, 0, h, isGaloisCharacter_zero, hm, matchesAlmostEverywhere_zero_zero, fun _ _ => by simp⟩, fun n ρ _ => dec_fin ρ⟩
  have : IsVirtuallyAutomorphic F (∑ i, m i • θ i) := (virtuallyAutomorphicCharacters hA F).sum_mem fun i _ => (virtuallyAutomorphicCharacters hA F).zsmul_mem (h i) (m i)
  refine virtuallyAutomorphic_congr this fun g hg => ?_
  rw [e g hg, Finset.sum_apply]
  simp

end MonomialRepresentations
end SolubleTowers
end
end
section
noncomputable section
namespace SolubleTowers

theorem monI : MonomialRepresentationOfCocycle := MonomialRepresentations.monI

theorem vAg (hA : MtA) : VAg := MonomialRepresentations.vAg hA

end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.InductionConfiguration
open WeilDeligneTheory CharactersWithLocalConditions
section grp
variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X]

theorem cocycle_one_eq_one₃ (c : Coc Γ X) (x : X) : c.1 1 x = 1 := by
  have h := c.cocycle_mul₂ 1 1 x
  rw [mul_one, one_smul] at h
  exact (mul_eq_left.1 h.symm)

theorem cocycle_conj_smul (c : Coc Γ X) (g t : Γ) (y : X) (h : g • t • y = t • y) : c.1 (t⁻¹ * g * t) y = c.1 g (t • y) := by
  have a : c.1 (t⁻¹ * (g * t)) y = c.1 t⁻¹ ((g * t) • y) * c.1 (g * t) y := c.cocycle_mul₂ _ _ _
  have b : c.1 (g * t) y = c.1 g (t • y) * c.1 t y := c.cocycle_mul₂ _ _ _
  have d : c.1 (t⁻¹ * t) y = c.1 t⁻¹ (t • y) * c.1 t y := c.cocycle_mul₂ _ _ _
  rw [inv_mul_cancel, cocycle_one_eq_one₃] at d
  rw [mul_assoc, a, b, mul_smul, h, mul_comm (c.1 g _), ← mul_assoc, ← d, one_mul]

theorem orbitChar_eq_char_of_forall_exists_smul (c : Coc Γ X) (H : Subgroup Γ) (x : X) (hT : ∀ y, ∃ h ∈ H, h • x = y) : chO c H x = c.ch := by
  funext g
  simp only [chO, Coc.ch, hT, true_and]

theorem stab_le {p : ℕ} (hp : p.Prime) (ξ : Γ →* Multiplicative (ZMod p)) (N : Subgroup Γ) (hN : ∀ g, ξ g = 1 ↔ g ∈ N)
    (x : X) (hT : Trs X (⊤ : Subgroup Γ)) (hn : ¬ Trs X N) : MulAction.stabilizer Γ x ≤ N := fun h hh => by
  by_contra hhN
  have : Fact p.Prime := ⟨hp⟩
  apply hn
  have key : ∀ y : X, ∃ n ∈ N, n • x = y := fun y => by
    obtain ⟨g, -, rfl⟩ := hT.2 x y
    have b0 : Multiplicative.toAdd (ξ h) ≠ 0 := fun e => hhN ((hN h).1 (by
      apply Multiplicative.toAdd.injective; simpa using e))
    let j : ℕ := (Multiplicative.toAdd (ξ g) * (Multiplicative.toAdd (ξ h))⁻¹).val
    have hj : ξ h ^ j = ξ g := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id, mul_assoc, inv_mul_cancel₀ b0, mul_one]
    refine ⟨g * (h ^ j)⁻¹, (hN _).1 (by rw [map_mul, map_inv, map_pow, hj, mul_inv_cancel]), ?_⟩
    have hs : (h ^ j) • x = x := (MulAction.stabilizer Γ x).pow_mem hh j
    rw [mul_smul, inv_smul_eq_iff.2 hs.symm]
  refine ⟨hT.1, fun y z => ?_⟩
  obtain ⟨a, ha, rfl⟩ := key y
  obtain ⟨b, hb, rfl⟩ := key z
  exact ⟨b * a⁻¹, N.mul_mem hb (N.inv_mem ha), by rw [mul_smul, inv_smul_smul]⟩

theorem cocycleChar_eq_zero_of_notMem_normal (N : Subgroup Γ) [N.Normal] (c : Coc Γ X) (x : X) (hT : Trs X (⊤ : Subgroup Γ))
    (hs : MulAction.stabilizer Γ x ≤ N) (g : Γ) (hg : g ∉ N) : c.ch g = 0 := by
  have : ∀ y : X, ¬ g • y = y := fun y e => by
    obtain ⟨t, -, rfl⟩ := hT.2 x y
    have m : t⁻¹ * g * t ∈ N := hs (by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, e, inv_smul_smul])
    have := ‹N.Normal›.conj_mem _ m t
    apply hg
    simpa [mul_assoc] using this
  simp [Coc.ch, this]

theorem cocycleChar_eq_finsum_orbitChar [Finite X] (N : Subgroup Γ) [N.Normal] [Finite (Γ ⧸ N)] (c : Coc Γ X) (x : X) (hT : Trs X (⊤ : Subgroup Γ))
    (hs : MulAction.stabilizer Γ x ≤ N) (g : Γ) (hg : g ∈ N) :
    c.ch g = ∑ᶠ q : Γ ⧸ N, chO c N x (q.out⁻¹ * g * q.out) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite (Γ ⧸ N)
  simp only [chO, Coc.ch, finsum_eq_sum_of_fintype]
  have step : ∀ q : Γ ⧸ N, (∑ y : X, if (∃ h ∈ N, h • x = y) ∧ (q.out⁻¹ * g * q.out) • y = y then (c.1 (q.out⁻¹ * g * q.out) y : ℂ) else 0)
      = ∑ z : X, if (∃ h ∈ N, h • x = q.out⁻¹ • z) ∧ g • z = z then (c.1 g z : ℂ) else 0 := fun q => by
    refine Fintype.sum_equiv (MulAction.toPerm q.out) _ _ fun y => ?_
    have e : (q.out⁻¹ * g * q.out) • y = y ↔ g • q.out • y = q.out • y := by
      rw [mul_smul, mul_smul, inv_smul_eq_iff]
    simp only [MulAction.toPerm_apply, inv_smul_smul, e]
    split_ifs with h
    · rw [cocycle_conj_smul c g q.out y h.2]
    · rfl
  simp only [step]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  obtain ⟨t, -, rfl⟩ := hT.2 x z
  obtain ⟨n₀, hn₀⟩ := QuotientGroup.mk_out_eq_mul N t
  have ex : ∃ h ∈ N, h • x = ((t : Γ ⧸ N).out)⁻¹ • t • x :=
    ⟨(n₀ : Γ)⁻¹, N.inv_mem n₀.2, by rw [hn₀, mul_inv_rev, mul_smul, inv_smul_smul]⟩
  have un : ∀ q : Γ ⧸ N, (∃ h ∈ N, h • x = q.out⁻¹ • t • x) → q = (t : Γ ⧸ N) := fun q ⟨a, ha, e⟩ => by
    obtain ⟨b, hb, e'⟩ := ex
    have m : ((t : Γ ⧸ N).out * b)⁻¹ * (q.out * a) ∈ N := hs (by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, e, smul_inv_smul, inv_smul_eq_iff, mul_smul, e', smul_inv_smul])
    have m2 : ((t : Γ ⧸ N).out)⁻¹ * q.out ∈ N := by
      have := N.mul_mem (N.mul_mem hb m) (N.inv_mem ha)
      simpa [mul_assoc] using this
    have := (QuotientGroup.eq (s := N)).2 m2
    rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
    exact this.symm
  by_cases hz : g • t • x = t • x
  · rw [Fintype.sum_eq_single (t : Γ ⧸ N) fun q hq => by
      rw [if_neg fun h => hq (un q h.1)]]
    simp [hz, ex]
  · simp [hz]

theorem ind_eq {H H' : Subgroup G} {X : Type} [MulAction H X] [Finite X] [(H'.subgroupOf H).Normal] [Finite (H ⧸ H'.subgroupOf H)]
    (c : Coc H X) (x : X) (hT : Trs X (⊤ : Subgroup H)) (hs : MulAction.stabilizer H x ≤ H'.subgroupOf H) (g : G) (hg : g ∈ H) :
    induceCharacter H H' (restrictConjCharacter H' 1 (subgroupExtendByZero₃ (chO c (H'.subgroupOf H) x))) g = subgroupExtendByZero₃ c.ch g := by
  rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg]
  by_cases h : (⟨g, hg⟩ : H) ∈ H'.subgroupOf H
  · rw [cocycleChar_eq_finsum_orbitChar _ c x hT hs _ h]
    refine finsum_congr fun q => ?_
    have m : (q.out⁻¹ * ⟨g, hg⟩ * q.out : H) ∈ H'.subgroupOf H := by
      have := ‹(H'.subgroupOf H).Normal›.conj_mem _ h q.out⁻¹
      simpa using this
    have m' : ((q.out⁻¹ * ⟨g, hg⟩ * q.out : H) : G) ∈ H' := m
    rw [restrictConjCharacter, subgroupExtendByZero_of_mem₂ _ m']
    simp only [inv_one, one_mul, mul_one]
    rw [subgroupExtendByZero_of_mem₂ _ (q.out⁻¹ * ⟨g, hg⟩ * q.out : H).2]
  · rw [cocycleChar_eq_zero_of_notMem_normal _ c x hT hs _ h]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    have m : ¬ ((q.out⁻¹ * ⟨g, hg⟩ * q.out : H) : G) ∈ H' := fun m => h (by
      have m2 : (q.out⁻¹ * ⟨g, hg⟩ * q.out : H) ∈ H'.subgroupOf H := m
      have := ‹(H'.subgroupOf H).Normal›.conj_mem _ m2 q.out
      simpa [mul_assoc] using this)
    rw [restrictConjCharacter, subgroupExtendByZero₃]
    exact dif_neg m
end grp
end SolubleTowers.InductionConfiguration
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.SolubleArtinAutomorphy
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem fld_of {F L : Fld} (fL : FiniteDimensional ℚ L) [FiniteDimensional ℚ F] (N : Subgroup (Gal F))
    (hN : ∀ g : Gal F, (g : G) ∈ Gal L → g ∈ N) :
    ∃ M : Fld, F ≤ M ∧ FiniteDimensional ℚ M ∧ RelativeGaloisSubgroup F M = N := by
  have fFL : FiniteDimensional ℚ (F ⊔ L : Fld) := inferInstance
  let H : Subgroup G := N.map (Gal F).subtype
  have mH : ∀ g, g ∈ H ↔ ∃ h : g ∈ Gal F, (⟨g, h⟩ : Gal F) ∈ N := fun g => by
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
    · rintro ⟨h, hg⟩; exact ⟨_, hg, rfl⟩
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := Gal (F ⊔ L)) (fun g hg => by
    rw [Gal_sup] at hg
    exact (mH g).2 ⟨hg.1, hN ⟨g, hg.1⟩ hg.2⟩) (isOpen_Gal _)
  let M : Fld := IntermediateField.fixedField H
  have e : Gal M = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
  refine ⟨M, fun x hx => ?_, (InfiniteGalois.isOpen_iff_finite M).1 (by change IsOpen (Gal M : Set G); rwa [e]), ?_⟩
  · exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 ((mH g).1 hg).1 x hx
  · ext g
    rw [Subgroup.mem_subgroupOf, e, mH]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.2, h⟩⟩

theorem ker_fld {F : Fld} [NumberField F] {n : ℕ} (ρ : Gal F →* Mat n ℂ) (h : HasFiniteLevel₅ ρ) :
    ∃ M : Fld, F ≤ M ∧ FiniteDimensional ℚ M ∧ RelativeGaloisSubgroup F M = ρ.ker := by
  obtain ⟨L, fL, hL⟩ := h
  exact fld_of fL _ fun g hg => hL g hg

theorem sol_step {F M : Fld} [NumberField F] {n : ℕ} {ρ : Gal F →* Mat n ℂ} (le : F ≤ M) (fd : FiniteDimensional ℚ M)
    (e : RelativeGaloisSubgroup F M = ρ.ker) (s : Sol ρ) : SolStep F M := by
  refine ⟨le, fd, ?_⟩
  show ∃ _ : (RelativeGaloisSubgroup F M).Normal, Group.IsSolvable (Gal F ⧸ RelativeGaloisSubgroup F M)
  rw [e]
  exact ⟨inferInstance, s⟩

theorem matchesAlmostEverywhere_zero₂ {k : Fld} [NumberField k] : MatchesAlmostEverywhere₂ (0 : Isob k) 0 :=
  ⟨fun π h => by simp at h, ∅, fun P hP _ g _ => by simp [satI]⟩

theorem Mt_finset_sum (hA : MtA) {k : Fld} [NumberField k] {I : Type} [Fintype I] (A : I → Isob k) (θ : I → G → ℂ)
    (h : ∀ i, MatchesAlmostEverywhere₂ (A i) (θ i)) : MatchesAlmostEverywhere₂ (∑ i, A i) (∑ i, θ i) := by
  refine Finset.induction_on (Finset.univ : Finset I) (by simpa using matchesAlmostEverywhere_zero₂) fun i s hi ih => ?_
  rw [Finset.sum_insert hi, Finset.sum_insert hi]
  exact (hA k _ _ _ _ (h i)).2.2.2.1 ih

theorem strongArtinTotallyComplex_of_induction (hP : SolubleStepInductionAllDegrees) (hV : VAg) (hA : MtA) : StrongArtinTotallyComplex := by
  intro F _ n ρ tc fl sol
  obtain ⟨M, le, fd, e⟩ := ker_fld ρ fl
  have nM : NumberField M := { to_charZero := inferInstance, to_finiteDimensional := fd }
  have pp : PP F M := hP _ F M tc (sol_step le fd e sol) (Nat.lt_succ_self _)
  obtain ⟨I, _, d, r, hr, hs⟩ := (hV F).2.2.2 n ρ fl
  have one : ∀ (i) (a : Gal F), (a : G) ∈ Gal M → r i a = 1 := fun i a ha =>
    (hr i).2 a (by
      have : a ∈ RelativeGaloisSubgroup F M := ha
      rw [e] at this
      exact this)
  have ex : ∀ i, ∃ π : CF F, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch (r i)) := fun i => pp (d i) (r i)
    ⟨M, fd, fun g hg => one i g hg⟩ (hr i).1 fun a b ha hb => by rw [one i a ha, one i b hb]
  choose π hπ using ex
  exact ⟨∑ i, {π i}, hs ▸ Mt_finset_sum hA _ _ hπ⟩
end SolubleTowers.SolubleArtinAutomorphy
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.SolubleArtinAutomorphy
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem sol_comp {Γ Γ' M : Type} [Group Γ] [Group Γ'] [MulOneClass M] (f : Γ' →* Γ) (ρ : Γ →* M)
    (h : Group.IsSolvable (Γ ⧸ ρ.ker)) : Group.IsSolvable (Γ' ⧸ (ρ.comp f).ker) := by
  have inj : Function.Injective (QuotientGroup.map (ρ.comp f).ker ρ.ker f (fun x hx => hx)) := by
    refine (injective_iff_map_eq_one _).2 fun a ha => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
    have h2 : ((f x : Γ) : Γ ⧸ ρ.ker) = 1 := ha
    exact (QuotientGroup.eq_one_iff x).2 ((QuotientGroup.eq_one_iff (f x)).1 h2)
  exact Group.isSolvable_of_isSolvable_injective inj

def twR {n : ℕ} {H : Type} [Group H] (ρ : H →* Mat n ℂ) (χ : H →* ℂˣ) : H →* Mat n ℂ where
  toFun g := (χ g : ℂ) • ρ g
  map_one' := by simp
  map_mul' a b := by
    show (χ (a * b) : ℂ) • ρ (a * b) = ((χ a : ℂ) • ρ a) * ((χ b : ℂ) • ρ b)
    rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

theorem e0 {H : Subgroup G} {A : Type} [Zero A] (f : H → A) (g : H) : subgroupExtendByZero₃ f (g : G) = f g := by
  simp [subgroupExtendByZero₃]

theorem Chf_ch_of_FL {k : Fld} {n : ℕ} (ρ : Gal k →* Mat n ℂ) (h : HasFiniteLevel₅ ρ) : Chf k (WeilDeligneTheory.ch ρ) :=
  ⟨n, ρ, h, fun g => e0 _ g⟩

theorem hasFiniteLevel_twist_character {k : Fld} {n : ℕ} {ρ : Gal k →* Mat n ℂ} {χ : Gal k →* ℂˣ} (a : HasFiniteLevel₅ ρ) (b : HasFiniteLevel₅ χ) : HasFiniteLevel₅ (twR ρ χ) := by
  obtain ⟨N, fN, hN⟩ := a
  obtain ⟨N', fN', hN'⟩ := b
  refine ⟨N ⊔ N', inferInstance, fun g hg => ?_⟩
  rw [Gal_sup] at hg
  show (χ g : ℂ) • ρ g = 1
  rw [hN g hg.1, hN' g hg.2]; simp

theorem charFn_chr {k : Fld} (χ : Gal k →* ℂˣ) (h : HasFiniteLevel₅ χ) : Chf k (subgroupExtendByZero₃ fun g => (χ g : ℂ)) := by
  refine ⟨1, twR 1 χ, hasFiniteLevel_twist_character ⟨⊥, inferInstance, fun _ _ => rfl⟩ h, fun g => ?_⟩
  rw [e0]
  show _ = ((χ g : ℂ) • (1 : Mat 1 ℂ)).trace
  simp

theorem ev_rho {F : Fld} {n : ℕ} (ρ : Gal F →* Mat n ℂ) (g : Gal F) :
    IsEigenvalueMultiset (ρ g).charpoly.roots (fun g => (ρ g).trace) g := fun j => by
  show _ = (ρ (g ^ j)).trace
  rw [map_pow, AutomorphicRepresentationsGL.tr_pow]

theorem ev_dbl {F : Fld} {n : ℕ} (ρ : Gal F →* Mat n ℂ) (ξ : Gal F →* ℂˣ) {t : Multiset ℂ} {g : Gal F}
    (h : IsEigenvalueMultiset t (fun g => (ρ g).trace) g) :
    IsEigenvalueMultiset (t + t.map ((ξ g : ℂ) * ·)) (fun g => (ρ g).trace * (1 + (ξ g : ℂ))) g := fun j => by
  have e : _ = (ρ (g ^ j)).trace := h j
  show _ = (ρ (g ^ j)).trace * (1 + (ξ (g ^ j) : ℂ))
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, mul_pow]
  rw [Multiset.sum_map_mul_left, e, map_pow ξ, Units.val_pow_eq_pow_val]
  ring

theorem ind_eq {F F₁ : Fld} [NumberField F] [NumberField F₁] {n : ℕ} {s σ η} (D : CycExt F F₁ 2 s σ η)
    (ρ : Gal F →* Mat n ℂ) (ξ : Gal F →* ℂˣ) (hξ : ∀ g, ξ g = 1 ↔ (g : G) ∈ Gal F₁) (g : Gal F) :
    induceCharacter (Gal F) (Gal F₁) (restrictConjCharacter (Gal F₁) 1 (WeilDeligneTheory.ch (ρ.comp (inc D.le)))) g = (ρ g).trace * (1 + (ξ g : ℂ)) := by
  obtain ⟨d, ed, hs⟩ := D.hom
  have kk : d.ker = (Gal F₁).subgroupOf (Gal F) := Subgroup.ext fun g => by
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ed]
  have sq : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := fun a => by
    have : (2 : ℕ) • (Multiplicative.toAdd a) = 0 := by rw [two_nsmul]; exact CharTwo.add_self_eq_zero _
    exact congrArg Multiplicative.ofAdd this
  have sur : Function.Surjective d := fun a => by
    have : a = 1 ∨ a = Multiplicative.ofAdd 1 := by
      have t : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
      exact t (Multiplicative.toAdd a)
    rcases this with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨_, hs⟩
  have card : Nat.card (Gal F ⧸ (Gal F₁).subgroupOf (Gal F)) = 2 := by
    have e := Subgroup.index_ker d
    rw [kk, MonoidHom.range_eq_top.2 sur] at e
    rw [Subgroup.index] at e
    rw [e]; simp
  have val : ∀ y : Gal F, restrictConjCharacter (Gal F₁) 1 (WeilDeligneTheory.ch (ρ.comp (inc D.le))) (y : G) =
      if (y : G) ∈ Gal F₁ then (ρ y).trace else 0 := fun y => by
    by_cases h : (y : G) ∈ Gal F₁
    · rw [if_pos h, restrictConjCharacter, subgroupExtendByZero₃, dif_pos h]
      simp only [inv_one, one_mul, mul_one]
      rw [WeilDeligneTheory.ch, subgroupExtendByZero₃, dif_pos h]
      rfl
    · rw [if_neg h, restrictConjCharacter, subgroupExtendByZero₃, dif_neg h]
  have cj : ∀ x : Gal F, ((x⁻¹ * g * x : Gal F) : G) ∈ Gal F₁ ↔ (g : G) ∈ Gal F₁ := fun x => by
    rw [← hξ, ← hξ, map_mul, map_mul, map_inv, mul_comm, mul_inv_cancel_left]
  have tr : ∀ x : Gal F, (ρ (x⁻¹ * g * x)).trace = (ρ g).trace := fun x => by
    rw [map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have e : (fun x : Gal F ⧸ (Gal F₁).subgroupOf (Gal F) =>
      restrictConjCharacter (Gal F₁) 1 (WeilDeligneTheory.ch (ρ.comp (inc D.le))) ((x.out⁻¹ * g * x.out : Gal F) : G)) =
      fun _ => if (g : G) ∈ Gal F₁ then (ρ g).trace else 0 := funext fun x => by
    rw [val]
    simp only [cj, tr]
  have fin : Finite (Gal F ⧸ (Gal F₁).subgroupOf (Gal F)) := Nat.finite_of_card_ne_zero (by rw [card]; norm_num)
  have := Fintype.ofFinite (Gal F ⧸ (Gal F₁).subgroupOf (Gal F))
  rw [induceCharacter, e0, e, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card]
  by_cases h : (g : G) ∈ Gal F₁
  · rw [if_pos h, (hξ g).2 h]; simp; ring
  · rw [if_neg h]
    have q : ((ξ g : ℂ)) ^ 2 = 1 := by
      have : ξ (g ^ 2) = 1 := (hξ _).2 ((ed _).1 (by rw [map_pow, sq]))
      rw [map_pow] at this
      have := congrArg Units.val this
      simpa using this
    rcases sq_eq_one_iff.1 q with a | a
    · exact absurd ((hξ g).1 (Units.ext a)) h
    · rw [a]; simp

def tv {F : Fld} [NumberField F] {n : ℕ} (ρ : Gal F →* Mat n ℂ) (v : AutomorphicTensorProduct.Pl F) : Multiset ℂ :=
  if h : ∃ w : PrimeWithFrobenius F, w.v = v then (ρ h.choose.g).charpoly.roots else 0

theorem eigenvalues_at_frobenius_of_unramified (hE : MtE) {F : Fld} [NumberField F] {n : ℕ} (ρ : Gal F →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ) (w : PrimeWithFrobenius F)
    (u : ∀ g : Gal F, (g : G) ∈ Ine w.P → ρ g = 1) : IsEigenvalueMultiset (tv ρ w.v) (fun g => (ρ g).trace) w.g := by
  have h : ∃ w' : PrimeWithFrobenius F, w'.v = w.v := ⟨w, rfl⟩
  rw [tv, dif_pos h]
  intro j
  have e := ((hE F).2.2.2 0 (fun g => (ρ g).trace) (Chf_ch_of_FL ρ fl)).2.2 w h.choose h.choose_spec.symm (fun g hg => by
    have m : g ∈ Gal F := hg.2
    have := e0 (fun g : Gal F => (ρ g).trace) ⟨g, m⟩
    rw [show subgroupExtendByZero₃ (fun g : Gal F => (ρ g).trace) g = _ from this, u ⟨g, m⟩ hg.1, map_one]) j
  exact (ev_rho ρ _ j).trans e.symm
end SolubleTowers.SolubleArtinAutomorphy
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SolubleArtinAutomorphy
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem sol_up {Γ Δ : Type} [Group Γ] [Group Δ] (K H : Subgroup Γ) [K.Normal] [H.Normal] (KN : Subgroup Δ) [KN.Normal]
    (e : Δ →* Γ) (he : ∀ h ∈ H, ∃ n, e n = h) (hk : ∀ n ∈ KN, e n ∈ K) (hKH : K ≤ H)
    (a : Group.IsSolvable (Γ ⧸ H)) (b : Group.IsSolvable (Δ ⧸ KN)) : Group.IsSolvable (Γ ⧸ K) := by
  let f : Δ ⧸ KN →* Γ ⧸ K := QuotientGroup.map KN K e hk
  let g : Γ ⧸ K →* Γ ⧸ H := QuotientGroup.map K H (MonoidHom.id Γ) fun x hx => hKH hx
  refine Group.isSolvable_of_ker_le_range f g fun a ha => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  have h2 : ((x : Γ) : Γ ⧸ H) = 1 := ha
  obtain ⟨n, rfl⟩ := he x ((QuotientGroup.eq_one_iff x).1 h2)
  exact ⟨(n : Δ ⧸ KN), rfl⟩

theorem sol_quot {Γ : Type} [Group Γ] (K K' : Subgroup Γ) [K.Normal] [K'.Normal] (h : K ≤ K')
    (a : Group.IsSolvable (Γ ⧸ K)) : Group.IsSolvable (Γ ⧸ K') := by
  refine Group.isSolvable_of_surjective (f := QuotientGroup.map K K' (MonoidHom.id Γ) fun x hx => h hx) fun a => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
  exact ⟨(x : Γ ⧸ K), rfl⟩

theorem tr_of {F : Fld} [NumberField F] (H : ∀ a ∈ F, ∀ φ : Qb →+* ℂ, (starRingEnd ℂ) (φ a) = φ a) :
    IsTotallyReal F := by
  refine ⟨fun v => ?_⟩
  rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
  obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb v.embedding
  ext x
  rw [ComplexEmbedding.conjugate_coe_eq, ← hφ, H x x.2]

variable {F : Fld} [NumberField F] {n : ℕ}

theorem rad_fld (tr : IsTotallyReal F) (ρ : Gal F →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ) (N : Subgroup (Gal F)) [N.Normal] (kN : ρ.ker ≤ N)
    (cN : ∀ (v : InfinitePlace F) (c : Gal F), WeilDeligneTheory.IsConjAt F v c → c ∈ N) :
    ∃ (L₀ : Fld) (_ : NumberField L₀), F ≤ L₀ ∧ IsTotallyReal L₀ ∧ GalOver F L₀ ∧ RelativeGaloisSubgroup F L₀ = N := by
  obtain ⟨L, fL, hL⟩ := fl
  obtain ⟨L₀, le, fd, e⟩ := fld_of fL N fun g hg => kN (hL g hg)
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fd }
  refine ⟨L₀, nL, le, tr_of fun x hx φ => ?_, ⟨le, fun g hg h hh => ?_⟩, e⟩
  · obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
    have cc : WeilDeligneTheory.IsConjAt F (InfinitePlace.mk (φ.comp (algebraMap F Qb))) c := ⟨φ, rfl, hc⟩
    have cG : c ∈ Gal F := WeilDeligneTheory.B.conj_mem (IsTotallyReal.isReal _) cc
    have m : (⟨c, cG⟩ : Gal F) ∈ RelativeGaloisSubgroup F L₀ := by rw [e]; exact cN _ _ cc
    have m' : c ∈ Gal L₀ := m
    rw [← hc, mem_Gal.1 m' x hx]
  · have hk : h ∈ Gal F := Gal_anti le hh
    have m : (⟨h, hk⟩ : Gal F) ∈ RelativeGaloisSubgroup F L₀ := hh
    rw [e] at m
    have m2 := ‹N.Normal›.conj_mem _ m ⟨g, hg⟩
    rw [← e] at m2
    exact m2

theorem sol_K {K L₀ : Fld} (a : F ≤ K) (b : K ≤ L₀) (ss : SolStep K L₀) (ρ : Gal F →* Mat n ℂ) (kN : ρ.ker ≤ RelativeGaloisSubgroup F L₀)
    (sN : Group.IsSolvable (RelativeGaloisSubgroup F L₀ ⧸ ρ.ker.subgroupOf (RelativeGaloisSubgroup F L₀))) : Group.IsSolvable (Gal K ⧸ (ρ.comp (inc a)).ker) := by
  obtain ⟨nH, sH⟩ := ss.2.2
  let e : RelativeGaloisSubgroup F L₀ →* Gal K := MonoidHom.mk' (fun x => ⟨x.1.1, Gal_anti b x.2⟩) (fun _ _ => rfl)
  refine sol_up _ (RelativeGaloisSubgroup K L₀) (ρ.ker.subgroupOf (RelativeGaloisSubgroup F L₀)) e (fun h hh => ⟨⟨⟨h, Gal_anti a h.2⟩, hh⟩, rfl⟩)
    (fun n hn => hn) (fun x hx => ?_) sH sN
  exact kN (show inc a x ∈ ρ.ker from hx)

theorem strongArtinTotallyReal_of_tower (hT : StrongArtinTower) (hBr : BrauerInductionGalois) (hw : TotallyRealFunctoriality.WeakInductionRealOrCM) (hB : MtB) (hV : VAg) (h1 : VirtualIrreducibleCuspidal) : StrongArtinSolubleTotallyReal := by
  intro F _ n ρ tr fl ir r
  obtain ⟨N, nN, kN, sN, cN⟩ := r
  obtain ⟨L₀, _, le, tL, gL, rfl⟩ := rad_fld tr ρ fl N kN cN
  obtain ⟨I, _, m, K, χ, hK, hθ⟩ := hBr F L₀ gL
  obtain ⟨hc, hs⟩ := hθ (WeilDeligneTheory.ch ρ) (Chf_ch_of_FL ρ fl)
  refine h1 F (WeilDeligneTheory.ch ρ) ⟨n, ρ, fl, ir, fun g => e0 _ g⟩ ((hV F).2.1 I m _ (WeilDeligneTheory.ch ρ) (fun i => ?_) hs)
  obtain ⟨a, b, c, d⟩ := hK i
  have fL : FiniteDimensional ℚ L₀ := inferInstance
  have fK : FiniteDimensional ℚ (K i) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion b).toLinearMap (IntermediateField.inclusion_injective b)
  have nK : NumberField (K i) := { to_charZero := inferInstance, to_finiteDimensional := fK }
  have tK : IsTotallyReal (K i) := tr_of fun x hx φ => AutomorphicRepresentationsGL.La.real_of tL (b hx) φ
  have flρ : HasFiniteLevel₅ (ρ.comp (inc a)) := by
    obtain ⟨L, fL, hL⟩ := fl
    exact ⟨L, fL, fun g hg => hL _ hg⟩
  have flχ : HasFiniteLevel₅ (χ i) := ⟨L₀, fL, d⟩
  have sK : Sol (twR (ρ.comp (inc a)) (χ i)) := by
    refine sol_quot (ρ.comp (inc a)).ker _ (fun x hx => ?_) (sol_K a b c ρ kN sN)
    have hx' : ρ (inc a x) = 1 := hx
    have m : (x : G) ∈ Gal L₀ := kN (show inc a x ∈ ρ.ker from hx)
    show ((χ i x : ℂˣ) : ℂ) • ρ (inc a x) = 1
    rw [hx', d x m]; simp
  obtain ⟨A, mA⟩ := hT (K i) n _ ⟨K i, nK, 0, tK, PrimeCyclicTowerLe.refl 0 _⟩ (hasFiniteLevel_twist_character flρ flχ) sK
  obtain ⟨X, uX, wX⟩ := hw F (K i) a (.inl tr) (.inl tK) A mA.1
  have mI := ((hB F (K i) a X A _).2 (Chf_ch_of_FL _ (hasFiniteLevel_twist_character flρ flχ)) mA uX).1 wX
  have eq : restrictConjCharacter (Gal (K i)) 1 (WeilDeligneTheory.ch (twR (ρ.comp (inc a)) (χ i))) =
      restrictConjCharacter (Gal (K i)) 1 (WeilDeligneTheory.ch ρ * subgroupExtendByZero₃ fun g => (χ i g : ℂ)) := by
    show subgroupExtendByZero₃ _ = subgroupExtendByZero₃ _
    congr 1
    funext g
    simp only [inv_one, one_mul, mul_one]
    rw [Pi.mul_apply, e0, show WeilDeligneTheory.ch ρ (g : G) = _ from e0 _ (⟨g, Gal_anti a g.2⟩ : Gal F),
      show WeilDeligneTheory.ch (twR (ρ.comp (inc a)) (χ i)) (g : G) = _ from e0 _ g]
    show (((χ i g : ℂˣ) : ℂ) • ρ (inc a g)).trace = _
    rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  rw [eq] at mI
  exact (hV F).2.2.1 X _ (hc i).2 mI
end SolubleTowers.SolubleArtinAutomorphy
end
end
section
open scoped Classical
open MulAction
noncomputable section
namespace SolubleTowers.MonomialStrongArtin
variable {Γ : Type} [Group Γ]

lemma out_mem (H : Subgroup Γ) (g : Γ) (x : Γ ⧸ H) : (g • x).out⁻¹ * g * x.out ∈ H := by
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq']
  conv_lhs => rw [← x.out_eq']
  rfl
def characterCocycle (H : Subgroup Γ) (χ : H →* ℂˣ) : Coc Γ (Γ ⧸ H) :=
  ⟨fun g x => χ ⟨_, out_mem H g x⟩, fun g h x => by
    show χ _ = χ _ * χ _
    rw [← map_mul]; congr 1; ext; simp [mul_smul, mul_assoc]⟩
lemma fix_iff (H : Subgroup Γ) (g : Γ) (x : Γ ⧸ H) : g • x = x ↔ x.out⁻¹ * g * x.out ∈ H := by
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]
  conv_lhs => rhs; rw [← x.out_eq']
  rfl
lemma coc_apply_of_smul_eq (H : Subgroup Γ) (χ : H →* ℂˣ) {g : Γ} {x : Γ ⧸ H} (h : g • x = x) :
    (characterCocycle H χ).1 g x = χ ⟨_, (fix_iff H g x).1 h⟩ := by
  show χ _ = _
  congr 1; ext; simp [h]
lemma coc_character_eq_indChar (H : Subgroup Γ) (χ : H →* ℂˣ) (g : Γ) : (characterCocycle H χ).ch g = SymmetricPowerDeduction.indChar H χ g := by
  refine finsum_congr fun x => ?_
  by_cases h : g • x = x
  · rw [if_pos h, coc_apply_of_smul_eq H χ h, dif_pos ((fix_iff H g x).1 h)]
  · rw [if_neg h, dif_neg (mt (fix_iff H g x).2 h)]
lemma coc_Kill_of_trivial_on_normal (H : Subgroup Γ) (χ : H →* ℂˣ) (N : Subgroup Γ) [hN : N.Normal] (h1 : N ≤ H)
    (h2 : ∀ g : H, g.1 ∈ N → χ g = 1) : (characterCocycle H χ).Kill N := fun n hn x => by
  have e : x.out⁻¹ * n * x.out ∈ N := by simpa using hN.conj_mem n hn x.out⁻¹
  have h := (fix_iff H n x).2 (h1 e)
  exact ⟨h, (coc_apply_of_smul_eq H χ h).trans (h2 _ e)⟩

lemma lift {Y I Z : Type} (O : Y → Z) (u : I → ℕ → Y) (o : I → Z) (h : ∀ i y, O y = o i → ∃ j, y = u i j)
    (s : Finset I) : ∀ A : Multiset Y, A.map O = s.val.map o → ∃ e : I → ℕ, A = s.val.map fun i => u i (e i) := by
  induction s using Finset.induction_on with
  | empty => intro A hA; exact ⟨fun _ => 0, by simpa using hA⟩
  | insert a s ha ih =>
    intro A hA
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons] at hA
    obtain ⟨y, hy, e⟩ := Multiset.mem_map.1 (hA ▸ Multiset.mem_cons_self _ _ : o a ∈ A.map O)
    obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, e, Multiset.cons_inj_right] at hA
    obtain ⟨f, rfl⟩ := ih B hA
    obtain ⟨j, rfl⟩ := h a y e
    refine ⟨Function.update f a j, ?_⟩
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Function.update_self]
    congr 1
    exact Multiset.map_congr rfl fun i hi => by
      rw [Function.update_of_ne fun e : i = a => ha (by subst e; exact hi)]
end SolubleTowers.MonomialStrongArtin

namespace SolubleTowers
open MonomialStrongArtin
theorem mono : Mono := fun Γ _ A _ _ n ρ hρ hc => by
  let N := A ⊓ ρ.ker
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  let σ := QuotientGroup.lift N ρ inf_le_right
  have : (A.map π).Normal := Subgroup.Normal.map inferInstance π hπ
  have hu : ∀ a b : Γ, ρ a = ρ b → ρ (a⁻¹ * b) = 1 := fun a b e => by
    rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]
  obtain ⟨I, _, m, H, χ, h, e⟩ := WeilDeligneTheory.Br.unpack (tr_mem' (A.map π) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul]
    exact QuotientGroup.eq.2 ⟨A.mul_mem (A.inv_mem (A.mul_mem ha hb)) (A.mul_mem hb ha),
      hu _ _ (by rw [map_mul, map_mul, hc a ha b hb])⟩) σ σ.map_mul)
  have hA : ∀ i, A ≤ (H i).comap π := fun i => Subgroup.map_le_iff_le_comap.1 (h i)
  refine ⟨I, inferInstance, m, fun i => (H i).comap π,
    fun i => characterCocycle _ ((χ i).comp (π.subgroupComap (H i))), fun i => ⟨hA i, coc_Kill_of_trivial_on_normal _ _ N
      (inf_le_left.trans (hA i)) fun g hg => ?_⟩, fun g => ?_⟩
  · rw [MonoidHom.comp_apply, ← (χ i).map_one]; congr 1
    exact Subtype.ext ((QuotientGroup.eq_one_iff _).2 hg)
  · refine (e (π g)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [coc_character_eq_indChar, SymmetricPowerDeduction.GlobalParameters₂.indChar_comap π hπ (H i) _ (fun _ => Iff.rfl) (χ i) _ (fun _ _ => rfl) g]

theorem equalOrbitSums_holds : EqualOrbitSums := fun Y I _ T p A z hp hT h => by
  let O : Y → Set Y := fun y => Set.range fun j => T^[j] y
  have h1 : ∀ y, O (T y) = O y := fun y => by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨j + 1, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨j + (p - 1), ?_⟩
      show T^[j + (p - 1) + 1] y = T^[j] y
      rw [show j + (p - 1) + 1 = j + p by omega, Function.iterate_add_apply, hT]
  have h2 : ∀ j, O ∘ T^[j] = O := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => funext y; rw [Function.comp_apply, Function.iterate_succ_apply', h1]; exact congrFun ih y
  have h3 := congrArg (Multiset.mapAddMonoidHom O) h
  simp only [map_sum, Multiset.coe_mapAddMonoidHom, Multiset.map_map, h2, ← Function.comp_assoc,
    Finset.sum_const, Finset.card_range] at h3
  refine lift O (fun i j => T^[j] (z i)) (O ∘ z) (fun i y e => ?_) _ A
    (Multiset.ext' fun b => Nat.eq_of_mul_eq_mul_left hp (by
      simpa only [Multiset.count_nsmul] using congrArg (Multiset.count b) h3))
  obtain ⟨j, hj⟩ : y ∈ O (z i) := (show O y = O (z i) from e) ▸ ⟨0, rfl⟩
  exact ⟨j, hj.symm⟩
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem BrauerQuotientLemmas.kap0 (xg : GaloisCharactersWithGivenValues) (tw : TwF) (me : MtE) : Kap := by
  intro F L _ T z fdL go hz
  let N := (Gal L).subgroupOf (Gal F)
  have := finiteIndex_gal_of_finiteDimensional L
  have : N.FiniteIndex := inferInstance
  have : Finite (Gal F ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (Gal F ⧸ N)
  have ch := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨-, -, h3, -⟩ := me F
  have off : ∀ (B : Finset ℕ) (P : Ideal Zb), (∀ p ∈ B.filter Nat.Prime, (p : Zb) ∉ P) → Off B P := fun B P h p m pp =>
    h p (Finset.mem_filter.2 ⟨m, pp⟩)
  have pr : ∀ B : Finset ℕ, ∀ p ∈ B.filter Nat.Prime, p.Prime := fun B p m => (Finset.mem_filter.1 m).2
  obtain ⟨B, hB⟩ := h3 T
  have ex : ∀ q : Gal F ⧸ N, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (PolarisedDeformation.pt F P hP).v ∉ T ∧ IsFrob F P φ ∧
      φ⁻¹ * (q.out : G) ∈ Gal L := fun q => by
    obtain ⟨P, hP, o, -, φ, f, e⟩ := ch F L fdL go q.out q.out.2 (B.filter Nat.Prime) (pr B)
    exact ⟨P, hP, φ, hB P hP (off B P o), f, e⟩
  choose P hP φ hT hφ hL using ex
  let T2 : Finset (AutomorphicTensorProduct.Pl F) := T ∪ Finset.univ.image fun q => (PolarisedDeformation.pt F (P q) (hP q)).v
  obtain ⟨B2, hB2⟩ := h3 T2
  obtain ⟨Pu, Pm, o, -, -⟩ := ch F L fdL go 1 (one_mem _) (B2.filter Nat.Prime) (pr B2)
  let z' : AutomorphicTensorProduct.Pl F → ℂˣ := fun v => if v ∈ T then z v else 1
  have fo : ∀ v ∈ T2, IsOfFinOrder (z' v) := fun v _ => by
    by_cases h : v ∈ T
    · simpa [z', h] using hz v h
    · simp [z', h]
  obtain ⟨χ, fl, -, hχ, -⟩ := xg F T2 z' (PolarisedDeformation.pt F Pu Pm).v 1 fo (hB2 Pu Pm (off B2 Pu o)) one_pos (one_dvd _)
  obtain ⟨F', hs, hk⟩ := tw.2.2.2.2.1 F χ fl
  refine ⟨F', χ, hs, hk, fun g hg => ?_, fun Q hQ hv g hg => ?_⟩
  · let q : Gal F ⧸ N := QuotientGroup.mk ⟨g, hg⟩
    have k1 : χ ⟨φ q, (hφ q).1⟩ = 1 := by
      have := hχ (P q) (hP q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ q))) ⟨φ q, (hφ q).1⟩
        (Subgroup.subset_closure (hφ q))
      rw [this]; simp [z', hT q]
    refine ⟨φ q, (hk ⟨φ q, (hφ q).1⟩).2 k1, ?_⟩
    have e : (q.out : Gal F)⁻¹ * ⟨g, hg⟩ ∈ N := QuotientGroup.eq.1 (QuotientGroup.out_eq' q)
    have e' : (q.out : G)⁻¹ * g ∈ Gal L := e
    have := mul_mem (hL q) e'
    simpa [mul_assoc] using this
  · have := hχ Q hQ (Finset.mem_union_left _ hv) g hg
    rw [this]; simp [z', hv]

namespace BrauerQuotientLemmas
section grp
variable {Γ : Type} [Group Γ] (H : Subgroup Γ)

theorem one_ap {X : Type} [MulAction Γ X] (e : Coc Γ X) (x : X) : e.1 1 x = 1 := by
  have := e.cocycle_mul₂ 1 1 x
  simpa using this

theorem conj_ap {X : Type} [MulAction Γ X] (e : Coc Γ X) (a b : Γ) (x : X) (hb : b • x = x) :
    e.1 (a * b * a⁻¹) (a • x) = e.1 b x := by
  have h1 := e.cocycle_mul₂ (a * b) a⁻¹ (a • x)
  have h2 := e.cocycle_mul₂ a b x
  have h3 := e.cocycle_mul₂ a⁻¹ a x
  rw [inv_mul_cancel, one_ap] at h3
  rw [inv_smul_smul] at h1
  rw [hb] at h2
  rw [h1, h2, mul_comm (e.1 a x), mul_assoc, mul_comm (e.1 a x), ← h3, mul_one]

theorem fix_iff (g a : Γ) : g • (a : Γ ⧸ H) = (a : Γ ⧸ H) ↔ a⁻¹ * g * a ∈ H := by
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
  constructor
  · intro h
    have := H.inv_mem h
    simpa [mul_assoc] using this
  · intro h
    have := H.inv_mem h
    simpa [mul_assoc] using this

theorem induced_cocycle_fixed_term_eq {ψ : H →* ℂˣ} (e : Coc Γ (Γ ⧸ H)) (he : ∀ h : H, e.1 h ((1 : Γ) : Γ ⧸ H) = ψ h) (g : Γ) (x : Γ ⧸ H) (d : Decidable (g • x = x)) :
    (if g • x = x then (e.1 g x : ℂ) else 0) =
      if h : x.out⁻¹ * g * x.out ∈ H then (ψ ⟨_, h⟩ : ℂ) else 0 := by
  have xe : ((x.out : Γ) : Γ ⧸ H) = x := QuotientGroup.out_eq' x
  have f := fix_iff H g x.out
  rw [xe] at f
  by_cases h : x.out⁻¹ * g * x.out ∈ H
  · rw [if_pos (f.2 h), dif_pos h, ← he ⟨_, h⟩]
    have hb : (x.out⁻¹ * g * x.out) • ((1 : Γ) : Γ ⧸ H) = ((1 : Γ) : Γ ⧸ H) := by
      have := (fix_iff H (x.out⁻¹ * g * x.out) 1).2 (by simpa using h)
      exact this
    have := conj_ap e x.out (x.out⁻¹ * g * x.out) _ hb
    have e1 : x.out * (x.out⁻¹ * g * x.out) * x.out⁻¹ = g := by group
    have e2 : x.out • ((1 : Γ) : Γ ⧸ H) = x := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, xe]
    rw [e1, e2] at this
    rw [this]
  · rw [if_neg (fun c => h (f.1 c)), dif_neg h]

theorem exists_cocycle_character_eq_indChar (eg : Eig) [Finite (Γ ⧸ H)] (ψ : H →* ℂˣ) (N : Subgroup Γ) [N.Normal] (hN : N ≤ H)
    (hψ : ∀ n (h : n ∈ N), ψ ⟨n, hN h⟩ = 1) :
    ∃ e : Coc Γ (Γ ⧸ H), e.Kill N ∧ ∀ g, e.ch g = SymmetricPowerDeduction.indChar H ψ g := by
  let x₀ : Γ ⧸ H := ((1 : Γ) : Γ ⧸ H)
  have st : MulAction.stabilizer Γ x₀ = H := MulAction.stabilizer_quotient H
  let ψ' : MulAction.stabilizer Γ x₀ →* ℂˣ := ψ.comp (Subgroup.inclusion st.le)
  have trs : Trs (Γ ⧸ H) (⊤ : Subgroup Γ) := ⟨⟨x₀⟩, fun x y => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨b * a⁻¹, trivial, ?_⟩
    rw [MulAction.Quotient.smul_mk, smul_eq_mul]; simp⟩
  obtain ⟨e, e1, e2⟩ := (eg.2 Γ (Γ ⧸ H) (1 : Coc Γ (Γ ⧸ H)) 1).2.2.2.2.2.2 x₀ ψ' trs
  refine ⟨e, e2 N inferInstance fun n hn => ⟨st.ge (hN hn), hψ n hn⟩, fun g => ?_⟩
  exact finsum_congr fun x => induced_cocycle_fixed_term_eq H e (ψ := ψ) (fun h => e1 ⟨h, st.ge h.2⟩) g x _
end grp
end BrauerQuotientLemmas
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace BrauerQuotientLemmas

theorem res_ap (H : Subgroup G) (f : G → ℂ) (y : G) : restrictConjCharacter H 1 f y = if y ∈ H then f y else 0 := by
  by_cases h : y ∈ H <;> simp [restrictConjCharacter, subgroupExtendByZero₃, h]

theorem proj {F K : Fld} (θ : G → ℂ) (hθ : Chf F θ) (χ : Gal K →* ℂˣ) (ψ : RelativeGaloisSubgroup F K →* ℂˣ)
    (hψ : ∀ (g : Gal F) (h : (g : G) ∈ Gal K), ψ ⟨g, h⟩ = χ ⟨g, h⟩) [Finite (Gal F ⧸ RelativeGaloisSubgroup F K)] (g : Gal F) :
    induceCharacter (Gal F) (Gal K) (restrictConjCharacter (Gal K) 1 (θ * subgroupExtendByZero₃ fun g => (χ g : ℂ))) g = θ g * SymmetricPowerDeduction.indChar (RelativeGaloisSubgroup F K) ψ g := by
  obtain ⟨n, ρ, -, hρ⟩ := hθ
  have := Fintype.ofFinite (Gal F ⧸ RelativeGaloisSubgroup F K)
  have cj : ∀ a : Gal F, θ ((a⁻¹ * g * a : Gal F) : G) = θ g := fun a => by
    rw [hρ, hρ, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul, ← map_mul]
    simp
  rw [induceCharacter, subgroupExtendByZero₃, dif_pos g.2, SymmetricPowerDeduction.indChar, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  show restrictConjCharacter (Gal K) 1 _ ((x.out⁻¹ * g * x.out : Gal F) : G) = _
  rw [res_ap]
  by_cases h : x.out⁻¹ * g * x.out ∈ RelativeGaloisSubgroup F K
  · have h' : ((x.out⁻¹ * g * x.out : Gal F) : G) ∈ Gal K := h
    rw [if_pos h', dif_pos h, Pi.mul_apply, cj, subgroupExtendByZero₃, dif_pos h', hψ _ h']
  · have h' : ((x.out⁻¹ * g * x.out : Gal F) : G) ∉ Gal K := h
    rw [if_neg h', dif_neg h, mul_zero]

theorem isGaloisCharacter_twist_restrict {F K L : Fld} [FiniteDimensional ℚ L] (l : F ≤ K) (θ : G → ℂ) (hθ : Chf F θ) (χ : Gal K →* ℂˣ)
    (t : ∀ g : Gal K, (g : G) ∈ Gal L → χ g = 1) : Chf K (θ * subgroupExtendByZero₃ fun g => (χ g : ℂ)) := by
  obtain ⟨n, ρ, ⟨N, fN, hN⟩, hρ⟩ := hθ
  let i : Gal K →* Gal F := Subgroup.inclusion (Gal_anti l)
  refine ⟨n, { toFun := fun g => (χ g : ℂ) • ρ (i g), map_one' := by simp, map_mul' := fun a b => ?_ },
    ⟨N ⊔ L, inferInstance, fun g hg => ?_⟩, fun g => ?_⟩
  · simp only [map_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm (χ b : ℂ)]
  · have h1 : (g : G) ∈ Gal N := Gal_anti le_sup_left hg
    have h2 : (g : G) ∈ Gal L := Gal_anti le_sup_right hg
    show (χ g : ℂ) • ρ (i g) = 1
    rw [t g h2, hN (i g) h1]; simp
  · show θ g * subgroupExtendByZero₃ _ (g : G) = ((χ g : ℂ) • ρ (i g)).trace
    rw [subgroupExtendByZero₃, dif_pos g.2, Matrix.trace_smul, ← hρ (i g), smul_eq_mul, mul_comm]
    rfl
end BrauerQuotientLemmas

theorem BrauerQuotientLemmas.brauer_induction_galois (eg : Eig) (mi : MonomialRepresentationOfCocycle) (va : VAg) : BrauerInductionGalois := by
  intro F L _ _ go
  have hL := go.1
  let N := (Gal L).subgroupOf (Gal F)
  have nN : N.Normal := ⟨fun a ha g => go.2 g g.2 a ha⟩
  have := finiteIndex_gal_of_finiteDimensional L
  have : N.FiniteIndex := inferInstance
  have : Finite (Gal F ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨I, hI, n, H, χ, hnil, hsum⟩ := CMBaseChange.brauer_induction_nilpotent (Gal F ⧸ N)
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have k1 : ∀ g : Gal F, π g = 1 ↔ (g : G) ∈ Gal L := fun g => QuotientGroup.eq_one_iff (N := N) g
  choose E fd l1 l2 hE using fun i => _root_.ClassFieldsTheory.A.ex_E hL π k1 (H i)
  let p : ∀ i, Gal (E i) →* H i := fun i =>
    (π.comp (Subgroup.inclusion (Gal_anti (l1 i)))).codRestrict _ fun g => (hE i _).1 g.2
  let ψ : ∀ i, RelativeGaloisSubgroup F (E i) →* ℂˣ := fun i =>
    (χ i).comp ((π.comp (Subgroup.subtype _)).codRestrict _ fun g => (hE i _).1 g.2)
  have pk : ∀ i (g : Gal (E i)), p i g = 1 ↔ (g : G) ∈ Gal L := fun i g =>
    Subtype.ext_iff.trans (k1 ⟨g, Gal_anti (l1 i) g.2⟩)
  have ps : ∀ i, Function.Surjective (p i) := fun i y => by
    obtain ⟨g, hg⟩ := hπ y
    exact ⟨⟨g, (hE i g).2 (hg ▸ y.2)⟩, Subtype.ext hg⟩
  have tr : ∀ i (g : Gal (E i)), (g : G) ∈ Gal L → ((χ i).comp (p i)) g = 1 := fun i g hg => by
    simp [(pk i g).2 hg]
  have hψ : ∀ i (g : Gal F) (h : (g : G) ∈ Gal (E i)), ψ i ⟨g, h⟩ = ((χ i).comp (p i)) ⟨g, h⟩ := fun i g h => rfl
  have le : ∀ i, N ≤ RelativeGaloisSubgroup F (E i) := fun i g hg => Gal_anti (l2 i) hg
  have fq : ∀ i, Finite (Gal F ⧸ RelativeGaloisSubgroup F (E i)) := fun i => by
    have := fd i
    have := finiteIndex_gal_of_finiteDimensional (E i)
    have : (RelativeGaloisSubgroup F (E i)).FiniteIndex := inferInstance
    exact Subgroup.finite_quotient_of_finiteIndex
  have tψ : ∀ i n (h : n ∈ N), ψ i ⟨n, le i h⟩ = 1 := fun i n h => tr i ⟨n, Gal_anti (l2 i) h⟩ h
  choose e ek ec using fun i => BrauerQuotientLemmas.exists_cocycle_character_eq_indChar (RelativeGaloisSubgroup F (E i)) eg (ψ i) N (le i) (tψ i)
  have cm : ∀ i, Chf F (subgroupExtendByZero₃ (e i).ch) := fun i =>
    (mi F F L L (Gal F ⧸ RelativeGaloisSubgroup F (E i)) (e i) ((1 : Gal F) : Gal F ⧸ RelativeGaloisSubgroup F (E i)) le_rfl hL go inferInstance (ek i)
      fun a ha x => ((ek i) a ha x).1).1
  refine ⟨I, hI, n, E, fun i => (χ i).comp (p i), fun i => ⟨l1 i, l2 i, ?_, tr i⟩, fun θ hθ => ⟨fun i => ?_, fun g hg => ?_⟩⟩
  · let S := (Gal L).subgroupOf (Gal (E i))
    have nS : S.Normal := ⟨fun a ha g => go.2 g (Gal_anti (l1 i) g.2) a ha⟩
    refine ⟨l2 i, inferInstance, nS, ?_⟩
    let f : Gal (E i) ⧸ S →* H i := QuotientGroup.lift S (p i) fun g hg => (pk i g).2 hg
    have fi : Function.Injective f := (injective_iff_map_eq_one f).2 fun x => by
      induction x using QuotientGroup.induction_on with
      | H g => exact fun h => (QuotientGroup.eq_one_iff g).2 ((pk i g).1 h)
    have := hnil i
    exact Group.isSolvable_of_isSolvable_injective fi
  · have := fq i
    refine ⟨BrauerQuotientLemmas.isGaloisCharacter_twist_restrict (L := L) (l1 i) θ hθ _ (tr i), ?_⟩
    obtain ⟨m, ρ, fl, hρ⟩ := ((va F).1 θ (subgroupExtendByZero₃ (e i).ch) hθ (cm i)).2.1
    refine ⟨m, ρ, fl, fun g => ?_⟩
    rw [← hρ, BrauerQuotientLemmas.proj θ hθ _ (ψ i) (hψ i) g, Pi.mul_apply, subgroupExtendByZero₃, dif_pos g.2, ec i]
  · let g' : Gal F := ⟨g, hg⟩
    have e1 : ∀ i, induceCharacter (Gal F) (Gal (E i)) (restrictConjCharacter (Gal (E i)) 1 (θ * subgroupExtendByZero₃ fun g => (((χ i).comp (p i)) g : ℂ))) g =
        θ g * SymmetricPowerDeduction.indChar (H i) (χ i) (π g') := fun i => by
      have := fq i
      rw [show g = (g' : G) from rfl, BrauerQuotientLemmas.proj θ hθ _ (ψ i) (hψ i) g']
      exact congrArg _ (SymmetricPowerDeduction.GlobalParameters₂.indChar_comap π hπ (H i) _ (fun g => hE i g) (χ i) (ψ i) (fun _ _ => rfl) g')
    simp only [e1]
    have := hsum (π g')
    calc θ g = θ g * ∑ i, (n i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) (π g') := by rw [this, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
end SolubleTowers
end
end
section
namespace SolubleTowers
theorem brQ (eg : Eig) (mi : MonomialRepresentationOfCocycle) (va : VAg) : BrauerInductionGalois := BrauerQuotientLemmas.brauer_induction_galois eg mi va
theorem kap (xg : GaloisCharactersWithGivenValues) (tw : TwF) (me : MtE) : Kap := BrauerQuotientLemmas.kap0 xg tw me
end SolubleTowers
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace MarkedCocycles

lemma gal_over {F M : Fld} (h : SolStep F M) : GalOver F M :=
  ⟨h.1, fun g hg x hx => by
    obtain ⟨hn, -⟩ := h.2.2
    have hxF : x ∈ Gal F := Gal_anti h.1 hx
    have := hn.conj_mem ⟨x, hxF⟩ (Subgroup.mem_subgroupOf.2 hx) ⟨g, hg⟩
    exact Subgroup.mem_subgroupOf.1 this⟩

lemma exists_place (hM : MtE) (c : Cfg) : ∃ w : PrimeWithFrobenius c.F, c.sys.In w ≤ c.sys.A := by
  obtain ⟨B, hB⟩ := (hM c.F).2.1 c.M inferInstance
  obtain ⟨P, hP, off, -⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ c.F c.M c.sol.2.1 (gal_over c.sol) 1 (one_mem _) (B.filter Nat.Prime)
    fun p m => (Finset.mem_filter.1 m).2
  have o : Off B P := fun p m pp => off p (Finset.mem_filter.2 ⟨m, pp⟩)
  obtain ⟨w, rfl⟩ := (hM c.F).1 P hP
  exact ⟨w, fun g hg => Subgroup.mem_subgroupOf.2 (hB _ w.hP o (Subgroup.mem_subgroupOf.1 hg))⟩

lemma chf (hI : MonomialRepresentationOfCocycle) (c : Cfg) {X : Type} [MulAction (Gal c.F) X] (d : Coc (Gal c.F) X) (a : c.sys.Adm d) (x : X) :
    Chf c.F (subgroupExtendByZero₃ d.ch) := by
  obtain ⟨hf, fx, N, ⟨L, fL, gL, rfl⟩, k⟩ := a
  haveI := hf
  exact (hI c.F c.F c.M L X d x le_rfl c.sol.1 (gal_over c.sol) fL k fx).1

theorem m12 (E : Eig) (hT : TPu) (hA : MtA) (hI : MonomialRepresentationOfCocycle) (hV : VAg) (hM : MtE) : VirtualAutomorphyStep := by
  intro c ax t11 X _ e he tr
  haveI : Finite X := he.1
  obtain ⟨N, hN, hK⟩ := he.2.2
  obtain ⟨w, hw⟩ := exists_place hM c
  obtain ⟨χ, ad, -, -, -, -, i, hi, x₀, ho, h1⟩ := ax.mark X he.1 he.2.1 tr N hN w w 1 1 5 hw hw (Or.inr ⟨rfl, rfl⟩)
    (fun _ => ⟨IsOfFinOrder.one, rfl⟩) (fun _ => ⟨IsOfFinOrder.one, rfl⟩) (by norm_num)
  have bs := ax.base
  have lv := bs.2.2.2.2.2.1
  have m : OrderFiveMarking c.sys.A N χ i x₀ := ⟨(lv _ bs.2.2.2.2.1).1, (lv N hN).1, he.2.1, tr, hi, ho, h1⟩
  obtain ⟨ok1, ok2, o₀, hoff, hdiag⟩ := main E bs he ad hN hK m
  obtain ⟨y₁, m₁⟩ := t11 X (e * χ) ok1
  obtain ⟨y₂, m₂⟩ := t11 X χ ok2
  obtain ⟨⟨x⟩, -⟩ := tr
  have c1 : Chf c.F (subgroupExtendByZero₃ (e * χ).ch) := chf hI c _ ok1.1 x
  have c2 : Chf c.F (subgroupExtendByZero₃ χ.ch) := chf hI c _ ok2.1 x
  have c3 : Chf c.F (fun g => subgroupExtendByZero₃ χ.ch g⁻¹) := ((hV c.F).1 _ _ c2 c2).2.2
  have cZ := ((hV c.F).1 _ _ c1 c3).2.1
  have d2 : MatchesAlmostEverywhere₂ (dualI {y₂}) (fun g => subgroupExtendByZero₃ χ.ch g⁻¹) := (hA c.F {y₂} 0 _ 0 m₂).2.2.2.2.2.1
  have a1 := hA c.F {y₁} (dualI {y₂}) _ (fun g => subgroupExtendByZero₃ χ.ch g⁻¹) m₁
  obtain ⟨Z, uZ, wZ⟩ := hT c.F (Or.inr c.tc) {y₁} (dualI {y₂}) m₁.1 d2.1 (a1.2.2.2.2.2.2.1 c1)
  have mZ := (a1.2.2.2.2.2.2.2.1 Z d2 uZ).1 wZ
  have vZ := (hV c.F).2.2.1 Z _ cZ mZ
  haveI : Fintype (MulAction.orbitRel.Quotient (Gal c.F) (X × X)) := Fintype.ofFinite _
  have vO : ∀ o : {o // o ≠ o₀}, IsVirtuallyAutomorphic c.F (subgroupExtendByZero₃ (((e * χ).prod χ⁻¹).orb o.1.out).ch) := fun o => by
    obtain ⟨y, my⟩ := t11 _ _ (hoff o.1 o.2)
    exact (hV c.F).2.2.1 {y} _ (chf hI c _ (hoff o.1 o.2).1 ⟨o.1.out, MulAction.mem_orbit_self _⟩) my
  refine (hV c.F).2.1 (Option {o // o ≠ o₀}) (fun i => i.elim 1 fun _ => -1)
    (fun i => i.elim (subgroupExtendByZero₃ (e * χ).ch * fun g => subgroupExtendByZero₃ χ.ch g⁻¹) fun o => subgroupExtendByZero₃ (((e * χ).prod χ⁻¹).orb o.1.out).ch) _ ?_ ?_
  · rintro (_ | o)
    · exact vZ
    · exact vO o
  · intro g hg
    have hg' : g⁻¹ ∈ Gal c.F := inv_mem hg
    let g' : Gal c.F := ⟨g, hg⟩
    have i1 : subgroupExtendByZero₃ (e * χ).ch g = (e * χ).ch g' := subgroupExtendByZero_of_mem₂ _ hg
    have i2 : subgroupExtendByZero₃ χ.ch g⁻¹ = χ.ch g'⁻¹ := subgroupExtendByZero_of_mem₂ _ hg'
    have i3 : subgroupExtendByZero₃ e.ch g = e.ch g' := subgroupExtendByZero_of_mem₂ _ hg
    have i4 : ∀ o : {o // o ≠ o₀}, subgroupExtendByZero₃ (((e * χ).prod χ⁻¹).orb o.1.out).ch g = (((e * χ).prod χ⁻¹).orb o.1.out).ch g' :=
      fun _ => subgroupExtendByZero_of_mem₂ _ hg
    have p1 := ((E.2 (Gal c.F) X (e * χ) g').2.2.2.2.2.1 X χ⁻¹).1
    have p2 := (E.2 (Gal c.F) X χ g').2.2.2.2.1
    have p3 := (E.2 (Gal c.F) (X × X) ((e * χ).prod χ⁻¹) g').2.2.2.1
    rw [finsum_eq_sum_of_fintype, Fintype.sum_eq_add_sum_subtype_ne _ o₀, hdiag, p1, p2] at p3
    rw [Fintype.sum_option]
    simp only [Option.elim, Pi.mul_apply, i1, i2, i3, i4, Int.cast_one, Int.cast_neg, one_mul, neg_mul, Finset.sum_neg_distrib]
    rw [p3]
    ring
end MarkedCocycles
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise Matrix
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
namespace MarkedCocycles

theorem one_dim {H : Type} [Group H] {n : ℕ} (ρ : H →* Mat n ℂ) (irr : Irred ρ) (cm : ∀ a b, ρ a * ρ b = ρ b * ρ a) : n = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, irr.1⟩⟩
  have scal : ∀ g, ∃ μ : ℂ, ρ g = μ • 1 := by
    intro g
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (ρ g))
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨μ, ?_⟩
    have comm : ∀ h, ρ h * (ρ g - μ • 1) = (ρ g - μ • 1) * ρ h := fun h => by
      rw [mul_sub, sub_mul, cm h g]
      simp
    rcases irr.schur irr _ comm with h0 | ⟨B, hB1, hB2⟩
    · exact sub_eq_zero.1 h0
    · exfalso
      have e : (ρ g - μ • 1) *ᵥ v = 0 := by
        have := hv.apply_eq_smul
        rw [Matrix.toLin'_apply] at this
        rw [Matrix.sub_mulVec, this, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
      have : v = 0 := by
        have := congrArg (B *ᵥ ·) e
        simpa [Matrix.mulVec_mulVec, hB2] using this
      exact hv.2 this
  let v₀ : Fin n → ℂ := Pi.single ⟨0, irr.1⟩ 1
  have hne : v₀ ≠ 0 := fun h => by
    have := congrFun h ⟨0, irr.1⟩
    simp [v₀] at this
  have st : ∀ g, ∀ v ∈ Submodule.span ℂ {v₀}, ρ g *ᵥ v ∈ Submodule.span ℂ {v₀} := fun g v hv => by
    obtain ⟨μ, h⟩ := scal g
    rw [h, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact Submodule.smul_mem _ _ hv
  rcases irr.2 _ st with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) hne
  · have := finrank_span_singleton (K := ℂ) hne
    rw [h, finrank_top, Module.finrank_fin_fun] at this
    exact this

theorem mt0 {k : Fld} [NumberField k] : MatchesAlmostEverywhere₂ (0 : Isob k) 0 :=
  ⟨fun π m => absurd m (Multiset.notMem_zero _), ∅, fun P hP _ g _ => by simp [satI]⟩

theorem aux_self (Ar : ArtinReciprocityForCharacters) (hA : MtA) (F : Fld) [NumberField F] : PP F F := by
  intro n ρ fl irr cm
  have n1 : n = 1 := one_dim ρ irr fun a b => cm a b a.2 b.2
  subst n1
  let φ : Gal F →* ℂ :=
    { toFun := fun g => ρ g 0 0, map_one' := by simp, map_mul' := fun a b => by simp [Matrix.mul_apply] }
  let χ : Gal F →* ℂˣ := φ.toHomUnits
  have hχ : ∀ g, (χ g : ℂ) = ρ g 0 0 := fun g => by simp [χ, φ]
  have fχ : HasFiniteLevel₅ χ := by
    obtain ⟨N, fN, hN⟩ := fl
    exact ⟨N, fN, fun g hg => Units.ext (by rw [hχ, hN g hg]; simp)⟩
  obtain ⟨η, art, -⟩ := (Ar F).1 χ fχ
  have o := ((hA F 0 0 0 0 mt0).2.2.2.2.2.2.2.2.1 χ η fχ art).2.1
  have o' : MatchesAlmostEverywhere₂ (CMBaseChange.heckeCharIsobaric η) (WeilDeligneTheory.ch ρ) := (hA F _ 0 _ (WeilDeligneTheory.ch ρ) o).1 fun g hg => by
    rw [WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg, hχ]
    simp [Matrix.trace]
  exact ⟨_, o'⟩

theorem fieldPair_property_of_configuration (Mo : Mono) (hV : VAg) (Vi : VirtualIrreducibleCuspidal) (c : Cfg) (t : TransitiveVirtuallyAutomorphic c) : PP c.F c.M := by
  intro n ρ fl irr cm
  have fl' := fl
  obtain ⟨N, fN, hN⟩ := fl'
  have fM : FiniteDimensional ℚ c.M := c.sol.2.1
  obtain ⟨nA, -⟩ := c.sol.2.2
  haveI : (RelativeGaloisSubgroup c.F c.M).Normal := nA
  haveI : (RelativeGaloisSubgroup c.F c.M).FiniteIndex := by
    have := gal_fi fM
    infer_instance
  have le1 : RelativeGaloisSubgroup c.F N ≤ ρ.ker := fun g hg => hN g (Subgroup.mem_subgroupOf.1 hg)
  haveI : (RelativeGaloisSubgroup c.F N).FiniteIndex := by
    have := gal_fi fN
    infer_instance
  have fk : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le le1
  obtain ⟨I, _, m, H, cc, h1, h2⟩ := Mo (Gal c.F) (RelativeGaloisSubgroup c.F c.M) n ρ fk
    (fun a ha b hb => cm a b (Subgroup.mem_subgroupOf.1 ha) (Subgroup.mem_subgroupOf.1 hb))
  obtain ⟨L, fL, nL, l1, l2⟩ := exists_normal_gal_le_gal fN fM
  have leM : c.M ≤ L := fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (l2 hg) x hx
  have gL : GalOver c.F L := ⟨c.sol.1.trans leM, fun g _ h hh => nL.conj_mem h hh g⟩
  have hl : RelativeGaloisSubgroup c.F L ∈ c.sys.Lv := ⟨L, fL, gL, rfl⟩
  have le2 : RelativeGaloisSubgroup c.F L ≤ RelativeGaloisSubgroup c.F c.M ⊓ ρ.ker := fun g hg =>
    ⟨Subgroup.mem_subgroupOf.2 (l2 (Subgroup.mem_subgroupOf.1 hg)), hN g (l1 (Subgroup.mem_subgroupOf.1 hg))⟩
  have va : ∀ i, IsVirtuallyAutomorphic c.F (subgroupExtendByZero₃ (cc i).ch) := fun i => by
    have hi : (H i).FiniteIndex := Subgroup.finiteIndex_of_le (h1 i).1
    have fin : Finite (Gal c.F ⧸ H i) := Subgroup.finite_quotient_of_finiteIndex
    have fx : Fix (Gal c.F ⧸ H i) c.sys.A := fun a ha x => by
      induction x using QuotientGroup.induction_on with
      | H g =>
        show ((a * g : Gal c.F) : Gal c.F ⧸ H i) = g
        refine QuotientGroup.eq.2 ((h1 i).1 ?_)
        have := nA.conj_mem' a⁻¹ (inv_mem ha) g
        have e : (a * g)⁻¹ * g = g⁻¹ * a⁻¹ * g := by group
        rw [e]
        exact this
    exact t _ (cc i) ⟨fin, fx, _, hl, fun n' hn' x => (h1 i).2 n' (le2 hn') x⟩
      ⟨⟨QuotientGroup.mk 1⟩, fun x y => by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Gal c.F) x y
        exact ⟨g, trivial, hg⟩⟩
  have vρ : IsVirtuallyAutomorphic c.F (WeilDeligneTheory.ch ρ) := (hV c.F).2.1 I m (fun i => subgroupExtendByZero₃ (cc i).ch) _ va fun g hg => by
    have := h2 ⟨g, hg⟩
    rw [WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg]
    simp only [subgroupExtendByZero_of_mem₂ _ hg]
    exact this
  exact Vi c.F _ ⟨n, ρ, fl, irr, fun g => subgroupExtendByZero_of_mem₂ _ g.2⟩ vρ
end MarkedCocycles
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

theorem m12 (E : Eig) (hT : TPu) (hA : MtA) (hI : MonomialRepresentationOfCocycle) (hV : VAg) (hM : MtE) : VirtualAutomorphyStep := MarkedCocycles.m12 E hT hA hI hV hM

theorem m4 (Mo : Mono) (hV : VAg) (Vi : VirtualIrreducibleCuspidal) (Ar : ArtinReciprocityForCharacters) (hA : MtA) : M4 :=
  ⟨fun c t => MarkedCocycles.fieldPair_property_of_configuration Mo hV Vi c t, fun F _ => MarkedCocycles.aux_self Ar hA F⟩

theorem pAll : AxB → AxI → AxE → AxP → TensorDescentOfExists → L6 → L7 → L8 → L9 → M9 → TransitiveAutomorphyStep → AllCocyclesAutomorphyStep → VirtualAutomorphyStep → M4 → TwF → SolubleStepInductionAllDegrees := by
  intro aB aI aE aP aT l6 l7 l8 l9 m9 m10 m11 m12 m4 tw n
  induction n with
  | zero => exact fun F M _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro F M _ _ tc sol lt
    rcases Nat.lt_or_ge (F.relfinrank M) n with h | h
    · exact ih F M tc sol h
    have hn : F.relfinrank M ≤ n := Nat.lt_succ_iff.1 lt
    by_cases e : F = M
    · subst e
      exact m4.2 F
    · obtain ⟨k₁, _, d, s, σ, η, dp, C, so, -⟩ := tw.2.2.1 F M sol e
      let c : Cfg := { F := F, M := M, F₁ := k₁, p := d, s := s, σ := σ, η := η, C := C, pp := dp, tc := tc, sol := sol, le := so.1 }
      have ax : ∀ c' : Cfg, c'.F.relfinrank c'.M ≤ n → c'.sys.Ax := fun c' h' => by
        obtain ⟨b, r, mk⟩ := aB c'
        obtain ⟨ex, uq, inv⟩ := aE n ih c' h'
        exact ⟨b, ex, uq, r, aP c' uq (aI n ih c' h'), inv, aT n ih c' h' ex, mk⟩
      have t9 : ∀ c' : Cfg, c'.F.relfinrank c'.M ≤ n → T9 c' := fun c' h' => by
        have a := ax c' h'
        exact m9 c' a (l9 _ _ a (l7 _ _ a (l6 _ _ a)) (l8 _ _ a))
      have t10 := m10 n fun c' h' => ⟨ax c' h', t9 c' h'⟩
      have t11 := m11 n fun c' h' => ⟨ax c' h', t10 c' h', aI n ih c' h'⟩
      exact m4.1 c (m12 c (ax c hn) (t11 c hn))
end SolubleTowers
end
end
