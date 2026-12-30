import Mathlib
import Gln.ArtinConjecture.GaloisFields.NumberFields.TotallyRealTower.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.LocalGlobalLemma
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.KummerCharacters.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.CocycleApproximation.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrincipleH2.Main
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.HassePrinciple.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Pointwise NumberField
noncomputable section
namespace ArtinAllFieldsProofs.TowerStepsGivenCompletions
open ArtinSoluble
open ArtinGalois.Data (TotReal LieOverSamePlace LocChar)

theorem b11 : ArtinGalois.Data.LemmaB1_1 :=
  ArtinGalois.BNodes7.localGlobalCohomologyOfParts_holds (ArtinGalois.BNodes9.h1SurjectiveOfKummer_holds ArtinGalois.BNodes9.kummerCore_holds)
    (ArtinGalois.BNodes9.hassePrincipleH2OfBrauerTwo_holds ArtinGalois.BNodes9.hasse2_holds)

def Real (A : Subgroup GQ) : Prop := ∀ σ : GQ, σ * Qb.conj * σ⁻¹ ∈ A

theorem exists_galois_eq_toComplex (φ : Qb →+* ℂ) : ∃ σ : GQ, ∀ x, φ x = Qb.toC (σ x) := by
  letI := Qb.toC.toAlgebra
  haveI : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq fun q => by
    show algebraMap ℚ ℂ q = Qb.toC (algebraMap ℚ Qb q)
    simp
  let f : Qb →ₐ[ℚ] ℂ := { φ with commutes' := fun q => by simp }
  exact ⟨f.restrictNormal' Qb, fun x => (AlgHom.restrictNormal_commutes f Qb x).symm⟩

theorem totReal_of_real {k : CharactersWithLocalConditions.Fld} (h : Real (CharactersWithLocalConditions.Gal k)) : TotReal k := by
  rintro c ⟨φ, hc⟩ x hx
  obtain ⟨σ, hσ⟩ := exists_galois_eq_toComplex φ
  have e : c = σ⁻¹ * Qb.conj * σ⁻¹⁻¹ := by
    apply AlgEquiv.ext
    intro z
    have h1 : σ (c z) = Qb.conj (σ z) := Qb.toC.injective (by rw [Qb.toComplex_conj, ← hσ, ← hσ, hc]; rfl)
    rw [inv_inv]
    exact σ.injective (h1.trans (σ.apply_symm_apply _).symm)
  have m : c ∈ CharactersWithLocalConditions.Gal k := e ▸ h σ⁻¹
  exact CharactersWithLocalConditions.mem_Gal.1 m x hx

theorem real_of_totReal {k : CharactersWithLocalConditions.Fld} (h : TotReal k) : Real (CharactersWithLocalConditions.Gal k) := fun σ =>
  CharactersWithLocalConditions.mem_Gal.2 fun x hx => h _ ⟨Qb.toC.comp σ⁻¹.toRingEquiv.toRingHom, fun z => by
    have e : σ⁻¹ ((σ * Qb.conj * σ⁻¹) z) = Qb.conj (σ⁻¹ z) := σ.symm_apply_apply _
    show Qb.toC (σ⁻¹ ((σ * Qb.conj * σ⁻¹) z)) = star (Qb.toC (σ⁻¹ z))
    rw [e, Qb.toComplex_conj]; rfl⟩ x hx

def R (T T' : Finset ℕ) (A A' : Subgroup GQ) : Prop :=
  IsOpen (A' : Set GQ) ∧ Real A' ∧ (A' ≤ A ∧ ∀ g ∈ A, ∀ x ∈ A', g * x * g⁻¹ ∈ A') ∧ (A'.relIndex A).Prime ∧
    (∀ v : QPlace, v.char ∈ T → v.D ⊓ A ≤ A') ∧ ∃ v : QPlace, v.char ∉ T ∧ v.char ∉ T' ∧ ¬ v.I ⊓ A ≤ A'

def Nrm (X Y : Subgroup GQ) : Prop := Y ≤ X ∧ ∀ g ∈ X, ∀ y ∈ Y, g * y * g⁻¹ ∈ Y

variable {ι : Type} (v : ι → QPlace) (A0 : Subgroup GQ)

def Good (A : Subgroup GQ) (X : ι → Subgroup GQ) : Prop :=
  ∀ i, ∀ g ∈ A0, ∃ d ∈ (v i).D ⊓ A0, ∀ x ∈ (v i).D, g * d * x * (g * d)⁻¹ ∈ A ↔ x ∈ X i

variable {v A0}

theorem exists_char {l : ℕ} (hl : l.Prime) {X Y : Subgroup GQ} (n : Nrm X Y) (h : Y = X ∨ Y.relIndex X = l) :
    ∃ ψ : GQ → ZMod l, (∀ a ∈ X, ∀ b ∈ X, ψ (a * b) = ψ a + ψ b) ∧ ∀ x ∈ X, ψ x = 0 ↔ x ∈ Y := by
  classical
  rcases h with rfl | h
  · exact ⟨0, by simp, by simp⟩
  have : (Y.subgroupOf X).Normal := ⟨fun y hy g => n.2 g g.2 y hy⟩
  have := Fact.mk hl
  have hc : Nat.card (X ⧸ Y.subgroupOf X) = l := h
  have hcyc : IsCyclic (X ⧸ Y.subgroupOf X) := isCyclic_of_prime_card hc
  let e : X ⧸ Y.subgroupOf X ≃* Multiplicative (ZMod l) := mulEquivOfPrimeCardEq (p := l) hc (by simp)
  refine ⟨fun g => if hg : g ∈ X then Multiplicative.toAdd (e (QuotientGroup.mk ⟨g, hg⟩)) else 0, fun a ha b hb => ?_, fun x hx => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb)]
    rw [← toAdd_mul, ← map_mul, ← QuotientGroup.mk_mul]; rfl
  · simp only [dif_pos hx]
    rw [toAdd_eq_zero, e.map_eq_one_iff, QuotientGroup.eq_one_iff]; rfl

theorem exists_step [Finite ι] (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (hT : ∀ i, (v i).char ∉ T)
    (inj : ∀ i k, ∀ g ∈ A0, g • v i = v k → i = k) {A : Subgroup GQ} (oA : IsOpen (A : Set GQ)) (rA : Real A)
    (le : A ≤ A0) {X Y : ι → Subgroup GQ} (good : Good v A0 A X) {l : ℕ} (hl : l.Prime)
    (hY : ∀ i, Nrm (X i) (Y i) ∧ (Y i = X i ∨ (Y i).relIndex (X i) = l))
    (oY : ∀ i, ∃ B : Subgroup GQ, IsOpen (B : Set GQ) ∧ (v i).D ⊓ B ≤ Y i) :
    ∃ A', R T T' A A' ∧ Good v A0 A' Y := by
  classical
  have := Fintype.ofFinite ι
  choose ψ ψadd ψker using fun i => exists_char hl (hY i).1 (hY i).2
  obtain ⟨k, fd, rfl⟩ := GQ.exists_field oA
  have : NumberField k := CharactersWithLocalConditions.nf k
  let G : ι → GQ → Prop := fun i b => b ∈ A0 ∧ ∀ x ∈ (v i).D, b * x * b⁻¹ ∈ CharactersWithLocalConditions.Gal k ↔ x ∈ X i
  have := (CharactersWithLocalConditions.Gal k).quotient_finite_of_isOpen oA
  let J := {j : ι × (GQ ⧸ CharactersWithLocalConditions.Gal k) // ∃ b, G j.1 b ∧ (↑(b⁻¹) : GQ ⧸ CharactersWithLocalConditions.Gal k) = j.2}
  let β : J → GQ := fun j => j.2.choose
  have hβ : ∀ j : J, G j.1.1 (β j) ∧ (↑((β j)⁻¹) : GQ ⧸ CharactersWithLocalConditions.Gal k) = j.1.2 := fun j => j.2.choose_spec
  let u : J → QPlace := fun j => β j • v j.1.1
  let sm : QPlace → QPlace → Prop := fun a b => ∃ σ ∈ CharactersWithLocalConditions.Gal k, σ • a = b
  have smr : ∀ a, sm a a := fun a => ⟨1, one_mem _, one_smul _ _⟩
  have sme : ∀ {a b}, sm a b → ∀ c, (sm a c ↔ sm b c) := by
    rintro a b ⟨σ, hσ, rfl⟩ c
    exact ⟨fun ⟨τ, hτ, e⟩ => ⟨τ * σ⁻¹, mul_mem hτ (inv_mem hσ), by rw [mul_smul, inv_smul_smul, e]⟩,
      fun ⟨τ, hτ, e⟩ => ⟨τ * σ, mul_mem hτ hσ, by rw [mul_smul, e]⟩⟩
  let P : J → J → Prop := fun j j' => sm (u j) (u j')
  let rep : J → J := fun j => @Classical.epsilon J ⟨j⟩ (P j)
  have hrep : ∀ j, sm (u j) (u (rep j)) := fun j =>
    @Classical.epsilon_spec _ (P j) ⟨j, smr _⟩
  have repeq : ∀ j j', sm (u j) (u j') → rep j = rep j' := fun j j' h =>
    congrArg (@Classical.epsilon J ⟨j⟩) (funext fun c => propext (sme h _))
  have : Fintype J := Fintype.ofFinite J
  let Z : Finset (Ideal AlgebraicIntegers₃) := Finset.univ.image fun j => (u (rep j)).ideal
  have hZ : ∀ Q ∈ Z, Q.IsMaximal ∧ ∀ q ∈ T.filter Nat.Prime, (q : AlgebraicIntegers₃) ∉ Q := by
    intro Q hQ
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
    refine ⟨(u (rep j)).isMaximal, fun q hq hm => hT (rep j).1.1 ?_⟩
    obtain ⟨hq, hp⟩ := Finset.mem_filter.1 hq
    have e := QPlace.char_eq_of_mem hp hm
    rw [QPlace.char_smul] at e
    exact e ▸ hq
  have hZd : ∀ Q ∈ Z, ∀ Q' ∈ Z, LieOverSamePlace k Q Q' → Q = Q' := by
    intro Q hQ Q' hQ' h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hQ
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 hQ'
    have := (u (rep j)).isMaximal
    have := (u (rep j')).isMaximal
    obtain ⟨σ, hσ, e⟩ := FrobeniusInertiaGalois₂.trans_primes k (u (rep j)).ideal (u (rep j')).ideal h
    have h1 : sm (u (rep j)) (u (rep j')) := ⟨σ, hσ, QPlace.ext e.symm⟩
    rw [repeq j (rep j) (hrep j), repeq j' (rep j') (hrep j'), repeq _ _ h1]
  let χ : Ideal AlgebraicIntegers₃ → GQ → ZMod l := fun Q y =>
    if h : ∃ j : J, (u j).ideal = Q then ψ h.choose.1.1 ((β h.choose)⁻¹ * y * β h.choose) else 0
  have inX : ∀ (i) (b y : GQ), G i b → y ∈ (b • v i).D → y ∈ CharactersWithLocalConditions.Gal k → b⁻¹ * y * b ∈ X i := fun i b y hb hy hk =>
    (hb.2 _ (QPlace.mem_D_smul.1 hy)).1 (by simpa [mul_assoc] using hk)
  have hχ : ∀ Q ∈ Z, LocChar l k Q (χ Q) := by
    intro Q hQ
    obtain ⟨j₀, -, e₀⟩ := Finset.mem_image.1 hQ
    have h : ∃ j : J, (u j).ideal = Q := ⟨rep j₀, e₀⟩
    have he := h.choose_spec
    generalize hj : h.choose = j at he
    have hχ' : χ Q = fun y => ψ j.1.1 ((β j)⁻¹ * y * β j) := by
      funext y; simp only [χ, dif_pos h, hj]
    have mem : ∀ y ∈ CharactersWithLocalConditions.Dec Q ⊓ CharactersWithLocalConditions.Gal k, (β j)⁻¹ * y * β j ∈ X j.1.1 := fun y hy =>
      inX _ _ y (hβ j).1 (show y ∈ (u j).D by rw [QPlace.D_eq, he]; exact hy.1) hy.2
    rw [hχ']
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · rw [← ψadd _ _ (mem a ha) _ (mem b hb)]
      exact congrArg _ (by group)
    obtain ⟨B, oB, hB⟩ := oY j.1.1
    obtain ⟨F1, fd1, e1⟩ := GQ.exists_field (U := B.comap (MulAut.conj (β j)⁻¹).toMonoidHom) <| by
      refine oB.preimage ?_
      show Continuous fun y => (β j)⁻¹ * y * (β j)⁻¹⁻¹
      fun_prop
    refine ⟨F1, fd1, fun a ha b hb => ?_⟩
    have hbB : (β j)⁻¹ * b * β j ∈ B := by
      have h2 : b ∈ CharactersWithLocalConditions.Gal F1 := hb.2
      have h3 := (SetLike.ext_iff.1 e1 b).1 h2
      simpa using h3
    have hbD : (β j)⁻¹ * b * β j ∈ (v j.1.1).D :=
      QPlace.mem_D_smul.1 (show b ∈ (u j).D by rw [QPlace.D_eq, he]; exact hb.1.1)
    have z := (ψker _ _ (mem b hb.1)).2 (hB ⟨hbD, hbB⟩)
    show ψ _ _ = ψ _ _
    rw [show (β j)⁻¹ * (a * b) * β j = (β j)⁻¹ * a * β j * ((β j)⁻¹ * b * β j) by group,
      ψadd _ _ (mem a ha) _ (mem b hb.1), z, add_zero]
  obtain ⟨k', ψ', st, fin, ψ'add, ψ'ker, ψ'eq⟩ := ArtinGaloisProofs.b1_b21.exists_additive_character_ker_eq_gal_local b11 p (T.filter Nat.Prime) T' k
    (fun _ h => (Finset.mem_filter.1 h).2) fd k fd (totReal_of_real rA) Z hZ hZd l hl χ hχ
  obtain ⟨⟨hle, fd', -, tr', -, -, -⟩, spl, q, ⟨hq, hqT, hqT', -⟩, Pq, ⟨hPq, hqm⟩, gq, hgq, x, hx, hne⟩ := st
  have anti : CharactersWithLocalConditions.Gal k' ≤ CharactersWithLocalConditions.Gal k := fun g hg => CharactersWithLocalConditions.mem_Gal.2 fun x hx => CharactersWithLocalConditions.mem_Gal.1 hg x (hle hx)
  have ψ1 : ψ' 1 = 0 := by simpa using ψ'add 1 (one_mem _) 1 (one_mem _)
  have nor : ∀ g ∈ CharactersWithLocalConditions.Gal k, ∀ x ∈ CharactersWithLocalConditions.Gal k', g * x * g⁻¹ ∈ CharactersWithLocalConditions.Gal k' := fun g hg x hx => by
    have h1 := (ψ'ker x (anti hx)).2 hx
    have h2 := ψ'add g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, ψ1] at h2
    refine (ψ'ker _ (mul_mem (mul_mem hg (anti hx)) (inv_mem hg))).1 ?_
    rw [ψ'add _ (mul_mem hg (anti hx)) _ (inv_mem hg), ψ'add _ hg _ (anti hx), h1, add_zero, ← h2]
  refine ⟨CharactersWithLocalConditions.Gal k', ⟨k'.fixingSubgroup_isOpen, real_of_totReal tr', ⟨anti, nor⟩, ?_, ?_, ?_⟩, ?_⟩
  · have e := Subgroup.relIndex_mul_index anti
    have i1 : (CharactersWithLocalConditions.Gal k).index = Module.finrank ℚ k := by rw [IntermediateField.finrank_eq_fixingSubgroup_index]; rfl
    have i2 : (CharactersWithLocalConditions.Gal k').index = Module.finrank ℚ k' := by rw [IntermediateField.finrank_eq_fixingSubgroup_index]; rfl
    rw [i1, i2, fin] at e
    show Nat.Prime ((CharactersWithLocalConditions.Gal k').relIndex (CharactersWithLocalConditions.Gal k))
    exact (Nat.eq_of_mul_eq_mul_right Module.finrank_pos e).symm ▸ hl
  · rintro w hw g ⟨gD, gk⟩
    exact CharactersWithLocalConditions.mem_Gal.2 fun x hx => spl w.char (Finset.mem_filter.2 ⟨hw, w.char_prime⟩) w.ideal
      ⟨w.isMaximal, w.char_mem⟩ g ⟨(SetLike.ext_iff.1 w.D_eq g).1 gD, gk⟩ x hx
  · have ec : (⟨Pq, hPq⟩ : QPlace).char = q := QPlace.char_eq_of_mem hq hqm
    refine ⟨⟨Pq, hPq⟩, ?_, ?_, fun h => hne (CharactersWithLocalConditions.mem_Gal.1 (h hgq) x hx)⟩
    · rw [ec]; exact fun h => hqT (Finset.mem_filter.2 ⟨h, hq⟩)
    · rwa [ec]
  intro i g hg
  obtain ⟨d, hd, hgd⟩ := good i g hg
  have hb : G i (g * d) := ⟨mul_mem hg hd.2, hgd⟩
  let j₀ : J := ⟨(i, ↑((g * d)⁻¹)), g * d, hb, rfl⟩
  obtain ⟨σ₁, hσ₁, e₁⟩ : sm ((g * d) • v i) (u j₀) := by
    have e : (g * d) * (β j₀)⁻¹ ∈ CharactersWithLocalConditions.Gal k := by
      simpa using QuotientGroup.eq.1 (hβ j₀).2.symm
    exact ⟨β j₀ * (g * d)⁻¹, by simpa using inv_mem e, by rw [← mul_smul, inv_mul_cancel_right]⟩
  obtain ⟨σ₂, hσ₂, e₂⟩ := hrep j₀
  have hQ : (u (rep j₀)).ideal ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have h : ∃ j : J, (u j).ideal = (u (rep j₀)).ideal := ⟨_, rfl⟩
  have he := h.choose_spec
  generalize hj : h.choose = j at he
  have hu : u j = u (rep j₀) := QPlace.ext he
  have σk := mul_mem hσ₂ hσ₁
  have e₃ : (σ₂ * σ₁) • (g * d) • v i = β j • v j.1.1 := by rw [mul_smul, e₁, e₂]; exact hu.symm
  have hij : i = j.1.1 := inj _ _ ((β j)⁻¹ * (σ₂ * σ₁) * (g * d))
    (mul_mem (mul_mem (inv_mem (hβ j).1.1) (le σk)) hb.1) (by rw [mul_smul, mul_smul, e₃, inv_smul_smul])
  obtain ⟨e, eD, he'⟩ : ∃ e ∈ (v i).D, g * d * e = (σ₂ * σ₁)⁻¹ * β j := by
    refine ⟨(g * d)⁻¹ * ((σ₂ * σ₁)⁻¹ * β j), ?_, mul_inv_cancel_left _ _⟩
    have e₄ : β j • v i = (σ₂ * σ₁) • (g * d) • v i := by rw [e₃, ← hij]
    rw [QPlace.mem_D, mul_smul, mul_smul, e₄, inv_smul_smul, inv_smul_smul]
  have eA : e ∈ A0 := by
    have : e = (g * d)⁻¹ * ((σ₂ * σ₁)⁻¹ * β j) := by rw [← he', inv_mul_cancel_left]
    exact this ▸ mul_mem (inv_mem hb.1) (mul_mem (inv_mem (le σk)) (hβ j).1.1)
  refine ⟨d * e, mul_mem hd ⟨eD, eA⟩, fun x hx => ?_⟩
  rw [← mul_assoc, he']
  set σ := σ₂ * σ₁
  have key : σ⁻¹ * β j * x * (σ⁻¹ * β j)⁻¹ ∈ CharactersWithLocalConditions.Gal k' ↔ β j * x * (β j)⁻¹ ∈ CharactersWithLocalConditions.Gal k' := by
    constructor <;> intro m
    · simpa [mul_assoc] using nor σ σk _ m
    · simpa [mul_assoc] using nor σ⁻¹ (inv_mem σk) _ m
  rw [key]
  have hGj := (hβ j).1
  have hxj : x ∈ (v j.1.1).D := hij ▸ hx
  have iy : ∀ (m : β j * x * (β j)⁻¹ ∈ CharactersWithLocalConditions.Gal k), ψ' (β j * x * (β j)⁻¹) = ψ i x := fun m => by
    rw [ψ'eq _ hQ _ ⟨?_, m⟩]
    · simp only [χ, dif_pos h, hj, hij]
      exact congrArg _ (by group)
    · show β j * x * (β j)⁻¹ ∈ CharactersWithLocalConditions.Dec _
      rw [← he]
      have : β j * x * (β j)⁻¹ ∈ (u j).D := QPlace.mem_D_smul.2 (by simpa [mul_assoc] using hxj)
      rwa [QPlace.D_eq] at this
  subst hij
  constructor
  · intro m
    have hX := (hGj.2 x hx).1 (anti m)
    exact (ψker _ x hX).1 ((iy (anti m)).symm.trans ((ψ'ker _ (anti m)).2 m))
  · intro m
    have hX := (hY _).1.1 m
    have hk := (hGj.2 x hx).2 hX
    exact (ψ'ker _ hk).1 ((iy hk).trans ((ψker _ x hX).2 m))

set_option synthInstance.maxHeartbeats 200000 in
theorem exists_prime_layer (w : QPlace) {X Z B : Subgroup GQ} (hX : X ≤ w.D) (oB : IsOpen (B : Set GQ))
    (hB : w.D ⊓ B ≤ Z) (n : Nrm X Z) (ne : Z ≠ X) :
    ∃ Y, Nrm X Y ∧ Z ≤ Y ∧ (Y.relIndex X).Prime := by
  classical
  obtain ⟨K, fdK, eK⟩ := GQ.exists_field oB
  obtain ⟨M, fdM, hKM, hMn⟩ := CharactersWithLocalConditions.exists_normal K
  have : NumberField (⊥ : CharactersWithLocalConditions.Fld) := CharactersWithLocalConditions.nf ⊥
  have : w.ideal.IsMaximal := w.isMaximal
  obtain ⟨E, ⟨-, fdE, nE, sE⟩, -, locE⟩ := ArtinSoluble.X.d8.A21_holds ⊥
    (ArtinGaloisProofs.b1_b21.totReal_iff' ⊥ (totReal_of_real fun σ => CharactersWithLocalConditions.mem_Gal.2 fun x hx => by
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact AlgEquiv.commutes _ a))
    {CharactersWithLocalConditions.placeUnderMaximalIdeal₃ ⊥ w.ideal} (fun _ => M) (fun _ _ => ⟨fdM, bot_le, fun g _ h hh => hMn g h hh⟩)
  have loc := locE _ (Finset.mem_singleton_self _) w.ideal w.isMaximal rfl
  have hEZ : ∀ x ∈ X, x ∈ CharactersWithLocalConditions.Gal E → x ∈ Z := fun x hx hxE => hB ⟨hX hx, eK ▸ CharactersWithLocalConditions.mem_Gal.2 fun a ha => by
    have h1 : x ∈ CharactersWithLocalConditions.Dec w.ideal ⊓ CharactersWithLocalConditions.Gal M := loc ▸ ⟨(SetLike.ext_iff.1 w.D_eq x).1 (hX hx), hxE⟩
    exact CharactersWithLocalConditions.mem_Gal.1 h1.2 a (hKM ha)⟩
  let N0 := (CharactersWithLocalConditions.Gal E).subgroupOf (CharactersWithLocalConditions.Gal ⊥)
  let f : X →* CharactersWithLocalConditions.Gal ⊥ ⧸ N0 := (QuotientGroup.mk' N0).comp
    (X.subtype.codRestrict (CharactersWithLocalConditions.Gal ⊥) fun x => CharactersWithLocalConditions.mem_Gal.2 fun a ha => by
      obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.1 ha
      exact AlgEquiv.commutes _ b)
  have kerf : f.ker ≤ Z.subgroupOf X := fun x hx => hEZ x x.2 (by
    have h1 := (QuotientGroup.eq_one_iff _).1 hx
    exact h1)
  have nZ : (Z.subgroupOf X).Normal := ⟨fun y hy g => n.2 g g.2 y hy⟩
  have sXf : Group.IsSolvable (X ⧸ f.ker) := Group.isSolvable_of_isSolvable_injective (QuotientGroup.kerLift_injective f)
  let r : X ⧸ f.ker →* X ⧸ Z.subgroupOf X := QuotientGroup.map _ _ (MonoidHom.id X) kerf
  have sQ : Group.IsSolvable (X ⧸ Z.subgroupOf X) := Group.isSolvable_of_surjective (f := r) fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨x, rfl⟩
  have := (CharactersWithLocalConditions.Gal E).quotient_finite_of_isOpen (E.fixingSubgroup_isOpen)
  have : Finite (CharactersWithLocalConditions.Gal ⊥ ⧸ N0) := by
    have := Subgroup.finiteIndex_of_finite_quotient (H := CharactersWithLocalConditions.Gal E)
    exact inferInstanceAs (Finite (CharactersWithLocalConditions.Gal ⊥ ⧸ (CharactersWithLocalConditions.Gal E).subgroupOf (CharactersWithLocalConditions.Gal ⊥)))
  have : Finite (X ⧸ f.ker) := Finite.of_injective _ (QuotientGroup.kerLift_injective f)
  have : Finite (X ⧸ Z.subgroupOf X) := Finite.of_surjective r fun q => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨x, rfl⟩
  have : Nontrivial (X ⧸ Z.subgroupOf X) := QuotientGroup.nontrivial_iff.2 fun e =>
    ne (le_antisymm n.1 fun x hx => Subgroup.subgroupOf_eq_top.1 e hx)
  obtain ⟨N, co, hN⟩ := (eq_top_or_exists_le_coatom (commutator (X ⧸ Z.subgroupOf X))).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial _).ne
  have nN : N.Normal := ⟨fun a ha g => by
    simpa [commutatorElement_def, mul_assoc] using
      mul_mem (hN (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top a))) ha⟩
  have hp : N.index.Prime := by
    have h1 : N.index ≠ 1 := fun h => co.1 (Subgroup.index_eq_one.1 h)
    obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd h1
    have := Fact.mk hl
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := (X ⧸ Z.subgroupOf X) ⧸ N) l hd
    have top : Subgroup.zpowers y = ⊤ := by
      by_contra hne
      have h2 : N < (Subgroup.zpowers y).comap (QuotientGroup.mk' N) := by
        refine lt_of_le_of_ne (fun a ha => by simp [(QuotientGroup.eq_one_iff a).2 ha]) fun e => ?_
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
        have : a ∈ N := e ▸ Subgroup.mem_zpowers _
        rw [(QuotientGroup.eq_one_iff a).2 this, orderOf_one] at hy
        exact hl.ne_one hy.symm
      have h3 := co.2 _ h2
      exact hne (by rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) (Subgroup.zpowers y), h3,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)])
    have : Nat.card ((X ⧸ Z.subgroupOf X) ⧸ N) = l := by
      rw [← hy, ← Nat.card_zpowers, top, Subgroup.card_top]
    rw [Subgroup.index, this]; exact hl
  let Y' : Subgroup X := N.comap (QuotientGroup.mk' (Z.subgroupOf X))
  have eY : (Y'.map X.subtype).subgroupOf X = Y' := Subgroup.comap_map_eq_self_of_injective X.subtype_injective Y'
  refine ⟨Y'.map X.subtype, ⟨Subgroup.map_subtype_le _, ?_⟩, fun z hz => ?_, ?_⟩
  · rintro g hg _ ⟨y, hy, rfl⟩
    exact ⟨_, (nN.comap _).conj_mem y hy ⟨g, hg⟩, rfl⟩
  · have h1 : (⟨z, n.1 hz⟩ : X) ∈ (QuotientGroup.mk' (Z.subgroupOf X)).ker := (QuotientGroup.ker_mk' (Z.subgroupOf X)).symm ▸ hz
    exact ⟨⟨z, n.1 hz⟩, Subgroup.ker_le_comap _ _ h1, rfl⟩
  · show ((Y'.map X.subtype).subgroupOf X).index.Prime
    rw [eY, Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact hp

theorem exists_first {X V B : Subgroup GQ} (w : QPlace) (hV : V = w.D ⊓ B) (oB : IsOpen (B : Set GQ))
    (h : Relation.ReflTransGen Nrm X V) : X ≤ w.D → X ≠ V →
      ∃ Y, Nrm X Y ∧ (Y.relIndex X).Prime ∧ Relation.ReflTransGen Nrm Y V := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun _ ne => absurd rfl ne
  | @head a c hac hcV ih =>
    intro ha ne
    by_cases e : c = a
    · subst e; exact ih ha ne
    have le : V ≤ c := by
      clear ih e hac
      induction hcV using Relation.ReflTransGen.head_induction_on with
      | refl => exact le_rfl
      | @head a' c' h' _ ih' => exact ih'.trans h'.1
    obtain ⟨Y, hY, hcY, hp⟩ := exists_prime_layer w ha oB (hV ▸ le) hac e
    exact ⟨Y, hY, hp, hcV.head ⟨hcY, fun g hg => hac.2 g (hY.1 hg)⟩⟩

theorem R.le {T T' : Finset ℕ} {A A' : Subgroup GQ} (h : Relation.TransGen (R T T') A A') :
    A' ≤ A ∧ IsOpen (A' : Set GQ) ∧ Real A' := by
  induction h with
  | single h => exact ⟨h.2.2.1.1, h.1, h.2.1⟩
  | tail _ h ih => exact ⟨h.2.2.1.1.trans ih.1, h.1, h.2.1⟩

theorem exists_tower [Finite ι] (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (o0 : IsOpen (A0 : Set GQ)) (r0 : Real A0)
    (hT : ∀ i, (v i).char ∉ T) (inj : ∀ i k, ∀ g ∈ A0, g • v i = v k → i = k)
    (B : ι → Subgroup GQ) (oB : ∀ i, IsOpen (B i : Set GQ))
    (tow : ∀ i, Relation.ReflTransGen Nrm ((v i).D ⊓ A0) ((v i).D ⊓ B i)) :
    ∃ A, Relation.TransGen (R T T') A0 A ∧ Good v A0 A fun i => (v i).D ⊓ B i := by
  classical
  have := Fintype.ofFinite ι
  let V : ι → Subgroup GQ := fun i => (v i).D ⊓ B i
  have down : ∀ {i X}, Relation.ReflTransGen Nrm X (V i) → V i ≤ X := fun {i X} h => by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact le_rfl
    | @head a' c' h' _ ih' => exact ih'.trans h'.1
  have fin : ∀ i, ∀ X ≤ (v i).D, (V i).relIndex X ≠ 0 := fun i X hX => by
    rw [← Subgroup.inf_relIndex_right, show V i ⊓ X = B i ⊓ X from le_antisymm (inf_le_inf_right _ inf_le_right)
      (le_inf (le_inf (inf_le_right.trans hX) inf_le_left) inf_le_right), Subgroup.inf_relIndex_right]
    have := (B i).quotient_finite_of_isOpen (oB i)
    have := Subgroup.finiteIndex_of_finite_quotient (H := B i)
    exact (Subgroup.isFiniteRelIndex_of_finiteIndex (K := X)).relIndex_ne_zero
  suffices key : ∀ n, ∀ A X, Relation.TransGen (R T T') A0 A → Good v A0 A X →
      (∀ i, X i ≤ (v i).D ∧ Relation.ReflTransGen Nrm (X i) (V i)) → ∑ i, (V i).relIndex (X i) = n →
      ∃ A, Relation.TransGen (R T T') A0 A ∧ Good v A0 A V by
    have g0 : Good v A0 A0 fun i => (v i).D ⊓ A0 := fun i g hg => ⟨1, one_mem _, fun x hx => by
      constructor
      · intro m
        refine ⟨hx, ?_⟩
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hg) m) hg
      · rintro ⟨-, m⟩
        simpa using mul_mem (mul_mem hg m) (inv_mem hg)⟩
    obtain ⟨A, hA, hg⟩ := exists_step p T T' hT inj o0 r0 le_rfl g0 Nat.prime_two
      (Y := fun i => (v i).D ⊓ A0) (fun i => ⟨⟨le_rfl, fun g hg y hy => mul_mem (mul_mem hg hy) (inv_mem hg)⟩, .inl rfl⟩)
      (fun i => ⟨A0, o0, le_rfl⟩)
    exact key _ A _ (.single hA) hg (fun i => ⟨inf_le_left, tow i⟩) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A X hA hg hX hn
    by_cases done : ∀ i, X i = V i
    · exact ⟨A, hA, by rwa [show X = V from funext done] at hg⟩
    obtain ⟨i, hi⟩ := not_forall.1 done
    obtain ⟨Y, hY, hp, hYV⟩ := exists_first (v i) rfl (oB i) (hX i).2 (hX i).1 hi
    obtain ⟨le, oA, rA⟩ := R.le hA
    have hX' : ∀ k, Function.update X i Y k ≤ (v k).D ∧ Relation.ReflTransGen Nrm (Function.update X i Y k) (V k) := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self]; exact ⟨hY.1.trans (hX k).1, hYV⟩
      · rw [Function.update_of_ne hk]; exact hX k
    obtain ⟨A', hA', hg'⟩ := exists_step p T T' hT inj oA rA le hg hp (Y := Function.update X i Y)
      (fun k => by
        rcases eq_or_ne k i with rfl | hk
        · rw [Function.update_self]; exact ⟨hY, .inr rfl⟩
        · rw [Function.update_of_ne hk]
          exact ⟨⟨le_rfl, fun g hg y hy => mul_mem (mul_mem hg hy) (inv_mem hg)⟩, .inl rfl⟩)
      (fun k => ⟨B k, oB k, down (hX' k).2⟩)
    refine ih _ ?_ A' _ (hA.tail hA') hg' hX' rfl
    rw [← hn]
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self, ← Subgroup.relIndex_mul_relIndex _ _ _ (down hYV) hY.1]
        exact Nat.le_mul_of_pos_right _ hp.pos
      · rw [Function.update_of_ne hk]
    · rw [Function.update_self, ← Subgroup.relIndex_mul_relIndex _ _ _ (down hYV) hY.1]
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (fin i Y (hY.1.trans (hX i).1))) hp.one_lt

end ArtinAllFieldsProofs.TowerStepsGivenCompletions
