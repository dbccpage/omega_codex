import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightCombinatorics
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
open scoped Matrix Classical TensorProduct
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
set_option linter.unusedVariables false
noncomputable section
namespace LocalGlobalTorsion.T.CrystallineUntwisting
variable {l : ℕ} [Fact l.Prime] {n m : ℕ} {k : Fld} {P : Ideal Zb}

theorem mem_sub {H : Subgroup (Γ l)} (e : Fin m ≃ Fin n) {τ : LRep l m} {ρ : LRep l n}
    (h : ∀ g ∈ H, (τ g).val = (ρ g).val.submatrix e e) (γ : Γ l) (i : ℤ) (x) :
    x ∈ HodgeTateSpace H ρ γ i ↔ (fun a => x (e a)) ∈ HodgeTateSpace H τ γ i := by
  have key : ∀ g ∈ H, ((epsL g ^ i : (Qp l)ˣ) : Qp l) •
      ((τ g).val.map (algebraMap _ _) *ᵥ fun a => algClosureTensorMap (σCa g) (x (e a))) =
      (((epsL g ^ i : (Qp l)ˣ) : Qp l) • ((ρ g).val.map (algebraMap _ _) *ᵥ fun a => algClosureTensorMap (σCa g) (x a))) ∘ e := by
    intro g hg
    rw [h g hg, show ((ρ g).val.submatrix e e).map (algebraMap (Qp l) (Qp l ⊗[ℚ_[l]] ℂ_[l])) =
      ((ρ g).val.map (algebraMap _ _)).submatrix e e from rfl, Matrix.submatrix_mulVec_equiv]
    have : ((fun a => algClosureTensorMap (σCa g) (x (e a))) ∘ e.symm) = fun a => algClosureTensorMap (σCa g) (x a) := by
      funext a; simp
    rw [this]; rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg => ?_, fun a ha b => h2 a ha (e b)⟩
    rw [key g hg, h1 g hg]; rfl
  · rintro ⟨h1, h2⟩
    refine ⟨fun g hg => ?_, fun a ha b => ?_⟩
    · have := h1 g hg
      rw [key g hg] at this
      funext b
      obtain ⟨c, rfl⟩ := e.surjective b
      exact congrFun this c
    · obtain ⟨c, rfl⟩ := e.surjective b
      exact h2 a ha c

theorem finrank_sub {H : Subgroup (Γ l)} (e : Fin m ≃ Fin n) {τ : LRep l m} {ρ : LRep l n}
    (h : ∀ g ∈ H, (τ g).val = (ρ g).val.submatrix e e) (γ : Γ l) (i : ℤ) :
    Module.finrank (Qp l) (HodgeTateSpace H τ γ i) = Module.finrank (Qp l) (HodgeTateSpace H ρ γ i) := by
  let φ := LinearEquiv.funCongrLeft (Qp l) (Qp l ⊗[ℚ_[l]] ℂ_[l]) e
  refine (LinearEquiv.finrank_eq (LinearEquiv.ofSubmodules φ (HodgeTateSpace H ρ γ i) (HodgeTateSpace H τ γ i) ?_)).symm
  ext y
  rw [Submodule.mem_map_equiv, mem_sub e h γ i]
  have : (fun a => φ.symm y (e a)) = y := by
    funext a
    have := congrFun (φ.apply_symm_apply y) a
    simp [φ, LinearEquiv.funCongrLeft, LinearMap.funLeft] at this ⊢
  rw [this]

theorem ht_tw (hL : PadicHodge.T.HodgeTateDeRhamProperties l) {H : Subgroup (Γ l)} {ρ ρ' : LRep l n} {q : LRep l 1}
    (h : ∀ g ∈ H, (ρ' g).val = (q g).val 0 0 • (ρ g).val) (hρ : IsHodgeTateLocal H ρ) (hq : IsHodgeTateLocal H q) {γ : Γ l}
    {M Mq : Multiset ℤ} (a : HasHT H ρ γ M) (b : HasHT H q γ Mq) :
    HasHT H ρ' γ (M.bind fun x => Mq.map (x + ·)) := fun i => by
  rw [((hL.tens n 1 H ρ q (Crystallinity.WeightCharacterTwist.up ρ') (Crystallinity.WeightCharacterTwist.up_tens h)).2.2 hρ hq).2 γ M Mq a b i]
  exact finrank_sub (Crystallinity.WeightCharacterTwist.e1 n) (fun g _ => Crystallinity.WeightCharacterTwist.up_val ρ' g) γ i

theorem crystalline_deRham_twist (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ} {s s' : Rep n (Ol l)}
    (cν : PadicHodge.cris 1 l k P (WeilDeligneTheory.r1 ν)) (cs : PadicHodge.cris n l k P s)
    (e : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s' g).val = (ν g : Ol l) • (s g).val)
    {M Mν : (Qb →+* Ql l) → Multiset ℤ} (ds : PadicHodge.deRhamWithHodgeTateWeights n l k P s M) (dν : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (WeilDeligneTheory.r1 ν) Mν) :
    PadicHodge.cris n l k P s' ∧ PadicHodge.deRhamWithHodgeTateWeights n l k P s' fun j => (M j).bind fun x => (Mν j).map (x + ·) := by
  have hL := local_admissibility_laws l
  have h : ∀ j, PadicHodge.Ind j P → ∀ g ∈ localGaloisComap j k P, (localPullbackRep j s' g).val =
      (localPullbackRep j (WeilDeligneTheory.r1 ν) g).val 0 0 • (localPullbackRep j s g).val := fun j _ g hg =>
    Crystallinity.WeightCharacterTwist.pull_tw (e _ hg)
  have c : ∀ j, PadicHodge.Ind j P → Crys (localGaloisComap j k P) (localPullbackRep j s') := fun j hj =>
    Crystallinity.WeightCharacterTwist.tw_crys hL (h j hj) (cs.2 j hj) (cν.2 j hj)
  refine ⟨cris_mk hat c, dR_of_forall_deR_hasHT hat fun j hj => ⟨hL.cris_dR _ _ _ (c j hj), ?_⟩⟩
  exact ht_tw hL (h j hj) (hL.hodgeTateOfDeRham _ _ _ (ds.2 j hj).1) (hL.hodgeTateOfDeRham _ _ _ (dν.2 j hj).1)
    (ds.2 j hj).2 (dν.2 j hj).2

theorem crystalline_deRham_inv_character (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ} (cν : PadicHodge.cris 1 l k P (WeilDeligneTheory.r1 ν))
    {Mν : (Qb →+* Ql l) → Multiset ℤ} (dν : PadicHodge.deRhamWithHodgeTateWeights 1 l k P (WeilDeligneTheory.r1 ν) Mν) :
    PadicHodge.cris 1 l k P (WeilDeligneTheory.r1 fun g => (ν g)⁻¹) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l k P (WeilDeligneTheory.r1 fun g => (ν g)⁻¹) fun j => (Mν j).map fun a => -a := by
  have hL := local_admissibility_laws l
  refine ⟨WeilDeligneTheory.A.cris_inv (PadicHodge.trans l) hL cν, dR_of_forall_deR_hasHT hat fun j hj => ?_⟩
  have e : ∀ g ∈ localGaloisComap j k P, (localPullbackRep j (WeilDeligneTheory.r1 fun g => (ν g)⁻¹) g).val = (localPullbackRep j (WeilDeligneTheory.r1 ν) g)⁻¹.valᵀ := by
    intro g _
    rw [WeilDeligneTheory.A.pullback_diagonal_eq_diagonal, WeilDeligneTheory.A.pullback_diagonal_eq_diagonal]
    ext x y
    simp [dgL, Subsingleton.elim x y]
  obtain ⟨-, d2, d3⟩ := hL.dual 1 _ _ _ e
  have t := hL.hodgeTateOfDeRham _ _ _ (dν.2 j hj).1
  exact ⟨d2 (dν.2 j hj).1, (d3 t).2 1 _ (dν.2 j hj).2⟩

theorem ht_uniq {H : Subgroup (Γ l)} {ρ : LRep l n} {γ : Γ l} {M M' : Multiset ℤ} (a : HasHT H ρ γ M)
    (b : HasHT H ρ γ M') : M = M' := Multiset.ext.2 fun i => (a i).trans (b i).symm

theorem box_tw (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ} {s₀ s₁ : Rep 2 (Ol l)} (b1 : TameTaylorWilesSystems.Box 1 2 k P (WeilDeligneTheory.r1 ν))
    (c₀ : PadicHodge.cris 2 l k P s₀) (d₀ : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s₀ fun _ => {0, 1})
    (e : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s₁ g).val = (ν g : Ol l) • (s₀ g).val) : TameTaylorWilesSystems.Box 2 3 k P s₁ := by
  obtain ⟨cν, Mν, dν, w⟩ := b1
  obtain ⟨c, d⟩ := crystalline_deRham_twist hat cν c₀ e d₀ dν
  refine ⟨c, _, d, fun j hj a ha => ?_⟩
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  have := w j hj y hy
  have hx' : x = 0 ∨ x = 1 := by simpa using hx
  have h2 := this.2
  push_cast at h2 ⊢
  rcases hx' with rfl | rfl <;> constructor <;> linarith [this.1]

theorem untwist_crystalline_character (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ} {s₀ s₁ s s' : Rep 2 (Ol l)} (b1 : TameTaylorWilesSystems.Box 1 2 k P (WeilDeligneTheory.r1 ν))
    (c₀ : PadicHodge.cris 2 l k P s₀) (d₀ : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s₀ fun _ => {0, 1})
    (e₁ : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s₁ g).val = (ν g : Ol l) • (s₀ g).val)
    (e' : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s' g).val = (ν g : Ol l) • (s g).val) {μ : Multiset ℤ}
    (d₁ : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s₁ fun _ => μ) (c' : PadicHodge.cris 2 l k P s') (d' : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s' fun _ => μ) :
    TameTaylorWilesSystems.Box 2 1 k P s ∧ PadicHodge.deRhamWithHodgeTateWeights 2 l k P s fun _ => {0, 1} := by
  obtain ⟨cν, Mν, dν, -⟩ := b1
  obtain ⟨ci, di⟩ := crystalline_deRham_inv_character hat cν dν
  have e'' : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (s g).val = (((ν g)⁻¹ : (Ol l)ˣ) : Ol l) • (s' g).val := fun g hg => by
    rw [e' g hg, smul_smul, Units.inv_mul, one_smul]
  obtain ⟨c, d⟩ := crystalline_deRham_twist hat ci c' e'' d' di
  obtain ⟨-, d₂⟩ := crystalline_deRham_twist hat cν c₀ e₁ d₀ dν
  have D : PadicHodge.deRhamWithHodgeTateWeights 2 l k P s fun _ => {0, 1} := by
    refine ⟨d.1, fun j hj => ⟨(d.2 j hj).1, ?_⟩⟩
    have t := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (dν.2 j hj).1
    obtain ⟨M, h1, h2⟩ := t.2 1
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1
    have hm := ht_uniq h2 (dν.2 j hj).2
    have q : μ = ({0, 1} : Multiset ℤ).bind fun x => (Mν j).map (x + ·) := ht_uniq (d₁.2 j hj).2 (d₂.2 j hj).2
    have r : HasHT (localGaloisComap j k P) (localPullbackRep j s) 1 (μ.bind fun x => ((Mν j).map fun a => -a).map (x + ·)) := (d.2 j hj).2
    rw [q, ← hm] at r
    have z : ((({0, 1} : Multiset ℤ).bind fun x => ({a} : Multiset ℤ).map (x + ·)).bind fun x =>
        (({a} : Multiset ℤ).map fun a => -a).map (x + ·)) = {0, 1} := by
      simp [Multiset.insert_eq_cons]
    rw [z] at r
    exact r
  exact ⟨⟨c, _, D, fun j _ a ha => by
    have : a = 0 ∨ a = 1 := by simpa using ha
    rcases this with rfl | rfl <;> simp⟩, D⟩
end LocalGlobalTorsion.T.CrystallineUntwisting
