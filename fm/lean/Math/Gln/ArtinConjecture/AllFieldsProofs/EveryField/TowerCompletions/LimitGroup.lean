import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TowerCompletions.AbsoluteGaloisGroup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open scoped Pointwise
noncomputable section
namespace ArtinAllFieldsProofs.TowerStepsGivenCompletions
open ArtinSoluble

variable {p : ℕ}

def IsLimitFieldStep (p : ℕ) (T T' : Finset ℕ) (F₁ F₂ : LimitField p) : Prop :=
  IsGaloisExt F₁.toSubgroup F₂.toSubgroup ∧ (F₂.toSubgroup.relIndex F₁.toSubgroup).Prime ∧
    (∀ w : Place p, (∃ l ∈ T, w.char = Filter.Germ.const l) → w.D ⊓ F₁.toSubgroup ≤ F₂.toSubgroup) ∧
    ∃ w : Place p, ¬ (∃ l ∈ T', w.char = Filter.Germ.const l) ∧ w.IsFixed ∧ ¬ w.I ⊓ F₁.toSubgroup ≤ F₂.toSubgroup

theorem isLimitFieldStep_lift [Fact p.Prime] {T T' : Finset ℕ} {A A' : Subgroup GQ} (h : R T T' A A') {F₁ F₂ : LimitField p}
    (e₁ : ∀ g, g ∈ F₁ ↔ toAbsoluteGalois p g ∈ A) (e₂ : ∀ g, g ∈ F₂ ↔ toAbsoluteGalois p g ∈ A') : IsLimitFieldStep p T T' F₁ F₂ := by
  obtain ⟨-, -, ⟨le, nor⟩, hp, spl, v, -, hv', ram⟩ := h
  refine ⟨⟨fun g hg => (e₁ g).2 (le ((e₂ g).1 hg)), fun g hg x hx => (e₂ _).2 (by
    rw [map_mul, map_mul, map_inv]; exact nor _ ((e₁ g).1 hg) _ ((e₂ x).1 hx))⟩, ?_, ?_, ?_⟩
  · have c₁ : F₁.toSubgroup = A.comap (toAbsoluteGalois p).toMonoidHom := Subgroup.ext e₁
    have c₂ : F₂.toSubgroup = A'.comap (toAbsoluteGalois p).toMonoidHom := Subgroup.ext e₂
    rwa [c₁, c₂, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective toAbsGaloisRat_surjective]
  · rintro w ⟨l, hl, e⟩ g ⟨gD, gF⟩
    obtain ⟨u, eu, -, bD, -⟩ := Place.IsFixed.exists_qPlace (w := w) ⟨l, e⟩
    have el : u.char = l := Filter.Germ.const_inj.1 (eu.symm.trans e)
    exact (e₂ g).2 (spl u (el ▸ hl) ⟨bD.mapsTo gD, (e₁ g).1 gF⟩)
  · refine ⟨Place.ofQ p v, ?_, ⟨v.char, ?_⟩, fun h => ram fun x hx => ?_⟩
    · rintro ⟨l, hl, e⟩
      rw [Place.ofQ, Place.char_ofSeq] at e
      exact hv' ((Filter.Germ.const_inj (l := (NatHyperfilter : Filter ℕ))).1 e ▸ hl)
    · rw [Place.ofQ, Place.char_ofSeq]; rfl
    · have h1 : ofAbsGaloisRat p x ∈ (Place.ofQ p v).I := by
        rw [Place.ofQ, Place.I_ofSeq]
        exact ofSeq_mem_limSub (Filter.Eventually.of_forall fun _ => hx.1)
      simpa [toAbsGaloisRat_ofAbsGaloisRat] using (e₂ _).1 (h ⟨h1, (e₁ _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hx.2)⟩)

theorem tower_lift [Fact p.Prime] {T T' : Finset ℕ} {A0 A : Subgroup GQ} (h : Relation.TransGen (R T T') A0 A) {F : LimitField p}
    (e₁ : ∀ g, g ∈ F ↔ toAbsoluteGalois p g ∈ A0) :
    ∃ F' : LimitField p, Relation.TransGen (IsLimitFieldStep p T T') F F' ∧ ∀ g, g ∈ F' ↔ toAbsoluteGalois p g ∈ A := by
  induction h with
  | @single B h =>
    let F' : LimitField p := (⟨B, h.1⟩ : OpenSubgroup GQ).comap (toAbsoluteGalois p).toMonoidHom (map_continuous (toAbsoluteGalois p))
    exact ⟨F', .single (isLimitFieldStep_lift h e₁ fun _ => .rfl), fun _ => .rfl⟩
  | @tail B C _ h ih =>
    obtain ⟨F₁, hF₁, e⟩ := ih
    let F' : LimitField p := (⟨C, h.1⟩ : OpenSubgroup GQ).comap (toAbsoluteGalois p).toMonoidHom (map_continuous (toAbsoluteGalois p))
    exact ⟨F', hF₁.tail (isLimitFieldStep_lift h e fun _ => .rfl), fun _ => .rfl⟩

theorem exists_limitFieldSteps [Fact p.Prime] {F : LimitField p} (fx : IsFixedField F.toSubgroup) (real : ∀ g, g * complexConjugation p * g⁻¹ ∈ F)
    (T T' : Finset ℕ) {ι : Type} [Finite ι] (w : ι → Place p) (U : ι → LimitField p)
    (hw : ∀ i, (w i).IsFixed ∧ ¬ ∃ l ∈ T, (w i).char = Filter.Germ.const l)
    (inj : ∀ i k, ∀ g ∈ F, g • w i = w k → i = k) (hU : ∀ i, IsFixedField (U i).toSubgroup)
    (tow : ∀ i, Relation.ReflTransGen IsGaloisExt ((w i).D ⊓ F.toSubgroup) ((w i).D ⊓ (U i).toSubgroup)) :
    ∃ F' : LimitField p, Relation.TransGen (IsLimitFieldStep p T T') F F' ∧ IsFixedField F'.toSubgroup ∧ (∀ g, g * complexConjugation p * g⁻¹ ∈ F') ∧
      ∀ i, ∀ g ∈ F, ∃ d ∈ (w i).D ⊓ F.toSubgroup, ∀ x ∈ (w i).D, g * d * x * (g * d)⁻¹ ∈ F' ↔ x ∈ U i := by
  choose v cv hg bD _ using fun i => (hw i).1.exists_qPlace
  choose a ha ew using hg
  let A0 := F.toSubgroup.comap (ofAbsGaloisRat p)
  have e0 : ∀ g, g ∈ F ↔ toAbsoluteGalois p g ∈ A0 := fun g => (FixedSeq.ofAbsGaloisRat_mem fx).symm
  let B := fun i => (U i).toSubgroup.comap (ofAbsGaloisRat p)
  have eB : ∀ i g, g ∈ U i ↔ toAbsoluteGalois p g ∈ B i := fun i g => (FixedSeq.ofAbsGaloisRat_mem (hU i)).symm
  have im : ∀ i (H : Subgroup GQ) (K : Subgroup (𝔾 p)), (∀ g, g ∈ K ↔ toAbsoluteGalois p g ∈ H) →
      ((w i).D ⊓ K).map (toAbsoluteGalois p).toMonoidHom = (v i).D ⊓ H := fun i H K e => by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩; exact ⟨(bD i).mapsTo hx, (e x).1 hk⟩
    · rintro ⟨hy, hH⟩
      obtain ⟨x, hx, rfl⟩ := (bD i).surjOn hy
      exact ⟨x, ⟨hx, (e x).2 hH⟩, rfl⟩
  obtain ⟨A, hA, good⟩ := exists_tower (v := v) (A0 := A0) p T T' (FixedSeq.isOpen_comap fx)
    (fun σ => by
      have h := (e0 _).1 (real (ofAbsGaloisRat p σ))
      simpa [complexConjugation, map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat] using h)
    (fun i h => (hw i).2 ⟨_, h, cv i⟩)
    (fun i k σ hσ e => inj i k (a k * ofAbsGaloisRat p σ * (a i)⁻¹) ((e0 _).2 (by simpa [map_mul, map_inv, ha, toAbsGaloisRat_ofAbsGaloisRat] using hσ)) (by
      have h : ofAbsGaloisRat p σ • Place.ofQ p (v i) = Place.ofQ p (v k) := by
        rw [Place.ofQ, Place.ofQ, ← e]; exact Place.ofSeq_smul (fun _ => σ) fun _ => v i
      rw [ew i, ew k, mul_smul, inv_smul_smul, mul_smul, h]))
    B (fun i => FixedSeq.isOpen_comap (hU i))
    (fun i => by
      rw [← im i A0 _ e0, ← im i (B i) _ (eB i)]
      exact Relation.ReflTransGen.lift (fun X : Subgroup (𝔾 p) => X.map (toAbsoluteGalois p).toMonoidHom) (fun X Y h => ⟨Subgroup.map_mono h.le, by
        rintro _ ⟨g, hg, rfl⟩ _ ⟨y, hy, rfl⟩
        exact ⟨_, h.conj_mem g hg y hy, by simp⟩⟩) _ _ (tow i))
  obtain ⟨F', hF', e'⟩ := tower_lift hA e0
  refine ⟨F', hF', fun g hg => (e' g).2 (by rw [hg]; exact one_mem _), fun g => (e' _).2 ?_, fun i g hg => ?_⟩
  · rw [map_mul, map_mul, map_inv, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat]
    exact (R.le hA).2.2 _
  obtain ⟨d, ⟨hd, hd0⟩, h⟩ := good i (toAbsoluteGalois p g) ((e0 g).1 hg)
  obtain ⟨d', hd', rfl⟩ := (bD i).surjOn hd
  refine ⟨d', ⟨hd', (e0 d').2 hd0⟩, fun x hx => ?_⟩
  rw [e', map_mul, map_mul, map_mul, map_inv, map_mul, h _ ((bD i).mapsTo hx), eB i x]
  exact ⟨fun m => m.2, fun m => ⟨(bD i).mapsTo hx, m⟩⟩

end ArtinAllFieldsProofs.TowerStepsGivenCompletions
