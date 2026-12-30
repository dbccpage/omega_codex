import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem field_ringEquiv_pow_apply {E : Type} [Field E] (φ : E ≃+* E) (n : ℕ) (a : E) :
    (φ ^ n) a = (⇑φ)^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact ih (φ a)

theorem twTowHyp_twBase {S : Set (HPlace k L)} (h : twTowHyp k L A l S) : twBase k L A l :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem twIsConj_unique₂ {S : Set (HPlace k L)} {ph : twT k L A l S ≃+* twT k L A l S}
    {g g₁ g₂ : towerGaloisGroup₂ k L A l S} (h₁ : twIsConj ph g g₁) (h₂ : twIsConj ph g g₂) : g₁ = g₂ := by
  ext a; rw [h₁ a, h₂ a]

theorem twIsConj_mul₂ {S : Set (HPlace k L)} {ph ph' : twT k L A l S ≃+* twT k L A l S}
    {g g' g'' : towerGaloisGroup₂ k L A l S} (h₁ : twIsConj ph g g') (h₂ : twIsConj ph' g' g'') :
    twIsConj (ph' * ph) g g'' := by
  intro a
  rw [h₂ a, h₁]
  rfl

def towerPlaceTranslate {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap g.symm.toRingEquiv.toRingHom, fun h => W.2.1 (by
      ext a
      refine ⟨fun _ => ValuationSubring.mem_top a, fun _ => ?_⟩
      have : g a ∈ (⊤ : ValuationSubring _) := ValuationSubring.mem_top _
      rw [← h] at this
      simpa using this),
    fun c => by
      show g.symm (algebraMap L _ (algebraMap k L c)) ∈ W.1
      rw [AlgEquiv.commutes]; exact W.2.2 c⟩

theorem towerPlaceTranslate_mem {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (a) :
    a ∈ (towerPlaceTranslate g W).1 ↔ g.symm a ∈ W.1 := Iff.rfl

theorem towerPlaceTranslate_below {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    (towerPlaceTranslate g W).1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
  ext y
  show g.symm (algebraMap L _ y) ∈ W.1 ↔ _
  rw [AlgEquiv.commutes]; rfl

theorem towerPlaceTranslate_stab {S : Set (HPlace k L)} (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    twStab (towerPlaceTranslate g W) = (twStab W).map (MulAut.conj g).toMonoidHom := by
  ext σ
  simp only [Subgroup.mem_map]
  constructor
  · intro hσ
    refine ⟨g⁻¹ * σ * g, ?_, by simp [mul_assoc]⟩
    intro a
    have := hσ (g a)
    simp only [towerPlaceTranslate_mem] at this
    simpa [AlgEquiv.mul_apply] using this
  · rintro ⟨τ, hτ, rfl⟩ a
    simp only [towerPlaceTranslate_mem, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, AlgEquiv.mul_apply]
    have := hτ (g.symm a)
    simpa [AlgEquiv.aut_inv] using this

theorem towerPlaceTranslate_of_trans {S : Set (HPlace k L)} (W W' : towerPlace k L A l S) (g : towerGaloisGroup₂ k L A l S)
    (h : ∀ a, a ∈ W'.1 ↔ g.symm a ∈ W.1) : W' = towerPlaceTranslate g W := by
  apply Subtype.ext; ext a; exact h a

end

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem exists_towerPlace_comap_eq (S : Set (HPlace k L)) (V : HPlace k L) :
    ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = V.1 := by
  letI : Algebra k (twT k L A l S) := ((algebraMap L _).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L (twT k L A l S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨P, hP⟩ := exists_place_comap_eq₅ (K := k) (F := L) (F' := twT k L A l S) V
  exact ⟨⟨P.1, P.2.2, fun c => P.2.1 c⟩, hP⟩

theorem exists_up_gen {E E' : IntermediateField L A} (hle : E ≤ E')
    (W0 : ValuationSubring E) (hk : ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W0)
    (hne : W0 ≠ ⊤) : ∃ P : ValuationSubring E', P ≠ ⊤ ∧
      (∀ c : k, algebraMap L E' (algebraMap k L c) ∈ P) ∧
      ∀ (y : E) (y' : E'), (y' : A) = (y : A) → (y' ∈ P ↔ y ∈ W0) := by
  letI : Algebra k E := ((algebraMap L _).comp (algebraMap k L)).toAlgebra
  letI : Algebra E E' := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  letI : Algebra k E' := ((algebraMap E E').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E E' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨P, hP⟩ := exists_place_comap_eq₅ (K := k) (F := E) (F' := E') ⟨W0, hk, hne⟩
  refine ⟨P.1, P.2.2, fun c => ?_, fun y y' hy => ?_⟩
  · have h := P.2.1 c
    have e : algebraMap k E' c = algebraMap L E' (algebraMap k L c) := Subtype.ext rfl
    rw [← e]; exact h
  · have e : algebraMap E E' y = y' := Subtype.ext hy.symm
    have h2 : y ∈ W0 ↔ algebraMap E E' y ∈ P.1 := by
      have : y ∈ (⟨W0, hk, hne⟩ : HPlace k E).1 ↔ y ∈ P.1.comap (algebraMap E E') := by rw [hP]
      exact this
    rw [h2, e]

theorem exists_towerPlace_extending {S S' : Set (HPlace k L)} (hle : twT k L A l S ≤ twT k L A l S')
    (W0 : towerPlace k L A l S) : ∃ W : towerPlace k L A l S', ∀ (y : twT k L A l S) (y' : twT k L A l S'),
      (y' : A) = (y : A) → (y' ∈ W.1 ↔ y ∈ W0.1) := by
  obtain ⟨P, h1, h2, h3⟩ := exists_up_gen (k := k) hle W0.1 W0.2.2 W0.2.1
  exact ⟨⟨P, h1, h2⟩, h3⟩

theorem over_of_below {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∉ S)
    (W : towerPlace k L A l S) (hW : W.1.comap (algebraMap L _) = x.1) : ¬ twOverSet k L S _ W.1 := by
  rintro ⟨V, hV, hWV⟩
  apply hx
  have : V = x := Subtype.ext (hWV.symm.trans hW)
  exact this ▸ hV

end

section
variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem match_tow {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} {Q : ℕ}
    {ph : twT k L A l S ≃+* twT k L A l S} {ps : twT k' L' A' l S' ≃+* twT k' L' A' l S'}
    {al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'} (hM : twMatch S S' Q ph ps al) :
    twTowHyp k L A l S ∧ twTowHyp k' L' A' l S' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, -⟩ := hM
  exact ⟨⟨h1, h14, h3, h5, h6, h11, h9, h12⟩, ⟨h2, h15, h4, h7, h8, h11, h10, h13⟩⟩

theorem match_frob {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} {Q : ℕ}
    {ph : twT k L A l S ≃+* twT k L A l S} {ps : twT k' L' A' l S' ≃+* twT k' L' A' l S'}
    {al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'} (hM : twMatch S S' Q ph ps al) :
    twFrob Q ph ∧ twFrob Q ps := ⟨hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

theorem mem_inertiaGroupsOver_iff_map_mem {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} {Q : ℕ}
    {ph : twT k L A l S ≃+* twT k L A l S} {ps : twT k' L' A' l S' ≃+* twT k' L' A' l S'}
    {al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'} (hM : twMatch S S' Q ph ps al) :
    ∀ I : Subgroup (towerGaloisGroup₂ k L A l S),
      I ∈ towerInertiaGroupsOverSet l S ↔ I.map al.toMulEquiv.toMonoidHom ∈ towerInertiaGroupsOverSet l S' :=
  hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem match_conj {S : Set (HPlace k L)} {S' : Set (HPlace k' L')} {Q : ℕ}
    {ph : twT k L A l S ≃+* twT k L A l S} {ps : twT k' L' A' l S' ≃+* twT k' L' A' l S'}
    {al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'} (hM : twMatch S S' Q ph ps al) :
    ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g') :=
  hM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

end G
end PadicSections

end
