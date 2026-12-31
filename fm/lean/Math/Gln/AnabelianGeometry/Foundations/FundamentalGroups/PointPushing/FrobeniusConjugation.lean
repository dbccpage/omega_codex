import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PointPushing.InertiaConjugation

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem exists_continuousMulEquiv_twIsConj (hAd : GaloisConjHomeomorphism) {S : Set (HPlace k L)}
    (php : twT k L A l S ≃+* twT k L A l S)
    (h1 : ∀ x : L, ∃ y : L, php (algebraMap L _ x) = algebraMap L _ y)
    (h2 : ∀ x : L, ∃ y : L, php.symm (algebraMap L _ x) = algebraMap L _ y) :
    ∃ Φ : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S, ∀ σ, twIsConj php σ (Φ σ) := by
  obtain ⟨c, hc⟩ := hAd L (twT k L A l S) php h1 h2
  exact ⟨c, fun σ x => hc σ x⟩

theorem frobenius_conj_keeps_inertia_normalClosure {S : Set (HPlace k L)} (W : towerPlace k L A l S)
    (php : twT k L A l S ≃+* twT k L A l S) (hW : W.1.comap php.toRingHom = W.1)
    (Φ : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S) (hΦ : ∀ σ, twIsConj php σ (Φ σ)) :
    ∀ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S))).topologicalClosure,
      Φ σ ∈ (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S))).topologicalClosure := by
  have hW' : ∀ a, a ∈ W.1 ↔ php.symm a ∈ W.1 := by
    intro a
    have := congrArg (fun V : ValuationSubring _ => php.symm a ∈ V) hW
    simp only [ValuationSubring.mem_comap] at this
    rw [← this]
    simp
  have hs := twStab_map_conj_eq W W php Φ.toMulEquiv hΦ hW'
  have hN : (Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S))).map Φ.toMulEquiv.toMonoidHom =
      Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S)) := by
    rw [Subgroup.map_normalClosure _ _ Φ.surjective]
    congr 1
    rw [← Subgroup.coe_map]
    exact congrArg _ hs
  intro σ hσ
  have hσ' : σ ∈ closure ((Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S))) : Set (towerGaloisGroup₂ k L A l S)) := by
    have : σ ∈ ((Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S))).topologicalClosure :
      Set (towerGaloisGroup₂ k L A l S)) := hσ
    rwa [Subgroup.topologicalClosure_coe] at this
  have h3 := image_closure_subset_closure_image Φ.continuous (Set.mem_image_of_mem Φ hσ')
  show Φ σ ∈ ((Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S))).topologicalClosure :
    Set (towerGaloisGroup₂ k L A l S))
  rw [Subgroup.topologicalClosure_coe]
  have h4 : ((Φ.toMulEquiv.toMonoidHom : towerGaloisGroup₂ k L A l S →* towerGaloisGroup₂ k L A l S) ''
      ((Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S)) : Set (towerGaloisGroup₂ k L A l S)))) =
      ((Subgroup.normalClosure (twStab W : Set (towerGaloisGroup₂ k L A l S))) : Set (towerGaloisGroup₂ k L A l S)) := by
    rw [← Subgroup.coe_map, hN]
  convert h3 using 2
  exact h4.symm

end G
end PadicSections

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem twBase_of_twTowHyp {S : Set (HPlace k L)} (h : twTowHyp k L A l S) : twBase k L A l :=
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

theorem frobeniusConj_eq_pow_of_twCan (hFC : FrobeniusOnCanonicalGenerator) {S : Set (HPlace k L)} (hT : twTowHyp k L A l S)
    (z : ℕ → k) (hz : twRoots k l z) (W : towerPlace k L A l S) (Q : ℕ)
    (php : twT k L A l S ≃+* twT k L A l S) (hF : twFrob Q php) (hW : W.1.comap php.toRingHom = W.1)
    (si : towerGaloisGroup₂ k L A l S) (hsi : twCan z W si)
    (Φ : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S) (hΦ : ∀ σ, twIsConj php σ (Φ σ)) :
    Φ si = si ^ Q :=
  hFC k L A l S (twBase_of_twTowHyp hT) z hz Q php hF.2.1 hF.2.2.1 (fun a => hF.2.2.2.1 (z a)) W hW
    si (Φ si) hsi (hΦ si)

theorem exists_twStab_map_frobenius_eq_conj {S : Set (HPlace k L)} {x : HPlace k L} (z : ℕ → k)
    (W : towerPlace k L A l (insert x S)) {r : ℕ} (Wc : Fin r → towerPlace k L A l (insert x S))
    (hD : towerDatumHypotheses S x z W Wc) (Q : ℕ)
    (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S)) (hF : twFrob Q php) (hQ : Q % l = 1)
    (hW : W.1.comap php.toRingHom = W.1)
    (Φ : towerGaloisGroup₂ k L A l (insert x S) ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hΦ : ∀ σ, twIsConj php σ (Φ σ)) :
    ∀ i, ∃ (i' : Fin r) (w : towerGaloisGroup₂ k L A l (insert x S)),
      (twStab (Wc i)).map Φ.toMulEquiv.toMonoidHom = (twStab (Wc i')).map (MulAut.conj w).toMonoidHom := by
  obtain ⟨hT, hxS, _, hWx, hWc, hWu⟩ := hD
  obtain ⟨⟨d, _, hQd⟩, h1, h2, h4, _, h6⟩ := hF
  have hQ0 : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · simp [h] at hQ
    · exact h
  have hW' : ∀ a, a ∈ W.1 ↔ php.symm a ∈ W.1 := by
    intro a
    have := congrArg (fun V : ValuationSubring _ => php.symm a ∈ V) hW
    simp only [ValuationSubring.mem_comap] at this
    rw [← this]
    simp
  intro i
  have hk : ∀ c : k, php.symm (algebraMap L _ (algebraMap k L c)) ∈ (Wc i).1 := by
    intro c
    have : IsAlgClosed k := hT.1
    obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c hQ0
    have : php.symm (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L e) := by
      rw [RingEquiv.symm_apply_eq, h4 e, ← map_pow, ← map_pow, he]
    rw [this]; exact (Wc i).2.2 e
  set W₂ := TowerPlaceImageRingAut (Wc i) php hk
  have hs := twStab_map_conj_eq (Wc i) W₂ php Φ.toMulEquiv hΦ (fun a => Iff.rfl)
  have hcomap : W₂.1.comap php.toRingHom = (Wc i).1 := by
    ext a
    show php.symm (php a) ∈ (Wc i).1 ↔ a ∈ (Wc i).1
    simp
  obtain ⟨Vi, hViS, hVi⟩ := hWc i
  have hover : twOverSet k L (insert x S) _ W₂.1 := by
    rw [h6 W₂.1, hcomap]
    exact ⟨Vi, Set.mem_insert_of_mem _ hViS, hVi⟩
  obtain ⟨V, hV, hVc⟩ := hover
  have hVS : V ∈ S := by
    rcases hV with hVx | hV
    · exfalso
      rw [hVx] at hVc
      apply hxS
      have : Vi = x := by
        apply Subtype.ext
        ext a
        obtain ⟨a', ha'⟩ := h1 a
        have e1 : php.symm (algebraMap L _ a') = algebraMap L _ a := by
          rw [RingEquiv.symm_apply_eq, ha']
        calc a ∈ Vi.1 ↔ algebraMap L _ a ∈ (Wc i).1 := by rw [← hVi]; rfl
          _ ↔ algebraMap L _ a' ∈ W₂.1 := by
              show _ ↔ php.symm (algebraMap L _ a') ∈ (Wc i).1
              rw [e1]
          _ ↔ a' ∈ x.1 := by rw [← hVc]; rfl
          _ ↔ algebraMap L _ a' ∈ W.1 := by rw [← hWx]; rfl
          _ ↔ algebraMap L _ a ∈ W.1 := by rw [hW', e1]
          _ ↔ a ∈ x.1 := by rw [← hWx]; rfl
      exact this ▸ hViS
    · exact hV
  obtain ⟨i', hi', _⟩ := hWu V hVS
  obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l (insert x S) (twBase_of_twTowHyp hT) (Wc i') W₂ (by rw [hi', hVc])
  have hs2 := twStab_map_conj_eq (Wc i') W₂ g.toRingEquiv (MulAut.conj g) (twIsConj_mulAut_conj g)
    (fun a => hg a)
  exact ⟨i', g, hs.trans hs2.symm⟩

end G
end PadicSections
