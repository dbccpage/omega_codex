import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Main
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G
namespace PlaceStabilizerConjugation

open B

theorem trace_eq {L T : Type} [Field L] [Field T] [Algebra L T] (ψ : T ≃+* T)
    (hf : ∀ x : L, ∃ y : L, ψ (algebraMap L T x) = algebraMap L T y) (X Y : ValuationSubring T)
    (h : X.comap (algebraMap L T) = Y.comap (algebraMap L T)) :
    (X.comap ψ.toRingHom).comap (algebraMap L T) = (Y.comap ψ.toRingHom).comap (algebraMap L T) := by
  ext x
  obtain ⟨y, hy⟩ := hf x
  simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hy]
  have := congrArg (fun V : ValuationSubring L => y ∈ V) h
  simpa [ValuationSubring.mem_comap] using this

theorem comap_comap_symm {T : Type} [Field T] (ψ : T ≃+* T) (X : ValuationSubring T) :
    (X.comap ψ.toRingHom).comap ψ.symm.toRingHom = X := by
  ext x
  simp [ValuationSubring.mem_comap]

theorem over_iff {k L T : Type} [Field k] [Field L] [Algebra k L] [Field T] [Algebra L T]
    (V : HPlace k L) (W : ValuationSubring T) :
    twOverSet k L {V} T W ↔ W.comap (algebraMap L T) = V.1 := by
  constructor
  · rintro ⟨V', hV', h⟩
    rw [Set.mem_singleton_iff] at hV'
    subst hV'; exact h
  · intro h; exact ⟨V, rfl, h⟩

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def cj (ph : twT k L A l S ≃+* twT k L A l S)
    (hs : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (τ : towerGaloisGroup₂ k L A l S) :
    towerGaloisGroup₂ k L A l S :=
  AlgEquiv.ofRingEquiv (f := (ph.symm.trans τ.toRingEquiv).trans ph) (fun x => by
    obtain ⟨y, hy⟩ := hs x
    show ph (τ (ph.symm (algebraMap L _ x))) = algebraMap L _ x
    rw [hy, τ.commutes, ← hy, ph.apply_symm_apply])

theorem towerGaloisConj_apply (ph : twT k L A l S ≃+* twT k L A l S)
    (hs : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y) (τ : towerGaloisGroup₂ k L A l S)
    (x : twT k L A l S) : cj ph hs τ x = ph (τ (ph.symm x)) := rfl

def comapTowerPlace (ph : twT k L A l S ≃+* twT k L A l S)
    (hk : ∀ c : k, ∃ c' : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c'))
    (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap ph.toRingHom, fun h => W.2.1 (by
      ext x
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have : ph.symm x ∈ W.1.comap ph.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      simpa [ValuationSubring.mem_comap] using this),
    fun c => by
      obtain ⟨c', hc'⟩ := hk c
      show ph _ ∈ W.1
      rw [hc']; exact W.2.2 c'⟩

theorem mem_twStab_plc_iff (ph : twT k L A l S ≃+* twT k L A l S)
    (hk : ∀ c : k, ∃ c' : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c'))
    (hs : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (W : towerPlace k L A l S) (τ : towerGaloisGroup₂ k L A l S) :
    τ ∈ twStab (comapTowerPlace ph hk W) ↔ cj ph hs τ ∈ twStab W := by
  constructor
  · intro h b
    have := h (ph.symm b)
    simpa [comapTowerPlace, ValuationSubring.mem_comap, towerGaloisConj_apply] using this
  · intro h a
    have := h (ph a)
    simpa [comapTowerPlace, ValuationSubring.mem_comap, towerGaloisConj_apply] using this

theorem keepsS_of {n : ℕ} (S' : Fin n → HPlace k L) (hT : twTowHyp k L A l (Set.range S'))
    (ph : twT k L A l (Set.range S') ≃+* twT k L A l (Set.range S'))
    (hk : ∀ c : k, ∃ c' : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c'))
    (hf : ∀ x : L, ∃ y : L, ph (algebraMap L _ x) = algebraMap L _ y)
    (hs : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (H : ∀ i, ∃ Wq Wq2 : towerPlace k L A l (Set.range S'), twOverSet k L {S' i} _ Wq.1 ∧
      twOverSet k L {S' i} _ Wq2.1 ∧ ∀ τ, τ ∈ twStab Wq2 ↔ cj ph hs τ ∈ twStab Wq) :
    HR.KeepsS l S' ph := by
  intro i W
  obtain ⟨Wq, Wq2, hq, hq2, hst⟩ := H i
  have hstab : twStab (comapTowerPlace ph hk Wq) = twStab Wq2 := by
    ext τ; rw [mem_twStab_plc_iff ph hk hs, hst]
  have hSep := twSep_final k L A l (Set.range S') hT
  have hbase : twBase k L A l := ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  have hq2S : twOverSet k L (Set.range S') _ Wq2.1 := by
    obtain ⟨V, hV, h⟩ := hq2
    rw [Set.mem_singleton_iff] at hV; subst hV
    exact ⟨S' i, Set.mem_range_self i, h⟩
  have hne : twStab Wq2 ≠ ⊥ := hSep.1 Wq2 hq2S
  have hcS : twOverSet k L (Set.range S') _ (comapTowerPlace ph hk Wq).1 := by
    by_contra hc
    exact hne (hstab ▸ (towerUnramifiedOutside_holds k L A l (Set.range S') hbase).2.1 _ hc)
  have heq : comapTowerPlace ph hk Wq = Wq2 := by
    by_contra hc
    have := hSep.2 _ _ hcS hq2S hc
    rw [hstab, inf_idem] at this
    exact hne this
  have hc1 : (Wq.1.comap ph.toRingHom).comap (algebraMap L _) = (S' i).1 := by
    have : (comapTowerPlace ph hk Wq).1 = Wq.1.comap ph.toRingHom := rfl
    rw [← this, heq]; exact (over_iff _ _).mp hq2
  rw [over_iff, over_iff]
  constructor
  · intro h
    rw [← hc1]
    exact trace_eq ph hf _ _ (h.trans ((over_iff _ _).mp hq).symm)
  · intro h
    have := trace_eq ph.symm hs _ _ (h.trans hc1.symm)
    rw [comap_comap_symm, comap_comap_symm] at this
    rw [this]; exact (over_iff _ _).mp hq

end PlaceStabilizerConjugation
end G
end PadicSections
