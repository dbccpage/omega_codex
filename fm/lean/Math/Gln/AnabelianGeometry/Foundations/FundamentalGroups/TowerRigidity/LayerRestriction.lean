import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.KummerReduction

noncomputable section

namespace PadicSections.G

open B

theorem genRigRes : AutRestrictsToLayer := by
  intro k L A _ _ _ _ _ hk hA halg hL p l hp hc hl hlp hPic S hS σ h1 h2 h3 h4 N hN hkeep
  letI := GenRigAlg k L A N
  have hT : ∀ x : N, (x : A) ∈ twT k L A l S := fun x => hN.1 x.2
  have hfw : ∀ x : N, ((σ ⟨(x : A), hT x⟩ : twT k L A l S) : A) ∈ N :=
    fun x => (hkeep ⟨(x : A), hT x⟩).1 x.2
  have hbw : ∀ x : N, ((σ.symm ⟨(x : A), hT x⟩ : twT k L A l S) : A) ∈ N := by
    intro x
    apply (hkeep (σ.symm ⟨(x : A), hT x⟩)).2
    rw [RingEquiv.apply_symm_apply]; exact x.2
  let e : N ≃+* N :=
    { toFun := fun x => ⟨_, hfw x⟩
      invFun := fun x => ⟨_, hbw x⟩
      left_inv := fun x => by
        apply Subtype.ext
        change ((σ.symm (σ ⟨(x : A), hT x⟩) : twT k L A l S) : A) = x
        rw [RingEquiv.symm_apply_apply]
      right_inv := fun x => by
        apply Subtype.ext
        change ((σ (σ.symm ⟨(x : A), hT x⟩) : twT k L A l S) : A) = x
        rw [RingEquiv.apply_symm_apply]
      map_mul' := fun x y => by
        apply Subtype.ext
        show ((σ ((⟨(x : A), hT x⟩ : twT k L A l S) * ⟨(y : A), hT y⟩) : twT k L A l S) : A) = _
        rw [map_mul]
        rfl
      map_add' := fun x y => by
        apply Subtype.ext
        show ((σ ((⟨(x : A), hT x⟩ : twT k L A l S) + ⟨(y : A), hT y⟩) : twT k L A l S) : A) = _
        rw [map_add]
        rfl }
  have hfix : ∀ c : k, e (algebraMap k N c) = algebraMap k N c := by
    intro c
    apply Subtype.ext
    change ((σ (algebraMap L (twT k L A l S) (algebraMap k L c)) : twT k L A l S) : A) = _
    rw [h1 c]
    rfl
  have hfix' : ∀ c : k, e.symm (algebraMap k N c) = algebraMap k N c := by
    intro c
    rw [RingEquiv.symm_apply_eq, hfix c]
  refine ⟨⟨e, fun c => ⟨c, hfix c⟩, fun c => ⟨c, hfix' c⟩⟩, fun a ha => rfl, hfix⟩

end PadicSections.G
