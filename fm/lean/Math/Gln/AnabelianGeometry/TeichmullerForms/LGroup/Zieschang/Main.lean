import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Zieschang.Reduction
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Zieschang.StandardPolygon
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.Loops

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
open Function Push

variable {g n : ℕ} {f p : MulAut (SurfaceGroup g (n + 1))}

theorem standard_hasPushes : (standard g n).HasPushes (crossings g n) := by
  have h (x : Letter g n) : ∃ p ∈ crossings g n, (standard g n).IsPush (.of x) p :=
    let ⟨p, hp⟩ := exists_isCrossing x; ⟨p, Subgroup.subset_closure (.inr ⟨x, hp⟩), isPush_iff.2 hp⟩
  have h' (x : Letter g n) (hx) : ∃ p ∈ crossings g n, (standard g n).IsPush (bar (.of x)) p :=
    let ⟨p, hD, hp⟩ := h x; ⟨p⁻¹, inv_mem hD, hp.inv standard_valid hx⟩
  rintro (i | i | i | i | i | _) hx
  exacts [h (.inl i), h (.inr (.inl i)), h' (.inl i) (by simp), h' (.inr (.inl i)) (by simp),
    h (.inr (.inr i)), absurd rfl hx]

theorem inv_conj_mem_of_isCrossing (hf : ∀ j, IsConj (gen (.inr (.inr j))) (f (gen (.inr (.inr j)))))
    (hτ : f τ = τ) {x} (hp : IsCrossing x p) : f⁻¹ * p * f ∈ crossings g n := by
  let ι : SurfaceGroup g (n + 1) →* FreeGroup (Letter g n) := ofValues .of
  have hι : Injective ι := LeftInverse.injective (g := FreeGroup.lift gen)
    (ext_gen (f := (FreeGroup.lift gen).comp ι) (f' := .id _) fun x => by simp [ι])
  have hD : ((standard g n).map f).HasPushes ((crossings g n).map (MulAut.conj f).toMonoidHom) := fun x hx =>
    let ⟨q, hD, hq⟩ := standard_hasPushes x hx; ⟨_, ⟨q, hD, rfl⟩, hq.map f⟩
  have (y : Side g n) (hy : y ≠ o) : ∃ k, Weight (bar y = y) (ι (((standard g n).map f).side y)) k := by
    by_cases hb : bar y = y
    · obtain ⟨j, rfl⟩ : ∃ j, y = .c j := by cases y <;> simp at hy hb ⊢
      obtain ⟨γ, e⟩ := isConj_iff.1 (hf j)
      exact ⟨_, by simpa [← e, ι] using Weight.conj hb (ι γ)⁻¹ (.of (.inr (.inr j))) rfl⟩
    exact ⟨_, by simpa only [inv_one, one_mul] using Weight.halves hb 1 (ι (((standard g n).map f).side y))⟩
  choose! k hk using this
  obtain ⟨_, ⟨q, hD, rfl⟩, hq⟩ := hD.of_letters hι (standard_valid.map f) hk standard_valid
    (fun y => by cases y <;> simp [ι]) (by simp [hτ]) (by simp) (by simp) (.of x)
    (by rcases x with i | i | i <;> simp)
  replace hq : IsCrossing x (f * q * f⁻¹) := isPush_iff.1 hq
  obtain rfl : p = f * q * f⁻¹ := aut_ext fun y => (eq_or_ne y x).elim
    (· ▸ hp.2.trans hq.2.symm) fun h => (hp.1 y h).trans (hq.1 y h).symm
  simpa [mul_assoc] using hD

theorem conj_mem_crossings (hf : f ∈ PureAut g (n + 1)) (hp : p ∈ crossings g n) :
    f * p * f⁻¹ ∈ crossings g n := by
  have inner (γ) : MulAut.conj γ ∈ crossings g n := Subgroup.subset_closure (.inl ⟨γ, rfl⟩)
  refine (Subgroup.closure_le ((crossings g n).comap (MulAut.conj f).toMonoidHom)).2 ?_ hp
  rintro p (⟨γ, rfl⟩ | ⟨x, hp⟩) <;> change f * _ * f⁻¹ ∈ crossings g n
  · convert inner (f γ)
    ext; simp
  obtain ⟨γ, hγ⟩ : ∃ γ, γ * τ * γ⁻¹ = f τ := isConj_iff.1 (hf (.last n))
  have hf' : f⁻¹ * MulAut.conj γ ∈ PureAut g (n + 1) := mul_mem (inv_mem hf) fun _ => isConj_iff.2 ⟨γ, rfl⟩
  have := inv_conj_mem_of_isCrossing (fun j => hf' j.castSucc)
    (by rw [MulAut.mul_apply, MulAut.conj_apply, hγ, MulAut.inv_apply_self]) hp
  simpa [mul_assoc] using mul_mem (mul_mem (inner γ) this) (inv_mem (inner γ))

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Zieschang
