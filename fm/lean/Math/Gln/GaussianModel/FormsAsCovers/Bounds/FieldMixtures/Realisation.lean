import Gln.GaussianModel.FormsAsCovers.Bounds.FieldMixtures.Realisation.UltrapowerAction

namespace FormsAsCovers.Bound.Field

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent Hall
open RamanujanBound (len rank Length)
open QuaternionForms (NRing)

variable {K 𝔄 : Type} [OpField K] [NRing 𝔄] {C : Type} [SmallCategory C] [Abelian C] [Length C] {X : C} {ρ : 𝔄 →+* End X}

theorem IsPure.exists_field (W : Words K 𝔄) (h : IsPure ρ) : ∃ (R : Type) (_ : OpField R) (T : 𝔄 →+* R),
    (∀ (g : Laurent.Sym) x, T (g • x) = g • T x) ∧ (∀ x, rank (act ρ x) = len X * ‖T x‖) ∧ ∀ S : Set Site, S.Countable →
      ∃ (D : Type) (_ : SmallCategory D) (_ : Abelian D) (_ : Length D) (Z : D) (σ : R →+* End Z) (β : wildOn ρ S →+* End Z),
        (∀ w, ActsOn σ σ S (β w)) ∧ ∀ (f : FreeRing (𝔄 ⊕ wildOn ρ S)) (r : ℝ),
          (∀ g : Laurent.Sym, (∀ t ∈ S, g t = t) → rank (FreeRing.lift (Sum.elim (fun a => ρ (g • a)) Subtype.val) f).asHom = r) →
            rank (FreeRing.lift (Sum.elim (fun a => σ (T a)) β) f).asHom = r := by
  obtain ⟨N₀, _, e, norm₀⟩ := exists_lin_action (.id (End X)) h.pos
  obtain ⟨N, _, j, norm, copies⟩ := Realise.exists_copies (Realise.hasSpectators W) (e.comp ρ) (Realise.multiplies h fun _ => norm₀ _).symm
  replace norm (x : End X) : rank x.asHom = len X * ‖j (e x)‖ := norm _ ▸ norm₀ x
  choose u conj using copies
  obtain ⟨M, _, ⟨O⟩⟩ := Realise.exists_orders N
  have pure : Realise.Multiplies (‖j.comp (e.comp ρ) ·‖) := Realise.multiplies h fun _ => norm _
  obtain ⟨R, _, T, M', _, σ, d, smul, size, same, wild⟩ := O.exists_field W pure
  refine ⟨R, _, T, smul, fun x => (norm _).trans (congrArg _ ?_), fun S c => ?_⟩
  · rw [← RamanujanBound.norm_action σ, same, size]; exact (O.norm fun g => pure.symm g x).symm
  obtain ⟨D, _, _, _, Z, φ, scale⟩ := Realise.exists_scaled_object M' h.pos
  let rep (π : Laurent.Sym) : Laurent.Sym := Classical.epsilon fun g : Laurent.Sym => ∀ s ∈ S, g s = π s
  have fix (π) : ∀ s ∈ S, ((rep π)⁻¹ * π) s = s := fun s m =>
    Equiv.Perm.inv_eq_iff_eq.2 (Classical.epsilon_spec (p := fun g : Laurent.Sym => ∀ s ∈ S, g s = π s) ⟨π, by simp⟩ s m).symm
  let v (g) : End X →+* Op N := (MulSemiringAction.toRingHom _ (Op N) (ConjAct.toConjAct (u g))).comp (j.comp e)
  have copy (π a) : v (rep π) (ρ (((rep π)⁻¹ * π) • a)) = j (e (ρ (π • a))) :=
    (Units.mul_inv_eq_iff_eq_mul (u (rep π))).2 ((conj ..).trans (by rw [smul_smul, mul_inv_cancel_left]; rfl))
  let B : (Laurent.Sym → Op N) →+* End Z := φ.comp (d.comp O.D)
  refine ⟨D, _, _, ‹_›, Z, φ.comp σ, B.comp (RingHom.pi fun π => (v (rep π)).comp (wildOn ρ S).subtype), fun w x l => ?_, fun f r all => ?_⟩
  · refine (wild c (O.D fun π => v (rep π) w) (fun a l => .map (funext fun π => ?_) O.D) (fun π p l => .symm ((O.τ_D _ p).trans ?_)) x l).map φ
    · have : Commute w.1 (ρ (((rep π)⁻¹ * π) • a)) := (w.2 _ ⟨_, (l.image _).mono (by
        rintro _ ⟨s, n, rfl⟩ m; exact n (by rwa [Equiv.injective _ (fix π _ m)] at m)), rfl⟩).symm
      have := this.map (v (rep π)); rwa [copy] at this
    · have this (s) (m : s ∈ S) : π s = s := not_not.1 fun n => l n m
      simp +contextual only [rep, Equiv.Perm.mul_apply, this]
  have : FreeRing.lift (Sum.elim (fun a => φ.comp σ (T a)) (B.comp (RingHom.pi fun π => (v (rep π)).comp (wildOn ρ S).subtype))) =
      B.comp (RingHom.pi fun π => (v (rep π)).comp (FreeRing.lift (Sum.elim (fun a => ρ (((rep π)⁻¹ * π) • a)) Subtype.val))) := by
    ext (a | w) : 1 <;> rw [FreeRing.lift_of]
    · exact (congrArg φ (same a)).trans (congrArg B (funext fun π => by simpa using (copy π a).symm))
    · exact congrArg B (funext (by simp))
  rw [this]
  refine (scale _).trans (.trans (congrArg _ ((size _).trans (O.norm fun π => ?_))) (mul_div_cancel₀ r h.pos.ne'))
  rw [← all _ (fix π), norm, mul_div_cancel_left₀ _ h.pos.ne']
  exact Realise.norm_conj (u (rep π)) _

end FormsAsCovers.Bound.Field
