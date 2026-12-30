import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open IsLocalRing ArtinSoluble.CA Function TrivSqZeroExt

theorem completeNoetherianLocal_of_artinian (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] : IsCNL R := by
  obtain ⟨n, hn⟩ : IsNilpotent (maximalIdeal R) := IsLocalRing.jacobson_eq_maximalIdeal (R := R) ⊥ bot_ne_top ▸ IsArtinianRing.isNilpotent_jacobson_bot
  have : IsAdicComplete (maximalIdeal R) R := isAdicComplete_of_pow_le (I := ⊥) (a := 1) (by simp) hn.le
  exact {}

structure Push {A : Type} [CommRing A] (V : Ideal A) (u : A) (E : Type) [CommRing E] where
  ι : A →+* E
  res : E →+* A ⧸ V
  j : V →+ E
  inj : Injective j
  j_smul : ∀ (a : A) (m : V), j (a • m) = ι a * j m
  j_mul : ∀ m n, j m * j n = 0
  ι_V : ∀ m : V, ι m.1 = j (u • m)
  res_ι : ∀ a, res (ι a) = Ideal.Quotient.mk V a
  res_j : ∀ m, res (j m) = 0
  exact : ∀ e, res e = 0 → ∃ m, j m = e

theorem exists_push {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A] (V : Ideal A) (le : V ≤ maximalIdeal A)
    (V2 : ∀ a ∈ V, ∀ b ∈ V, a * b = 0) (u : A) :
    ∃ (E : Type) (_ : CommRing E) (P : Push V u E), IsCNL E ∧ IsLocalHom P.ι ∧ IsLocalHom P.res := by
  have z : ∀ (a : A) (m : V), a ∈ V → a • m = 0 := fun a m ha => Subtype.ext (V2 a ha m.1 m.2)
  let N : Ideal (TrivSqZeroExt A V) :=
    { carrier := {x | ∃ k : V, x.fst = k ∧ x.snd = -(u • k)}
      zero_mem' := ⟨0, rfl, by simp⟩
      add_mem' := by
        rintro x y ⟨k, hx, ex⟩ ⟨l, hy, ey⟩
        exact ⟨k + l, by simp [hx, hy], by rw [snd_add, ex, ey, smul_add, neg_add]⟩
      smul_mem' := by
        rintro c x ⟨k, hx, ex⟩
        refine ⟨c.fst • k, by simp [hx], ?_⟩
        rw [smul_eq_mul, snd_mul, ex, op_smul_eq_smul, z x.fst c.snd (by rw [hx]; exact k.2), add_zero, smul_neg, smul_comm] }
  let q : TrivSqZeroExt A V →+* TrivSqZeroExt A V ⧸ N := Ideal.Quotient.mk N
  let res : TrivSqZeroExt A V ⧸ N →+* A ⧸ V := Ideal.Quotient.lift N ((Ideal.Quotient.mk V).comp (fstHom A A V).toRingHom)
    fun x ⟨k, hx, _⟩ => Ideal.Quotient.eq_zero_iff_mem.2 (show x.fst ∈ V from hx ▸ k.2)
  let j : V →+ TrivSqZeroExt A V ⧸ N := q.toAddMonoidHom.comp (inrHom A V).toAddMonoidHom
  have ex : ∀ e, res e = 0 → ∃ m, j m = e := fun e he => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e
    have hx : x.fst ∈ V := Ideal.Quotient.eq_zero_iff_mem.1 he
    refine ⟨u • (⟨x.fst, hx⟩ : V) + x.snd, Ideal.Quotient.eq.2 ⟨-⟨x.fst, hx⟩, ?_, ?_⟩⟩ <;> simp
  let P : Push V u (TrivSqZeroExt A V ⧸ N) :=
    { ι := q.comp (inlHom A V)
      res := res
      j := j
      inj := (injective_iff_map_eq_zero _).2 fun m hm => by
        obtain ⟨k, h, e⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hm
        have : k = 0 := Subtype.ext (by simpa using h.symm)
        simpa [this] using e
      j_smul := fun a m => (congrArg q (inl_mul_inr a m).symm).trans (map_mul q _ _)
      j_mul := fun m n => (map_mul q _ _).symm.trans ((congrArg q (inr_mul_inr A m n)).trans (map_zero q))
      ι_V := fun m => Ideal.Quotient.eq.2 ⟨m, by simp, by simp⟩
      res_ι := fun _ => rfl
      res_j := fun m => Ideal.Quotient.eq_zero_iff_mem.2 (by simp)
      exact := ex }
  have N1 : N ≠ ⊤ := fun e => by
    obtain ⟨k, h, -⟩ := (show (1 : TrivSqZeroExt A V) ∈ N from e ▸ trivial)
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 (le (by have := k.2; rw [← h] at this; simpa using this)))
  have : Nontrivial (TrivSqZeroExt A V ⧸ N) := Ideal.Quotient.nontrivial_iff.2 N1
  have : IsLocalRing (TrivSqZeroExt A V) := .of_isUnit_or_isUnit_one_sub_self fun x => by
    simpa only [isUnit_iff_isUnit_fst, fst_sub, fst_one] using isUnit_or_isUnit_one_sub_self x.fst
  have : IsLocalRing (TrivSqZeroExt A V ⧸ N) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have : Module.Finite A (TrivSqZeroExt A V) := Module.Finite.of_surjective (LinearMap.coprod (Algebra.linearMap A (TrivSqZeroExt A V)) (inrHom A V)) fun x =>
    ⟨(x.fst, x.snd), by simp [algebraMap_eq_inl, inl_fst_add_inr_snd_eq]⟩
  have : IsArtinianRing (TrivSqZeroExt A V) := IsArtinianRing.of_finite A (TrivSqZeroExt A V)
  have : IsArtinianRing (TrivSqZeroExt A V ⧸ N) := Ideal.Quotient.mk_surjective.isArtinianRing
  have locq : IsLocalHom q := .of_surjective _ Ideal.Quotient.mk_surjective
  have loci : IsLocalHom (inlHom A V) := ⟨fun a ha => by simpa [isUnit_iff_isUnit_fst] using ha⟩
  have locres : IsLocalHom res := ⟨fun e he => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective e
    have : IsLocalHom (Ideal.Quotient.mk V) :=
      have : Nontrivial (A ⧸ V) := Ideal.Quotient.nontrivial_iff.2 fun e => (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (e ▸ le))
      .of_surjective _ Ideal.Quotient.mk_surjective
    exact (isUnit_iff_isUnit_fst.2 ((isUnit_map_iff (Ideal.Quotient.mk V) x.fst).1 he)).map q⟩
  exact ⟨_, inferInstance, P, completeNoetherianLocal_of_artinian _, RingHom.isLocalHom_comp _ _, locres⟩

end ArtinAllFieldsProofs.DecompositionCharacterLifts
