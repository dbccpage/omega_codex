import Gln.AnabelianGeometry.CoveringTowers.Action.Basic
import Gln.AnabelianGeometry.CoveringTowers.Surface.Lyndon
import Gln.AnabelianGeometry.CoveringTowers.Surface.Relator

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action.CrowellSequence

open Function

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (X : Level p g k G)

instance isProP_lastTerm : IsProP p (lastTerm X) := .of_le p (lastTerm_le_kernel X)

def deck : ProfiniteGrp.{0} :=
  have := Profinite.totallyDisconnectedSpace_quotient ((lastTerm X).subgroupOf X.kernel)
    ((isClosed_lastTerm X).preimage continuous_subtype_val)
  .of (X.kernel ⧸ (lastTerm X).subgroupOf X.kernel)

def toDeck : X.kernel →ₜ* deck X := Profinite.quotientMap ((lastTerm X).subgroupOf X.kernel)

theorem toDeck_surjective : Surjective (toDeck X) := QuotientGroup.mk_surjective

theorem toDeck_eq_one_iff (x : X.kernel) : toDeck X x = 1 ↔ x.1 ∈ lastTerm X :=
  QuotientGroup.eq_one_iff (N := (lastTerm X).subgroupOf X.kernel) x

def word : FreeProP p (Fin g ⊕ Fin g) →ₜ* X.kernel :=
  .comp ⟨X.marking.toMonoidHom.codRestrict _ X.marking_mem, X.marking.continuous.subtype_mk _⟩
    (SurfaceGroup.presentation p g)

theorem word_surjective : Surjective (word X) := fun x =>
  ((SurfaceGroup.presentation_surjective p g).exists.1 (X.range_marking.ge x.2)).imp fun _ => Subtype.ext

theorem word_relator : word X (relator p g) = 1 := by
  have : SurfaceGroup.presentation p g (relator p g) = 1 :=
    (SurfaceGroup.ker_presentation p g).ge (mem_consequences _)
  exact Subtype.ext ((congrArg X.marking this).trans (map_one _))

def deckWord : FreeProP p (Fin g ⊕ Fin g) →ₜ* deck X := (toDeck X).comp (word X)

theorem deckWord_apply (u : FreeProP p (Fin g ⊕ Fin g)) : deckWord X u = toDeck X (word X u) := rfl

theorem deckWord_surjective : Surjective (deckWord X) := (toDeck_surjective X).comp (word_surjective X)

theorem deckWord_relator : deckWord X (relator p g) = 1 := by rw [deckWord_apply, word_relator, map_one]

abbrev relations : Submodule (Iwasawa p (deck X)) (Fin g ⊕ Fin g → Iwasawa p (deck X)) :=
  .span _ {fox (deckWord X) (relator p g)}

abbrev Differentials : Type := (Fin g ⊕ Fin g → Iwasawa p (deck X)) ⧸ relations X

def boundary : Differentials X →ₗ[Iwasawa p (deck X)] Iwasawa p (deck X) :=
  (relations X).liftQ (Fox.boundary (deckWord X)) <| by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, boundary_fox, deckWord_relator, map_one,
      sub_self]

variable {X}

theorem exists_boundary_eq {a : Iwasawa p (deck X)} (ha : a ∈ Iwasawa.augmentationIdeal p _) :
    ∃ ω, boundary X ω = a :=
  (relations X).mkQ_surjective.exists.2 ((Fox.range_boundary (deckWord_surjective X)).ge ha)

def derivation (x : X.kernel) : Differentials X :=
  (relations X).mkQ (fox (deckWord X) (surjInv (word_surjective X) x))

theorem boundary_derivation (x : X.kernel) : boundary X (derivation x) = Iwasawa.of p (toDeck X x) - 1 := by
  rw [boundary, derivation, Submodule.mkQ_apply, Submodule.liftQ_apply, boundary_fox, deckWord_apply,
    surjInv_eq (word_surjective X)]

def embedding (v : Layer (lastTerm X)) : Differentials X :=
  derivation (Subgroup.inclusion (lastTerm_le_kernel X) (surjInv (Layer.mk_surjective _) v))

@[simp]
theorem toDeck_inclusion (v : lastTerm X) : toDeck X (Subgroup.inclusion (lastTerm_le_kernel X) v) = 1 :=
  (toDeck_eq_one_iff X _).2 v.2

theorem boundary_embedding (v : Layer (lastTerm X)) : boundary X (embedding v) = 0 := by
  rw [embedding, boundary_derivation, toDeck_inclusion, map_one, sub_self]

variable (hk : 1 ≤ k)

include hk

omit [Fact p.Prime] in
theorem derived_lastTerm : derived (lastTerm X) 1 = ⊥ := by
  rw [derived_derived, Nat.sub_add_cancel hk, X.derived_kernel_eq_bot]

theorem mkQ_fox_eq_zero_iff (u : FreeProP p (Fin g ⊕ Fin g)) :
    (relations X).mkQ (fox (deckWord X) u) = 0 ↔ word X u = 1 := by
  let θ := (Profinite.subtypeMap _).comp (word X)
  have hker : (deckWord X).toMonoidHom.ker = (lastTerm X).comap θ.toMonoidHom :=
    Subgroup.ext fun u => toDeck_eq_one_iff X _
  have hθ : θ.toMonoidHom.ker ≤ consequences (relator p g) ⊔ derived (deckWord X).toMonoidHom.ker 1 := by
    change X.marking.toMonoidHom.ker.comap (SurfaceGroup.presentation p g).toMonoidHom ≤ _
    rw [X.ker_marking, comap_derived _ fun x _ => SurfaceGroup.presentation_surjective p g x,
      SurfaceGroup.ker_presentation, sup_comm, hker, Subgroup.comap_top]
    refine sup_le_sup_left (le_trans ?_ (derived_mono (U := derived ⊤ (k - 1))
      (fun _ => map_mem_derived θ fun x _ => (word X x).2) 1)) _
    rw [derived_derived, Nat.sub_add_cancel hk]
  have h := exists_fox_eq_smul_iff_mem_derived (deckWord_surjective X) (deckWord_relator X) (θ := θ)
    congr($(word_relator X).1) hθ u
  rw [hker, le_bot_iff.1 ((derived_mono (Subgroup.map_comap_le _ _) 1).trans (derived_lastTerm hk).le)] at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton, Subtype.ext_iff]
  exact (exists_congr fun _ => eq_comm).trans h

theorem derivation_word (u : FreeProP p (Fin g ⊕ Fin g)) :
    derivation (word X u) = (relations X).mkQ (fox (deckWord X) u) := by
  rw [derivation, ← mul_inv_cancel_left u (surjInv _ _), fox_mul, map_add, map_smul,
    (mkQ_fox_eq_zero_iff hk (u⁻¹ * _)).2 (by simp [surjInv_eq]), smul_zero, add_zero]

theorem derivation_mul (x y : X.kernel) :
    derivation (x * y) = derivation x + Iwasawa.of p (toDeck X x) • derivation y := by
  obtain ⟨x, rfl⟩ := word_surjective X x
  obtain ⟨y, rfl⟩ := word_surjective X y
  simp only [← map_mul, derivation_word hk, fox_mul, map_add, map_smul, deckWord_apply]

theorem embedding_mk (v : lastTerm X) :
    embedding (Layer.mk _ v) = derivation (Subgroup.inclusion (lastTerm_le_kernel X) v) := by
  have h := surjInv_eq (Layer.mk_surjective _) (Layer.mk _ v)
  rw [Layer.mk_eq_mk_iff, derived_lastTerm hk, Subgroup.mem_bot, mul_inv_eq_one] at h
  exact congrArg derivation (Subtype.ext h)

theorem embedding_mul (v w : Layer (lastTerm X)) : embedding (v * w) = embedding v + embedding w := by
  obtain ⟨v, rfl⟩ := Layer.mk_surjective _ v
  obtain ⟨w, rfl⟩ := Layer.mk_surjective _ w
  rw [← map_mul, embedding_mk hk, embedding_mk hk, embedding_mk hk, map_mul, derivation_mul hk,
    toDeck_inclusion, map_one, one_smul]

theorem embedding_one : embedding (1 : Layer (lastTerm X)) = 0 := by
  simpa using embedding_mul hk (X := X) 1 1

theorem embedding_move (x : X.kernel) (v : Layer (lastTerm X)) :
    embedding (move (lastTerm X) (lastTerm X) x v) = Iwasawa.of p (toDeck X x) • embedding v := by
  obtain ⟨v, rfl⟩ := Layer.mk_surjective _ v
  have h := derivation_mul hk (x * Subgroup.inclusion (lastTerm_le_kernel X) v * x⁻¹) x
  rw [inv_mul_cancel_right, derivation_mul hk x, map_mul, map_mul (toDeck X), toDeck_inclusion, mul_one,
    map_inv, mul_inv_cancel, map_one, one_smul, add_comm, add_left_inj] at h
  rw [move_mk (.of_normal _ _), embedding_mk hk, embedding_mk hk, h]
  rfl

theorem embedding_injective : Injective (embedding (X := X)) := fun v w h => by
  obtain ⟨z, hz⟩ := Layer.mk_surjective _ (v / w)
  obtain ⟨u, hu⟩ := word_surjective X (Subgroup.inclusion (lastTerm_le_kernel X) z)
  rw [← div_mul_cancel v w, embedding_mul hk, add_eq_right, ← hz, embedding_mk hk, ← hu,
    derivation_word hk, mkQ_fox_eq_zero_iff hk, hu, map_eq_one_iff _ (Subgroup.inclusion_injective _)] at h
  rw [← div_eq_one, ← hz, h, map_one]

theorem exists_embedding_eq {ω : Differentials X} (h : boundary X ω = 0) : ∃ v, embedding v = ω := by
  obtain ⟨ω, rfl⟩ := (relations X).mkQ_surjective ω
  obtain ⟨u, hu, rfl⟩ := exists_fox_eq (deckWord_surjective X) (v := ω) h
  exact ⟨_, (embedding_mk hk ⟨_, (toDeck_eq_one_iff X _).1 hu⟩).trans (derivation_word hk u)⟩

theorem embedding_padicPow (v : Layer (lastTerm X)) (m : ℤ_[p]) :
    embedding (padicPow v m) = m • embedding v := by
  obtain ⟨v, rfl⟩ := Layer.mk_surjective _ v
  obtain ⟨u, hu⟩ := word_surjective X (Subgroup.inclusion (lastTerm_le_kernel X) v)
  have hm : Subgroup.inclusion (lastTerm_le_kernel X) (padicPow v m) = word X (padicPow u m) := by
    rw [map_padicPow (word X), hu]
    exact map_padicPow (Profinite.restrict (.id _) (lastTerm_le_kernel X)) v m
  rw [← map_padicPow, embedding_mk hk, embedding_mk hk, hm, ← hu, derivation_word hk, derivation_word hk,
    ← LinearMap.map_smul_of_tower]
  refine congrArg _ (Profinite.padic_ext (f := fun m => fox (deckWord X) (padicPow u m))
    (f' := (· • fox (deckWord X) u)) ((continuous_fox _).comp (continuous_padicPow_right u))
    (by fun_prop) (fun n => ?_) m)
  rw [padicPow_natCast, Nat.cast_smul_eq_nsmul]
  induction n with
  | zero => rw [pow_zero, fox_one, zero_smul]
  | succ n ih =>
    rw [pow_succ', fox_mul_of_eq_one _ (by rw [deckWord_apply, hu, toDeck_inclusion]), ih, succ_nsmul']

end MainClauses.AnabelianReciprocity.Tower.Action.CrowellSequence
