import Gln.AnabelianGeometry.CoveringTowers.Action.Defs
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Local
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Cover

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

section Carries

variable {E : Type} [Group E] {U U₀ U₁ : Subgroup E} {e e' : E}

theorem carries_one_iff : Carries 1 U U₀ ↔ U ≤ U₀ := by simp [Carries, SetLike.le_def]

theorem Carries.of_le (h : U ≤ U₀) : Carries 1 U U₀ := carries_one_iff.2 h

theorem Carries.of_normal (U : Subgroup E) [h : U.Normal] (e : E) : Carries e U U :=
  fun x hx => h.conj_mem x hx e

theorem Carries.of_normalizer (he : e ∈ Subgroup.normalizer (U : Set E)) : Carries e U U :=
  fun x => (he x).1

theorem Carries.of_mem (he : e ∈ U) : Carries e U U := .of_normalizer (Subgroup.le_normalizer he)

theorem Carries.mul (h' : Carries e' U₀ U₁) (h : Carries e U U₀) : Carries (e' * e) U U₁ :=
  fun x hx => by simpa [mul_assoc] using h' _ (h x hx)

end Carries

section Push

variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {U U₀ U₁ : Subgroup E} {e e' : E}

theorem move_eq (h : Carries e U U₀) : move U U₀ e = Layer.conjugate e h := by simp [move, h]

theorem move_mk (h : Carries e U U₀) (x : U) :
    move U U₀ e (Layer.mk U x) = Layer.mk U₀ ⟨e * x * e⁻¹, h x x.2⟩ := by
  rw [move_eq h]; rfl

theorem move_one (h : U ≤ U₀) : move U U₀ 1 = Layer.inclusion h :=
  Layer.hom_ext fun x => by simp [move_mk (.of_le h), Layer.inclusion_mk]

theorem move_eq_act (e : Subgroup.normalizer (U : Set E)) : move U U e = Layer.act U e :=
  move_eq (.of_normalizer e.2)

theorem move_of_mem (he : e ∈ U) : move U U e = .id _ :=
  (move_eq_act ⟨e, Subgroup.le_normalizer he⟩).trans (Layer.act_of_mem he)

theorem move_comp (h' : Carries e' U₀ U₁) (h : Carries e U U₀) :
    (move U₀ U₁ e').comp (move U U₀ e) = move U U₁ (e' * e) := by
  rw [move_eq h, move_eq h', move_eq (h'.mul h)]
  exact Layer.conjugate_comp e' e h' h

theorem move_move (h' : Carries e' U₀ U₁) (h : Carries e U U₀) (x : Layer U) :
    move U₀ U₁ e' (move U U₀ e x) = move U U₁ (e' * e) x :=
  DFunLike.congr_fun (move_comp h' h) x

theorem push_push (h' : Carries e' U₀ U₁) (h : Carries e U U₀) (a : Iwasawa p (Layer U)) :
    push p U₀ U₁ e' (push p U U₀ e a) = push p U U₁ (e' * e) a := by
  simp only [push, Iwasawa.map_map, move_comp h' h]

theorem push_push_one (h' : U₀ ≤ U₁) (h : U ≤ U₀) (a : Iwasawa p (Layer U)) :
    push p U₀ U₁ 1 (push p U U₀ 1 a) = push p U U₁ 1 a := by
  rw [push_push (.of_le h') (.of_le h), mul_one]

theorem push_comm [U.Normal] (h : Carries e U₀ U₁) (h₀ : U ≤ U₀) (h₁ : U ≤ U₁)
    (a : Iwasawa p (Layer U)) :
    push p U₀ U₁ e (push p U U₀ 1 a) = push p U U₁ 1 (push p U U e a) := by
  rw [push_push h (.of_le h₀), push_push (.of_le h₁) (.of_normal U e), mul_one, one_mul]

theorem push_one (h : U ≤ U₀) : push p U U₀ 1 = Iwasawa.map p (Layer.inclusion h) := by
  rw [push, move_one h]

theorem push_eq_act (e : Subgroup.normalizer (U : Set E)) :
    push p U U e = Iwasawa.map p (Layer.act U e) := by
  rw [push, move_eq_act]

theorem push_of_mem (he : e ∈ U) (a : Iwasawa p (Layer U)) : push p U U e a = a :=
  Iwasawa.map_eq_self (fun x => by rw [move_of_mem he]; rfl) a

@[simp]
theorem push_of (x : Layer U) : push p U U₀ e (Iwasawa.of p x) = Iwasawa.of p (move U U₀ e x) :=
  Iwasawa.map_of _ _

@[simp]
theorem augmentation_push (a : Iwasawa p (Layer U)) :
    Iwasawa.augmentation p _ (push p U U₀ e a) = Iwasawa.augmentation p _ a :=
  Iwasawa.augmentation_map _ _

@[fun_prop]
theorem continuous_push [CompactSpace U] : Continuous (push p U U₀ e) := Iwasawa.continuous_map _

theorem IsPower.map {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
    [TopologicalSpace T'] {m : ℤ_[p]} {x y : T} (h : IsPower m x y) (f : T →ₜ* T') :
    IsPower m (f x) (f y) :=
  fun φ => h (φ.comp f)

end Push

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} (X : Level p g k G)

instance instNonemptyCover : Nonempty (Cover X) := ⟨.top X⟩

theorem iInf_cover : ⨅ U : Cover X, U.subgroup = lastTerm X :=
  le_antisymm ((le_iInf fun n => iInf_le _ (Cover.frattini X n)).trans Cover.iInf_frattini.le)
    (le_iInf fun U => U.derived_le)

omit [Fact p.Prime] in
theorem directed_cover : Directed (· ≥ ·) fun U : Cover X => U.subgroup :=
  fun U U' => ⟨U.inf U', inf_le_left, inf_le_right⟩

theorem directed_frattini : Directed (· ≥ ·) fun n => (Cover.frattini X n).subgroup :=
  Antitone.directed_ge fun _ _ h => Cover.frattini_antitone h

theorem isClosed_lastTerm : IsClosed (lastTerm X : Set X.group) := by
  rw [← iInf_cover, Subgroup.coe_iInf]
  exact isClosed_iInter Cover.isClosed

omit [Fact p.Prime] in
theorem lastTerm_le_kernel : lastTerm X ≤ X.kernel := (Cover.top X).derived_le

instance instCompactSpaceSubtypeCarrierToTopTotallyDisconnectedSpaceToProfiniteGroupQuotientSurfaceGroupSubgroupDerivedTopMemLastTerm : CompactSpace (lastTerm X) := isCompact_iff_compactSpace.1 (isClosed_lastTerm X).isCompact

variable {X} in
theorem isUnit_of_mass {U : Cover X} {a : Iwasawa p (Layer U.subgroup)}
    (h : Iwasawa.augmentation p _ a = 1) : IsUnit a :=
  (Iwasawa.isUnit_iff_isUnit_augmentation a).2 (h ▸ isUnit_one)

end MainClauses.AnabelianReciprocity.Tower.Action
