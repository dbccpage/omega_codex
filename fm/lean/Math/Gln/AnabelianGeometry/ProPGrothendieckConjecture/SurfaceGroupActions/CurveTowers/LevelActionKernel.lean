import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
theorem le_of_character_bases (S : Q → Prop) {a b : ℕ} (x : Fin a → Q) (y : Fin b → Q)
    (hx : ∀ v, ∃! m : Q →* Multiplicative ℤ_[p], Continuous m ∧ (∀ u, S u → m u = 1) ∧ m ∘ x = v)
    (hy : ∀ v, ∃! m : Q →* Multiplicative ℤ_[p], Continuous m ∧ (∀ u, S u → m u = 1) ∧ m ∘ y = v) : a ≤ b := by
  choose m hm um using fun v : Fin a → ℤ_[p] => hx fun i => .ofAdd (v i)
  have e : ∀ v i, m v (x i) = .ofAdd (v i) := fun v => congrFun (hm v).2.2
  let f : (Fin a → ℤ_[p]) →ₗ[ℤ_[p]] Fin b → ℤ_[p] :=
    { toFun := fun v i => (m v (y i)).toAdd
      map_add' := fun v w => by
        rw [← um (v + w) (m v * m w) ⟨(hm v).1.mul (hm w).1, fun u s => by simp [(hm v).2.1 u s, (hm w).2.1 u s], funext fun i => by simp [e]⟩]
        rfl
      map_smul' := fun c v => by
        rw [← um (c • v) ((AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft c)).comp (m v))
          ⟨(continuous_ofAdd (X := ℤ_[p])).comp ((continuous_const_mul c).comp ((continuous_toAdd (X := ℤ_[p])).comp (hm v).1)), fun u s => by simp [(hm v).2.1 u s], funext fun i => by simp [e]⟩]
        rfl }
  have i : Function.Injective f := fun v w h => by
    have : m v = m w := (hy (m w ∘ y)).unique ⟨(hm v).1, (hm v).2.1, funext fun i => congrFun h i⟩ ⟨(hm w).1, (hm w).2.1, rfl⟩
    funext i
    have := (e v i).symm.trans (this ▸ e w i)
    exact Multiplicative.ofAdd.injective this
  simpa using LinearMap.finrank_le_finrank_of_injective i
variable {k : Type} [Field k]
omit [TopologicalSpace Q] in
theorem mem_fx_iff_forall_fixed₂ {L : Type} [Field L] [Algebra k L] {af : Q →* RingAut L} (h : ∀ d c, af d (algebraMap k L c) = algebraMap k L c) (V : Subgroup Q) (z : L) :
    z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z := by
  refine ⟨fun m d o => ?_, fun m => subset_adjoin _ _ m⟩
  induction m using adjoin_induction with
  | mem x m => exact m d o
  | algebraMap c => exact h d c
  | add _ _ _ _ u v => rw [map_add, u, v]
  | inv _ _ u => rw [map_inv₀, u]
  | mul _ _ _ _ u v => rw [map_mul, u, v]
variable [CharZero k] [IsAlgClosed k] [IsTopologicalGroup Q]
theorem conj_mem_level_ker {T : BranchedGaloisCover k Q} (l : ProPLevel p (⋃₀ PlaceStabilizers k T.af)) (d : Q) {u v : l.O.toSubgroup} (e : v.1 = d * u * d⁻¹) (h : u ∈ l.q.ker) : v ∈ l.q.ker := by
  let φ : l.O.toSubgroup →* l.O.toSubgroup := ((MulAut.conj d : Q →* Q).comp l.O.toSubgroup.subtype).codRestrict _ fun w => l.O.isNormal'.conj_mem _ w.2 d
  have c : Continuous φ := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  obtain rfl : v = φ u := Subtype.ext e
  rw [l.ker] at h ⊢
  refine klA φ c ?_ h
  rintro w ⟨_, ⟨O, rfl⟩, m⟩
  obtain ⟨O', m'⟩ := exists_place_stabilized_of_tower_lift T Function.surjective_id (tower_lift_conj T d) m
  exact ⟨_, ⟨O', rfl⟩, m'⟩
theorem exists_action_on_kernel_field {T : BranchedGaloisCover k Q} (l : ProPLevel p (⋃₀ PlaceStabilizers k T.af)) {T1 i} (h : Quo T l.O.toSubgroup l.q T1 i) :
    ∃ af : Q →* RingAut T1.KK, ∀ d z, i (af d z) = T.af d (i z) := by
  have s : ∀ d z, ∃ y, i y = T.af d (i z) := fun d z => (h.2 _).2 fun v o => by
    have := (h.2 _).1 ⟨z, rfl⟩ ⟨d⁻¹ * v * d⁻¹⁻¹, l.O.isNormal'.conj_mem _ v.2 _⟩ (conj_mem_level_ker l d⁻¹ rfl o)
    rw [← branchedGaloisCover_action_mul, show v.1 * d = d * (d⁻¹ * v * d⁻¹⁻¹) by group, branchedGaloisCover_action_mul]
    exact congrArg _ this
  choose f hf using s
  have j : Function.Injective i := i.toRingHom.injective
  have c : ∀ d e, d * e = 1 → ∀ z, f d (f e z) = z := fun d e o z => j (by rw [hf, hf, ← branchedGaloisCover_action_mul, o, map_one]; rfl)
  exact ⟨MonoidHom.mk' (fun d => ⟨⟨f d, f d⁻¹, c _ _ (inv_mul_cancel d), c _ _ (mul_inv_cancel d)⟩, fun x y => j (by simp [hf]), fun x y => j (by simp [hf])⟩)
    fun d e => RingEquiv.ext fun z => j (show i (f (d * e) z) = i (f d (f e z)) by rw [hf, hf, hf, branchedGaloisCover_action_mul]), hf⟩
omit [IsTopologicalGroup Q] in
theorem action_eq_one_iff_mem_level_ker {J : Set Q} {l : ProPLevel p J} (F : l.IsFaithfulLevel) {T : BranchedGaloisCover k l.Y.Q} {af} (h : l.ActsOnLevelTower T af) (d : Q) : af d = 1 ↔ ∃ u : l.O.toSubgroup, u.1 = d ∧ l.q u = 1 := by
  refine ⟨fun o => F d fun u v e => T.inj ?_, fun ⟨u, e, o⟩ => by rw [← e, h.2.2, o, map_one]⟩
  rw [← h.2.2, id, ← h.2.2, e]
  simp [o]
end
theorem gu_of_rk : GenusReadInGroup → TowerConstantsTransfer := fun R p _ k Q _ _ _ _ _ _ _ _ _ hp hk k₀ _ _ _ T₀ hk₀ le l => by
  obtain ⟨T1, i, h, auxiliaryFullCondition⟩ := le.2 l
  obtain ⟨bf, hb⟩ := exists_action_on_kernel_field l h
  have j : Function.Injective i := i.toRingHom.injective
  have ac : l.ActsOnLevelTower T1 bf := ⟨auxiliaryFullCondition, fun d c => j (by rw [hb, i.commutes, T₀.lin.1]), fun u => RingEquiv.ext fun z => j (by rw [hb, h.1])⟩
  have r : ∀ U, l.O.toSubgroup ≤ U → ∀ y ∈ fx k₀ T₀.af U, y ∈ Set.range i := fun U o y m => (h.2 y).2 fun v _ => (mem_fx_iff_forall_fixed₂ T₀.lin.1 U y).1 m v (o v.2)
  have F : l.IsFaithfulLevel := fun d n => by
    let τ : T₀.KK →ₐ[k₀] T₀.KK := ⟨(T₀.af d : T₀.KK →+* T₀.KK), T₀.lin.1 d⟩
    have e : i = τ.comp i := main_leaves.2.2.1 p k₀ l.Y.Q (tp l.Y.a) (tp l.Y.b) Q ⟨hp, fun N o _ => l.Y.pro ⟨N, o⟩, surfaceSystem_top_of_isProPSurfaceGroup l.Y.sf⟩ hk₀ T1 T₀ l.O.toSubgroup l.q i _ auxiliaryFullCondition
      l.O.isOpen' (by rw [MonoidHom.range_eq_top.2 l.sur]; exact isOpen_univ) fun v z => ⟨h.1 v z, by
        show T₀.af d (i _) = T₀.af v (T₀.af d (i z))
        rw [n ⟨d⁻¹ * v * d⁻¹⁻¹, l.O.isNormal'.conj_mem _ v.2 _⟩ v (by simp [mul_assoc]), id, h.1, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul]
        congr 2
        simp [mul_assoc]⟩
    have e' : ∀ z, T₀.af d (i z) = i z := fun z => (DFunLike.congr_fun e z).symm
    obtain ⟨u, m, w⟩ := ((ga_holds₂ k₀ Q T₀).2.1 _ l.O.isOpen').2.2 (T₀.af d) fun y m => by
      obtain ⟨z, rfl⟩ := r _ le_rfl y m
      exact e' z
    obtain rfl := T₀.inj w
    exact ⟨⟨d, m⟩, rfl, T1.inj (RingEquiv.ext fun z => j (by rw [h.1, map_one]; exact e' z))⟩
  have G : ∀ U n, l.O.toSubgroup ≤ U → IsFunctionFieldOfGenus k₀ (fx k₀ bf U) n → IsFunctionFieldOfGenus k₀ (fx k₀ T₀.af U) n := fun U n o g => by
    have : (fx k₀ bf U).map i = fx k₀ T₀.af U := by
      ext y
      refine ⟨fun ⟨z, m, e⟩ => (mem_fx_iff_forall_fixed₂ T₀.lin.1 U y).2 fun d w => ?_, fun m => ?_⟩
      · obtain rfl : i z = y := e
        rw [← hb, (mem_fx_iff_forall_fixed₂ ac.2.1 U z).1 m d w]
      · obtain ⟨z, rfl⟩ := r U o y m
        exact ⟨z, (mem_fx_iff_forall_fixed₂ ac.2.1 U z).2 fun d w => j (by rw [hb, (mem_fx_iff_forall_fixed₂ T₀.lin.1 U _).1 m d w]), rfl⟩
    rw [← this]
    exact genus_transport_of_ringEquiv Function.surjective_id ((fx k₀ bf U).equivMap i).toRingEquiv ((fx k₀ bf U).equivMap i).commutes g
  refine ⟨F, G _ _ le_rfl ?_, fun T af U n a o g => ?_⟩
  · have : fx k₀ bf l.O.toSubgroup = fx k₀ T1.af ⊤ := by
      ext z
      rw [mem_fx_iff_forall_fixed₂ ac.2.1, mem_fx_iff_forall_fixed₂ T1.lin.1]
      refine ⟨fun m d _ => ?_, fun m d w => by rw [show bf d = _ from ac.2.2 ⟨d, w⟩]; exact m _ trivial⟩
      obtain ⟨u, rfl⟩ := l.sur d
      rw [← ac.2.2]; exact m _ u.2
    rw [this]; exact auxiliaryFullCondition.1
  · obtain ⟨m, g1, x, hx⟩ := R p k Q hp hk _ l T af U a o
    obtain ⟨m', g2, y, hy⟩ := R p k₀ Q hp hk₀ _ l T1 bf U ac o
    simp only [action_eq_one_iff_mem_level_ker F a] at hx
    simp only [action_eq_one_iff_mem_level_ker F ac] at hy
    have := (le_of_character_bases _ x y hx hy).antisymm (le_of_character_bases _ y x hy hx)
    obtain rfl : m = m' := by omega
    rwa [genus_unique₂ (G U _ o g2) g]
end ProPGrothendieck.TowerLevels₃
