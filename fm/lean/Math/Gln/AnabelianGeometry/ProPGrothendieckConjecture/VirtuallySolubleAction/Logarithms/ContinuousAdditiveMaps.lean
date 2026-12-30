import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical Pointwise
section
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
def isContinuousAdditiveMap₂ (x : V → ℂ_[p]) : Prop := Continuous x ∧ ∀ a b, x (a * b) = x a + x b
def finiteOrderCharactersTrivialOnZeros {W : Type} [Zero W] (x : V → W) : Subgroup (V →* ℂ_[p]ˣ) where
  carrier := {s | IsLocallyConstant s ∧ ∀ y, x y = 0 → s y = 1}
  mul_mem' a b := ⟨a.1.mul b.1, fun y h => by simp [a.2 y h, b.2 y h]⟩
  one_mem' := ⟨.const 1, fun _ _ => rfl⟩
  inv_mem' a := ⟨a.1.inv, fun y h => by simp [a.2 y h]⟩
variable [CompactSpace V] {x : V → ℂ_[p]}
theorem exists_finite_quotient_eq_one_iff_norm_lt (h : isContinuousAdditiveMap₂ x) {r : ℝ} (hr : 0 < r) : ∃ (G : Type) (_ : CommGroup G) (_ : Finite G) (f : V →* G), IsLocallyConstant f ∧ ∀ y, f y = 1 ↔ ‖x y‖ < r := by
  let N := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] hr
  let F : V →* Multiplicative (ℂ_[p] ⧸ N.toAddSubgroup) := MonoidHom.mk' (fun y => .ofAdd (x y)) fun a b => by rw [h.2]; rfl
  have := QuotientAddGroup.discreteTopology N.isOpen
  have c : IsLocallyConstant F := (IsLocallyConstant.iff_continuous (Y := ℂ_[p] ⧸ N.toAddSubgroup) _).2 (QuotientAddGroup.continuous_mk.comp h.1)
  refine ⟨F.range, inferInstance, c.range_finite, F.rangeRestrict, .desc _ Subtype.val c Subtype.val_injective, fun y => ?_⟩
  exact Subtype.ext_iff.trans ((QuotientAddGroup.eq_zero_iff (x y)).trans mem_ball_zero_iff)
theorem exists_finiteOrder_character_avoiding (h : isContinuousAdditiveMap₂ x) (F : Finset (V × ℂ_[p]ˣ)) : ∃ a ∈ finiteOrderCharactersTrivialOnZeros x, ∀ k ∈ F, x k.1 ≠ 0 → a k.1 ≠ k.2 := by
  by_contra! n
  have : ∀ k : V × ℂ_[p]ˣ, ∃ g : finiteOrderCharactersTrivialOnZeros x, ∀ a : finiteOrderCharactersTrivialOnZeros x, a.1 k.1 = k.2 → g.1 k.1 = k.2 := fun k => by
    by_cases o : ∃ g : finiteOrderCharactersTrivialOnZeros x, g.1 k.1 = k.2
    · exact o.imp fun _ e _ _ => e
    · exact ⟨1, fun a e => absurd ⟨a, e⟩ o⟩
  choose g hg using this
  obtain ⟨k, m, _⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := F.filter fun k => x k.1 ≠ 0) (g := g) (H := fun k => ((MonoidHom.eval k.1).comp (finiteOrderCharactersTrivialOnZeros x).subtype).ker) (Set.eq_univ_of_forall fun a => by
    obtain ⟨k, m, o, e⟩ := n a a.2
    refine Set.mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨m, o⟩, (mem_leftCoset_iff _).2 ?_⟩
    show ((g k).1 k.1)⁻¹ * a.1 k.1 = 1
    rw [hg k a e, e, inv_mul_cancel])
  have i := fun a => (((MonoidHom.eval k.1).comp (finiteOrderCharactersTrivialOnZeros (p := p) x).subtype).ker).pow_index_mem a
  have i0 := Subgroup.FiniteIndex.index_ne_zero (H := ((MonoidHom.eval k.1).comp (finiteOrderCharactersTrivialOnZeros (p := p) x).subtype).ker)
  generalize ((MonoidHom.eval k.1).comp (finiteOrderCharactersTrivialOnZeros (p := p) x).subtype).ker.index = d at i i0
  have e : x (k.1 ^ d) = d • x k.1 := (MonoidHom.mk' (G := Multiplicative ℂ_[p]) x h.2).map_pow k.1 d
  have r := norm_pos_iff.2 (e ▸ smul_ne_zero i0 (Finset.mem_filter.1 m).2 : x (k.1 ^ d) ≠ 0)
  obtain ⟨G, _, _, f, c, hf⟩ := exists_finite_quotient_eq_one_iff_norm_lt h r
  obtain ⟨φ, o⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ_[p] (mt (hf _).1 (lt_irrefl _))
  refine o ?_
  rw [map_pow, map_pow]
  exact i ⟨φ.comp f, c.comp φ, fun y z => by rw [MonoidHom.comp_apply, (hf y).2 (by rwa [z, norm_zero]), map_one]⟩
variable {J : Type} [Fintype J] {x : J → V → ℂ_[p]} (h : ∀ j, isContinuousAdditiveMap₂ (x j))
include h
theorem exists_prod_finiteOrderCharactersTrivialOnZeros {s : V →* ℂ_[p]ˣ} (m : s ∈ finiteOrderCharactersTrivialOnZeros fun y j => x j y) : ∃ a : J → V →* ℂ_[p]ˣ, (∀ j, a j ∈ finiteOrderCharactersTrivialOnZeros (x j)) ∧ s = ∏ j, a j := by
  obtain ⟨r, r0, hr⟩ := (m.1.isOpen_fiber 1).isClosed_compl.isCompact.exists_forall_le' (f := fun y => ‖fun j => x j y‖) (continuous_pi fun j => (h j).1).norm.continuousOn
    fun y o => norm_pos_iff.2 fun z => o (m.2 y z)
  choose G _ _ f c hf using fun j => exists_finite_quotient_eq_one_iff_norm_lt (h j) r0
  let F : V →* ∀ j, G j := MonoidHom.mk' (fun y j => f j y) fun a b => funext fun j => map_mul _ a b
  obtain ⟨φ, e⟩ := MonoidHom.domRestrict_surjective ℂ_[p] F.range (F.rangeRestrict.liftOfSurjective F.rangeRestrict_surjective ⟨s, fun y o => by
    by_contra n
    exact (hr y n).not_gt ((pi_norm_lt_iff r0).2 fun j => (hf j y).1 (congrFun (congrArg Subtype.val o) j))⟩)
  refine ⟨fun j => (φ.comp (MonoidHom.mulSingle G j)).comp (f j), fun j => ⟨(c j).comp (φ.comp (MonoidHom.mulSingle G j)), fun y z => ?_⟩, MonoidHom.ext fun y => ?_⟩
  · rw [MonoidHom.comp_apply, (hf j y).2 (by rwa [z, norm_zero]), map_one]
  · have : φ (F y) = s y := (DFunLike.congr_fun e (F.rangeRestrict y)).trans (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ y)
    rw [← this, ← Finset.univ_prod_mulSingle (F y), map_prod, MonoidHom.finsetProd_apply]
    rfl
omit [Fintype J] in
theorem le_of_eq_mul_prod_finiteOrderCharacters {D : (V →* ℂ_[p]ˣ) → Prop} (hD : ∀ j t, D t → ∀ a ∈ finiteOrderCharactersTrivialOnZeros (x j), D (t * a)) (S : Finset V) {i : (V →* ℂ_[p]ˣ) → ℤ}
    (hi : ∀ j t, D t → (∀ y ∈ S, t y ≠ 1) → ∀ a ∈ finiteOrderCharactersTrivialOnZeros (x j), i t ≤ i (t * a)) {a : J → V →* ℂ_[p]ˣ} (m : ∀ j, a j ∈ finiteOrderCharactersTrivialOnZeros (x j)) (u : Finset J) :
    ∀ t t', t' = t * ∏ j ∈ u, a j → D t → D t' → (∀ y ∈ S, t y ≠ 1) → (∀ y ∈ S, t' y ≠ 1) → i t ≤ i t' := by
  induction u using Finset.induction_on with
  | empty => intro t t' e _ _ _ _; simp [e]
  | insert j u o ih =>
    intro t t' e d d' g g'
    obtain ⟨b, mb, hb⟩ := exists_finiteOrder_character_avoiding (h j) (S.image (fun y => (y, (t y)⁻¹)) ∪ S.image fun y => (y, a j y * (t' y)⁻¹))
    have m' := div_mem mb (m j)
    have g2 : ∀ y ∈ S, (t' * (b / a j)) y ≠ 1 := fun y z n => by
      by_cases q : x j y = 0
      · exact g' y z (by rwa [MonoidHom.mul_apply, m'.2 y q, mul_one] at n)
      · exact hb _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ z)) q (div_eq_iff_eq_mul'.1 (eq_inv_of_mul_eq_one_right n))
    refine (hi j t d g b mb).trans ((ih _ _ ?_ (hD j t d b mb) (hD j t' d' _ m') (fun y z n => ?_) g2).trans ((hi j _ (hD j t' d' _ m') g2 _ (inv_mem m')).trans_eq (by rw [mul_inv_cancel_right])))
    · rw [e, Finset.prod_insert o, mul_assoc, mul_right_comm (a j), mul_div_cancel, mul_assoc]
    · by_cases q : x j y = 0
      · exact g y z (by rwa [MonoidHom.mul_apply, mb.2 y q, mul_one] at n)
      · exact hb _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ z)) q (eq_inv_of_mul_eq_one_right n)
end
theorem generalPointsJoinedByTranslations_holds : GeneralPointsJoinedByTranslations := by
  intro p _ Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 U i B Y ζ hζ o hB hY
  obtain ⟨_, z, _, u⟩ := IR.universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U o
  replace u := ub_of_uv h2 u
  have := u.1
  let H : Submodule ℂ_[p] (U → ℂ_[p]) :=
    { carrier := {x | isContinuousAdditiveMap₂ x}
      add_mem' := fun c d => ⟨c.1.add d.1, fun s t => by simp only [Pi.add_apply, c.2, d.2]; ring⟩
      zero_mem' := ⟨continuous_zero, by simp⟩
      smul_mem' := fun c _ d => ⟨d.1.const_smul c, fun s t => by simp only [Pi.smul_apply, d.2, smul_add]⟩ }
  have : FiniteDimensional ℂ_[p] H := FiniteDimensional.of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] z).comp H.subtype) ((injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (funext
    (mem_closed_subgroup_of_generators_mem₄ u (MonoidHom.mk' (G := Multiplicative ℂ_[p]) x.1 x.2.2).ker (show IsClosed {y | x.1 y = 0} from isClosed_eq x.2.1 continuous_const) (congrFun e))))
  have le : (fun (x : Q → ℂ_[p]) (y : U) => x y) '' Y ⊆ H := by
    rintro _ ⟨x, m, rfl⟩
    exact ⟨(hY x m).1.1.comp continuous_subtype_val, fun s t => (hY x m).1.2.2 _ s.2 _ t.2⟩
  obtain ⟨Z, z1, z2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (Submodule.span_le.2 le)))
  choose x x1 x2 using fun j : Z => z1 j.2
  choose S s1 s2 using fun j => (hY _ (x1 j)).2
  have bz : ∀ y : U, (∀ j, x j y = 0) → y ∈ B := fun y e => (hB y).2 fun w m =>
    (Submodule.span_le (p := (LinearMap.proj (R := ℂ_[p]) (φ := fun _ : U => ℂ_[p]) y).ker)).2 (fun j n => (congrFun (x2 ⟨j, n⟩) y).symm.trans (e _)) (z2.le (Submodule.subset_span ⟨w, m, rfl⟩))
  have hx : ∀ j, isContinuousAdditiveMap₂ fun y : U => x j y := fun j => le ⟨_, x1 j, rfl⟩
  have key : ∀ ψ ∈ FiniteOrderCharacters₂ p U, (∀ b ∈ B, ψ b = ζ b) → (∀ y ∈ Finset.univ.biUnion S, ψ y ≠ 1) → ∀ ψ' ∈ FiniteOrderCharacters₂ p U, (∀ b ∈ B, ψ' b = ζ b) → (∀ y ∈ Finset.univ.biUnion S, ψ' y ≠ 1) → i ψ ≤ i ψ' := fun ψ c e g ψ' c' e' g' => by
    have l : IsLocallyConstant ψ.toHomUnits := .desc _ Units.val c Units.val_injective
    have l' : IsLocallyConstant ψ'.toHomUnits := .desc _ Units.val c' Units.val_injective
    obtain ⟨a, a1, a2⟩ := exists_prod_finiteOrderCharactersTrivialOnZeros hx (s := ψ.toHomUnits⁻¹ * ψ'.toHomUnits) ⟨l.inv.mul l', fun y q => inv_mul_eq_one.2 (Units.ext ((e y (bz y (congrFun q))).trans (e' y (bz y (congrFun q))).symm))⟩
    exact le_of_eq_mul_prod_finiteOrderCharacters hx (D := fun t => IsLocallyConstant t ∧ ∀ b ∈ B, (t b).1 = ζ b) (fun j t d a m => ⟨d.1.mul m.1, fun b n => by rw [MonoidHom.mul_apply, m.2 b ((hB b).1 n _ (x1 j)), mul_one, d.2 b n]⟩)
      (Finset.univ.biUnion S) (i := fun t => i ((Units.coeHom _).comp t)) (fun j t d g a m => s2 j ((Units.coeHom _).comp t) (d.1.comp Units.val) d.2
        (fun y n q => g y (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, n⟩) (Units.ext q)) ((Units.coeHom _).comp a) (m.1.comp Units.val) fun y q => congrArg Units.val (m.2 y q))
      a1 Finset.univ _ _ (by rw [← a2, mul_inv_cancel_left]) ⟨l, e⟩ ⟨l', e'⟩ (fun y n q => g y n (congrArg Units.val q)) fun y n q => g' y n (congrArg Units.val q)
  have s0 : ∀ y ∈ Finset.univ.biUnion S, y ∉ B := fun y m => (Finset.mem_biUnion.1 m).elim fun j n => s1 j y n.2
  by_cases e : ∃ ψ ∈ FiniteOrderCharacters₂ p U, (∀ b ∈ B, ψ b = ζ b) ∧ ∀ y ∈ Finset.univ.biUnion S, ψ y ≠ 1
  · obtain ⟨ψ, c, e, g⟩ := e
    exact ⟨i ψ, _, s0, fun ψ' c' e' g' => le_antisymm (key ψ' c' e' g' ψ c e g) (key ψ c e g ψ' c' e' g')⟩
  · exact ⟨0, _, s0, fun ψ c e' g => absurd ⟨ψ, c, e', g⟩ e⟩
end ProPGrothendieck.VirtuallySolubleAction
