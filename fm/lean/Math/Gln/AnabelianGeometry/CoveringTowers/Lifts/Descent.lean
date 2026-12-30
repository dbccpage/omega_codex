import Gln.AnabelianGeometry.CoveringTowers.Action.GenericFibre
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transition
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Basic
import Gln.AnabelianGeometry.CoveringTowers.Lifts.Coprime
import Gln.AnabelianGeometry.CoveringTowers.Surface.Layers

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

namespace Lifts

theorem exists_linearEquiv_transition {T T₀ : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T₀]
    [TopologicalSpace T₀] {K : Crowell p T} {K₀ K₀' : Crowell p T₀} {j : T →ₜ* T₀}
    (hrank : K.rank - 2 = j.toMonoidHom.range.index * (K₀.rank - 2)) (f : K.Transition K₀ j)
    (f' : K.Transition K₀' j) (stable : ∀ (t : T₀) v, ∃ w, f.hom w = Iwasawa.of p t • f.hom v ∧
      f'.hom w = Iwasawa.of p t • f'.hom v) :
    ∃ θ : K₀.module ≃ₗ[Iwasawa p T₀] K₀'.module, ∀ v, θ (f.hom v) = f'.hom v := by
  have := K₀.isFree
  have := IsFree.isTopologicalGroup p T₀
  have := IsFree.compactSpace p T₀
  have hj : j.toMonoidHom.range.index ≠ 0 :=
    left_ne_zero_of_mul (hrank.symm.trans_ne (by have := K.four_le; omega))
  have hker {v w} (e : f.hom v = f.hom w) : f'.hom v = f'.hom w := by
    have := Subgroup.fintypeOfIndexNeZero hj
    refine Action.eq_of_transition_eq ?_ f (ι := T₀ ⧸ j.toMonoidHom.range) (t := Quotient.out)
      (fun i i' y e => ?_) hrank (φ := (Iwasawa.map p j).toRingHom) (fun _ => Iff.rfl)
      ⟨f'.hom.toAddHom, f'.semilinear⟩ e
    · by_contra! triv
      obtain ⟨t, t', ht⟩ := exists_coprime_pair K₀ hj
      simpa [triv] using
        (ht _ _ (Polynomial.monic_X_sub_C 1) (Polynomial.monic_X_sub_C 1)).ne_zero_or_ne_zero
    · rw [← QuotientGroup.out_eq' i', ← e, mul_comm,
        QuotientGroup.mk_mul_of_mem _ (show j y ∈ j.toMonoidHom.range from ⟨y, rfl⟩),
        QuotientGroup.out_eq']
  have hsmul (s : Iwasawa p T₀) (v) : ∃ w, (f.hom w, f'.hom w) = (s • f.hom v, s • f'.hom v) := by
    induction s using Iwasawa.induction_on with
    | closed =>
      exact (isCompact_range (f.isSemilinear.continuous.prodMk f'.isSemilinear.continuous)).isClosed.preimage
        (by fun_prop : Continuous fun s : Iwasawa p T₀ => (s • f.hom v, s • f'.hom v))
    | of t => simpa only [Prod.mk.injEq] using stable t v
    | add a b ha hb =>
      obtain ⟨w, hw⟩ := ha
      obtain ⟨w', hw'⟩ := hb
      exact ⟨w + w', by simp only [map_add, add_smul, ← Prod.mk_add_mk, hw, hw']⟩
  simp only [Prod.mk.injEq] at hsmul
  have cross {s s' : Iwasawa p T₀} {v v' w} (e : f.hom v = s • w) (e' : f.hom v' = s' • w) :
      s • f'.hom v' = s' • f'.hom v := by
    obtain ⟨u, h₁, h₂⟩ := hsmul s v'
    obtain ⟨u', h₁', h₂'⟩ := hsmul s' v
    rw [← h₂, ← h₂']
    exact hker (by rw [h₁, h₁', e, e', smul_comm])
  obtain ⟨a, b, hab, ha, hb⟩ := exists_coprime_annihilators f hj
  have hex (w) : ∃ w', ∀ (s : Iwasawa p T₀) v, f.hom v = s • w → f'.hom v = s • w' := by
    obtain ⟨u, hu⟩ := ha w
    obtain ⟨u', hu'⟩ := hb w
    obtain ⟨w', e', e⟩ := ReflexiveModule.exists_eq_smul hab (cross hu hu')
    exact ⟨w', fun s v hv => eq_of_isRelPrime hab (by rw [cross hu hv, e, smul_comm])
      (by rw [cross hu' hv, e', smul_comm])⟩
  choose θ hθ using hex
  obtain ⟨c, hc, hv⟩ : ∃ c : Iwasawa p T₀, c ≠ 0 ∧ ∀ w, ∃ v, f.hom v = c • w :=
    hab.ne_zero_or_ne_zero.elim (⟨_, ·, ha⟩) (⟨_, ·, hb⟩)
  choose v hv using hv
  let l : K₀.module →ₗ[Iwasawa p T₀] K₀'.module :=
    { toFun := θ
      map_add' w w' := smul_right_injective _ hc <| by
        dsimp only
        rw [← hθ _ c (v w + v w') (by rw [map_add, hv, hv, smul_add]), map_add, hθ _ _ _ (hv w),
          hθ _ _ _ (hv w'), smul_add]
      map_smul' s w := smul_right_injective _ hc <| by
        dsimp only [RingHom.id_apply]
        rw [← hθ _ _ _ (hv (s • w)), ← mul_smul]
        exact hθ _ _ _ (by rw [hv, mul_smul]) }
  have hl (v) : l (f.hom v) = f'.hom v := ((hθ _ 1 v (one_smul _ _).symm).trans (one_smul _ _)).symm
  have := f'.finite
  have hle : LinearMap.range f'.hom ≤ LinearMap.range (l.restrictScalars ℤ_[p]) :=
    fun _ ⟨v, e⟩ => ⟨_, (hl v).trans e⟩
  let t : K₀.Transition K₀' (.id T₀) := ⟨l.restrictScalars ℤ_[p],
    (Crowell.isSemilinear_linearMap l).map_smul, .of_surjective _ (Submodule.factor_surjective hle)⟩
  exact ⟨.ofBijective l (t.bijective Function.bijective_id), hl⟩

theorem similarAt_of_abelian (h : Standing ρ X) {S S' : System X} {V U : Cover X}
    (hS : S.SimilarAt S' V) (hle : V.subgroup ≤ U.subgroup) (hab : derived U.subgroup 1 ≤ V.subgroup)
    (hnorm : U.normalizer ≤ V.normalizer) : S.SimilarAt S' U := by
  obtain ⟨i, ψ, hi⟩ := hS
  obtain ⟨f, hf⟩ := S.transition V U hle
  obtain ⟨f', hf'⟩ := S'.transition V U hle
  let ψ' : U.normalizer →ₜ* ℤ_[p] := ψ.comp ⟨Subgroup.inclusion hnorm, continuous_inclusion hnorm⟩
  have hψ (u : U.subgroup) : ψ' ⟨u, Subgroup.le_normalizer u.2⟩ = 1 := by
    have := Subgroup.normal_subgroupOf_of_le_normalizer (Subgroup.le_normalizer.trans hnorm)
    obtain ⟨n, hn⟩ := V.exists_relIndex_eq U
    have hu : u.1 ^ p ^ n ∈ V.subgroup := hn ▸ (V.subgroup.subgroupOf U.subgroup).pow_index_mem u
    obtain ⟨v, hv⟩ := exists_ne (0 : (S.complex V).module)
    have e := hi ⟨_, Subgroup.le_normalizer hu⟩ v
    rw [S.inner V ⟨_, hu⟩, S'.inner V ⟨_, hu⟩, map_smul] at e
    refine eq_one_of_pow_prime_pow h.odd (n := n) ((map_pow ψ' _ _).symm.trans ?_)
    exact smul_left_injective _ (smul_ne_zero ((Group.isUnit _).map (Iwasawa.of p)).ne_zero
      (i.map_ne_zero_iff.2 hv)) (e.symm.trans (one_smul ℤ_[p] _).symm)
  have hrank (W : Cover X) : (S.complex W).rank - 2 = (2 * g - 2) * W.subgroup.relIndex X.kernel := by
    obtain ⟨x, hx⟩ := W.exists_isBasis (one_le_two.trans h.genus) h.depth
    rw [(S.complex W).rank_eq_card hx, Fintype.card_fin, Nat.add_sub_cancel]
  have twist (e : U.normalizer) (v) : f'.hom (i ((S.action V).rep ⟨e, hnorm e.2⟩ v)) =
      ψ' e • (S'.action U).rep e (f'.hom (i v)) := by
    rw [hi, map_smul, hf' _ _ e.2]
    rfl
  obtain ⟨θ, hθ⟩ := exists_linearEquiv_transition
    (by rw [hrank, hrank, index_range_inclusion hle hab, mul_left_comm,
      Subgroup.relIndex_mul_relIndex _ _ _ hle U.le_kernel]) f (f'.congr i (.refl _ _))
    ((Layer.mk_surjective _).forall.2 fun u v =>
      ⟨(S.action V).rep ⟨u, hnorm (Subgroup.le_normalizer u.2)⟩ v,
        (hf _ _ _ v).trans (S.inner U u _), by
          simp only [Crowell.Transition.congr_hom, LinearEquiv.refl_apply]
          rw [twist ⟨u, Subgroup.le_normalizer u.2⟩, hψ, one_smul, S'.inner]⟩)
  simp only [Crowell.Transition.congr_hom, LinearEquiv.refl_apply] at hθ
  refine ⟨θ, ψ', fun e => congrFun (f.eq_of_comp_eq (j' := Layer.act _ e)
    (g := fun v => θ ((S.action U).rep e v)) (g' := fun v => ψ' e • (S'.action U).rep e (θ v))
    ⟨by simp, fun a v => ?_⟩ ⟨by simp, fun a v => ?_⟩
    ((Layer.act_bijective e).2.range_eq ▸ isOpen_univ) fun v => ?_)⟩
  · rw [(S.action U).semilinear, map_smul]
  · rw [map_smul, (S'.action U).semilinear, smul_comm]
  · rw [hθ, ← twist, ← hθ, hf _ _ e.2]

end Lifts

theorem System.SimilarAt.of_le (h : Standing ρ X) {S S' : System X} {N U : Cover X}
    [N.subgroup.Normal] (hS : S.SimilarAt S' N) (hle : N.subgroup ≤ U.subgroup) :
    S.SimilarAt S' U := by
  have := N.isClosed
  let π := Profinite.quotientMap N.subgroup
  have hπ (W : Subgroup X.group) : W.map π.toMonoidHom = ⊥ ↔ W ≤ N.subgroup :=
    (Subgroup.map_eq_bot_iff _).trans (by rw [show π.toMonoidHom.ker = _ from QuotientGroup.ker_mk' _])
  obtain ⟨n, hn⟩ : ∃ n, derived U.subgroup n ≤ N.subgroup :=
    ⟨k - 1, (derived_mono U.le_kernel _).trans N.derived_le⟩
  induction n generalizing U with
  | zero => rwa [Cover.ext (le_antisymm hn hle)]
  | succ n ih =>
    have hV := sup_le (derived_le U.isClosed 1) hle
    refine Lifts.similarAt_of_abelian h (V := N.ofLE _ le_sup_right (hV.trans U.le_kernel))
      (ih le_sup_right ?_) hV le_sup_left ((normalizer_le_normalizer_derived _ 1).trans
        Subgroup.normalizer_le_normalizer_sup_normal)
    change derived (derived U.subgroup 1 ⊔ N.subgroup) n ≤ _
    rwa [← hπ, map_derived, Subgroup.map_sup, (hπ _).2 le_rfl, sup_bot_eq, ← map_derived, hπ,
      derived_derived, add_comm]

end MainClauses.AnabelianReciprocity.Tower
