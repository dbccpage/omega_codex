import Gln.AnabelianGeometry.CoveringTowers.Action.Continuity
import Gln.AnabelianGeometry.CoveringTowers.Action.DeckScalar
import Gln.AnabelianGeometry.CoveringTowers.Profinite.Large
import Gln.AnabelianGeometry.CoveringTowers.Surface.Main

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Action

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G}

namespace Gerbe

variable {𝒢 : Gerbe X}

theorem IsMap.exists_transition {U U₀ : Cover X} {e φ j} (h : 𝒢.IsMap U U₀ e φ)
    (hj : move U.subgroup U₀.subgroup e = j) :
    ∃ f : (𝒢.complex U).Transition (𝒢.complex U₀) j, ⇑f.hom = φ :=
  hj ▸ 𝒢.transition h

theorem exists_lt_kernel (𝒢 : Gerbe X) (hk : 2 ≤ k) : ∃ U : Cover X, U.subgroup < X.kernel := by
  by_contra! H
  have hle : X.kernel ≤ lastTerm X :=
    (le_iInf fun U : Cover X => (U.le_kernel.eq_of_not_lt (H U)).ge).trans (iInf_cover X).le
  let K := 𝒢.complex (.top X)
  have i : Fin K.rank := ⟨0, by have := K.four_le; omega⟩
  obtain ⟨x, hx⟩ := Layer.mk_surjective _ (K.basis i)
  exact K.isBasis.ne_one i <| hx.symm.trans <| Layer.mk_eq_one_iff.2 <|
    derived_antitone (Cover.top X).isClosed (by omega : 1 ≤ k - 1) (hle x.2)

variable [∀ U : Cover X, IsFree p (Layer U.subgroup)] {S : 𝒢.Splitting}

theorem Splitting.HasExponent.isUnit {m : ℤ_[p]} (hS : S.HasExponent m) (h : Standing ρ X)
    (hk : 2 ≤ k) : IsUnit m := by
  by_contra hm
  obtain ⟨m', rfl⟩ := (PadicInt.norm_lt_one_iff_dvd m).1 (PadicInt.not_isUnit_iff.1 hm)
  obtain ⟨U, hU⟩ := 𝒢.exists_lt_kernel hk
  obtain ⟨U₀, hle, -, hp⟩ := Cover.exists_relIndex_eq_prime (U₀ := .top X) hU
  obtain ⟨ξ, hξ, c, hc⟩ := (layerStep h).2 U U₀ hle hp
  obtain ⟨f, hf⟩ := (S.isMap (.of_le hle)).exists_transition (move_one hle)
  obtain ⟨φ, hφ⟩ := (S.isMap (.of_normalizer hξ)).exists_transition (move_eq_act ⟨ξ.1, hξ⟩)
  refine not_deck_scalar c f φ (Iwasawa.isUnit_of (IsFree.powerMap m' (c.up (.inl 0)))) fun v => ?_
  rw [f.semilinear, Iwasawa.map_of, IsFree.map_powerMap, c.map_zero, hc, hf, hφ,
    S.map_comm hle (.of_normalizer hξ) (.of_mem ξ.2), hS, mul_comm, IsFree.powerMap_mul,
    IsFree.powerMap_natCast]

theorem Splitting.HasExponent.eventually_eq {m : ℤ_[p]} (hS : S.HasExponent m) (h : Standing ρ X)
    (hk : 2 ≤ k) {U : Cover X} {C : Subgroup X.group} (hC : (C : Set X.group) ∈ large p X.group)
    (r : C →* Module.End (Iwasawa p (Layer U.subgroup)) (𝒢.complex U).module)
    (hr : ∀ v, Continuous fun n => r n v) (hmap : ∀ n : C, 𝒢.IsMap U U n (r n)) :
    ∀ᶠ n in large p X.group, ∃ hn : n ∈ C, ∀ v, S.map U U n v = r ⟨n, hn⟩ v := by
  have hcar n := 𝒢.carries (hmap n)
  choose κ hκ hSκ using fun n => 𝒢.exists_smul (hmap n) (S.isMap (hcar n))
  have hmul n n' : κ (n * n') = κ n * κ n' := (hmap (n * n')).cancel fun v => by
    rw [← hSκ, Subgroup.coe_mul, ← S.map_map (hcar n) (hcar n'), hSκ n, hSκ n', (r n).map_smul,
      r.map_mul, mul_smul, Module.End.mul_apply]
  have hone : κ 1 = 1 := (isUnit_of_mass (hκ 1)).mul_left_cancel (by rw [← hmul, mul_one, mul_one])
  obtain ⟨v, hv⟩ := exists_ne (0 : (𝒢.complex U).module)
  have hcont : Continuous κ := Crowell.continuous_of_smul (hr v)
    (fun n => (map_ne_zero_iff _ ((Module.End.isUnit_iff _).1 ((Group.isUnit n).map r)).1).2 hv)
    (((hS.continuousOn h hk U v).comp_continuous continuous_subtype_val hcar).congr (hSκ · v))
  refine (Large.eventually_character_eq_one hC ⟨⟨⟨κ, hone⟩, hmul⟩, hcont⟩).mono
    fun n ⟨hn, (h₁ : κ _ = 1)⟩ => ⟨hn, fun v => ?_⟩
  rw [hSκ ⟨n, hn⟩, h₁, one_smul]

end Gerbe

section Adams

variable {T T₀ : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T₀] [TopologicalSpace T₀]
  [IsFree p T] [IsFree p T₀]

theorem exists_transition_powerEquiv {K : Crowell p T} {K₀ : Crowell p T₀} {j : T →ₜ* T₀}
    (f : K.Transition K₀ j) (m : ℤ_[p]ˣ) :
    ∃ f' : (K.map (IsFree.powerEquiv m)).Transition (K₀.map (IsFree.powerEquiv m)) j,
      ∀ v, f'.hom (K.mapEquiv _ v) = K₀.mapEquiv _ (f.hom v) := by
  refine ⟨((Crowell.Transition.ofSurjective (K₀.isSemilinear_mapEquiv (IsFree.powerEquiv m))
    (LinearEquiv.surjective _)).comp (f.comp (.ofSurjective
      (K.isSemilinear_mapEquiv (IsFree.powerEquiv m)).symm (LinearEquiv.surjective _)))).copy j
    fun x => ?_, fun v => ?_⟩
  · obtain ⟨y, rfl⟩ := (IsFree.powerEquiv m).surjective x
    change IsFree.powerEquiv m (j ((IsFree.powerEquiv m).symm (IsFree.powerEquiv m y))) = _
    rw [ContinuousMulEquiv.symm_apply_apply, IsFree.powerEquiv_apply, IsFree.powerEquiv_apply,
      IsFree.map_powerMap]
  · exact congrArg (fun w => K₀.mapEquiv _ (f.hom w))
      ((K.mapEquiv (IsFree.powerEquiv m)).symm_apply_apply v)

end Adams

variable [∀ U : Cover X, IsFree p (Layer U.subgroup)] {𝒢 : Gerbe X} {S : 𝒢.Splitting} {m : ℤ_[p]ˣ}

theorem Gerbe.Splitting.HasExponent.exists_action (hS : S.HasExponent m) (h : Standing ρ X) (hk : 2 ≤ k)
    (U : Cover X) : ∃ A : ((𝒢.complex U).map (IsFree.powerEquiv m⁻¹)).Action (Layer.act U.subgroup),
      ∀ e v, A.rep e ((𝒢.complex U).mapEquiv _ v) = (𝒢.complex U).mapEquiv _ (S.map U U e v) := by
  have hcar (e : U.normalizer) := Carries.of_normalizer e.2
  choose f hf using fun e => (S.isMap (hcar e)).exists_transition (move_eq_act e)
  choose f' hf' using fun e => exists_transition_powerEquiv (f e) m⁻¹
  simp only [hf] at hf'
  have hθ := ((𝒢.complex U).mapEquiv (IsFree.powerEquiv m⁻¹)).surjective
  refine ⟨⟨⟨⟨fun e => (f' e).hom, LinearMap.ext (hθ.forall.2 fun v => ?_)⟩,
    fun e e' => LinearMap.ext (hθ.forall.2 fun v => ?_)⟩, fun e => (f' e).semilinear,
    hθ.forall.2 fun v => ?_⟩, hf'⟩
  · have := hS U 1 v
    rw [map_one, map_one, map_one, one_smul] at this
    exact (hf' 1 v).trans (congrArg _ this)
  · dsimp only
    rw [Module.End.mul_apply, hf' e', hf' e, hf' (e * e'), S.map_map (hcar e) (hcar e')]
    rfl
  · exact (((𝒢.complex U).isSemilinear_mapEquiv _).continuous.comp
      ((hS.continuousOn h hk U v).comp_continuous continuous_subtype_val hcar)).congr
        fun e => (hf' e v).symm

theorem Gerbe.Splitting.HasExponent.exists_system (hS : S.HasExponent m) (h : Standing ρ X)
    (hk : 2 ≤ k) : ∃ S' : System X, ∀ U : Cover X,
      ∃ θ : (𝒢.complex U).module → (S'.complex U).module, Function.Bijective θ ∧
        Crowell.IsSemilinear (IsFree.powerMap (↑m⁻¹ : ℤ_[p])) θ ∧
        ∀ e v, (S'.action U).rep e (θ v) = θ (S.map U U e v) := by
  choose A hA using hS.exists_action h hk
  have hθ (U : Cover X) := ((𝒢.complex U).mapEquiv (IsFree.powerEquiv m⁻¹)).bijective
  have hlin (U : Cover X) : Crowell.IsSemilinear (IsFree.powerMap (↑m⁻¹ : ℤ_[p]))
      ((𝒢.complex U).mapEquiv (IsFree.powerEquiv m⁻¹)) :=
    (𝒢.complex U).isSemilinear_mapEquiv (IsFree.powerEquiv m⁻¹)
  refine ⟨⟨_, A, fun U x => (hθ U).2.forall.2 fun v => ?_, fun U U₀ hle => ?_⟩,
    fun U => ⟨_, hθ U, hlin U, hA U⟩⟩
  · rw [hA, hS U x, (hlin U).map_smul, Iwasawa.map_of, ← IsFree.powerMap_mul, Units.inv_mul,
      IsFree.powerMap_one]
  · obtain ⟨f, hf⟩ := (S.isMap (.of_le hle)).exists_transition (move_one hle)
    obtain ⟨f', hf'⟩ := exists_transition_powerEquiv f m⁻¹
    refine ⟨f', fun e he he₀ => (hθ U).2.forall.2 fun v => ?_⟩
    rw [hA U, hf', hf', hA U₀, hf, S.map_comm hle (.of_normalizer he) (.of_normalizer he₀)]

end MainClauses.AnabelianReciprocity.Tower.Action
