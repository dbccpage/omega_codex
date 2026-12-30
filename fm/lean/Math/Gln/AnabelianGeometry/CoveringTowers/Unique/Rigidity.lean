import Gln.AnabelianGeometry.CoveringTowers.Action.AbelianStep
import Gln.AnabelianGeometry.CoveringTowers.Action.UnitCohomology
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Realization

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Unique

open Tower.Action Crowell

theorem exists_compatible_sequence {Z : ℕ → Type*} [∀ i, TopologicalSpace (Z i)] [∀ i, CompactSpace (Z i)]
    [∀ i, T2Space (Z i)] [∀ i, Nonempty (Z i)] (F : ∀ i, Z (i + 1) → Z i) (hF : ∀ i, Continuous (F i)) :
    ∃ w : ∀ i, Z i, ∀ i, F i (w (i + 1)) = w i := by
  have finite : ∀ n (z : Z n), ∃ w : ∀ i, Z i, w n = z ∧ ∀ i < n, F i (w (i + 1)) = w i := fun n => by
    induction n with
    | zero => exact fun z => ⟨Function.update (Classical.arbitrary _) 0 z, by simp⟩
    | succ n ih =>
      intro z
      obtain ⟨w, hn, hw⟩ := ih (F n z)
      refine ⟨Function.update w (n + 1) z, by simp, fun i hi => ?_⟩
      obtain hi | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hw i hi]
      · simp [hn]
  obtain ⟨w, hw⟩ := CompactSpace.iInter_nonempty (t := fun i => {w : ∀ i, Z i | F i (w (i + 1)) = w i})
    (fun i => isClosed_eq ((hF i).comp (continuous_apply _)) (continuous_apply _)) fun s => by
      obtain ⟨n, hn⟩ := s.exists_nat_subset_range
      obtain ⟨w, -, hw⟩ := finite n (Classical.arbitrary _)
      exact ⟨w, Set.mem_iInter₂.2 fun i hi => hw i (Finset.mem_range.1 (hn hi))⟩
  exact ⟨w, Set.mem_iInter.1 hw⟩

variable {p g k : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g k G} (S S' : System X) (N : Cover X) [N.subgroup.Normal]

def act : Representation ℤ_[p] X.group (S.complex N).module :=
  (S.action N).rep.comp ((MonoidHom.id _).codRestrict _ N.mem_normalizer)

theorem isSemilinear_act (e : X.group) : IsSemilinear (move N.subgroup N.subgroup e) (act S N e) := by
  rw [move_eq_act ⟨e, N.mem_normalizer e⟩]
  exact (S.action N).isSemilinear _

theorem act_smul (e : X.group) (a : Iwasawa p (Layer N.subgroup)) (v : (S.complex N).module) :
    act S N e (a • v) = push p N.subgroup N.subgroup e a • act S N e v :=
  (isSemilinear_act S N e).map_smul a v

theorem act_act (e e' : X.group) (v : (S.complex N).module) :
    act S N e (act S N e' v) = act S N (e * e') v := by rw [map_mul]; rfl

theorem act_of_mem {x : X.group} (hx : x ∈ N.subgroup) (v : (S.complex N).module) :
    act S N x v = Iwasawa.of p (Layer.mk _ ⟨x, hx⟩) • v := S.inner N ⟨x, hx⟩ v

theorem continuous_act (v : (S.complex N).module) : Continuous fun e => act S N e v :=
  ((S.action N).continuous v).comp (continuous_id.subtype_mk _)

theorem act_ne_zero (e : X.group) {v : (S.complex N).module} (hv : v ≠ 0) : act S N e v ≠ 0 :=
  (map_ne_zero_iff _ ((act S N).apply_bijective e).1).2 hv

def IsGoodAt : Prop :=
  ∀ s ∈ large p X.group, (S.complex N).IsGood {f | ∃ n ∈ s, ∀ v, f v = act S N n v}

def Intertwines (θ : (S.complex N).module ≃ₗ[Iwasawa p (Layer N.subgroup)] (S'.complex N).module) : Prop :=
  ∀ᶠ n in large p X.group, ∀ v, θ (act S N n v) = act S' N n (θ v)

def DifferBy (θ : (S.complex N).module ≃ₗ[Iwasawa p (Layer N.subgroup)] (S'.complex N).module)
    (u : X.group → Iwasawa p (Layer N.subgroup)) : Prop :=
  ∀ e v, θ (act S N e v) = u e • act S' N e (θ v)

variable {S S' N} {τ : ∀ U : Subgroup X.group, X.group → Iwasawa p (Layer U)}
  {θ : (S.complex N).module ≃ₗ[Iwasawa p (Layer N.subgroup)] (S'.complex N).module}
  {u : X.group → Iwasawa p (Layer N.subgroup)}

theorem isGoodAt (R : Realization (τ N.subgroup)) (hS : S.HasTraces τ) : IsGoodAt S N := fun s hs => by
  obtain ⟨f, hf⟩ := R.exists_linearEquiv_of_hasTrace _ (hS N)
  refine (R.good _ (Filter.inter_mem hs (hf.and (hS N)))).of_linearEquiv f ?_
  rintro _ ⟨n, ⟨hs, hf, hn, y, hy, -⟩, rfl⟩
  exact ⟨y, ⟨n, hs, hy⟩, fun v => (hf n.2 hn v).trans (hy _).symm⟩

theorem exists_intertwines (R : Realization (τ N.subgroup)) (hS : S.HasTraces τ) (hS' : S'.HasTraces τ) :
    ∃ θ, Intertwines S S' N θ := by
  obtain ⟨f, hf⟩ := R.exists_linearEquiv_of_hasTrace _ (hS N)
  obtain ⟨f', hf'⟩ := R.exists_linearEquiv_of_hasTrace _ (hS' N)
  refine ⟨f.symm.trans f', ?_⟩
  filter_upwards [hf, hf', R.mem_large] with n hf hf' hn v
  obtain ⟨v, rfl⟩ := f.surjective v
  rw [show act S N n (f v) = _ from (hf hn (N.mem_normalizer n) v).symm]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact hf' hn _ v

theorem Intertwines.smul (hθ : Intertwines S S' N θ) (hS' : S'.HasTraces τ)
    (w : (Iwasawa p (Layer N.subgroup))ˣ) : Intertwines S S' N (θ.trans (.smulOfUnit w)) := by
  filter_upwards [hθ, hS' N] with n hθ ⟨hn, y, hy, _⟩ v
  replace hy : ∀ v, act S' N n v = y v := fun v => (hy v).symm
  change w.1 • θ _ = act S' N n (w.1 • θ v)
  rw [hθ, hy, hy, map_smul]

theorem Intertwines.exists_differBy (hθ : Intertwines S S' N θ) (good : IsGoodAt S N) :
    ∃ u, DifferBy S S' N θ u := by
  refine Classical.axiomOfChoice (r := fun e (a : Iwasawa p (Layer N.subgroup)) =>
    ∀ v, θ (act S N e v) = a • act S' N e (θ v)) fun e => ?_
  refine (good _ (hθ.and (Large.eventually_forall_conj hθ))).exists_eq_smul_of_isSemilinear
    (j := move N.subgroup N.subgroup e) (f := fun v => act S' N e (θ v))
    (move_eq_act ⟨e, N.mem_normalizer e⟩ ▸ Layer.act_bijective _)
    ((isSemilinear_act S' N e).comp (isSemilinear_linearMap θ.toLinearMap))
    (((act S' N).apply_bijective e).comp θ.bijective)
    ((isSemilinear_linearMap θ.toLinearMap).comp (isSemilinear_act S N e)) ?_
  rintro x ⟨n, ⟨hn, conj⟩, hx⟩
  refine ⟨act S' N (e * n * e⁻¹), fun v => ⟨?_, ?_⟩⟩
  · rw [hx, hn, act_act, act_act, inv_mul_cancel_right]
  · rw [hx, ← conj, act_act, act_act, inv_mul_cancel_right]

namespace DifferBy

variable (hu : DifferBy S S' N θ u)

include hu

theorem eq_of_ne_zero {e : X.group} {a : Iwasawa p (Layer N.subgroup)} {v : (S.complex N).module}
    (hv : v ≠ 0) (h : θ (act S N e v) = a • act S' N e (θ v)) : u e = a :=
  have := (S.complex N).isFree
  smul_left_injective _ (act_ne_zero S' N e (θ.map_ne_zero_iff.2 hv)) ((hu e v).symm.trans h)

theorem cocycle (e e' : X.group) : u (e * e') = u e * push p N.subgroup N.subgroup e (u e') := by
  obtain ⟨v, hv⟩ := exists_ne (0 : (S.complex N).module)
  exact hu.eq_of_ne_zero hv (by rw [← act_act, hu, hu, act_smul, act_act, mul_smul])

theorem eq_one {x : X.group} (hx : x ∈ N.subgroup) : u x = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : (S.complex N).module)
  exact hu.eq_of_ne_zero hv (by rw [act_of_mem _ _ hx, act_of_mem _ _ hx, map_smul, one_smul])

theorem continuous : Continuous u := by
  obtain ⟨v, hv⟩ := exists_ne (0 : (S.complex N).module)
  exact continuous_of_smul (continuous_act S' N (θ v))
    (fun e => act_ne_zero S' N e (θ.map_ne_zero_iff.2 hv))
    (((isSemilinear_linearMap θ.toLinearMap).continuous.comp (continuous_act S N v)).congr (hu · v))

theorem similarAt {b : Iwasawa p (Layer N.subgroup)} (hb : IsUnit b)
    (h : ∀ e, u e * b = Iwasawa.augmentation p _ (u e) • push p N.subgroup N.subgroup e b) :
    S.SimilarAt S' N := by
  refine ⟨θ.trans (.smulOfUnit hb.unit),
    { toFun e := Iwasawa.augmentation p _ (u e)
      map_one' := by simp [hu.eq_one]
      map_mul' e e' := by simp [hu.cocycle]
      continuous_toFun :=
        Iwasawa.continuous_augmentation.comp (hu.continuous.comp continuous_subtype_val) }, fun e v => ?_⟩
  change b • θ (act S N e v) = Iwasawa.augmentation p _ (u e) • act S' N e (b • θ v)
  rw [hu, smul_smul, mul_comm, h, act_smul, smul_assoc]

end DifferBy

theorem similarAt_frattini (h : Standing ρ X) (hk : 2 ≤ k) (R : ∀ U : Cover X, Realization (τ U.subgroup))
    (hS : S.HasTraces τ) (hS' : S'.HasTraces τ) (i : ℕ) : S.SimilarAt S' (.frattini X i) := by
  have le (i : ℕ) := Cover.frattini_antitone (X := X) (Nat.le_add_right i 1)
  have maps (S : System X) (i : ℕ) : ∃ f : (S.complex (.frattini X (i + 1))).Transition
      (S.complex (.frattini X i)) (Layer.inclusion (le i)),
        ∀ e v, f.hom (act S _ e v) = act S _ e (f.hom v) :=
    (S.transition _ _ (le i)).imp fun _ hf e => hf e _ _
  choose f hf using maps
  choose θ hθ using fun i => exists_intertwines (R (.frattini X i)) hS hS'
  have (i : ℕ) : ∃ c : Iwasawa p (Layer (Cover.frattini X i).subgroup), IsUnit c ∧
      ∀ v, (f S' i).hom (θ (i + 1) v) = c • θ i ((f S i).hom v) := by
    have rank := rank_eq_of_abelian h (.of_le (le i))
      (by rw [inv_one]; exact .of_le (Cover.derived_frattini_le i)) (S.complex _) (S'.complex _)
    rw [move_one (le i)] at rank
    simpa using exists_unit_smul_transition rank (isGoodAt (R _) hS' _ ((hθ i).and (hθ (i + 1))))
      ((f S i).congr (.refl _ _) (θ i)) ((f S' i).congr (θ (i + 1)) (.refl _ _))
      fun s ⟨n, ⟨h₀, h₁⟩, hs⟩ v => ⟨act S _ n v, by simp [hs, hf, h₀, h₁]⟩
  choose c unit hc using this
  obtain ⟨w, hw⟩ := exists_compatible_sequence
    (Z := fun i => (Iwasawa p (Layer (Cover.frattini X i).subgroup))ˣ)
    (fun i w => Units.map (Iwasawa.map p (Layer.inclusion (le i))).toMonoidHom w * (unit i).unit)
    fun i => (Continuous.units_map _ (Iwasawa.continuous_map _)).mul continuous_const
  have square (i : ℕ) (v) : (θ i).trans (.smulOfUnit (w i)) ((f S i).hom v) =
      (f S' i).hom ((θ (i + 1)).trans (.smulOfUnit (w (i + 1))) v) := by
    change (w i).1 • θ i _ = (f S' i).hom ((w (i + 1)).1 • θ (i + 1) v)
    rw [(f S' i).semilinear, hc, smul_smul, ← hw i]
    rfl
  choose u hu using fun i => ((hθ i).smul hS' (w i)).exists_differBy (isGoodAt (R _) hS)
  obtain ⟨b, hb, e⟩ := chain_oneCocycle h hk (.frattini X) (fun _ => inferInstance) le
    (·.exists_frattini_le) u
    (fun i e => (f S i).exists_ne_zero.elim fun v hv => .symm <| (hu i).eq_of_ne_zero hv <| by
      rw [← hf, square, hu, (f S' i).semilinear, hf, square])
    (fun i => (hu i).cocycle) (fun i _ hv => (hu i).eq_one (Cover.derived_le _ hv)) i
  exact (hu i).similarAt hb e

end MainClauses.AnabelianReciprocity.Tower.Unique
