import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.AvatarAboveP
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Euler
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctionExistence

noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactors
open Z NumberField Classical Dist Flip Filter Topology WithZero
variable {p : ℕ} [Fact p.Prime] {B : Base p} {χ f : GQ → ℂ_[p]} {T : Set QPlace}
  {F : IntermediateField ℚ Qb} [NumberField F] (P : Set (Pl F)) (S S' : Finset (Pl F)) (a : Pl F →₀ ℤ)

def lft (v : Pl F) : QPlace := (place_surjective_of_field F v).choose

@[simp] theorem place_lift (v : Pl F) : pl F (lft v) = v := (place_surjective_of_field F v).choose_spec

def symb (x : Pl F → Fˣ) : grp F := (S.toList.map fun v => artinMapElement (lft v) (x v)).prod

theorem map_symb {A : Type} [CommMonoid A] (q : grp F →* A) (x) : q (symb S x) = ∏ v ∈ S, q (artinMapElement (lft v) (x v)) := by
  simp [symb, map_list_prod]

def back : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] F × F → ℂ_[p] where
  toFun f z := if Supp P S S' a z then
    f ↑((symb a.support fun v => (HeckeSeries₂.ord_surj v (a v)).choose) / symb S' fun v => un (sel P z v)) else 0
  map_add' _ _ := funext fun _ => ite_add_zero
  map_smul' _ _ := funext fun _ => by simp

theorem back_mem {s : Set ℂ_[p]} (z : 0 ∈ s) (h : ∀ g ∈ grp F, f g ∈ s) (x) : back P S S' a f x ∈ s :=
  ite_mem.2 ⟨fun _ => h _ (Subtype.prop _), fun _ => z⟩

theorem exists_isRay (h : IsFn (grp F) T f) {ε : ℝ} (pos : 0 < ε) :
    ∃ H : Subgroup (grp F), IsRay T H ∧ ∀ x ∈ H, ∀ g : grp F, dist (f ↑(g * x)) (f g) < ε := by
  let H : Subgroup (grp F) :=
    { carrier := {x | ∀ g : grp F, dist (f ↑(g * x)) (f g) < ε}
      one_mem' := by simp [pos]
      mul_mem' := fun {x y} a b g => by rw [← mul_assoc]; exact (dist_triangle_max ..).trans_lt (max_lt (b _) (a g))
      inv_mem' := fun {x} a g => by simpa [dist_comm] using a (g * x⁻¹) }
  have c : Continuous fun g : grp F => f g := h.cont.restrict
  refine ⟨H, ⟨H.isOpen_of_mem_nhds (g := 1) ?_, Subgroup.commutator_le.2 fun x _ y _ g => ?_, fun v n x m g => ?_⟩, fun _ => id⟩
  · exact (isCompact_univ.eventually_forall_of_forall_eventually (P := fun x g : grp F => dist (f ↑(g * x)) (f g) < ε) fun g _ =>
      (((c.comp (continuous_snd.mul continuous_fst)).dist (c.comp continuous_snd)).tendsto (1, g)).eventually_lt_const
        (by simpa)).mono fun _ k g => k g trivial
  · have := h.comm g g.2 x x.2 _ (y * x⁻¹ * y⁻¹).2
    have k := h.comm _ (g * x * y).2 _ x⁻¹.2 _ y⁻¹.2
    simp [mul_assoc] at k
    simpa [commutatorElement_def, mul_assoc, k]
  · simpa [h.unr v n g g.2 x x.2 m]

variable {P S S'} [IsTotallyComplex F]

theorem isCts_back (le : P ⊆ S) (hT : IsFinitePlaceSet (grp F) T) (h : IsFn (grp F) T f) {Cn Po Et : Set (Pl F)}
    (cn : ∀ v, v ∉ Cn ↔ v ∉ P ∧ (v ∈ S → v ∈ S')) (po : ∀ v, v ∈ Po ↔ v ∈ P ∧ v ∈ S') (et : ∀ v ∈ Et, v ∉ P ∧ v ∈ S') :
    IsCts Cn Po Et (back P S S' a f) := by
  refine ⟨?_, fun ε pos => ?_⟩
  · obtain ⟨M, M0, k⟩ := exists_mod (A := ℕ) S' a le 1 fun _ => ⟨1, by simp⟩
    refine ⟨M, M0, fun x y n => ?_⟩
    have s : Supp P S S' a (x, y) := (ite_ne_right_iff.1 n).1
    exact ⟨fun v n => by simpa using (k _ s).1 v ((cn v).1 n).1 ((cn v).1 n).2, fun v m => by simpa [sel, et v m] using s.2 v,
      fun v m => by simpa [sel, (po v).1 m] using s.2 v⟩
  obtain ⟨H, ray, small⟩ := exists_isRay h pos
  obtain ⟨A, _, _, q, r, -, rfl, m⟩ := ray.exists_ray hT
  obtain ⟨M, M0, k⟩ := exists_mod S' a le r.loc fun v => by
    obtain ⟨M, M0, h⟩ := r.smooth v
    exact ⟨v.valuation F M, by simpa using M0.ne', fun x a _ => h x (by simpa [Near] using a)⟩
  refine ⟨M, M0, fun x x' y y' hx hy => ?_⟩
  have near (v : Pl F) (s : v ∈ S → v ∈ S') : v.valuation F (sel P (x, y) v - sel P (x', y') v) ≤ v.valuation F M := by
    unfold sel; split_ifs with m; exacts [hy v ((po v).2 ⟨m, s (le m)⟩), hx v ((cn v).2 ⟨m, s⟩)]
  have key (g g') (e : q g = q g') : ‖f g - f g'‖ ≤ ε := by simpa [dist_eq_norm] using (small (g'⁻¹ * g) (by simp [e]) g').le
  simp only [back, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases s : Supp P S S' a (x', y')
  · obtain ⟨s', e⟩ := (k _ s).2 _ near
    rw [if_pos s, if_pos s']
    exact key _ _ (by simp only [map_div, map_symb, ← m _ _, place_lift, e])
  · rw [if_neg s, if_neg fun s' => s ((k _ s').2 _ fun v s => (Valuation.map_sub_swap ..).trans_le (near v s)).1]; simpa using pos.le

variable {η : AutomorphicRepresentationsGL.Hecke F} {κ : (F →+* ℂ) → ℤ}

theorem testFunction_product_formula (h : IsPadicAvatar₂ B.ι η χ) (al : LocalCoefficients.Alg η (-κ)) (unr : ∀ v ∉ S, η.Unr v) (ab : ∀ τ, placeOfEmbedding₃ B τ ∈ S) {X : Finset (Pl F)} (le : X ⊆ S)
    (ha : ∀ v ∈ S, a v = 0) {γ : Fˣ} (hγ : ∀ v ∈ S \ X, v.valuation F γ = 1) (x : Fˣ) (y : UnitsAt P)
    (hx : ∀ v ∈ X, v.valuation F (sel P (x.1, y.1.1) v) = 1) :
    B.ι (testElement η P S ((HeckeSeries₂.dv γ).filter (· ∉ S) + a) (x, y)) * ∏ v ∈ X, χ (art F (lft v) (γ * if v ∈ P then y.1 else x)) =
      back P S (S \ X) a χ (γ * x, γ * y.1) * ∏ τ : F →+* ℂ, B.ι (τ (if placeOfEmbedding₃ B τ ∈ P then y.1 else x).1) ^ κ τ := by
  obtain ⟨u, hu⟩ : ∃ u : Pl F → Fˣ, ∀ v, (if v ∈ P then y.1 else x) = u v := ⟨_, fun _ => rfl⟩
  have e (v) : sel P (x.1, y.1.1) v = u v ∧ sel P (γ.1 * x, γ.1 * y.1) v = ↑(γ * u v) := by simp only [sel, ← hu]; split_ifs <;> simp
  have s : Supp P S S ((HeckeSeries₂.dv γ).filter (· ∉ S) + a) (x, y.1) ↔ Supp P S (S \ X) a (γ * x, γ * y.1) := by
    refine and_congr (forall₂_congr fun v n => ?_) (forall_congr' fun v => ?_)
    · simp [n, HeckeSeries₂.val_eq v γ.ne_zero, inv_mul_le_iff₀, WithZero.exp_neg, -WithZero.inv_exp]
    by_cases m : v ∈ X
    · simp [m, hx v m]
    · simp +contextual [e, hγ v, m]
  simp only [testElement, back, LinearMap.coe_mk, AddHom.coe_mk, s, e, toUnit_val₃, hu]
  split_ifs; swap; simp
  have k (g g' : grp F) : χ ↑(g / g') = hom h.char g / hom h.char g' := map_div (hom (G := grp F) h.char) g g'
  have art (v x) : hom (G := grp F) h.char (artinMapElement v x) = _ := avatar_art_eq_rs_mul_algAt h al v x
  rw [k, map_symb, map_symb]
  simp only [art, avatar_art_eq_rs_mul_algAt h al, place_lift, ← map_zpow₀ B.ι, ← map_prod B.ι, ← map_div₀ B.ι, ← map_mul B.ι]
  refine congrArg _ ?_
  have alg (w : Pl F → F) : ∏ v ∈ S, algAt B κ v (w v) = ∏ τ : F →+* ℂ, τ (w (placeOfEmbedding₃ B τ)) ^ κ τ := by
    rw [← Finset.prod_fiberwise_of_maps_to (s := .univ) fun τ _ => ab τ]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun τ m => by rw [(Finset.mem_filter.1 m).2]
  have all := Finset.prod_sdiff (f := fun v => rs η v (γ * u v) * algAt B κ v ↑(γ * u v)) le
  conv_rhs at all => simp only [Finset.prod_mul_distrib, alg, Units.val_mul, map_mul, mul_zpow]
  have pr : (∏ τ : F →+* ℂ, τ γ ^ (-κ) τ) * ∏ τ : F →+* ℂ, τ γ ^ κ τ = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun τ _ => zpow_neg_mul_zpow_self _ (by simp)
  rw [prod_embeddings_eq_prod_localRestriction al unr] at pr
  rw [Finset.prod_congr (s₁ := a.support) rfl (g := fun v => (fr η v : ℂ) ^ a v) fun v m => ?_,
    Finsupp.prod_add_index' (by simp) fun v => zpow_add₀ (fr η v).ne_zero, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (by simp [Finset.prod_eq_zero_iff, localRestriction_apply]) (by simp [Finset.prod_eq_zero_iff, localRestriction_apply, algAt, zpow_ne_zero])]
  · rw [Finsupp.prod.eq_1 a]
    linear_combination (((HeckeSeries₂.dv γ).filter (· ∉ S)).prod fun v n => (fr η v : ℂ) ^ n) * (∏ v ∈ a.support, (fr η v : ℂ) ^ a v) * all +
      (∏ v ∈ a.support, (fr η v : ℂ) ^ a v) * (∏ v ∈ S, rs η v (u v)) * (∏ τ : F →+* ℂ, τ (u (placeOfEmbedding₃ B τ)) ^ κ τ) * pr
  have n : v ∉ S := fun k => Finsupp.mem_support_iff.1 m (ha v k)
  rw [algAt, Finset.filter_false_of_mem fun τ _ (e : _ = v) => n (e ▸ ab τ), Finset.prod_empty, mul_one, rs_eq_zpow_ord_of_unramified (unr v n)]
  exact congrArg _ (HeckeSeries₂.ord_surj v (a v)).choose_spec

end ArtinSoluble.C.Zeta.TateFactors
