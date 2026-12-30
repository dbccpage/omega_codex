import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitDefs
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitBallTower

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Ball
open IntermediateField Multiplicative ProPGrothendieck ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP RotatesByRootOfOrder IsCircleWithCoordinate FixedClassesDetectConjugation InertialCentralizingMaps continuous_hom_eq_one_on_kn isOpenNormalOfPrimePowerIndex_subgroupOf isFixedClass_restrict_subgroup)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.B (exists_continuous_monoidHom_of_additiveOn additiveOn_of_continuous_monoidHom conj_action_pow_apply abv_sub_one_le_of_abv_pow_pow_sub_one_le)

variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK}
  {c : MulAut X.P} {Z : Circle X N Φ c} {A : IntermediateField ℚ_[p] (PadicAlgCl p)}

structure Rotation (l : Tower Z A) where
  g : X.P
  φ : RingAut l.T.KK
  action : MulAut l.Y.Q
  ω : PadicAlgCl p
  W : ℕ → T.L.ResidueDisc₂ l.T.KK
  τ_g : Z.τ g = 1
  isometry : ∀ a, Z.w (X.T.af g (Φ a)) = Z.w a
  smooth : F.IsSmoothWithCoordinate l.v l.D' (fx _ l.T.af ⊤) l.S
  ι_φ : ∀ a, l.ι (φ a) = X.T.af g (Φ (l.ι a))
  action_π : ∀ d d' : Z.I, d'.1 = g * c d * g⁻¹ → l.π d' = action (l.π d)
  root : IsPrimitiveRoot ω (Z.ν * Z.M)
  central : T.L.CircleFieldAndGroup l.T l.v l.Γ (W '' Set.Iio (Z.ν * Z.M))
  normalises : ∀ j : ℕ, L.ActsOnGroupBy l.T l.v l.Γ (φ ^ j) (action ^ j)
  disc : ∀ j, T.L.IsUnbranchedDiscParameter₂ l.T l.v l.D' (W j) (l.S - algebraMap _ _ (ω ^ j))
  image_disc : ∀ j, ⇑(φ ^ j) '' T.L.LocalDiscRegularFunctions l.T (W j) = T.L.LocalDiscRegularFunctions l.T (W 0)
  turns : ∀ j : ℕ, l.v ((φ ^ j) l.S - ω ^ j • l.S) < 1

theorem nonempty_rotation (l : Tower Z A) : Nonempty (Rotation l) := by
  obtain ⟨g, τ_g, isometry⟩ := Z.exists_isometry
  obtain ⟨smooth, φ, action, ω, W, ι_φ, action_π, root, central, h⟩ :=
    Z.specialise Top.r_b_b1 l.finite l.normal l.toLc l.S g l.ι_S isometry
  choose normalises disc image_disc turns using h
  exact ⟨g, φ, action, ω, W, τ_g, isometry, smooth, ι_φ, action_π, root, central, normalises, disc,
    image_disc, turns⟩

namespace Rotation
variable {l : Tower Z A} (r : Rotation l)

theorem ι_pow (j : ℕ) : ∃ x, ∀ a, l.ι ((r.φ ^ j) a) = X.T.af x ((Φ ^ j) (l.ι a)) := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨r.g * c x, fun a => ?_⟩
    simp only [pow_succ', map_mul, RingAut.mul_apply, r.ι_φ, hx, Z.deck_apply]

theorem φ_const {a a' : PadicAlgCl p} (h : Φ (algebraMap _ _ a) = algebraMap _ _ a') :
    r.φ (algebraMap _ _ a) = algebraMap _ _ a' :=
  l.injective (by rw [r.ι_φ, AlgHom.commutes, AlgHom.commutes, h, X.T.lin.1])

theorem abs_pow_ratio_sub_lt (j : ℕ) :
    l.v ((r.φ ^ j) (algebraMap _ _ (Z.c₀ / Z.b)) - algebraMap _ _ (Z.c₀ / Z.b)) < ‖Z.c₀ / Z.b‖ := by
  have ne := div_ne_zero (norm_pos_iff.1 Z.norm_c₀_pos) Z.b_ne_zero
  obtain ⟨b, ω, hb, hω, near⟩ := Z.ratio
  obtain rfl := IsPrimitiveRoot.one_right_iff.1 hω
  induction j with
  | zero => simpa using norm_pos_iff.2 ne
  | succ j ih =>
    rw [← sub_add_sub_cancel _ ((r.φ ^ j) (algebraMap _ _ (Z.c₀ / Z.b))), pow_succ,
      RingAut.mul_apply, ← map_sub]
    refine (l.nonarchimedean _ _).trans_lt (max_lt ?_ ih)
    rwa [(r.normalises j).2.2.1, r.φ_const hb, ← map_sub, l.abs_const,
      ← div_lt_one (norm_pos_iff.2 ne), ← norm_div, ← div_sub_one ne]

theorem form_spec (j : ℕ) : L.LeadingTermHasZeroOfOrder l.T l.v l.D' Z.ζ l.S Z.c₀ (r.ω ^ j) Z.M (Z.u + Z.C) Z.C
    (l.H.toSubgroup.comap (r.action ^ j).toMonoidHom) (l.descend Z.E ∘ ⇑(r.action ^ j)) := by
  have fixed {a} (h : r.φ a = a) : (r.φ ^ j) a = a :=
    pow_mem (show r.φ ∈ MulAction.stabilizer _ a from h) j
  have hω : (r.ω ^ j) ^ (Z.ν * Z.M) = 1 := by rw [pow_right_comm, r.root.pow_eq_one, one_pow]
  have hS : r.φ (Z.b • l.S) = Z.b • l.S :=
    l.injective (by rw [r.ι_φ, map_smul, l.ι_S, Z.tame.2.1.1 _ Z.smul_mem, Z.deck_smul])
  exact L.hy_comap_comp l.nonarchimedean l.abs_const Z.roots r.smooth l.derivation_S (r.normalises j)
    Z.b_ne_zero (fixed hS) (r.abs_pow_ratio_sub_lt j) (R.r2_n1 Z.order_ne_zero hω)
    (fixed (r.φ_const (Z.tame.2.2.1 _ (R.padicElementCondition_of_pow_eq_one Z.not_dvd_order hω)))) (r.turns j) l.form_spec

theorem invariant (j : ℕ) (d : l.Y.Q) : l.τ ((r.action ^ j) d) = l.τ d ∧
    ∀ k, d ∈ T.L.CyclicTowerLevel₂ l.τ k → l.descend (Z.e k) ((r.action ^ j) d) = l.descend (Z.e k) d := by
  induction j generalizing d with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨d, rfl⟩ := l.surjective d
    rw [pow_succ, MulAut.mul_apply, ← r.action_π d ⟨_, Z.conj_mem_inertia r.isometry d⟩ rfl]
    refine ⟨by simp [(ih _).1, l.τ_π, Z.τ_apply], fun k hd => ?_⟩
    replace hd := ((l.isImage_level k).mem_iff d).1 hd
    obtain ⟨hc, value, -⟩ := (Z.fixed_e k).2 _ hd
    have hg : r.g ∈ Z.level k := Z.mem_level r.τ_g
    have hconj : r.g * c d * r.g⁻¹ ∈ Z.level k := mul_mem (mul_mem hg hc) (inv_mem hg)
    rw [(ih _).2 k (((l.isImage_level k).mem_iff _).2 hconj), l.descend_e _ hconj, l.descend_e _ hd,
      ← value, ← add_left_inj (Z.e k r.g), ← Z.e_mul k _ hconj _ hg, inv_mul_cancel_right,
      Z.e_mul k _ hg _ hc, add_comm]

theorem exists_orbit : ∃ k, ∃ G ∈ l.global k,
    ∃ e : ↥(l.H.toSubgroup ⊓ T.L.CyclicTowerLevel₂ l.τ k) →* Multiplicative ℤ_[p], (∀ d, (e d).toAdd = G d) ∧
      ∃ f : Fin ((Z.cover k).toSubgroup.index * (2 * X.g - 2)) → ℕ,
        L.OneOrbitOfSimpleZeros l.T l.v l.D' Z.ζ e l.Γ (PadicAlgCl p)⟮l.S⟯ (L.MapConjugates l.Γ (r.φ ^ f ·)) fun x y =>
          ∃ G ∈ l.global k, T.L.LocalSubgroupMapCondition (l.H.toSubgroup ⊓ T.L.CyclicTowerLevel₂ l.τ k) G ∧ G x ≠ G y := by
  have form_τ : T.L.IsLocalLeadApproximation l.T l.v l.D' Z.ζ (l.τ.comp (⊤ : Subgroup _).subtype) (Z.ϱ 0 • 1) ‖Z.ϱ 0‖ := by
    obtain ⟨y, hy, near, -⟩ := l.kummer 1
    rw [← Algebra.algebraMap_eq_smul_one]
    exact L.leafData_of_abv_pow_sub_lt_norm l.nonarchimedean l.abs_const Z.roots r.smooth l.derivation_S l.abs_deck
      l.mem_inertia l.exists_τ.choose_spec.1 Z.radius_lt_one Z.lt_radius hy near
  have core := B.leadingTerms_cd' Top.r_l_d1 Top.main_lemma52 p l.Y l.T l.v l.D' l.S Z.ζ ⊤ l.nonarchimedean
    l.abs_const r.smooth l.derivation_S l.abs_deck l.mem_inertia Z.roots Z.ϱ l.τ (l.π Z.t) 1
    Z.radius_lt_one.le Z.le_radius_pow_sq
    (fun k => ⟨Z.radius_pow k, (l.kummer k).imp fun _ h => ⟨h.1, h.2.2⟩⟩) (one_mem _) l.v.map_one
    form_τ ((l.τ_π Z.t).trans Z.generator) l.S _ Z.n l.derivation_S.symm l.levels_spec
  obtain ⟨k, G, hG, e, he, orbit⟩ := core l.Γ (PadicAlgCl p)⟮l.S⟯ _ r.ω r.W Z.c₀ l.H (l.descend Z.E)
    r.φ r.action Z.M Z.u Z.C l.global r.root Z.not_dvd_order r.central
    (fun j => ⟨r.form_spec j,
      sub_mem (mem_adjoin_simple_self _ l.S) (IntermediateField.algebraMap_mem _ _),
      r.disc j, r.normalises j, r.image_disc j, r.invariant j⟩)
    l.global_mono (l.descend_mem_global (isFixedClass_restrict_subgroup Z.fixed inf_le_left (Z.cover_stable 0)))
    l.conj_mem_global l.global_detects
  refine ⟨k, G, hG, e, he, orbit _ (le_of_eq ?_)⟩
  have index : (Z.cover k).toSubgroup.index = Z.ν * (Z.cover k).toSubgroup.relIndex Z.I :=
    Z.index_eq k
  rw [(l.isImage_cover k).isOpen_and_index.2, index, Z.genus]
  ring

include r in
theorem exists_ball : ∃ k, B.IsBallOfFixedClasses X c (Z.cover k).toSubgroup fun ψ =>
    B.HasTailsUnderMaps X Φ ψ ((Z.cover k).toSubgroup.index * (2 * X.g - 2)) (InertialCentralizingMaps X N Z.kernel A) := by
  obtain ⟨k, G, hG, e, he, f, continuous, W, s, z, orbit⟩ := r.exists_orbit
  let O := l.H.toSubgroup ⊓ T.L.CyclicTowerLevel₂ l.τ k
  let classes : Set (O →* Multiplicative ℤ_[p]) :=
    {e | ∃ E, IsFixedClass c (Z.cover k) E ∧ ∀ (d : Z.I) (d' : O), d' = l.π d → (e d').toAdd = E d}
  have mem {G} (hG : G ∈ l.global k) {e : O →* Multiplicative ℤ_[p]}
      (he : ∀ d : O, (e d).toAdd = G d) : e ∈ classes := by
    obtain ⟨E, hE, value⟩ := hG
    exact ⟨E, hE, fun d d' h => by
      rw [he, h, value d (((l.isImage_cover k).mem_iff d).1 (h ▸ d'.2))]⟩
  have two_le : 2 ≤ (Z.cover k).toSubgroup.index * (2 * X.g - 2) := by
    obtain ⟨_, _, genus, -⟩ := X.sq.2 (Z.cover k) p hp.out
    rw [show 2 * X.g - 2 = (X.g - 1) * 2 by omega, ← mul_assoc]
    omega
  refine ⟨k, Z.specialise Top.r_b_b3 l.finite l.normal l.toLc l.S (Z.cover k) O classes _
    (r.φ ^ f ·) l.ι_S r.smooth (Z.kernel_le_cover k) two_le (l.isImage_cover k).eq_map
    (fun i => (r.ι_pow (f i)).imp fun _ h => ⟨_, h⟩) (fun _ => .rfl) e (mem hG he)
    ⟨continuous, W, s, z, fun i => ⟨(orbit i).1, fun j => ⟨((orbit i).2 j).1, fun hij => ?_⟩⟩⟩⟩
  obtain ⟨σ, hσ, κ, hκ, G', hG', additive, ne⟩ := ((orbit i).2 j).2 hij
  obtain ⟨e', -, he'⟩ := exists_continuous_monoidHom_of_additiveOn additive
  exact ⟨σ, hσ, κ, hκ, e', mem hG' he', fun h => ne (by rw [← he', ← he', h])⟩

end Rotation
end Ball

theorem ballOfCircle : BallOfCircle := by
  intro p _ X ζ N Φ c H roots tame _ M u genus data
  obtain ⟨Z⟩ := Ball.nonempty_circle roots tame genus data
  refine ⟨Z.H₀, Z.stable, fun A finite normal => ?_⟩
  obtain ⟨l⟩ := Ball.nonempty_tower Z finite normal
  obtain ⟨r⟩ := Ball.nonempty_rotation l
  obtain ⟨k, ball⟩ := r.exists_ball
  exact ⟨Z.cover k, Z.kernel_le_cover k, ball⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
