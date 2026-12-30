import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitBallCircle

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Ball
open IntermediateField Multiplicative ProPGrothendieck ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions.T1
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel IsFixedClass ClassHasFormWithBound IsTameInertialTrivialOnProP RotatesByRootOfOrder IsCircleWithCoordinate FixedClassesDetectConjugation InertialCentralizingMaps continuous_hom_eq_one_on_kn isOpenNormalOfPrimePowerIndex_subgroupOf isFixedClass_restrict_subgroup)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt mem_level_iff_pow_dvd isOpen_level_of_continuous)
open ProPGrothendieck.CurveTowers.T.B (exists_continuous_monoidHom_of_additiveOn additiveOn_of_continuous_monoidHom conj_action_pow_apply abv_sub_one_le_of_abv_pow_pow_sub_one_le)

variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {N : Subfield X.T.KK} {Φ : RingAut X.T.KK}
  {c : MulAut X.P}

structure Tower (Z : Circle X N Φ c) (A : IntermediateField ℚ_[p] (PadicAlgCl p))
    extends B.Lc X Z.w Z.D Z.kernel Z.I (InertialCentralizingMaps X N Z.kernel A) where
  finite : FiniteDimensional ℚ_[p] A
  normal : Normal ℚ_[p] A

variable {Z : Circle X N Φ c} {A : IntermediateField ℚ_[p] (PadicAlgCl p)}

variable (Z) in
theorem Circle.specialise {R} (h : B.ForallLocalTowerData R) (finite : FiniteDimensional ℚ_[p] A)
    (normal : Normal ℚ_[p] A) :
    R p X Z.ζ Φ c Z.w Z.D Z.S (Z.ν * Z.M) Z.kernel Z.I (InertialCentralizingMaps X N Z.kernel A) :=
  h p X Z.ζ N Φ c Z.H₀ Z.roots Z.tame Z.stable _ _ _ Z.b _ _ A Z.coordinate Z.inertia finite normal

variable (Z) in
theorem nonempty_tower (finite : FiniteDimensional ℚ_[p] A) (normal : Normal ℚ_[p] A) :
    Nonempty (Tower Z A) :=
  (Z.specialise Top.r_b_lt finite normal).1.map fun l => ⟨l, finite, normal⟩

namespace Tower
variable (l : Tower Z A)

theorem surjective : Function.Surjective l.π := l.ok.2.1

theorem injective : Function.Injective l.ι := l.ι.injective

theorem ι_deck (d : Z.I) (a : l.T.KK) : l.ι (l.T.af (l.π d) a) = X.T.af d (l.ι a) :=
  (l.ok.2.2.2.1 a).1 d

theorem abs_eq (a : l.T.KK) : l.v a = Z.w (l.ι a) := (l.ok.2.2.2.1 a).2.1

theorem nonarchimedean : IsNonarchimedean l.v := fun a b => by
  simpa only [l.abs_eq, map_add] using Z.nonarchimedean _ _

theorem abs_const (a : PadicAlgCl p) : l.v (algebraMap _ _ a) = ‖a‖ := by
  rw [l.abs_eq, AlgHom.commutes, Z.abs_const]

theorem abs_deck : ∀ d a, l.v (l.T.af d a) = l.v a :=
  l.surjective.forall.2 fun d a => by rw [l.abs_eq, l.abs_eq, l.ι_deck, Z.abs_deck d.2]

theorem mem_inertia : ∀ d, d ∈ T.L.LocalGroupSubset l.T l.v :=
  ((Z.specialise Top.r_b_lt l.finite l.normal).2 l.toLc).1

theorem exists_S : ∃ S ∈ fx (PadicAlgCl p) l.T.af ⊤, l.ι S = Z.S := by
  refine ((Z.specialise Top.r_b_lt l.finite l.normal).2 l.toLc).2.1.ge ?_
  exact inv_smul_smul₀ Z.b_ne_zero Z.S ▸
    IntermediateField.smul_mem _ ((tower_mem_fixedField_iff _ _ _).2 fun d _ => Z.deck_smul d)

def S : l.T.KK := l.exists_S.choose

theorem ι_S : l.ι l.S = Z.S := l.exists_S.choose_spec.2

theorem derivation_S : l.D' l.S = 1 :=
  l.injective (by rw [(l.ok.2.2.2.1 _).2.2, l.ι_S, Z.coordinate.2.1, map_one])

structure IsImage (J : OpenSubgroup X.P) (O : Subgroup l.Y.Q) : Prop where
  kernel_le : Z.kernel ≤ J
  mem_iff : ∀ d, l.π d ∈ O ↔ d.1 ∈ J

theorem isImage_map {J : OpenSubgroup X.P} (h : Z.kernel ≤ J) :
    l.IsImage J ((J.toSubgroup.subgroupOf Z.I).map l.π) := by
  suffices hker : l.π.ker ≤ J.toSubgroup.subgroupOf Z.I from
    ⟨h, fun d => SetLike.ext_iff.1 (Subgroup.comap_map_eq_self hker) d⟩
  intro d hd
  obtain ⟨x, hx, e⟩ := exists_mem_closed_subgroup_eq_of_fixes X.T.lin.2 J.toSubgroup J.isClosed (X.T.af d) fun z hz => by
    obtain ⟨a, rfl⟩ : ∃ a, l.ι a = z := l.ok.2.2.1.ge ((tower_mem_fixedField_iff _ _ _).2 fun d hd => hz d (h hd))
    rw [← l.ι_deck, hd, map_one, RingAut.one_apply]
  exact show d.1 ∈ J.toSubgroup from X.T.inj e ▸ hx

def descend (E : X.P → ℤ_[p]) (d : l.Y.Q) : ℤ_[p] := E (Function.surjInv l.surjective d).1

namespace IsImage
variable {l} {J : OpenSubgroup X.P} {O : Subgroup l.Y.Q} (h : l.IsImage J O) {E : X.P → ℤ_[p]}
include h

theorem eq_map : O = (J.toSubgroup.subgroupOf Z.I).map l.π :=
  SetLike.ext <| l.surjective.forall.2 fun d =>
    (h.mem_iff d).trans ((l.isImage_map h.kernel_le).mem_iff d).symm

theorem isOpen_and_index : IsOpen (O : Set l.Y.Q) ∧ O.index = J.toSubgroup.relIndex Z.I :=
  (((Z.specialise Top.r_b_lt l.finite l.normal).2 l.toLc).2.2 J 1 O h.kernel_le continuous_const
    h.eq_map).imp_right And.left

theorem descend_spec (hE : IsFixedClass c J E) :
    T.L.LocalSubgroupMapCondition O (l.descend E) ∧ (∀ d : Z.I, d.1 ∈ J → l.descend E (l.π d) = E d) ∧
      ∀ ξ ρ, ClassHasFormWithBound X Z.w Z.D Z.ζ J E ξ ρ →
        ∃ ξ', Z.w (l.ι ξ' - ξ) < ρ ∧ T.L.IsFormNearOnSubgroup₂ l.T l.v l.D' Z.ζ O (l.descend E) ξ' ρ := by
  obtain ⟨f, hf, hfE⟩ := exists_continuous_monoidHom_of_additiveOn ⟨hE.1, fun a ha => (hE.2 a ha).2.2⟩
  obtain ⟨-, -, -, f', hf', value, -, form⟩ :=
    ((Z.specialise Top.r_b_lt l.finite l.normal).2 l.toLc).2.2 J f O h.kernel_le hf h.eq_map
  have hdescend (d : O) : (f' d).toAdd = l.descend E d := by
    have hd := (Function.surjInv_eq l.surjective d).symm
    rw [value _ d ⟨_, (h.mem_iff _).1 (hd ▸ d.2)⟩ hd rfl, hfE, descend]
  refine ⟨additiveOn_of_continuous_monoidHom hf' hdescend, fun d hd => ?_, ?_⟩
  · rw [← hdescend ⟨_, (h.mem_iff d).2 hd⟩, value d _ ⟨_, hd⟩ rfl rfl, hfE]
  rintro ξ ρ ⟨f₁, hf₁, hξ⟩
  obtain rfl : f₁ = f := MonoidHom.ext fun d => toAdd.injective ((hf₁ d).trans (hfE d).symm)
  exact (form ξ ρ hξ).imp fun _ hξ' => ⟨hξ'.1, f', hdescend, hξ'.2⟩

theorem descend_apply (hE : IsFixedClass c J E) (d : Z.I) (hd : d.1 ∈ J) : l.descend E (l.π d) = E d :=
  (h.descend_spec hE).2.1 d hd

theorem descend_form (hE : IsFixedClass c J E) {ξ : l.T.KK} {ρ : ℝ} (hξ : ClassHasFormWithBound X Z.w Z.D Z.ζ J E (l.ι ξ) ρ) :
    T.L.IsFormNearOnSubgroup₂ l.T l.v l.D' Z.ζ O (l.descend E) ξ ρ := by
  obtain ⟨ξ', near, f, hfE, hf, form⟩ := (h.descend_spec hE).2.2 _ _ hξ
  refine ⟨f, hfE, hf, form.mono fun m hm y hy => ?_⟩
  rw [← sub_add_sub_cancel _ ξ']
  exact (l.nonarchimedean _ _).trans_lt (max_lt (hm y hy) (by rwa [l.abs_eq, map_sub]))

end IsImage

theorem exists_τ : ∃ τ : l.Y.Q →* Multiplicative ℤ_[p],
    Continuous (τ.comp (⊤ : Subgroup _).subtype) ∧ (∀ d : Z.I, τ (l.π d) = Z.τ d) ∧
      ∀ k, ∃ y, T.L.Km l.T Z.ζ (τ.comp (⊤ : Subgroup _).subtype) k y ∧
        l.v (y ^ p ^ k - 1 - Z.ϱ 0 • l.S) < ‖Z.ϱ 0‖ ∧ l.v (y - 1) ≤ ‖Z.ϱ k‖ := by
  have top : l.IsImage ⊤ ⊤ := ⟨le_top, fun _ => iff_of_true trivial trivial⟩
  obtain ⟨-, -, -, f, hf, value, root, -⟩ :=
    ((Z.specialise Top.r_b_lt l.finite l.normal).2 l.toLc).2.2 ⊤ (Z.τ.comp (Subgroup.subtype _)) ⊤
      le_top (Z.continuous.comp continuous_subtype_val) top.eq_map
  obtain ⟨τ, rfl⟩ : ∃ τ : l.Y.Q →* _, f = τ.comp (⊤ : Subgroup _).subtype :=
    ⟨f.comp Subgroup.topEquiv.symm.toMonoidHom, MonoidHom.ext fun _ => rfl⟩
  refine ⟨τ, hf, fun d => value d ⟨_, trivial⟩ ⟨_, trivial⟩ rfl rfl, fun k => ?_⟩
  obtain ⟨y, hy, near⟩ := Z.kummer k
  obtain ⟨y, rfl, hy'⟩ := root k y hy
  refine ⟨y, hy', ?_⟩
  simp only [l.abs_eq, map_sub l.ι, map_pow l.ι, map_one l.ι, map_smul l.ι, l.ι_S]
  exact ⟨near, Z.abs_root_sub_one_le near⟩

def τ : l.Y.Q →* Multiplicative ℤ_[p] := l.exists_τ.choose

theorem τ_π (d : Z.I) : l.τ (l.π d) = Z.τ d := l.exists_τ.choose_spec.2.1 d

theorem kummer (k : ℕ) : ∃ y, T.L.Km l.T Z.ζ (l.τ.comp (⊤ : Subgroup _).subtype) k y ∧
    l.v (y ^ p ^ k - 1 - Z.ϱ 0 • l.S) < ‖Z.ϱ 0‖ ∧ l.v (y - 1) ≤ ‖Z.ϱ k‖ :=
  l.exists_τ.choose_spec.2.2 k

def H : OpenSubgroup l.Y.Q := ⟨_, (l.isImage_map Z.kernel_le).isOpen_and_index.1⟩

theorem isImage_H : l.IsImage Z.H l.H := l.isImage_map Z.kernel_le

theorem isImage_level (k : ℕ) : l.IsImage (Z.level k) (T.L.CyclicTowerLevel₂ l.τ k) :=
  ⟨Z.kernel_le_level k, fun d => by rw [T.L.CyclicTowerLevel₂, Subgroup.mem_comap, l.τ_π]; rfl⟩

theorem isImage_cover (k : ℕ) : l.IsImage (Z.cover k) (l.H.toSubgroup ⊓ T.L.CyclicTowerLevel₂ l.τ k) :=
  ⟨Z.kernel_le_cover k, fun d => and_congr (l.isImage_H.mem_iff d) ((l.isImage_level k).mem_iff d)⟩

theorem descend_e {k : ℕ} (d : Z.I) (hd : d.1 ∈ Z.level k) : l.descend (Z.e k) (l.π d) = Z.e k d :=
  (l.isImage_level k).descend_apply (Z.fixed_e k) d hd

theorem conj_descend_e {k : ℕ} (a : ℕ) (d : Z.I) (hd : d.1 ∈ Z.level k) :
    (T.L.cj (l.π Z.t) ^ a) (l.descend (Z.e k)) (l.π d) = Z.e k ((Z.t.1 ^ a)⁻¹ * d * Z.t.1 ^ a) := by
  rw [conj_action_pow_apply, ← map_pow, ← map_inv, ← map_mul, ← map_mul]
  exact l.descend_e _ (Z.conj_mem_level hd _)

theorem levels_spec : L.CircleCoordinateLeadingForm l.T l.v Z.ζ Z.ϱ l.τ (l.π Z.t) l.S (fun k => l.descend (Z.e k)) Z.n
    (ProPGrothendieck.CurveTowers.X.L.Q0 l.T l.v l.D' Z.ζ Z.ϱ l.τ l.S (fun k => l.descend (Z.e k)) Z.n) := by
  refine ⟨Z.radius_lt_one, l.exists_S.choose_spec.1, by rw [l.abs_eq, l.ι_S, Z.abs_S],
    fun k => (l.kummer k).imp fun _ h => ⟨h.1, h.2.1⟩,
    fun k => ⟨((l.isImage_level k).descend_spec (Z.fixed_e k)).1, ?_⟩,
    ⟨Nat.pos_of_ne_zero fun h => Z.not_dvd (h ▸ dvd_zero _), Z.not_dvd, Z.lt_radius_pow⟩,
    Z.c₁, Z.norm_c₁, ?_⟩
  · refine l.surjective.forall.2 fun d hd => ?_
    replace hd := ((l.isImage_level _).mem_iff d).1 hd
    simpa only [l.descend_e d (Z.level_antitone k.le_succ hd), l.conj_descend_e _ d hd]
      using Z.e_eq_sum k d hd
  have top : Z.level 0 = ⊤ := top_unique fun _ _ => mem_level_iff_pow_dvd.2 (by simp)
  refine (l.isImage_level 0).descend_form (Z.fixed_e 0) ?_
  rw [top, l.derivation_S, mul_one, map_smul, map_pow, l.ι_S]
  exact Z.form_e

theorem form_spec : L.LeadingTermHasZeroOfOrder l.T l.v l.D' Z.ζ l.S Z.c₀ 1 Z.M (Z.u + Z.C) Z.C l.H (l.descend Z.E) := by
  obtain ⟨ξ, near, form⟩ := (l.isImage_H.descend_spec Z.fixed).2.2 _ _ Z.form_E
  have hc := norm_pos_iff.1 Z.norm_c₀_pos
  refine ⟨fun h => Z.not_dvd_order (h.mul_left _), Z.norm_c₀_le, Z.le_norm_c₀, Z.c₀⁻¹ • ξ, ?_, ?_⟩
  · rwa [smul_inv_smul₀ hc, l.derivation_S, mul_one]
  simp only [inv_one, one_smul, l.abs_eq, map_sub l.ι, map_pow l.ι, map_one l.ι, map_smul l.ι, l.ι_S]
  refine Z.lead_of_near ?_
  rwa [← inv_smul_smul₀ hc Z.ξ, ← smul_sub, Algebra.smul_def, map_mul, Z.abs_const, norm_inv,
    inv_mul_lt_iff₀ Z.norm_c₀_pos, mul_one]

def global (k : ℕ) : AddSubgroup (l.Y.Q → ℤ_[p]) :=
  .ofSub {F | ∃ E, IsFixedClass c (Z.cover k) E ∧ ∀ d : Z.I, d.1 ∈ Z.cover k → F (l.π d) = E d}
    ⟨0, 0, ⟨continuousOn_const, fun d hd => ⟨Z.cover_stable k d hd, by simp⟩⟩, fun _ _ => rfl⟩ <| by
    rintro F ⟨E, hE, hF⟩ F' ⟨E', hE', hF'⟩
    refine ⟨E - E', ⟨hE.1.sub hE'.1, fun d hd => ⟨Z.cover_stable k d hd, ?_, fun x hx => ?_⟩⟩,
      fun d hd => ?_⟩
    · simp only [Pi.sub_apply, (hE.2 d hd).2.1, (hE'.2 d hd).2.1]
    · simp only [Pi.sub_apply, (hE.2 d hd).2.2 x hx, (hE'.2 d hd).2.2 x hx, add_sub_add_comm]
    · simp only [← sub_eq_add_neg, Pi.sub_apply, hF d hd, hF' d hd]

theorem global_mono : Monotone l.global := fun i j h _ ⟨E, hE, hF⟩ =>
  have le : Z.cover j ≤ Z.cover i := inf_le_inf_left _ (Z.level_antitone h)
  ⟨E, isFixedClass_restrict_subgroup hE le (Z.cover_stable j), fun d hd => hF d (le hd)⟩

theorem descend_mem_global {k : ℕ} {E : X.P → ℤ_[p]} (hE : IsFixedClass c (Z.cover k) E) :
    l.descend E ∈ l.global k :=
  ⟨E, hE, (l.isImage_cover k).descend_apply hE⟩

theorem conj_mem_global (k a : ℕ) : (T.L.cj (l.π Z.t) ^ a) (l.descend (Z.e k)) ∈ l.global k :=
  ⟨_, isFixedClass_restrict_subgroup (Z.fixed_conj_e k _) inf_le_right (Z.cover_stable k),
    fun d hd => l.conj_descend_e a d hd.2⟩

theorem global_detects : ∀ γ ∉ l.H, l.τ γ = 1 → ∃ k, ∃ G ∈ l.global k,
    ∃ a ∈ l.H.toSubgroup.normalCore,
      T.L.LocalSubgroupMapCondition (l.H.toSubgroup ⊓ T.L.CyclicTowerLevel₂ l.τ k) G ∧ l.τ a = 1 ∧ G (γ * a * γ⁻¹) ≠ G a := by
  refine l.surjective.forall.2 fun γ hγ hτ => ?_
  obtain ⟨k, E, a, ha, hE, hτa, core, ne⟩ :=
    Z.detects γ γ.2 ((l.τ_π γ).symm.trans hτ) (mt (l.isImage_H.mem_iff γ).2 hγ)
  obtain ⟨additive, value, -⟩ := (l.isImage_cover k).descend_spec hE
  refine ⟨k, _, l.descend_mem_global hE, l.π ⟨a, ha⟩, l.surjective.forall.2 fun d => ?_, additive,
    (l.τ_π _).trans hτa, ?_⟩ <;> rw [← map_inv, ← map_mul, ← map_mul]
  · exact (l.isImage_H.mem_iff _).2 (core d)
  · rwa [value _ ⟨core γ, Z.mem_level (by simp [hτa])⟩,
      value _ ⟨Z.H.normalCore_le core, Z.mem_level hτa⟩]

end Tower
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Ball
