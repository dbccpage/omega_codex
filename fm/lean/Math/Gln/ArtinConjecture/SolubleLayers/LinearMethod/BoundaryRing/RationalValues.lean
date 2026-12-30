import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Lemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Integration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
noncomputable section
open Filter Topology IsLocalRing
namespace ArtinSoluble.L.Rat
open Iwasawa Chars
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {G Λ C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [CommRing Λ] [IsDomain Λ] [IsDiscreteValuationRing Λ] [PComplete p Λ]
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] {ι : Λ →+* C}

variable (ι) in
def fld : Subfield C := (Subfield.closure ι.range).topologicalClosure

theorem isClosed_fld : IsClosed (fld ι : Set C) := Subfield.isClosed_topologicalClosure _

theorem mem_fld (a) : ι a ∈ fld ι := Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨a, rfl⟩)

theorem padic_mem (a : ℚ_[p]) : algebraMap _ C a ∈ fld ι :=
  (Padic.denseRange_ratCast p).induction_on (p := fun a => algebraMap ℚ_[p] C a ∈ fld ι) a (isClosed_fld.preimage (continuous_algebraMap _ _))
    fun q => by simpa using SubfieldClass.ratCast_mem (fld ι) q

theorem norm_le (hι : IsPoint ι) (a) : ‖ι a‖ ≤ 1 :=
  let ⟨M, _, _, _, h⟩ := hι; le_of_pow_le_mul_pow (M := M) one_pos fun n => by simpa using h 0 (a ^ n)

theorem norm_lt (hι : IsPoint ι) {a} : ‖ι a‖ < 1 ↔ a ∈ maximalIdeal Λ := by
  refine ⟨fun h ⟨u, e⟩ => ?_, fun ha => ?_⟩
  · exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h (norm_le hι ↑u⁻¹)).ne (by rw [← e, ← norm_mul, ← map_mul]; simp)
  obtain ⟨M, ρ, a0, a1, h⟩ := hι
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (squeeze_zero_norm (fun n => map_pow ι a n ▸ h n _ (Ideal.pow_mem_pow ha n))
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one a0 a1).const_mul M))

theorem dvd_of_le (hι : IsPoint ι) (hi : Function.Injective ι) {a b} (h : ‖ι a‖ ≤ ‖ι b‖) : b ∣ a := by
  obtain k | ⟨c, rfl⟩ := ValuationRing.dvd_total b a
  · exact k
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  rw [map_mul, norm_mul, le_mul_iff_one_le_right (norm_pos_iff.2 ((map_ne_zero_iff _ hi).2 a0)), ← not_lt, norm_lt hι] at h
  exact (IsUnit.mul_right_dvd (not_not.1 h)).2 dvd_rfl

variable (p) in
include hp in
theorem exists_eq (hι : IsPoint ι) (hi : Function.Injective ι) {z} (hz : z ∈ fld ι) (h : ‖z‖ ≤ 1) : ∃ a, ι a = z := by
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  have : ∀ n : ℕ, ∃ a, ‖z - ι a‖ ≤ ‖ι (p ^ n)‖ := fun n => by
    obtain ⟨w, hw, d⟩ := SeminormedAddCommGroup.mem_closure_iff.1 hz ‖ι (p ^ n)‖ (norm_pos_iff.2 (by simp [hp.1.ne_zero]))
    rw [SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq] at hw
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hw
    by_cases b0 : ι b = 0
    · exact ⟨0, by simpa [b0] using d.le⟩
    obtain ⟨c, rfl⟩ : b ∣ a := dvd_of_le hι hi ((div_le_one (norm_pos_iff.2 b0)).1 (by simpa using Laurent.sub_le h (d.le.trans (norm_le hι _))))
    exact ⟨c, by simpa [b0] using d.le⟩
  choose a ha using this
  have le : ∀ {a b}, b ∣ a → ‖ι a‖ ≤ ‖ι b‖ := by
    rintro _ b ⟨c, rfl⟩; rw [map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_le hι _)
  have prec := (PComplete.out (p := p) (A := Λ)).toIsPrecomplete.prec (f := a)
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at prec
  obtain ⟨b, hb⟩ := prec fun {m n} k => dvd_of_le hι hi (by simpa using Laurent.sub_le ((ha n).trans (le (pow_dvd_pow _ k))) (ha m))
  exact ⟨b, (sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
    ((norm_lt hι).2 (PComplete.mem_maximalIdeal p Λ))) fun n => by simpa using Laurent.add_le (ha n) (le (hb n))))).symm⟩

theorem rad_lt : (p : ℝ)⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hp.1.one_lt)) two_ne_zero

variable (p G) in
def small : Submonoid (Chars G ℚ_[p]) := (ballGroup ℚ_[p] .univ (by positivity) (rad_lt (p := p))).toSubmonoid

theorem separates {g : G} (h : ∀ χ ∈ small p G, (χ g : ℚ_[p]) = 1) : g = 1 := by
  obtain ⟨n, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G := G)
  obtain ⟨χ, one, sm⟩ := exists_of_free (p := p) (C := ℚ_[p]) (g := fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p]))
    (fun _ => ⟨.id _, rfl, fun _ h => (h rfl).elim⟩) (fun _ => 1 + p ^ 2) fun _ => by simpa using rad_lt (p := p)
  refine (map_eq_one_iff e e.injective).1 (funext fun i => of_not_not fun (ne : (e g).toAdd i ≠ 0) => ?_)
  let l : G →ₜ* Multiplicative ℤ_[p] := ⟨.mk' (fun g => .ofAdd ((e g).toAdd i)) (by simp), (continuous_apply (A := fun _ => ℤ_[p]) i).comp e.continuous⟩
  obtain ⟨k, c, hc⟩ : ∃ (k : ℕ) (c : ℤ_[p]), c * (e g).toAdd i = (p ^ k) • 1 :=
    ⟨((e g).toAdd i).valuation, ↑(PadicInt.unitCoeff ne)⁻¹, by simpa [Units.inv_mul_eq_iff_eq_mul] using PadicInt.unitCoeff_spec ne⟩
  have triv : (χ (.ofAdd ((e g).toAdd i)) : ℚ_[p]) = 1 :=
    h (χ.comp l) (comp_mem_ball (fun _ _ => Set.mem_univ _) (sm ((p : ℝ)⁻¹ ^ 2) (by positivity) (by simp)))
  have := PadicInt.denseRange_natCast.induction_on (p := fun c : ℤ_[p] => (χ (.ofAdd (c * (e g).toAdd i)) : ℚ_[p]) = 1) c
    (isClosed_eq ((continuous_val χ).comp (continuous_ofAdd.comp (by fun_prop))) continuous_const) fun n => by
      rw [← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, triv, one_pow]
  rw [hc, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, one ()] at this
  norm_cast at this
  simp [hp.1.ne_zero] at this

variable (C) in
abbrev up : Chars G ℚ_[p] →* Chars G C := Chars.map (algebraMap _ _) (norm_algebraMap' C)

theorem mem_of_generic {f g : Chars G C → C} (hf : Hol f) (bd : ∃ M, ∀ χ, ‖f χ‖ ≤ M) (ne : ¬ ∀ χ, f χ = 0) (hg : Hol g)
    (h : ∀ χ : Chars G ℚ_[p], f (up C χ) ≠ 0 → g (up C χ) ∈ fld ι) {χ} (hχ : χ ∈ small p G) : g (up C χ) ∈ fld ι := by
  obtain ⟨η, hη, n⟩ : ∃ η ∈ small p G, f (up C χ * up C η) ≠ 0 := by
    by_contra! k
    exact ne ((BDense.of_separates (p := p) ((small p G).map (up C)) fun g h => separates fun η hη => by
      simpa using congrArg Units.val (h _ ⟨η, hη, rfl⟩)).translate (Y := {χ | f χ = 0}) (up C χ) (Set.forall_mem_image.2 k) f hf bd fun _ => id)
  have sm : ∀ {χ}, χ ∈ small p G → up C χ ∈ ball C .univ ((p : ℝ)⁻¹ ^ 2) := (map_mem_ball _ _).2
  have fin := Set.not_infinite.1 fun k => n (by simpa using hf.strassmann_circle (up C χ) (sm hη) k 1)
  refine isClosed_fld.mem_of_tendsto ((hg _ (affinoid_ball (p := p) (rad_lt (p := p)))).tendsto (l := atTop)
    (.of_forall fun n : ℕ => sm (mul_mem hχ (pow_mem hη n.factorial))) (sm hχ) fun a => ?_) ?_
  · simpa using (HasLog.of_compact p (up C η) a).tendsto_pow.const_mul (up C χ a : C)
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℤ)).comp factorial_tendsto_atTop).eventually (atTop_le_cofinite fin.compl_mem_cofinite)] with n k
  exact h _ (by simpa using k)

include hp in
theorem exists_measure (hι : IsPoint ι) (hi : Function.Injective ι) {g : Chars G C → C} (hg : Hol g) (hM : ∀ χ, ‖g χ‖ ≤ 1)
    (h : ∀ χ ∈ small p G, g (up C χ) ∈ fld ι) : ∃ a : Iwasawa Λ G, ∀ χ, IsOfFinOrder χ → ev ι a χ = g χ := by
  classical
  obtain ⟨μ, bd, eq⟩ := hg.exists_measure (p := p) hM
  let ν : C(G, ℚ_[p]) →L[ℚ_[p]] C := (μ.restrictScalars ℚ_[p]).comp ((algebraMapCLM ℚ_[p] C).compLeftContinuous ℚ_[p] G)
  have mem : ∀ φ, ν φ ∈ fld ι := by
    refine (kaplansky (Algebra.adjoin ℚ_[p] ((small p G).map toFn)) fun x y ne => ?_).induction (fun φ hφ => ?_) (isClosed_fld.preimage ν.continuous)
    · contrapose! ne
      exact div_eq_one.1 (separates (p := p) fun χ hχ => by simp [show χ x = χ y from Units.ext (ne _ (Algebra.subset_adjoin ⟨χ, hχ, rfl⟩))])
    rw [SetLike.mem_coe, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hφ
    induction hφ using Submodule.span_induction with
    | mem _ k => obtain ⟨χ, k, rfl⟩ := k; have := h χ k; rwa [eq] at this
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
    | smul c _ _ a => rw [map_smul, Algebra.smul_def]; exact mul_mem (padic_mem c) a
  let _ := fun U : OpenSubgroup G => Fintype.ofFinite (G ⧸ U.toSubgroup)
  have := fun U : OpenSubgroup G => QuotientGroup.discreteTopology U.isOpen
  have : ∀ U : OpenSubgroup G, ∃ a : G ⧸ U.toSubgroup → Λ, ∀ F : G ⧸ U.toSubgroup → C,
      μ ⟨fun g => F g, (continuous_of_discreteTopology (f := F)).comp QuotientGroup.continuous_mk⟩ = ∑ c, F c * ι (a c) := fun U => by
    choose a ha using fun c : G ⧸ U.toSubgroup => exists_eq p hι hi
      (mem ⟨_, (continuous_of_discreteTopology (f := fun d => if d = c then 1 else 0)).comp QuotientGroup.continuous_mk⟩)
      ((bd _).trans ((one_mul _).trans_le ((ContinuousMap.norm_le _ zero_le_one).2 fun g => by by_cases k : ↑g = c <;> simp [k, AddMonoidHom.compLeftContinuous_apply _ (algebraMapCLM ℚ_[p] C).toLinearMap.toAddMonoidHom (continuous_algebraMap _ _)])))
    refine ⟨a, fun F => ?_⟩
    simp only [ha, ν, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ← smul_eq_mul, ← μ.map_smul, ← map_sum]
    congr 1; ext; simp [AddMonoidHom.compLeftContinuous_apply _ (algebraMapCLM ℚ_[p] C).toLinearMap.toAddMonoidHom (continuous_algebraMap _ _)]
  choose a ha using this
  refine ⟨mk (fun U => ∑ c, MonoidAlgebra.single c (a U c)) fun U V le => ?_, fun χ fin => ?_⟩
  · let t := QuotientGroup.map U.toSubgroup V.toSubgroup (.id G) le
    have e : ∀ c r, transition Λ le (MonoidAlgebra.single c r) = MonoidAlgebra.single (t c) r := by
      rintro ⟨g⟩ r; exact transition_single _ le g r
    ext d
    have := (ha U fun c => if t c = d then 1 else 0).symm.trans (ha V fun c => if c = d then 1 else 0)
    exact hi (by simpa [e, Finsupp.single_apply, apply_ite ι] using this)
  obtain ⟨V, hV⟩ := exists_level fin
  refine (tendsto_nhds_of_eventually_eq (eventually_atBot.2 ⟨V, fun U le => ?_⟩)).limUnder_eq
  refine (map_sum (Integ.S ι fun c : G ⧸ U.toSubgroup => (χ c.out : C)) (fun c => MonoidAlgebra.single c (a U c)) _).trans ?_
  simp only [Integ.S_single, smul_eq_mul, ← ha, eq]
  congr 1; ext x
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup x
  simp [e, hV u (le u.2)]

variable [IsAdicComplete (maximalIdeal Λ) Λ] (E : Edge p G) {x y : E.𝔸 Λ}

theorem exists_inv (hD : E.D = ⊤) (inj : Function.Injective E.ℓ) (hx : x.IsOver) (h0 : x ≠ 0) :
    ∃ u : E.𝔸 Λ, u.IsOver ∧ ∃ b : Λ, b ≠ 0 ∧ x * u = algebraMap (Iwasawa Λ G) _ (algebraMap _ _ b) := by
  obtain ⟨ϖ, irr⟩ := IsDiscreteValuationRing.exists_irreducible Λ
  have eI : E.I Λ = .span {algebraMap _ _ ϖ} := le_antisymm
    (E.I_le (fun a h => Ideal.mem_span_singleton.2 (_root_.map_dvd _ (Ideal.mem_span_singleton.1 (irr.maximalIdeal_eq ▸ h))))
      fun d _ h => by simp [(map_eq_one_iff _ inj).1 h]) ((Ideal.span_singleton_le_iff_mem _).2 (E.algebraMap_mem_I irr.1))
  obtain ⟨w, hw⟩ : ∃ w, algebraMap (Iwasawa Λ G) (E.𝔸 Λ) (algebraMap _ _ ϖ) = w := ⟨_, rfl⟩
  have e𝕀 : Bdry.ideal (E.I Λ) (E.T Λ) = .span {w} :=
    (congrArg (Ideal.map (algebraMap _ (E.𝔸 Λ))) eI).trans (by rw [Ideal.map_span, Set.image_singleton, hw])
  have w0 : w ≠ 0 := hw ▸ (map_ne_zero_iff _ E.algebraMap_injective).2 fun h => irr.ne_zero (by simpa using congrArg (aug Λ G) h)
  have step : ∀ u : E.𝔸 Λ, (w * u).IsOver → u.IsOver := fun u ⟨c, m, h⟩ => ⟨c, c + m, Bdry.over_iff.2 fun k => by
    obtain ⟨a, ha⟩ := Bdry.over_iff.1 h (k + 1)
    have := (Bdry.term_mem_iff (k := 1)).1 ((Submodule.sub_mem_iff_right _ (by
      rw [pow_one, e𝕀]; exact Ideal.mem_span_singleton.2 (dvd_mul_right w u))).1 (Ideal.pow_le_pow_right (by omega) ha))
    rw [pow_one, eI, Ideal.mem_span_singleton] at this
    obtain ⟨a, rfl⟩ := this
    refine ⟨a, ?_⟩
    rw [e𝕀, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha ⊢
    rwa [map_mul, hw, mul_assoc, ← mul_sub, pow_succ', mul_dvd_mul_iff_left w0, mul_add_one, add_assoc] at ha⟩
  obtain ⟨k, u, n, rfl⟩ := WfDvdMonoid.max_power_factor' h0 (x := w) fun h => h0 (IsHausdorff.haus' (I := Bdry.ideal (E.I Λ) (E.T Λ)) x fun n => by
    rw [e𝕀, Ideal.span_singleton_eq_top.2 h, Ideal.top_pow, Submodule.top_smul]; exact SModEq.top)
  obtain ⟨v, e⟩ := ((E.isUnit_iff hD).2 fun h => n (Ideal.mem_span_singleton.1 (e𝕀.le h))).exists_right_inv
  refine ⟨v, .of_mul_eq_one ?_ e, ϖ ^ k, pow_ne_zero _ irr.ne_zero, by rw [mul_assoc, e, mul_one, map_pow, map_pow, hw]⟩
  clear h0
  induction k with
  | zero => rwa [pow_zero, one_mul] at hx
  | succ k ih => exact ih (step _ (by rwa [← mul_assoc, ← pow_succ']))

variable (hι : IsPoint ι) (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver) {g : Chars G C → C} (hg : Hol g)
  (h : ∀ᶠ χ in E.near C, E.val ι y χ = g χ * E.val ι x χ)
include hι hi hx hy hg h

theorem mem_disc (hD : E.D = ⊤) (inj : Function.Injective E.ℓ) (h0 : x ≠ 0) : g 1 ∈ fld ι := by
  obtain ⟨u, hu, b, b0, e⟩ := exists_inv E hD inj hx h0
  have k : ∀ᶠ χ in E.near C, E.val ι (y * u) χ = g χ * ι b := by
    filter_upwards [h, E.val_mul hι hy hu, E.val_mul hι hx hu, E.val_algebraMap hι] with χ a b c d
    rw [b, a, mul_assoc, ← c, e, d, ev_algebraMap (p := p)]
  obtain ⟨a, e⟩ := E.exists_measure_of_hol hι hi (hy.mul hu) (hg.mul (.const _)) k
  obtain ⟨χ, hχ⟩ := (E.eventually_mul_ball (k.and (E.val_algebraMap hι)) one_half_lt_one).exists
  rw [hD] at hχ
  have := ((hι.hol_ev (p := p) a).sub (hg.mul (.const (ι b)))).eq_zero (p := p) (.ball one_half_pos) χ
    (fun η m => by rw [← (hχ η m).1, e, (hχ η m).2, sub_self]) 1
  rw [eq_div_of_mul_eq ((map_ne_zero_iff _ hi).2 b0) (sub_eq_zero.1 this).symm]
  refine div_mem ?_ (mem_fld _)
  have := mem_fld (ι := ι) (integral a 1)
  simpa [← integ_integral (C := C) (p := p) (norm_le hι), ev_eq_integ] using this

theorem mem_value (z : Roots p C) (δ : Chars G C) (hδ : ∀ a, (δ a : C) ∈ fld ι) (ne : ∃ᶠ n in atTop, E.val ι x (E.θ z n * δ) ≠ 0) : g δ ∈ fld ι := by
  obtain ⟨η, e⟩ : ∃ η : G →* Λˣ, ∀ a, ι (η a) = δ a := by
    choose f hf using fun a => exists_eq p hι hi (hδ a) (norm_eq_one δ a).le
    exact ⟨.toHomUnits ⟨⟨f, hi (by simp [hf])⟩, fun a b => hi (by simp [hf])⟩, hf⟩
  have hη : ∀ a, (η a : Λ) - 1 ∈ maximalIdeal Λ := fun a => (norm_lt hι).1 (by simpa [e] using norm_sub_one_lt (p := p) δ a)
  obtain ⟨H, _, _, _, φ, E', hD, inj, eℓ⟩ : ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H) (_ : IsFiniteZpModule p H) (φ : G →ₜ* H) (E' : Edge p H),
      E'.D = ⊤ ∧ Function.Injective E'.ℓ ∧ ∀ a, E'.ℓ (φ a) = E.ℓ a :=
    have : IsClosed (E.ℓ.ker : Set G) := isClosed_eq (X := ℚ_[p]) E.ℓ.continuous continuous_const
    have := IsFiniteZpModule.quotient (p := p) E.ℓ.ker
    ⟨G ⧸ E.ℓ.ker, _, _, this, ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩,
      .of ⟨QuotientGroup.kerLift _, continuous_quot_lift _ E.ℓ.continuous⟩ ⊤ (.subgroup ⊤ isClosed_univ) ⟨E.γ, trivial, E.ℓ_γ⟩,
      rfl, QuotientGroup.kerLift_injective _, fun _ => rfl⟩
  have := inj.isMulTorsionFree E'.ℓ.toMonoidHom
  have hom : E.IsHom E' φ := .of_mul (by simp [hD]) one_ne_zero (by simp [eℓ])
  have res : ∀ x : E.𝔸 Λ, x.IsOver → ∃ x' : E'.𝔸 Λ, x'.IsOver ∧ ∀ᶠ χ in E'.near C, E'.val ι x' χ = E.val ι x (δ * χ.comp φ) := fun x hx =>
    have o := E.isOver_twist η hη hx
    ⟨_, Edge.isOver_map (.id Λ) hom o, ((E.val_map hι hom (.id Λ) o).and ((hom.tendsto C).eventually (E.val_twist hι η hη δ e hx))).mono
      fun _ k => k.1.trans k.2⟩
  obtain ⟨x', ox, ex⟩ := res x hx
  obtain ⟨y', oy, ey⟩ := res y hy
  rw [← mul_one δ]
  refine mem_disc E' hι hi ox oy (hg.affine δ φ) ?_ hD inj fun k => ne ?_
  · filter_upwards [ex, ey, (hom.tendsto_affine δ).eventually h] with χ a b c
    rw [a, b, c]
  filter_upwards [(E'.tendsto_θ z).eventually (ex.and (E'.val_algebraMap hι))] with n a
  rw [not_not, mul_comm, ← Edge.θ_comp eℓ, ← a.1, k, ← map_zero (algebraMap (Iwasawa Λ H) _), a.2]
  exact map_zero (hι.evHom _)

end ArtinSoluble.L.Rat
