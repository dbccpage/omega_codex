import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym.Charts
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelPrym.Rings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
open Filter Topology Rigidity Prym RiemannSurface Metric Moduli

theorem exists_finite_cover {T J : Type*} [Nonempty J] {l : Filter T} {S : J → T → Prop}
    (h : ∀ U : Ultrafilter T, U ≤ l → ∃ j, ∀ᶠ q in U, S j q) :
    ∃ (m : ℕ) (j : Fin (m + 1) → J), ∀ᶠ q in l, ∃ k, S (j k) q := by
  obtain ⟨s, hs⟩ := (isClosed_biInter fun V (_ : V ∈ l) => ultrafilter_isClosed_basic V).isCompact.elim_finite_subcover
    _ (fun j => ultrafilter_isOpen_basic {q | S j q}) fun U hU => Set.mem_iUnion.2 (h U (Set.mem_iInter₂.1 hU))
  refine ⟨s.card, Fin.cons (Classical.arbitrary J) fun k => (s.equivFin.symm k).1, mem_iff_ultrafilter.2 fun U hU => ?_⟩
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.1 (hs (a := U) (Set.mem_iInter₂.2 hU))
  exact U.1.mem_of_superset h fun q hq => ⟨(s.equivFin ⟨j, hj⟩).succ, by simpa using hq⟩

theorem eq_of_eventually_eq {Y S V : Type*} [TopologicalSpace Y] [ConnectedSpace Y] {𝒮 : Set S} {π : S → Y}
    {f : S → V} {a : Y → V} (hd : ∀ P, ∃ᶠ Q in 𝓝 P, ∃ s ∈ 𝒮, π s = Q)
    (h : ∀ P, ∀ᶠ Q in 𝓝 P, ∀ s ∈ 𝒮, π s = Q → f s = a P) {s : S} (hs : s ∈ 𝒮) (P : Y) : f s = a P := by
  refine ((h _).self_of_nhds s hs rfl).trans (IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq a).2 fun P => (h P).eventually_nhds.mono fun Q hQ => ?_) _ _)
  obtain ⟨_, ⟨s, hs, e⟩, h₁, h₂⟩ := ((hd Q).and_eventually ((h Q).and hQ)).exists
  exact (h₁ s hs e).symm.trans (h₂ s hs e)

variable {E A G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CommRing A] [Group G] [Fintype G] {n g : ℕ}
  {W : Cover G n A} {Δ : Polynomial A} {t : E → A →+* ℂ}

theorem eventually_separable {z₀ : E} (ht : ∀ a, AnalyticAt ℂ (t · a) z₀) (hΔ : Δ.Monic)
    (h : (Δ.map (t z₀)).Separable) : ∀ᶠ z in 𝓝 z₀, (Δ.map (t z)).Separable := by
  have key (z) : (Δ.map (t z)).Separable ↔ t z (Δ.resultant Δ.derivative Δ.natDegree (Δ.natDegree - 1)) ≠ 0 := by
    rw [Polynomial.Separable, ← Polynomial.isUnit_resultant_iff_isCoprime (hΔ.map _), Polynomial.natDegree_derivative,
      hΔ.natDegree_map, Polynomial.derivative_map, Polynomial.resultant_map_map, isUnit_iff_ne_zero]
  simpa only [key] using (ht _).continuousAt.eventually_ne ((key z₀).1 h)

theorem exists_section_away [CompleteSpace E] {B : Type} [CommRing B] {f : A →+* B} {a : A} {z₀ : E} {φ : B →+* ℂ}
    (hf : (Localization.awayMap f a).Etale) (ht : ∀ a, AnalyticAt ℂ (t · a) z₀) (ha : φ (f a) ≠ 0)
    (h : φ.comp f = t z₀) :
    ∃ σ : E → B →+* ℂ, σ z₀ = φ ∧ (∀ b, AnalyticAt ℂ (σ · b) z₀) ∧ ∀ᶠ z in 𝓝 z₀, (σ z).comp f = t z := by
  have hf := RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (A := Localization.Away a) a)) hf
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp] at hf
  have e := IsLocalization.Away.lift_comp (S := Localization.Away (f a)) _ ha.isUnit
  obtain ⟨σ, h₁, h₂, h₃⟩ := Families.Etale.exists_section hf ht (φ₀ := IsLocalization.Away.lift (f a) ha.isUnit)
    (by rw [← RingHom.comp_assoc, e, h])
  exact ⟨fun z => (σ z).comp (algebraMap B _), by simp only [h₁, e], fun _ => h₂ _, h₃⟩

variable {X : Type*} [TopologicalSpace X] {z : X → E} {C : X → GaloisCurve ℂ g G}
  (j : ∀ i, SmoothFibre g W (t (z i)) (C i)) (i₀ : X)

def holomorphicSections : Set (∀ i, Place ℂ (C i).F) :=
  {s | (s i₀).eval (j i₀).x ≠ 0 ∧ ∀ w ∈ W.ring, IsAnalyticIn z i₀ fun i => (s i).eval ((j i).restrict w)}

theorem smul_mem_holomorphicSections (γ : G) {s : ∀ i, Place ℂ (C i).F} (hs : s ∈ holomorphicSections j i₀) :
    (fun i => γ • s i) ∈ holomorphicSections j i₀ := by
  refine ⟨?_, fun w hw => ?_⟩
  · rw [smul_eval, SmoothFibre.x, ← SmoothFibre.restrict_smul _ _ W.coord_mem]
    exact hs.1
  · simpa only [smul_eval, SmoothFibre.restrict_smul _ _ hw] using hs.2 _ (W.smul_mem γ⁻¹ w hw)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X] in
theorem exists_mul_derivative_eq (e : Bool) {f : Series G n A} (hf : f ∈ W.fractions) :
    ∃ a s, (j i₀).restrictHom e s ≠ 0 ∧ ∀ i, (j i).restrict f *
      derivative ℂ ((j i).restrictHom e (coordinate W e)) (j i).x * (j i).restrictHom e s = (j i).restrictHom e a := by
  obtain ⟨d, hd, h⟩ : ∃ d ∈ W.ring, ∀ i, (j i).expand (derivative ℂ ((j i).restrictHom e (coordinate W e)) (j i).x) =
      Series.map (t (z i)) d := by
    simp only [SmoothFibre.restrict_coordinate]
    cases e
    · exact ⟨1, one_mem _, fun i => by simp [derivative_self (j i).transcendental]⟩
    refine ⟨-Series.coord ^ 2, neg_mem (pow_mem W.coord_mem 2), fun i => ?_⟩
    have := (derivative ℂ (j i).x⁻¹).leibniz_inv (j i).x⁻¹
    rw [derivative_self (mt IsAlgebraic.inv_iff.1 (j i).transcendental), inv_inv] at this
    simp [this]
  obtain ⟨a, s, hs, ha⟩ := exists_mul_eq e (mul_mem hf (piece_le_fractions W false ((piece_false W).ge hd)))
  refine ⟨a, s, (j i₀).restrict_ne_zero (piece_le_fractions W e s.2) hs, fun i => ((j i).restrict_eq ?_).symm⟩
  simp only [← ha, map_mul, h]
  simp [(j i).expand_restrict hf]

variable [CompleteSpace E] [Algebra ℚ A] (hW : W.IsAdmissible Δ) (hz : Continuous z)
  (ht : ∀ a, AnalyticAt ℂ (t · a) (z i₀)) (hs : ∀ w, Function.Surjective (t w))
include hW hz ht hs

theorem eventually_exists_section : ∀ᶠ Q in cofinite, ∃ s ∈ holomorphicSections j i₀, s i₀ = Q := by
  have H (i) := (j i).isAffineModel false (hs _)
  let e : W.ring ≃ₐ[A] piece W false := Subalgebra.equivOfEq _ _ (piece_false W).symm
  let x : W.ring := ⟨_, W.coord_mem⟩
  filter_upwards [eventually_eval_ne_zero ℂ (j i₀).x_ne_zero, eventually_eval_ne_zero ℂ ((j i₀).restrict_ne_zero
    (piece_le_fractions W false (e (Δ.aeval x)).2) (by simpa [e, x] using Series.isUnit_poly hW.monic))] with Q hx hΔ
  have hQ : (j i₀).restrictHom false (coordinate W false) ∈ Q.ring :=
    ((j i₀).restrict_coordinate false).symm ▸ mem_of_eval_ne_zero hx
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_section_away hW.finite_etale.2 (φ := ((H i₀).value hQ).comp e.toRingHom)
    (t := fun w => Polynomial.eval₂RingHom (t w) (Q.eval (j i₀).x))
    (Families.Etale.analyticAt_eval₂ ht analyticAt_const) hΔ
    (Polynomial.ringHom_ext (fun a => by simpa using congr($((H i₀).value_comp hQ) a)) (by simp [e, SmoothFibre.x]))
  obtain ⟨s, h⟩ := Filter.skolem.1 <| (hz.continuousAt.eventually h₃).mono fun i h =>
    (H i).exists_place ((σ (z i)).comp e.symm.toRingHom) (RingHom.ext fun a => by simpa using congr($h (.C a)))
  have h₀ : s i₀ = Q := (H i₀).eq_of_eval_eq h.self_of_nhds.1 hQ fun b => by rw [h.self_of_nhds.2, h₁]; rfl
  exact ⟨s, ⟨h₀ ▸ hx, fun w hw => ⟨_, h₂ ⟨w, hw⟩, h.mono fun i h => h.2 (e ⟨w, hw⟩)⟩⟩, h₀⟩

theorem isAffineFamily (e : Bool) :
    IsAffineFamily z i₀ t (fun i => (j i).restrictHom e) (coordinate W e) (holomorphicSections j i₀) := by
  have hx {s} (h : s ∈ holomorphicSections j i₀) : ∀ᶠ i in 𝓝 i₀, (s i).eval (j i).x ≠ 0 :=
    ((h.2 _ W.coord_mem).continuousAt hz).eventually_ne h.1
  refine ⟨hz, ht, fun i => (j i).isAffineModel e (hs _), fun s h => (hx h).mono fun i hi => ?_, fun s h b => ?_,
    fun P => ((eventually_exists_section j i₀ hW hz ht hs).filter_mono (nhdsNE_le_cofinite P)).frequently.filter_mono
      nhdsWithin_le_nhds⟩
  · rw [SmoothFibre.restrict_coordinate]
    exact mem_of_eval_ne_zero (by cases e <;> simpa [eval_inv] using hi)
  cases e
  · exact h.2 _ ((piece_false W).le b.2)
  obtain ⟨k, hk, -⟩ := b.2
  have h₁ (i) : (j i).restrict (Series.coord ^ k) = (j i).x ^ k := (j i).restrict_eq (by simp)
  have h₂ (i) : (j i).restrict (denominator true ^ k * b.1) = (j i).restrict b * (j i).x ^ k :=
    (j i).restrict_eq (by simp [denominator, mul_comm])
  have h₀ : ∀ᶠ i in 𝓝 i₀, (s i).eval ((j i).x ^ k) ≠ 0 := (hx h).mono fun i hi => by
    rw [← zpow_natCast, eval_zpow hi]
    exact zpow_ne_zero _ hi
  exact ((h.2 _ hk).mul ((h.2 _ (pow_mem W.coord_mem k)).inv (by simpa only [h₁] using h₀.self_of_nhds))).congr
    (h₀.mono fun i hi => by simp [h₁, h₂, eval_mul_of_ne_zero hi, hi])

theorem exists_piece_le_nhdsPlace {U : Ultrafilter (Σ i, Place ℂ (C i).F)} (hU : Tendsto Sigma.fst U.1 (𝓝 i₀)) :
    ∃ (e : Bool) (P : Place ℂ (C i₀).F), (j i₀).restrictHom e (coordinate W e) ∈ P.ring ∧
      U ≤ nhdsPlace i₀ (fun i => (j i).restrictHom e) (coordinate W e) P := by
  refine Exists.imp (fun e => (isAffineFamily j i₀ hW hz ht hs e).exists_le_nhdsPlace hU)
    (Ultrafilter.eventually_exists_iff.1 (.of_forall fun ⟨i, Q⟩ => ?_))
  simp only [SmoothFibre.restrict_coordinate, Bool.exists_bool, Bool.cond_true, Bool.cond_false, eval_inv, norm_inv]
  by_cases h : Q.eval (j i).x = 0
  · simpa [h] using Q.ring.mem_or_inv_mem (j i).x
  exact (le_total ‖Q.eval (j i).x‖ 1).imp (fun h' => ⟨mem_of_eval_ne_zero h, h'⟩)
    fun h' => ⟨mem_of_eval_ne_zero (by simpa [eval_inv]), inv_le_one_of_one_le₀ h'⟩

theorem exists_discs {ι : Type} [Fintype ι] {Λ : Subgroup G} (hΛ : Λ ≠ ⊤) {c : ℕ} {v : ι → Series G n A}
    {τ : X → Matrix ι ι ℂ} {φ : ∀ i, Place ℂ (C i).F → ι → ℂ} (hrat : ∀ l, v l ∈ W.fractions)
    (hv : ∀ i, IsPrymBasis Λ c (j i).x (fun l => (j i).restrict (v l)) (τ i))
    (hφ : ∀ i, IsAbelMap (j i).x (fun l => (j i).restrict (v l)) (τ i) (φ i)) :
    ∃ (m : ℕ) (p : Fin (m + 1) → ∀ i, ℂ → Place ℂ (C i).F),
      (∀ᶠ i in 𝓝 i₀, ∀ P, ∃ k, P ∈ p k i '' closedBall 0 1) ∧ ∀ k, ∃ Z, IsDisc z i₀ (fun i => (j i).x)
        (fun i l => (j i).restrict (v l)) τ (fun i P => ∑ γ : G, (φ i P - φ i (γ • P))) (p k) Z := by
  have H := isAffineFamily j i₀ hW hz ht hs
  let J := Σ P : Place ℂ (C i₀).F, {e // (j i₀).restrictHom e (coordinate W e) ∈ P.ring}
  have e (P : Place ℂ (C i₀).F) : {e // (j i₀).restrictHom e (coordinate W e) ∈ P.ring} :=
    Classical.indefiniteDescription _ (by
      simpa only [SmoothFibre.restrict_coordinate, Bool.exists_bool, Bool.cond_true, Bool.cond_false]
        using P.ring.mem_or_inv_mem (j i₀).x)
  choose a p Z hZ hp ha using fun k : J => (H k.2.1).exists_isDisc (fun i => (hv i).toIsNormalised) hφ
    (fun l => exists_mul_derivative_eq j i₀ k.2.1 (hrat l)) k.2.2
  have : Nonempty J := ⟨Classical.arbitrary _, e _⟩
  obtain ⟨m, k, hk⟩ := exists_finite_cover (l := comap Sigma.fst (𝓝 i₀))
    (S := fun k (q : Σ i, Place ℂ (C i).F) => q.2 ∈ p k q.1 '' closedBall 0 1) fun U hU => by
      obtain ⟨e, P, hP, h⟩ := exists_piece_le_nhdsPlace j i₀ hW hz ht hs (tendsto_iff_comap.2 hU)
      exact ⟨⟨P, e, hP⟩, h (hp ⟨P, e, hP⟩)⟩
  refine ⟨m, fun l => p (k l), (eventually_comap.1 hk).mono fun i h P => h ⟨i, P⟩ rfl, fun l => ?_⟩
  dsimp only
  generalize k l = k
  simp only [← QuotientAddGroup.eq_iff_sub_mem] at ha
  have const {s} := eq_of_eventually_eq (s := s) (H false).frequently fun P => ha ⟨P, e P⟩
  obtain ⟨_, ⟨s, hs, e⟩, h⟩ := (((H false).frequently k.1).and_eventually (ha k)).exists
  obtain ⟨f, hf, h⟩ : ∑ γ : G, (a k - fun i => φ i (γ • s i)) ∈ torusSections z i₀ τ := sum_mem fun γ _ => by
    rw [← QuotientAddGroup.eq_iff_sub_mem, ← h s hs e]
    exact (const hs k.1).trans (const (smul_mem_holomorphicSections j i₀ γ hs) k.1).symm
  refine ⟨fun q => (Fintype.card G : ℂ) • Z k q + f q.1, ?_, (hZ k).injOn, ?_⟩
  · filter_upwards [(hZ k).analyticAt, hf.eventually_analyticAt] with w h h' u hu
    exact ((h u hu).const_smul (c := (Fintype.card G : ℂ))).add (h'.comp_of_eq analyticAt_fst rfl)
  filter_upwards [(hZ k).lift, h] with i h h' u hu
  obtain ⟨h, κ, hκ, e⟩ := h u hu
  refine ⟨?_, Fintype.card G * κ, by simpa, by rw [deriv_add_const, deriv_fun_const_smul_field, e, smul_smul]⟩
  convert add_mem (sub_mem (nsmul_mem h (Fintype.card G)) h') (sum_orbit_sub_mem hΛ (hv i) (hφ i) (s i) (p k i u)) using 1
  simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
  module

end MainClauses.AnabelianReciprocity.Forms.Hecke.AbelPrym
