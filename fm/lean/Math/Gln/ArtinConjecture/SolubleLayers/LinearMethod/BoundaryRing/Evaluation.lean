import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Integration
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
open Filter Topology IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L
open Iwasawa Chars Integ
variable {p : ℕ} [Fact p.Prime] {α G H Λ Λ' C A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing Λ] [CommRing Λ']
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]
  [NormedCommRing A] [NormedAlgebra C A] [CompleteSpace A] [IsUltrametricDist A] {ι : Λ →+* A}

theorem Integ.clm_ext [CompactSpace G] (S : Submonoid C(G, C)) (h : ∀ x y, x ≠ y → ∃ a ∈ S, a x ≠ a y) {μ ν : C(G, C) →L[C] A}
    (e : ∀ a ∈ S, μ a = ν a) : μ = ν := by
  refine ContinuousLinearMap.ext_on (s := (S : Set C(G, C))) ?_ e
  rw [← S.closure_eq, ← Algebra.adjoin_eq_span]
  exact kaplansky _ fun x y k => (h x y k).imp fun a ha => ⟨Algebra.subset_adjoin ha.1, ha.2⟩

section
include p

theorem Integ.clm_eq_zero [IsAlgClosed C] {μ : C(G, C) →L[C] A} (h : ∀ ξ, IsOfFinOrder ξ → μ (toFn ξ) = 0) : μ = 0 := by
  refine clm_ext ((CommMonoid.torsion (Chars G C)).map toFn) (fun x y k => ?_) (by rintro _ ⟨ξ, k, rfl⟩; exact h ξ k)
  obtain ⟨ξ, h, k⟩ := Chars.exists_ne_one C (p := p) (div_ne_one.2 k)
  exact ⟨_, ⟨ξ, h, rfl⟩, fun e => k (by rw [map_div, div_eq_one]; exact Units.ext e)⟩

theorem Integ.clm_ext_int {μ ν : C(G, C) →L[C] A}
    (e : ∀ ψ : LocallyConstant G ℤ, μ (ψ.map (Int.cast : ℤ → C)) = ν (ψ.map (Int.cast : ℤ → C))) : μ = ν := by
  refine clm_ext (MonoidHom.mrange (LocallyConstant.toContinuousMapMonoidHom.comp
    (LocallyConstant.mapMonoidHom (Int.castRingHom C).toMonoidHom))) (fun x y k => ?_) (by rintro _ ⟨ψ, rfl⟩; exact e ψ)
  obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated k
  refine ⟨_, ⟨.charFn ℤ hU, rfl⟩, ?_⟩
  simp [LocallyConstant.coe_charFn, hx, show y ∉ U from hy]

def integCLM {M : ℝ} (hM : ∀ a, ‖ι a‖ ≤ M) (x : Iwasawa Λ G) : C(G, C) →L[C] A :=
  LinearMap.mkContinuous
    { toFun f := integ ι x f
      map_add' f g := by simpa [Pi.add_def] using integ_lin hM f.continuous g.continuous 1 x
      map_smul' c f := by
        have : integ ι x (fun _ => (0 : C)) = 0 := by
          simpa using norm_integ_le hM (f := fun _ => (0 : C)) continuous_const (B := 0) (by simp) x
        simpa [this, Pi.smul_def] using integ_lin hM (f := fun _ => 0) continuous_const f.continuous c x } M
    fun f => norm_integ_le hM f.continuous f.norm_coe_le_norm x

theorem ev_single (ι : Λ →+* A) (a : Λ) (g : G) (χ : Chars G C) : ev ι (algebraMap Λ _ a * of Λ g) χ = (χ g : C) • ι a := by
  have : Tendsto (fun U : OpenSubgroup G => (g : G ⧸ U.toSubgroup).out) atBot (𝓝 g) := fun s hs => by
    obtain ⟨U, hU⟩ := IsFiniteZpModule.exists_openSubgroup (p := p) ((continuous_const_mul g).tendsto' 1 g (mul_one g) hs)
    refine (eventually_le_atBot U).mono fun V h => ?_
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
    exact Set.mem_of_eq_of_mem hu (hU (h u.2))
  refine (((((continuous_val χ).tendsto g).comp this).smul_const (ι a)).congr fun U => ?_).limUnder_eq
  rw [map_mul, proj_algebraMap, proj_of, MonoidAlgebra.single_mul_single]; simp

theorem ev_of (ι : Λ →+* A) (g : G) (χ : Chars G C) : ev ι (of Λ g) χ = algebraMap C A (χ g) := by
  simpa [Algebra.smul_def] using ev_single ι 1 g χ
theorem ev_algebraMap (ι : Λ →+* A) (a : Λ) (χ : Chars G C) : ev ι (algebraMap Λ _ a) χ = ι a := by
  simpa using ev_single ι a 1 χ

theorem ev_mapCoeff (ι : Λ →+* A) (f : Λ' →+* Λ) (x : Iwasawa Λ' G) (χ : Chars G C) :
    ev ι (mapCoeff G f x) χ = ev (ι.comp f) x χ := by
  refine congrArg (limUnder atBot) (funext fun U => ?_)
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  simp [Finsupp.sum_fintype]

theorem ev_congr {C' : Type} [NormedField C'] [NormedAlgebra C' A] (ι : Λ →+* A) (x : Iwasawa Λ G) {χ : Chars G C} {χ' : Chars G C'}
    (h : ∀ g, algebraMap C A (χ g) = algebraMap C' A (χ' g)) : ev ι x χ = ev ι x χ' := by simp only [ev, Algebra.smul_def, h]

theorem norm_ev_le {M : ℝ} (h : ∀ a, ‖ι a‖ ≤ M) (x : Iwasawa Λ G) (χ : Chars G C) : ‖ev ι x χ‖ ≤ M :=
  (norm_integ_le h (continuous_val χ) (fun g => (norm_eq_one χ g).le) x).trans_eq (mul_one M)
end

variable [IsLocalRing Λ] [IsLocalRing Λ']

theorem isPoint_of_norm [IsNoetherianRing Λ] (h : ∀ a, ‖ι a‖ ≤ 1) (k : ∀ a ∈ maximalIdeal Λ, ‖ι a‖ < 1) : IsPoint ι := by
  obtain ⟨s, hs⟩ := (maximalIdeal Λ).fg_of_isNoetherianRing
  have h1 a (ha : a ∈ maximalIdeal Λ) : ‖ι a‖ ≤ (s.sup fun a => ‖ι a‖₊ : NNReal) := by
    rw [← hs] at ha
    induction ha using Submodule.span_induction with
    | mem a ha => exact Finset.le_sup (f := fun a => ‖ι a‖₊) ha
    | zero => simp
    | add _ _ _ _ a b => exact Pow.add_le a b (map_add ..)
    | smul r _ _ a => simpa using norm_mul_le_of_le (h r) a
  refine ⟨1, (s.sup fun a => ‖ι a‖₊ : NNReal), NNReal.coe_nonneg _,
    NNReal.coe_lt_one.2 ((Finset.sup_lt_iff one_pos).2 fun a ha => k a (hs ▸ Ideal.subset_span ha)), fun n => ?_⟩
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact fun a ha => Submodule.mul_induction_on ha (fun a ha b hb => map_mul ι a b ▸ norm_mul_le_of_le (ih a ha) (h1 b hb))
      fun _ _ a b => Pow.add_le a b (map_add ..)

theorem IsPoint.comp (h : IsPoint ι) (f : Λ' →+* Λ) [IsLocalHom f] : IsPoint (ι.comp f) := by
  obtain ⟨M, ρ, a, b, h⟩ := h
  exact ⟨M, ρ, a, b, fun k _ ha => h k _ (pow_le_comap (map_maximalIdeal_le f) k ha)⟩

theorem IsPoint.bdd (h : IsPoint ι) : ∃ M : ℝ, ∀ a, ‖ι a‖ ≤ M := h.imp fun _ ⟨_, _, _, h⟩ => by simpa using h 0

include p

theorem IsPoint.ev_add (h : IsPoint ι) (x y : Iwasawa Λ G) (χ : Chars G C) : ev ι (x + y) χ = ev ι x χ + ev ι y χ :=
  integ_add h.bdd.choose_spec (continuous_val χ) x y

theorem IsPoint.ev_mul (h : IsPoint ι) (x y : Iwasawa Λ G) (χ : Chars G C) : ev ι (x * y) χ = ev ι x χ * ev ι y χ := by
  simpa [ev_eq_integ] using integ_push_mul h.bdd.choose_spec (continuous_val χ) (.id G) χ (by simp) x y

@[simps] def IsPoint.evHom (h : IsPoint ι) (χ : Chars G C) : Iwasawa Λ G →+* A where
  toFun x := ev ι x χ
  map_one' := by simpa using ev_algebraMap (p := p) ι 1 χ
  map_zero' := by simpa using ev_algebraMap (p := p) ι 0 χ
  map_mul' x y := h.ev_mul (p := p) x y χ
  map_add' x y := h.ev_add (p := p) x y χ

theorem IsPoint.ev_push (h : IsPoint ι) (φ : G →ₜ* H) (x : Iwasawa Λ G) (χ : Chars H C) :
    ev ι (push Λ φ x) χ = ev ι x (χ.comp φ) := by
  simpa [← ev_eq_integ, show ev ι 1 χ = 1 from (h.evHom χ).map_one] using
    integ_push_mul h.bdd.choose_spec (continuous_val χ) φ (χ.comp φ) (by simp) x 1

theorem IsPoint.map_ev {A' : Type} [NormedCommRing A'] [NormedAlgebra C A'] (h : IsPoint ι) (σ : A →ₐ[C] A') (hσ : Continuous σ)
    (x : Iwasawa Λ G) (χ : Chars G C) : σ (ev ι x χ) = ev (σ.toRingHom.comp ι) x χ := by
  refine (((hσ.tendsto _).comp (tendsto_riemannSum_integral h.bdd.choose_spec (continuous_val χ) x)).congr fun U => ?_).limUnder_eq.symm
  simp only [Function.comp, riemannSum₃, S_mapDomain]
  change σ ((proj U x).coeff.sum fun g a => (χ g.out : C) • ι a) = _
  simp [map_finsuppSum]

theorem IsPoint.hol_ev (h : IsPoint ι) (x : Iwasawa Λ G) : Hol (ev (C := C) ι x) := hol_measure (integCLM h.bdd.choose_spec x)

theorem IsPoint.integ_eq_zero [IsAlgClosed C] (h : IsPoint ι) {x : Iwasawa Λ G} (χ₀ : Chars G C)
    (k : ∀ ξ, IsOfFinOrder ξ → ev ι x (χ₀ * ξ) = 0) (f : C(G, C)) : integ ι x f = 0 := by
  obtain ⟨f, rfl⟩ := ((Group.isUnit χ₀).map toFn).dvd (a := f)
  exact DFunLike.congr_fun (clm_eq_zero (μ := (integCLM h.bdd.choose_spec x).comp
    ⟨LinearMap.mulLeft C (toFn χ₀), continuous_const_mul _⟩) k) f

theorem IsPoint.eq_zero [IsAlgClosed C] (h : IsPoint ι) (hi : Function.Injective ι) {x : Iwasawa Λ G} (χ₀ : Chars G C)
    (k : ∀ ξ, IsOfFinOrder ξ → ev ι x (χ₀ * ξ) = 0) : x = 0 := by
  refine integral_bijective.1 (AddMonoidHom.ext fun ψ => hi ?_)
  rw [← integ_integral (C := C) h.bdd.choose_spec]
  exact (h.integ_eq_zero χ₀ k (ψ.map (Int.cast : ℤ → C))).trans (by simp)

theorem norm_integ_of_mem {M ρ B : ℝ} (h0 : 0 ≤ ρ) (h : ∀ k, ∀ a ∈ maximalIdeal Λ ^ k, ‖ι a‖ ≤ M * ρ ^ k) (D : Subgroup G)
    [IsFiniteZpModule p D] {s : Set G} (hs : s ⊆ D) {χ : Chars G C} (hχ : χ ∈ ball C s ρ) {f : G → C} (hf : Continuous f)
    (hB : ∀ g, ‖f g‖ ≤ B) (e : ∀ d ∈ D, ∀ g, f (d * g) = χ d * f g) (k : ℕ) :
    ∀ x ∈ ((maximalIdeal Λ).map (algebraMap Λ _) ⊔ augIdeal Λ s) ^ k, ‖integ ι x f‖ ≤ B * (M * ρ ^ k) := by
  have hM : ∀ a, ‖ι a‖ ≤ M := by simpa using h 0
  have M0 := (norm_nonneg _).trans (hM 0)
  have B0 := (norm_nonneg _).trans (hB 1)
  let L : Iwasawa Λ G →+ A := .mk' (integ ι · f) (integ_add hM hf)
  let N (k : ℕ) : Ideal (Iwasawa Λ G) :=
    { carrier := {x | ∀ j, ∀ a ∈ maximalIdeal Λ ^ j, ∀ y, ‖L (algebraMap Λ _ a * (y * x))‖ ≤ B * (M * ρ ^ (j + k))}
      zero_mem' := fun _ _ _ _ => by simp only [mul_zero, map_zero, norm_zero]; positivity
      add_mem' := fun u v j a ha y => Pow.add_le (u j a ha y) (v j a ha y) (by simp only [mul_add, map_add])
      smul_mem' := fun r _ u j a ha y => by simpa only [smul_eq_mul, mul_assoc] using u j a ha (y * r) }
  suffices ((maximalIdeal Λ).map (algebraMap Λ _) ⊔ augIdeal Λ s) ^ k ≤ N k from
    fun x hx => show ‖L x‖ ≤ _ by simpa using this hx 0 1 (by simp) 1
  induction k with
  | zero =>
    refine fun x _ j a ha y => le_of_tendsto' (tendsto_riemannSum_integral hM hf _).norm fun U => ?_
    rw [riemannSum₃, S_mapDomain]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun g _ => ?_
    rw [coeff_proj_algebraMap_mul, norm_smul]
    exact mul_le_mul (hB _) (h _ _ (Ideal.mul_mem_right _ _ ha)) (norm_nonneg _) B0
  | succ k ih =>
    rw [pow_succ', Ideal.mul_le]
    intro r hr x hx
    refine (sup_le (Ideal.map_le_iff_le_comap.2 ?_) (augIdeal_le.2 ?_) :
      _ ≤ Submodule.comap (LinearMap.mulRight (Iwasawa Λ G) x) (N (k + 1))) hr
    · intro b hb j a ha y
      have := ih hx (j + 1) (a * b) (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb) y
      rwa [map_mul (algebraMap Λ _), mul_assoc, mul_left_comm _ y, add_right_comm] at this
    · intro d hd j a ha y
      have h1 z : L (of Λ d * z) = (χ d : C) • L z := by
        have := integ_push_mul hM hf ⟨D.subtype, continuous_subtype_val⟩ (χ.comp ⟨D.subtype, continuous_subtype_val⟩)
          (fun k => e k k.2) (of Λ ⟨d, hs hd⟩) z
        rwa [push_of, ev_of, ← Algebra.smul_def] at this
      have : L (algebraMap Λ _ a * (y * ((of Λ d - 1) * x))) = ((χ d : C) - 1) • L (algebraMap Λ _ a * (y * x)) := by
        rw [sub_smul, one_smul, ← h1, ← map_sub]; congr 1; ring
      rw [LinearMap.mulRight_apply, this, norm_smul]
      exact (mul_le_mul (hχ d hd) (ih hx j a ha y) (norm_nonneg _) h0).trans_eq (by ring)

omit p in
theorem IsPoint.exists_forall (h : IsPoint ι) :
    ∃ M r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ ρ, r ≤ ρ → ∀ k, ∀ a ∈ maximalIdeal Λ ^ k, ‖ι a‖ ≤ M * ρ ^ k := by
  obtain ⟨M, r, h0, h1, h⟩ := h
  have : 0 ≤ M := by simpa using h 0 0
  exact ⟨M, r, h0, h1, fun ρ e k a ha => (h k a ha).trans (by gcongr)⟩

theorem norm_ev_of_mem {M ρ : ℝ} (h0 : 0 ≤ ρ) (h : ∀ k, ∀ a ∈ maximalIdeal Λ ^ k, ‖ι a‖ ≤ M * ρ ^ k) {s : Set G}
    {χ : Chars G C} (hχ : χ ∈ ball C s ρ) (k : ℕ) :
    ∀ x ∈ ((maximalIdeal Λ).map (algebraMap Λ _) ⊔ augIdeal Λ s) ^ k, ‖ev ι x χ‖ ≤ M * ρ ^ k := fun x hx =>
  have : IsFiniteZpModule p (⊤ : Subgroup G) := .subgroup ⊤ isClosed_univ
  (norm_integ_of_mem h0 h ⊤ (Set.subset_univ s) hχ (continuous_val χ) (fun g => (norm_eq_one χ g).le) (by simp) k x hx).trans_eq
    (one_mul _)

variable [PComplete p Λ]

theorem IsPoint.isPoint_evHom (h : IsPoint ι) (χ : Chars G C) : IsPoint (h.evHom χ) := by
  obtain ⟨M, r, h0, h1, H⟩ := h.exists_forall
  obtain ⟨s, -, s1, hs⟩ := exists_ball χ
  refine ⟨M, max r s, le_max_of_le_left h0, max_lt h1 s1, ?_⟩
  rw [maximalIdeal_eq (p := p)]
  exact norm_ev_of_mem (le_max_of_le_left h0) (H _ (le_max_left r s)) (ball_mono (le_max_right r s) hs)

theorem IsPoint.ext {e e' : Iwasawa Λ G →+* A} (h : IsPoint e) (h' : IsPoint e')
    (hA : ∀ a, e (algebraMap Λ _ a) = e' (algebraMap Λ _ a)) (hG : ∀ g, e (of Λ g) = e' (of Λ g)) : e = e' := by
  ext x
  have k (n : ℕ) : ∃ y, e y = e' y ∧ y - x ∈ maximalIdeal _ ^ n := by
    obtain ⟨U, hU⟩ := adicCont_univChar G _ (PComplete.mem_maximalIdeal p Λ) n
    obtain ⟨y, hy, k⟩ := exists_proj_eq U (e.eqLocus e') hA hG (proj U x)
    rw [maximalIdeal_eq (p := p)]
    exact ⟨y, hy, augIdeal_le.2 hU ((ker_proj (p := p) U).le (by simp [k]))⟩
  choose y hy k using k
  have key {e : Iwasawa Λ G →+* A} (h : IsPoint e) : Tendsto (fun n => e (y n)) atTop (𝓝 (e x)) := by
    obtain ⟨M, r, h0, h1, h⟩ := h
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => map_sub e _ _ ▸ h n _ (k n))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul M))
  exact tendsto_nhds_unique ((key h).congr hy) (key h')

theorem IsPoint.ev_twist (h : IsPoint ι) (J : Ideal Λ) [IsAdicComplete J Λ] (hp : (p : Λ) ∈ J) (η : G →* Λˣ) (hη : AdicCont J η)
    (χ₀ : Chars G C) (e : ∀ g, ι (η g) = algebraMap C A (χ₀ g)) (x : Iwasawa Λ G) (χ : Chars G C) :
    ev ι (twist J hp η hη x) χ = ev ι x (χ₀ * χ) :=
  have : IsLocalHom (twist J hp η hη).toRingHom := .of_surjective _ (twist J hp η hη).surjective
  DFunLike.congr_fun (((h.isPoint_evHom χ).comp (twist J hp η hη).toRingHom).ext (h.isPoint_evHom (χ₀ * χ))
    (by simp [ev_algebraMap (p := p)]) (by simp [ev_algebraMap (p := p), ev_of (p := p), h.ev_mul (p := p), e])) x

end ArtinSoluble.L
