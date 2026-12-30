import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.Cohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.LocalizationProetale
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Frobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.ContinuousRoots
section
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace GermRingSpectrum
variable {T : Type} [TopologicalSpace T]
abbrev ev0 (t : T) : C(T, ℂ) →+* ℂ := (ContinuousMap.evalAlgHom ℂ ℂ t : C(T, ℂ) →ₐ[ℂ] ℂ).toRingHom
instance kerIsPrime (t : T) : (RingHom.ker (ev0 t)).IsPrime := RingHom.ker_isPrime _
abbrev gm (t : T) := Localization.AtPrime (RingHom.ker (ev0 t))
def lc (t : T) : Sp (gm t) ⟶ SpecContinuousFunctions T := specMapOfRingHom₂ (algebraMap C(T, ℂ) (gm t))
theorem lc_proEt (t : T) : IsProEt (lc t) := isProEt_localization _
def germEval (t : T) : gm t →+* ℂ :=
  IsLocalization.lift (M := (RingHom.ker (ev0 t)).primeCompl) (S := gm t) (g := ev0 t) fun y =>
    isUnit_iff_ne_zero.2 fun h => y.2 (RingHom.mem_ker.2 h)
theorem germEval_comp_algebraMap (t : T) : (germEval t).comp (algebraMap C(T, ℂ) (gm t)) = ev0 t := IsLocalization.lift_comp _
instance isLocalHom_germEval (t : T) : IsLocalHom (germEval t) := ⟨fun x hx => by
  by_contra hu
  have hm : x ∈ IsLocalRing.maximalIdeal (gm t) := (IsLocalRing.mem_maximalIdeal x).2 hu
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hm
  have hle : Ideal.map (germEval t) (Ideal.map (algebraMap C(T, ℂ) (gm t)) (RingHom.ker (ev0 t))) ≤ ⊥ := by
    rw [Ideal.map_map, germEval_comp_algebraMap, Ideal.map_le_iff_le_comap]
    intro a ha
    simpa [RingHom.mem_ker] using ha
  exact hx.ne_zero (by simpa using hle (Ideal.mem_map_of_mem _ hm))⟩
def rho (t : T) : IsLocalRing.ResidueField (gm t) →+* ℂ := IsLocalRing.ResidueField.lift (germEval t)
theorem rho_comp (t : T) : (rho t).comp (IsLocalRing.residue _) = germEval t :=
  IsLocalRing.ResidueField.lift_comp_residue _
def pt (t : T) : Sp ℂ ⟶ Sp (gm t) := specMapOfRingHom₂ ((rho t).comp (IsLocalRing.residue _))
theorem pt_lc (t : T) : pt t ≫ lc t = evalPoint t := by
  unfold pt lc evalPoint specMapOfRingHom₂
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, rho_comp, germEval_comp_algebraMap]
theorem lc_le (t : T) (p : Sp (gm t)) : ((lc t).base p).asIdeal ≤ RingHom.ker (ev0 t) := by
  intro a ha
  by_contra hn
  have hu : IsUnit (algebraMap C(T, ℂ) (gm t) a) :=
    IsLocalization.map_units (gm t) (⟨a, hn⟩ : (RingHom.ker (ev0 t)).primeCompl)
  change algebraMap C(T, ℂ) (gm t) a ∈ p.asIdeal at ha
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha hu)
variable {Λ : Type} [CommRing Λ]
theorem stalk_zero (t : T) [SH (gm t)] {M : D Λ (SpecContinuousFunctions T)} (hM : Bdd M)
    (h : ∀ n, Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ (lc t)).obj M) n)) : IsZero ((derivedEtalePullback Λ (evalPoint t)).obj M) := by
  have hA : AcycMap Λ (pt t) := acycMap_sh (gm t) (rho t)
  have hN : Bdd ((derivedEtalePullback Λ (lc t)).obj M) := (DerivedArrowOver.cart_isCartesianOfDegree (lc t) M).bdd hM
  refine IsZero.of_iso ?_ ((derivedPullbackCompIso Λ (pt t) (lc t) (evalPoint t) (pt_lc t)).app M).symm
  rw [isZero_iff_hypercohomology]
  intro n
  have hb := hA _ hN n n (by simp)
  exact ⟨fun x y => by
    obtain ⟨x', rfl⟩ := hb.2 x
    obtain ⟨y', rfl⟩ := hb.2 y
    rw [Subsingleton.elim x' y']⟩
end GermRingSpectrum
end UniformisedCohomology
end
end
section
open Polynomial Topology EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace GermRingHenselian
open GermRingSpectrum SimpleRootContinuousBranch
variable {T : Type} [TopologicalSpace T]
theorem gm_zero [CHaus T] (t : T) (f : C(T, ℂ)) (h : ∀ᶠ s in 𝓝 t, f s = 0) :
    algebraMap C(T, ℂ) (gm t) f = 0 := by
  have hU : interior {s | f s = 0} ∈ 𝓝 t := interior_mem_nhds.2 h
  have ht : t ∈ interior {s | f s = 0} := mem_of_mem_nhds hU
  obtain ⟨g, hg0, hg1, -⟩ := exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
    (isClosed_singleton (x := t)) (Set.disjoint_singleton_right.2 fun h => h ht)
  let k : C(T, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hk : k t ≠ 0 := by simp [k, hg1 (Set.mem_singleton t)]
  have hkf : k * f = 0 := by
    ext x
    by_cases hx : x ∈ interior {s | f s = 0}
    · have : f x = 0 := (interior_subset hx : x ∈ {s | f s = 0})
      simp [this]
    · have : g x = 0 := hg0 hx
      simp [k, this]
  refine (IsLocalization.map_eq_zero_iff (RingHom.ker (ev0 t)).primeCompl (gm t) f).2
    ⟨⟨k, fun hm => hk (by simpa [RingHom.mem_ker] using hm)⟩, hkf⟩
theorem gm_surj [CHaus T] (t : T) : Function.Surjective (algebraMap C(T, ℂ) (gm t)) := by
  intro x
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker (ev0 t)).primeCompl x
  have hs : (s : C(T, ℂ)) t ≠ 0 := fun h => s.2 (by simpa [RingHom.mem_ker] using h)
  set ε : ℝ := ‖(s : C(T, ℂ)) t‖ ^ 2 / 2 with hε
  have hε0 : 0 < ε := by have := norm_pos_iff.2 hs; positivity
  let u : C(T, ℂ) := ⟨fun y => star ((s : C(T, ℂ)) y) * (((max (‖(s : C(T, ℂ)) y‖ ^ 2) ε)⁻¹ : ℝ) : ℂ), by
    refine (continuous_star.comp (s : C(T, ℂ)).continuous).mul (Complex.continuous_ofReal.comp ?_)
    refine Continuous.inv₀ (by fun_prop) fun y => (lt_of_lt_of_le hε0 (le_max_right _ _)).ne'⟩
  have hev : ∀ᶠ y in 𝓝 t, ((s : C(T, ℂ)) * u - 1) y = 0 := by
    have hc : Continuous fun y => ‖(s : C(T, ℂ)) y‖ ^ 2 := by fun_prop
    have hlt : ε < ‖(s : C(T, ℂ)) t‖ ^ 2 := by
      have := norm_pos_iff.2 hs
      rw [hε]; nlinarith [pow_pos this 2]
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    have hy0 : ‖(s : C(T, ℂ)) y‖ ^ 2 ≠ 0 := (hε0.trans hy).ne'
    have hne : (s : C(T, ℂ)) y ≠ 0 := fun h => hy0 (by simp [h])
    simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, ContinuousMap.one_apply, u,
      ContinuousMap.coe_mk]
    rw [max_eq_left hy.le, ← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast hy0), sub_self]
  have h1 := gm_zero t _ hev
  rw [map_sub, map_one, map_mul, sub_eq_zero] at h1
  refine ⟨a * u, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, map_mul, mul_assoc, mul_comm (algebraMap _ _ u), h1, mul_one]
theorem germEval_algebraMap (t : T) (f : C(T, ℂ)) : germEval t (algebraMap C(T, ℂ) (gm t) f) = f t :=
  DFunLike.congr_fun (germEval_comp_algebraMap t) f
theorem eval_pi {G : Type} [CommRing G] (π : C(T, ℂ) →+* G) (p : C(T, ℂ)[X]) (a : C(T, ℂ)) :
    (p.map π).eval (π a) = π (p.eval a) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply π a
theorem mem_max (t : T) (x : gm t) : x ∈ IsLocalRing.maximalIdeal (gm t) ↔ germEval t x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra h'
    exact h (isUnit_of_map_unit (germEval t) x (isUnit_iff_ne_zero.2 h'))
  · intro h h'
    exact (h'.map (germEval t)).ne_zero h
theorem gm_sh [CHaus T] (t : T) : SH (gm t) := by
  have hs := gm_surj t
  have hev : ∀ (p : C(T, ℂ)[X]) (a : C(T, ℂ)), germEval t ((p.map (algebraMap C(T, ℂ) (gm t))).eval
      (algebraMap C(T, ℂ) (gm t) a)) = (p.map (evalRingHom₂ t)).eval (a t) := fun p a => by
    rw [eval_pi, germEval_algebraMap, eval_apply]
  have hen : HenselianLocalRing (gm t) := ⟨fun P _ a₀ h₁ h₂ => by
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective _ hs P
    obtain ⟨a, rfl⟩ := hs a₀
    have e1 : (p.map (evalRingHom₂ t)).eval (a t) = 0 := by rw [← hev]; exact (mem_max t _).1 h₁
    have e2 : (derivative (p.map (evalRingHom₂ t))).eval (a t) ≠ 0 := by
      rw [Polynomial.derivative_map, ← hev, ← Polynomial.derivative_map]
      exact (h₂.map (germEval t)).ne_zero
    obtain ⟨f, hf, hz⟩ := cont_root p t (a t) e1 e2
    refine ⟨algebraMap _ _ f, ?_, ?_⟩
    · rw [Polynomial.IsRoot, eval_pi]
      exact gm_zero t _ hz
    · rw [mem_max, map_sub, germEval_algebraMap, germEval_algebraMap, hf, sub_self]⟩
  have hr : Function.Bijective (rho t) := ⟨(rho t).injective, fun c => by
    refine ⟨IsLocalRing.residue _ (algebraMap _ _ (algebraMap ℂ C(T, ℂ) c)), ?_⟩
    have := DFunLike.congr_fun (rho_comp t) (algebraMap _ (gm t) (algebraMap ℂ C(T, ℂ) c))
    refine this.trans ?_
    rw [germEval_algebraMap]; rfl⟩
  have hcl' : IsAlgClosed (IsLocalRing.ResidueField (gm t)) :=
    IsAlgClosed.of_ringEquiv ℂ _ (RingEquiv.ofBijective (rho t) hr).symm
  exact { hen with sep := inferInstance }
end GermRingHenselian
end UniformisedCohomology
end
end
section
open Polynomial Topology EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace InverseSystemSeparation
open GermRingSpectrum GermRingHenselian SimpleRootContinuousBranch
structure Sys (T : Type) [TopologicalSpace T] (I : Type) [Preorder I] (R : I → Type) [∀ i, TopologicalSpace (R i)]
    (π : ∀ i, C(T, R i)) (ρ : ∀ i j, i ≤ j → C(R j, R i)) : Prop where
  surj : ∀ i, Function.Surjective (π i)
  comp : ∀ i j h, (ρ i j h).comp (π j) = π i
  sep : ∀ t t', (∀ i, π i t = π i t') → t = t'
section
variable {T : Type} [TopologicalSpace T] [CHaus T] {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Type} [∀ i, TopologicalSpace (R i)] [∀ i, CHaus (R i)] {π : ∀ i, C(T, R i)}
  {ρ : ∀ i j, i ≤ j → C(R j, R i)}
abbrev up (π : ∀ i, C(T, R i)) (i : I) : C(R i, ℂ) →ₐ[ℂ] C(T, ℂ) := ContinuousMap.compRightAlgHom ℂ ℂ (π i)
theorem up_apply (i : I) (g : C(R i, ℂ)) (t : T) : up π i g t = g (π i t) := rfl
theorem up_mono (S : Sys T I R π ρ) {i j : I} (h : i ≤ j) (g : C(R i, ℂ)) :
    up π j (g.comp (ρ i j h)) = up π i g := by
  ext t
  show g (ρ i j h (π j t)) = g (π i t)
  rw [← S.comp i j h]; rfl
variable (π) in
def FiniteLevelFunctions (S : Sys T I R π ρ) : Subalgebra ℂ C(T, ℂ) where
  carrier := {f | ∃ i, f ∈ Set.range (up π i)}
  mul_mem' := by
    rintro _ _ ⟨i, g, rfl⟩ ⟨j, h, rfl⟩
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨k, g.comp (ρ i k hi) * h.comp (ρ j k hj), by rw [map_mul, up_mono S, up_mono S]⟩
  add_mem' := by
    rintro _ _ ⟨i, g, rfl⟩ ⟨j, h, rfl⟩
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨k, g.comp (ρ i k hi) + h.comp (ρ j k hj), by rw [map_add, up_mono S, up_mono S]⟩
  algebraMap_mem' := fun c => ⟨Classical.arbitrary I, algebraMap ℂ _ c, AlgHom.commutes _ c⟩
theorem mem_Bs_iff_exists_up (S : Sys T I R π ρ) (f : C(T, ℂ)) : f ∈ FiniteLevelFunctions π S ↔ ∃ i g, up π i g = f := Iff.rfl
theorem up_mem (S : Sys T I R π ρ) (i : I) (g : C(R i, ℂ)) : up π i g ∈ FiniteLevelFunctions π S := ⟨i, g, rfl⟩
theorem common (S : Sys T I R π ρ) (a b : FiniteLevelFunctions π S) : ∃ (i : I) (g h : C(R i, ℂ)), up π i g = a.1 ∧ up π i h = b.1 := by
  obtain ⟨i, g, hg⟩ := a.2
  obtain ⟨j, h, hh⟩ := b.2
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  exact ⟨k, g.comp (ρ i k hi), h.comp (ρ j k hj), by rw [up_mono S, hg], by rw [up_mono S, hh]⟩
def nowhereZeroInv {Q : Type} [TopologicalSpace Q] (g : C(Q, ℂ)) (h : ∀ x, g x ≠ 0) : C(Q, ℂ) :=
  ⟨fun x => (g x)⁻¹, g.continuous.inv₀ h⟩
def cj {Q : Type} [TopologicalSpace Q] (g : C(Q, ℂ)) : C(Q, ℂ) :=
  ⟨fun x => star (g x), continuous_star.comp g.continuous⟩
theorem mul_conj_apply_eq_normSq {Q : Type} [TopologicalSpace Q] (g : C(Q, ℂ)) (x : Q) :
    (g * cj g) x = ((‖g x‖ ^ 2 : ℝ) : ℂ) := by
  show g x * star (g x) = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
theorem prime_under (S : Sys T I R π ρ) (P : PrimeSpectrum (FiniteLevelFunctions π S)) :
    ∃ t : T, ∀ a ∈ P.asIdeal, a.1 t = 0 := by
  let Zs : P.asIdeal → Set T := fun a => {t | a.1.1 t = 0}
  have hc : ∀ a, IsClosed (Zs a) := fun a => isClosed_eq a.1.1.continuous continuous_const
  have hsq : ∀ a : FiniteLevelFunctions π S, ∃ b : FiniteLevelFunctions π S, ∃ c : FiniteLevelFunctions π S, b = a * c ∧ ∀ t, b.1 t = ((‖a.1 t‖ ^ 2 : ℝ) : ℂ) := by
    rintro ⟨_, i, g, rfl⟩
    refine ⟨_, ⟨_, up_mem S i (cj g)⟩, rfl, fun t => ?_⟩
    exact mul_conj_apply_eq_normSq g (π i t)
  have hne : ∀ a : P.asIdeal, (Zs a).Nonempty := by
    rintro ⟨⟨_, i, g, rfl⟩, ha⟩
    by_contra hn
    have h0 : ∀ x, g x ≠ 0 := fun x h => by
      obtain ⟨t, rfl⟩ := S.surj i x
      exact hn ⟨t, h⟩
    refine P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha ?_)
    refine IsUnit.of_mul_eq_one (⟨_, up_mem S i (nowhereZeroInv g h0)⟩ : FiniteLevelFunctions π S) (Subtype.ext ?_)
    show up π i g * up π i (nowhereZeroInv g h0) = 1
    rw [← map_mul, ← map_one (up π i)]
    congr 1
    ext x
    exact mul_inv_cancel₀ (h0 x)
  have hdir : ∀ a b : P.asIdeal, ∃ c : P.asIdeal, Zs c ⊆ Zs a ∩ Zs b := by
    intro a b
    obtain ⟨a', c₁, e₁, h₁⟩ := hsq a.1
    obtain ⟨b', c₂, e₂, h₂⟩ := hsq b.1
    have ma : a' ∈ P.asIdeal := e₁ ▸ Ideal.mul_mem_right _ _ a.2
    have mb : b' ∈ P.asIdeal := e₂ ▸ Ideal.mul_mem_right _ _ b.2
    refine ⟨⟨a' + b', add_mem ma mb⟩, fun t ht => ?_⟩
    have e : ((‖a.1.1 t‖ ^ 2 + ‖b.1.1 t‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have : (a' + b').1 t = 0 := ht
      rw [show (a' + b').1 t = a'.1 t + b'.1 t from rfl, h₁, h₂] at this
      exact_mod_cast this
    have e' : ‖a.1.1 t‖ ^ 2 + ‖b.1.1 t‖ ^ 2 = 0 := by exact_mod_cast e
    have p1 : ‖a.1.1 t‖ = 0 := by nlinarith [sq_nonneg ‖a.1.1 t‖, sq_nonneg ‖b.1.1 t‖, norm_nonneg (a.1.1 t)]
    have p2 : ‖b.1.1 t‖ = 0 := by nlinarith [sq_nonneg ‖a.1.1 t‖, sq_nonneg ‖b.1.1 t‖, norm_nonneg (b.1.1 t)]
    exact ⟨norm_eq_zero.1 p1, norm_eq_zero.1 p2⟩
  have hd : Directed (· ⊇ ·) Zs := fun a b => by
    obtain ⟨c, hc'⟩ := hdir a b
    exact ⟨c, hc'.trans Set.inter_subset_left, hc'.trans Set.inter_subset_right⟩
  have : Nonempty P.asIdeal := ⟨⟨0, zero_mem _⟩⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Zs hd hne
    (fun a => (hc a).isCompact) hc
  exact ⟨t, fun a ha => Set.mem_iInter.1 ht ⟨a, ha⟩⟩
theorem level_sep (S : Sys T I R π ρ) (t : T) (U : Set T) (hU : U ∈ 𝓝 t) :
    ∃ i : I, ∀ s, s ∉ interior U → π i s ≠ π i t := by
  let W : Set T := (interior U)ᶜ
  have hW : IsCompact W := isOpen_interior.isClosed_compl.isCompact
  let V : I → Set T := fun i => {s | π i s ≠ π i t}
  have hV : ∀ i, IsOpen (V i) := fun i => isOpen_ne_fun (π i).continuous continuous_const
  have hmono : ∀ i j, i ≤ j → V i ⊆ V j := fun i j h s hs e => hs (by
    have := congrArg (ρ i j h) e
    have c1 := DFunLike.congr_fun (S.comp i j h) s
    have c2 := DFunLike.congr_fun (S.comp i j h) t
    simp only [ContinuousMap.comp_apply] at c1 c2
    rwa [c1, c2] at this)
  have hdir : Directed (· ⊆ ·) V := fun i j => by
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨k, hmono _ _ hi, hmono _ _ hj⟩
  have hcov : W ⊆ ⋃ i, V i := fun s hs => by
    have hst : s ≠ t := fun e => hs (e ▸ mem_interior_iff_mem_nhds.2 hU)
    by_contra hn
    simp only [Set.mem_iUnion, not_exists, V, Set.mem_ofPred_eq, not_not] at hn
    exact hst (S.sep _ _ hn)
  obtain ⟨i, hi⟩ := hW.elim_directed_cover V hV hcov hdir
  exact ⟨i, fun s hs => hi hs⟩
theorem sep_ab (S : Sys T I R π ρ) (t : T) (U : Set T) (hU : U ∈ 𝓝 t) :
    ∃ (i : I) (a b : C(R i, ℂ)), a * b = 0 ∧ a (π i t) ≠ 0 ∧ ∀ s, s ∉ U → b (π i s) ≠ 0 := by
  obtain ⟨i, hi⟩ := level_sep S t U hU
  have hUc : IsClosed (interior U)ᶜ := isOpen_interior.isClosed_compl
  let D : Set (R i) := π i '' (interior U)ᶜ
  have hD : IsClosed D := (hUc.isCompact.image (π i).continuous).isClosed
  have hr : π i t ∉ D := by
    rintro ⟨s, hs, e⟩
    exact hi s hs e
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hD (isClosed_singleton (x := π i t))
    (Set.disjoint_singleton_right.2 hr)
  let a : C(R i, ℂ) := ⟨fun x => ((max (u x - 1 / 2) 0 : ℝ) : ℂ), by fun_prop⟩
  let b : C(R i, ℂ) := ⟨fun x => ((max (1 / 2 - u x) 0 : ℝ) : ℂ), by fun_prop⟩
  refine ⟨i, a, b, ?_, ?_, fun s hs => ?_⟩
  · ext x
    show ((max (u x - 1 / 2) 0 : ℝ) : ℂ) * ((max (1 / 2 - u x) 0 : ℝ) : ℂ) = 0
    rcases le_total (u x) (1 / 2) with h | h
    · rw [max_eq_right (by linarith : u x - 1 / 2 ≤ 0)]; simp
    · rw [max_eq_right (by linarith : 1 / 2 - u x ≤ 0)]; simp
  · have : u (π i t) = 1 := hu1 (Set.mem_singleton _)
    show ((max (u (π i t) - 1 / 2) 0 : ℝ) : ℂ) ≠ 0
    rw [this, max_eq_left (by norm_num)]
    norm_num
  · have : u (π i s) = 0 := hu0 ⟨s, fun h => hs (interior_subset h), rfl⟩
    show ((max (1 / 2 - u (π i s)) 0 : ℝ) : ℂ) ≠ 0
    rw [this, max_eq_left (by norm_num)]
    norm_num
end
end InverseSystemSeparation
end UniformisedCohomology
end
end
section
open Polynomial Topology EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace PointLocalRingStrictlyHenselian
variable {A : Type} [CommRing A] (e : A →+* ℂ)
instance kerPrime : (RingHom.ker e).IsPrime := RingHom.ker_isPrime _
abbrev PointLocalRing := Localization.AtPrime (RingHom.ker e)
def localRingEval : PointLocalRing e →+* ℂ :=
  IsLocalization.lift (M := (RingHom.ker e).primeCompl) (S := PointLocalRing e) (g := e) fun y =>
    isUnit_iff_ne_zero.2 fun h => y.2 (RingHom.mem_ker.2 h)
theorem evl_comp_algebraMap : (localRingEval e).comp (algebraMap A (PointLocalRing e)) = e := IsLocalization.lift_comp _
theorem evl_algebraMap (a : A) : localRingEval e (algebraMap A (PointLocalRing e) a) = e a := DFunLike.congr_fun (evl_comp_algebraMap e) a
instance isLocalHom_evl : IsLocalHom (localRingEval e) := ⟨fun x hx => by
  by_contra hu
  have hm : x ∈ IsLocalRing.maximalIdeal (PointLocalRing e) := (IsLocalRing.mem_maximalIdeal x).2 hu
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at hm
  have hle : Ideal.map (localRingEval e) (Ideal.map (algebraMap A (PointLocalRing e)) (RingHom.ker e)) ≤ ⊥ := by
    rw [Ideal.map_map, evl_comp_algebraMap, Ideal.map_le_iff_le_comap]
    intro a ha
    simpa [RingHom.mem_ker] using ha
  exact hx.ne_zero (by simpa using hle (Ideal.mem_map_of_mem _ hm))⟩
def rhoL : IsLocalRing.ResidueField (PointLocalRing e) →+* ℂ := IsLocalRing.ResidueField.lift (localRingEval e)
theorem residueFieldToComplex_comp_residue : (rhoL e).comp (IsLocalRing.residue _) = localRingEval e :=
  IsLocalRing.ResidueField.lift_comp_residue _
theorem mem_max (x : PointLocalRing e) : x ∈ IsLocalRing.maximalIdeal (PointLocalRing e) ↔ localRingEval e x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra h'
    exact h (isUnit_of_map_unit (localRingEval e) x (isUnit_iff_ne_zero.2 h'))
  · intro h h'
    exact (h'.map (localRingEval e)).ne_zero h
theorem eval_pi {G : Type} [CommRing G] (π : A →+* G) (p : A[X]) (a : A) :
    (p.map π).eval (π a) = π (p.eval a) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply π a
theorem sh_of (hsur : Function.Surjective e) (hl : Function.Surjective (algebraMap A (PointLocalRing e)))
    (hroot : ∀ (p : A[X]) (a : A), (p.map e).eval (e a) = 0 → (derivative (p.map e)).eval (e a) ≠ 0 →
      ∃ f : A, e f = e a ∧ algebraMap A (PointLocalRing e) (p.eval f) = 0) : SH (PointLocalRing e) := by
  have hev : ∀ (p : A[X]) (a : A), localRingEval e ((p.map (algebraMap A (PointLocalRing e))).eval (algebraMap A (PointLocalRing e) a)) =
      (p.map e).eval (e a) := fun p a => by
    rw [eval_pi, evl_algebraMap, ← eval_pi]
  have hen : HenselianLocalRing (PointLocalRing e) := ⟨fun P _ a₀ h₁ h₂ => by
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective _ hl P
    obtain ⟨a, rfl⟩ := hl a₀
    have e1 : (p.map e).eval (e a) = 0 := by rw [← hev]; exact (mem_max e _).1 h₁
    have e2 : (derivative (p.map e)).eval (e a) ≠ 0 := by
      rw [Polynomial.derivative_map, ← hev, ← Polynomial.derivative_map]
      exact (h₂.map (localRingEval e)).ne_zero
    obtain ⟨f, hf, hz⟩ := hroot p a e1 e2
    refine ⟨algebraMap _ _ f, ?_, ?_⟩
    · rw [Polynomial.IsRoot, eval_pi]
      exact hz
    · rw [mem_max, map_sub, evl_algebraMap, evl_algebraMap, hf, sub_self]⟩
  have hr : Function.Bijective (rhoL e) := ⟨(rhoL e).injective, fun c => by
    obtain ⟨a, rfl⟩ := hsur c
    refine ⟨IsLocalRing.residue _ (algebraMap _ _ a), ?_⟩
    have := DFunLike.congr_fun (residueFieldToComplex_comp_residue e) (algebraMap _ (PointLocalRing e) a)
    exact this.trans (evl_algebraMap e a)⟩
  have hcl' : IsAlgClosed (IsLocalRing.ResidueField (PointLocalRing e)) :=
    IsAlgClosed.of_ringEquiv ℂ _ (RingEquiv.ofBijective (rhoL e) hr).symm
  exact { hen with sep := inferInstance }
end PointLocalRingStrictlyHenselian
namespace LimitLocalizationHenselian
open InverseSystemSeparation PointLocalRingStrictlyHenselian GermRingSpectrum SimpleRootContinuousBranch
variable {T : Type} [TopologicalSpace T] [CHaus T] {I : Type} [Preorder I] [IsDirectedOrder I] [Nonempty I]
  {R : I → Type} [∀ i, TopologicalSpace (R i)] [∀ i, CHaus (R i)] {π : ∀ i, C(T, R i)}
  {ρ : ∀ i j, i ≤ j → C(R j, R i)} (S : Sys T I R π ρ)
abbrev al : FiniteLevelFunctions π S →+* C(T, ℂ) := (FiniteLevelFunctions π S).val.toRingHom
abbrev eB (t : T) : FiniteLevelFunctions π S →+* ℂ := (ev0 t).comp (al S)
theorem eB_apply_eq_val (t : T) (b : FiniteLevelFunctions π S) : eB S t b = b.1 t := rfl
theorem eB_surjective (t : T) : Function.Surjective (eB S t) := fun c =>
  ⟨algebraMap ℂ (FiniteLevelFunctions π S) c, rfl⟩
theorem sep (t : T) (U : Set T) (hU : U ∈ 𝓝 t) : ∃ a b : FiniteLevelFunctions π S, a * b = 0 ∧ al S a t ≠ 0 ∧
    ∀ s, s ∉ U → al S b s ≠ 0 := by
  obtain ⟨i, a, b, h, ha, hb⟩ := sep_ab S t U hU
  refine ⟨⟨_, up_mem S i a⟩, ⟨_, up_mem S i b⟩, Subtype.ext ?_, ha, hb⟩
  show up π i a * up π i b = 0
  rw [← map_mul, h, map_zero]
theorem germ_eq_zero_of_eventually_eq_zero (t : T) (b : FiniteLevelFunctions π S) (h : ∀ᶠ s in 𝓝 t, b.1 s = 0) : algebraMap _ (PointLocalRing (eB S t)) b = 0 := by
  obtain ⟨a, c, hac, ha, hc⟩ := sep S t _ h
  refine (IsLocalization.map_eq_zero_iff (RingHom.ker (eB S t)).primeCompl _ b).2
    ⟨⟨a, fun hm => ha (show eB S t a = 0 from hm)⟩, Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
  show a.1 x * b.1 x = 0
  by_cases hx : b.1 x = 0
  · rw [hx, mul_zero]
  · have h1 : a.1 x * c.1 x = 0 := DFunLike.congr_fun (congrArg Subtype.val hac) x
    rw [(mul_eq_zero.1 h1).resolve_right (hc x hx), zero_mul]
theorem inv_near {Q : Type} [TopologicalSpace Q] (h : C(Q, ℂ)) (r : Q) (hr : h r ≠ 0) :
    ∃ u : C(Q, ℂ), ∀ᶠ y in 𝓝 r, (h * u) y = 1 := by
  set ε : ℝ := ‖h r‖ ^ 2 / 2 with hε
  have hε0 : 0 < ε := by have := norm_pos_iff.2 hr; positivity
  let u : C(Q, ℂ) := ⟨fun y => star (h y) * (((max (‖h y‖ ^ 2) ε)⁻¹ : ℝ) : ℂ), by
    refine (continuous_star.comp h.continuous).mul (Complex.continuous_ofReal.comp ?_)
    refine Continuous.inv₀ (by fun_prop) fun y => (lt_of_lt_of_le hε0 (le_max_right _ _)).ne'⟩
  refine ⟨u, ?_⟩
  have hc : Continuous fun y => ‖h y‖ ^ 2 := by fun_prop
  have hlt : ε < ‖h r‖ ^ 2 := by
    have := norm_pos_iff.2 hr
    rw [hε]; nlinarith [pow_pos this 2]
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
  have hy0 : ‖h y‖ ^ 2 ≠ 0 := (hε0.trans hy).ne'
  simp only [ContinuousMap.mul_apply, u, ContinuousMap.coe_mk]
  rw [max_eq_left hy.le, ← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rw [mul_inv_cancel₀ (by exact_mod_cast hy0)]
theorem algebraMap_germ_surjective (t : T) : Function.Surjective (algebraMap (FiniteLevelFunctions π S) (PointLocalRing (eB S t))) := by
  intro x
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (RingHom.ker (eB S t)).primeCompl x
  obtain ⟨⟨_, i, h, rfl⟩, hs⟩ := s
  have hs' : h (π i t) ≠ 0 := fun e => hs (show eB S t _ = 0 from e)
  obtain ⟨u, hu⟩ := inv_near h (π i t) hs'
  let v : FiniteLevelFunctions π S := ⟨_, up_mem S i u⟩
  have h1 := germ_eq_zero_of_eventually_eq_zero S t (⟨_, up_mem S i h⟩ * v - 1) (by
    filter_upwards [(π i).continuous.continuousAt.eventually hu] with y hy
    show h (π i y) * u (π i y) - 1 = 0
    rw [sub_eq_zero]; exact hy)
  rw [RingHom.map_sub, RingHom.map_one, RingHom.map_mul, sub_eq_zero] at h1
  refine ⟨a * v, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, RingHom.map_mul, mul_assoc, mul_comm (algebraMap _ _ v), h1, mul_one]
def upB (i : I) : C(R i, ℂ) →+* FiniteLevelFunctions π S := (up π i).toRingHom.codRestrict (FiniteLevelFunctions π S).toSubsemiring fun g => up_mem S i g
theorem coe_upB (i : I) (g : C(R i, ℂ)) : (upB S i g).1 = up π i g := rfl
theorem upB_comp_transition {i j : I} (h : i ≤ j) : (upB S j).comp (ContinuousMap.compRightAlgHom ℂ ℂ (ρ i j h)).toRingHom = upB S i := by
  ext g : 1
  exact Subtype.ext (up_mono S h g)
theorem lift_poly (p : (FiniteLevelFunctions π S)[X]) : ∃ (i : I) (F : C(R i, ℂ)[X]), F.map (upB S i) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨i, F, rfl⟩ := hp
    obtain ⟨j, G, rfl⟩ := hq
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    refine ⟨k, F.map (ContinuousMap.compRightAlgHom ℂ ℂ (ρ i k hi)).toRingHom +
      G.map (ContinuousMap.compRightAlgHom ℂ ℂ (ρ j k hj)).toRingHom, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_map, Polynomial.map_map, upB_comp_transition, upB_comp_transition]
  | monomial n a =>
    obtain ⟨_, i, g, rfl⟩ := a
    exact ⟨i, monomial n g, by rw [Polynomial.map_monomial]; rfl⟩
theorem root (t : T) (p : (FiniteLevelFunctions π S)[X]) (a : FiniteLevelFunctions π S) (h₀ : (p.map (eB S t)).eval (eB S t a) = 0)
    (h₁ : (derivative (p.map (eB S t))).eval (eB S t a) ≠ 0) :
    ∃ f, eB S t f = eB S t a ∧ algebraMap _ (PointLocalRing (eB S t)) (p.eval f) = 0 := by
  obtain ⟨i, F, rfl⟩ := lift_poly S p
  obtain ⟨j, g, hg⟩ := a.2
  obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
  set F' := F.map (ContinuousMap.compRightAlgHom ℂ ℂ (ρ i k hi)).toRingHom with hF'
  set g' := g.comp (ρ j k hj) with hg'
  have e0 : F.map (upB S i) = F'.map (upB S k) := by
    rw [hF', Polynomial.map_map, upB_comp_transition]
  have e1 : (eB S t).comp (upB S k) = evalRingHom₂ (π k t) := rfl
  have ea : eB S t a = g' (π k t) := by
    show a.1 t = _
    rw [← hg, ← up_mono S hj]; rfl
  rw [e0, Polynomial.map_map, e1, ea] at h₀ h₁
  obtain ⟨f, hf, hz⟩ := cont_root F' (π k t) _ h₀ h₁
  refine ⟨upB S k f, ?_, ?_⟩
  · rw [ea, ← hf]; rfl
  · rw [e0, PointLocalRingStrictlyHenselian.eval_pi]
    apply germ_eq_zero_of_eventually_eq_zero
    filter_upwards [(π k).continuous.continuousAt.eventually hz] with y hy
    exact hy
theorem strictlyHenselian_localization_eB (t : T) : SH (PointLocalRing (eB S t)) := sh_of _ (eB_surjective S t) (algebraMap_germ_surjective S t) (root S t)
end LimitLocalizationHenselian
end UniformisedCohomology
end
end
section
open Polynomial Topology EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
namespace IdempotentClopenBasis
open ContinuousPolynomialRoots
variable {T : Type} [TopologicalSpace T]

theorem eval_pi {G : Type} [CommRing G] (π : C(T, ℂ) →+* G) (p : C(T, ℂ)[X]) (a : C(T, ℂ)) :
    (p.map π).eval (π a) = π (p.eval a) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply π a

theorem germ_sh (t : T) (hcl : ∀ U ∈ 𝓝 t, ∃ W : Set T, IsClopen W ∧ t ∈ W ∧ W ⊆ U) {G : Type} [CommRing G]
    (π : C(T, ℂ) →+* G) (ρ : G →+* ℂ) (hρ : ∀ f, ρ (π f) = f t) (hs : Function.Surjective π)
    (hu : ∀ f : C(T, ℂ), f t ≠ 0 → IsUnit (π f)) (hz : ∀ f : C(T, ℂ), (∀ᶠ s in 𝓝 t, f s = 0) → π f = 0) :
    ∃ _ : IsLocalHom ρ, SH G := by
  have lh : IsLocalHom ρ := ⟨fun x hx => by
    obtain ⟨f, rfl⟩ := hs x
    exact hu f (by rw [← hρ]; exact hx.ne_zero)⟩
  have loc : IsLocalRing G := ρ.domain_isLocalRing
  have hm : ∀ x, x ∈ IsLocalRing.maximalIdeal G ↔ ρ x = 0 := fun x => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h
      by_contra h'
      exact h (isUnit_of_map_unit ρ x (isUnit_iff_ne_zero.2 h'))
    · intro h h'
      exact (h'.map ρ).ne_zero h
  have hen : HenselianLocalRing G := ⟨fun P _ a₀ h₁ h₂ => by
    obtain ⟨p, rfl⟩ := Polynomial.map_surjective π hs P
    obtain ⟨a, rfl⟩ := hs a₀
    have e1 : polyAt p t (a t) = 0 := by
      rw [← eval_apply_eq_polyAt, ← hρ, ← eval_pi]
      exact (hm _).1 h₁
    have e2 : polyAt (derivative p) t (a t) ≠ 0 := by
      rw [← eval_apply_eq_polyAt, ← hρ, ← eval_pi, ← Polynomial.derivative_map]
      exact (h₂.map ρ).ne_zero
    obtain ⟨f, hf, hev⟩ := exists_root t hcl p (a t) e1 e2
    refine ⟨π f, ?_, ?_⟩
    · rw [Polynomial.IsRoot, eval_pi]
      exact hz _ hev
    · rw [hm, map_sub, hρ, hρ, hf, sub_self]⟩
  let r : IsLocalRing.ResidueField G →+* ℂ := IsLocalRing.ResidueField.lift ρ
  have hr : Function.Bijective r := ⟨r.injective, fun c => by
    refine ⟨IsLocalRing.residue G (π (algebraMap ℂ C(T, ℂ) c)), ?_⟩
    change ρ _ = c
    rw [hρ]; rfl⟩
  have hcl' : IsAlgClosed (IsLocalRing.ResidueField G) :=
    IsAlgClosed.of_ringEquiv ℂ _ (RingEquiv.ofBijective r hr).symm
  exact ⟨lh, { hen with sep := inferInstance }⟩

variable {Λ : Type} [CommRing Λ]

theorem acyc_local {G : Type} [CommRing G] [SH G] (ρ : G →+* ℂ) [IsLocalHom ρ] : AcycMap Λ (specMapOfRingHom₂ ρ) := by
  have := acycMap_sh (Λ := Λ) G (IsLocalRing.ResidueField.lift ρ)
  rwa [IsLocalRing.ResidueField.lift_comp_residue] at this

variable {R : Type} [CommRing R] [Algebra ℂ R] (α : R →ₐ[ℂ] C(T, ℂ))

theorem val_aeval (b : R) (g : ℂ[X]) (s : T) : α (aeval b g) s = g.eval (α b s) := by
  have h := Polynomial.aeval_algHom_apply ((ContinuousMap.evalAlgHom ℂ ℂ s).comp α) b g
  simpa using h.symm

theorem exists_idem_sep [Algebra.IsIntegral ℂ R] (b : R) (t s : T) (h : α b t ≠ α b s) :
    ∃ e : R, IsIdempotentElem e ∧ α e t = 1 ∧ α e s = 0 := by
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) b
  have hp' : aeval b p = 0 := by rw [aeval_def]; exact hp
  have hr : ∀ s, p.eval (α b s) = 0 := fun s => by rw [← val_aeval, hp']; simp
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hm.ne_zero (α b t)
  set u : ℂ[X] := (X - C (α b t)) ^ p.rootMultiplicity (α b t) with hu
  have hqc : q.eval (α b t) ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  have huc : u.eval (α b t) = 0 := by
    have := hr t
    rw [hq, eval_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hqc
  obtain ⟨a, d, had⟩ : IsCoprime u q :=
    ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 hnd).pow_left
  refine ⟨aeval b (d * q), ?_, ?_, ?_⟩
  · have e : d * q * (d * q) = d * q - d * a * p := by
      have : d * q = 1 - a * u := by rw [← had]; ring
      rw [hq]
      linear_combination (d * q) * this
    show _ * _ = _
    rw [← map_mul, e, map_sub, map_mul _ (d * a), hp', mul_zero, sub_zero]
  · rw [val_aeval, eval_mul]
    have := congrArg (eval (α b t)) had
    rw [eval_add, eval_mul, eval_mul, huc, eval_one, mul_zero, zero_add] at this
    exact this
  · rw [val_aeval, eval_mul]
    have h1 := hr s
    rw [hq, eval_mul] at h1
    have h2 : u.eval (α b s) ≠ 0 := by
      rw [hu, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.2 h.symm)
    rw [(mul_eq_zero.1 h1).resolve_left h2, mul_zero]

theorem val_idem {e : R} (he : IsIdempotentElem e) (s : T) : α e s = 0 ∨ α e s = 1 := by
  have : IsIdempotentElem (α e s) := by
    have := he.map ((ContinuousMap.evalAlgHom ℂ ℂ s).comp α)
    simpa using this
  exact IsIdempotentElem.iff_eq_zero_or_one.1 this

theorem exists_idem [Algebra.IsIntegral ℂ R] [CompactSpace T] [T2Space T] (hsep : ∀ t s : T, t ≠ s → ∃ b, α b t ≠ α b s)
    (t : T) (U : Set T) (hU : U ∈ 𝓝 t) : ∃ e : R, IsIdempotentElem e ∧ α e t = 1 ∧ ∀ s ∉ U, α e s = 0 := by
  have hK : IsCompact (interior U)ᶜ := isOpen_interior.isClosed_compl.isCompact
  have key : ∃ e : R, IsIdempotentElem e ∧ α e t = 1 ∧ ∀ s ∈ (interior U)ᶜ, α e s = 0 := by
    refine hK.induction_on (p := fun A => ∃ e : R, IsIdempotentElem e ∧ α e t = 1 ∧ ∀ s ∈ A, α e s = 0)
      ⟨1, .one, by simp, by simp⟩ (fun A B hAB ⟨e, h1, h2, h3⟩ => ⟨e, h1, h2, fun s hs => h3 s (hAB hs)⟩)
      (fun A B ⟨e, h1, h2, h3⟩ ⟨e', h1', h2', h3'⟩ => ⟨e * e', h1.mul h1', by simp [h2, h2'], ?_⟩) ?_
    · rintro s (hs | hs)
      · simp [h3 s hs]
      · simp [h3' s hs]
    · intro x hx
      have hne : t ≠ x := fun h => hx (h ▸ mem_interior_iff_mem_nhds.2 hU)
      obtain ⟨b, hb⟩ := hsep t x hne
      obtain ⟨e, h1, h2, h3⟩ := exists_idem_sep α b t x hb
      refine ⟨{s | ‖α e s‖ < 1}, ?_, e, h1, h2, fun s hs => ?_⟩
      · refine mem_nhdsWithin_of_mem_nhds ((isOpen_lt (α e).continuous.norm continuous_const).mem_nhds ?_)
        simp [h3]
      · rcases val_idem α h1 s with h | h
        · exact h
        · simp [h] at hs
  obtain ⟨e, h1, h2, h3⟩ := key
  exact ⟨e, h1, h2, fun s hs => h3 s fun h => hs (interior_subset h)⟩

theorem clopen_basis [Algebra.IsIntegral ℂ R] [CompactSpace T] [T2Space T] (hsep : ∀ t s : T, t ≠ s → ∃ b, α b t ≠ α b s)
    (t : T) (U : Set T) (hU : U ∈ 𝓝 t) : ∃ W : Set T, IsClopen W ∧ t ∈ W ∧ W ⊆ U := by
  obtain ⟨e, h1, h2, h3⟩ := exists_idem α hsep t U hU
  refine ⟨{s | α e s = 1}, ⟨isClosed_eq (α e).continuous continuous_const, ?_⟩, h2, fun s hs => ?_⟩
  · have : {s | α e s = 1} = {s | α e s = 0}ᶜ := by
      ext s
      rcases val_idem α h1 s with h | h <;> simp [h]
    rw [this]
    exact (isClosed_eq (α e).continuous continuous_const).isOpen_compl
  · by_contra hn
    have h4 := h3 s hn
    have h5 : α e s = 1 := hs
    rw [h4] at h5
    exact zero_ne_one h5
end IdempotentClopenBasis
end UniformisedCohomology
end
end
