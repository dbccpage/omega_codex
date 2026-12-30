import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Halves.BanachBoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Boundary.SpectralNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicSections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.AdaptedLiftMap.BoundedSeries
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineNaturality
open Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R S G C A Λ n : Type} [Fintype n] [DecidableEq n] {c c' : ℕ}
  [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [Nontrivial R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] [Nontrivial S] (odd : p ≠ 2)
include odd

variable (n) in
theorem exists_near_and_centre_eq {P : weil K → Prop} (h : ∀ᶠ w in 𝓝 1, P w) : ∃ U : InertiaSubgroupWithElement K, ∀ c', ∃ c,
    ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [Nontrivial R] {δ : Kˣ →ₜ* Rˣ}, Strict c δ →
    ∀ (r : weil K → Matrix n n R) {ρ : ContinuousWeilRep K R n}, (∀ w, P w → ∀ i j, ‖(r w - 1) i j‖ ≤ ‖(p : R)‖) →
      (∀ w, ρ w = (δ (recip w) : R) • r w) → ∃ T, U.Near c' T ρ ∧ U.centre T = StrictBoundaryNorm.ctr δ := by
  obtain ⟨U, hU, N, hN, e⟩ := StrictBoundaryNorm.exists_tip_inertia_recip_mem_prin h
  obtain ⟨q, hq, k⟩ := StrictBoundaryNorm.scale_pow p hN
  refine ⟨U, fun c => ⟨max q (q * c), fun {R _ _ _ _ δ} h r ρ small eq => ?_⟩⟩
  have := Coef.ultra p (R := R)
  have := Coef.complete p (R := R)
  replace k := k (x := (δ (StrictBoundaryNorm.gen K) : R)) h.scale (h.mono (le_max_left ..)).prime
  replace h := h.mono (le_max_right ..)
  rw [← Units.val_pow_eq_pow_val, ← map_pow, ← e, ← StrictBoundaryNorm.tOf_eq] at k
  have key (w : weil K) (m : w.1 ∈ inertia U.L) (le : ‖(δ (recip w) : R) - 1‖ ≤ 1) (i j) :
      ‖(ρ w - (δ (recip w) : R) • 1 : Matrix n n R) i j‖ ≤ ‖tOf δ‖ ^ (q * c) := by
    have := (small w (hU w m).1 i j).trans h.prime
    refine Pow.add_le ((norm_mul_le_of_le le this).trans_eq (one_mul _)) this ?_
    simp only [eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨_, ⟨k.1, ?_, fun w a b i j => ?_, ?_⟩, ?_⟩
  · rw [k.2, ← pow_mul]; exact h.prime
  · have := h.ker _ (hU w a).2 (by rw [← StrictBoundaryNorm.cyc_eq (mem_inertia.1 a).2, b]; rfl)
    rw [k.2, ← pow_mul]
    refine Pow.add_le (y := ((δ (recip w) : R) - 1) * (1 : Matrix n n R) i j) (key w a (this.trans (pow_le_one₀ (norm_nonneg _) h.scale.lt.le)) i j) ?_ ?_
    · rw [Matrix.one_apply]; split_ifs <;> simp [this]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [k.2, ← pow_mul, add_sub_cancel]; exact key _ U.mem k.1.lt.le
  rw [InertiaSubgroupWithElement.centre, k.2, StrictBoundaryNorm.centre_pow, PadicInt.norm_def, PadicInt.coe_sub, StrictBoundaryNorm.cyc_eq (mem_inertia.1 U.mem).2, e, Units.val_pow_eq_pow_val,
    map_pow, StrictBoundaryNorm.norm_gen, ← pow_mul, PadicInt.coe_one, StrictBoundaryNorm.norm_pow_sub odd, Nat.cast_mul, mul_right_comm, norm_mul, mul_assoc, hq, mul_one, StrictBoundaryNorm.ctr]

theorem at_centre_of_strict {δ : Kˣ →ₜ* Rˣ} (h : Strict c δ) : BlockBoundary.HasCentre₂ ⟨δ⟩ (StrictBoundaryNorm.ctr δ) :=
  have pos := norm_pos_iff.2 h.scale.unit.ne_zero
  ⟨_, pos, h.scale.lt, by rw [BlockBoundary.size_gen odd]; rfl, BlockBoundary.grows_scale (A := ⟨δ⟩) h.scale pos⟩

theorem map_pos {δ : Kˣ →ₜ* Rˣ} {η : Kˣ →ₜ* Sˣ} (a : Strict c δ) (b : Strict c' η) {f} (s : Spec f δ η) {ρ : ContinuousWeilRep K R n} {ρ'} (k : Over f ρ ρ')
    {x t} (h : x ∈ pos ρ (StrictBoundaryNorm.ctr δ) t) [HasQuad K] : k.map x ∈ pos ρ' (StrictBoundaryNorm.ctr η) t := by
  obtain ⟨M, -, le⟩ := (at_centre_of_strict odd a).holder (f := f) (at_centre_of_strict odd b) s.hom.cont (BlockBoundary.map_tOf s)
  simpa using k.map_pos le h

variable [CommGroup G] [TopologicalSpace G] [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [Algebra (Unr p) A] [Coef p A] [NormedAlgebra C A] [NormOneClass A] {E : Edge p G} {φ : Kˣ →ₜ* G}

set_option linter.unusedSectionVars false in
omit odd in
variable (A) in
theorem strict_push {χ : Kˣ →ₜ* Cˣ} (h : Strict c χ) :
    Strict c (push _ (continuous_algebraMap C A) χ) ∧ StrictBoundaryNorm.ctr (push _ (continuous_algebraMap C A) χ) = StrictBoundaryNorm.ctr χ := by
  have e (u) : (push _ (continuous_algebraMap C A) χ u : A) - 1 = algebraMap C A (χ u - 1) := by simp
  have t : tOf (push _ (continuous_algebraMap C A) χ) = algebraMap C A (tOf χ) := e _
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [StrictBoundaryNorm.ctr, t, e, norm_algebraMap']
  · exact StrictBoundaryNorm.scale_algebraMap A (norm_pos_iff.2 h.scale.unit.ne_zero) h.scale.lt
  · rw [← map_natCast (algebraMap C A), norm_algebraMap']; exact h.prime
  · exact h.ker

variable (C) (h : IsLocal E φ)
include h

theorem eventually_near_centre_eq (ρ : ContinuousWeilRep K A n) : ∃ U : InertiaSubgroupWithElement K, ∀ c, ∀ᶠ χ : Chars G C in E.near C, ∀ ρ' : ContinuousWeilRep K A n,
    (∀ w, ρ' w = (χ (φ (recip w)) : C) • ρ w) → ∃ T, U.Near c T ρ' ∧ U.centre T = StrictBoundaryNorm.ctr (χ.comp φ) := by
  have := NormOneClass.nontrivial (G := A)
  have p0 : (p : A) ≠ 0 := by simpa using (((NeZero.ne (p : PadicAlgCl p)).isUnit.map (algebraMap _ C)).map (algebraMap C A)).ne_zero
  refine (exists_near_and_centre_eq n odd (P := fun w => ∀ i j, ‖(ρ w - 1) i j‖ ≤ ‖(p : A)‖) <| eventually_all.2 fun i => eventually_all.2 fun j =>
    ((((map_continuous ρ).sub (continuous_const (y := 1))).matrix_elem i j).norm.tendsto 1).eventually_le_const (by simpa)).imp fun U k c => ?_
  obtain ⟨c, k⟩ := k c
  filter_upwards [h.strict C c] with χ s ρ' e
  rw [← (strict_push A s).2]
  exact k (strict_push A s).1 ρ (fun _ => id) fun w => (e w).trans (algebraMap_smul A _ _).symm

theorem cut_at (ρ : ContinuousWeilRep K A n) : ∀ᶠ χ : Chars G C in E.near C, ∀ ρ' : ContinuousWeilRep K A n,
    (∀ w, ρ' w = (χ (φ (recip w)) : C) • ρ w) → Cut ρ' (StrictBoundaryNorm.ctr (χ.comp φ)) := by
  obtain ⟨U, h⟩ := eventually_near_centre_eq C odd h ρ
  obtain ⟨c, hc⟩ := U.exists_cut odd
  exact (h c).mono fun χ h ρ' e => let ⟨T, a, b⟩ := h ρ' e; b ▸ hc A n ρ' T a

theorem span_at {F : Frame K} (B : Bd₀ F) (η : Kˣ →ₜ* Aˣ) : ∀ᶠ χ : Chars G C in E.near C,
    Cut (ofChar (twist η φ χ)) (StrictBoundaryNorm.ctr (χ.comp φ)) ∧ Near B.c (twist η φ χ) ∧
    ∀ t, Submodule.span A (B.h (twist η φ χ) '' cmType K t) = pos (ofChar (twist η φ χ)) (StrictBoundaryNorm.ctr (χ.comp φ)) t := by
  obtain ⟨U, k⟩ := eventually_near_centre_eq C odd h (ofChar η)
  obtain ⟨c, hc⟩ := B.span_h U
  filter_upwards [k c, cut_at C odd h (ofChar η)] with χ k cut
  have e (w) : ofChar (twist η φ χ) w = (χ (φ (recip w)) : C) • ofChar η w := Matrix.ext fun _ _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm
  obtain ⟨T, a, b⟩ := k _ e
  exact ⟨cut _ e, b ▸ hc a⟩

variable {C} [IsFiniteZpModule p G] [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NormedAlgebra ℚ_[p] C] [IsAlgClosed C] {ι : Λ →+* C}

open Bdry GalAux in
theorem exists_univ [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ] (pt : IsPoint ι) (j : Unr p →+* Λ) (hj : ∀ a, ι (j a) = algebraMap _ C a) (c : ℕ) :
    ∃ (R : Type) (_ : NormedCommRing R) (_ : Algebra (Unr p) R) (_ : Coef p R) (_ : Nontrivial R) (δ : Kˣ →ₜ* Rˣ) (val : R → Chars G C → C),
      Strict c δ ∧ (∀ u, Weak (δ u - 1 : R)) ∧ (∀ a, val a ∈ E.valAlg C ι) ∧
      ∀ᶠ χ in E.near C, ∃ f : R →+* C, Spec f δ (χ.comp φ) ∧ ∀ a, f a = val a χ := by
  obtain ⟨r, ⟨δ, hδ, near⟩, r0⟩ := ((exists_near Λ odd h (c + 1)).and (eventually_ne_atTop 0)).exists
  obtain ⟨_, alg⟩ : ∃ _ : Algebra (Unr p) (BoundedBanachRing (E.I Λ) (E.T Λ) r), ∀ a, BoundedBanachRing.of (E.I Λ) (E.T Λ) r (algebraMap Λ _ (j a)) = algebraMap _ _ a :=
    ⟨((BoundedBanachRing.of _ _ r).comp ((algebraMap _ _).comp j)).toAlgebra, fun _ => rfl⟩
  have := coef_banachBoundary (T := E.T Λ) (fun a => by rw [← alg]; exact BoundedBanachRing.norm_of_le _) (E.natCast_mem_I Λ) r0
  have conv := E.eventually_conv (C := C) pt r
  have := (BoundedBanachRing.point conv.exists.choose_spec).domain_nontrivial
  obtain ⟨R, i1, i2, i3, e, η, a, b, st, -⟩ := StrictBoundaryNorm.exists_strict near
  refine ⟨R, i1, i2, i3, e.injective.nontrivial, η, fun a => E.val ι (e.symm a).out, st, fun u x bd => ?_,
    fun a => Algebra.subset_adjoin ⟨_, 1, ⟨r, (e.symm a).exists_over⟩, by simp⟩, conv.mono fun χ cv =>
      ⟨(BoundedBanachRing.point cv).comp _, Spec.comp ⟨⟨BoundedBanachRing.continuous_point cv, fun a => ?_⟩, fun u => ?_⟩ b, fun _ => rfl⟩⟩
  · obtain ⟨s, bs, es⟩ := weak_banachBoundary (show Iwasawa.of Λ (φ u) - 1 ∈ IsLocalRing.maximalIdeal _ by
      rw [Iwasawa.maximalIdeal_eq]; exact Iwasawa.of_sub_one_mem_adicIdeal _ _) _ (bdd_map b.hom bd)
    exact ⟨_, bdd_map a.hom bs, fun i => by simpa [← a.eq, hδ] using congrArg e (es i)⟩
  · rw [← alg, BoundedBanachRing.point_of, ev_algebraMap, hj]
  · rw [← hδ, BoundedBanachRing.point_of, ev_of]; rfl

end ArtinSoluble.L.Crys.CrystallineNaturality
