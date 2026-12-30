import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.FaceUnit
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.BoundaryTwist
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter MC MC.MainConjecturePropagation.ThetaPropagation Iwasawa ArtinAllFields.Cx.Lc
open Gal (wildLev)
open ArtinSoluble.L.Op (Witt)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C G : Type} [CommRing A] [CommRing R] [IsCNL R] [PComplete p R] [CommRing C] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

theorem exists_factor {ψ : 𝕆 R →+* LaurentRing₃ A} {j : R →+* A} (on : Function.Surjective j) (h : ∀ k x, LaurentRing₃.coeff k (ψ x) = j (x.coeff k)) (φ : 𝕆 R →+* C)
    (le : RingHom.ker j ≤ RingHom.ker (φ.comp (algebraMap R _))) : Function.Surjective ψ ∧ ∃ ι : LaurentRing₃ A →+* C, ∀ x, ι (ψ x) = φ x := by
  have su : Function.Surjective ψ := fun f => by
    have this (a) : ∃ r, j r = a ∧ (a = 0 → r = 0) := by
      by_cases z : a = 0
      exacts [⟨0, by simp [z]⟩, (on a).imp fun _ e => ⟨e, fun k => (z k).elim⟩]
    choose r e z using this
    obtain ⟨y, k⟩ := (BoundaryRing₂.exists_iff' (c := fun k => r (LaurentRing₃.coeff k f))).2 fun _ => (eventually_lt_atBot (HahnSeries.order f)).mono fun k l => by
      rw [z (LaurentRing₃.coeff k f) (HahnSeries.coeff_eq_zero_of_lt_order l)]; exact zero_mem _
    exact ⟨y, HahnSeries.ext (funext fun i => (h i y).trans ((congrArg j (k i)).trans (e _)))⟩
  refine ⟨su, ψ.liftOfSurjective su ⟨φ, fun x m => ?_⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  refine (Ideal.map_le_iff_le_comap (f := algebraMap R (𝕆 R)) (K := RingHom.ker φ)).2 le (BoundaryRing₂.memMap.2 fun k => ?_)
  rw [RingHom.mem_ker] at m ⊢
  rw [← h, m, map_zero]

variable (p) in
include hp in
theorem map_meas {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] (Φ : Iwasawa R G →+* C) (ι : A →+* C) {O : OpenSubgroup G} (tr : ∀ g ∈ O, Φ (of _ g) = 1)
    {μ : Set Z → A} (d : Kron.IsDist .univ μ) {π : Z → G} {ν : Z → A} (sπ : IsLocallyConstant fun z => QuotientGroup.mk (s := O.toSubgroup) (π z)) (sν : IsLocallyConstant ν)
    {θ : Iwasawa R G} (h : ∀ g : G, Φ (algebraMap R _ ((proj O θ).coeff (g : G ⧸ O.toSubgroup))) = ι (ArtinAllFields.Cx.integ μ ({z | QuotientGroup.mk (s := O.toSubgroup) (π z) = g}.indicator ν))) :
    (IsLocallyConstant fun z => ι (ν z) * Φ (of _ (π z))) ∧ Φ θ = ArtinAllFields.Cx.integ (fun U => ι (μ U)) fun z => ι (ν z) * Φ (of _ (π z)) := by
  obtain ⟨Ψ, e⟩ : ∃ Ψ : Level R O →+* C, ∀ x, Ψ (proj O x) = Φ x := by
    refine ⟨(proj (A := R) O).toRingHom.liftOfSurjective (proj_surjective O) ⟨Φ, (ker_proj (p := p) O).le.trans (Ideal.span_le.2 ?_)⟩, RingHom.liftOfRightInverse_comp_apply (proj (A := R) O).toRingHom _ _ _⟩
    rintro _ ⟨g, m, rfl⟩; simp [tr g m]
  let _ := Fintype.ofFinite (G ⧸ O.toSubgroup)
  have eo (g : G) : Φ (of _ g) = Ψ (.single (g : G ⧸ O.toSubgroup) 1) := by simp [← e]
  simp only [eo]
  refine ⟨sν.comp₂ sπ fun a q => ι a * Ψ (.single q 1), ?_⟩
  obtain ⟨_, _, c, r, -, s⟩ := exists_sum (sπ.prodMk sν)
  simp only [Prod.mk.injEq] at s
  have h' (q) : Ψ (algebraMap R _ ((proj O θ).coeff q)) = ∑ i, if QuotientGroup.mk (π (r i)) = q then ι (μ (c i)) * ι (ν (r i)) else 0 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← (proj (A := R) O).commutes, e, h, s d (by simp +contextual [Set.indicator])]
    simp [Set.indicator, apply_ite ι]
  have : proj O θ = ∑ q, algebraMap R (Level R O) ((proj O θ).coeff q) * .single q 1 := MonoidAlgebra.ext (Finsupp.ext fun q => by simp [Finsupp.single_apply])
  rw [← e, this, s (by exact d.map ι.toAddMonoidHom) (by simp +contextual only [implies_true])]
  simp only [map_sum, map_mul, h', Finset.sum_mul]
  rw [Finset.sum_comm]; simp [mul_assoc]

variable (p) in
include hp in
theorem exists_scalar {L Y : Iwasawa R G} (u : IsUnit L) (h : ∀ (C : Type) [CommRing C] (ρ : Iwasawa R G →+* C) (e : ℕ), maximalIdeal _ ^ e ≤ RingHom.ker ρ →
    ∃ c : R, ρ L = ρ (algebraMap _ _ c) * ρ Y) : ∃ c : Rˣ, L = c.1 • Y := by
  let σ := (algebraMap R (Iwasawa R G)).comp (aug R G).toRingHom
  have lo {x} (u : IsUnit (σ x)) : IsUnit x := (Iwasawa.isUnit_iff x).2 (.of_map (algebraMap R (Iwasawa R G)) _ u)
  replace h (e : ℕ) : ∃ c, L - c * Y ∈ maximalIdeal _ ^ e ∧ σ L - c * σ Y ∈ maximalIdeal _ ^ e := by
    obtain ⟨c, k⟩ := h _ (Ideal.Quotient.mk (maximalIdeal _ ^ e)) e Ideal.mk_ker.ge
    rw [← RingHom.map_mul, Ideal.Quotient.eq] at k
    have := Ideal.le_comap_pow σ e (Ideal.pow_right_mono (show maximalIdeal _ ≤ (maximalIdeal _).comap σ from fun x m u => m (lo u)) e k)
    rw [Ideal.mem_comap, map_sub, map_mul, show σ (algebraMap _ _ c) = algebraMap _ _ c from congrArg (algebraMap R _) ((aug R G).commutes c)] at this
    exact ⟨_, k, this⟩
  have v : IsUnit Y := by_contra fun n => (h 1).elim fun c k => by
    have := k.1
    rw [pow_one] at this
    have := add_mem this (Ideal.mul_mem_left (maximalIdeal _) c n)
    rw [sub_add_cancel] at this; exact this u
  have : σ Y * L = σ L * Y := BoundaryRing₂.sep fun I e l => Ideal.Quotient.eq.2 <| l <| by
    obtain ⟨c, a, b⟩ := h e
    rw [show σ Y * L - σ L * Y = σ Y * (L - c * Y) - Y * (σ L - c * σ Y) by ring]
    exact sub_mem (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_left _ _ b)
  refine ⟨(v.map (aug R G)).unit⁻¹ * (u.map (aug R G)).unit, ?_⟩
  rw [← Units.smul_def, mul_smul, eq_inv_smul_iff, Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def]; exact this

theorem fubini {P Z : Type} [Fintype P] [DecidableEq P] [CommGroup Z] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {κ : Set (P → Z) → A} {m : P → Set Z → A}
    (hκ : Kron.IsDist .univ κ) (hm : ∀ v, Kron.IsDist .univ (m v)) (box : ∀ U : P → Set Z, (∀ v, IsClopen (U v)) → κ (Set.univ.pi U) = ∏ v, m v (U v))
    (ι : A →+* C) {χ : (P → Z) →* C} (s : IsLocallyConstant χ) (S : Subring C) (le : ∀ x, ι x ∈ S) (v : P) (h : ∀ u ≠ v, ∀ z, χ (Pi.mulSingle u z) ∈ S) :
    ∃ c ∈ S, ArtinAllFields.Cx.integ (fun U => ι (κ U)) χ = c * ArtinAllFields.Cx.integ (fun U => ι (m v U)) fun z => χ (Pi.mulSingle v z) := by
  have sm (v) : IsLocallyConstant fun z : Z => χ (Pi.mulSingle v z) := s.comp_continuous (continuous_mulSingle (A := fun _ => Z) v)
  have := ArtinAllFieldsProofs.KappaDistributionProduct.integ_pi (κ := fun U => ι (κ U)) (m := fun v U => ι (m v U)) (hκ.map ι.toAddMonoidHom) (fun v => (hm v).map ι.toAddMonoidHom)
    (fun U h => by rw [box U h, map_prod]) sm
  simp only [← map_prod, Finset.univ_prod_mulSingle] at this
  refine ⟨_, prod_mem fun u k => ?_, this.trans (Finset.prod_erase_mul _ _ (Finset.mem_univ v)).symm⟩
  rw [(EF.Op.LocalMeasure.isSch_of_isLocallyConstant (sm u)).integ_eq (by rw [(hm u).empty, map_zero])]
  refine sum_mem fun y i => S.mul_mem (le _) ?_
  obtain ⟨z, rfl⟩ := (Set.Finite.mem_toFinset _).1 i
  exact h u (Finset.ne_of_mem_erase k) z

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
