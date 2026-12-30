import Gln.AnabelianGeometry.TeichmullerForms.Prym.TateMatrix
import Gln.AnabelianGeometry.TeichmullerForms.Prym.ZeroSums
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.ConjugateTorus.Torsion
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Existence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
open Forms Forms.Prym Forms.Siegel Rigidity RiemannSurface TorusMaps ConjugateTorus Matrix
open Finsupp (linearCombination)

variable {F : Type} [Field F] [Algebra ℂ F] [IsFunctionField ℂ F] {g : ℕ}
  {τ τ' : Matrix (Fin g) (Fin g) ℂ} {α α' : Place ℂ F → Torus τ}

def IsLinear (Ψ : Torus τ →+ Torus τ') : Prop :=
  ∃ M : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z : Fin g → ℂ, Ψ z = M z

variable (α) in
structure IsAbelJacobi : Prop where
  mem : τ ∈ upperHalfSpace (Fin g)
  genus_eq : genus ℂ F = g
  exists_lift : ∃ l : Place ℂ F → ℂ → Fin g → ℂ, (∀ v, IsLift α v (l v)) ∧
    ∀ f : Module.Dual ℂ (Fin g → ℂ), (∀ v, f (deriv (l v) 0) = 0) → f = 0
  abel : ∀ D : Divisor ℂ F, D.degree = 0 → (linearCombination ℤ α D = 0 ↔ D ∈ principalDivisors ℂ F)
  jacobi : ∀ a, ∃ D : Divisor ℂ F, D.degree = 0 ∧ linearCombination ℤ α D = a
  albanese : ∀ τ' ∈ upperHalfSpace (Fin g), ∀ β : Place ℂ F → Torus τ', (∀ v, ∃ l, IsLift β v l) →
    ∃ Ψ : Torus τ →+ Torus τ', IsLinear Ψ ∧
      ∀ D : Divisor ℂ F, D.degree = 0 → Ψ (linearCombination ℤ α D) = linearCombination ℤ β D

theorem map_linearCombination {X A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (x : X → A)
    (D : X →₀ ℤ) : f (linearCombination ℤ x D) = linearCombination ℤ (f ∘ x) D :=
  Finsupp.apply_linearCombination ℤ f.toIntLinearMap x D

theorem exists_periodMatrix {L : AddSubgroup (EuclideanSpace ℂ (Fin g))} (hL : AbcNumberFields.Torelli.Principal L) :
    ∃ (n : ℕ) (τ : Matrix (Fin n) (Fin n) ℂ) (e : EuclideanSpace ℂ (Fin g) ≃ₗ[ℂ] Fin n → ℂ),
      τ ∈ upperHalfSpace (Fin n) ∧ ∀ w, e w ∈ (periodVector τ).range ↔ w ∈ L := by
  obtain ⟨n, τ, e, he, onto, mem⟩ := exists_isPolarised_of_starProjection hL one_pos (K := ⊤)
    (by simp [Submodule.starProjection_top])
  let e' := LinearEquiv.ofBijective e ⟨he.injective one_pos, LinearMap.range_eq_top.1 onto⟩
  refine ⟨n, τ, e'.symm, he.mem, e'.surjective.forall.2 fun z => ?_⟩
  rw [e'.symm_apply_apply]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ mem y, fun h => by
    simpa [he.polarAdjoint_apply] using (forall_polarAdjoint_mem_iff he.mem hL).2 mem (e z) h⟩

theorem sum_mem_iff {L : AddSubgroup (EuclideanSpace ℂ (Fin g))} {m : (surface F).Map L}
    (hm : Prym.IsJacobian m) {D : Divisor ℂ F} (hD : D.degree = 0) :
    linearCombination ℤ m.curve.x D ∈ L ↔ D ∈ principalDivisors ℂ F := by
  have := hm.principal.1
  refine ⟨fun h => ?_, fun ⟨f, hf, h⟩ =>
    h ▸ AbcNumberFields.Torelli.Abel.done.abelSum _ L m.curve _ _ (isDiv_eval hf)⟩
  obtain ⟨L', m', hm'⟩ := TorsionClasses.exists_isJacobian F
  have := hm'.principal.1
  obtain ⟨β, mem, -, hβ⟩ := hm.albanese m'
  simp only [map_sub] at hβ
  have := add_mem (TateMatrix.sum_sub_mem (X := Place ℂ F) hβ hD) (mem _ h)
  rw [TateMatrix.sum_comp, sub_add_cancel] at this
  exact (hm'.abel D hD).2 this

variable (F) in
theorem exists_isAbelJacobi :
    ∃ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (α : Place ℂ F → Torus τ), IsAbelJacobi α := by
  obtain ⟨L, m, hm⟩ := Prym.exists_isJacobian (surface F)
  obtain ⟨g, τ, e, hτ, hL⟩ := exists_periodMatrix hm.principal
  have sum (D : Divisor ℂ F) : linearCombination ℤ (fun v : Place ℂ F => (e (m.curve.x v) : Torus τ)) D =
      e (linearCombination ℤ m.curve.x D) :=
    (map_linearCombination ((QuotientAddGroup.mk' _).comp e.toAddMonoidHom) _ D).symm
  have eq {w w'} (h : w - w' ∈ L) : (e w : Torus τ) = e w' := by
    rwa [QuotientAddGroup.eq_iff_sub_mem, ← map_sub, hL]
  refine ⟨g, τ, fun v => e (m.curve.x v), hτ, by simpa [genus_surface] using e.finrank_eq,
    ⟨fun v => e ∘ m.lf v, fun v => ⟨?_, ?_⟩, fun f hf => ?_⟩, fun D hD => ?_, fun a => ?_,
    fun τ' hτ' β hβ => ?_⟩
  · exact pt_eq_zero v ▸ (e.toContinuousLinearEquiv.analyticAt _).comp (m.an v)
  · rw [← pt_eq_zero v]
    exact (m.glue v).mono fun z => eq
  · obtain ⟨w, hw⟩ : ∃ w, ∀ y, inner ℂ w y = f (e y) :=
      ⟨(InnerProductSpace.toDual ℂ _).symm (f ∘ₗ e.toLinearMap).toContinuousLinearMap, by simp⟩
    have tangent (v : Place ℂ F) : deriv (e ∘ m.lf v) 0 = e (m.curve.vel v) := by
      rw [← pt_eq_zero v]
      exact (e.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt _ (m.an v).differentiableAt.hasDerivAt).deriv
    obtain rfl : w = 0 := hm.form_injective (funext fun v => by
      rw [AbelMaps.curve_form_apply, AbelMaps.curve_form_apply, hw, ← tangent, hf, inner_zero_left])
    exact LinearMap.ext (e.surjective.forall.2 fun y => by simp [← hw])
  · rw [sum, QuotientAddGroup.eq_zero_iff, hL, sum_mem_iff hm hD]
  · obtain ⟨w, rfl⟩ := (QuotientAddGroup.mk_surjective.comp e.surjective) a
    exact (TateMatrix.exists_divisor hm w).imp fun D h => ⟨h.1, (sum D).trans (eq h.2)⟩
  choose l hl using hβ
  obtain ⟨e', L', ⟨_, -⟩, -, hL'⟩ := exists_principal hτ'
  obtain ⟨B, mem, -, hB⟩ := hm.albanese (toCurve hl e' hL')
  let M := e'.symm.toLinearMap ∘ₗ B ∘ₗ e.symm.toLinearMap
  refine ⟨QuotientAddGroup.map _ _ M.toAddMonoidHom fun z hz => (hL' _).1 ?_, ⟨M, fun _ => rfl⟩,
    fun D hD => ?_⟩
  · simpa [M] using mem (e.symm z) ((hL _).1 (by simpa using hz))
  rw [map_linearCombination]
  refine (sub_eq_zero.1 (TateMatrix.sum_sub_mem (L := ⊥) (fun v w => ?_) hD)).symm
  have value (v : Place ℂ F) : (toCurve hl e' hL').curve.x v = e' (l v 0) :=
    congrArg (fun z => e' (l v z)) (pt_eq_zero v)
  rw [← (hl v).apply_zero, ← (hl w).apply_zero]
  refine (QuotientAddGroup.eq_zero_iff (l w 0 - l v 0 - (M (e (m.curve.x w)) - M (e (m.curve.x v))))).2
    ((hL' _).1 ?_)
  simpa [M, value] using hB v w

theorem eq_of_hasCoordinates {J : Type} {m : ℕ} {f : J → (Fin g → ℂ) → ℂ} (hf : IsThetaEmbedding τ m f)
    {x : J → F} (h : HasCoordinates f α x) (h' : HasCoordinates f α' x) (v : Place ℂ F) : α' v = α v := by
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (α v)
  obtain ⟨z', hz'⟩ := QuotientAddGroup.mk_surjective (α' v)
  obtain ⟨i, hi⟩ := hf.free z
  obtain ⟨ne, mem⟩ := h.div_mem hz hi
  have key {y} (H : ∃ a : F, ∀ j, a * x j ∈ v.ring ∧ v.eval (a * x j) = f j y) (j) :
      f j y = v.eval (x j / x i) * f i y := by
    obtain ⟨a, ha⟩ := H
    rw [← (ha j).2, ← (ha i).2, ← eval_mul (mem j) (ha i).1, mul_left_comm, div_mul_cancel₀ _ ne]
  rw [← hz, ← hz']
  refine hf.injective _ _ (f i z' / f i z) fun j => ?_
  rw [key (h v z hz) j, key (h' v z' hz') j, mul_left_comm, div_mul_cancel₀ _ hi]

variable (τ) in
theorem countable_isomorphic :
    {τ' : Matrix (Fin g) (Fin g) ℂ | ∃ Ψ : Torus τ →+ Torus τ', IsLinear Ψ ∧ Function.Injective Ψ}.Countable := by
  let columns (A : Fin g → Fin g ⊕ Fin g → ℤ) := of fun i j => periodVector τ (A j) i
  refine (Set.countable_range fun A : _ × _ => (columns A.1)⁻¹ * columns A.2).mono ?_
  rintro τ' ⟨Ψ, ⟨M, hM⟩, hΨ⟩
  have mem {z} (h : M z ∈ (periodVector τ').range) : z ∈ (periodVector τ).range := by
    rwa [← QuotientAddGroup.eq_zero_iff, ← map_eq_zero_iff Ψ hΨ, hM, QuotientAddGroup.eq_zero_iff]
  have inj : Function.Injective M := (injective_iff_map_eq_zero M).2 fun z hz => by_contra fun h =>
    not_countable_complex (((Set.countable_range (periodVector τ)).preimage (smul_left_injective ℂ h)).mono
      fun t _ => mem (by rw [map_smul, hz, smul_zero]; exact zero_mem _))
  have periods (y') : ∃ y, M (periodVector τ y) = periodVector τ' y' := by
    obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective inj (periodVector τ' y')
    obtain ⟨y, rfl⟩ := mem ⟨y', hz.symm⟩
    exact ⟨y, hz⟩
  choose y hy using periods
  obtain ⟨M, rfl⟩ := toLin'.surjective M
  have mul (A : Fin g → _) (i j) : (M * columns (y ∘ A)) i j = periodVector τ' (A j) i := congrFun (hy _) i
  refine ⟨(y ∘ fun j => Pi.single (.inl j) 1, y ∘ fun j => Pi.single (.inr j) (-1)), ?_⟩
  dsimp only
  rw [inv_eq_left_inv (B := M)] <;> ext i j <;>
    simp [mul, periodVector, mulVec, dotProduct, Pi.single_apply, one_apply]

theorem mapDomain_mem_principalDivisors {σ : ℂ ≃+* ℂ} {s : F ≃+* F} (hs : IsSemilinear σ s) {D : Divisor ℂ F}
    (h : D ∈ principalDivisors ℂ F) : D.mapDomain hs.points ∈ principalDivisors ℂ F := by
  obtain ⟨f, hf, rfl⟩ := h
  exact ⟨s f, by simpa, Finsupp.ext (hs.points.surjective.forall.2 fun v => by simp)⟩

namespace IsAbelJacobi
variable (h : IsAbelJacobi α) {σ : ℂ ≃+* ℂ} {s : F ≃+* F}
include h

theorem holomorphic (v : Place ℂ F) : ∃ l, IsLift α v l := h.exists_lift.elim fun _ hl => ⟨_, hl.1 v⟩

theorem exists_factorisation (hs : IsSemilinear σ s) (hτ' : τ' ∈ upperHalfSpace (Fin g))
    {Φ : Torus τ ≃+ Torus τ'} (hΦ : IsConjugation σ Φ) : ∃ Ψ : Torus τ →+ Torus τ', IsLinear Ψ ∧
      ∀ D : Divisor ℂ F, D.degree = 0 →
        Ψ (linearCombination ℤ α D) = Φ (linearCombination ℤ α (D.mapDomain hs.points.symm)) := by
  obtain ⟨m, J, _, f, f', -, hf, hf', hΦ⟩ := hΦ
  obtain ⟨x, hx⟩ := exists_hasCoordinates hf h.holomorphic
  obtain ⟨Ψ, hΨ, H⟩ := h.albanese τ' hτ' (Φ ∘ α ∘ hs.points.symm)
    ((hx.conj hs hf hΦ (by simp)).exists_isLift hτ' hf')
  refine ⟨Ψ, hΨ, fun D hD => ?_⟩
  rw [H D hD, Finsupp.linearCombination_mapDomain]
  exact (map_linearCombination Φ.toAddMonoidHom _ D).symm

theorem exists_endomorphism (hs : IsSemilinear (.refl ℂ) s) : ∃ Ψ : Torus τ →+ Torus τ, IsLinear Ψ ∧
    ∀ D : Divisor ℂ F, D.degree = 0 →
      Ψ (linearCombination ℤ α D) = linearCombination ℤ α (D.mapDomain hs.points) :=
  have hf := isThetaEmbedding_halfTheta h.mem (c := representative) id fun _ => rfl
  h.exists_factorisation hs.symm h.mem (Φ := .refl _)
    ⟨4, _, inferInstance, _, _, four_pos, hf, hf, fun _ _ => exists_factor_of_mk_eq hf⟩

theorem countable_conjugates (y z : Fin g ⊕ Fin g → ℚ) :
    ((fun σ : ℂ ≃+* ℂ => σ (Galois.ratTheta τ y / Galois.ratTheta τ z)) ''
      {σ | ∃ s : F ≃+* F, IsSemilinear σ s}).Countable := by
  refine ((countable_isomorphic τ).biUnion fun τ' _ =>
    Set.countable_range fun x : _ × _ => Galois.ratTheta τ' x.1 / Galois.ratTheta τ' x.2).mono ?_
  rintro _ ⟨σ, ⟨s, hs⟩, rfl⟩
  obtain ⟨τ', u, hu⟩ := Galois.exists_isConjugate σ h.mem
  obtain ⟨Φ, hΦ, -⟩ := exists_isConjugation hu
  obtain ⟨Ψ, hΨ, H⟩ := h.exists_factorisation hs hu.target hΦ
  refine Set.mem_biUnion (x := τ') ⟨Ψ, hΨ, (injective_iff_map_eq_zero Ψ).2 fun a ha => ?_⟩ ?_
  · obtain ⟨D, hD, rfl⟩ := h.jacobi a
    rw [H D hD, Φ.map_eq_zero_iff, h.abel _ (by simpa)] at ha
    simpa [h.abel D hD, ← Finsupp.mapDomain_comp] using mapDomain_mem_principalDivisors hs ha
  · obtain ⟨κ, hκ, hv⟩ := hu.eq
    obtain ⟨y', hy⟩ := Galois.adelicTheta_mem_range τ' y u
    obtain ⟨z', hz⟩ := Galois.adelicTheta_mem_range τ' z u
    exact ⟨(y', z'), by simp only [map_div₀, hv, mul_div_mul_left _ _ hκ, hy, hz]⟩

theorem exists_finite_equivariant : ∃ X : Set F, X.Finite ∧ ∀ (σ : ℂ ≃+* ℂ) (s : F ≃+* F)
    (hs : IsSemilinear σ s), (∀ x ∈ X, s x = x) → ∃ (u : _) (Φ : Torus τ →+ Torus τ),
      Galois.IsConjugate σ τ τ u ∧ Galois.Congr 32 u 1 ∧ Φ ∘ α = α ∘ hs.points ∧
      ∀ N y y', 0 < N → Takes u N y y' → Φ (torsion τ N y) = torsion τ N y' := by
  have hf := isThetaEmbedding_halfTheta h.mem (c := representative) id fun _ => rfl
  obtain ⟨x, hx⟩ := exists_hasCoordinates hf h.holomorphic
  obtain ⟨T, finite, -, hT⟩ := Galois.exists_moduli h.mem (q := 32) (by simp)
  refine ⟨_, (Set.finite_range x).union (finite.image (algebraMap ℂ F)), fun σ s hs fixed => ?_⟩
  obtain ⟨u, hu, one⟩ := hT σ fun t ht =>
    (algebraMap ℂ F).injective ((hs t).symm.trans (fixed _ (.inr ⟨t, ht, rfl⟩)))
  obtain ⟨v, hvu, -, hv⟩ := hu.exists_inverse
  have takes (b) : Takes u 8 (representative b) (representative b) := by
    simpa using takes_of_congr (u := u) (U := 1) (by simpa using one.of_dvd (M := 8) ⟨4, rfl⟩) (representative b)
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv h.mem h.mem hf hf (exists_carries_torsion hu takes hf)
    (exists_carries_torsion hv (fun b => (takes b).inverse hvu) hf)
  refine ⟨u, Φ, hu, one, funext fun w => ?_, fun N y y' hN hy =>
    (hΦ _ _).2 (carries_torsion hu takes hf hN hy)⟩
  have := hx.conj (φ' := Φ ∘ α ∘ hs.points.symm) hs hf (fun z z' => (hΦ z z').1) (by simp)
  rw [funext fun j => fixed _ (.inl ⟨j, rfl⟩)] at this
  simpa using eq_of_hasCoordinates hf hx this (hs.points w)

end IsAbelJacobi
end MainClauses.AnabelianReciprocity.ProP.Motives.Jacobians
