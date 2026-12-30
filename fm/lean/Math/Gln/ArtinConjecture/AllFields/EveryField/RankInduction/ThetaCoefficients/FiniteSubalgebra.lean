import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.EF.RankInduction₂.ThetaCoefficients
open Polynomial IsLocalRing ArtinSoluble.CA

theorem finite_of_vars {O σ A Q C : Type} [CommRing O] [IsCNL O] [CommRing A] [IsCNL A] [CommRing Q] [IsDomain Q] [Algebra A Q] [CommRing C] [IsCNL C]
    (π : Ser O σ →+* Q) (su : Function.Surjective π) (j : Q →+* C) (inj : Function.Injective j) (lo : ∀ x, IsUnit (j (π x)) → IsUnit x) (B : Subalgebra A Q)
    (fg : B.toSubmodule.FG) (c : ∀ c, π (algebraMap O _ c) ∈ B) (x : ∀ i, π (Ser.X O i) ∈ B) : Module.Finite A Q := by
  have fin : Module.Finite A B := Module.Finite.iff_fg.2 fg
  have := isCNL_of_finite_of_isDomain (algebraMap A B) (RingHom.finite_algebraMap.2 fin)
  let : Algebra O B := ((π.comp (algebraMap O _)).codRestrict B c).toAlgebra
  let := ((j.comp π).comp (algebraMap O _)).toAlgebra
  let f : Ser O σ →ₐ[O] C := ⟨j.comp π, fun _ => rfl⟩
  let g : B →ₐ[O] C := ⟨j.comp B.val.toRingHom, fun _ => rfl⟩
  have : IsLocalHom f := ⟨lo⟩
  have l : IsLocalHom (algebraMap O C) := ⟨fun a u => (AnalyticLocalRing.loc (O := O) (B := Ser O σ)).1 a (lo _ u)⟩
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => l.1 a (u.map g)⟩
  obtain ⟨e, h⟩ := AnalyticLocalRing.ex (O := O) (fun i => (⟨_, x i⟩ : B)) fun i (u : IsUnit _) => Ser.X_mem i (lo _ (u.map g))
  have k := Ser.hom_ext f (g.comp e) fun i => (congrArg g (h i)).symm
  exact .of_surjective B.val.toLinearMap (su.forall.2 fun r => ⟨e r, inj (AlgHom.congr_fun k r).symm⟩)

theorem a_mem {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {R : Type} [CommRing R] [Nontrivial R] (B : Subring R) {P : Dat F n R} {v}
    (h : ∀ i : Fin (n + 1), P.rev v (i + 1) ∈ B) (i) : P.a v i ∈ B := by
  have lt : (poly (P.a v)).degree < (n + 1 : ℕ) := degree_sum_fin_lt _
  have mo : (P.Q v).Monic := monic_X_pow_add lt
  have de : ((P.Q v).comp (X - C 1)).natDegree = n + 1 := by
    rw [natDegree_comp_eq_of_mul_ne_zero (by rw [mo.leadingCoeff, leadingCoeff_X_sub_C]; simp), natDegree_X_sub_C, mul_one, Dat.Q,
      natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  obtain ⟨q, e⟩ := (mem_lifts _).1 <| (lifts_iff_coeff_lifts (f := B.subtype) ((P.Q v).comp (X - C 1))).2 fun k => ⟨⟨_, by
    change ((P.Q v).comp (X - C 1)).coeff k ∈ B
    rcases lt_trichotomy k (n + 1) with l | l | l
    · have := h ⟨n - k, by omega⟩
      rwa [Dat.rev, coeff_reflect, Fin.val_mk, revAt_le (by omega), show n + 1 - (n - k + 1) = k by omega] at this
    · rw [l.trans de.symm, (mo.comp_X_sub_C 1).coeff_natDegree]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact zero_mem _⟩, rfl⟩
  have k : (q.comp (X + 1)).map B.subtype = P.Q v := by simp [map_comp, e, comp_assoc]
  rw [show P.a v i = (P.Q v).coeff i by simp [Dat.Q, poly, coeff_X_pow, i.2.ne, Fin.val_inj], ← k, coeff_map]
  exact Subtype.prop _

theorem exists_denom {R R' k : Type} [CommRing R] [CommRing R'] [CommRing k] {Y 𝔭 : Ideal R'} (q : Y.IsPrime) (r : RegAt Y 𝔭) (f : R →+* R') (g : R →+* k)
    (le : ∀ a, g a = 0 → f a ∈ Y) {x a b} (int : g.IsIntegralElem x) (e : g b * x = g a) (nb : f b ∉ Y) : ∃ a', ∃ b' ∉ 𝔭, a' * f b - f a * b' ∈ Y := by
  obtain ⟨_, r⟩ := r
  obtain ⟨L, _, _, π, ke, su⟩ : ∃ (L : Type) (_ : CommRing L) (_ : IsRegularLocalRing L) (π : R' →+* L), (∀ a, π a = 0 ↔ a ∈ Y) ∧ ∀ x, ∃ a, ∃ b ∉ 𝔭, x * π b = π a := by
    let π := (Ideal.Quotient.mk (Y.map (algebraMap R' (Localization.AtPrime 𝔭)))).comp (algebraMap R' _)
    have z {a} (m : a ∈ Y) : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ m)
    refine ⟨_, _, r, π, fun a => ⟨fun h => ?_, z⟩, Ideal.Quotient.mk_surjective.forall.2 fun x => ?_⟩
    · obtain ⟨u, m, k⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔭.primeCompl _ _ _).1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact (q.mem_or_mem k).resolve_left fun y =>
        ((IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨u, m⟩ : 𝔭.primeCompl)).map (Ideal.Quotient.mk (Y.map (algebraMap R' _)))).ne_zero (z y)
    · obtain ⟨⟨a, b⟩, e⟩ := IsLocalization.surj 𝔭.primeCompl x
      exact ⟨a, b, b.2, congrArg (Ideal.Quotient.mk _) e⟩
  have := RegularLocalRings.isDomain L
  have := RegularLocalRings.ufd L
  obtain ⟨P, mo, ro⟩ := int
  have z := scaleRoots_eval₂_eq_zero (s := b) g ro
  rw [e, eval₂_at_apply] at z
  let F := (algebraMap L (FractionRing L)).comp (π.comp f)
  have kF (a) : F a = 0 ↔ f a ∈ Y := IsFractionRing.to_map_eq_zero_iff.trans (ke _)
  rw [← kF] at nb
  have s := scaleRoots_eval₂_mul (p := P) F (F a / F b) b
  rw [mul_div_cancel₀ _ nb, eval₂_at_apply, (kF _).2 (le _ z)] at s
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := L) (x := F a / F b)).1
    ⟨_, mo.map (π.comp f), by rw [eval₂_map]; exact (mul_eq_zero.1 s.symm).resolve_left (pow_ne_zero _ nb)⟩
  have k : y * π (f b) = π (f a) := IsFractionRing.injective L (FractionRing L) ((map_mul _ _ _).trans ((eq_div_iff nb).1 hy))
  obtain ⟨a', b', m, e⟩ := su y
  exact ⟨a', b', m, (ke _).1 (by rw [map_sub, map_mul, map_mul, ← e, ← k]; ring)⟩

section
variable {A R k : Type} [CommRing A] [CommRing R] [Field k] [Algebra R k]

theorem fg_span [IsNoetherianRing A] (ι : A →+* R) {s : Set k} (h : letI := ((algebraMap R k).comp ι).toAlgebra; ∃ N : Submodule A k, N.FG ∧ s ⊆ N) :
    (Submodule.span R s).FG := by
  algebraize [ι, (algebraMap R k).comp ι]
  obtain ⟨N, fg, le⟩ := h
  obtain ⟨t, e⟩ := fg.of_le (Submodule.span_le.2 le)
  exact ⟨t, by rw [← Submodule.span_span_of_tower A, e, Submodule.span_span_of_tower]⟩

theorem exists_subalgebra [IsNoetherianRing A] [Algebra A R] (inj : Function.Injective (algebraMap R k)) (G : Submonoid R)
    (h : letI := ((algebraMap R k).comp (algebraMap A R)).toAlgebra; ∃ N : Submodule A k, N.FG ∧ ∀ x ∈ G, algebraMap R k x ∈ N) :
    ∃ B : Subalgebra A R, B.toSubmodule.FG ∧ ∀ x ∈ G, x ∈ B := by
  let := ((algebraMap R k).comp (algebraMap A R)).toAlgebra
  obtain ⟨N, fg, le⟩ := h
  refine ⟨Algebra.adjoin A G, Submodule.fg_of_fg_map_injective (⟨algebraMap R k, fun _ => rfl⟩ : R →ₐ[A] k).toLinearMap inj (fg.of_le ?_), fun _ m => Algebra.subset_adjoin m⟩
  rwa [Algebra.adjoin_eq_span, G.closure_eq, Submodule.map_span_le]

theorem integral_of_fg (G : Submonoid k) (fg : (Submodule.span R (G : Set k)).FG) {x} (m : x ∈ G) : IsIntegral R x :=
  .of_mem_of_fg (Algebra.adjoin R G) (by rwa [Algebra.adjoin_eq_span, G.closure_eq]) x (Algebra.subset_adjoin m)

omit [Algebra R k] in
theorem rat_iff {Y : Ideal R} (q : Y.IsPrime) (f : A →+* R) (g : A →+* k) (le : ∀ a, g a = 0 → f a ∈ Y) {x a b} (e : g b * x = g a) (nb : f b ∉ Y) (u v : R) :
    (∀ a b, g b * x = g a → u * f b - f a * v ∈ Y) ↔ u * f b - f a * v ∈ Y := by
  refine ⟨fun h => h a b e, fun h a' b' e' => (q.mem_or_mem ?_).resolve_left nb⟩
  have := add_mem (Y.mul_mem_left (f b') h) (Y.mul_mem_left v (le (a * b' - a' * b) (by rw [map_sub, map_mul, map_mul, ← e, ← e']; ring)))
  rw [map_sub, map_mul, map_mul] at this
  exact Set.mem_of_eq_of_mem (s := (Y : Set R)) (by ring) this
end

end ArtinAllFields.EF.RankInduction₂.ThetaCoefficients
