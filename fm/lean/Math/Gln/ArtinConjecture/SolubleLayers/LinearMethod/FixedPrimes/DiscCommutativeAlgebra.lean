import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
namespace ArtinSoluble.L.Fix.Disc
open Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} [B.Over K.toSubgroup] {Λ : Type} [CommRing Λ] [CA.IsCNL Λ]
  [PComplete p Λ] {S : Lev K} {ord : AddValuation (𝔸 B Λ S) ℕ∞} {φ : K.toSubgroup} (d : Disc ord φ)

instance : Module.Flat Λ d.C := by
  rw [← RingHom.flat_algebraMap_iff, ← (d.x.comp (at' B S φ)).comp_algebraMap]
  exact (RingHom.flat_algebraMap_iff.2 inferInstance).comp d.flat

theorem ne_top : (maximalIdeal Λ).map (algebraMap Λ d.C) ≠ ⊤ := by simp [Ideal.eq_top_iff_one, ← d.v_top]

theorem cancel {c : d.C} (hc : d.v c ≠ ⊤) (y) : c * y ∈ (maximalIdeal Λ).map (algebraMap Λ d.C) → y ∈ (maximalIdeal Λ).map (algebraMap Λ d.C) := by
  rw [← d.v_top, ← d.v_top, d.v.map_mul]; exact fun h => (WithTop.add_eq_top.1 h).resolve_left hc

theorem v_X (h1 : ord (univ B Λ S φ - 1) = 1) : d.v (d.x.comp (at' B S φ) (X - 1)) = 1 := by
  rwa [AlgHom.comp_apply, d.v_x, at', map_sub, aeval_X, aeval_one]

theorem mem_iff (h1 : ord (univ B Λ S φ - 1) = 1) (Q : Λ[X]) : d.x.comp (at' B S φ) Q ∈ maximalIdeal d.C ↔ Q.eval 1 ∈ maximalIdeal Λ := by
  have x := d.v_X h1
  generalize d.x.comp (at' B S φ) = F at x
  obtain ⟨q, e⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := 1)
  conv_lhs => rw [eq_add_of_sub_eq e]
  rw [map_add, map_mul, C_1, Ideal.add_mem_iff_right _ ((maximalIdeal _).mul_mem_right _ (mt (d.v_zero _).2 (x.trans_ne one_ne_zero))), C_eq_algebraMap, F.commutes]
  exact ⟨mt (IsUnit.map _), fun m => le_maximalIdeal d.ne_top (Ideal.mem_map_of_mem _ m)⟩

include d in
theorem ord_poly_ne_top {P : Λ[X]} (h : P.map (residue Λ) ≠ 0) : ord (at' B S φ P) ≠ ⊤ := fun e => by
  let _ := (d.x.comp (at' B S φ)).toRingHom.toAlgebra
  have : Module.Flat Λ[X] d.C := d.flat
  have := FlatColon.prime (C := d.C) (RingHom.ker_isPrime (mapRingHom (residue Λ))) (a := P) h (y := 1)
  rw [ker_mapRingHom, ker_residue, Ideal.map_map, show (algebraMap Λ[X] d.C).comp Polynomial.C = _ from (d.x.comp (at' B S φ)).comp_algebraMap,
    ← d.v_top, ← d.v_top, mul_one] at this
  simpa using this ((d.v_x _).trans e)

include d in
theorem ord_poly (h1 : ord (univ B Λ S φ - 1) = 1) {P : Λ[X]} (h : P.map (residue Λ) ≠ 0) :
    ord (at' B S φ P) = (P.map (residue Λ)).rootMultiplicity 1 := by
  obtain ⟨q, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ h 1
  generalize rootMultiplicity 1 (P.map (residue Λ)) = m at e
  obtain ⟨q, rfl⟩ := map_surjective _ residue_surjective q
  rw [dvd_iff_isRoot, IsRoot, eval_one_map, residue_eq_zero_iff, ← d.mem_iff h1, notMem_maximalIdeal, ← d.v_zero] at n
  have x := d.v_X h1
  rw [← d.v_x, ← AlgHom.comp_apply]
  generalize d.x.comp (at' B S φ) = F at n x
  have k : RingHom.ker (mapRingHom (residue Λ)) ≤ ((maximalIdeal Λ).map (algebraMap Λ d.C)).comap F := by
    rw [ker_mapRingHom, ker_residue, Ideal.map_le_iff_le_comap, ← F.comp_algebraMap]; exact Ideal.le_comap_map (f := (F : Λ[X] →+* d.C).comp _)
  have := (d.v_top _).2 (@k (P - (X - 1) ^ m * q) (by simp [e]))
  rw [← add_sub_cancel ((X - 1) ^ m * q) P, map_add, d.v.map_add_supp _ this, map_mul, map_pow, d.v.map_mul, d.v.map_pow, x, n]; simp

theorem regular {c : d.C} (hc : d.v c ≠ ⊤) (𝔞 : Ideal Λ) {R : Type} [CommRing R] [Algebra d.C R] [Module.Flat d.C R] {y : R}
    (h : algebraMap _ R c * y ∈ 𝔞.map ((algebraMap d.C R).comp (algebraMap Λ _))) :
    y ∈ 𝔞.map ((algebraMap d.C R).comp (algebraMap Λ _)) := FlatColon.mem (fun _ => FlatColon.regular d.ne_top (d.cancel hc)) (by rwa [Ideal.map_map]) |> (Ideal.map_map _ _).le

theorem v_le (𝔭 : Ideal Λ) [𝔭.IsPrime] {P θ : d.C} (hP : d.v P ≠ ⊤)
    (h : ∀ 𝔮 : Ideal d.C, 𝔮.IsPrime → 𝔮.comap (algebraMap Λ _) = 𝔭 →
      ∃ s ∉ 𝔮, s * θ ∈ 𝔭.map (algebraMap Λ _) ⊔ Ideal.span {P}) : d.v P ≤ d.v θ := by
  obtain ⟨z, hz⟩ := FlatColon.mem_of_fibre d.ne_top (d.cancel hP) 𝔭 h
  rw [← add_sub_cancel (z * P) θ, d.v.map_add_supp _ ((d.v_top _).2 (Ideal.map_mono (le_maximalIdeal_of_isPrime 𝔭) hz)), d.v.map_mul]
  exact le_add_self

theorem descend (h1 : ord (univ B Λ S φ - 1) = 1) {P H : Λ[X]} {n : ℕ} (hP : P.map (residue Λ) = (1 - X) ^ n) (hn : P.natDegree ≤ n) {a : Λ}
    {𝒪 : Type} [CommRing 𝒪] [IsLocalRing 𝒪] (j : Λ →+* 𝒪) (ha : j a = 0) {t : 𝒪} (ht : P.eval₂ j t = 0)
    (h : ∀ 𝔮 : Ideal d.C, 𝔮.IsPrime → 𝔮.comap (algebraMap Λ _) = (maximalIdeal 𝒪).comap j →
      ∃ s ∉ 𝔮, s * d.x (at' B S φ H) ∈ Ideal.span {algebraMap Λ _ a, d.x (at' B S φ P)}) : H.eval₂ j t = 0 := by
  let _ := (d.x.comp (at' B S φ)).toRingHom.toAlgebra
  have : Module.Flat Λ[X] d.C := d.flat
  let N := (maximalIdeal 𝒪).comap (eval₂RingHom j t)
  have le : N ≤ (maximalIdeal d.C).under Λ[X] := fun Q m => (d.mem_iff h1 Q).2
    (FlatColon.eval_one_mem hP hn (Ideal.IsPrime.ne_top inferInstance) (by simp [N, ht]) m)
  obtain ⟨q, -, pr, ⟨e⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le (maximalIdeal d.C) le
  obtain ⟨s, n, m⟩ := h q pr (Ideal.ext fun a => by
    rw [Ideal.mem_comap, ← (d.x.comp (at' B S φ)).commutes]
    exact (SetLike.ext_iff.1 e _).symm.trans (by simp [N]))
  by_contra H0
  refine n (Ideal.map_le_iff_le_comap.2 e.le (FlatColon.mem (I := .span {algebraMap Λ _ a, P}) (J := N) (a := H) (fun x k u => H0 ?_) ?_))
  · obtain ⟨y, z, k⟩ := Ideal.mem_span_pair.1 k
    exact u.mul_left_eq_zero.1 (by simpa [ha, ht] using congrArg (eval₂RingHom j t) k.symm)
  · rwa [Ideal.map_span, Set.image_pair, mul_comm, show algebraMap Λ[X] d.C (algebraMap Λ _ a) = _ from (d.x.comp (at' B S φ)).commutes a]

end ArtinSoluble.L.Fix.Disc
