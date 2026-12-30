import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Positive
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
variable {p : ℕ} [Fact p.Prime] {R R' R'' A G H : Type} [CommRing R] [IsCNL R] [CommRing R'] [IsCNL R'] [CommRing R''] [IsCNL R''] [CommRing A]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (f : R →+* R') [IsLocalHom f]

theorem asHom_eq {M N : Type} [Monoid M] [Monoid N] (φ : M →* N) : asHom φ = φ := 
  have h : ∃ ψ : M →* N, ⇑ψ = φ := ⟨φ, rfl⟩; (dif_pos h).trans (DFunLike.coe_injective h.choose_spec)

namespace 𝕆
instance : IsCNL (𝕆 R) := BoundaryRing₂.cnl
instance instPComplete [PComplete p R] : PComplete p (𝕆 R) := BoundaryRing₂.pComplete
instance instIsDomain [IsDomain R] : IsDomain (𝕆 R) := BoundaryRing₂.domain R
instance instFlat : Module.Flat R (𝕆 R) := BoundaryRing₂.flat
instance : IsLocalHom (map f) := BoundaryRing₂.localMap f
theorem maximalIdeal_eq : maximalIdeal (𝕆 R) = (maximalIdeal R).map (algebraMap R _) := BoundaryRing₂.max_eq
theorem isUnit_of {s : R⟦X⟧} : IsUnit (of R s) ↔ s.map (residue R) ≠ 0 := BoundaryRing₂.unitOf
@[simp] theorem of_C (r : R) : of R (.C r) = algebraMap R _ r := BoundaryRing₂.ofC r
@[simp] theorem map_of (s) : map f (of R s) = of R' (s.map f) := BoundaryRing₂.mapOf f s
@[simp] theorem map_map (g : R' →+* R'') [IsLocalHom g] (x) : map g (map f x) = map (g.comp f) x := by
  refine RingHom.congr_fun (f := (map g).comp (map f)) ((BoundaryRing₂.unique ((of R'').comp (PowerSeries.map (g.comp f))) ⟨fun r u => ?_⟩ (by simpa using BoundaryRing₂.isUnit_of_X)).unique
    (RingHom.ext fun s => (congrArg _ (map_of f s)).trans (map_of g _)) (RingHom.ext (map_of _))) x
  refine isUnit_of_map_unit (g.comp f) r ((residue_ne_zero_iff_isUnit _).1 fun z => isUnit_of.1 u ?_)
  change PowerSeries.map _ (PowerSeries.map _ (PowerSeries.C r)) = 0
  rw [map_C, map_C, z, map_zero]
theorem existsUnique_hom (φ : R⟦X⟧ →+* R') (l : IsLocalHom (φ.comp PowerSeries.C)) (u : IsUnit (φ X)) :
    ∃! e : 𝕆 R →+* R', e.comp (of R) = φ := BoundaryRing₂.unique φ l u

theorem isLinear_coeff (k) : IsLinearMap R (coeff (R := R) k) := BoundaryRing₂.lin k
@[simp] theorem coeff_map (k x) : coeff k (map f x) = f (coeff k x) := BoundaryRing₂.coeffMap f k x
theorem coeff_of (k s) : coeff k (of R s) = if 0 ≤ k then s.coeff k.toNat else 0 := BoundaryRing₂.coeffOf k s
theorem mem_map_iff {J : Ideal R} {x : 𝕆 R} : x ∈ J.map (algebraMap R _) ↔ ∀ k, coeff k x ∈ J := BoundaryRing₂.memMap
@[ext] theorem ext {x y : 𝕆 R} (h : ∀ k, coeff k x = coeff k y) : x = y := BoundaryRing₂.ext_coeff₂ h
theorem exists_iff {c : ℤ → R} : (∃ x, ∀ k, coeff k x = c k) ↔ ∀ e : ℕ, ∀ᶠ k in atBot, c k ∈ maximalIdeal R ^ e := BoundaryRing₂.exists_iff'
theorem coeff_mul {J : Ideal R} {x y : 𝕆 R} {a b : ℤ} (hx : ∀ k < a, coeff k x ∈ J) (hy : ∀ k < b, coeff k y ∈ J) (k) :
    coeff k (x * y) - ∑ i ∈ .Icc a (k - b), coeff i x * coeff (k - i) y ∈ J := BoundaryRing₂.coeffMul hx hy k
end 𝕆

include p
theorem mem_map_iff {J : Ideal R} {θ : 𝔸 R G} : θ ∈ J.map (algebraMap R _) ↔ ∀ U g k, co θ U g k ∈ J := 
  BoundaryRing₂.mem_map_iff_forall_measureCoeff_mem.trans (forall_congr' fun _ => QuotientGroup.mk_surjective.forall)
theorem exists_inc_iff {J : Ideal R} {θ : 𝔸 R G} : (∃ u, θ - inc R G u ∈ J.map (algebraMap R _)) ↔ ∀ U g, ∀ k < 0, co θ U g k ∈ J := 
  BoundaryRing₂.existsInc.trans (forall_congr' fun _ => QuotientGroup.mk_surjective.forall)

theorem part_eq_iff {s : Set G} (h : IsClopen s) {θ a : Iwasawa A G} : part s θ = a ↔ Supp s a ∧ Supp sᶜ (θ - a) := (BoundaryRing₂.exists_sat h).choose_spec.part_eq
theorem supp_range_iff [PComplete p A] (φ : H →ₜ* G) {θ : Iwasawa A G} : Supp (Set.range φ) θ ↔ ∃ b, push A φ b = θ := BoundaryRing₂.suppRange φ

variable (U : OpenSubgroup G) (θ θ' : Iwasawa A G)
theorem measureNorm_mul₂ : nm U (θ * θ') = nm U θ * nm U θ' := BoundaryRing₂.measureNorm_mul ..
theorem nm_eq_pow_index_of_supp (h : Supp U θ) : nm U θ = θ ^ U.index := BoundaryRing₂.measureNorm_eq_pow_of_supp θ U h
theorem prime_dvd_measureNorm_sub_pow_index : (p : Iwasawa A G) ∣ nm U θ - θ ^ U.index := BoundaryRing₂.prime_dvd_measureNorm_sub_pow θ U
theorem mapCoeff_measureNorm₂ {A' : Type} [CommRing A'] (a : A →+* A') : mapCoeff G a (nm U θ) = nm U (mapCoeff G a θ) := BoundaryRing₂.mapCoeff_measureNorm ..
theorem push_measureNorm_comap {φ : H →ₜ* G} (h : Function.Surjective φ) (θ) : push A φ (nm (U.comap φ.toMonoidHom φ.continuous) θ) = nm U (push A φ θ) := BoundaryRing₂.push_measureNorm U h θ
theorem evalLevel_measureNorm_eq_prod {C I : Type} [CommRing C] [IsDomain C] [Fintype I] (a : A →+* C) {V : OpenSubgroup G} {χ : G →* Cˣ} (hχ) {ξ : I → G →* Cˣ}
    (inj : Function.Injective ξ) (ker : ∀ i, ∀ g ∈ U, ξ i g = 1) (card : Fintype.card I = U.index) (h : ∀ i, ∀ g ∈ V, (χ * ξ i) g = 1) :
    evalLevel a χ V hχ (proj V (nm U θ)) = ∏ i, evalLevel a (χ * ξ i) V (h i) (proj V θ) := BoundaryRing₂.evalLevel_measureNorm θ U a hχ inj ker card h

end ArtinAllFields.EF.MC
