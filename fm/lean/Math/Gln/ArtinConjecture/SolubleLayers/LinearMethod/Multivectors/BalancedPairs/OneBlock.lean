import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Boundary
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PluckerLinearForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Main
noncomputable section
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Loc Function
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {χ ψ : Chars Kˣ ℂ_[p]}
attribute [local instance] Vec.CoefficientExtension₂.ultra
open C.Rec (CompletedUnramifiedIntegers)
variable (C : Type) [NontriviallyNormedField C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]

theorem exists_sqrt (odd : p ≠ 2) {e : Iwasawa (CompletedUnramifiedIntegers p K) G} (he : IsUnit e) : ∃ b : Chars G C → C, Chars.Hol b ∧ (∀ χ, b χ ≠ 0) ∧
    ∀ χ : Chars G ℂ_[p], b (up C χ) ^ 2 = algebraMap ℂ_[p] C (ev (CompletedUnramifiedIntegers p K).subtype e χ)⁻¹ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] ℂ_[p] C
  have := CharacterCase.PluckerOverconvergence.complete (CompletedUnramifiedIntegers p K)
  obtain ⟨e, rfl⟩ := he
  let a := Iwasawa.aug (CompletedUnramifiedIntegers p K) G e
  have ua : IsUnit a := e.isUnit.map _
  have two : IsUnit ((2 : ℕ) : CompletedUnramifiedIntegers p K) := ArtinSoluble.C.Rec.IwasawaFamilies.isUnit_iff.2 <| by
    rw [Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out Nat.prime_two).2 odd)]
  have hen (R : Type) [CommRing R] [IsLocalRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (x : R) (t : IsUnit ((2 : ℕ) : R))
      (n : ¬ IsUnit (1 - x)) : ∃ r, r ^ 2 = x := by
    obtain ⟨r, h, -⟩ := HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal R) _ (Polynomial.monic_X_pow_sub_C x two_ne_zero) 1
      (by simpa using n) (.map _ (by simpa [one_add_one_eq_two] using t))
    exact ⟨r, by simpa [sub_eq_zero] using h⟩
  obtain ⟨r, hr⟩ := hen _ (e⁻¹.1 * algebraMap _ _ a) (map_natCast (algebraMap (CompletedUnramifiedIntegers p K) (Iwasawa (CompletedUnramifiedIntegers p K) G)) 2 ▸ two.map _) fun u => by
    have := u.map (Iwasawa.aug (CompletedUnramifiedIntegers p K) G)
    rw [map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, ← map_mul, e.inv_mul, sub_self] at this
    exact not_isUnit_zero this
  have a0 : a.1 ≠ 0 := (ua.map (CompletedUnramifiedIntegers p K).subtype).ne_zero
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq a.1⁻¹ two_pos
  have pt : IsPoint ((algebraMap ℂ_[p] C).comp (CompletedUnramifiedIntegers p K).subtype) := isPoint_of_norm (fun a => (norm_algebraMap' C _).trans_le (ArtinSoluble.C.Rec.IwasawaFamilies.norm_coe a))
    fun a h => (norm_algebraMap' C _).trans_lt (CharacterCase.PluckerOverconvergence.norm_lt _ a h)
  have sq (χ : Chars G C) : (algebraMap _ C c * pt.evHom (p := p) χ r) ^ 2 = (pt.evHom (p := p) χ e)⁻¹ := by
    rw [mul_pow, ← map_pow, ← map_pow, hc, hr, map_mul, map_units_inv, IsPoint.evHom_apply _ _ (algebraMap _ _ a), ev_algebraMap (p := p),
      mul_left_comm, RingHom.comp_apply, ← map_mul, Subring.subtype_apply, inv_mul_cancel₀ a0, map_one, mul_one]
  refine ⟨fun χ => algebraMap _ C c * pt.evHom (p := p) χ r, .mul (.const _) (pt.hol_ev (p := p) r),
    fun χ => ne_zero_pow two_ne_zero ((sq χ).trans_ne (inv_ne_zero (e.isUnit.map _).ne_zero)), fun χ => ?_⟩
  rw [sq, map_inv₀, inv_inj]
  exact (ev_congr (p := p) _ _ (χ := up C χ) (χ' := χ) fun _ => rfl).trans
    ((CharacterCase.PluckerOverconvergence.isPoint _).map_ev (p := p) (Algebra.ofId ℂ_[p] C) (continuous_algebraMap _ _) _ χ).symm

theorem val_pair {F : Model 𝔈 K} {Fr : Blk.Frame K} {D : Blk.Bd Fr} {κ} {V : Vec.Vectors F .one} {S : Vec.Site K E} {b} (h : CharacterCase.IsPair D κ V S b) :
    ∃ e : Iwasawa (CompletedUnramifiedIntegers p K) G, IsUnit e ∧ ∀ᶠ χ in E.near ℂ_[p], (∀ t, E.val (CompletedUnramifiedIntegers p K).subtype (b t) χ ≠ 0) ∧
      E.val (CompletedUnramifiedIntegers p K).subtype (b true) χ * E.val (CompletedUnramifiedIntegers p K).subtype (b false) χ = ev (CompletedUnramifiedIntegers p K).subtype e χ := by
  obtain ⟨e, u, k⟩ := h.unit
  have pt := CharacterCase.PluckerOverconvergence.isPoint (CompletedUnramifiedIntegers p K)
  refine ⟨e, u, ?_⟩
  filter_upwards [E.val_mul (C := ℂ_[p]) pt (h.isOver true) (h.isOver false), E.val_algebraMap (C := ℂ_[p]) pt] with χ m a
  rw [k, a] at m
  exact ⟨Bool.forall_bool.2 (mul_ne_zero_iff.1 (m.symm.trans_ne (u.map (pt.evHom (p := p) χ)).ne_zero)).symm, m.symm⟩

theorem prod_types {M : Type} [CommMonoid M] (f : Emb p K → M) : (∏ σ ∈ cmType K true, f σ) * ∏ σ ∈ cmType K false, f σ = ∏ σ, f σ :=
  (Fintype.prod_bool _).symm.trans (Finset.prod_fiberwise .univ side f)

theorem posOn_one (F : Model 𝔈 K) (h : IsAlg χ) (pos : ∀ σ, 1 ≤ integerWeights χ σ) (t) : F.PosOn t .one χ := ⟨h, fun _ => (pos _).trans (zero_add _).ge⟩

theorem ratio_unique {Fr : Blk.Frame K} {D : Blk.Bd Fr} {t x y} (n : Blk.Near D.c χ) (h : CharacterCase.Ratio D t χ x) (k : CharacterCase.Ratio D t χ y) : x = y := by
  obtain ⟨M, rfl, h⟩ := h
  obtain ⟨N, rfl, k⟩ := k
  obtain ⟨b, e⟩ := D.basis n
  rw [show M = N from Matrix.ext fun σ => Fintype.linearIndependent_iffₛ.1 ((e ▸ b.linearIndependent).comp _ Subtype.val_injective) _ _
    ((h σ).symm.trans (k σ))]

variable (A : Type) [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) ℂ_[p] A]

theorem rank_one [HasQuad K] (h7 : 7 ≤ p) (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (F : Model 𝔈 K) {Fr : Blk.Frame K} (D : Blk.Bd Fr) (hκ : CharacterCase.Scales Fr 𝔈.toRoots 1) :
    ∃ (m : Bool → ℕ → Chars Kˣ ℂ_[p] → ℂ_[p]) (β : Chars Kˣ C → C), Chars.Hol β ∧ (∀ χ, β χ ≠ 0) ∧
      (∀ χ ψ : Chars Kˣ ℂ_[p], (∀ u : Kˣ, ‖(u : K)‖ = 1 → χ u = ψ u) → β (up C χ) = β (up C ψ) ∧ ∀ t n, m t n χ = m t n ψ) ∧
      ∀ᶠ x in Vec.far 𝔈 K, (∀ σ, 1 ≤ integerWeights x.χ σ) → (∀ t, m t x.n x.χ ≠ 0) ∧
        β (up C x.χ) ^ 2 = algebraMap ℂ_[p] C (m true x.n x.χ * m false x.n x.χ * Vec.gauss F x *
          ((∏ σ, ((integerWeights x.χ σ - 1).toNat.factorial : ℂ_[p])) * (p : ℂ_[p]) ^ (x.n * Vec.size .one x.χ))) ∧
        ∀ t (δ : Kˣ →ₜ* Aˣ), (∀ u : Kˣ, ‖(u : K)‖ = 1 → algebraMap ℂ_[p] A (x.χ u) = δ u) →
          CharacterCase.Ratio D t δ (algebraMap ℂ_[p] A (m t x.n x.χ) * δ Blk.primeUnit₂ ^ (x.n / 2)) := by
  obtain ⟨G, _, _, _, E, S, h⟩ := Vec.exists_isUniv K
  obtain ⟨s, hs⟩ := h.exists_sec
  obtain ⟨V⟩ := Vec.nonempty_vectors h7 F .one
  obtain ⟨b, hb⟩ := CharacterCase.exists_pair h7 mu D hκ V S
  obtain ⟨e, ue, he⟩ := val_pair hb
  obtain ⟨β, hol, ne, sq⟩ := exists_sqrt C (by omega) ue
  refine ⟨fun t n χ => V.u t 1 n χ / (E.val (CompletedUnramifiedIntegers p K).subtype (b t) (χ.comp s) * ∏ σ ∈ cmType K t, ((integerWeights χ σ - 1).toNat.factorial : ℂ_[p])),
    fun χ => β (χ.comp s), hol.comp s, fun _ => ne _, fun χ ψ k => ?_, ?_⟩
  · have : χ.comp s = ψ.comp s := DFunLike.ext _ _ fun g => k _ <| by
      obtain ⟨u, l, rfl⟩ := h.surj g
      exact (congrArg (‖·.1‖) (hs u l)).trans (Pow.norm_of_sub_one l)
    exact ⟨by simp only [← Chars.map_comp, this], fun t n => by simp only [this, weights_congr_units k, V.isScalars.congr t 1 n χ ψ k]⟩
  filter_upwards [h.eventually_far.1 ((S.of_near he).and (eventually_all.2 hb.value)), far_isFar 𝔈 K, far_near 𝔈 K D.c, far_level 𝔈 K,
    V.isScalars.product 1 .one] with x H ⟨j, f⟩ near lev prod pos
  obtain ⟨⟨b0, be⟩, val⟩ := H _ (Pro.lifts f.pro hs)
  have ps := posOn_one F f.isAlg pos
  replace prod := prod ps
  have f0 (t) : ∏ σ ∈ cmType K t, ((integerWeights x.χ σ - 1).toNat.factorial : ℂ_[p]) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have u0 : ∀ t, V.u t 1 x.n x.χ ≠ 0 := Bool.forall_bool.2 ⟨fun z => by simp [z] at prod, fun z => by simp [z] at prod⟩
  refine ⟨fun t => div_ne_zero (u0 t) (mul_ne_zero (b0 t) (f0 t)), (Chars.map_comp _ (norm_algebraMap' C) x.χ s ▸ sq (x.χ.comp s) :).trans (congrArg _ ?_), fun t δ k => ?_⟩
  · rw [← be, ← prod_types]
    have := b0 true; have := b0 false; have := f0 true; have := f0 false
    rw [MonoidHom.one_apply, Units.val_one, one_mul, pow_one] at prod
    field_simp
    exact prod.symm
  obtain ⟨μ, hμ⟩ := D.exp_eq (t := t) (n := x.n / 2) near (by rw [Nat.two_mul_div_two_of_even f.even]; exact lev (by omega)) fun σ _ =>
    ⟨(integerWeights x.χ σ).toNat, by have := pos σ; omega, by rw [f.isAlg σ, ← Int.cast_natCast, Int.toNat_of_nonneg (zero_le_one.trans (pos σ))]⟩
  obtain ⟨y, r, q⟩ := val t (ps t)
  obtain rfl := ratio_unique near r (hμ (f := .id _) x.χ continuous_id (fun _ => rfl) fun _ _ => rfl)
  rw [← mul_assoc, mul_left_inj' (pow_ne_zero _ (Units.ne_zero _))] at q
  simp only [Pi.one_apply, Units.val_one, one_zpow, mul_one, RingHom.id_apply] at q
  rw [q, Finset.prod_coe_sort (cmType K t) fun σ => ((integerWeights x.χ σ - 1).toNat.factorial : ℂ_[p]), mul_div_cancel_left₀ _ (mul_ne_zero (b0 t) (f0 t))]
  exact hμ δ (continuous_algebraMap _ _) (fun _ => (IsScalarTower.algebraMap_apply ..).symm) k

end ArtinSoluble.L.Multivectors.BalancedPairs
