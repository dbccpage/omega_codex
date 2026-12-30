import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.TorsionVectorCount
set_option autoImplicit false
set_option maxHeartbeats 800000

open Matrix Module
open scoped Classical

namespace ArtinGaloisProofs.IntegralLimitGrowth
open ArtinGalois.TateEulerIntegralRep
noncomputable section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def lk {S : Type} [CommRing S] (ψ : ℤ_[p] →+* S) (x : Fin m → S) (y : Fin m → ℤ_[p]) : S := ∑ l, ψ (y l) * x l

theorem semilinearForm_smul {S : Type} [CommRing S] (ψ : ℤ_[p] →+* S) (x : Fin m → S) (c : ℤ_[p]) (y : Fin m → ℤ_[p]) :
    lk ψ x (c • y) = ψ c * lk ψ x y := by
  simp only [lk, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem semilinearForm_single {S : Type} [CommRing S] (ψ : ℤ_[p] →+* S) (x : Fin m → S) (l : Fin m) :
    lk ψ x (Pi.single l 1) = x l := by
  simp [lk, Pi.single_apply]

def pairingKernel {S : Type} [CommRing S] (ψ : ℤ_[p] →+* S) (x : Fin m → S) : Submodule ℤ_[p] (Fin m → ℤ_[p]) where
  carrier := {y | lk ψ x y = 0}
  zero_mem' := by simp [lk]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, lk] at *
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c y hy := by
    simp only [Set.mem_setOf_eq] at *
    rw [semilinearForm_smul, hy, mul_zero]

theorem red {S : Type} [CommRing S] (ψ : ℤ_[p] →+* S) {ι : Type} [Fintype ι] (A : Matrix ι (Fin m) ℤ_[p]) {n : ℕ}
    (snf : Basis.SmithNormalForm (Submodule.span ℤ_[p] (Set.range A)) (Fin m) n) (x : Fin m → S) :
    A.map ψ *ᵥ x = 0 ↔ ∀ i, ψ (snf.a i) * lk ψ x (snf.bM (snf.f i)) = 0 := by
  have e1 : A.map ψ *ᵥ x = 0 ↔ ∀ j, lk ψ x (A j) = 0 := by
    constructor
    · intro h j; have := congrFun h j; simpa [Matrix.mulVec, dotProduct, lk] using this
    · intro h; funext j; simpa [Matrix.mulVec, dotProduct, lk] using h j
  have hN : Submodule.span ℤ_[p] (Set.range fun i => (snf.bN i : Fin m → ℤ_[p])) =
      Submodule.span ℤ_[p] (Set.range A) := by
    have := Submodule.span_image (Submodule.span ℤ_[p] (Set.range A)).subtype (s := Set.range snf.bN)
    rw [snf.bN.span_eq, Submodule.map_subtype_top, ← Set.range_comp] at this
    exact this
  rw [e1]
  have e2 : (∀ j, lk ψ x (A j) = 0) ↔ Submodule.span ℤ_[p] (Set.range A) ≤ pairingKernel ψ x := by
    rw [Submodule.span_le]
    constructor
    · rintro h _ ⟨j, rfl⟩; exact h j
    · intro h j; exact h ⟨j, rfl⟩
  rw [e2]
  constructor
  · intro h i
    have := h (snf.bN i).2
    change lk ψ x _ = 0 at this
    rwa [snf.snf i, semilinearForm_smul] at this
  · intro h
    refine (le_of_eq hN.symm).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact (congrArg (lk ψ x) (snf.snf i)).trans ((semilinearForm_smul ψ x _ _).trans (h i))

def SmithBasisCoordinates {S : Type} [CommRing S] (ψ : ℤ_[p] →+* S) (bM : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) :
    (Fin m → S) →+ (Fin m → S) :=
  AddMonoidHom.mk' (fun x i => lk ψ x (bM i)) (by
    intro x y; funext i; simp [lk, mul_add, Finset.sum_add_distrib])

theorem smithBasisCoordinates_injective {S : Type} [CommRing S] (ψ : ℤ_[p] →+* S) (bM : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) :
    Function.Injective (SmithBasisCoordinates ψ bM) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : ⊤ ≤ pairingKernel ψ x := by
    rw [← bM.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact congrFun hx i
  funext l
  have := h (Submodule.mem_top (x := Pi.single l 1))
  change lk ψ x _ = 0 at this
  rwa [semilinearForm_single] at this

def SmithBasisCoordinatesPadic (bM : Basis (Fin m) ℤ_[p] (Fin m → ℤ_[p])) : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] (Fin m → ℚ_[p]) where
  toFun x i := lk (algebraMap ℤ_[p] ℚ_[p]) x (bM i)
  map_add' x y := by funext i; simp [lk, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [lk, Finset.mul_sum, mul_left_comm]

theorem exists_dvd_pow (x : ℤ_[p]) (hx : x ≠ 0) : ∃ e : ℕ, x ∣ (p : ℤ_[p]) ^ e := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ_[p]ˣ, x = u * (p : ℤ_[p]) ^ x.valuation := ⟨_, PadicInt.unitCoeff_spec hx⟩
  refine ⟨x.valuation, ↑u⁻¹, ?_⟩
  calc (p : ℤ_[p]) ^ x.valuation = (↑u⁻¹ * ↑u) * (p : ℤ_[p]) ^ x.valuation := by simp
    _ = x * ↑u⁻¹ := by rw [mul_assoc, ← hu, mul_comm]

theorem linCount_holds : LinCount p := by
  intro ι _ m A
  obtain ⟨n, snf⟩ := (Submodule.span ℤ_[p] (Set.range A)).smithNormalForm (Pi.basisFun ℤ_[p] (Fin m))
  have ha : ∀ i, snf.a i ≠ 0 := by
    intro i h
    have := snf.snf i
    rw [h, zero_smul] at this
    exact snf.bN.ne_zero i (Subtype.ext this)
  choose e he using fun i => exists_dvd_pow (snf.a i) (ha i)
  set E := ∑ i, e i
  have hE : ∀ i, snf.a i ∣ (p : ℤ_[p]) ^ E := fun i =>
    (he i).trans (pow_dvd_pow _ (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)))
  have hcard : (fun k => Nat.card {x : Fin m → ZMod (p ^ k) // (A.map (PadicInt.toZModPow k)) *ᵥ x = 0}) =
      fun k => Nat.card {y : Fin m → ZMod (p ^ k) // ∀ i, PadicInt.toZModPow k (snf.a i) * y (snf.f i) = 0} := by
    funext k
    have hb : Function.Bijective (SmithBasisCoordinates (PadicInt.toZModPow k) snf.bM) :=
      Finite.injective_iff_bijective.1 (smithBasisCoordinates_injective _ _)
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective _ hb) (fun x => by rw [red _ A snf x]; rfl))
  have hdim : finrank ℚ_[p] (LinearMap.ker (Matrix.toLin' (A.map (algebraMap ℤ_[p] ℚ_[p])))) = m - n := by
    have hinj : Function.Injective (SmithBasisCoordinatesPadic snf.bM) := smithBasisCoordinates_injective (algebraMap ℤ_[p] ℚ_[p]) snf.bM
    have hbij : Function.Bijective (SmithBasisCoordinatesPadic snf.bM) := ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    let eq := LinearEquiv.ofBijective (SmithBasisCoordinatesPadic snf.bM) hbij
    let π : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]) := LinearMap.funLeft ℚ_[p] ℚ_[p] snf.f
    have hmap : (LinearMap.ker (Matrix.toLin' (A.map (algebraMap ℤ_[p] ℚ_[p])))).map (eq : _ →ₗ[ℚ_[p]] _) =
        LinearMap.ker π := by
      ext z
      simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.toLin'_apply]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [red _ A snf v] at hv
        funext i
        have hne : algebraMap ℤ_[p] ℚ_[p] (snf.a i) ≠ 0 := by simpa using ha i
        exact (mul_eq_zero.1 (hv i)).resolve_left hne
      · intro hz
        refine ⟨eq.symm z, ?_, eq.apply_symm_apply z⟩
        rw [red _ A snf]
        intro i
        have h1 : (eq (eq.symm z)) (snf.f i) = 0 := by rw [eq.apply_symm_apply]; exact congrFun hz i
        change _ * (eq (eq.symm z)) (snf.f i) = 0
        rw [h1, mul_zero]
    have hsurj : Function.Surjective π := LinearMap.funLeft_surjective_of_injective _ _ _ snf.f.injective
    have hrk := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk
    rw [← LinearEquiv.finrank_map_eq eq (LinearMap.ker _), hmap]
    omega
  rw [hcard, hdim]
  refine grows_of_sandwich snf.f E (fun k y => ∀ i, PadicInt.toZModPow k (snf.a i) * y (snf.f i) = 0) ?_ ?_
  · intro k y hy i; rw [hy i, mul_zero]
  · intro k y hy i
    obtain ⟨c, hc⟩ := hE i
    have : (p : ZMod (p ^ k)) ^ E = PadicInt.toZModPow k (snf.a i) * PadicInt.toZModPow k c := by
      rw [← map_mul, ← hc, map_pow, map_natCast]
    rw [this, mul_comm (PadicInt.toZModPow k (snf.a i)), mul_assoc, hy i, mul_zero]

end
end ArtinGaloisProofs.IntegralLimitGrowth
