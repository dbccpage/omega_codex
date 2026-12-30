import Gln.ForMathlib.CommutativeAlgebra.Affine.Nullstellensatz
import Gln.ForMathlib.CommutativeAlgebra.Localization.Specialization
import Gln.ForMathlib.Field.Embedding
import Gln.ForMathlib.Valuation.Place.Composite
import Gln.ForMathlib.Valuation.IntegralClosure.Basic

open IsLocalRing

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [IsAlgClosed E]

theorem ValuationSubring.exists_minimal_superset (s : Set K) :
    ∃ O : ValuationSubring K, Minimal (fun V : ValuationSubring K ↦ s ⊆ V) O := by
  refine zorn_le₀ (α := (ValuationSubring K)ᵒᵈ) {V : ValuationSubring K | s ⊆ V}
    fun (c : Set (ValuationSubring K)) subset chain ↦ ?_
  have mem_or_inv_mem (x : K) : (∀ V ∈ c, x ∈ V) ∨ ∀ V ∈ c, x⁻¹ ∈ V := by
    by_contra! ⟨⟨V, hV, notMem⟩, W, hW, inv_notMem⟩
    obtain le | le : W ≤ V ∨ V ≤ W := chain.total hV hW
    · exact (W.mem_or_inv_mem x).elim (notMem <| le ·) inv_notMem
    · exact (V.mem_or_inv_mem x).elim notMem (inv_notMem <| le ·)
  let O : ValuationSubring K := ⟨⨅ V ∈ c, V.toSubring, by simpa using mem_or_inv_mem⟩
  have mem_iff (x : K) : x ∈ O ↔ ∀ V ∈ c, x ∈ V := by simp [O, ← mem_toSubring, Subring.mem_iInf]
  exact ⟨O, fun x hx ↦ (mem_iff x).2 fun V hV ↦ subset hV hx,
    fun V hV x hx ↦ (mem_iff x).1 hx V hV⟩

theorem RingHom.exists_valuationSubring_isIntegral_residue (φ : A →+* K) :
    ∃ (O : ValuationSubring K) (ψ : A →+* O), (∀ a, ψ a = φ a) ∧
      ((residue O).comp ψ).IsIntegral := by
  obtain ⟨O, minimal⟩ := ValuationSubring.exists_minimal_superset (Set.range φ)
  let ψ : A →+* O := φ.codRestrict O fun a ↦ minimal.prop ⟨a, rfl⟩
  let := ((residue O).comp ψ).toAlgebra
  refine ⟨O, ψ, fun _ ↦ rfl, residue_surjective.forall.2 fun x ↦
    isIntegral_iff_forall_mem_valuationSubring.2 fun U hU ↦ ?_⟩
  have le : O ≤ O.composite U := minimal.le_of_le
    (Set.range_subset_iff.2 fun a ↦ (O.coe_mem_composite_iff U (ψ a)).2 (hU a)) (O.composite_le U)
  exact (O.coe_mem_composite_iff U x).1 (le x.2)

theorem RingHom.exists_valuationSubring_of_ker_le (φ : A →+* K) (f : A →+* E)
    (h : RingHom.ker φ ≤ RingHom.ker f) :
    ∃ (O : ValuationSubring K) (ψ : A →+* O) (z : O →+* E), IsLocalHom z ∧
      (∀ a, ψ a = φ a) ∧ ∀ a, z (ψ a) = f a := by
  have := RingHom.ker_isPrime f
  let S := Localization.AtPrime (RingHom.ker f)
  let φₛ : S →+* K := IsLocalization.lift (M := (ker f).primeCompl) (g := φ)
    fun a ↦ Ne.isUnit fun zero ↦ a.2 (h zero)
  let fₛ : S →+* E := IsLocalization.lift (M := (ker f).primeCompl) (g := f) fun a ↦ Ne.isUnit a.2
  obtain ⟨O, ψ, coe_ψ, integral⟩ := φₛ.exists_valuationSubring_isIntegral_residue
  algebraize [(residue O).comp ψ]
  have ker_le : ker (algebraMap S (ResidueField O)) ≤ ker fₛ := calc
    _ ≤ maximalIdeal S := le_maximalIdeal (ker_ne_top _)
    _ = (ker f).map (algebraMap A S) := Localization.AtPrime.map_eq_maximalIdeal.symm
    _ ≤ ker fₛ := Ideal.map_le_iff_le_comap.2 fun a ha ↦ by simpa [fₛ]
  obtain ⟨z, hz, -⟩ := IsAlgClosed.exists_ringHom_extend_of_isIntegral fₛ ker_le
  exact ⟨O, ψ.comp (algebraMap A S), z.comp (residue O), inferInstance,
    fun a ↦ (coe_ψ _).trans (IsLocalization.lift_eq ..),
    fun a ↦ (RingHom.congr_fun hz _).trans (IsLocalization.lift_eq ..)⟩

theorem Ideal.exists_valuationSubring_lt_one_iff (p : Ideal A) [p.IsPrime]
    (j : A →+* K) (hp : RingHom.ker j ≤ p) :
    ∃ O : ValuationSubring K, ∀ a, j a ∈ O ∧ (O.valuation (j a) < 1 ↔ a ∈ p) := by
  have units (s : p.primeCompl) : IsUnit (j s) := Ne.isUnit fun zero ↦ s.2 (hp zero)
  let f : Localization.AtPrime p →+* K := IsLocalization.lift units
  obtain ⟨O, mem, _⟩ := exists_factor_valuationRing f
  refine ⟨O, fun a ↦ ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime p) units,
    ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p]
  exact ⟨mem _,
    (O.valuation_lt_one_iff _).symm.trans (map_mem_nonunits_iff (f.codRestrict _ mem) _)⟩
