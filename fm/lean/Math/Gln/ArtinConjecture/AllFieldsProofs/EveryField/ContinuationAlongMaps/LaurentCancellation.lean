import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Algebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.OverconvergentValueMap
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing

theorem exists_shift_of_mul {S : Type} [CommRing S] [IsNoetherianRing S] (M : Ideal S) {s : S} (hs : s ∈ nonZeroDivisors S) :
    ∃ e : ℕ, ∀ (k : ℕ) (t : S), s * t ∈ M ^ (k + e) → t ∈ M ^ k := by
  obtain ⟨e, he⟩ := Ideal.exists_pow_inf_eq_pow_smul M (Ideal.span {s})
  refine ⟨e, fun k t h => ?_⟩
  have h1 : s * t ∈ M ^ (k + e) • (⊤ : Submodule S S) ⊓ Ideal.span {s} :=
    ⟨by simpa [Ideal.smul_eq_mul] using h, Ideal.mem_span_singleton.2 (dvd_mul_right _ _)⟩
  rw [he (k + e) (by omega), Nat.add_sub_cancel] at h1
  have h2 : M ^ k • (M ^ e • (⊤ : Submodule S S) ⊓ Ideal.span {s}) ≤ Ideal.span {s} * M ^ k := by
    rw [Ideal.smul_eq_mul, mul_comm]; exact Ideal.mul_mono_left inf_le_right
  obtain ⟨u, hu, e'⟩ := Ideal.mem_span_singleton_mul.1 (h2 h1)
  rwa [(mul_cancel_left_mem_nonZeroDivisors hs).1 e'.symm]

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing S] {I : Ideal R} {T : R} {j : S →+* R}

theorem co_j_mul (K : Bdry.Coord I T j) (s : S) (n : ℤ) (a : R) : K.co n (j s * a) = s * K.co n a := by
  rcases lt_or_ge n 0 with h | h
  · simp [K.co_neg h]
  lift n to ℕ using h
  rw [K.co_nat, K.co_nat, map_mul, K.Φ_j, PowerSeries.coeff_C_mul]

variable [IsNoetherianRing S] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal S) S]

theorem coeff_j_mul (K : Bdry.Coord I T j) (s : S) (n : ℤ) (x : Bdry I T) :
    K.coeff n (algebraMap R _ (j s) * x) = s * K.coeff n x := by
  have := K.regular
  refine Bdry.eq_of_terms (maximalIdeal S) (fun x => K.coeff n (algebraMap R _ (j s) * x)) (fun x => s * K.coeff n x)
    (fun k x y h => ?_) (fun k x y h => ?_) (fun a i => ?_) x
  · rw [← map_sub, ← mul_sub]; exact K.coeff_mem (Ideal.mul_mem_left _ _ h) n
  · rw [← mul_sub, ← map_sub]; exact Ideal.mul_mem_left _ _ (K.coeff_mem h n)
  · rw [← mul_assoc, ← map_mul, Bdry.Coord.coeff_term, Bdry.Coord.coeff_term, co_j_mul]

theorem isOver_of_j_mul (K : Bdry.Coord I T j) {s : S} (hs : s ∈ nonZeroDivisors S) {x : Bdry I T}
    (h : (algebraMap R _ (j s) * x).IsOver) : x.IsOver := by
  obtain ⟨c, m, h⟩ := h
  obtain ⟨e, he⟩ := exists_shift_of_mul (maximalIdeal S) hs
  refine ⟨c, m + c * e, K.over_iff.2 fun k n hn => ?_⟩
  have eq : c * (k + e) + m = c * k + (m + c * e) := by ring
  have := K.over_iff.1 h (k + e) n (by rw [eq]; exact hn)
  rw [coeff_j_mul] at this
  exact he (k + 1) _ (by rwa [show k + 1 + e = k + e + 1 by omega])

theorem isOver_of_smul_of_top {p : ℕ} [Fact p.Prime] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
    [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [IsDomain Λ] (E : Edge p G) (hD : E.D = ⊤) {a : Λ} (ne : a ≠ 0)
    {x : E.𝔸 Λ} (h : (a • x).IsOver) : x.IsOver := by
  refine isOver_of_j_mul (E.coord Λ hD) (Iwasawa.algebraMap_mem_nonZeroDivisors (G := E.D₀) (mem_nonZeroDivisors_of_ne_zero ne)) ?_
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G) (E.𝔸 Λ)] at h
  rwa [show (Iwasawa.push Λ E.incl₀).toRingHom (algebraMap Λ (Iwasawa Λ E.D₀) a) = algebraMap Λ (Iwasawa Λ G) a from
    (Iwasawa.push Λ E.incl₀).commutes a]

end ArtinAllFieldsProofs.OverconvergentValueMap
