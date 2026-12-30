import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginClassIdeal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginClassDescent
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FamilyExistence
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
namespace ArtinSoluble.L.Fix
open Lines Matrix Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {E : ImagQuad p} {S Z : Set (Place p)} {A R ι ν : Type} [CommRing A] [CA.IsCNL A]
  [CommRing R] [IsLocalRing R] [Algebra A R] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype ν] [DecidableEq ν]

theorem line_of_simple {M : Matrix ν ν R} (h0 : M.charpolyRev.eval 1 = 0) (h1 : IsUnit (M.charpolyRev.derivative.eval 1)) :
    ∃ ℓ, IsLineMat 1 M ℓ 0 0 := by
  have this (N) : ∀ P : R[X], P.natDegree ≤ N → (P.reflect N).eval 1 = P.eval 1 ∧
      (P.reflect N).derivative.eval 1 = N * P.eval 1 - P.derivative.eval 1 := by
    refine induction_with_natDegree_le _ N (by simp) (fun n r _ h => ?_) fun f g _ _ a b => ?_
    · simp [revAt_le h, derivative_X_pow, Nat.cast_sub h]; ring
    · simp [a, b]; ring
  obtain ⟨a, b⟩ := this _ _ M.charpoly_natDegree_eq_dim.le
  rw [D.FamilyExistence₇.charpolyRev_eq] at h0 h1
  rw [a] at h0
  exact D.FamilyExistence₇.exists_line h0 (by simpa [b, h0] using h1)

theorem line_pow [Nonempty ν] (hp : ¬ IsUnit (p : R)) {M : Matrix ν ν R} {ℓ} (h : IsLineMat 1 M ℓ 0 0) (n : ℕ) :
    IsLineMat 1 (M ^ p ^ n) ℓ 0 0 := by
  obtain ⟨e, h1, h2⟩ := h.exists_fixed
  have h3 : ℓ ᵥ* M = ℓ := by simpa using h.vecMul_φ
  refine ⟨h.vecMul_τ, ?_, e, h1, ?_⟩
  · induction p ^ n with
    | zero => simp
    | succ m ih => rwa [pow_succ', ← vecMul_vecMul, h3]
  have : CharP (ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rwa [← map_natCast (residue R), residue_eq_zero_iff])
  have u := ((h.isUnit h1).map (residue R).mapMatrix).pow (p ^ n)
  have c : Commute M (vecMulVec e ℓ) := by rw [commute_iff_eq, mul_vecMulVec, vecMulVec_mul, h2, h3]
  have i : IsIdempotentElem (vecMulVec e ℓ) := by rw [IsIdempotentElem, vecMulVec_mul_vecMulVec, h1, one_smul]
  rw [add_zero, one_smul] at u ⊢
  rw [map_add, add_pow_char_pow_of_commute _ _ ((c.sub_left (.one_left _)).map _),
    (i.map _).pow_eq (NeZero.ne _), map_sub, map_one, sub_pow_char_pow_of_commute _ _ (.one_right _), one_pow] at u
  rwa [isUnit_iff_isUnit_det, ← isUnit_map_iff (residue R), RingHom.map_det, ← isUnit_iff_isUnit_det, map_add, map_sub, map_pow, map_one]

theorem IsKolyvaginClasses.mem_span {W : MatRep K.toSubgroup ν R} {Q : ι → Marked p} {ℓ : ι → ν → R} {Θ c : R} {κ} {g₀ : K.toSubgroup}
    (h : IsKolyvaginClasses A W S Q ℓ Θ κ) (hL : W.Lined A E S Z Q ℓ)
    (hQ : Rigid A (W.base (ResidueField R)) S Q fun i => algebraMap R (ResidueField R) ∘ ℓ i) (hc : W g₀ = c • 1) (hu : IsUnit (c - 1))
    {z : Place p} (hz : z ∈ S) (hf : z.IsFixed) (hp : z ∉ pPlaces p) {τ φ : K.toSubgroup} (hτ : (τ : 𝔾 p) ∈ z.I) (hφ : z.IsFrob K φ)
    {x : R} (hx : x ∈ nonZeroDivisors R) (hW : W τ = (1 + x) • 1)
    (hI : ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ z.I → ∃ n : ℕ, W g = (1 + x) ^ n • 1)
    (reg : ∀ (n : ℕ) y, x ∣ (1 - n • W φ).det * y → x ∣ y)
    (sep : ¬ IsUnit ((W φ).charpolyRev.eval 1) → IsUnit ((W φ).charpolyRev.derivative.eval 1)) :
    Θ ∈ Ideal.span {x, (W φ).charpolyRev.eval 1} := by
  have unr (I : Ideal R) (hx : x ∈ I) (g : K.toSubgroup) (hg : (g : 𝔾 p) ∈ z.I) : W.base (R ⧸ I) g = 1 := by
    obtain ⟨n, e⟩ := hI g hg
    simp [e, smul_one_eq_diagonal, Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have loc : ∀ k ∈ W.cocycles A (S ∪ primes K Q), ∀ n, x ∣ k τ n := fun k hk i => by
    let R' := R ⧸ Ideal.span {x}
    obtain ⟨n, e⟩ := exists_tame_rel (h := fun g => algebraMap R R' ∘ k g) hf hp hφ ((hL.rep.mono Set.subset_union_left).base R')
      (unr _ (Ideal.mem_span_singleton_self x)) (IsContCocycle.map hk ((IsScalarTower.toAlgHom A R R').toLinearMap.compLeft ν)
        fun g v => funext ((algebraMap R R').map_mulVec (W g) v)) hτ
    have d (j) : x ∣ ((1 - n • W φ) *ᵥ k τ) j := by
      rw [← Ideal.Quotient.eq_zero_iff_dvd, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, map_sub, map_nsmul,
        RingHom.map_mulVec, sub_eq_zero]
      exact congrFun e j
    have : x ∣ ((1 - n • W φ).adjugate *ᵥ (1 - n • W φ) *ᵥ k τ) i := Finset.dvd_sum fun j _ => (d j).mul_left _
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec] at this
    exact reg n _ this
  set I := Ideal.span {x, (W φ).charpolyRev.eval 1}
  have m : (W φ).charpolyRev.eval 1 ∈ I := Ideal.subset_span (.inr rfl)
  by_cases top : I = ⊤
  · simp [top]
  have := Ideal.Quotient.nontrivial_iff.2 top
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  obtain ⟨l, hl⟩ := line_of_simple (M := W.base (R ⧸ I) φ)
    (by rw [MatRep.map_apply, Amitsur.charpolyRev_map, eval_one_map]; exact Ideal.Quotient.eq_zero_iff_mem.2 m)
    (by rw [MatRep.map_apply, Amitsur.charpolyRev_map, derivative_map, eval_one_map]
        exact (sep fun u => top (I.eq_top_of_isUnit_mem m u)).map _)
  obtain ⟨e, h1, h2⟩ := hl.exists_fixed
  have co := (hL.rep.base (R ⧸ I)).cobd e
  have inv (g : K.toSubgroup) (hg : g • z = z) : W.base (R ⧸ I) g *ᵥ e = e := by
    obtain ⟨g', a, b⟩ := hφ.D_le (isClosed_map_subtype (H := co.zeros) co.cont.isClosed_zero)
      (fun g hg => ⟨⟨g, hg.2⟩, sub_eq_zero.2 (show W.base (R ⧸ I) _ *ᵥ e = e by
        rw [unr I (Ideal.subset_span (.inl rfl)) _ hg.1, one_mulVec]), rfl⟩) ⟨φ, sub_eq_zero.2 h2, rfl⟩
      (show (g : 𝔾 p) ∈ z.D ⊓ K from ⟨hg, g.2⟩)
    obtain rfl := Subtype.ext b
    exact sub_eq_zero.1 a
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective.comp_left e
  have k := h.kills hL hQ hc hu hz hp (z.I_le_D hτ) hx hW loc I (e := e) fun g hg n => by
    rw [← Ideal.Quotient.eq, RingHom.map_mulVec]; exact congrFun (inv g hg) n
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← mul_one (Ideal.Quotient.mk I Θ), ← h1, dotProduct, Finset.mul_sum]
  exact Finset.sum_eq_zero fun n _ => (mul_left_comm _ _ _).trans (mul_eq_zero_of_right _ (Ideal.Quotient.eq_zero_iff_mem.2 (k n)))

end ArtinSoluble.L.Fix
