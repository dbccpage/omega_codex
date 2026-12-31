import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.AlmostAllPlaces

open NumberField Filter RamanujanSelberg Matrix Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial IsMotiveAt)
open FiniteCoverTheory.Join (Identifies under)
open GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems

namespace MotiveRepresentation
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {k : IntermediateField ℚ Qbar} [NumberField k] {e : k ≃+* K}
  {g : GaloisGroup K ≃ₜ* k.fixingSubgroup}

theorem frob_iff (h : Identifies e g) (v : Pl K) (σ) : IsArithmeticFrobenius v σ ↔ IsFrobAt (under e v) (g σ) := by
  rw [IsFrobAt, FiniteCoverTheory.Join.normOf_under]; exact h v σ _

theorem charpoly_eq (j : PadicAlgCl ℓ ≃+* ℂ) {d : ℕ} (A : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ)) :
    A.charpoly = (pol (A.charpoly.map (j : PadicAlgCl ℓ →+* ℂ)).roots).map (j.symm : ℂ →+* PadicAlgCl ℓ) := by
  have := (IsAlgClosed.splits (A.charpoly.map (j : PadicAlgCl ℓ →+* ℂ))).eq_prod_roots_of_monic (A.charpoly_monic.map _)
  rw [pol, ← this, Polynomial.map_map]; simp

theorem trace_eq (j : PadicAlgCl ℓ ≃+* ℂ) {d : ℕ} (A : Matrix (Fin d) (Fin d) (PadicAlgCl ℓ)) :
    j A.trace = (A.charpoly.map (j : PadicAlgCl ℓ →+* ℂ)).roots.sum := by
  rw [← charpoly_map, ← trace_eq_sum_roots_charpoly]; simp [trace]

def units (S : System k ℓ) : k.fixingSubgroup →ₜ* GL (Fin S.r) ℚ_[ℓ] :=
  ⟨S.ρ.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨map_continuous S.ρ, (map_continuous S.ρ).comp continuous_inv⟩⟩

theorem bound {N r : ℕ} (h : 2 ≤ N) (β : ℝ) : (r : ℝ) * (N : ℝ) ^ β ≤ (N : ℝ) ^ (r + ⌈β⌉₊) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast one_le_two.trans h
  rw [pow_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact_mod_cast (Nat.lt_pow_self h).le
  · rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil β)

theorem integralTraces (ι : ℚ_[ℓ] →+* ℂ) (h : Identifies e g) (S : System k ℓ) : IntegralTraces 0 ((units S).comp (g : GaloisGroup K →ₜ* _)) := by
  obtain ⟨β, small⟩ := S.small
  refine ⟨((under e).injective.tendsto_cofinite.eventually S.unramified).mono fun v u =>
    ⟨_, h.hasPolynomial (units S).toMonoidHom (fun σ m => Units.ext (u σ m)) (Ideals.isFrobAt_frobAt _)⟩, S.r + ⌈β⌉₊, ?_⟩
  filter_upwards [FiniteCoverTheory.Join.eventually_goodAt e S] with v good σ f
  obtain ⟨Q, hQ, b⟩ := GaussianFoundations.Fourth.integer_traces k ℓ S _ good
  have hQ := hQ _ ((frob_iff h v σ).1 f)
  have tr : (S.ρ (g σ)).trace = ((-Q.nextCoeff : ℤ) : ℚ_[ℓ]) := by
    rw [trace_eq_neg_charpoly_nextCoeff, hQ, nextCoeff_map (Int.castRingHom ℚ_[ℓ]).injective_int]; simp
  refine ⟨-Q.nextCoeff, by rw [pow_zero, one_mul]; exact tr, ?_⟩
  have := (S.isChar ι).norm_le (g σ).2 (B := (normOf (under e v) : ℝ) ^ β) fun z m => b β small z <| by
    rw [S.eigen_char, hQ, Polynomial.map_map] at m
    rwa [aroots, Subsingleton.elim (algebraMap ℤ ℂ) (ι.comp (Int.castRingHom _))]
  rw [System.dim_char, FiniteCoverTheory.Join.normOf_under, System.char, S.f_eq_char, char_coe] at this
  have t : ι (S.ρ.toMonoidHom (g σ)).trace = ((-Q.nextCoeff : ℤ) : ℂ) := (congrArg ι tr).trans (map_intCast ι _)
  rw [t, Complex.norm_intCast] at this
  exact_mod_cast this.trans (bound (NumberField.HeightOneSpectrum.one_lt_absNorm v) β)

end MotiveRepresentation
open MotiveRepresentation

theorem motiveRepresentation_holds (K : Type) [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : MotiveGivesIrreducibleRep K j := by
  rintro α a ⟨k, _, e, S, U, -, h⟩
  obtain ⟨g, hg⟩ := FiniteCoverTheory.Join.exists_identifies e
  have M : FiniteCoverTheory.Join.Matches e α a U.char := (FiniteCoverTheory.Join.matches_iff U).2 (h.mono fun v h σ => h _ σ (FiniteCoverTheory.Join.asIdeal_under e v))
  obtain ⟨r, -, irr, ker, eig⟩ := FiniteCoverTheory.FrobeniusIntegralMatrices.Reps.exists_continuous (d := U.d) j U.isMotive.isChar U.isMotive.mem_adic (by simp)
  have irr := irr U.isMotive.isIrr
  obtain ⟨R, hR⟩ : ∃ R : Rep K (PadicAlgCl ℓ) U.d, ⇑R = r ∘ g := ⟨r.comp (g : GaloisGroup K →ₜ* _), rfl⟩
  have m : Matches j R (scale a α) := by
    filter_upwards [M, (under e).injective.tendsto_cofinite.eventually S.unramified] with v M u
    rw [hR]
    refine (hg.hasPolynomial_iff r).2 ⟨fun σ i => ker σ ((S.isChar _).kernel_le_of_mem U.char_mem ?_), fun σ f => ?_⟩
    · rw [System.kernel_char, S.f_eq_char]; exact (mem_kernel_char S.semisimple).2 (u σ i)
    · rw [charpoly_eq j, eig, M σ f]; rfl
  refine ⟨U.d, R, ⟨irr.1, fun V s => irr.2 V fun σ => ?_⟩,
    ⟨m.mono fun v h => ⟨_, h⟩, _, _, integralTraces (j.toRingHom.comp (algebraMap ℚ_[ℓ] _)) hg S, ?_⟩, m⟩
  · obtain ⟨σ, rfl⟩ := g.surjective σ; rw [hR] at s; exact s σ
  · obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem U.char_mem
    obtain ⟨d, ρ, hρ⟩ := (IsChar.multiset_sum (s := t) fun f m => (isIrr_of_mem (ht ▸ Multiset.mem_cons_of_mem m)).isChar).map (j.symm : ℂ →+* PadicAlgCl ℓ)
    refine ⟨d, ρ.toHomUnits.comp g.toMulEquiv.toMonoidHom, fun σ => j.injective ?_⟩
    have s := congrFun (S.isChar (j.toRingHom.comp (algebraMap ℚ_[ℓ] _))).sum_pieces (g σ)
    have c := congrFun hρ (g σ)
    rw [ht, Multiset.sum_cons, System.char, S.f_eq_char, char_coe, Pi.add_apply, ← U.isMotive.isChar.sum_eigen (g σ).2, ← eig, ← trace_eq] at s
    rw [char_coe] at c
    rw [map_add, hR]
    refine s.symm.trans (congrArg _ ?_)
    exact (j.apply_symm_apply _).symm.trans (congrArg j c.symm)

end GeneralLinearForms.Reciprocity
