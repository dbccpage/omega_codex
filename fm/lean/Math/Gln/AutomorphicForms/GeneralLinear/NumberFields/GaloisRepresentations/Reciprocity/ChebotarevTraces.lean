import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Defs
import Gln.GaussianModel.FiniteCovers.Main

open NumberField Filter RamanujanSelberg Matrix Topology Polynomial
noncomputable section
namespace GeneralLinearForms.Reciprocity
open GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.LanglandsGroupStatements (pol)
open FiniteCoverTheory.Statement (GaloisGroup HasPolynomial)

theorem Traces.finite {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M] (g : Gal(M/K))
    {Q : Pl K → Prop} (hQ : ∀ᶠ v in cofinite, Q v) : ∃ (v : Pl K) (P : Ideal (𝓞 M)), Q v ∧ P.IsMaximal ∧ P.LiesOver v.asIdeal ∧
      FiniteCoverTheory.Forms.AllPrimesCuspForms.IsFrob P (v.asIdeal.absNorm ^ 1) g := by
  obtain ⟨S, hS⟩ := (eventually_cofinite.1 hQ).exists_finset
  have m : 0 < ∏ v ∈ S, v.asIdeal.absNorm := Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  obtain ⟨P, ⟨hP, pr, fr⟩, aw⟩ := ((Takagi.chebotarev g).and_eventually
    ((Takagi.tendsto_under (K := K) (M := M)).eventually (Takagi.eventually_away m))).exists
  unfold GaussianFoundations.Artin.Away at aw
  obtain ⟨v, e⟩ : ∃ v : Pl K, v.asIdeal = P.under (𝓞 K) :=
    ⟨⟨P.under (𝓞 K), inferInstance, fun e => by rw [e, Ideal.absNorm_bot] at pr; exact Nat.not_prime_zero pr⟩, rfl⟩
  rw [← e] at aw pr
  have hv : Q v := by
    by_contra h
    have d := Finset.dvd_prod_of_mem (fun v : Pl K => v.asIdeal.absNorm) ((hS v).2 h)
    exact pr.one_lt.ne' (aw.eq_one_of_dvd d)
  refine ⟨v, P, hv, hP, ⟨e⟩, fun x => ?_⟩
  have := fr x
  rw [MulSemiringAction.toAlgHom_apply, ← e] at this
  rwa [pow_one, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem Traces.lift {K : Type} [Field K] [NumberField K] (M : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K M] [Normal K M] (g : Gal(M/K))
    {Q : Pl K → Prop} (hQ : ∀ᶠ v in cofinite, Q v) : ∃ σ, AlgEquiv.restrictNormalHom M σ = g ∧ ∃ v, Q v ∧ IsArithmeticFrobenius v σ := by
  have : NumberField M := NumberField.of_module_finite K M
  have : IsGalois K M := {}
  obtain ⟨v, P, hv, _, _, fr⟩ := Traces.finite g hQ
  obtain ⟨𝔓, h𝔓, lo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (AlgebraicClosure K)) P
  have lo' : 𝔓.LiesOver v.asIdeal := Ideal.LiesOver.trans 𝔓 P _
  obtain rfl := lo.over
  obtain ⟨σ, e, f⟩ := FiniteCoverTheory.Forms.AllPrimesCuspForms.IsFrob.lift M v 1 fr
  rw [pow_one] at f
  exact ⟨σ, e, v, hv, 𝔓, inferInstance, lo', f⟩

theorem s_dense (K : Type) [Field K] [NumberField K] : St_dense K := fun Q hQ => by
  refine dense_iff_inter_open.2 fun U hU ⟨σ₀, h₀⟩ => ?_
  have n : (fun τ => σ₀ * τ) ⁻¹' U ∈ 𝓝 (1 : GaloisGroup K) :=
    (hU.preimage (continuous_const_mul σ₀)).mem_nhds (by simpa using h₀)
  obtain ⟨M, _, _, hM⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) _).1 n
  obtain ⟨σ, e, f⟩ := Traces.lift M (AlgEquiv.restrictNormalHom M σ₀) hQ
  have : σ₀⁻¹ * σ ∈ M.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
  exact ⟨σ, by simpa using hM this, f⟩

namespace Traces
variable {K : Type} [Field K] [NumberField K] {k : Type} [Field k] {d : ℕ}

theorem frob (v : Pl K) : ∃ σ, IsArithmeticFrobenius v σ := by
  obtain ⟨𝔓, a, b, σ, c⟩ := FiniteCoverTheory.Main.frobenius_exists K v
  exact ⟨σ, 𝔓, a, b, c⟩

theorem charpoly_eq {r : GaloisGroup K → GL (Fin d) k} {v P σ} (h : HasPolynomial r v P) (f : IsArithmeticFrobenius v σ) : (r σ).val.charpoly = P := by
  obtain ⟨𝔓, a, b, c⟩ := f
  exact (h 𝔓 a b σ).2 c

theorem unique {r : GaloisGroup K → GL (Fin d) k} {v P P'} (h : HasPolynomial r v P) (h' : HasPolynomial r v P') : P = P' := by
  obtain ⟨σ, f⟩ := frob v
  exact (charpoly_eq h f).symm.trans (charpoly_eq h' f)

theorem roots_pol (φ : ℂ →+* k) (s : Multiset ℂ) : ((pol s).map φ).roots = s.map φ := by
  rw [← roots_multiset_prod_X_sub_C (s.map φ)]
  simp [pol, Polynomial.map_multiset_prod, Multiset.map_map]

theorem trace_eq [IsAlgClosed k] {r : GaloisGroup K → GL (Fin d) k} {φ : ℂ →+* k} {v s σ} (h : HasPolynomial r v ((pol s).map φ)) (f : IsArithmeticFrobenius v σ) :
    (r σ).val.trace = φ s.sum := by
  rw [trace_eq_sum_roots_charpoly, charpoly_eq h f, roots_pol, map_multiset_sum]

theorem continuous_trace [TopologicalSpace k] [IsTopologicalRing k] (r : Rep K k d) : Continuous fun σ => (r σ).val.trace :=
  (Units.continuous_val.comp r.continuous).matrix_trace

variable {ℓ : ℕ} [Fact ℓ.Prime]
def extend (V : Rep K ℚ_[ℓ] d) : Rep K (PadicAlgCl ℓ) d where
  toMonoidHom := (GeneralLinearGroup.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))).comp V.toMonoidHom
  continuous_toFun := (Continuous.units_map _ (continuous_id.matrix_map (continuous_algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)))).comp V.continuous

theorem extend_val (V : Rep K ℚ_[ℓ] d) (σ) : (extend V σ).val = (V σ).val.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := rfl

theorem extend_has {V : Rep K ℚ_[ℓ] d} {v P} (h : HasPolynomial V v P) : HasPolynomial (extend V) v (P.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))) :=
  fun 𝔓 a b σ => ⟨fun c => Units.ext (by rw [extend_val, (h 𝔓 a b σ).1 c]; simp), fun c => by rw [extend_val, charpoly_map, (h 𝔓 a b σ).2 c]⟩

end Traces
open Traces

theorem s_tr (K : Type) [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : St_tr K j where
  sum d s r n u β h h' := by
    refine congrFun (Continuous.ext_on (s_dense K _ (h.and (eventually_all.2 h'))) (continuous_trace r)
      (continuous_finsetSum _ fun i _ => continuous_trace (u i)) ?_)
    rintro σ ⟨v, ⟨a, b⟩, f⟩
    simp only [trace_eq a f, fun i => trace_eq (b i) f, Finset.sum_apply, Multiset.sum_sum, map_sum]
  iso d r r' v P := by
    rintro ⟨A, e⟩ h 𝔓 a b σ
    refine ⟨fun c => by rw [e, (h 𝔓 a b σ).1 c, mul_one, mul_inv_cancel], fun c => ?_⟩
    rw [e, ← (h 𝔓 a b σ).2 c, Units.val_mul, Units.val_mul, coe_units_inv, charpoly_units_conj]
  inj d r β β' h h' := (h.and h').mono fun v ⟨a, b⟩ => by
    have := congrArg roots (unique a b)
    rw [roots_pol, roots_pol] at this
    exact Multiset.map_injective (RingHom.injective _) this
  card d n r β h h' := by
    obtain ⟨σ, v, ⟨a, b⟩, f⟩ := (s_dense K _ (h.and h')).nonempty
    have := congrArg natDegree (charpoly_eq a f)
    rwa [charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_map, pol, natDegree_multiset_prod_X_sub_C_eq_card, b] at this
  base m d V h := by
    refine ⟨extend V, ⟨h.1.mono fun v ⟨P, a⟩ => ⟨_, extend_has a⟩, m, d, V, h, 0, 1, fun σ => ?_⟩, fun β g => (h.1.and g).mono fun v ⟨⟨P, a⟩, b⟩ => ⟨P, a, ?_⟩⟩
    · simp [extend_val, Matrix.trace]
    · rw [← Polynomial.map_map, unique (extend_has a) b, Polynomial.map_map]
      simp

end GeneralLinearForms.Reciprocity
