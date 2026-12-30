import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Meromorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.LocalFactorComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ReflectedOrders
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Theorem
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters

open NumberField Filter Complex RamanujanSelberg Matrix
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open Automorphic (IsChar ind)

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem hasRoots {k : Type} [Field k] [NumberField k] (api : LocalRootRules k) (f : Form k) (β) (e : Eigen f) (h : Arcs.HasRoots f β) : IsWeaklyAutomorphic (FunctorialLifts₂.sat f) ∧ lr (FunctorialLifts₂.sat f) = β := by
  have := s_Ra_adelesLocallyCompact k
  have H : Has ⟨1, fun _ => f, 0⟩ (FunctorialLifts₂.sat f) := ⟨fun _ => rfl, e.mono fun v hv => ⟨fun _ => FunctorialLifts₂.sat f v, fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat hv, by simp⟩⟩
  refine ⟨(api.sat _ _ H).1, funext fun v => ?_⟩
  obtain ⟨h0, o, ho, hc⟩ := h v
  refine api.eq _ _ _ ⟨_, fun _ => o, H, fun _ => ho, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | z0
  · simpa using h0
  have hq : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  have e1 : SatakeSystemBackground.ht v z < 1 / 2 ↔ ‖z‖ ^ 2 < q v := by
    rw [SatakeSystemBackground.ht, div_lt_iff₀ (Real.log_pos hq), ← Real.log_lt_log_iff (pow_pos (norm_pos_iff.2 z0) 2) (by linarith), Real.log_pow]
    push_cast; constructor <;> intro <;> linarith
  obtain ⟨a, b⟩ := s_WhittakerRays_St_o1 k v f o e ho z z0
  rw [hc z z0]
  simp only [Finset.univ_unique, Finset.sum_singleton, ne_eq, z0, not_false_eq_true, true_and]
  split_ifs with l
  · have := mt b (e1.2 l).not_gt
    omega
  · have := mt (fun h => e1.1 (s_WhittakerRays_St_half k v f z (a.1 h))) l
    omega

theorem schur {H : Type} [Group H] [TopologicalSpace H] {d : ℕ} (hd : 0 < d) (ρ : Param H d)
    (h : ∀ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ x ∈ V, (ρ g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤) : Schur ρ := by
  by_contra n
  obtain ⟨P, p, p0, p1, c⟩ := exists_proj hd ρ n
  rcases h (LinearMap.ker P.toLin') fun g x hx => by
    rw [LinearMap.mem_ker, toLin'_apply] at hx ⊢
    rw [mulVec_mulVec, (c g).eq, ← mulVec_mulVec, hx, mulVec_zero] with e | e
  · refine p1 (toLin'.injective (LinearMap.ext fun x => LinearMap.ker_eq_bot.1 e ?_))
    simp [mulVec_sub, p.isIdempotentElem.eq]
  · exact p0 (toLin'.injective (by simpa using e))

theorem roots_eq {d : ℕ} (U : unitaryGroup (Fin d) ℂ) {a : Multiset ℂ} (h0 : 0 ∉ a) (h : ∀ j : ℕ+, (U ^ (j : ℕ)).val.trace = ps j a) : U.val.charpoly.roots = a := by
  refine vandermonde_moment_uniqueness.2 _ _ (fun z => (Multiset.mem_add.1 z).elim (fun z => ?_) h0) fun j hj => (uni_pow U j).trans (h ⟨j, hj⟩)
  have := (Polynomial.mem_roots'.1 z).2
  rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero] at this
  exact (UnitaryGroup.det_isUnit U).ne_zero (by rw [det_eq_sign_charpoly_coeff, this, mul_zero])

theorem Analytic.exact {Z : Flow} {θ X} {A : C(Z, ℂ) → LFunctionData} (an : Analytic θ X A) {d} {ψ : C(Z, ℂ)} (c : IsChar d ψ) {γ} (wa : IsWeaklyAutomorphic γ) (m : HasFrobeniusEigenvalues₂ θ ψ γ) :
    ∀ p (j : ℕ+), (X p).E j ψ = sm (lr γ) p j := by
  refine s_cmp s_refl (s_lr ℚ (GeneralLinearForms.main.1.2 ℚ).1) _ _ wa ?_ ?_
  · simpa only [an.terms _ ψ c] using deligneSerrePremise_holds _ _ (an.ok _ ψ c)
  · filter_upwards [an.const _ ψ c, m] with p h1 h2 j
    rw [← h2, (X p).smul (ψ := 1) fun u hu => (h1 j u hu).trans (mul_one _).symm, an.one, mul_one]

theorem ind_frob {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] (Λ : Labels N K) {d}
    (ρ : Param Λ.group d) {γ : Sys K} (hγ : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = γ v) :
    ∃ ψ : C(Z, ℂ), IsChar (Module.finrank ℚ K * d) ψ ∧ (⇑ψ = ind fun u => (ρ u).val.trace) ∧ ∀ᶠ p in cofinite, ∀ j : ℕ+, ψ (frob N p ^ (j : ℕ)) = sm γ p j := by
  have o : IsOpen (Λ.group : Set Z) := Λ.2
  have := Automorphic.Curve.finite_cosets o
  have := Subgroup.finiteIndex_of_finite_quotient (H := Λ.group)
  let χ : Λ.group → ℂ := fun u => (ρ u).val.trace
  have hd : IsChar d χ := Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun _ => rfl⟩
  have c := SteinbergRankThree.Full.isChar_induced o hd
  refine ⟨⟨_, c.continuous⟩, Λ.index ▸ c, rfl, ?_⟩
  filter_upwards [Λ.cycles, Maass.Legs.eventually_primesAbove.2 hγ] with p hc hγ k
  obtain ⟨g, hg, hu⟩ := hc _ (isFrobenius_frob N p)
  choose u hu cu using hu
  have pw (v) : ((g v)⁻¹ * frob N p * g v) ^ LanglandsGroupTheory.primeDegree v.1 = u v := by rw [hu]; simpa using conj_pow (a := (g v)⁻¹)
  refine (Automorphic.Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, hg⟩ Function.surjective_id (fun v => primeDegree_pos v.1) pw
    (by rintro w _ rfl; exact ⟨w.2, rfl⟩) hd.map_conj (IsConj.refl _)).trans ?_
  rw [sm, show {v : RamanujanSelberg.Pl K | ((p : ℕ) : 𝓞 K) ∈ v.asIdeal} = ↑(Maass.Legs.primesAbove K p) from Set.ext fun _ => Maass.Legs.mem_primesAbove.symm, finsum_mem_coe_finset,
    ← Finset.sum_coe_sort (Maass.Legs.primesAbove K p)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hγ v v.2 (u v) ⟨cu v, p, _, v.2, by simpa using (isFrobenius_frob N p).conj (g v)⁻¹, (pw v).symm⟩, FunctorialLifts₂.ps, uni_pow, ← map_pow]
  rfl

theorem places : ∃ e : Pl ℚ ≃ Nat.Primes, ∀ v, ((e v : ℕ) : 𝓞 ℚ) ∈ v.asIdeal ∧ ∀ γ j, sm γ (e v) j = ps j (γ v) := by
  obtain ⟨e, he⟩ := Cmp.rat_places
  obtain ⟨e', he'⟩ := rational_places_aux_one
  refine ⟨e, e'.surjective.forall.2 fun l => ⟨((he' l).2 _).1.2 (dvd_of_eq ?_), (he _).2⟩⟩
  have t := (he (e' l)).1
  rw [q, (he' l).1] at t
  exact_mod_cast t

end GeneralLinearForms.B
