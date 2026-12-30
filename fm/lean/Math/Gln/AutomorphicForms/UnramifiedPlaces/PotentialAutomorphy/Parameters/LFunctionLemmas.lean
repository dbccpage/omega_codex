import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Statements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Meromorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.LocalFactorComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ReflectedOrders
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.RationalCaseFromSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.ExplicitFormula
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EntireFunction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SumsAndTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SpectraSumsTwists
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Positivity
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.EulerProductSize
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.AnalyticConductorRatio
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.Decomposition
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation
import Gln.AutomorphicForms.GeneralLinear.Assembly.Exponents.Unitarity
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.InducedCharacters

open NumberField Filter Complex RamanujanSelberg Matrix
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open Automorphic (IsChar ind)

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.ParameterLFunctionLemmas
open GeneralLinearForms GeneralLinearForms.B GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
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

theorem exact (U : Main.Unramified ℚ) {Z : Flow} {θ X} {A : C(Z, ℂ) → LFunctionData} (an : Analytic θ X A) {d} {ψ : C(Z, ℂ)} (c : IsChar d ψ) {γ} (wa : IsWeaklyAutomorphic γ) (m : HasFrobeniusEigenvalues₂ θ ψ γ) :
    ∀ p (j : ℕ+), (X p).E j ψ = sm (lr γ) p j := by
  refine s_cmp s_refl (s_lr ℚ U) _ _ wa ?_ ?_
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

theorem list_range (a : Multiset ℂ) : (Multiset.range a.card).map (a.toList.getD · 1) = a := by
  rw [← a.length_toList, Multiset.range, Multiset.map_coe]
  refine (congrArg _ (List.ext_getElem (by simp) fun i _ h => by simp [List.getElem?_eq_getElem h])).trans a.coe_toList

theorem isChar_of_irr {Z : Flow} {n} {φ : C(Z, ℂ)} (h : IsIrr n φ) : 1 ≤ n ∧ IsChar n φ :=
  let ⟨ρ, s, e⟩ := h; ⟨s.1, Automorphic.isChar_iff.2 ⟨ρ.toMonoidHom, ρ.continuous, fun g => (e g).symm⟩⟩

theorem one_of_sig (sig : St_sig) : One := one_of s_roots sig s_obeys s_xi s_closed s_spec s_zeros (s_ratio s_euler) s_pos

theorem exists_character_matching_parameter {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (Λ : Labels N ℚ) {d} (σ : Param Λ.group d) {γ : Sys ℚ}
    (hγ : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (σ u).val.charpoly.roots = γ v) :
    ∃ ψ : C(Z, ℂ), IsChar d ψ ∧ (Schur σ → IsIrr d ψ) ∧ (∀ u : Λ.group, ψ u = (σ u).val.trace) ∧ (∀ z, z ∈ Λ.group) ∧ HasFrobeniusEigenvalues₂ (frob N) ψ γ := by
  have top : ∀ z, z ∈ Λ.group := fun z => by rw [Subgroup.index_eq_one.1 (Λ.index.trans (Module.finrank_self ℚ))]; trivial
  let i : Z →ₜ* Λ.group := ⟨(MonoidHom.id Z).codRestrict _ top, continuous_id.subtype_mk _⟩
  let ψ : C(Z, ℂ) := ⟨fun z => (σ (i z)).val.trace, (continuous_subtype_val.comp (σ.continuous.comp i.continuous)).matrix_trace⟩
  obtain ⟨e, he⟩ := Cmp.rat_places
  have fr : ∀ᶠ v in cofinite, Λ.IsFrob v (i (frob N (e v))) := by
    filter_upwards [e.injective.tendsto_cofinite.eventually Λ.eventually_prime] with v h
    obtain ⟨w, hw, dv, u, hu, h'⟩ := h _ (isFrobenius_frob N _)
    obtain ⟨e', he'⟩ := rational_places_aux_one
    obtain ⟨l, rfl⟩ := e'.surjective w
    have : (l : ℕ) = e v := (Nat.prime_dvd_prime_iff_eq l.2 (e v).2).1 (((he' l).2 _).1.1 (Maass.Legs.mem_primesAbove.1 hw))
    obtain rfl : e' l = v := e.injective (Subtype.ext (by have t := (he (e' l)).1; rw [q, (he' l).1, this] at t; exact_mod_cast t.symm))
    rw [Nat.dvd_one.1 ((dv 1).1 (top _)), pow_one] at hu
    exact (Subtype.ext hu : u = i _) ▸ h'
  refine ⟨ψ, Automorphic.isChar_iff.2 ⟨(σ.comp i).toMonoidHom, (σ.comp i).continuous, fun _ => rfl⟩,
    fun s => ⟨σ.comp i, ⟨s.1, fun M h => s.2 M fun g => h g.1⟩, fun _ => rfl⟩, fun _ => rfl, top, ?_⟩
  filter_upwards [e.symm.injective.tendsto_cofinite.eventually (fr.and hγ)] with p ⟨a, b⟩ j
  obtain ⟨v, rfl⟩ := e.surjective p
  rw [e.symm_apply_apply] at a b
  rw [(he v).2, ← b _ a, FunctorialLifts₂.ps, uni_pow, ← map_pow, ← map_pow]; rfl

theorem eventuallyEq_of_matching_same_function {Z : Flow} {θ : Nat.Primes → Z} {ψ : C(Z, ℂ)} {γ δ : Sys ℚ} (h : HasFrobeniusEigenvalues₂ θ ψ γ) (h' : HasFrobeniusEigenvalues₂ θ ψ δ) (g0 : ∀ᶠ v in cofinite, 0 ∉ γ v) (d0 : ∀ᶠ v in cofinite, 0 ∉ δ v) :
    γ =ᶠ[cofinite] δ := by
  obtain ⟨e, he⟩ := Cmp.rat_places
  filter_upwards [e.injective.tendsto_cofinite.eventually h, e.injective.tendsto_cofinite.eventually h', g0, d0] with v a b c d
  refine vandermonde_moment_uniqueness.2 _ _ (fun z => (Multiset.mem_add.1 z).elim c d) fun j hj => ?_
  have t := (a ⟨j, hj⟩).symm.trans (b ⟨j, hj⟩)
  rw [(he v).2, (he v).2] at t
  exact t

end UnramifiedPlaces.PotentialAutomorphy.ParameterLFunctionLemmas
