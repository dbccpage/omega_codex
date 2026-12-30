import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.MackeyFormula
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticExtensions
import Gln.GaussianModel.Foundations.ArtinReciprocity.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical IsMulCommutative

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers GaussianFoundations.Artin GeneralLinearForms.Proofs₂.DirichletNormCharacter
open GeneralLinearForms.Descent (degs)
open GeneralLinearForms.Hk (fd ed)
open Module (finrank)

namespace Eta
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {N : ℕ} {ψ : Ideal (𝓞 k) → ℂ} {S : Finset (Pl k)}

theorem away {v : Pl k} (h : (N : 𝓞 k) ∉ v.asIdeal) : Away N v.asIdeal := (ZMod.isUnit_iff_coprime ..).1 (unit_norm N v h)

theorem prod_ray (h : Ray N ψ) (hS : ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) {x : 𝓞 k} (hx : Away N (Ideal.span {x})) :
    (fun v : Pl k => if v ∉ S then ψ v.asIdeal ^ cnt v x else 1).HasFiniteMulSupport ∧ ∏ᶠ v : Pl k, (if v ∉ S then ψ v.asIdeal ^ cnt v x else 1) = ψ (Ideal.span {x}) := by
  let F : Ideal (𝓞 k) →* ℂ := ⟨⟨fun I => if Away N I then ψ I else 0, by simp [away_top, h.top]⟩, fun I J => by
    by_cases a : Away N I <;> by_cases b : Away N J <;> simp [away_mul, a, b, h.2]⟩
  have hI := hx.ne_bot h.1
  have fin := Ideal.hasFiniteMulSupport hI
  have e : (fun v : Pl k => if v ∉ S then ψ v.asIdeal ^ cnt v x else 1) = fun v => F (v.maxPowDividing (Ideal.span {x})) := funext fun v => by
    rw [HeightOneSpectrum.maxPowDividing, map_pow]
    change _ = F _ ^ cnt v x
    split_ifs with hv
    · rw [cnt_zero v x (by simpa using hI) fun c => (hx.mono ((Ideal.span_singleton_le_iff_mem _).2 c)).notMem v.isPrime.ne_top ((hS v).1 hv), pow_zero]
    · exact congrArg (· ^ _) (ite_eq_left (away fun c => hv ((hS v).2 c))).symm
  rw [e, ← MonoidHom.map_finprod _ fin, Ideal.finprod_heightOneSpectrum_factorization hI]
  exact ⟨fin.subset (Function.mulSupport_comp_subset (map_one _) _), ite_eq_left hx⟩

theorem pos {ξ : k} (h0 : ξ ≠ 0) (h : IsSquare (mixedEmbedding k ξ)) : Pos ξ := fun φ => by
  have r : ComplexEmbedding.IsReal (ofRealHom.comp φ) := by ext; simp
  obtain ⟨y, e⟩ := h
  have := congrArg (fun z => ((z.1 ⟨InfinitePlace.mk _, InfinitePlace.isReal_mk_iff.2 r⟩ : ℝ) : ℂ)) e
  simp only [mixedEmbedding.mixedEmbedding_apply_isReal, InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal r] at this
  exact lt_of_le_of_ne ((mul_self_nonneg _).trans_eq (ofReal_injective this).symm) ((map_ne_zero φ).2 h0).symm

theorem ray_cusp (h : Ray N ψ) (n : ∀ I, ‖ψ I‖ = 1) (hS : ∀ v, v ∈ S ↔ (N : 𝓞 k) ∈ v.asIdeal) : IsCuspidalSystemOfRank S 1 (ch fun v => ψ v.asIdeal) := by
  have hb := adelic_analysis_basis_statement k
  have N0 : (N : k) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne_bot
  have hM : ∀ v, pv v (Rq.ru (Units.mk0 (N : k) N0)).val = algebraMap k _ (N : k) := fun v => (hb.alg _).2.1 v
  have val : ∀ (v : Pl k) (t : k), Valued.v (algebraMap k (v.adicCompletion k) t) = v.valuation k t := fun v t => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v t
  have nle : ∀ (v : Pl k) (a b : k), ‖algebraMap k (v.adicCompletion k) a‖ ≤ ‖algebraMap k (v.adicCompletion k) b‖ ↔ v.valuation k a ≤ v.valuation k b := fun v a b => by
    rw [((hb.nrm v _).2.2 _).1, val, val]
  have n0 : ∀ I, ψ I ≠ 0 := fun I c => by simpa [c] using n I
  obtain ⟨f, hf⟩ := everyPlace_mkch_holds k S (Rq.ru (Units.mk0 (N : k) N0)) (fun v => ψ v.asIdeal) (fun v _ => n _) (fun v hv => by
    rw [hM, ← norm_one (α := v.adicCompletion k), ← map_one (algebraMap k _), ← not_le, nle, map_one, not_le, val_nat]
    exact (v.valuation_lt_one_iff_mem _).2 ((hS v).1 hv)) (by
    rintro ξ ⟨h0, sq, c⟩
    obtain ⟨x, y, w, e, hy⟩ := exists_den N ((ξ - 1) / N) fun v hv => by
      have := c v ((hS v).2 hv)
      rw [hM, ← map_one (algebraMap k (v.adicCompletion k)), ← map_sub, nle] at this
      rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 N0))]
    have e' : algebraMap (𝓞 k) k (y + N * x) = algebraMap (𝓞 k) k y * ξ := by rw [map_add, map_mul, map_natCast, e]; field_simp; ring
    have a : Away N (Ideal.span {y}) := away_span ⟨w, by rw [hy]; ring⟩
    have a' : Away N (Ideal.span {y + N * x}) := away_span ⟨w + x, by rw [hy]; ring⟩
    have y0 := a.ne_zero h.1
    obtain ⟨f, p⟩ := prod_ray h hS a
    obtain ⟨f', p'⟩ := prod_ray h hS a'
    rw [← div_self (n0 (Ideal.span {y + N * x})), ← p']
    nth_rw 2 [p']
    rw [← h.congr a ⟨x, by ring⟩ fun φ => by
      rw [show ((y + N * x : 𝓞 k) : k) = y * ξ from e', ← mul_assoc, map_mul, map_mul]
      exact mul_pos (mul_self_pos.2 ((map_ne_zero φ).2 y0)) (pos h0 sq φ), ← p, ← finprod_div_distrib f' f]
    refine finprod_congr fun v => ?_
    rw [finprod_eq_if, Rq.ordv, val, ord_div v ξ _ y (by simpa using a'.ne_bot h.1) (by simpa using y0) e', zpow_sub₀ (n0 _)]
    split_ifs <;> simp)
  obtain ⟨v, -, hv⟩ := ((degs k).inf.and_eventually (ev_notMem S)).exists
  exact ⟨f, (hf v hv).1.symm, hf⟩

variable [IsGalois k K]
theorem cases (p : (finrank k K).Prime) (w : Pl K) {T : Finset (Pl K)} (hT : ∀ x, x ∈ T ↔ x.under (𝓞 k) = w.under (𝓞 k)) :
    (Splits K (w.under (𝓞 k)) ∧ T.card = finrank k K) ∨ (T = {w} ∧ ed k w * fd k w = finrank k K) := by
  have G := separating_hecke_characters_galois_statement k K
  obtain ⟨T', hT', s, -⟩ := s_GodementJacquet_St_fib k K (w.under (𝓞 k))
  obtain rfl : T' = T := Finset.ext fun x => (hT' x).trans (hT x).symm
  have e : ∀ x ∈ T', ed k x * fd k x = ed k w * fd k w := fun x hx => by
    obtain ⟨σ, rfl⟩ := G.trans w x ((hT x).1 hx).symm
    rw [(G.under σ w).2.1, (G.under σ w).2.2]
  rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul] at s
  rcases Nat.prime_mul_iff.1 (s ▸ p) with ⟨-, h⟩ | ⟨-, h⟩
  · exact .inl ⟨fun x hx => mul_eq_one.1 ((e x ((hT x).2 hx)).trans h), by rw [← s, h, mul_one]⟩
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    exact .inr ⟨by rw [Finset.mem_singleton.1 ((hT w).2 rfl)], by simpa using s⟩

theorem exists_char (p : (finrank k K).Prime) {T : Pl k → Finset (Pl K)} (hT : ∀ v w, w ∈ T v ↔ w.under (𝓞 k) = v) : ∃ (S : Finset (Pl k)) (χ : Pl k → ℂ),
    (∀ i : ℕ, IsCuspidalSystemOfRank S 1 (ch (χ ^ i))) ∧ ∀ v ∉ S, (Splits K v ∧ (T v).card = finrank k K ∧ χ v = 1) ∨
      (¬ Splits K v ∧ (∃ w, T v = {w} ∧ fd k w = finrank k K) ∧ IsPrimitiveRoot (χ v) (finrank k K)) := by
  have := Fact.mk p
  have card := IsGalois.card_aut_eq_finrank k K
  have := isCyclic_of_prime_card card
  obtain ⟨χ, inj⟩ : ∃ χ : Gal(K/k) →* ℂ, Function.Injective χ :=
    let e := mulEquivOfCyclicCardEq (card.trans (Complex.card_rootsOfUnity _).symm)
    ⟨(Units.coeHom ℂ).comp ((Subgroup.subtype _).comp e.toMonoidHom), Units.val_injective.comp (Subtype.val_injective.comp e.injective)⟩
  obtain ⟨N, art, ray, fr⟩ := exists_ray_isFrob k K
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement k (N : 𝓞 k) (Nat.cast_ne_zero.2 ray.1.ne_bot)
  obtain ⟨U, hU⟩ := number_field_places_unramified_statement k K
  refine ⟨S ∪ U, fun v => χ (art v.asIdeal), fun i => (ray_cusp ((ray.comp χ).comp (powMonoidHom i)) (fun I => ?_) hS).mono Finset.subset_union_left, fun v hv => ?_⟩
  · rw [powMonoidHom_apply, ← map_pow]; exact (χ.isOfFinOrder (isOfFinOrder_of_finite _)).norm_eq_one
  obtain ⟨w, rfl⟩ := (numberFieldPlaces_aux_holds k K).2.1 v
  rw [Finset.notMem_union] at hv
  obtain ⟨e, σ, hσ, o⟩ := (separating_hecke_characters_galois_statement k K).frob w (hU w hv.2)
  simp only [show art (w.under (𝓞 k)).asIdeal = σ from fr _ σ w.isMaximal (away (v := w.under (𝓞 k)) fun c => hv.1 ((hS _).2 c)) hσ]
  refine (cases p w (hT _)).imp (fun h => ⟨h.1, h.2, ?_⟩) fun h => ?_
  · rw [orderOf_eq_one_iff.1 (o.trans (h.1 w rfl).2), map_one]
  · rw [e, one_mul] at h
    refine ⟨fun s => p.ne_one (h.2.symm.trans (s w rfl).2), ⟨w, h⟩, ?_⟩
    rw [← h.2, ← o, ← orderOf_injective χ inj]
    exact IsPrimitiveRoot.orderOf _

end Eta

open Eta in
theorem s_eta (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K] (p : (finrank k K).Prime) : St_eta k K := by
  choose T hT _ using s_GodementJacquet_St_fib k K
  obtain ⟨S, χ, rk, key⟩ := exists_char p hT
  refine ⟨⟨S, _, rk, fun v hv => ?_⟩, ?_, ?_, fun v => ?_⟩
  · rw [Mackey.ind_eq hT]
    rcases key v hv with ⟨s, c, e⟩ | ⟨-, ⟨w, c, f⟩, e⟩
    · rw [Finset.sum_congr rfl fun w hw => by rw [(s w ((hT v w).1 hw)).2]]
      simp [ch, e, c, Polynomial.nthRoots, -map_one]
    · rw [c, Finset.sum_singleton, show Ideal.inertiaDeg _ _ = _ from f, ch, Multiset.singleton_bind, Pi.one_apply, e.nthRoots_eq (α := 1) (one_pow _)]
      simp only [mul_one]
      exact (Multiset.bind_singleton _ fun i => χ v ^ i).symm
  · obtain ⟨f, -, hf⟩ := rk 1
    obtain ⟨η, h, -, hv⟩ := (adelic_analysis_character_statement k).1 f
    have at' : ∀ v ∉ S, IsUnramifiedWithValueAt η v (χ v) := fun v n => by simpa [ch] using (hv v _ (hf v n)).1
    refine (ev_notMem S).mono fun u hu s => ⟨η, h, ((key u hu).resolve_right fun c => c.1 s).2.2 ▸ at' u hu, (ev_notMem S).mono fun v n => ⟨_, at' v n, ?_⟩⟩
    rcases key v n with ⟨s, -, e⟩ | ⟨s, -, e⟩
    · simp [s, e]
    · rw [ite_eq_right s, e.geom_sum_eq_zero p.one_lt]
  · refine Tendsto.frequently (f := fun w : Pl K => w.under (𝓞 k)) (l₁ := cofinite) (fun s hs => ev_up (K := K) hs) (((degs K).inf.and_eventually (ev_up (ev_notMem S))).mono fun w ⟨a, b⟩ => ?_)
    refine ((key _ b).resolve_right fun ⟨_, ⟨x, c, f⟩, _⟩ => p.ne_one ?_).1
    rw [← f, ← Finset.mem_singleton.1 (c.le ((hT _ w).2 rfl))]
    exact Mackey.pn a
  · obtain ⟨w, rfl⟩ := (numberFieldPlaces_aux_holds k K).2.1 v
    refine (cases p w (hT _)).imp (·.1) fun h x a y b => ?_
    rw [Finset.mem_singleton.1 (h.1.le ((hT _ x).2 a)), Finset.mem_singleton.1 (h.1.le ((hT _ y).2 b))]

end GeneralLinearForms.Cyclic
