import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.JacobiSymbolCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.StronglyIrreducibleParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.WeakTraceLimits
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.DirichletMeans
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.BesselInequality

open NumberField IsDedekindDomain Filter RamanujanSelberg Complex
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent GeneralLinearForms.Main.Top
open SteinbergForms.Actual.Patch (place eventually_place pnorm_place)
namespace Ind
variable {k : Type} [Field k] [NumberField k]

theorem exists_cuspidal_jacobiSym_character {D : ℤ} (h : D ≠ 0) : ∃ S, IsUnimodularCuspidalOff S (ch fun v : Pl k => (jac D v : ℂ)) := by
  have m0 : D.natAbs ≠ 0 := by omega
  obtain ⟨χ, hχ⟩ := exists_jacobi m0
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement k (D.natAbs : 𝓞 k) (Nat.cast_ne_zero.2 m0)
  obtain ⟨f, hf⟩ := every_place_dirichlet_statement k _ χ S m0 fun v hv h => hv ((hS v).2 h)
  simp only [hχ] at hf
  obtain ⟨η, -, -, hv⟩ := (adelic_analysis_character_statement k).1 f
  exact ⟨S, ⟨f, hf⟩, fun v n z hz => by simpa [ch, Multiset.mem_singleton.1 hz] using! (hv v _ (hf v n)).2⟩

theorem weaklyAutomorphic_twist₂ {S} {e : Pl k → ℂ} (he : IsUnimodularCuspidalOff S (ch e)) {γ : Sys k} (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (tw γ e) := by
  obtain ⟨T, r, c, a, b⟩ := h.fam
  obtain ⟨θ, hθ⟩ := he.1
  obtain ⟨v, -, hv⟩ := ((degs k).inf.and_eventually (ev_notMem S)).exists
  refine (IsWeaklyAutomorphic.sum Finset.univ (fun i => tw (c i) e) fun i _ => ?_).congr ((ev_notMem T).mono fun v hv => ?_)
  · obtain ⟨f, hf⟩ := (a i).1
    obtain ⟨g, hg⟩ := twists_and_conjugates_twist k f θ (hθ v hv).1.symm
    refine (exists_par_cus_of_eventually_sat (f := g) (((ev_notMem S).and (ev_notMem T)).mono fun v hv => ⟨hg v _ _ (hf v hv.2) (hθ v hv.1), fun z hz => ?_⟩)).choose_spec.2.wa
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, (a i).2 v hv.2 y hy, he.2 v hv.1 _ (Multiset.mem_singleton_self _), one_mul]
  · simp only [tw, b v hv, Finset.sum_apply]
    exact (map_sum (Multiset.mapAddMonoidHom _) ..).symm

theorem jac_le (D : ℤ) (v : Pl k) : ‖(jac D v : ℂ)‖ ≤ 1 := by
  obtain h | h | h := jacobiSym.trichotomy (Ideal.absNorm v.asIdeal) D.natAbs <;> simp [jac, h]

theorem orth {d : ℕ → ℕ} (inj : d.Injective) (h : ∀ i, (d i).Prime ∧ d i % 8 = 7) : Orth fun i (v : Pl ℚ) => (jac (-d i) v : ℂ) := by
  refine ⟨⟨1, fun j => .of_forall (jac_le _)⟩, fun i => (Set.finite_singleton i).subset fun j hj => by_contra fun ne => hj ?_⟩
  have a := (h i).2
  have b := (h j).2
  obtain ⟨S, hS⟩ := exists_cuspidal_jacobiSym_character (k := ℚ) (D := -d i) (by omega)
  obtain ⟨T, hT⟩ := exists_cuspidal_jacobiSym_character (k := ℚ) (D := -d j) (by omega)
  have := (hS.mono Finset.subset_union_left).ip (auxiliary_assembly_step_holds ℚ) (hT.mono (Finset.subset_union_right (s₁ := S)))
  rw [ite_eq_right fun e => ?_] at this
  · convert this using 1 <;> exact funext fun v => by simp [tr, ch]
  obtain ⟨c, c1, c2⟩ := Nat.chineseRemainder ((Nat.coprime_primes (h i).1 (h j).1).2 (inj.ne (Ne.symm ne))) 1 (d j - 1)
  obtain ⟨p, ⟨pp, same⟩, n⟩ := ((Nat.frequently_atTop_prime_and_modEq (q := d i * d j) (a := c) (mul_ne_zero (by omega) (by omega))
    (.mul_right (c1.gcd_eq.trans (by simp)) (c2.gcd_eq.trans ((Nat.coprime_self_sub_left (by omega)).2 (by simp))))).and_eventually
    (open GaussianFoundations GaussianFoundations.Integers in eventually_prime (eventually_place.2 (ev_notMem (S ∪ T))))).exists
  have e := Multiset.singleton_inj.1 (e _ (n pp))
  have q : Ideal.absNorm (place ⟨p, pp⟩).asIdeal = p := pnorm_place _
  simp only [jac, q, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_inj] at e
  rw [jacobiSym.mod_left' (Int.natCast_modEq_iff.2 ((same.of_mul_right _).trans c1)), jacobiSym.mod_left' (a₂ := -1)
    ((Int.natCast_modEq_iff.2 ((same.of_mul_left _).trans c2)).trans (Int.modEq_iff_dvd.2 ⟨-1, by omega⟩)),
    jacobiSym.at_neg_one (Nat.odd_iff.2 (by omega)), ZMod.χ₄_nat_three_mod_four (by omega)] at e
  simp at e

theorem bd_ind {α : Sys k} (h : Tm α) : Bd (tr (inductionToRat α)) := by
  choose T hN hT using (degs k).fib
  obtain ⟨C, hC⟩ := bounded_ite_zero ((auxiliary_assembly_step_holds k).tm α h) (ProductsFromTransfers.HasResidueDegreeOne ℚ)
  refine ⟨Module.finrank ℚ k * |C|, fun w => ?_⟩
  rw [trace_inductionToRat hT]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ |C| fun v _ => (hC v).trans (le_abs_self C)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN w)) (abs_nonneg C)

theorem close {x y a b e : Pl k → ℂ} (bx : Bd x) (bY : Bd y) (h : Close x y) (he : ∀ v, ‖e v‖ ≤ 1) (E : ∀ᶠ v in cofinite, a v - b v = (1 + e v) * (x v - y v)) :
    Close a b := by
  have B := Pair.bd_sub bx bY
  refine (auxiliary_assembly_step_holds k).zero _ fun ε hε => ⟨_, _, Pair.bd_smul 4 (Pair.bounded_mul_conj B B), E.mono fun v hv => ?_, (auxiliary_assembly_step_holds k).mul _ _ 4 h, by simpa using hε.le⟩
  have : ‖1 + e v‖ ≤ 2 := (norm_add_le ..).trans (by have := he v; rw [norm_one]; linarith)
  have := pow_le_pow_left₀ (norm_nonneg _) this 2
  simp only [Pi.sub_apply, Pi.smul_apply, hv, mul_conj, normSq_eq_norm_sq, norm_real, smul_eq_mul, re_mul_ofReal, norm_mul, mul_pow, norm_pow, norm_norm, re_ofNat]
  gcongr; linarith

end Ind
open Ind

theorem s_indTest : St_indTest := by
  intro aut projectionDatum rank il cov α m d tm m0 inj hd H
  obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  have P := s_pre L Θ hE
  obtain ⟨nat, fro, mem⟩ := projectionDatum L Θ hE
  have ne : ∀ D : ℤ, (∃ i, D = -d i) ∨ D = d 0 * d 1 → D ≠ 0 := by
    rintro _ (⟨i, rfl⟩ | rfl) <;> simp [(hd _).1.ne_zero]
  choose F _ _ _ β law irr card lift using H
  have rep := fun D h => (cov (F D h)).rep _ (irr D h) L Θ hE
  have wa := fun D h => aut L Θ hE _ (P.induce _ _ (rep D h))
  have sh := fun D h => il (F D h) D α _ (ne D h) (law D h) (lift D h)
  have tR : ∀ D h, ∀ᶠ v in cofinite, tr (inductionToRat (β D h)) v = tr (inductionToRat α) v + jac D v * tr (inductionToRat α) v := fun D h => (sh D h).mono fun v hv => by
    obtain ⟨a, b⟩ | ⟨a, b⟩ := hv
    · simp [tr, a, b, two_nsmul]
    · simp [a, b]
  have bγ := bd_ind tm
  obtain ⟨c, wc, cl⟩ := s_cone s_lim s_null ℚ Unit {()} _ (fun _ => tr (inductionToRat α)) (fun _ i v => (jac (-d i) v : ℂ)) (fun i => inductionToRat (β _ (.inl ⟨i, rfl⟩))) bγ
    (fun _ _ => ⟨bγ, orth inj hd⟩) fun i => ⟨wa _ _, (tR _ _).mono fun v hv => by simpa using hv⟩
  have wt := fun D h => weaklyAutomorphic_twist₂ (exists_cuspidal_jacobiSym_character (ne D h)).choose_spec wc
  have eq := fun D h => (waP ℚ _ _ (wa D h) (wc.add (wt D h))).2.1 (close bγ ((auxiliary_assembly_step_holds ℚ).tm _ ((was ℚ).tm _ wc)) cl (jac_le D) ((tR D h).mono fun v hv => by
    rw [hv, tr, tr, Pi.add_apply, Multiset.sum_add, ← tr, ← tr, ← tr, Uniq.tr_tw]; ring))
  have one : ∀ D : ℤ, (∃ i, D = -d i) ∨ D = d 0 * d 1 → ∀ᶠ v in cofinite, inductionToRat α v = c v ∨ jac D v = -1 := fun D h => ((sh D h).and (eq D h)).mono fun v ⟨a, b⟩ =>
    a.imp (fun a => nsmul_right_injective two_ne_zero (a.2.symm.trans (b.trans (by simp [tw, a.1, two_nsmul])))) And.left
  have all : inductionToRat α =ᶠ[cofinite] c := by
    filter_upwards [one _ (.inl ⟨0, rfl⟩), one _ (.inl ⟨1, rfl⟩), one _ (.inr rfl)] with v a b e
    by_contra n
    simp only [n, false_or, jac, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, jacobiSym.mul_right' _ (hd 0).1.ne_zero (hd 1).1.ne_zero] at a b e
    rw [a, b] at e; omega
  obtain ⟨S, r, s, hs, e⟩ := wc.fam
  choose f hf using fun i => (hs i).1
  refine ⟨⟨r, f, 0⟩, ⟨fun _ => rfl, (all.and (ev_notMem S)).mono fun v hv => ⟨fun i => s i v, fun i => hf i v hv.2, by simp [hv.1, e v hv.2]⟩⟩, fun i : Fin r => ?_⟩
  have h : (∃ i, (d 0 * d 1 : ℤ) = -d i) ∨ (d 0 * d 1 : ℤ) = d 0 * d 1 := .inr rfl
  have wδ := (IsWeaklyAutomorphic.sum (Finset.univ.erase i) s fun j _ => (hs j).wa).add (wt _ h)
  have sp : inductionToRat (β _ h) =ᶠ[cofinite] s i + _ := ((eq _ h).and (ev_notMem S)).mono fun v hv => hv.1.trans (show c v + _ = (s i + (∑ j ∈ Finset.univ.erase i, s j + _)) v by
    rw [← add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply, e v hv.2])
  have rs := P.restrict (F _ h) _ (mem S _ _ _ (hs i) (P.induce _ _ (rep _ h)) wδ sp)
  have X := (P.level (F _ h)).some
  obtain ⟨n, hn⟩ := (waP ℚ _ _ (hs i).wa wδ).1
  have b1 := (auxiliary_assembly_step_holds ℚ).tm _ (hs i).tm
  have b2 := (auxiliary_assembly_step_holds ℚ).tm _ ((was ℚ).tm _ wδ)
  have ip := fro (F _ h) _ _ _ (hs i).tm (X.tm s_uni _ (rep _ h)) (Pair.congr (auxiliary_assembly_step_holds ℚ) b1 (Pair.bd_add b1 b2) .rfl (sp.mono fun v hv => by simp [tr, hv])
    (Pair.add_r (auxiliary_assembly_step_holds ℚ) b1 b1 b2 ((was ℚ).cuspCondition₂ S _ (hs i)).2 hn))
  refine Nat.cast_le.1 (rank (F _ h) _ X _ (tr (res _ (s i))) m (f i).n (nat _) (rep _ h) ((cov _).norm _ (irr _ h) (.of_forall fun w z => m0.ne (by rw [← card _ h w, z]; rfl)))
    (((degs _).up _ (ev_notMem S)).mono fun w hw => ⟨card _ h w, ?_⟩) (nat _ _ · rs) fun z => ?_)
  · refine (norm_multiset_sum_le _).trans ((Multiset.sum_le_card_nsmul _ 1 fun x hx => ?_).trans (by simp [res, (hf i _ hw).1]))
    simp only [res, Multiset.map_map, Multiset.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp [(hs i).2 _ hw y hy]
  · have := Pair.unique ip z
    norm_cast at this
    omega

end GeneralLinearForms.NoTransfers
