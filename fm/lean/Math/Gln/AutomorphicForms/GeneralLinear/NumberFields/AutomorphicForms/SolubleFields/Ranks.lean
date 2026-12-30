import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.NormOneDecomposition

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.Twisted (eW Outer)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.LocalZetaFunction (HasLevelAlong)
open GeneralLinearForms.WhittakerRays (InCuspidalClass)
open Module (finrank)
open GeneralLinearForms.Cuspidal GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.Descent GeneralLinearForms.Soluble.Cases
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank)
open GeneralLinearForms.WhittakerExponentBound (ind)

namespace Ranks
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] {a : Sys k} (Z : Scene)

theorem root {l m : ℕ} (p : l.Prime) (m0 : 0 < m) (ml : m < l) (h : IsCuspidalSystem a) (hl : Z.R k (l • a)) (hm : Z.R k (m • a)) : Z.R k a := by
  have M := auxiliary_assembly_step_holds k
  have ba := bd (wa_of_cuspidal h)
  have l0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p.ne_zero
  obtain ⟨r, ρ, hρ, e⟩ := pieces Z hl
  have b := fun t => bd_rep Z (hρ t).1
  obtain ⟨t, ht⟩ := term (c := l) b ba (by
    rw [← tr_sum]
    refine Pair.congr M (bd_rep Z hl) ba (tr_congr e) .rfl ?_
    simpa [tr_nsmul] using Pair.smul_l M l (hasTraceNormOne_of_cuspidal h)) l0
  obtain ⟨N, hN⟩ := exists_nat_pairing_trace (ring Z k) hl (hρ t).1
  obtain ⟨N', hN'⟩ := exists_nat_pairing_trace (ring Z k) hm (hρ t).1
  rw [tr_nsmul] at hN hN'
  have i := Pair.smul_l M (l : ℂ)⁻¹ hN
  rw [inv_smul_smul₀ l0] at i
  have q := Pair.unique (Pair.smul_l M m i) hN'
  have d : l ∣ m * N := ⟨N', by
    have : (m * N : ℂ) = l * N' := by rw [← q]; field_simp
    exact_mod_cast this⟩
  obtain ⟨x, rfl⟩ := (p.dvd_mul.1 d).resolve_left (Nat.not_dvd_of_pos_of_lt m0 ml)
  rw [Nat.cast_mul, inv_mul_cancel_left₀ l0] at i
  have c := close_of_pairing_nat_ne_zero ba (b t) (hasTraceNormOne_of_cuspidal h) (hρ t).2 i fun x0 => ht (by simpa [x0] using Pair.symm M i)
  have E := eq_of_close (ring Z k) hl (Part.nsmul_eq l (ρ t) ▸ rep_sum Z _ _ fun _ _ => (hρ t).1) (by
    rw [LanglandsGroupStatements.Close, tr_nsmul, tr_nsmul, ← smul_sub]
    simpa using Pair.smul_r M l (Pair.smul_l M l c))
  refine (ring Z k).congr _ _ (hρ t).1 (E.mono fun v hv => Multiset.ext.2 fun z => Nat.eq_of_mul_eq_mul_left p.pos ?_)
  simpa using congrArg (Multiset.count z) hv.symm

variable [Algebra k K] [IsGalois k K] (p : (finrank k K).Prime) (g : GoodField K)
include p g
theorem big (h : IsCuspidalSystem a) (i : HasMeanInnerProduct (LanglandsGroupStatements.tr (res K a)) (LanglandsGroupStatements.tr (res K a)) (finrank k K))
    (c : LanglandsGroupStatements.Close (LanglandsGroupStatements.tr (ind K (res K a) : Sys k)) (LanglandsGroupStatements.tr (finrank k K • a))) : Z.R k a := by
  have ha := wa_of_cuspidal h
  have w := weaklyAutomorphic_res_of_or Z p g (.inl ha)
  have I := fun {δ : Sys K} (h : IsWeaklyAutomorphic δ) => weaklyAutomorphic_ind_of_weakInduction (Cyclic.main k K p).1 h
  have e := (waP k _ _ (I w) (Part.weaklyAutomorphic_nsmul ha _)).2.1 c
  have n : pr (res K a) (res K a) = finrank k K := pairing_eq_of_pair i
  obtain ⟨γ, ⟨cu, δ, hδ, s⟩, -⟩ := (pairing_pos_iff_exists_member w w).1 (n ▸ p.pos)
  have hγ := wa_of_cuspidal cu
  obtain ⟨m, -, x, y⟩ := s_part k a _ _ _ ha (hasTraceNormOne_of_cuspidal h) (I hγ) (I hδ) (close_of_ev (tr_congr (by rw [← compatible_with_add]; exact (automorphicInduction_congr s.symm).trans e)))
  have key : ∀ {ε : Sys K} {j : ℕ}, IsWeaklyAutomorphic ε → (ind K ε : Sys k) =ᶠ[cofinite] j • a → j = pr ε γ + pr ε δ := fun hε z => by
    rw [← pairing_add_right₅ hε hγ hδ, ← pairing_congr₂ hε w .rfl s, ← pairing_ai_eq_pairing_res hε w, pairing_comm₄, pairing_congr₂ ha (I hε) .rfl z, Part.pairing_nsmul_of_weaklyAutomorphic ha ha, pairing_self_of_cuspidal h, mul_one]
  have k1 := key hγ x
  have k2 := key hδ y
  have : pr δ δ ≠ 0 := fun z => p.ne_one (by
    rw [← n]; exact pairing_self_of_cuspidal (isCuspidalSystem_congr cu (s.trans (by simpa using EventuallyEq.add (.rfl (f := γ)) ((pairing_self_eq_zero_iff hδ).1 z))).symm))
  rw [pairing_self_of_cuspidal cu] at k1
  exact root Z p (m := m) (by omega) (by omega) h ((ring Z k).congr _ _ (rep_ind Z g w) e) ((ring Z k).congr _ _ (rep_ind Z g hγ) x)

theorem small (h : IsCuspidalSystem a) (i : HasTraceNormOne (res K a)) {m : ℕ} {ρ : Fin m → Sys k} (hρ : ∀ t, Z.R k (ρ t) ∧ HasTraceNormOne (ρ t))
    (e : (ind K (res K a) : Sys k) =ᶠ[cofinite] ∑ t, ρ t) (t : Fin m) : res K (ρ t) =ᶠ[cofinite] res K a := by
  have w := weaklyAutomorphic_res_of_or Z p g (.inl (wa_of_cuspidal h))
  have u := weaklyAutomorphic_res_of_or Z p g (.inr (hρ t).1)
  obtain ⟨j, -, x, -⟩ := s_part K _ _ _ _ w i u (weaklyAutomorphic_res_of_or Z p g (.inr (rep_sum Z (Finset.univ.erase t) ρ fun s _ => (hρ s).1))) (close_of_ev (tr_congr (by
    rw [← res_add, Finset.add_sum_erase _ _ (Finset.mem_univ t)]; exact (res_congr e.symm).trans (res_ind_res a))))
  have n : pr (res K (ρ t)) (res K (ρ t)) = j * j := by
    rw [pairing_congr₂ u u x x, Part.pairing_nsmul_of_weaklyAutomorphic w (Part.weaklyAutomorphic_nsmul w j), pairing_comm₄, Part.pairing_nsmul_of_weaklyAutomorphic w w, pairing_eq_of_pair (m := 1) (by simpa [Pair, HasTraceNormOne] using i), mul_one]
  obtain rfl : j = 1 := by
    rcases (cases Z p _ (.inr (hρ t).1) (hρ t).2).2 with c | c
    · exact Nat.eq_one_of_mul_eq_one_left (n.symm.trans (pairing_eq_of_pair (by simpa [Pair] using c.1)))
    · exact by_contra fun j1 => Nat.not_prime_mul j1 j1 ((n.symm.trans (pairing_eq_of_pair c.1)).symm ▸ p)
  rwa [one_smul] at x
end Ranks

theorem s_ranks (Z : Scene) : St_ranks Z := by
  intro k K _ _ _ _ _ _ p g S n a h
  have c := cuspidal_of_rank h
  rcases (Ranks.cases Z p a (.inl (wa_of_cuspidal c)) (Ranks.hasTraceNormOne_of_cuspidal c)).2 with x | x
  · have r := Ranks.rep_ind Z (k := k) g (Ranks.weaklyAutomorphic_res_of_or Z p g (.inl (wa_of_cuspidal c)))
    obtain ⟨m, ρ, hρ, e⟩ := Ranks.pieces Z r
    refine .inr ⟨m, ρ, fun t => ⟨(hρ t).1, (hρ t).2, ?_⟩, ?_⟩
    · obtain ⟨n', hn⟩ := (Ranks.ring Z k).tm _ (hρ t).1
      obtain ⟨w, -, q, o, s⟩ := ((degs K).inf.and_eventually ((Ranks.small Z p g c x.1 hρ e t).and (ev_up (hn.and (ev_notMem S))))).exists
      have := congrArg Multiset.card q
      simp only [res, Multiset.card_map, o.1, (h.card _ s).1] at this
      exact hn.mono fun v hv => hv.1.trans this
    · rw [← tr_sum]
      exact Pair.congr (auxiliary_assembly_step_holds k) (Ranks.bd_rep Z r) (bd (wa_of_cuspidal c)) (tr_congr e) .rfl x.2
  · exact .inl (Ranks.big Z p g c x.1 x.2)

end GeneralLinearForms.OneLevel
