import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.QuadraticCharacters

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble
open GeneralLinearForms.Local (lr)
open GeneralLinearForms.GoodFieldModel (GoodField)
open Module (finrank)
open GeneralLinearForms.Descent GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.LanglandsGroupStatements.Pair
open GeneralLinearForms.WhittakerExponentBound (ind)
namespace RealField
variable {k : Type} [Field k] [NumberField k] {b c : Sys k}

theorem tr_add_tw (γ : Sys k) (e : Pl k → ℂ) (v : Pl k) : tr (γ + tw γ e) v = (1 + e v) * tr γ v := by
  rw [tr, Pi.add_apply, Multiset.sum_add, ← tr, ← tr, Uniq.tr_tw]; ring

theorem ind_eq (re : ¬ IsTotallyComplex k) (G : ∀ (E : Type) [Field E] [NumberField E] [Algebra k E], finrank k E = 2 → IsTotallyComplex E → GoodField E)
    (tb : Tm b) (wb : IsWeaklyAutomorphic (inductionToRat b)) (wc : IsWeaklyAutomorphic c) (cl : Close (tr b) (tr c)) : inductionToRat b =ᶠ[cofinite] inductionToRat c := by
  filter_upwards [lr_two wb, ev_down (K := ℚ) (lr_two wc)] with p h1 h2
  obtain ⟨ε, hε⟩ := rational_places_aux_one
  obtain ⟨ℓ, rfl⟩ := ε.surjective p
  obtain ⟨d, -, hd⟩ := exists_primes_mod_eight_jacobiSym_eq_one {ℓ.1} (by simpa using ℓ.2)
  obtain ⟨⟨-, d8⟩, j⟩ := hd 0
  replace j : jac (-d 0) (ε ℓ) = 1 := by simpa [jac, (hε ℓ).1] using j
  have D0 : (-d 0 : ℤ) ≠ 0 := by omega
  obtain ⟨E, _, _, _, cx, law⟩ := field re d8
  have := galois law.1
  obtain ⟨wi, wl⟩ := Cyclic.main k E (law.1 ▸ Nat.prime_two)
  have g := (G E law.1 cx).1
  obtain ⟨S, hS, oS⟩ := exists_cuspidal_quadraticCharacter (k := ℚ) D0
  obtain ⟨T, hT, oT⟩ := exists_cuspidal_quadraticCharacter (k := k) D0
  have wr := Soluble.weaklyAutomorphic_res_of_weakBaseChange wl wc
  have tc := (was k).tm _ wc
  have e1 : inductionToRat b + tw (inductionToRat b) (η ℚ (-d 0)) =ᶠ[cofinite] inductionToRat (res E c) := by
    refine (waP ℚ _ _ (wb.add (Ind.weaklyAutomorphic_twist₂ hS wb)) (weaklyAutomorphic_ind_of_weakInduction g wr)).2.1 (Ind.close (bd wb) (Ind.bd_ind tc) ((indM k _ _ tb).2.1 tc cl) (Ind.jac_le (-d 0)) ?_)
    filter_upwards [IndLaw.ind_law (α := c) (β := res E c) D0 law (.of_forall fun w h => by simp [res, h])] with v hv
    rw [tr_add_tw]
    obtain ⟨a, b⟩ | ⟨a, b⟩ := hv
    · simp [tr, η, a, b, two_nsmul]; ring
    · simp [η, a, b]
  have e2 : c + tw c (η k (-d 0)) =ᶠ[cofinite] ind E (res E c) := by
    refine (waP k _ _ (wc.add (Ind.weaklyAutomorphic_twist₂ hT wc)) (weaklyAutomorphic_ind_of_weakInduction wi wr)).2.1 (Ind.close (bd wc) (bd wc) ?_ (Ind.jac_le (-d 0)) ?_)
    · simpa [Close, HasMeanInnerProduct] using (auxiliary_assembly_step_holds k).mul _ _ 0 (auxiliary_assembly_step_holds k).one
    · filter_upwards [tr_ind_res D0 law c] with v hv
      rw [tr_add_tw, hv]; simp
  have := h1 S _ hS (oS _ j) (by simp [η, j])
  rw [(api ℚ).congr _ _ e1, lr_ind g wr, ← inductionToRat, ← Cyclic.s_stages k, ← lr_ind wi wr, ← (api k).congr _ _ e2] at this
  refine nsmul_right_injective two_ne_zero (this.symm.trans ?_)
  simp only [ai_eq_sum_bind_nthRoots, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have jv : jac (-d 0) v = 1 := by rw [IndLaw.jac_up (k := ℚ), mem_fib.1 hv, j, one_pow]
  rw [h2 v (mem_fib.1 hv) T _ hT (oT _ jv) (by simp [η, jv])]
  simp [two_nsmul]
end RealField
open RealField

theorem s_real (Z : Scene) (k : Type) [Field k] [NumberField k] : St_real Z k := by
  intro re G b hb
  have r := (Z.rules.ring k).1
  have tb := r.tm _ hb
  have bb := (auxiliary_assembly_step_holds k).tm _ tb
  obtain ⟨d, inj, hd⟩ := exists_primes_mod_eight_jacobiSym_eq_one ∅ (by simp)
  choose E _ _ _ cx law using fun i => field re (hd i).1.2
  obtain ⟨c, wc, cl⟩ := cone k Unit {()} _ (fun _ => tr b) (fun _ i => η k (-d i)) (fun i => ind (E i) (res (E i) b)) bb (fun _ _ => ⟨bb, orth inj fun i => (hd i).1⟩) fun i => by
    have := galois (law i).1
    have d8 := (hd i).1.2
    refine ⟨weaklyAutomorphic_ind_of_weakInduction (Cyclic.main k _ ((law i).1 ▸ Nat.prime_two)).1 ((Z.rules.good _ (G _ (law i).1 (cx i)) _).1 ((Z.moves k _).2 b hb)),
      (tr_ind_res (by omega) (law i) b).mono fun v hv => ?_⟩
    simp [hv, add_mul]
  refine wc.congr (sepA k _ _ tb ((was k).tm _ wc) fun e he => ?_).symm
  have h := r.tw _ _ hb he
  refine ind_eq re G (r.tm _ h) (r.ind _ h) (((was k).tw ∅ _ _ he).1 wc) ?_
  unfold Close HasMeanInnerProduct at cl ⊢
  convert cl using 2 with v
  simp only [Pi.sub_apply, Uniq.tr_tw, ← sub_mul, mul_conj, normSq_mul, normSq_eq_norm_sq (e v), (s_chr k).norm e he, one_pow, mul_one]

end GeneralLinearForms.OneLevel
