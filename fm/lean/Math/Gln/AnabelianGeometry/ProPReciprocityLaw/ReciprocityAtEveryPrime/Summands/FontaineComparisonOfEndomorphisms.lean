import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Summands.FontainePeriods

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Matrix Family ProP.Count Two.Comparison
open Two (Model IsCrystalline GoodReduction)
open Family.Varieties (rosati)
open ProP.Comparison.Fontaine.Parts (exists_finset keeps_iff)
open Eigenforms.Summands (HasLineOrHyperplane ComparesEndomorphisms exists_keeps_of_commute exists_not_keeps_hodgeFiltration_of_weights)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} (sen : AnabelianReciprocityLaw.DeRham.AxSenTate 2) (good : GoodReduction (ι : ℂ →+* ℂ_[2]) Ω)
  (alg : ∀ β β', IsAlgebraic ℚ_[2] (ι (null Ω β / null Ω β')))
include sen good alg

theorem mul_incl_eq_of_isCrystalline {r : ℕ} {Ω' : Mat g ℂ} {R : Summand Ω r} {σ : ℂ ≃+* ℂ} {B B' : Mat (g + g) ℂ}
    (hR : ¬HasLineOrHyperplane (decomposition ι) (R.rep ι)) (h : IsCrystalline ι σ Ω Ω' B)
    (h' : IsCrystalline ι σ Ω Ω' B') : B * R.incl = B' * R.incl := by
  have I := formalGroupHypotheses ι
  obtain ⟨M, finite⟩ := I.models g Ω h.source good
  obtain ⟨M', conj⟩ := I.conjugates g Ω Ω' M σ h.target h.isInertial.1 h.isConjugate
  obtain ⟨S, hS, span⟩ := exists_finset R
  obtain ⟨H, _, _, _, P, W, X, hH, -, -, hX, kills⟩ := exists_semilinearPeriods (finite alg) alg Filter.univ_mem hS sen
    Varieties.isInertial_one (e := 0) (f := fun _ => M.per) fun k _ =>
      ⟨Ω, M, by rw [one_pow]; exact ⟨Varieties.isConjugate_one Ω, fun _ _ _ => rfl⟩,
        by rw [quasiLog_eq, classes_act]⟩
  have := (exists_periods_of_not_hasLineOrHyperplane R h.source hX hH (fun _ _ => ⟨_, 1, (isSimilitude_periodMatrix M).map (ι : ℂ →+* ℂ_[2]),
    (mul_one _).symm, by simp [Kills, Varieties.rosati_one]⟩) hR span).1 _ <| kills (B.map ι - B'.map ι) <| by
      rw [sub_act, ← (h.integrals M M' conj).1, ← (h'.integrals M M' conj).1, sub_self]
  rw [Matrix.sub_mul, sub_eq_zero, ← Matrix.map_mul, ← Matrix.map_mul] at this
  exact map_injective ι.injective this

theorem comparesEndomorphisms_of_isCrystalline {n : ℕ} {τ : ℂ ≃+* ℂ} {Ω' : ℕ → Mat g ℂ} {B f : ℕ → Mat (g + g) ℂ}
    (hτ : IsInertial ι τ) (hB : ∀ i ≤ n, IsCrystalline ι (τ ^ i) Ω (Ω' i) (B i))
    (hf : ∀ i ≤ n, ∀ (r : ℕ) (R : Summand Ω r), ¬HasLineOrHyperplane (decomposition ι) (R.rep ι) →
      ∃ L : Mat g ℂ, IsUnit L ∧ firstKind (f i) * R.incl = L * periods (Ω' i) * B i * R.incl) :
    ComparesEndomorphisms ι Ω τ n f := by
  intro r R W i j π hR hW link weights comm hπ
  have I := formalGroupHypotheses ι
  have hΩ := (hB 0 n.zero_le).source
  obtain ⟨M, finite⟩ := I.models g Ω hΩ good
  have frames (k) (hk : k ≤ n) : ∃ (f₀ : Mat (g + g) ℂ) (M' : Model ι (Ω' k)),
      M.Conjugates (τ ^ k) M' ∧ f₀ = M'.per * B k :=
    (I.conjugates g Ω _ M _ (hB k hk).target (hB k hk).isInertial.1 (hB k hk).isConjugate).elim
      fun M' h => ⟨_, M', h, rfl⟩
  choose! f₀ frames using frames
  choose M' conj eq using frames
  have integrals (k hk) := (hB k hk).integrals M _ (conj k hk)
  have same {k} (hk : k ≤ n) (X) : R.Keeps (f k) X ↔ R.Keeps (f₀ k) X := by
    obtain ⟨L, hL, e⟩ := hf k hk r R hR
    obtain ⟨L', hL', e'⟩ := (M' k hk).frame.filtration
    simp only [Matrix.mul_assoc] at e
    refine (keeps_iff_kernel_stable hL e X).trans (keeps_iff_kernel_stable hL' ?_ X).symm
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e', eq k hk]
    rfl
  obtain ⟨F', hF'⟩ := link.symm
  obtain ⟨F, hF⟩ := link
  obtain ⟨S, hS, span⟩ := exists_finset R
  obtain ⟨S', hS', span'⟩ := exists_finset W
  have fixed : ∀ᶠ σ in decomposition ι, W.conj σ = W := by
    refine Filter.Eventually.filter_mono (decomposition_le_numberGalois ι) ?_
    simp only [Summand.ext_iff, ← Matrix.ext_iff, Filter.eventually_and, Filter.eventually_all]
    exact ⟨fun a b => eventually_fixes (W.isAlgebraic_incl a b), fun a b => eventually_fixes (W.isAlgebraic_proj a b)⟩
  obtain ⟨H, _, _, _, P, _, X, hH, hN, hP, hX, kills⟩ := exists_semilinearPeriods (finite alg) alg
    ((hF.and hF').and (comm.and fixed))
    (Finset.forall_mem_union.2 ⟨hS, hS'⟩) sen hτ (e := n) (f := f₀) fun k hk => ⟨_, _, conj k hk, by
      rw [quasiLog_eq, classes_act, (integrals k hk).1, act_act, eq k hk, Matrix.map_mul]⟩
  have parts (R : Summand Ω r) := exists_periods_of_not_hasLineOrHyperplane R hΩ hX hH fun k hk =>
    ⟨_, (B k).map ι, (isSimilitude_periodMatrix (M' k hk)).map (ι : ℂ →+* ℂ_[2]), eq k hk ▸ Matrix.map_mul,
      kills _ <| by
        have : rosati ((B k).map ι) = (rosati (B k)).map ι := by
          simp [rosati, Matrix.map_neg, transpose_map,
            ← ProP.Comparison.Transport.map_riemannForm (ι : ℂ →+* ℂ_[2])]
        rw [sub_act, ← act_act, this, ← (integrals k hk).1, ← (integrals k hk).2, act_one, sub_self]⟩
  obtain ⟨-, _, _, periodsR⟩ := parts R hR (Submodule.span_mono (Set.image_mono (by simp)) span)
  obtain ⟨-, _, _, periodsW⟩ := parts W hW (Submodule.span_mono (Set.image_mono (by simp)) span')
  obtain ⟨_, _, hA⟩ := periodsR.conjugate i
  obtain ⟨_, _, hA'⟩ := periodsW.conjugate j
  obtain ⟨u, hu⟩ := hA.exists_keeps hA' (f := F) fun σ hσ => (hN hσ).1.1
  obtain ⟨u', hu'⟩ := hA'.exists_keeps hA (f := F') fun σ hσ => (hN hσ).1.2
  obtain ⟨Z, hZ, keeps⟩ := exists_keeps_of_commute periodsW (fun σ hσ => (hN hσ).2.1) hπ
  obtain ⟨Y, mem, hY⟩ : ∃ Y, (Y = 1 ∨ Y = Z) ∧ ∀ c : ℂ_[2], u' Y ≠ c • 1 := by
    by_contra! scalar
    obtain ⟨c, hc⟩ := scalar 1 (.inl rfl)
    obtain ⟨d, hd⟩ := scalar Z (.inr rfl)
    have : Nontrivial (Mat r ℂ_[2]) := ⟨_, _, hZ 0⟩
    have ne : c ≠ 0 := fun e => by simp [e] at hc
    exact hZ (d / c) (u'.injective (by simp [hd, hc, smul_smul, ne]))
  have cancel (X : Mat r ℂ_[2]) : (X.map ι.symm).map ι = X := Matrix.ext fun _ _ => ι.apply_symm_apply _
  refine ⟨(u' Y).map ι.symm, fun c hc => hY (ι c) ?_, fun k hi hj => ⟨?_, ?_⟩⟩
  · rw [← cancel (u' Y), hc]
    simp [Matrix.map_smul']
  · rw [same hi, keeps_iff ι, cancel]
    refine hu' k hj hi Y ?_
    obtain rfl | rfl := mem
    exacts [by simp, keeps _ hj]
  · obtain ⟨_, _, periods⟩ := periodsW.conjugate (j + k)
    obtain ⟨X, hX⟩ := u.surjective.exists.1 <| exists_not_keeps_hodgeFiltration_of_weights sen periods hP hH (fun σ σ' hσ' => by
      have := W.rep_conj_eq_map ι fun x => ι.eq_symm_apply.2 ((hP.isLocal σ' hσ').commutes x)
      rw [(hN hσ').2.2] at this
      exact (congrFun this _).symm) (weights _) hj
    refine ⟨X.map ι.symm, ?_⟩
    rw [same hi, keeps_iff ι, cancel]
    exact mt (hu k hi hj X) hX

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
