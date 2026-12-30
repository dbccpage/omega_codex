import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.FormalGroupPeriods
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.PeriodsOfFullParts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Comparison
open Matrix ProP.Family ProP.Count
open ProP.Family.Varieties (rosati)
open ProP.Comparison.Fontaine.Parts (exists_finset keeps_iff)
open AnabelianReciprocityLaw.DeRham (AxSenTate)

variable {ι : ℂ ≃+* ℂ_[2]}

theorem keeps_iff_kernel_stable {g r : ℕ} {Ω : Mat g ℂ} {R : Summand Ω r} {f : Mat (g + g) ℂ} {L : Mat g ℂ}
    {P : Matrix (Fin g) (Fin r) ℂ} (hL : IsUnit L) (h : firstKind f * R.incl = L * P) (X : Mat r ℂ) :
    R.Keeps f X ↔ ∀ v, P *ᵥ v = 0 → P *ᵥ X *ᵥ v = 0 := by
  rw [Summand.Keeps, h]
  simp only [← mulVec_mulVec, (mulVec_injective_of_isUnit hL).eq_iff' (mulVec_zero L)]

variable (I : FormalGroupHypotheses₂ ι) (hT : TateRespectsStructure) (sen : AxSenTate 2)
include I hT sen

theorem crystallineIsUnique_of : CrystallineIsUnique ι := by
  intro g r Ω Ω' R σ B B' good alg hr full h h'
  have := Fin.nontrivial_iff_two_le.2 hr
  obtain ⟨M, finite⟩ := I.models g Ω h.source good
  obtain ⟨M', conj⟩ := I.conjugates g Ω Ω' M σ h.target h.isInertial.1 h.isConjugate
  obtain ⟨S, hS, span⟩ := exists_finset R
  obtain ⟨H, _, _, _, P, W, X, hH, -, hX, kills⟩ := exists_periods I (finite alg) alg Filter.univ_mem hS sen
    Varieties.isInertial_one (e := 0) (f := fun _ => M.per) fun k _ =>
      ⟨Ω, M, by rw [one_pow]; exact ⟨Varieties.isConjugate_one Ω, fun _ _ _ => rfl⟩,
        by rw [quasiLog_eq, classes_act]⟩
  have := (exists_arePeriods R hT h.source hX hH (fun _ _ => ⟨_, 1, (isSimilitude_periodMatrix M).map (ι : ℂ →+* ℂ_[2]),
    (mul_one _).symm, by simp [Kills, Varieties.rosati_one]⟩) full span).1 _ <| kills (B.map ι - B'.map ι) <| by
      rw [sub_act, ← (h.integrals M M' conj).1, ← (h'.integrals M M' conj).1, sub_self]
  rw [Matrix.sub_mul, sub_eq_zero, ← Matrix.map_mul, ← Matrix.map_mul] at this
  exact map_injective ι.injective this

theorem crystallineCompares_of : CrystallineCompares ι := by
  intro g n Ω τ Ω' B f good alg hτ hB hf r R R' i i' hr full link
  have := Fin.nontrivial_iff_two_le.2 hr
  have hΩ := (hB 0 n.zero_le).source
  obtain ⟨M, finite⟩ := I.models g Ω hΩ good
  have frames (k) (hk : k ≤ n) : ∃ (f₀ : Mat (g + g) ℂ) (M' : Model ι (Ω' k)),
      M.Conjugates (τ ^ k) M' ∧ f₀ = M'.per * B k :=
    (I.conjugates g Ω _ M _ (hB k hk).target (hB k hk).isInertial.1 (hB k hk).isConjugate).elim
      fun M' h => ⟨_, M', h, rfl⟩
  choose! f₀ frames using frames
  choose M' conj eq using frames
  have integrals (k hk) := (hB k hk).integrals M _ (conj k hk)
  have keeps {R : Summand Ω r} (hR : IsFull (decomposition ι) (R.rep ι)) {k} (hk : k ≤ n) (X) :
      R.Keeps (f k) X ↔ R.Keeps (f₀ k) X := by
    obtain ⟨L, hL, e⟩ := hf k hk r R hr hR
    obtain ⟨L', hL', e'⟩ := (M' k hk).frame.filtration
    simp only [Matrix.mul_assoc] at e
    refine (keeps_iff_kernel_stable hL e X).trans (keeps_iff_kernel_stable hL' ?_ X).symm
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← e', eq k hk]
    rfl
  have hR := (hτ.1.normalises.isFull_shift i).1 (link.symm.isFull full)
  have hR' := (hτ.1.normalises.isFull_shift i').1 full
  obtain ⟨F, hF⟩ := link
  obtain ⟨S, hS, span⟩ := exists_finset R
  obtain ⟨S', hS', span'⟩ := exists_finset R'
  obtain ⟨H, _, _, _, P, W, X, hH, hN, hX, kills⟩ := exists_periods I (finite alg) alg hF
    (Finset.forall_mem_union.2 ⟨hS, hS'⟩) sen hτ (e := n) (f := f₀) fun k hk => ⟨_, _, conj k hk, by
      rw [quasiLog_eq, classes_act, (integrals k hk).1, act_act, eq k hk, Matrix.map_mul]⟩
  have parts (R : Summand Ω r) := exists_arePeriods R hT hΩ hX hH fun k hk =>
    ⟨_, (B k).map ι, (isSimilitude_periodMatrix (M' k hk)).map (ι : ℂ →+* ℂ_[2]), eq k hk ▸ Matrix.map_mul,
      kills _ <| by
        have : rosati ((B k).map ι) = (rosati (B k)).map ι := by
          simp [rosati, Matrix.map_neg, transpose_map,
            ← ProP.Comparison.Transport.map_riemannForm (ι : ℂ →+* ℂ_[2])]
        rw [sub_act, ← act_act, this, ← (integrals k hk).1, ← (integrals k hk).2, act_one, sub_self]⟩
  obtain ⟨-, _, _, hA⟩ := parts R hR (Submodule.span_mono (Set.image_mono (by simp)) span)
  obtain ⟨-, _, _, hA'⟩ := parts R' hR' (Submodule.span_mono (Set.image_mono (by simp)) span')
  obtain ⟨_, _, hA⟩ := hA.conjugate i
  obtain ⟨_, _, hA'⟩ := hA'.conjugate i'
  obtain ⟨u, hu⟩ := hA.exists_keeps hA' (f := F) fun σ hσ => hN hσ
  let κ : Mat r ℂ ≃+ Mat r ℂ_[2] := ι.toAddEquiv.mapMatrix
  have hκ (c : ℂ) (Y) : κ (c • Y) = ι c • κ Y := Matrix.ext fun _ _ => ι.map_mul _ _
  refine ⟨(κ.trans (u.toAddEquiv.trans κ.symm)).toLinearEquiv fun c Y => κ.injective (by simp [hκ]),
    fun k hk hk' Y hY => (keeps hR' hk' _).2 ((keeps_iff ι _ _ _).2 ?_)⟩
  have := hu k hk hk' (κ Y) ((keeps_iff ι _ _ _).1 ((keeps hR hk Y).1 hY))
  rwa [← κ.apply_symm_apply (u (κ Y))] at this

end MainClauses.AnabelianReciprocity.ProP.Two.Comparison
