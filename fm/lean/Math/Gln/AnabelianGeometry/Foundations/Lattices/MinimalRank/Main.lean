import Mathlib
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.DigitWord
import Gln.AnabelianGeometry.Foundations.Lattices.MinimalRank.JointIdempotent
import Gln.AnabelianGeometry.Foundations.Families.IdempotentTower.LimitMatrix
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Main
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.WittArtinianReduction

noncomputable section

namespace PadicSections
namespace G
namespace WordOperatorStatements

open TruncatedWittModel KummerReductionSourceData IdempotentPowerFamily RankOneDigitWord

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}

theorem cornerMap_idempotent_mul_mul {W : Type} [CommRing W] {pp : W} {Sg : Type} (Md : Model W pp Sg) (κ : ℕ)
    (e g : Md.L κ →ₗ[PowerQuotientRing W pp κ] Md.L κ) (he : e * e = e) :
    IdempotentCornerMaps.cornerMap Md κ e (e * g * e) e = IdempotentCornerMaps.cornerMap Md κ e g e := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hx : e (x : Md.L κ) = x := by
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, ← Module.End.mul_apply, he]
  show (e * (e * g * e)) (x : Md.L κ) = (e * g) (x : Md.L κ)
  simp only [Module.End.mul_apply, hx]
  rw [← Module.End.mul_apply e e, he]

theorem muLe_weaken {Mv : Model W0 (p : W0) (SiV X)} {ev gv : TargetLatticeEndFamily X Mv} {j : Fin X.J}
    {κ c c' : ℕ} (h : MuLe Mv ev gv j κ c) (hc : c ≤ c') : MuLe Mv ev gv j κ c' := by
  obtain ⟨t, ht, hx⟩ := h
  refine ⟨t, le_trans ?_ ht, hx⟩
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) PadicUnitBallNorm.norm_prime_padicAlgCl_lt_one₅.le hc

theorem muLe_idempotent_mul_mul {Mv : Model W0 (p : W0) (SiV X)} {ev gv : TargetLatticeEndFamily X Mv} {j : Fin X.J}
    (hid : ∀ κ, ev j κ * ev j κ = ev j κ) {κ c : ℕ} (h : MuLe Mv ev gv j κ c) :
    MuLe Mv ev (fun j κ => ev j κ * gv j κ * ev j κ) j κ c := by
  obtain ⟨t, ht, hx⟩ := h
  have h3 : ∀ y, ev j κ (ev j κ y) = ev j κ y := fun y => by
    rw [← Module.End.mul_apply, hid κ]
  refine ⟨t, ht, fun x => ?_⟩
  simp only [Module.End.mul_apply, h3]
  exact hx x

def diagonalLetter (X : Src K) (d : SiV X) : LetterTuple X := fun idx => Sum.elim (fun jw => d jw.2) (fun _ => d 0) idx

theorem proj_diagonalLetter (j : Fin X.J) (d : SiV X) : prj X j (diagonalLetter X d) = d := funext fun _ => rfl

theorem map_proj_map_diagonalLetter (j : Fin X.J) (uT : List (SiV X)) : (uT.map (diagonalLetter X)).map (prj X j) = uT := by
  rw [List.map_map]
  have : prj X j ∘ diagonalLetter X = id := funext (proj_diagonalLetter j)
  rw [this, List.map_id]

theorem minimalRankIdempotent_of_minimalRankBound (hc : Hzk.R1c) (hB : MinimalRankBound) : MinimalRankIdempotent := by
  intro p _ K _ X hX hFa hI om hA Md h1 h3 W0 Mv hW0 h2 h4 h5 hK
  have hWk : WRing X om (TeichmullerWittSubring X.k om (qq X)) := Hzk.wittRing_finite_free Hzk.R1_holds X hX om
  obtain ⟨hcS, hflS, -, -⟩ := hc p K X hX om hA _ hWk
  obtain ⟨-, hflV, hnV, -⟩ := hc p K X hX om hA W0 hW0
  obtain ⟨⟨_, -, -, -, -, -, ⟨uT, huT0, huTS, huT1⟩, -⟩, -⟩ := h5
  set u := uT.map (diagonalLetter X) with hu_def
  have hu : u ≠ [] := by simpa [hu_def] using huT0
  have huj : ∀ j, u.map (prj X j) = uT := fun j => map_proj_map_diagonalLetter j uT
  have huS : ∀ d ∈ u, d ∈ LettersWithAllStreamsIn X := by
    intro d hd j
    obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    rw [proj_diagonalLetter]
    exact huTS d' hd'
  obtain ⟨e, ev, heF, he, hev⟩ := JointIdempotent.joint_idem Md Mv h1 h2 (fun κ hκ => (hflS κ hκ).1)
    (fun κ hκ => (hflV κ hκ).1) u hu (LettersWithAllStreamsIn X) huS
  have hevR : ∀ j, Module.finrank (PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (ev j 1)) = 1 := by
    intro j
    have h6 := (hev j 1).2
    rw [huj j] at h6
    rw [(Submodule.equivMapOfInjective (Mv.L 1).subtype (Mv.L 1).injective_subtype
      (LinearMap.range (ev j 1))).finrank_eq, h6]
    exact huT1
  have heU : FFm Md Mv Set.univ e ev := wordFamily_mono (Set.subset_univ _) heF
  have hevF : ∀ j, IdempotentCornerMaps.IsWordEndomorphismFamily Mv Set.univ (ev j) := stream_family_of_word_family heU
  have hid : ∀ j κ, ev j κ * ev j κ = ev j κ := fun j κ => (hev j κ).1
  choose bv hbv using fun j => line_basis Mv h2 hflV (ev j) (hevF j) (hid j) (hevR j)
  obtain ⟨n, b, hb⟩ := CompatibleBases.s1_holds _ _ _ Md h1 hflS Set.univ e (wordFamily_ff1 heU) (fun κ => (he κ).1)
  have hR : ∀ g, IdempotentCornerMaps.IsWordEndomorphismFamily Md Set.univ g → ∃ R : Matrix (Fin n) (Fin n) (WittRingOfSource X om), ∀ κ,
      LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (g κ) (e κ)) =
        R.map (Ideal.Quotient.mk _) :=
    fun g hg => IdempotentTowerLimitMatrix.s2_holds _ _ _ Md h1 hflS hcS Set.univ e e g (wordFamily_ff1 heU) (wordFamily_ff1 heU) hg
      (fun κ => (he κ).1) (fun κ => (he κ).1) n n b b hb hb
  let P : ℕ → Prop := fun r => ∃ (g : SourceLatticeEndFamily Md) (gv : TargetLatticeEndFamily X Mv) (R : Matrix (Fin n) (Fin n) (WittRingOfSource X om)),
    FFm Md Mv Set.univ g gv ∧ (∀ j, ∃ κ c, c < κ ∧ MuLe Mv ev gv j κ c) ∧
    (∀ κ, LinearMap.toMatrix (b κ) (b κ) (IdempotentCornerMaps.cornerMap Md κ (e κ) (g κ) (e κ)) =
      R.map (Ideal.Quotient.mk _)) ∧
    (R.map (fun x : WittRingOfSource X om => (x : PadicAlgCl p))).rank = r
  have hP : ∃ r, P r := by
    obtain ⟨R, hR'⟩ := hR e (wordFamily_ff1 heU)
    refine ⟨_, e, ev, R, heU, fun j => ⟨1, 0, Nat.zero_lt_one, 1, by simp, fun x => ?_⟩, hR', rfl⟩
    rw [map_one, one_smul, ← Module.End.mul_apply, hid, ← Module.End.mul_apply, hid]
  classical
  obtain ⟨g0, gv0, R0, hg0F, hg0M, hg0R, hyp409⟩ := Nat.find_spec hP
  choose κj cj hcj hmj using hg0M
  set c0 := Finset.univ.sup cj with hc0
  have hcj0 : ∀ j, cj j ≤ c0 := fun j => Finset.le_sup (f := cj) (Finset.mem_univ j)
  have hmu0 : ∀ j κ, c0 < κ → MuLe Mv ev gv0 j κ c0 := by
    intro j κ hκ
    have h7 := LineScalarLift.muLe_up hW0 Mv h2 ev gv0 j (bv j) (hid j) (hbv j) (hevF j)
      (stream_family_of_word_family hg0F j) (κj j) (cj j) (hcj j) (hmj j) κ (by have := hcj0 j; omega)
    exact muLe_weaken h7 (hcj0 j)
  have hepF : FFm Md Mv Set.univ (fun κ => e κ * g0 κ * e κ) (fun j κ => ev j κ * gv0 j κ * ev j κ) :=
    family_mul₂ (family_mul₂ heU hg0F) heU
  have hMD : MinData Md Mv e (fun κ => e κ * g0 κ * e κ) ev (fun j κ => ev j κ * gv0 j κ * ev j κ) c0 := by
    refine ⟨heF, hepF, fun κ => ⟨(he κ).1, ?_⟩, fun j κ => ⟨hid j κ, ?_⟩, hevR,
      fun j κ hκ => muLe_idempotent_mul_mul (hid j) (hmu0 j κ hκ)⟩
    · have h8 : ∀ x, e κ * (e κ * x) = e κ * x := fun x => by rw [← mul_assoc, (he κ).1]
      simp only [mul_assoc, h8, (he κ).1]
    · have h8 : ∀ x, ev j κ * (ev j κ * x) = ev j κ * x := fun x => by rw [← mul_assoc, hid j κ]
      simp only [mul_assoc, h8, hid j κ]
  have hRh : IsMinimalRank Md Mv e (fun κ => e κ * g0 κ * e κ) ev n b (Nat.find hP) := by
    refine ⟨hb, ⟨R0, fun κ => ?_, hyp409⟩, fun g gv hgF hgM R hgR =>
      Nat.find_min' hP ⟨g, gv, R, hgF, hgM, hgR, rfl⟩⟩
    exact (congrArg (LinearMap.toMatrix (b κ) (b κ))
      (cornerMap_idempotent_mul_mul Md κ (e κ) (g0 κ) (he κ).1)).trans (hg0R κ)
  refine ⟨Nat.find hP, c0, e, fun κ => e κ * g0 κ * e κ, ev, fun j κ => ev j κ * gv0 j κ * ev j κ,
    hMD, hB p K X hX om hA Md h1 W0 Mv hW0 h2 c0 e _ ev _ hMD n b _ hRh, ?_⟩
  intro ka
  obtain ⟨w, hw0, -, hw⟩ := hepF ka
  obtain ⟨we, hwe0, hweS, hwe⟩ := heF ka
  refine ⟨w.map (dS X), by simpa using hw0, fun l hl idx => ?_, fun j => ?_, fun u' hu' κ hκ => ?_⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.1 hl
    exact (a idx).2
  · exact actsAsScaledRankOneIdempotent_of hnV Mv h2 ev gv0 j (bv j) (hid j) c0 ka (fun hk => hmu0 j ka hk)
      (we.map (prj X j)) (by simpa using hwe0)
      (fun d hd => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd; exact hweS a ha j)
      (fun κ hκ x => (hwe κ hκ).2 j x) w (fun x => (hw ka le_rfl).2 j x)
  · obtain rfl := eq_of_hasSourceDigitLetters_map hu'
    exact ⟨(hw κ hκ).1, (hw κ hκ).2⟩

end WordOperatorStatements
end G
end PadicSections
