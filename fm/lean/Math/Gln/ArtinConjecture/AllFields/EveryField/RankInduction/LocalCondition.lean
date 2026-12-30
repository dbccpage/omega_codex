import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalError
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInduction.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonSuccessor.Algebra
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.ErrorVanishing
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.BlockFunctions
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.Regularity
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonInductionStep.NormalField
namespace ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev} {a b m : ℕ} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} (H : LadderSegmentFamilies 𝔜 I)
  {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)}

variable (𝔜 I 𝔩) in
structure Reached : Prop extends Uniserial 𝔩 where
  out : ∃ a, D.N ∣ a ∧ ∃ᶠ S in high A, ∃ 𝔭, Nice ((blk D 0).locus (𝔜.pt a (2 * D.b)) S) 𝔭 (𝔜.pt a _) ∧ Whole 0 𝔭 ∧
    𝔭.comap (blockMap O D _ 0) = 𝔩 ∧ InCodimOne ((blk D 0).locus (𝔜.pt a _) S) 𝔭 (Flat (I a _ 0 S))

include H
theorem LadderSegmentFamilies.into_succ (hV : IsLocal V 𝔩) (m0 : 0 < m) : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m →
    (∀ v g, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g 0 1) → Into (I a n b S) V (𝔜.pt a n) b S (m + 1) := by
  intro a n b h
  filter_upwards [H.family h, Filter.Eventually.filter_mono high_le (𝔜.base a n).eventually_isUnobstructed,
    Filter.Eventually.filter_mono high_le far_isLevel, H.rels_le (m + 1) h] with S hF hU hS homologyRelations hm hE
  exact ArtinAllFieldsProofs.RibbonSuccessorAlgebra.into_succ_at hV h.le (𝔜.base a n) hS.1 hU hF homologyRelations hm hE

theorem LadderSegmentFamilies.step (r : Reached 𝔜 I 𝔩) (hV : IsLocal V 𝔩) (m0 : 0 < m) (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m) :
    ∃ V', IsLocal V' 𝔩 ∧ (∀ k ≤ m, V' k = V k) ∧ Always A fun a n b S => Into (I a n b S) V' (𝔜.pt a n) b S (m + 1) := by
  classical
  have U : Uniserial 𝔩 := r.toUniserial
  have hV0 : IsLocal V (ordinaryBlockComponent O D) := ⟨hV.toIsRibbon, hV.ge, hV.flatAt.mono U.ge⟩
  obtain ⟨α, β, hβ, hE⟩ := H.exists_local hV0 m0 hm
  have hblk : blks O D ≤ ordinaryBlockComponent O D := hV.one ▸ hV.ge 1
  have hbmax : blks O D ≤ maximalIdeal (𝔹 O D) := hblk.trans (U.ge.trans (le_maximalIdeal U.prime.ne_top))
  obtain ⟨a₀, ha₀, hout⟩ := r.out
  have reg : ∀ v g, DefAt (fun x y => y * α v g - x * β v g ∈ ordinaryBlockComponent O D) 𝔩 :=
    ArtinAllFieldsProofs.RibbonErrorCalculus.defAt_of_flat H U hV hm hβ hE ha₀ hout
  obtain ⟨ν, c, hc, h0, hν⟩ := ArtinAllFieldsProofs.RibbonErrorCalculus.exists_field H U hV m0 hm hβ hE reg
  obtain ⟨hJ, hJ'⟩ := U.regAt
  obtain ⟨V', hR, hF, hl, hk, hErr⟩ := IsRibbon.adjust hJ hJ' hV.toIsRibbon hV.flatAt hV.ge m0 ν h0 hc
  have hV' : IsLocal V' 𝔩 := ⟨hR, hl, hF⟩
  refine ⟨V', hV', hk, ?_⟩
  intro a n b hs
  filter_upwards [H.into_succ hV' m0 hs, hm hs, hE hs, (𝔜.base a n).eventually_isUnobstructed.filter_mono high_le] with S h1 h2 h3 hU
  have eG : galois V' (𝔜.pt a n) b S m = galois V (𝔜.pt a n) b S m := by simp only [galois, hk m le_rfl]
  have h2' : Into (I a n b S) V' (𝔜.pt a n) b S m := by unfold Into; rw [eG]; exact h2
  refine h1 h2' fun v g => ?_
  have hle : b + 2 * D.b ≤ n := hs.le
  have hG := hV.ribbon hU hle
  have hG' := hV'.ribbon hU hle
  have hstd : (blk D b).Std n b := ⟨fun _ _ _ => rfl, fun v hv => by simp [blk] at hv⟩
  have hcomap := hU.comap_blockMap hle hstd (by simp [blk]) (fun v _ j hj => by simp [blk] at hj)
  have hw : data O D.K n (uT O D.K n).w = (uS O D.K n).w := by
    have := congrArg (fun P : Dat D.K n (𝒰 O D.K n) => P.w) (map_data (p := p) (O := O) (F := D.K) (n := n)); simpa [Sol.dat] using this
  have hφw : blockMap O D n b (uB O D).w = (uS O _ n).w := by
    have := congrArg (fun P : Blk D (𝒰 O D.K n) => P.w) (map_blockMap (p := p) (O := O) (D := D) (n := n) hle); simpa [Loc.block] using this
  have hnot : ∀ x, x ∉ ordinaryBlockComponent O D → blockMap O D n b x ∉ (blk D b).locus (𝔜.pt a n) S := fun x hx h =>
    hx (by rw [← hcomap]; exact h)
  have hin : ∀ x, x ∈ ordinaryBlockComponent O D → blockMap O D n b x ∈ (blk D b).locus (𝔜.pt a n) S := fun x hx => by
    rw [← hcomap] at hx; exact hx
  have hbt : ∀ (W : ℕ → Ideal (𝔹 O D)) k, blockTriangularIdeal O D n b S ⊔ (W k).map (blockMap O D n b) ≤ galois W (𝔜.pt a n) b S k :=
    fun W k => le_sat hG.prime
  have hfB : (uB O D).f v g ∈ ordinaryBlockComponent O D := ArtinAllFieldsProofs.RibbonErrorCalculus.blockFunction_mem_ordinary_of_le_maximalIdeal hbmax v g
  obtain ⟨u', hu', s', hus⟩ := hV.flat (m + 1) _ (hV.one ▸ hfB)
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (ν ⟨_, hfB⟩)
  have hz' := hErr ⟨_, hfB⟩ a' ha'.symm u' s' hus
  have hY := hν v g ⟨_, hfB⟩ rfl a' ha'.symm
  simp only [Jet, id] at hz'
  refine ArtinAllFieldsProofs.RibbonErrorCalculus.err_eq_zero (data O _ n) hG hG' eG.symm m0 hw
    (x := blockMap O D n b ((uB O D).f v g)) (z := blockMap O D n b s') (u' := blockMap O D n b u')
    (c := blockMap O D n b c) (a := blockMap O D n b a')
    ((hbt V _) (Ideal.mem_sup_left (data_f hle v g))) ((hbt V' _) (Ideal.mem_sup_left (data_f hle v g))) ?_ ?_ ?_ ?_ (h3 v g)
  · have := Ideal.mem_map_of_mem (blockMap O D n b) hus
    rw [map_sub, map_mul, map_mul, hφw] at this
    exact (hbt V _) (Ideal.mem_sup_right this)
  · have := Ideal.mem_map_of_mem (blockMap O D n b) hz'
    simp only [map_sub, map_mul, map_pow, hφw] at this
    exact (hbt V' _) (Ideal.mem_sup_right this)
  · have := hin _ hY
    simpa only [map_add, map_mul] using this
  · intro h
    rcases hG.prime.mem_or_mem h with h | h
    · rcases hG.prime.mem_or_mem h with h | h
      · exact hnot c (fun h' => hc (U.ge h')) h
      · exact hnot _ (hβ v g) h
    · exact hnot u' hu' h

theorem LadderSegmentFamilies.ladder (r : Reached 𝔜 I 𝔩) : ∃ V, IsLocal V 𝔩 ∧ Always A fun a n b S => ∀ m, Into (I a n b S) V (𝔜.pt a n) b S m :=
  ArtinAllFieldsProofs.RibbonLadderExistence.exists_ladder H r.toUniserial fun _ _ hV m0 hm => H.step r hV m0 hm

end ArtinAllFields.EF.RankInduction₂
