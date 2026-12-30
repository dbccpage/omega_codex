import Gln.ArtinConjecture.AllFields.EveryField.Compressions.FormDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisRibbon
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Pseudocharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.ConditionIdeals
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.UniversalSolutionMap
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.GermLength
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.Rat ArtinSoluble ArtinSoluble.CA Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev}

section
variable {O : Type} [CommRing O] [IsScal p O] {V : ℕ → Ideal (𝔹 O D)} {𝔩 : Ideal (𝔹 O D)} {𝔶 : Ideal (𝒰 O D.K n)}

theorem std_blk' : (blk D b).Std n b := ⟨fun _ _ _ => rfl, nofun⟩

theorem plainCurve_le_comap_galois (hV : IsLocal V 𝔩) (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (m : ℕ) :
    onC V S m n b ≤ (galois V 𝔶 b S m).comap (plainToLadder O D n) := by
  have pr := (hV.ribbon U h).prime
  have J : blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b) ≤ galois V 𝔶 b S m := le_sat pr
  have J1 : sols O n S ≤ galois V 𝔶 b S m := fun x k => J (Ideal.mem_sup_left (show x ∈ sols O n S ⊔ _ from Ideal.mem_sup_left k))
  have J2 : Ideal.span {r | BlockTri D b (uS O D.K n).toLoc r} ≤ galois V 𝔶 b S m :=
    fun x k => J (Ideal.mem_sup_left (show x ∈ sols O n S ⊔ _ from Ideal.mem_sup_right k))
  refine sup_le (sup_le ?_ ?_) ?_
  · exact plainSolutionIdeal_plainToLadder.trans (Ideal.comap_mono J1)
  · exact Ideal.span_le.2 fun r hr => J2 (plainToLadder_blockTri hr)
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    refine Ideal.mem_comap.2 (Ideal.mem_comap.2 ?_)
    rw [← AlgHom.comp_apply, plainToLadder_comp_blockP h]
    exact J (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))

theorem w_pow_mem (hV : IsLocal V 𝔩) (h : b + 2 * D.b ≤ n) (m : ℕ) : (uP O D Empty n).w ^ m ∈ onC V S m n b := by
  have k : (uB O D).w ^ m ∈ V m := by
    have := (hV.toIsRibbon.pow_mul m 0 1).2 (by rw [hV.zero]; trivial)
    simpa using this
  rw [← blockP_w h, ← map_pow]
  exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ k)

theorem plainCurve_one_le_sat_sup_span (hV : IsLocal V 𝔩) (h : b + 2 * D.b ≤ n) {P : Ideal (PlainUniversalRingEmpty O D n)} (pr : P.IsPrime)
    (hB : P.comap (blockP O D n b) ≤ ordinaryBlockComponent O D) (m : ℕ) :
    onC V S 1 n b ≤ sat (onC V S m n b ⊔ .span {(uP O D Empty n).w}) P := by
  have base : onC V S m n b ≤ sat (onC V S m n b ⊔ .span {(uP O D Empty n).w}) P := le_sup_left.trans (le_sat pr)
  refine sup_le (sup_le ?_ ?_) ?_
  · exact (le_sup_left.trans le_sup_left : plainSolutionIdeal O 0 D.K.G S ≤ onC V S m n b).trans base
  · exact (le_sup_right.trans le_sup_left : Ideal.span {r | BlockTri D b (uP O D Empty n).toLoc r} ≤ onC V S m n b).trans base
  · rw [Ideal.map_le_iff_le_comap]
    intro r hr
    refine Ideal.mem_comap.2 ?_
    rw [hV.one] at hr
    obtain ⟨u, hu, s, e⟩ := hV.flat m r (by rw [hV.one]; exact hr)
    refine (LocalRingUniversalProperty.sat_sup pr).2 ⟨blockP O D n b u, fun k => hu (hB k), blockP O D n b s, ?_⟩
    have : blockP O D n b (u * r - (uB O D).w * s) ∈ onC V S m n b :=
      Ideal.mem_sup_right (Ideal.mem_map_of_mem (blockP O D n b) e)
    rw [map_sub, map_mul, map_mul, blockP_w h] at this
    exact this
end

section
open ArtinAllFields.Pat (OO)

theorem comap_blockMap_blk {O : Type} [CommRing O] [IsScal p O] {𝔶 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) :
    ((blk D b).locus 𝔶 S).comap (blockMap O D n b) = ordinaryBlockComponent O D :=
  U.comap_blockMap h std_blk' id fun _ _ _ k => k.elim

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {X : Ctx W A}

theorem ribbon_of_level_one (ok : X.Ok) (s : IsSeg D 0 n b)
    (H1 : ∀ᶠ S in high A, X.PlainLocus n b S ≤ X.C n b 1 S) :
    ∀ᶠ S in high A, IsRibbon (uP (OO W) D Empty n).w (X.C n b · S) (X.PlainLocus n b S) ∧ ∀ m, IsNoetherianRing (_ ⧸ onC X.V S m n b) ∧
      X.C n b m S = (galois X.V (X.𝔜.pt 0 n) b S m).comap (plainToLadder _ D n) ∧
        (X.C n b m S).comap (plainDataHom _ D n) = X.𝔱.families X.𝔜 0 n b S m := by
  have far_high : high A ≤ far A := inf_le_left
  filter_upwards [((X.𝔜.base 0 n).eventually_isUnobstructed).filter_mono far_high, (smooth_plainToLadder (O := OO W) (D := D) (A := A) (n := n)).filter_mono far_high,
    ok.into s, ok.segmentFamilies.family s, H1] with S U sm into fam H1
  have h := s.le
  have hB := (comap_blockMap_blk (O := OO W) U h).le
  have g := ok.loc.ribbon U h
  have hA : (blk D b).At (X.𝔜.pt 0 n) := U.at_of_std std_blk'
  have N := U.nice hA
  have p0 : ((p : ℕ) : 𝒰 (OO W) D.K n) ∉ X.Y n b S := fun k => (U.p_mem hA).1 k
  have sl : sols (OO W) n S ≤ X.Y n b S := le_sup_left.trans N.ge
  have cnl := (sm _ g.prime sl p0).cnl
  have gw : IsRibbon (plainToLadder (OO W) D n (uP (OO W) D Empty n).w) (galois X.V (X.𝔜.pt 0 n) b S) (X.Y n b S) := by
    rw [plainToLadder_w]; exact g
  have pr : (X.PlainLocus n b S).IsPrime := g.prime.comap _
  have hB' : (X.PlainLocus n b S).comap (blockP (OO W) D n b) ≤ ordinaryBlockComponent (OO W) D := fun r k => hB (by
    show blockMap (OO W) D n b r ∈ X.Y n b S
    rw [← plainToLadder_comp_blockP h]; exact k)
  have hY : ∀ m, ∀ x ∈ (X.Y n b S).comap (plainToLadder (OO W) D n), ∃ u ∉ (X.Y n b S).comap (plainToLadder (OO W) D n), ∃ s,
      u * x - (uP (OO W) D Empty n).w * s ∈ onC X.V S m n b := fun m x hx =>
    (LocalRingUniversalProperty.sat_sup pr).1 (LocalRingUniversalProperty.sat_sat pr (plainCurve_one_le_sat_sup_span ok.loc h pr hB' m) (H1 hx))
  have le := plainCurve_le_comap_galois (S := S) ok.loc U h
  have eq := sat_eq_comap (plainToLadder (OO W) D n) (uP (OO W) D Empty n).w gw (fun m => onC X.V S m n b) le (w_pow_mem ok.loc h) hY
  have ribbonData := ribbon_of_length (plainToLadder (OO W) D n) (uP (OO W) D Empty n).w gw (fun m => onC X.V S m n b) le (w_pow_mem ok.loc h) hY
  refine ⟨ribbonData, fun m => ⟨FlaggedLoci.noeth (le_sup_left.trans le_sup_left) inferInstance, eq m, ?_⟩⟩
  have e2 : (galois X.V (X.𝔜.pt 0 n) b S m).comap (data (OO W) D.K n).toRingHom = X.𝔱.families X.𝔜 0 n b S m :=
    fam.toIsRibbon.comap_eq (Branches₂.ribbonData g) rfl (into m) le_rfl
  rw [← e2]
  show (sat (onC X.V S m n b) ((X.Y n b S).comap (plainToLadder (OO W) D n))).comap (plainDataHom (OO W) D n) = _
  rw [eq m]
  ext r
  show plainToLadder (OO W) D n (plainDataHom (OO W) D n r) ∈ galois X.V (X.𝔜.pt 0 n) b S m ↔
    data (OO W) D.K n r ∈ galois X.V (X.𝔜.pt 0 n) b S m
  rw [← AlgHom.comp_apply, plainToLadder_comp_dataP]
end

end ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
