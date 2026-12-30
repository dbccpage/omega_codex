import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.DivisorCodimension
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.InitialPoint
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.WildCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.InnerPoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GenericSummands
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseCase
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b c k : ℕ} {S T : D.K.Lev}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 O D.K n)} {C : Cut n}

theorem exists_codim_one {R : Type} [CommRing R] {I J 𝔭 𝔰 : Ideal R} (r : RegAt I 𝔰) (l : I ≤ J) (l' : J ≤ 𝔰) (h : Btw I 𝔭 𝔰) (c : codim I 𝔭 ≤ 1) :
    ∃ x, Btw J x 𝔰 ∧ 𝔭 ≤ x ∧ codim J x ≤ 1 := (ClearPoints.codim_one r l l' h.1 h.2 h.3 c).imp fun _ ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩

theorem zero_condition_all_le_iff {Z} : (zer D b Z).all O n S ≤ 𝔭 ↔ (blk D b).all O n S ≤ 𝔭 ∧ ∀ j : Fin n, j.1 ∈ Z → (uS O D.K n).t j ∈ 𝔭 := by
  refine ⟨fun h => ⟨le_trans (ClearPoints.all_mono (𝔠 := blk D b) (𝔠' := zer D b Z) (fun _ _ _ => id) nofun le_rfl subset_rfl id) h,
    fun j m => h (Ideal.mem_sup_right (Cond.Eqn.mem (.zero j m)))⟩, fun ⟨h, t⟩ => sup_le (le_sup_left.trans h) (Ideal.span_le.2 fun r (e : Cond.Eqn O _ _ r) => ?_)⟩
  have k {r} (e : (blk D b).Eqn O (uS O D.K n).toLoc r) : r ∈ 𝔭 := h (Ideal.mem_sup_right e.mem)
  induction e with
  | w => exact k .w
  | tri v g i j h => exact k (.tri v g i j h)
  | chr v g i => exact k (.chr v g i)
  | tors v g j h => exact k (.tors v g j h)
  | wt v g i h a b => exact k (.wt v g i h a b)
  | zero j h => exact t j h
  | cut v g i j h => exact k (.cut v g i j h)
  | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => exact False.elim a
theorem sheet_le_all (𝔠 : Cond D.K) : Cond.all O n {} S ≤ 𝔠.all O n S := ClearPoints.all_mono nofun nofun (fun _ _ => False.elim) nofun nofun
theorem fixed_le : fixed O n b S ≤ hecke ((blk D b).all O n S) := by
  have δ (v g i) : data O D.K n ((uT O D.K n).δ v g i) = (uS O D.K n).δ v g i := congrArg (·.δ v g i) (map_data (O := O))
  have η (v i) : data O D.K n ((uT O D.K n).η v i) = (uS O D.K n).η v i := congrArg (·.η v i) (map_data (O := O))
  have w : data O D.K n (uT O D.K n).w = (uS O D.K n).w := congrArg (·.w) (map_data (O := O) (F := D.K) (n := n))
  refine sup_le (sup_le ?_ (Ideal.span_le.2 ?_)) ?_
  · have := FlaggedLoci.local_mk (O := O) (sols O n S)
    have := Rep.local_comp (Ideal.Quotient.mkₐ O (sols O n S)) (data O D.K n)
    have s := (sols_le_ker (S := S) (Ideal.Quotient.mkₐ O (sols O n S))).1 fun _ => Ideal.Quotient.eq_zero_iff_mem.2
    refine ((rel₀_le_ker ((Ideal.Quotient.mkₐ O (sols O n S)).comp (data O D.K n))).2 ?_).trans fun r m => Ideal.mem_sup_left (Ideal.Quotient.eq_zero_iff_mem.1 m)
    simp only [AlgHom.comp_apply, δ, η]
    exact ⟨s.chr, fun v h => congrFun (s.η_zero v h)⟩
  · rintro _ ⟨v, g, i, h, x, y, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_sub, δ, FlaggedLoci.map_epow]; exact Ideal.mem_sup_right (Cond.Eqn.mem (.wt v g i h x y))
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, w]; exact Ideal.mem_sup_right (Cond.Eqn.mem .w)

namespace Clear
theorem summand (h : Clear (c + b) 𝔶 S 𝔰) (l : c + k ≤ n) : Clear b (RankInduction₂.summand 𝔶 c k) S (RankInduction₂.summand 𝔰 c k) := 
  ⟨⟨h.prime.comap _, ClearPoints.diag_summand l h.ge, Ideal.comap_mono h.le⟩, ClearPoints.sep_summand l h.sep, fun v I J s i w => by
    simpa [(Summands₂.sh_inj l).eq_iff] using h.free v _ _ (ClearPoints.sameOn l s) (sh c i) (by rwa [FlaggedLoci.sh_val _ l, ClearPoints.blk_shift])⟩
variable (h : Clear b 𝔶 S 𝔰)
include h
theorem mono (l : S ≤ T) : Clear b 𝔶 T 𝔰 := ⟨⟨h.prime, sup_le ((sols_anti l).trans (le_sup_left.trans h.ge)) (le_sup_right.trans h.ge), h.le⟩, h.sep, h.free⟩
theorem p_mem : (p : 𝒰 O D.K n) ∈ 𝔰 := by
  simpa using h.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.modp (p : O) trivial IsScal.p_mem)))
theorem zero_condition_all_le (Z) : (zer D b Z).all O n S ≤ 𝔰 := by
  refine le_trans ?_ h.ge
  exact ClearPoints.all_mono (fun _ _ _ => id) (fun _ _ => trivial) (fun _ _ _ => trivial) subset_rfl fun _ => trivial
theorem avoids (e : ℤ) : (uS O D.K n).Avoids O e 𝔰 := fun v i j ne => not_forall.1 fun m => by
  have s (G) : SameOn 𝔰 v G {i} {j} := ⟨rfl, fun g _ => by
    have := h.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.modp _ trivial (FlaggedLoci.eps_mem (O := O) g.1 e))))
    refine LocalRingUniversalProperty.of_eq (add_mem (m g) (𝔰.mul_mem_right ((uS O D.K n).δ v g j) this)) ?_
    rw [Finset.prod_singleton, Finset.prod_singleton, map_sub, map_one, epow]; ring⟩
  refine ne (Finset.singleton_injective (h.sep v _ _ (fun a m w => ?_) (s _)))
  have := h.free v _ _ (s _) a w
  clear * - this m ne; grind
theorem nice {I} (w : Btw I 𝔭 𝔰) : Nice I 𝔭 𝔶 := ⟨w.1, w.2, w.3.trans h.le, fun v _ _ ne => (h.avoids 1 v ne).imp fun _ => mt (w.3 ·)⟩
theorem locus_le (U : IsUnobstructed₃ 𝔶 S) {𝔠 : Cond D.K} (v : 𝔠.Valid n) (w : Btw (𝔠.all O n S) 𝔭 𝔰) : 𝔠.locus 𝔶 S ≤ 𝔭 := by
  obtain ⟨s, i⟩ := sup_le_iff.1 (w.2.trans w.3)
  have a : 𝔠.At 𝔶 := ⟨v, i.trans h.le⟩
  have d : 𝔠.diag.all O n S ≤ 𝔰 := sup_le s (FlaggedLoci.diag_ideal.trans_le (sup_le i (Ideal.span_le.2 (by
    rintro _ ⟨v, g, i, k, ne, rfl⟩; exact h.ge (Ideal.mem_sup_right (Cond.Eqn.mem (.cut v g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne ne)))))))))
  exact (U.sat_eq a (h.nice ⟨h.prime, (U.locus_le_diag a).trans (sat_le h.prime d h.le), le_rfl⟩)).ge.trans (sat_le w.1 w.2 w.3)
theorem regAt (U : IsUnobstructed₃ 𝔶 S) {Z} (w : Btw ((zer D b Z).all O n S) 𝔭 𝔰) : RegAt ((zer D b Z).all O n S) 𝔭 := 
  U.regAt_all (U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩) (h.nice w)
theorem inner {I} (w : Btw I 𝔭 𝔰) (ch : (p : 𝒰 O D.K n) ∉ 𝔭) (t : ∀ j, (uS O D.K n).t j ∉ 𝔭) : Inner I 𝔭 𝔶 := 
  ⟨h.nice w, ch, t, fun v i k lt m => (h.avoids 0 v lt.ne).elim fun g n => (n (by simpa [epow] using w.3 (m g))).elim⟩
end Clear

theorem Seed.summand (h : Seed (c + b) 𝔶 S 𝔰) (hS : S.Large) (l : c + k ≤ n) : Seed b (RankInduction₂.summand 𝔶 c k) S (RankInduction₂.summand 𝔰 c k) := 
  ⟨h.toClear.summand l, fun _ _ => ClearPoints.seedAt_summand hS l (h.seed 0 0) (le_sup_left.trans h.ge) h.p_mem⟩

theorem clear_locus (U : IsUnobstructed₃ 𝔶 S) (b) : Clear b 𝔶 S ((zeroSetCondition D b .univ).diag.locus 𝔶 S) := by
  have a : (zeroSetCondition D b .univ).diag.At 𝔶 := U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  have N := U.nice a
  refine ⟨⟨N.1, N.2, N.3⟩, fun v I J _ s => Finset.ext fun i => ?_, fun v I J s i w => ?_⟩
  · obtain ⟨ν, x, y⟩ := FlaggedLoci.exists_unram v.1
    exact ClearPoints.mem_iff U a rfl ν y (fun _ => x) (s.2 _ trivial)
  · obtain ⟨ν, g, x, y⟩ := ClearPoints.exists_inertial v
    exact ClearPoints.mem_iff U a rfl ν y (absurd w) (s.2 _ x)

theorem seed_locus (y : IsBase A 𝔶) (b) : ∀ᶠ S in high A, ∀ T, D.IsLevel A.set T → T.Large → S ≤ T → Seed b 𝔶 T ((zeroSetCondition D b .univ).diag.locus 𝔶 S) := by
  filter_upwards [y.isSeedAt b, y.eventually_isUnobstructed.filter_mono high_le] with S se U T lv la le
  exact ⟨(clear_locus U b).mono le, eventually_principal.1 se T ⟨le, la, ⟨T, lv⟩, rfl⟩⟩

theorem shift_edge : ((zer D (C.c + b) {C.edge}).shift C.c).all O C.k S = (blk D b).all O C.k S := by
  apply le_antisymm
  · refine ClearPoints.all_mono (fun v i _ => (ClearPoints.blk_shift v i).symm.trans) ?_ (fun _ _ => id) subset_rfl id
    rintro ⟨j, l⟩ (e : C.c + j = C.edge)
    exfalso
    obtain ⟨k, k', _ | _, _⟩ := C <;> simp only [Cut.c, Cut.edge, cond] at e l <;> omega
  · exact ClearPoints.all_mono (fun v i _ => (ClearPoints.blk_shift v i).trans) nofun (fun _ _ => id) subset_rfl id

theorem codim_summand_le_codim (y : IsBase A 𝔶) (C : Cut n) (b) : ∀ᶠ S in far A, ∀ x, Nice ((zer D (C.c + b) {C.edge}).all O n S) x 𝔶 →
    (blk D b).all O C.k S ≤ summand x C.c C.k ∧ codim ((blk D b).all O C.k S) (summand x C.c C.k) ≤ codim ((zer D (C.c + b) {C.edge}).all O n S) x := by
  filter_upwards [y.eventually_smoothAt_summand₂ C, y.eventually_isUnobstructed] with S sm U x N
  have s := sm (zer D (C.c + b) {C.edge}) x (U.at_of_std (b := C.c + b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩) rfl rfl N
  rw [shift_edge] at s
  exact ⟨s.le.trans (Ideal.comap_mono N.ge), le_self_add.trans s.codim_eq.ge⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
