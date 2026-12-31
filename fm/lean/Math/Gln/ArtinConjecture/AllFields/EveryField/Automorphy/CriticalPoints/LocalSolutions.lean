import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lift
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealSecant
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalCondition
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Polydisc
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

namespace PlainSolutions
variable {R : Type} [CommRing R] {b m : ℕ} {V : ℕ → Ideal (𝔹 O D)} {𝔮 : Ideal (𝒰 O D.K n)}

theorem det_one {s : Bool} (t : Fin n → R) {y : Gal.Mat n R} (X : Fin (n + 1) → Prop) [DecidablePred X] (o : ∀ i k, Out s i k → X i → y i k = 0)
    (d : ∀ i, X i → y i i = 1) : ((toMat t y).toSquareBlockProp X).det = 1 := by
  have e : ∏ i, (toMat t y).toSquareBlockProp X i i = 1 := Finset.prod_eq_one fun i _ => by simp [Matrix.toSquareBlockProp_def, toMat_apply, d _ i.2]
  rw [← e]
  cases s
  · apply Matrix.det_of_isLowerTriangular
    exact fun i k l => mul_eq_zero_of_right _ (o i.1 k.1 l i.2)
  · apply Matrix.det_of_isUpperTriangular
    exact fun i k l => mul_eq_zero_of_right _ (o i.1 k.1 l i.2)

theorem minor_eq_one {s : Bool} {t : Fin n → R} {y : Gal.Mat n R} (X : Fin (n + 1) → Prop) (o : ∀ i k, Out s i k → X i ∨ X k → y i k = 0)
    (d : ∀ i, X i → y i i = 1) (e : (toMat t y).det = 1) {j : Fin n} (h : (∀ i : Fin (n + 1), j.1 < i.1 → X i) ∨ ∀ i : Fin (n + 1), ¬ j.1 < i.1 → X i) :
    minor t j y = 1 := by
  obtain h | h := h
  · exact det_one t (j.1 < ·.1) (fun i k a x => o i k a (.inl (h i x))) fun i x => d i (h i x)
  suffices (toMat t y).det = minor t j y * ((toMat t y).toSquareBlockProp (¬ j.1 < ·.1)).det by
    rwa [this, det_one t (¬ j.1 < ·.1) (fun i k a x => o i k a (.inl (h i x))) fun i x => d i (h i x), mul_one] at e
  cases s
  · exact (toMat t y).twoBlockTriangular_det (j.1 < ·.1) fun i a k c => mul_eq_zero_of_right _ (o i k (show i < k by omega) (.inl (h i a)))
  · exact (toMat t y).twoBlockTriangular_det' (j.1 < ·.1) fun i a k c => mul_eq_zero_of_right _ (o i k (show k < i by omega) (.inr (h k c)))

theorem t_mul_e {P : Sol D.K n R} (s : IsLoc P.toLoc) (z : ∀ r, BlockTri D b (plain P Empty.elim).toLoc r → r = 0) {v : WildPrime D.K} {g : Dec v.1} {j : Fin n}
    (t : ↑g ∈ Tors v.1) (h : (RankInduction₂.blk D b).wt v j = none ∨ (RankInduction₂.blk D b).wt v (j + 1) = none) : P.t j * (P.c v g).e j = 0 := by
  have a := (s.tors v g t).2 j
  rwa [El.a, minor_eq_one (y := (P.c v g).y) (fun i => (RankInduction₂.blk D b).wt v i = none) (fun i k o x => z _ (.tri v g i k o x))
    (fun i x => (sub_eq_zero.1 (z _ (.chr v g i x))).trans ((s.chr v i).tors g t)) (s.tors v g t).1, sub_eq_self] at a
  simp only [RankInduction₂.blk, ite_eq_right_iff, reduceCtorEq, imp_false] at h ⊢
  refine (le_or_gt b j).imp ?_ ?_ <;> rintro l i c ⟨m, k⟩ <;> simp only [m, true_and] at h <;> omega

theorem comp_block {σ : Type} {f : PlainUniversalRingEmpty O D n →ₐ[O] Ser O σ} {P} (e : (uP O D Empty n).map f = plain P Empty.elim) (h : b + 2 * D.b ≤ n) :
    f.comp (blockP O D n b) = (P.block D b).hom O := by
  have k {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (Q : RankInduction₂.Loc D.K n R) : (Q.block D b).map f = (Q.map f).block D b := by
    have t : f ∘ blockParameter₂ b (2 * D.b) Q.t = blockParameter₂ b _ (f ∘ Q.t) := funext fun j => by simp [blockParameter₂, apply_dite f]
    refine RankInduction₂.Blk.ext rfl rfl (funext₂ fun v g => ?_)
    simp only [RankInduction₂.Blk.map_c, RankInduction₂.Loc.block, apply_ite (Matrix.map · f), Matrix.transpose_map, map_toMat, t]
    rfl
  refine (RankInduction₂.Blk.hom_map _).symm.trans (congrArg (RankInduction₂.Blk.hom O) ?_)
  refine (congrArg (RankInduction₂.Blk.map f) (RankInduction₂.Blk.map_hom (RankInduction₂.Rep.block_mem D (P := (uP O D Empty n).toLoc) (fun a => Pl.uP_mem' (.inl (.loc a))) h))).trans ?_
  exact (k f.toRingHom _).trans (congrArg (·.block D b) e :)

theorem blockTriangular_sup_le_saturation (q : 𝔮.IsPrime) (t : ∀ j, (uS O D.K n).t j ∉ 𝔮) (h : b + 2 * D.b ≤ n) {I} (l : sols O n S ≤ I) (c : onC V S m n b ≤ I.comap (plainToLadder O D n)) :
    blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b) ≤ sat I 𝔮 := by
  obtain rfl | ne := eq_or_ne I ⊤
  · exact le_top.trans (le_sat q)
  have e := JetLifting.map_plainToLadder (O := O) (D := D) (n := n)
  have y (v g i k) : plainToLadder O D n (((uP O D Empty n).c v g).y i k) = ((uS O D.K n).c v g).y i k := congrArg (fun P => (P.c v g).y i k) e
  have k {r} (x : BlockTri D b (uP O D Empty n).toLoc r) : plainToLadder O D n r ∈ I := c (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span x)))
  have tri := fun v g i j o x => k (.tri v g i j o x)
  have chr := fun v g i x => k (.chr v g i x)
  simp only [map_sub, y, JetLifting.f_δ e] at tri chr
  refine sup_le (sup_le (l.trans (le_sat q)) (Ideal.span_le.2 fun r x => ?_)) (le_trans ?_ (le_sat q))
  · cases x with
    | tri v g i j o x => exact le_sat q (tri v g i j o x)
    | chr v g i x => exact le_sat q (chr v g i x)
    | tors v g j o x =>
      obtain ⟨B, _, _, _, π, _, rfl, -⟩ := JetLifting.exists_quot (p := p) inferInstance l ne
      refine (mem_sat q).2 ⟨_, t j, (map_mul π ..).trans (t_mul_e ((sols_le_ker π).1 l).1 (fun r x => ?_) o x)⟩
      cases x with
      | tri v g i j o x => exact tri v g i j o x
      | chr v g i x => exact (map_sub π ..).symm.trans (chr v g i x)
      | tors => rfl
  · rw [Ideal.map_le_iff_le_comap, blockMap, ← comp_block e h]
    exact fun r x => c (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ x))

theorem descend (sm : SmoothAt (plainToLadder O D n) (plainSolutionIdeal O 0 D.K.G S) (sols O n S) 𝔮) (t : ∀ j, (uS O D.K n).t j ∉ 𝔮) (h : b + 2 * D.b ≤ n) :
    ∃ u ∉ 𝔮.comap (plainToLadder O D n), ∀ r ∈ (sat (blockTriangularIdeal O D n b S ⊔ (V m).map (blockMap O D n b)) 𝔮).comap (plainToLadder O D n), u * r ∈ onC V S m n b := by
  by_cases l : onC V S m n b ≤ 𝔮.comap (plainToLadder O D n)
  · have := sm.cnl
    rw [← sup_of_le_right (a := plainSolutionIdeal O 0 D.K.G S) (b := onC V S m n b) (le_sup_left.trans le_sup_left)]
    refine LocalRingUniversalProperty.uniform (sm.prime.comap _) ?_
    rw [← (sm.sup l).comap_sat]
    exact Ideal.comap_mono (LocalRingUniversalProperty.sat_sat sm.prime (blockTriangular_sup_le_saturation sm.prime t h le_sup_left (Ideal.map_le_iff_le_comap.1 le_sup_right)))
  · obtain ⟨u, a, c⟩ := SetLike.not_le_iff_exists.1 l
    exact ⟨u, c, fun r _ => Ideal.mul_mem_right r _ a⟩
end PlainSolutions

theorem into_plain {B : Bases O A} {𝔜} (h : B.Under 𝔜) {V} (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D)) {b} (s : IsSeg D 0 n b) : ∀ᶠ S in high A, ∀ m,
    ∃ u, toK O D Empty n u ∉ B.P 0 n b S ∧ ∀ r ∈ hecke (galois V (𝔜.pt 0 n) b S m), u * plainDataHom O D n r ∈ onC V S m n b := by
  filter_upwards [(h 0 n).locus (B.isBase 0 n) (𝔜.base 0 n), (B.isBase 0 n).isLocus.filter_mono high_le, (𝔜.base 0 n).eventually_isUnobstructed.filter_mono high_le,
    (smooth_plainToLadder (O := O) (n := n)).filter_mono high_le, (B.block_P s).filter_mono high_le] with S ex L U sm bl m
  obtain ⟨𝔮, N, l : _ = (B.P 0 n b S).comap _⟩ := ex (RankInduction₂.blk D b) isPar_blk (Lo.blk_core.trans (B.isBase 0 n).level.choose_spec)
  have L : IsLocus _ _ S (B.P 0 n b S) := L (RankInduction₂.blk D b) isPar_blk (Lo.blk_core.trans (B.isBase 0 n).level.choose_spec)
  have k (r) : plainToLadder O D n r ∈ 𝔮 → toK O D Empty n r ∈ B.P 0 n b S := (l.le ·)
  have t (j) : (uS O D.K n).t j ∉ 𝔮 := by
    have := k ((uP O D Empty n).t j)
    rwa [JetLifting.f_t JetLifting.map_plainToLadder, JetLifting.f_t JetLifting.map_toK_eq_plain, L.t_mem] at this
  have ch : (p : 𝒰 O D.K n) ∉ 𝔮 := by
    have := k p
    rwa [map_natCast, map_natCast, L.p_mem] at this
  have le : 𝔮.comap (blockMap O D n b) ≤ genericBlockIdeal O D := by
    rw [← bl, blockP, blockMap, ← PlainSolutions.comp_block JetLifting.map_toK_eq_plain s.le, ← PlainSolutions.comp_block JetLifting.map_plainToLadder s.le]
    exact fun r => k _
  obtain ⟨u, hu, H⟩ := PlainSolutions.descend (V := V) (m := m)
    (sm 𝔮 N.prime (le_sup_left.trans (U.nice_all (U.at_of_std ArtinAllFieldsProofs.GaloisRibbonGermAtBlock.blk_std) N).ge) ch) t s.le
  rw [(hV.flat_galois U s.le N ch (fun j _ _ => t j) le).2, hecke, ← JetLifting.plainToLadder_data]
  exact ⟨u, fun x => hu (l.ge x), fun r => H _⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
