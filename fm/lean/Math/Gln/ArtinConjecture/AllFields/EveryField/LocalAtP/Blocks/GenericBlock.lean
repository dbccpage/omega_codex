import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.CyclotomicCharacter
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.MatrixAlgebra
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped ArtinAllFields.EF.LocalAtP.Lo
variable {B : Type} [CommRing B] [Algebra O B]

theorem toB_le : ordinaryBlockIdeal O D ≤ ((RankInduction₂.blk D 0).loc O _).comap (toBlockAlgHom O D) :=
  le_comap (isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective (le_sup_left (a := locs O D.K _)))) fun f _ l => by
    have z := (Lo.ideal_le_ker f).1 (le_sup_right.trans l)
    rw [triangularBlockIdeal_le_ker_iff, blks_le_ker_iff_isBlk, ← bk, bk_comp_toBlockAlgHom]
    exact of_flag (Lo.of_isLoc ((locs_le_ker_iff_isLoc f).1 (le_sup_left.trans l)) z) rfl fun v g i => sub_eq_zero.1 (z.le (Cond.Eqn.mem (.chr v g i)))

theorem toLocal_le_of_triangularBlockIdeal_le {I : Ideal (𝔹 O D)} (le : ordinaryBlockIdeal O D ≤ I) (z c) (d : ∀ v g (i k : Fin D.N), Across c i k → (uB O D).c v g i k ∈ I) :
    Cond.loc O _ { RankInduction₂.blk D 0 with zero := z, cut := fun _ => c } ≤ I.comap (toLocalAlgHom O D) := le_comap (noeth (le_sup_left.trans le)) fun f _ l => by
  obtain ⟨b, t⟩ := (triangularBlockIdeal_le_ker_iff f).1 (le.trans l)
  have h := flag_of_isTriangular (z := z) ((blks_le_ker_iff_isBlk f).1 b) t fun v g i k a => l (d v g i k a)
  rw [Cond.loc, sup_le_iff, locs_le_ker_iff_isLoc, Lo.ideal_le_ker, map_comp_toLocalAlgHom_eq_toLocal, t.toLocal_eq_flag]
  exact ⟨h.isLoc, h.ideal⟩

open scoped Classical in
theorem map_erase (f : 𝕃 O D.K n →ₐ[O] B) : (uL O D.K n).map (f.comp (erase O n fun _ => .univ)) = letI Q := (uL O D.K n).map f
    { Q with c := fun v g => ⟨.diagonal fun i => (Q.c v g).y i i, (Q.c v g).e⟩ } := by
  have ac (i k : Fin (n + 1)) : Across .univ i k ↔ i ≠ k := ⟨fun ⟨j, _, h⟩ => by omega, fun h => ⟨min i k, trivial, by omega⟩⟩
  rw [Lo.map_comp, erase, Loc.map_hom]
  · ext <;> try rfl
    rename_i v g i k
    show f (ite _ _ _) = ite _ (f _) _
    by_cases e : i = k <;> simp [ac, e]
  have m (a) : (uL O D.K n).co a ∈ maximalIdeal _ := by rw [uL, Lo.co_of]; exact Ser.X_mem a
  rintro (a | j | ⟨v, g, ⟨i, k⟩ | j⟩)
  exacts [m (.par a), m (.t j), by have := m (.c v g (.y i k)); by_cases e : i = k <;> simp_all [Loc.co, ElementCoordinate.val, -m], m (.c v g (.e j))]

theorem toBlockAlgHom_dgH (r) : toBlockAlgHom O D (dgH O D r) = erase O _ (fun _ => .univ) (toBlockAlgHom O D r) := by
  refine DFunLike.congr_fun (algHom_ext_of_block_eq (f := ((AlgHom.id O _).comp (toBlockAlgHom O D)).comp (dgH O D))
    (g := ((AlgHom.id O _).comp (erase O _ fun _ => .univ)).comp (toBlockAlgHom O D)) ?_) r
  rw [bk_comp_dgH, bk_comp_toBlockAlgHom, bk_comp_toBlockAlgHom, map_erase]
  generalize (uL O D.K _).map (AlgHom.id O _) = Q
  ext <;> simp +contextual [dg, toB, nm, Matrix.diagonal_apply]

theorem toLocalAlgHom_erase (r) : toLocalAlgHom O D (erase O _ (fun _ => .univ) r) = dgH O D (toLocalAlgHom O D r) := by
  refine DFunLike.congr_fun (Ser.hom_ext (((AlgHom.id O _).comp (toLocalAlgHom O D)).comp (erase O _ fun _ => .univ))
    (((AlgHom.id O _).comp (dgH O D)).comp (toLocalAlgHom O D)) (Lo.X_eq ?_)) r
  rw [← uL, map_erase, map_comp_toLocalAlgHom_eq_toLocal, map_comp_toLocalAlgHom_eq_toLocal, bk_comp_dgH]
  generalize bk (AlgHom.id O (𝔹 O D)) = P
  ext <;> simp only [toL, Lo.flag, yL] <;> split_ifs <;> simp +contextual [dg, nm, Matrix.diagonal_apply, Matrix.one_apply]

section
variable [IsCNL B] [IsDomain B] {z : 𝔹 O D →ₐ[O] B} (loc : IsLocalHom z) (ch : (p : B) ≠ 0)
include loc ch

theorem avoids (t : ordinaryBlockIdeal O D ≤ RingHom.ker z) : (toL (bk z)).Avoids O 1 ⊥ := by
  intro v i k _
  obtain ⟨g, I, ne⟩ := exists_inertia v
  have key {a b : ℤ} (h : (epow O g.1 a : B) = epow O g.1 1 * epow O g.1 b) : a = b + 1 :=
    eps_inj O ne (Units.ext (padicInt_ringHom_injective₂ ((algebraMap O B).comp (padicIntHom p O)) ch (by simpa [epow, add_comm b, zpow_add] using h)))
  refine ⟨g, fun h => ?_⟩
  rw [Ideal.mem_bot, sub_eq_zero] at h
  by_cases m : v ∈ DistinguishedWildPrimes D <;> simp only [toL, Lo.flag, yL, m, dite_true, dite_false, nm, Matrix.of_apply, if_true] at h
  · have w (i) := ((blks_le_ker_iff_isBlk z).1 (le_sup_left.trans t)).wt ⟨v, m⟩ g i _ (blk_wt _ i) I
    rw [w, w] at h
    exact (Lo.par_blk (n := 2 * D.b)).gap v k k.is_le i i.is_le _ (blk_wt ⟨v, m⟩ k) (key h ▸ blk_wt ⟨v, m⟩ i)
  · simpa using key (a := 0) (b := 0) (by simpa [epow] using h)

theorem split_tri (t : ordinaryBlockIdeal O D ≤ RingHom.ker z) : Split z (ordinaryBlockIdeal O D) (dgH O D) := by
  have lb : (RankInduction₂.blk D 0).loc O _ ≤ (ordinaryBlockIdeal O D).comap (toLocalAlgHom O D) := toLocal_le_of_triangularBlockIdeal_le le_rfl ∅ ∅ (by simp [Across])
  have val := (Lo.par_blk (D := D) (b := 0) (n := 2 * D.b)).toValid
  have q := RingHom.ker_isPrime (z.comp (toLocalAlgHom O D))
  have av := (Lo.avoids_comap (map_comp_toLocalAlgHom_eq_toLocal z)).2 (avoids loc ch t)
  have le : (RankInduction₂.blk D 0).loc O _ ≤ RingHom.ker (z.comp (toLocalAlgHom O D)) := fun _ m => t (lb m)
  have s := val.smooth D.f1 q le av
  rw [show (RankInduction₂.blk D 0).coef O = ⊥ by simp [Cond.coef, RankInduction₂.blk]] at s
  have := s.isCompleteNoetherianLocal_quotient₄
  exact (split_of inferInstance s (val.smooth_erase D.f1 q le av (fun _ => .univ) fun _ _ => .inr rfl)).retract toB_le lb
    (sub_mem_of le_sup_left ((toLocalAlgHom O D).comp (toBlockAlgHom O D)) fun f l => by rw [← AlgHom.comp_assoc, bk_comp_toBlockAlgHom, map_comp_toLocalAlgHom_eq_toLocal, ((triangularBlockIdeal_le_ker_iff f).1 l).2.toBlock_toLocal₂])
    toBlockAlgHom_dgH toLocalAlgHom_erase (triangularBlockIdeal_le_comap_diagonalHom.trans (Ideal.comap_mono le_sup_left))

theorem split_par (t : ordinaryBlockIdeal O D ≤ RingHom.ker z) : Split z (ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D) (dgH O D) :=
  have l : blks O D ⊔ parallelBlockIdeal O D ≤ ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D := sup_le_sup_right le_sup_left _
  Split.retract (b := .id O _) (split_tri loc ch t) triB_sup_parB_le_comap_prH (fun _ => Ideal.mem_sup_left) (fun r => l (sub_parallelHom_mem r)) parallelHom_diagonalHom_comm (fun _ => rfl)
    ((sup_le (triangularBlockIdeal_le_comap_diagonalHom.trans (Ideal.comap_mono le_sup_left)) parallelBlockIdeal_le_comap_diagonalHom).trans (Ideal.comap_mono l))
end

section
variable (O D)
def parallelDiagonalBlockIdeal : Ideal (𝔹 O D) := ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ⊔ .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k}
abbrev cL : Cond D.K := { RankInduction₂.blk D 0 with zero := .univ }
@[irreducible] def bL : 𝔹 O D →ₐ[O] PlainLocalUniversalRing O D Empty (2 * D.b) := ((uQ O D Empty _).block D 0).hom O
@[irreducible] def sL : PlainLocalUniversalRing O D Empty (2 * D.b) →ₐ[O] 𝔹 O D := (toLocalAlgHom O D).comp (Lo.ret O D _)
end

theorem par_cL : IsPar (cL D) n := have h := Lo.par_blk (D := D) (b := 0) (n := n); ⟨⟨h.gap, h.tie⟩, h.wt, h.cut, h.mem⟩

theorem block_map {R : Type} [CommRing R] (f : R →+* B) (Q : Loc D.K n R) (b) : (Q.block D b).map f = (Q.map f).block D b := by
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  ext i k
  simp only [Loc.block, Blk.map_c]
  split_ifs <;> simp [toMat, wt, blockParameter₂, apply_ite f, apply_dite f]

theorem nm_diag_self (c : Mat n B) : nm (fun i => c i i) c = c := normalise_eq_of_diag_eq fun _ => rfl

theorem block_flag {t} {y : Lo.TriangularComponentFamily D (2 * D.b) B} (h : ∀ (v : DistinguishedWildPrimes D) g, y v g ∈ Gal.tri _ B (up v.1.1)) : (Lo.flag t y).block D 0 = toB (Lo.flag t y) := by
  have s : (sh 0 : Fin (2 * D.b + 1) → Fin (2 * D.b + 1)) = id := by funext i; simp [sh]
  refine Blk.ext rfl (by simp only [Loc.block, s]; rfl) (funext₂ fun v g => ?_)
  have := h v g
  simp only [Loc.block, s, toB, Lo.flag, Matrix.submatrix_id_id]
  rw [normalise_eq_of_diag_eq fun _ => rfl]
  cases u : up v.1.1 <;> rw [u] at this
  exacts [congrArg Matrix.transpose (RealPair.toMat_upper _ (y := (y v g)ᵀ) fun i k o => this k i o), RealPair.toMat_upper _ this]

theorem exists_flag_bk_comp_bL_eq [IsCNL B] {𝔠 : Cond D.K} (f : _ →ₐ[O] B) [IsLocalHom f] (l : conditionLocalIdeal₂ O _ 𝔠 ≤ RingHom.ker f) :
    ∃ t y, Lo.Flag 𝔠 O B t y ∧ Lo.par y = y ∧ bk (f.comp (bL O D)) = toB (Lo.flag t y) := by
  obtain ⟨t, y, h, par, e⟩ := Lo.exists_par_flag_of_ploc_le_ker f l
  refine ⟨t, y, h, par, ?_⟩
  rw [bL, bk_comp_hom_eq_map (small_iff.1 (Rep.block_mem D (fun a => by rw [uQ, Lo.co_of]; exact Ser.X_mem _) (by omega))), block_map]
  exact (congrArg (Loc.block D · 0) e.symm).trans (block_flag fun v => (h.loc v).tri)

theorem triB_sup_parB_le_comap_bL {𝔠 : Cond D.K} (wt : 𝔠.wt = (RankInduction₂.blk D 0).wt) : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ (conditionLocalIdeal₂ O _ 𝔠).comap (bL O D) := le_comap Lo.isNoetherianRing_quotient_ploc fun f _ l => by
  obtain ⟨t, y, h, par, e⟩ := exists_flag_bk_comp_bL_eq f l
  rw [sup_le_iff, triangularBlockIdeal_le_ker_iff, parallelBlockIdeal_le_ker_iff, blks_le_ker_iff_isBlk, ← bk, e]
  refine ⟨of_flag (Q := Lo.flag t y) h wt fun _ _ _ => rfl, ?_⟩
  conv_rhs => rw [← par]
  simp only [toB, Lo.flag, nm_diag_self]
  refine Blk.ext rfl (funext₃ fun v g i => ?_) rfl
  simp only [pr, Lo.par]; cases up v.1.1 <;> rfl

theorem map_sL (f : 𝔹 O D →ₐ[O] B) (l : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ RingHom.ker f) : (uQ O D Empty _).map (f.comp (sL O D)) = toL (bk f) := by
  rw [sup_le_iff, triangularBlockIdeal_le_ker_iff, parallelBlockIdeal_le_ker_iff] at l
  rw [sL, ← AlgHom.comp_assoc, Lo.map_comp, Lo.map_ret, Lo.parLoc_map _ (map_zero _), map_comp_toLocalAlgHom_eq_toLocal, l.1.2.toLocal_eq_flag]
  conv_rhs => rw [← l.2]
  generalize bk f = P
  refine congrArg (Lo.flag 0) (funext₂ fun v g => ?_)
  by_cases m : v ∈ DistinguishedWildPrimes D <;> simp only [Lo.par, Lo.ys, Lo.flag, yL, Lo.base_mem_VV_iff, m, dite_true, dite_false, Matrix.transpose_one, ite_self]
  rfl

theorem sub_sL (r) : r - sL O D (bL O D r) ∈ ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D := sub_mem_of (le_sup_of_le_left le_sup_left) ((sL O D).comp (bL O D)) (fun f l => by
  have t := ((triangularBlockIdeal_le_ker_iff f).1 (le_sup_left.trans l)).2
  rw [← AlgHom.comp_assoc, bL, bk_comp_hom_eq_map (small_iff.1 (Rep.block_mem D (fun a => by rw [uQ, Lo.co_of]; exact Ser.X_mem _) (by omega))), block_map]
  refine (congrArg (Loc.block D · 0) ((map_sL f l).trans t.toLocal_eq_flag)).trans ((block_flag fun v g => ?_).trans (t.toLocal_eq_flag ▸ t.toBlock_toLocal₂))
  rw [yL, dif_pos v.2]; exact t.tri v g) r

theorem sL_le : conditionLocalIdeal₂ O _ (cL D) ≤ (ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D).comap (sL O D) := fun _ m => by
  rw [sL]; exact toLocal_le_of_triangularBlockIdeal_le (le_sup_left (b := parallelBlockIdeal O D)) .univ ∅ (by simp [Across]) (Lo.ret_le par_cL m)

theorem ploc_diag_le_comap_sL : conditionLocalIdeal₂ O _ (cL D).diag ≤ (parallelDiagonalBlockIdeal O D).comap (sL O D) := fun _ m => by
  rw [sL]
  exact toLocal_le_of_triangularBlockIdeal_le (I := parallelDiagonalBlockIdeal O D) (le_sup_of_le_left le_sup_left) .univ .univ
    (fun v g i k ⟨j, _, a⟩ => Ideal.mem_sup_right (Ideal.subset_span ⟨v, g, i, k, by rintro rfl; omega, rfl⟩)) (Lo.ret_le par_cL.diag m)

theorem diaB_eq_comap_bL : parallelDiagonalBlockIdeal O D = (conditionLocalIdeal₂ O _ (cL D).diag).comap (bL O D) := by
  refine le_antisymm (sup_le (triB_sup_parB_le_comap_bL rfl) (le_comap Lo.isNoetherianRing_quotient_ploc fun f _ l => Ideal.span_le.2 ?_)) fun r m =>
    (Submodule.sub_mem_iff_left (parallelDiagonalBlockIdeal O D) (ploc_diag_le_comap_sL m)).1 (Ideal.mem_sup_left (sub_sL r))
  obtain ⟨t, y, h, -, e⟩ := exists_flag_bk_comp_bL_eq f l
  rintro _ ⟨v, g, i, k, ne, rfl⟩
  exact (congrArg (·.c v g i k) e).trans ((if_neg ne).trans ((h.loc v).cut g i k ⟨min i k, trivial, by have := Fin.val_ne_of_ne ne; omega⟩))

instance diaB_isPrime : (parallelDiagonalBlockIdeal O D).IsPrime := diaB_eq_comap_bL (O := O) ▸ (Lo.prime_diag par_cL).comap _

theorem natCast_prime_notMem_diaB : (p : 𝔹 O D) ∉ parallelDiagonalBlockIdeal O D := by
  have q := Lo.prime_diag (O := O) (par_cL (D := D) (n := 2 * D.b))
  have := (Lo.smooth_diag par_cL q le_rfl).comap_sat
  rw [Lo.sat_self q q le_rfl, show (cL D).coef O = ⊥ by simp [Cond.coef, RankInduction₂.blk], Lo.sat_self Ideal.isPrime_bot (q.comap _) bot_le] at this
  rw [diaB_eq_comap_bL, Ideal.mem_comap, map_natCast, ← map_natCast (Algebra.ofId O _), ← Ideal.mem_comap, this]
  simp [NeZero.ne p]

theorem ploc_le_ploc_diag : conditionLocalIdeal₂ O n (cL D) ≤ conditionLocalIdeal₂ O n (cL D).diag := sup_le_sup_left (Ideal.span_mono fun _ h => by
  cases h with
  | cut _ _ _ _ a => simp [Across, RankInduction₂.blk] at a
  | w => exact .w
  | tri _ _ _ _ a => exact .tri _ _ _ _ a
  | chr => exact .chr ..
  | tors _ _ _ a => exact .tors _ _ _ a
  | wt _ _ _ _ a b => exact .wt _ _ _ _ a b
  | zero _ a => exact .zero _ a
  | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => cases a) _

theorem gen_spec : (sat (conditionLocalIdeal₂ O (2 * D.b) (cL D)) (conditionLocalIdeal₂ O _ (cL D).diag)).IsPrime ∧
    (sat (conditionLocalIdeal₂ O _ (cL D)) (conditionLocalIdeal₂ O _ (cL D).diag)).comap (bL O D) = genericBlockIdeal O D := by
  have q := Lo.prime_diag (O := O) (par_cL (D := D) (n := 2 * D.b))
  have le : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ parallelDiagonalBlockIdeal O D := le_sup_left
  have reg := (Lo.smooth par_cL (diaB_isPrime.comap (sL O D)) (ploc_le_ploc_diag.trans ploc_diag_le_comap_sL) (by
    have := noeth (le_sup_left.trans (le_sup_left.trans le))
    have := Ser.isCompleteNoetherianLocal_series_quotient (diaB_isPrime (O := O) (D := D)).ne_top
    let f := Ideal.Quotient.mkₐ O (parallelDiagonalBlockIdeal O D)
    have k : RingHom.ker f = parallelDiagonalBlockIdeal O D := Ideal.mk_ker
    rw [← k]
    exact (Lo.avoids_comap (map_sL f (le.trans k.ge))).2 (avoids ⟨(IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective).1⟩
      (mt Ideal.Quotient.eq_zero_iff_mem.1 natCast_prime_notMem_diaB) (le_sup_left.trans (le.trans k.ge))))).regAt FlaggedLoci.reg_coef
  have e := reg.sat_eq q ploc_le_ploc_diag ploc_diag_le_comap_sL
  refine ⟨e ▸ reg.isPrime_sat, le_antisymm (fun r m => ?_) fun r m => ?_⟩
  · obtain ⟨u, hu, m⟩ := (mem_sat (diaB_isPrime.comap _)).1 (e.le m)
    refine (mem_sat diaB_isPrime).2 ⟨sL O D u, hu, ?_⟩
    simpa [mul_sub] using Ideal.add_mem _ (Ideal.mul_mem_left _ (sL O D u) (sub_sL r)) (Ideal.mem_comap.1 (sL_le m))
  · obtain ⟨u, hu, m⟩ := (mem_sat diaB_isPrime).1 m
    exact (mem_sat q).2 ⟨bL O D u, mt (diaB_eq_comap_bL.ge ·) hu, map_mul (bL O D) u r ▸ triB_sup_parB_le_comap_bL (𝔠 := cL D) rfl m⟩

instance genB_prime : (genericBlockIdeal O D).IsPrime := (gen_spec (O := O)).2 ▸ gen_spec.1.comap _
theorem triangular_sup_parallel_le_genericBlockIdeal : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ genericBlockIdeal O D := le_sat diaB_isPrime
theorem genericBlockIdeal_le_parallelDiagonalBlockIdeal : genericBlockIdeal O D ≤ parallelDiagonalBlockIdeal O D := sat_le diaB_isPrime le_sup_left le_rfl

theorem ordinaryBlockIdeal_le_genericBlockIdeal : ordinaryBlockComponent O D ≤ genericBlockIdeal O D := sat_ordinaryBlockIdeal diaB_isPrime (le_sup_of_le_left le_sup_left) (natCast_prime_notMem_diaB (O := O) (D := D)) ▸ sat_mono le_sup_left le_rfl

theorem spans_iff {G R : Type} [CommRing R] {𝔭 : Ideal R} (q : 𝔭.IsPrime) {f : G → Mat n R} {s} : SpansAt f (Gal.tri n R s) 𝔭 ↔
    ∀ a : Mat n R, (∀ g, ∑ i, ∑ k, a i k * f g i k ∈ 𝔭) → ∀ i k, ¬ Out s i k → a i k ∈ 𝔭 := by
  constructor
  · rintro ⟨u, hu, H⟩ a h i k o
    let l : Mat n R →ₗ[R] R := ∑ i, ∑ k, a i k • Matrix.entryLinearMap R R i k
    have : Submodule.span R (.range f) ⊔ 𝔭 • ⊤ ≤ Submodule.comap l 𝔭 := sup_le (Submodule.span_le.2 (Set.range_subset_iff.2 (by simpa [l] using h)))
      (Submodule.smul_le.2 fun r m x _ => by rw [Submodule.mem_comap, map_smul]; exact 𝔭.mul_mem_right _ m)
    have := this (H (.single i k 1) fun a b h => Matrix.single_apply_of_ne _ _ _ _ _ fun e => o (e.1 ▸ e.2 ▸ h))
    rw [Submodule.mem_comap, map_smul] at this
    simpa [l, Matrix.single_apply, ite_and] using (q.mem_or_mem this).resolve_left hu
  · intro H
    let φ : Mat n R →ₗ[R] Mat n (R ⧸ 𝔭) := (Algebra.linearMap R (R ⧸ 𝔭)).mapMatrix
    have dec {R : Type} [CommRing R] (y : Mat n R) : y = ∑ i, ∑ k, y i k • Matrix.single i k 1 := by simpa using Matrix.matrix_eq_sum_single y
    let N := Submodule.span (R ⧸ 𝔭) (φ '' .range f)
    obtain ⟨c, ne, ι, _, v, l, e⟩ := exists_dual (Λ := R ⧸ 𝔭) (_ ⧸ N)
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨c, mt Ideal.Quotient.eq_zero_iff_mem.2 ne, fun y t => ?_⟩
    have z (j) : l j (N.mkQ (φ y)) = 0 := by
      choose a ha using fun i k => Ideal.Quotient.mk_surjective (l j (N.mkQ (.single i k 1)))
      have k (y) : l j (N.mkQ (φ y)) = 0 ↔ ∑ i, ∑ k, a i k * y i k ∈ 𝔭 := by
        rw [dec (φ y), ← Ideal.Quotient.eq_zero_iff_mem]
        simp only [map_sum, map_smul, ← ha, mul_comm (a _ _)]; rfl
      refine (k y).2 (𝔭.sum_mem fun i _ => 𝔭.sum_mem fun m _ => ?_)
      by_cases o : Out s i m
      · simp [t i m o]
      · exact 𝔭.mul_mem_right _ (H a (fun g => (k _).1 (by
          rw [show N.mkQ (φ (f g)) = 0 from (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨_, ⟨g, rfl⟩, rfl⟩), map_zero])) i m o)
    have : φ (c • y) ∈ N.restrictScalars R := (Submodule.Quotient.mk_eq_zero N).1 ((e (N.mkQ (φ y))).trans (Finset.sum_eq_zero fun j _ => by rw [z, zero_smul]))
    rw [Submodule.restrictScalars_span R (R ⧸ 𝔭) Ideal.Quotient.mk_surjective, Submodule.span_image, ← Submodule.mem_comap, Submodule.comap_map_eq] at this
    refine SetLike.le_def.1 (sup_le_sup_left (fun y h => ?_) _) this
    rw [dec y]
    exact sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem_smul (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ (show φ y = 0 from h) i k)) trivial

theorem uniserial : Uniserial (genericBlockIdeal O D) := by
  have U := uniserial_ordinaryBlockComponent (O := O) (D := D)
  have back {r} (m : prH O D r ∈ ordinaryBlockComponent O D) : r ∈ genericBlockIdeal O D := (Submodule.sub_mem_iff_left _ (ordinaryBlockIdeal_le_genericBlockIdeal m)).1
    (((sup_le_sup_right le_sup_left _).trans triangular_sup_parallel_le_genericBlockIdeal : blks O D ⊔ parallelBlockIdeal O D ≤ _) (sub_parallelHom_mem r))
  have le : genericBlockIdeal O D ≤ (ordinaryBlockComponent O D).comap (prH O D) := sat_le (U.prime.comap _)
    (triB_sup_parB_le_comap_prH.trans (Ideal.comap_mono (sat_ordinaryBlockIdeal diaB_isPrime (le_sup_of_le_left le_sup_left) (natCast_prime_notMem_diaB (O := O) (D := D)) ▸ le_sat diaB_isPrime))) fun _ m => genericBlockIdeal_le_parallelDiagonalBlockIdeal (back m)
  refine ⟨genB_prime, ordinaryBlockIdeal_le_genericBlockIdeal, fun h => natCast_prime_notMem_diaB (genericBlockIdeal_le_parallelDiagonalBlockIdeal h), fun v => (spans_iff genB_prime).2 fun a h i k o => back ?_⟩
  have H := (spans_iff U.prime).1 (U.spans (bs v))
  have c (g i k) : prH O D ((uB O D).c v g i k) = sd (up v.1.1) (fun g => (uB O D).c (bs v) (Lo.pull v.1 g)) g i k := congrArg (·.c v g i k) (bk_comp_prH (.id O (𝔹 O D)))
  replace h g := Ideal.mem_comap.1 (le (h g))
  simp only [map_sum, map_mul, c] at h
  simp only [Lo.up_base] at H
  cases u : up v.1.1 <;> rw [u] at h o
  · exact H (a.map (prH O D))ᵀ (Lo.pull_onto.forall.2 fun g => by rw [Finset.sum_comm, ← inv_inv g]; exact h g⁻¹) k i o
  · exact H (a.map (prH O D)) (Lo.pull_onto.forall.2 h) i k o

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
