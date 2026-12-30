import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.TangentVectors
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.OrdinaryBlockRetract
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ Ideal.Quotient
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem univLocal_coord_mem_maximalIdeal_block (a) : (uL O D.K (2 * D.b)).co a ∈ maximalIdeal _ := by
  rw [show (uL O D.K (2 * D.b)).co a = Ser.X O a from FlaggedLoci.co_map (AlgHom.id O (𝕃 O D.K (2 * D.b))) a]
  exact Ser.X_mem a

variable (O D) in
def blkData : Blk D (𝕃 O D.K (2 * D.b)) :=
  ⟨(uL O D.K (2 * D.b)).w, fun v g i => (uL O D.K (2 * D.b)).δ v.1 g i, fun v g => ((uL O D.K (2 * D.b)).c v.1 g).y⟩

theorem blkData_mem : ∀ a, (blkData O D).co a ∈ maximalIdeal _
  | .w => univLocal_coord_mem_maximalIdeal_block (.par .w)
  | .δ v g i => univLocal_coord_mem_maximalIdeal_block (.par (.δ v.1 g i))
  | .c v g i k => univLocal_coord_mem_maximalIdeal_block (.c v.1 g (.y i k))

variable (O D) in
def locData : Loc D.K (2 * D.b) (𝔹 O D) :=
  ⟨⟨(uB O D).w, fun v g i => if m : v ∈ DistinguishedWildPrimes D then (uB O D).δ ⟨v, m⟩ g i else 1⟩, fun _ => 0,
    fun v g => ⟨if m : v ∈ DistinguishedWildPrimes D then (uB O D).c ⟨v, m⟩ g else 1, fun _ => 0⟩⟩

theorem locData_mem (a) : (locData O D).co a ∈ maximalIdeal _ := by
  rcases a with (_ | ⟨v, g, i⟩) | _ | ⟨v, g, a⟩
  · simpa [Loc.co, Par.co, locData, uB, Blk.of] using Ser.X_mem (O := O) (BlockCoordinate.w (D := D))
  · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, Par.co, locData, uB, Blk.of, m]
    exact Ser.X_mem _
  · simp [Loc.co, locData]
  · rcases a with ⟨i, k⟩ | j
    · by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Loc.co, ElementCoordinate.val, locData, uB, Blk.of, m]
      exact Ser.X_mem _
    · simp [Loc.co, ElementCoordinate.val, locData]

variable (O D) in
def toL : 𝔹 O D →ₐ[O] 𝕃 O D.K (2 * D.b) := (blkData O D).hom O
variable (O D) in
def toB : 𝕃 O D.K (2 * D.b) →ₐ[O] 𝔹 O D := (locData O D).hom O

instance : IsLocalHom (toL O D) := Ser.isLocalHom_ser _
instance : IsLocalHom (toB O D) := Ser.isLocalHom_ser _

theorem univBlock_map_toLocal_eq_blockData : (uB O D).map (toL O D) = blkData O D := Blk.map_hom blkData_mem
theorem map_toB : (uL O D.K (2 * D.b)).map (toB O D) = locData O D := Loc.map_hom locData_mem

theorem toLocal_univBlock_w : toL O D (uB O D).w = (uL O D.K (2 * D.b)).w := congrArg Blk.w univBlock_map_toLocal_eq_blockData
theorem toLocal_univBlock_delta (v : DistinguishedWildPrimes D) (g i) : toL O D ((uB O D).δ v g i) = (uL O D.K (2 * D.b)).δ v.1 g i := congrArg (fun P : Blk D (𝕃 O D.K (2 * D.b)) => P.δ v g i) (univBlock_map_toLocal_eq_blockData (O := O))
theorem toLocal_univBlock_entry (v : DistinguishedWildPrimes D) (g i k) : toL O D ((uB O D).c v g i k) = ((uL O D.K (2 * D.b)).c v.1 g).y i k :=
  congrArg (fun P : Blk D (𝕃 O D.K (2 * D.b)) => P.c v g i k) (univBlock_map_toLocal_eq_blockData (O := O))
theorem toB_w : toB O D (uL O D.K (2 * D.b)).w = (uB O D).w := congrArg (fun P : Loc D.K (2 * D.b) (𝔹 O D) => P.w) map_toB
theorem toB_δ (v : WildPrime D.K) (g i) : toB O D ((uL O D.K (2 * D.b)).δ v g i) = if m : v ∈ DistinguishedWildPrimes D then (uB O D).δ ⟨v, m⟩ g i else 1 :=
  congrArg (fun P : Loc D.K (2 * D.b) (𝔹 O D) => P.δ v g i) map_toB
theorem toB_y (v : WildPrime D.K) (g i k) :
    toB O D (((uL O D.K (2 * D.b)).c v g).y i k) = (if m : v ∈ DistinguishedWildPrimes D then (uB O D).c ⟨v, m⟩ g else 1) i k :=
  congrArg (fun P : Loc D.K (2 * D.b) (𝔹 O D) => (P.c v g).y i k) map_toB
theorem toB_e (v : WildPrime D.K) (g j) : toB O D (((uL O D.K (2 * D.b)).c v g).e j) = 0 :=
  congrArg (fun P : Loc D.K (2 * D.b) (𝔹 O D) => (P.c v g).e j) map_toB

theorem toBlock_toLocal (r) : toB O D (toL O D r) = r := by
  refine DFunLike.congr_fun (Ser.hom_ext ((toB O D).comp (toL O D)) (AlgHom.id O _) fun a => ?_) r
  simp only [AlgHom.comp_apply, AlgHom.id_apply, toL, Blk.hom, Ser.ev_X blkData_mem]
  rcases a with _ | ⟨v, g, i⟩ | ⟨v, g, i, k⟩
  · simp [Blk.co, blkData, toB_w, uB, Blk.of]
  · simp [Blk.co, blkData, toB_δ, v.2, uB, Blk.of]
  · by_cases e : i = k <;> simp [Blk.co, blkData, toB_y, v.2, uB, Blk.of, e]


theorem valid : ((RankInduction₂.blk D 0) : Cond D.K).Valid (2 * D.b) := Cond.Std.valid (b := 0) ⟨fun _ _ _ => rfl, fun _ m => m.elim⟩

def offDiagonalBlockIdeal (O : Type) [CommRing O] (D : Setting p) : Ideal (𝔹 O D) :=
  .span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k}

theorem isCompleteNoetherianLocal_quot_loc : IsCNL (𝕃 O D.K (2 * D.b) ⧸ Cond.loc O (2 * D.b) (RankInduction₂.blk D 0)) := by
  have q := (valid (D := D)).prime_diag (O := O) D.f1
  exact (valid.smooth (O := O) D.f1 q FlaggedLoci.loc_le (valid.avoids D.f1)).isCompleteNoetherianLocal_quotient₄

section pt
variable {B : Type} [CommRing B] [Algebra O B] {f : 𝔹 O D →ₐ[O] B} (l : ordinaryBlockIdeal O D ≤ RingHom.ker f)
include l

theorem pt_tri (v : DistinguishedWildPrimes D) (g) : ((uB O D).c v g).map f ∈ Gal.tri (2 * D.b) B (up v.1.1) := fun i k o =>
  l (Ideal.mem_sup_right (Ideal.subset_span (.inr ⟨v, g, i, k, .inl ⟨o, rfl⟩⟩)))
theorem pt_diag (v : DistinguishedWildPrimes D) (g i) : f ((uB O D).c v g i i) = f ((uB O D).δ v g i) :=
  sub_eq_zero.1 ((map_sub ..).symm.trans (l (Ideal.mem_sup_right (Ideal.subset_span (.inr ⟨v, g, i, i, .inr rfl⟩)))))

variable [IsCNL B] [IsLocalHom f]
theorem pt_blk : IsBlk O ((uB O D).map f) := (blks_le_ker_iff_isBlk f).1 (le_sup_left.trans l)
theorem pt_mul (v : DistinguishedWildPrimes D) (g h) : ((uB O D).c v (g * h)).map f = ((uB O D).c v g).map f * ((uB O D).c v h).map f :=
  (pt_blk l).mul v g h
theorem pt_one (v : DistinguishedWildPrimes D) : ((uB O D).c v 1).map f = 1 := by
  have q := pt_mul l v 1 1
  rw [mul_one] at q
  have d1 (i) : f ((uB O D).δ v 1 i) = 1 := by
    have q : f ((uB O D).δ v (1 * 1) i) = f ((uB O D).δ v 1 i) * f ((uB O D).δ v 1 i) := ((pt_blk l).chr v i).mul 1 1
    rw [mul_one] at q
    have u : IsUnit ((uB O D).δ v 1 i) := IsLocalRing.notMem_maximalIdeal.1 fun h : (uB O D).δ v 1 i ∈ maximalIdeal (𝔹 O D) =>
      (maximalIdeal (𝔹 O D)).ne_top_iff_one.1 (maximalIdeal.isMaximal _).ne_top (by
        simpa [uB, Blk.of] using sub_mem h (Ser.X_mem (O := O) (BlockCoordinate.δ v 1 i)))
    exact (u.map f).mul_eq_left.1 q.symm
  have u : IsUnit (((uB O D).c v 1).map f) := by
    have t := pt_tri l v 1
    refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
    cases h : up v.1.1 <;> rw [h] at t
    · rw [Matrix.det_of_lowerTriangular _ fun i k o => t i k o]; simp [pt_diag l, d1]
    · rw [Matrix.det_of_upperTriangular fun i k o => t i k o]; simp [pt_diag l, d1]
  exact u.mul_eq_left.1 q.symm

end pt

theorem triangularBlocks_le_comap_loc : ordinaryBlockIdeal O D ≤ (Cond.loc O (2 * D.b) (RankInduction₂.blk D 0)).comap (toL O D) := by
  have := isCompleteNoetherianLocal_quot_loc (O := O) (D := D)
  let mk : 𝕃 O D.K (2 * D.b) →ₐ[O] _ := mkₐ O (Cond.loc O (2 * D.b) (RankInduction₂.blk D 0))
  have : IsLocalHom mk := FlaggedLoci.local_mk _
  have : IsLocalHom (mk.comp (toL O D)) := Rep.local_comp mk (toL O D)
  have lk : Cond.loc O (2 * D.b) (RankInduction₂.blk D 0) ≤ RingHom.ker mk := fun _ h => eq_zero_iff_mem.2 h
  intro r hr
  rw [Ideal.mem_comap]
  refine eq_zero_iff_mem.1 ((?_ : ordinaryBlockIdeal O D ≤ RingHom.ker (mk.comp (toL O D))) hr)
  refine sup_le ((blks_le_ker_iff_isBlk _).2 ⟨fun v i => ?_, fun v g i h e hI => ?_, fun v g h => ?_, fun v i k => ?_⟩) (Ideal.span_le.2 ?_)
  · simpa [toLocal_univBlock_delta] using (FlaggedLoci.isLoc lk).chr v.1 i
  · simpa [toLocal_univBlock_delta, sub_eq_zero, FlaggedLoci.map_epow] using FlaggedLoci.eqn lk (.wt v.1 g i h e hI)
  · ext i k
    simpa [toLocal_univBlock_entry, Matrix.mul_apply] using congrFun₂ (FlaggedLoci.y_mul lk v.1 g h) i k
  · simpa [toLocal_univBlock_entry] using FlaggedLoci.y_cont lk v.1 i k
  rintro _ (rfl | ⟨v, g, i, k, ⟨o, rfl⟩ | rfl⟩)
  · simpa [toLocal_univBlock_w] using FlaggedLoci.eqn lk .w
  · simpa [toLocal_univBlock_entry] using FlaggedLoci.eqn lk (.tri v.1 g i k o)
  · simpa [toLocal_univBlock_entry, toLocal_univBlock_delta] using FlaggedLoci.eqn lk (.chr v.1 g i)

theorem sup_offDiagonalBlockIdeal_le_comap : ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D ≤ Ideal.comap (toL O D) (Cond.loc O (2 * D.b) (Cond.diag (RankInduction₂.blk D 0))) := by
  refine sup_le (triangularBlocks_le_comap_loc.trans (Ideal.comap_mono FlaggedLoci.loc_le)) (Ideal.span_le.2 ?_)
  rintro _ ⟨v, g, i, k, e, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, toLocal_univBlock_entry]
  exact Ideal.mem_sup_right (Cond.Eqn.cut v.1 g i k (FlaggedLoci.across_univ (Fin.val_ne_of_ne e))).mem

theorem ne_top : ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D ≠ ⊤ := fun e =>
  ((valid (D := D)).prime_diag (O := O) D.f1).ne_top (Ideal.comap_eq_top_iff.1 (top_le_iff.1 (e.ge.trans sup_offDiagonalBlockIdeal_le_comap)))

theorem toB_loc : Cond.loc O (2 * D.b) (RankInduction₂.blk D 0) ≤ (ordinaryBlockIdeal O D).comap (toB O D) := by
  have : IsCNL (𝔹 O D ⧸ ordinaryBlockIdeal O D) :=
    Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left : blks O D ≤ ordinaryBlockIdeal O D) (le_sup_left.trans sup_offDiagonalBlockIdeal_le_comap) (((valid (D := D)).prime_diag (O := O) D.f1).comap (toL O D))
  let mk : 𝔹 O D →ₐ[O] _ := mkₐ O (ordinaryBlockIdeal O D)
  have : IsLocalHom mk := FlaggedLoci.local_mk _
  have : IsLocalHom (mk.comp (toB O D)) := Rep.local_comp mk (toB O D)
  have lk : ordinaryBlockIdeal O D ≤ RingHom.ker mk := fun _ h => eq_zero_iff_mem.2 h
  have B0 := pt_blk lk
  let Q := (uL O D.K (2 * D.b)).map (mk.comp (toB O D))
  have tri (v g) : (Q.c v g).y ∈ Gal.tri _ _ (up v.1) := by
    intro i k o
    by_cases m : v ∈ DistinguishedWildPrimes D
    · simpa [Q, toB_y, m] using pt_tri lk ⟨v, m⟩ g i k o
    · simp [Q, toB_y, m, Matrix.one_apply_ne (show i ≠ k by rintro rfl; simp [Out] at o)]
  have diag (v g i) : (Q.c v g).y i i = Q.δ v g i := by
    by_cases m : v ∈ DistinguishedWildPrimes D
    · simpa [Q, toB_y, toB_δ, m] using pt_diag lk ⟨v, m⟩ g i
    · simp [Q, toB_y, toB_δ, m]
  have yv (v g) : (Q.c v g).y = if m : v ∈ DistinguishedWildPrimes D then ((uB O D).c ⟨v, m⟩ g).map mk else 1 := by
    ext i k; by_cases m : v ∈ DistinguishedWildPrimes D <;> simp [Q, toB_y, m, Matrix.one_apply, apply_ite mk]
  have e0 (v g j) : (Q.c v g).e j = 0 := by simp [Q, toB_e]
  have chr (v i) : IsChar fun g => Q.δ v g i := by
    by_cases m : v ∈ DistinguishedWildPrimes D
    · simpa [Q, toB_δ, m] using B0.chr ⟨v, m⟩ i
    · exact ⟨fun _ _ => by simp [Q, toB_δ, m], by simpa [Q, toB_δ, m] using IsCont.const (1 : 𝔹 O D ⧸ ordinaryBlockIdeal O D), fun _ _ => by simp [Q, toB_δ, m]⟩
  have hQ : IsLoc Q := by
    refine ⟨chr, fun v => ⟨El.ext ?_ (funext fun j => e0 v 1 j), fun g h => El.ext ?_ (funext fun j => ?_), ?_⟩, fun v g h => ?_⟩
    · rw [yv]; split_ifs with m
      exacts [pt_one lk ⟨v, m⟩, rfl]
    · rw [groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular _ (tri v g) (tri v h), yv, yv, yv]; split_ifs with m
      exacts [pt_mul lk ⟨v, m⟩ g h, (one_mul 1).symm]
    · simp [groupLaw₂, defect_tri _ (tri v g) (tri v h), e0]
    · rintro (⟨i, k⟩ | j) <;> simp only [ElementCoordinate.val]
      · refine IsCont.sub (A := 𝔹 O D ⧸ ordinaryBlockIdeal O D) (?_ : IsCont _ fun g => (Q.c v g).y i k) (.const _)
        simp only [yv]
        by_cases m : v ∈ DistinguishedWildPrimes D
        · simpa [m] using B0.cont ⟨v, m⟩ i k
        · simpa [m] using IsCont.const ((1 : Mat (2 * D.b) (𝔹 O D ⧸ ordinaryBlockIdeal O D)) i k)
      · simpa [e0] using IsCont.const (0 : 𝔹 O D ⧸ ordinaryBlockIdeal O D)
    · have d (i) : Q.δ v g i = 1 := (chr v i).tors g h
      refine ⟨by simp [FlaggedLoci.det_tri _ (tri v g), diag, d], fun j => ?_⟩
      simp [El.a, e0, minor_tri _ (tri v g), diag, d]
  intro r hr
  rw [Ideal.mem_comap]
  refine eq_zero_iff_mem.1 ((?_ : Cond.loc O (2 * D.b) (RankInduction₂.blk D 0) ≤ RingHom.ker (mk.comp (toB O D))) hr)
  refine sup_le ((locs_le_ker_iff_isLoc _).2 hQ) (Ideal.span_le.2 fun r h => ?_)
  cases h with
  | w => exact (congrArg mk toB_w).trans (eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span (.inl rfl))))
  | tri v g i k o => exact tri v g i k o
  | chr v g i => exact (map_sub ..).trans (sub_eq_zero.2 (diag v g i))
  | tors v g j _ => exact e0 v g j
  | wt v g i h e hI =>
    obtain ⟨⟨m, -⟩, -⟩ := FlaggedLoci.blk_wt.1 e
    refine (map_sub ..).trans (sub_eq_zero.2 ?_)
    rw [FlaggedLoci.map_epow]
    simpa [toB_δ, m] using B0.wt ⟨v, m⟩ g i h e hI
  | zero j a => exact a.elim
  | cut v g i k a => simp [Across, RankInduction₂.blk] at a
  | half v g i k a _ => exact a.elim
  | tie v g i k a => exact a.elim
  | modp a b _ => exact b.elim

theorem toB_diag : ((Cond.loc O (2 * D.b) (Cond.diag (RankInduction₂.blk D 0))) : Ideal (𝕃 O D.K (2 * D.b))) ≤ (ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D).comap (toB O D) := by
  refine sup_le ((le_sup_left.trans toB_loc).trans (Ideal.comap_mono le_sup_left)) ?_
  rw [FlaggedLoci.diag_ideal]
  refine sup_le ((le_sup_right.trans toB_loc).trans (Ideal.comap_mono le_sup_left)) (Ideal.span_le.2 ?_)
  rintro _ ⟨v, g, i, k, e, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, toB_y]
  by_cases m : v ∈ DistinguishedWildPrimes D
  · rw [dif_pos m]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨v, m⟩, g, i, k, e, rfl⟩)
  · rw [dif_neg m, Matrix.one_apply_ne e]; exact zero_mem _

theorem sup_offDiagonalBlockIdeal_eq_comap : ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D = Ideal.comap (toL O D) (Cond.loc O (2 * D.b) (Cond.diag (RankInduction₂.blk D 0))) :=
  sup_offDiagonalBlockIdeal_le_comap.antisymm fun r h => toBlock_toLocal (O := O) r ▸ toB_diag h

theorem prime_J : (ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D).IsPrime := by
  have := (valid (D := D)).prime_diag (O := O) D.f1
  rw [sup_offDiagonalBlockIdeal_eq_comap]; infer_instance

theorem comap_diag_O : ((Cond.loc O (2 * D.b) (Cond.diag (RankInduction₂.blk D 0))) : Ideal (𝕃 O D.K (2 * D.b))).comap (Algebra.ofId O _) = ⊥ := by
  have q := (valid (D := D)).prime_diag (O := O) D.f1
  have s := (valid (D := D)).smooth_diag (O := O) D.f1
  refine eq_bot_iff.2 fun a ha => ?_
  have m := s.comap_sat.le (le_sat (J := (Cond.loc O (2 * D.b) (Cond.diag (RankInduction₂.blk D 0)))) s.prime ha)
  obtain ⟨u, hu, e⟩ := (mem_sat (s.prime.comap _)).1 m
  rw [FlaggedLoci.coef_neg (fun h : (RankInduction₂.blk D 0).modp => h.elim), Ideal.mem_bot] at e
  exact (mul_eq_zero.1 e).resolve_left fun z => hu (z ▸ zero_mem _)

theorem algebraMap_mem {a : O} (h : algebraMap O (𝔹 O D) a ∈ ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D) : a = 0 := by
  have := sup_offDiagonalBlockIdeal_le_comap h
  rw [Ideal.mem_comap, AlgHom.commutes] at this
  exact Ideal.mem_bot.1 ((comap_diag_O (D := D)).le this)

theorem exists_eps (v : WildPrime D.K) : ∃ g : Dec v.1, (padicIntHom p O ↑(D.K.ε g.1 ^ (1 : ℤ))) ≠ 1 := by
  obtain ⟨x, m, e⟩ := D.exists_witness v.2
  refine ⟨⟨x, m⟩, fun h => ?_⟩
  have e' : (D.K.ε x : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ D.a := e
  rw [zpow_one, e', map_add, map_one, map_pow, map_natCast, add_eq_left] at h
  exact NeZero.ne p (Nat.cast_eq_zero.1 (eq_zero_of_pow_eq_zero h))

theorem avoids : (uL O D.K (2 * D.b)).Avoids O 1 ((ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D).comap (toB O D)) := by
  intro v i k ne
  by_cases m : v ∈ DistinguishedWildPrimes D
  · obtain ⟨g, h⟩ := (valid (D := D)).avoids (O := O) D.f1 v ne
    refine ⟨g, fun h' => h ?_⟩
    rw [Ideal.mem_comap, map_sub, map_mul, toB_δ, toB_δ, dif_pos m, dif_pos m, FlaggedLoci.map_epow] at h'
    have := sup_offDiagonalBlockIdeal_le_comap h'
    rwa [Ideal.mem_comap, map_sub, map_mul, toLocal_univBlock_delta, toLocal_univBlock_delta, FlaggedLoci.map_epow] at this
  · obtain ⟨g, h⟩ := exists_eps (O := O) v
    refine ⟨g, fun h' => h ?_⟩
    rw [Ideal.mem_comap, map_sub, map_mul, toB_δ, toB_δ, dif_neg m, dif_neg m, FlaggedLoci.map_epow, mul_one, epow, ← map_one (algebraMap O (𝔹 O D)), ← map_sub] at h'
    exact (sub_eq_zero.1 (algebraMap_mem h')).symm

variable (O D) in
def P : Ideal (𝕃 O D.K (2 * D.b)) := sat (Cond.loc O (2 * D.b) (RankInduction₂.blk D 0)) ((ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D).comap (toB O D))

theorem loc_le_pt : Cond.loc O (2 * D.b) (RankInduction₂.blk D 0) ≤ (ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D).comap (toB O D) := FlaggedLoci.loc_le.trans toB_diag

theorem P_prime : (P O D).IsPrime :=
  ((valid.smooth (O := O) D.f1 (prime_J.comap _) loc_le_pt avoids).regAt FlaggedLoci.reg_coef).isPrime_sat

theorem P_le : P O D ≤ sat (Cond.loc O (2 * D.b) (RankInduction₂.blk D 0)) (Cond.loc O (2 * D.b) (Cond.diag (RankInduction₂.blk D 0))) := sat_mono le_rfl toB_diag

theorem P_ge : sat (Cond.loc O (2 * D.b) (RankInduction₂.blk D 0)) (Cond.loc O (2 * D.b) (Cond.diag (RankInduction₂.blk D 0))) ≤ P O D :=
  sat_le P_prime (le_sat (prime_J.comap _)) (sat_le (valid.prime_diag D.f1) FlaggedLoci.loc_le toB_diag)

theorem ordinaryBlocks_eq_comap_toLocal : ordinaryBlockComponent O D = (P O D).comap (toL O D) := by
  have qJ := prime_J (O := O) (D := D)
  ext r
  rw [ordinaryBlockComponent, Ideal.mem_comap]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, m⟩ := (mem_sat qJ).1 h
    refine P_ge ((mem_sat (valid.prime_diag D.f1)).2 ⟨toL O D u, ?_, ?_⟩)
    · exact fun k => hu (sup_offDiagonalBlockIdeal_eq_comap.ge k)
    · rw [← map_mul]; exact triangularBlocks_le_comap_loc m
  · obtain ⟨u, hu, m⟩ := (mem_sat (qJ.comap _)).1 h
    refine (mem_sat qJ).2 ⟨toB O D u, hu, ?_⟩
    simpa [toBlock_toLocal] using toB_loc m

theorem uniserial : Uniserial (ordinaryBlockComponent O D) := by
  have qJ := prime_J (O := O) (D := D)
  have q : (ordinaryBlockComponent O D).IsPrime := by rw [ordinaryBlocks_eq_comap_toLocal]; exact P_prime.comap _
  have le : ordinaryBlockComponent O D ≤ ordinaryBlockIdeal O D ⊔ offDiagonalBlockIdeal O D := sat_le qJ le_sup_left le_rfl
  refine ⟨q, le_rfl, fun h => NeZero.ne p (Nat.cast_eq_zero.1 (algebraMap_mem (D := D) (a := (p : O)) ?_)), fun v => ?_⟩
  · rw [map_natCast]; exact le h
  have ge : ordinaryBlockIdeal O D ≤ ordinaryBlockComponent O D := le_sat qJ
  have : IsCNL (𝔹 O D ⧸ ordinaryBlockComponent O D) := Smo.isCompleteNoetherianLocal_quotient_of_le (le_sup_left.trans ge) le_rfl q
  have : Nontrivial (𝔹 O D ⧸ ordinaryBlockComponent O D) := Ideal.Quotient.nontrivial_iff.2 q.ne_top
  have : IsLocalHom (mkₐ O (ordinaryBlockComponent O D)) := FlaggedLoci.local_mk _
  have l : ordinaryBlockIdeal O D ≤ RingHom.ker (mkₐ O (ordinaryBlockComponent O D)) := fun _ h => eq_zero_iff_mem.2 (ge h)
  let ι := algebraMap (𝔹 O D ⧸ ordinaryBlockComponent O D) (ordinaryBlockComponent O D).ResidueField
  let ρ : Dec v.1.1 →* Mat (2 * D.b) _ := ι.mapMatrix.toMonoidHom.comp
    ⟨⟨fun g => ((uB O D).c v g).map (mkₐ O (ordinaryBlockComponent O D)), pt_one l v⟩, pt_mul l v⟩
  let δ (i : Fin (2 * D.b + 1)) : Dec v.1.1 →* (ordinaryBlockComponent O D).ResidueField := ι.toMonoidHom.comp
    ⟨⟨fun g => mkₐ O (ordinaryBlockComponent O D) ((uB O D).δ v g i), (pt_diag l v 1 i).symm.trans ((congrFun₂ (pt_one l v) i i).trans (Matrix.one_apply_eq i))⟩,
      ((pt_blk l).chr v i).mul⟩
  have e (g) : ((uB O D).c v g).map (algebraMap _ (ordinaryBlockComponent O D).ResidueField) = ρ g := by ext i k; rfl
  apply FlaggedLoci.spansAt_of_field
  simp only [e]
  refine FlaggedLoci.span_field ρ (fun g i k o => (congrArg ι (pt_tri l v g i k o)).trans ι.map_zero) δ (fun g i => congrArg ι (pt_diag l v g i)) fun i k o => ?_
  obtain ⟨g, g', x⟩ := FlaggedLoci.exists_commutatorEntry_notMem_sat (O := O) (valid (D := D)) D.f1
    (fun w => lt_of_lt_of_le (by positivity) (D.le_locDeg D.L_le_K D.K_le_F w.2)) (v := v.1) rfl (fun m => m.elim) o
  have x' : FlaggedLoci.commutatorEntry ((uB O D).c v g) ((uB O D).c v g') i k ∉ ordinaryBlockComponent O D := by
    rw [ordinaryBlocks_eq_comap_toLocal, Ideal.mem_comap]
    refine fun h => x (P_le ?_)
    simpa [FlaggedLoci.commutatorEntry, toLocal_univBlock_entry] using h
  rw [← Ideal.algebraMap_residueField_eq_zero] at x'
  exact ⟨g, g', by simpa only [← e, FlaggedLoci.commutatorEntry, map_sub, map_mul, Matrix.map_apply] using x'⟩

end ArtinAllFieldsProofs.OrdinaryBlockRetract
