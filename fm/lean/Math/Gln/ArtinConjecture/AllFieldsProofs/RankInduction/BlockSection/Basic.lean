import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockSection.MatrixCopies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LocusBlockSection
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b : ℕ} {S : D.K.Lev}
  {R : Type} [CommRing R]

section block
theorem map_block {R' : Type} [CommRing R'] (f : R →+* R') (P : Loc D.K n R) : (P.block D b).map f = (P.map f).block D b := by
  have t : blockParameter₂ b (2 * D.b) (f ∘ P.t) = f ∘ blockParameter₂ b (2 * D.b) P.t := by funext j; simp [blockParameter₂, apply_dite f]
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  simp only [Loc.block, Blk.map_c, Loc.map, El.map_y]
  split <;> simp [map_toMat, ← t, Matrix.transpose_map, Matrix.submatrix_map, Matrix.transpose_submatrix] <;> rfl

theorem sh_inj (h : b + 2 * D.b ≤ n) : Function.Injective (sh b : Fin D.N → Fin (n + 1)) := fun i k e => Fin.ext (by
  have := congrArg Fin.val e
  rw [FlaggedLoci.sh_val i h, FlaggedLoci.sh_val k h] at this; omega)

theorem out_sh (h : b + 2 * D.b ≤ n) (u : Bool) (i k : Fin D.N) : Out u (sh b i : Fin (n + 1)) (sh b k) ↔ Out u i k := by
  cases u <;> simp only [Out, Fin.lt_def, Bool.false_eq_true, if_true, if_false, FlaggedLoci.sh_val i h, FlaggedLoci.sh_val k h] <;> omega

theorem block_c (h : b + 2 * D.b ≤ n) (P : Loc D.K n R) (v : DistinguishedWildPrimes D) (g) (ht : (P.c v.1 g).y ∈ tri n R (up v.1.1)) :
    (P.block D b).c v g = (P.c v.1 g).y.submatrix (sh b) (sh b) := by
  ext i k
  simp only [Loc.block]
  by_cases o : Out (up v.1.1) i k
  · have z := ht _ _ ((out_sh h _ i k).2 o)
    split <;> simp [toMat_apply, z]
  · cases hu : up v.1.1 <;> simp [Out, hu] at o
    · simp [toMat_apply, wt_of_le, o]
    · simp [toMat_apply, wt_of_le, o]
end block

theorem padicIntHom_inj : Function.Injective (padicIntHom p O) := by
  rw [injective_iff_map_eq_zero]
  intro a e
  by_contra ne
  rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at e
  exact ((PadicInt.unitCoeff ne).isUnit.map (padicIntHom p O)).ne_zero ((mul_eq_zero.1 e).resolve_right (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne p))))

theorem exists_inertia (v : WildPrime D.K) : ∃ z : Dec v.1, z.1.1 ∈ v.1.place.I ∧ ¬ IsOfFinOrder (D.K.ε z.1) := by
  have hu : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (by simp))
  obtain ⟨g, hI, hg⟩ := exists_mem_I_eps_eq (w := v.1.place) v.2 hu.unit
  obtain ⟨k, hk, hm⟩ : ∃ k ≠ 0, g ^ k ∈ D.K.G :=
    (D.K.K.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g).imp fun _ a => ⟨a.1.ne', a.2.2⟩
  refine ⟨⟨⟨g ^ k, hm⟩, Subgroup.mem_subgroupOf.2 (Place.I_le_D _ (pow_mem hI k))⟩, pow_mem hI k, ?_⟩
  rw [show D.K.ε ⟨g ^ k, hm⟩ = hu.unit ^ k from (map_pow (eps p) g k).trans (by rw [hg]), isOfFinOrder_pow]
  rintro (hf | rfl)
  · obtain ⟨d, d0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    have := congrArg Units.val e
    rw [Units.val_pow_eq_pow_val, hu.unit_spec, Units.val_one, ← Nat.cast_pow, Nat.cast_eq_one] at this
    have := Nat.one_lt_pow d0.ne' (show 1 < p + 1 by have := (Fact.out : p.Prime).pos; omega)
    omega
  · exact hk rfl

theorem unit_of_sub_one [IsLocalRing R] {a : R} (h : a - 1 ∈ maximalIdeal R) : IsUnit a := by
  by_contra u
  exact (maximalIdeal R).ne_top_iff_one.1 (maximalIdeal.isMaximal R).ne_top (by simpa using sub_mem (show a ∈ maximalIdeal R from u) h)

section section'
variable (n b) (𝔠 : Cond D.K)
def blockCopyStarts (v : WildPrime D.K) : Finset ℕ := if v ∈ 𝔠.tie then {b, if b ≤ n / 2 then b + (n / 2 + 1) else b - (n / 2 + 1)} else {b}
variable {n b 𝔠}
theorem mem_blockCopyStarts (v : WildPrime D.K) : b ∈ blockCopyStarts n b 𝔠 v := by unfold blockCopyStarts; split <;> simp
theorem segs_eq_of_notMem_tie {v : WildPrime D.K} {c} (hv : v ∉ 𝔠.tie) (h : c ∈ blockCopyStarts n b 𝔠 v) : c = b := by simpa [blockCopyStarts, hv] using h

variable (h : b + 2 * D.b ≤ n) (s : 𝔠.Std n b)
include h s
theorem segs_shift_mem_of_mem_tie {v : WildPrime D.K} (hv : v ∈ 𝔠.tie) {c} (hc : c ∈ blockCopyStarts n b 𝔠 v) :
    (c + 2 * D.b ≤ n / 2 ∧ c + (n / 2 + 1) ∈ blockCopyStarts n b 𝔠 v) ∨ (n / 2 + 1 ≤ c ∧ c - (n / 2 + 1) ∈ blockCopyStarts n b 𝔠 v) := by
  obtain ⟨-, o, -, hb⟩ := s.tie v hv
  rw [Nat.odd_iff] at o
  simp only [blockCopyStarts, if_pos hv, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  split_ifs at hc ⊢ <;> omega
theorem disjointIntervals_segs (v : WildPrime D.K) : DisjointIntervals n (2 * D.b) (blockCopyStarts n b 𝔠 v) := by
  by_cases hv : v ∈ 𝔠.tie
  · obtain ⟨-, o, -, hb⟩ := s.tie v hv
    rw [Nat.odd_iff] at o
    constructor <;> intro c hc <;> simp only [blockCopyStarts, if_pos hv, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
    · split_ifs at hc <;> omega
    · intro c' hc' i ⟨a₁, a₂⟩ ⟨a₃, a₄⟩
      split_ifs at hc hc' <;> omega
  · exact ⟨fun c hc => segs_eq_of_notMem_tie hv hc ▸ h, fun c hc c' hc' _ _ _ => (segs_eq_of_notMem_tie hv hc).trans (segs_eq_of_notMem_tie hv hc').symm⟩

variable {B : Type} [CommRing B]
omit h s
variable (n b 𝔠) in
def sec (P : Blk D B) : Loc D.K n B where
  w := 0
  δ v g i := dl (blockCopyStarts n b 𝔠 v) (fun a => if hv : v ∈ DistinguishedWildPrimes D then P.δ ⟨v, hv⟩ g a else 1) i
  t := 0
  c v g := ⟨emb (blockCopyStarts n b 𝔠 v) (if hv : v ∈ DistinguishedWildPrimes D then P.c ⟨v, hv⟩ g else (1 : Mat (2 * D.b) B)), 0⟩
theorem sec_δ (P : Blk D B) (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) : (sec n b 𝔠 P).δ v g i =
    dl (m := 2 * D.b) (blockCopyStarts n b 𝔠 v) (fun a => if hv : v ∈ DistinguishedWildPrimes D then P.δ ⟨v, hv⟩ g a else 1) i := rfl
theorem sec_y (P : Blk D B) (v : WildPrime D.K) (g : Dec v.1) : ((sec n b 𝔠 P).c v g).y =
    emb (blockCopyStarts n b 𝔠 v) (if hv : v ∈ DistinguishedWildPrimes D then P.c ⟨v, hv⟩ g else (1 : Mat (2 * D.b) B)) := rfl
include h s

variable [IsLocalRing B] {P : Blk D B} (hP : ∀ a, P.co a ∈ maximalIdeal B)
include hP
theorem sec_mem (a) : (sec n b 𝔠 P).co a ∈ maximalIdeal B := by
  rcases a with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩)
  · exact zero_mem _
  · change (sec n b 𝔠 P).δ v g i - 1 ∈ maximalIdeal B
    rw [sec_δ]
    by_cases e : ∃ c ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) c i
    · obtain ⟨c, hc, hi⟩ := e
      rw [dl_apply_of_mem_interval (disjointIntervals_segs h s v) _ hc hi]
      split
      · exact hP (.δ ⟨v, by assumption⟩ g _)
      · simp
    · simp [dl_eq_one_of_not_mem_interval _ e]
  · exact zero_mem _
  · refine emb_mem _ (disjointIntervals_segs h s v) _ (fun a a' => ?_) i k
    split
    · exact hP (.c ⟨v, by assumption⟩ g a a')
    · simp
  · exact zero_mem _

variable [Algebra O B] (hB : IsBlk O P) (ht : ∀ v g, P.c v g ∈ tri (2 * D.b) B (up v.1.1)) (hd : ∀ v g i, P.c v g i i = P.δ v g i)
include hB ht hd
omit hP in
theorem sec_tri (v g) : ((sec n b 𝔠 P).c v g).y ∈ tri n B (up v.1) := by
  refine emb_tri (disjointIntervals_segs h s v) _ ?_
  split
  · exact ht ⟨v, by assumption⟩ g
  · intro i k o
    refine Matrix.one_apply_ne ?_
    rintro rfl
    cases hu : up v.1 <;> simp [Out, hu] at o
omit hP in
theorem sec_diag (v g i) : ((sec n b 𝔠 P).c v g).y i i = (sec n b 𝔠 P).δ v g i := by
  rw [sec_y, sec_δ]
  refine emb_diag (disjointIntervals_segs h s v) _ _ (fun j => ?_) i
  split
  · exact hd ⟨v, by assumption⟩ g j
  · simp

theorem sec_isLoc : IsLoc (sec n b 𝔠 P) := by
  have T v g := sec_tri (O := O) h s hB ht hd v g
  have one (v : DistinguishedWildPrimes D) : P.c v 1 = 1 := by
    have e : P.c v 1 * P.c v 1 = P.c v 1 * 1 := by rw [← hB.mul, mul_one, mul_one]
    refine (((Matrix.isUnit_iff_isUnit_det _).2 (unit_of_sub_one ?_)).mul_left_cancel e)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, RingHom.map_det, sub_eq_zero,
      show (Ideal.Quotient.mk (maximalIdeal B)).mapMatrix (P.c v 1) = 1 from Matrix.ext fun i k => ?_, Matrix.det_one]
    have := Ideal.Quotient.eq_zero_iff_mem.2 (hP (.c v 1 i k))
    simp only [Blk.co, Matrix.sub_apply, map_sub, sub_eq_zero] at this
    simpa [Matrix.one_apply, apply_ite] using this
  have chr (v : WildPrime D.K) (i : Fin (n + 1)) : IsChar fun g => (sec n b 𝔠 P).δ v g i := by
    by_cases e : ∃ c ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) c i
    · obtain ⟨c, hc, hi⟩ := e
      simp only [sec, dl_apply_of_mem_interval (disjointIntervals_segs h s v) _ hc hi]
      by_cases hv : v ∈ DistinguishedWildPrimes D
      · simp only [dif_pos hv]; exact hB.chr ⟨v, hv⟩ _
      · simp only [dif_neg hv]; exact ⟨by simp, .const _, by simp⟩
    · simp only [sec, dl_eq_one_of_not_mem_interval _ e]; exact ⟨by simp, .const _, by simp⟩
  refine ⟨chr, fun v => ⟨El.ext ?_ rfl, fun g g' => ?_, fun a => ?_⟩, fun v g hg => ?_⟩
  · change emb _ _ = (1 : Mat n B)
    rw [show (if hv : v ∈ DistinguishedWildPrimes D then P.c ⟨v, hv⟩ 1 else (1 : Mat (2 * D.b) B)) = 1 by split <;> simp [one], emb_one (disjointIntervals_segs h s v)]
  · refine El.ext ?_ (funext fun j => ?_)
    · rw [groupMul_y_eq_algebraMul, triangularAlgebraMul_eq_mul_of_triangular _ (T v g) (T v g')]
      change emb _ _ = emb _ _ * emb _ _
      rw [← emb_mul (disjointIntervals_segs h s v)]
      congr 1
      split <;> simp [hB.mul]
    · simp only [groupLaw₂, defect_tri _ (T v g) (T v g')]
      simp [sec]
  · obtain ⟨i, k⟩ | j := a
    · simp only [ElementCoordinate.val, Matrix.sub_apply, sec]
      by_cases e : ∃ c ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) c i ∧ InBlockInterval (2 * D.b) c k
      · obtain ⟨c, hc, hi, hk⟩ := e
        simp only [emb_in (disjointIntervals_segs h s v) _ hc hi hk]
        by_cases hv : v ∈ DistinguishedWildPrimes D
        · simp only [dif_pos hv]; exact (hB.cont ⟨v, hv⟩ _ _).sub (.const _)
        · simp only [dif_neg hv]; exact .const _
      · simp only [emb_out _ e]; exact .const _
    · exact .const 0
  · have d (i) : ((sec n b 𝔠 P).c v g).y i i = 1 := (sec_diag (O := O) h s hB ht hd v g i).trans ((chr v i).tors g hg)
    refine ⟨by rw [FlaggedLoci.det_tri _ (T v g)]; simp [d], fun j => ?_⟩
    simp only [El.a, minor_tri _ (T v g)]
    rw [Finset.prod_eq_one fun i _ => d i]
    simp [sec]

theorem sec_block : (sec n b 𝔠 P).block D b = { P with w := 0 } := by
  have hi (v : DistinguishedWildPrimes D) (a : Fin D.N) : InBlockInterval (2 * D.b) b (sh b a : Fin (n + 1)) ∧ ix (2 * D.b) b (sh b a : Fin (n + 1)) = a := by
    have e := FlaggedLoci.sh_val a h
    have := a.2
    have hi : InBlockInterval (2 * D.b) b (sh b a : Fin (n + 1)) := ⟨by omega, by omega⟩
    exact ⟨hi, Fin.ext ((indexInInterval_val hi).trans (by omega))⟩
  refine Blk.ext rfl (funext₃ fun v g a => ?_) (funext₂ fun v g => ?_)
  · change (sec n b 𝔠 P).δ v.1 g (sh b a) = _
    rw [sec_δ, dl_apply_of_mem_interval (disjointIntervals_segs h s v.1) _ (mem_blockCopyStarts v.1) (hi v a).1, (hi v a).2, dif_pos v.2]
  · rw [block_c h _ v g (sec_tri (O := O) h s hB ht hd v.1 g)]
    ext a a'
    change emb _ _ _ _ = _
    rw [emb_in (disjointIntervals_segs h s v.1) _ (mem_blockCopyStarts v.1) (hi v a).1 (hi v a').1, (hi v a).2, (hi v a').2, dif_pos v.2]

omit hP in
theorem sec_eqn (h0 : ¬ 𝔠.modp) (c : ∀ v ∈ DistinguishedWildPrimes D, ∀ j ∈ 𝔠.cut v, v ∉ 𝔠.tie ∧ (j < b ∨ b + 2 * D.b ≤ j))
    {r} (e : 𝔠.Eqn O (sec n b 𝔠 P) r) : r = 0 := by
  have off (v g) {i k : Fin (n + 1)} (ne : i ≠ k)
      (o : ¬ ∃ c ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) c i ∧ InBlockInterval (2 * D.b) c k) : ((sec n b 𝔠 P).c v g).y i k = 0 :=
    (emb_out _ o).trans (if_neg ne)
  cases e with
  | w => rfl
  | tri v g i k a => exact sec_tri (O := O) h s hB ht hd v g i k a
  | chr v g i => exact sub_eq_zero.2 (sec_diag (O := O) h s hB ht hd v g i)
  | tors => rfl
  | zero => rfl
  | modp a m => exact absurd m h0
  | wt v g i x a hg =>
    rw [s.wt v i i.is_le, FlaggedLoci.blk_wt] at a
    obtain ⟨⟨hv, l, l'⟩, rfl⟩ := a
    have hi : InBlockInterval (2 * D.b) b i := ⟨l, by omega⟩
    refine sub_eq_zero.2 ?_
    rw [sec_δ]
    rw [dl_apply_of_mem_interval (disjointIntervals_segs h s v) _ (mem_blockCopyStarts v) hi, dif_pos hv]
    have hN : D.N = 2 * D.b + 1 := rfl
    refine hB.wt ⟨v, hv⟩ g _ _ (FlaggedLoci.blk_wt.2 ⟨⟨hv, Nat.zero_le _, by omega⟩, ?_⟩) hg
    rw [indexInInterval_val hi]
    congr 1; omega
  | cut v g i k a =>
    have ne := Fin.ne_of_val_ne (FlaggedLoci.across_ne a)
    by_cases hv : v ∈ DistinguishedWildPrimes D
    · refine off v g ne ?_
      rintro ⟨q, hq, ⟨a₁, a₂⟩, a₃, a₄⟩
      obtain ⟨j, hj, hj'⟩ := a
      obtain ⟨t, hj''⟩ := c v hv j hj
      obtain rfl := segs_eq_of_notMem_tie t hq
      omega
    · have : ((sec n b 𝔠 P).c v g).y i k ∈ (⊥ : Ideal B) :=
        emb_off ⊥ (disjointIntervals_segs h s v) _ (fun a a' ne => by simp [dif_neg hv, Matrix.one_apply_ne ne]) ne
      simpa using this
  | half v g i k t a =>
    refine off v g (Fin.ne_of_val_ne (FlaggedLoci.across_ne a)) ?_
    rintro ⟨q, hq, ⟨a₁, a₂⟩, a₃, a₄⟩
    obtain ⟨j, rfl, hj'⟩ := a
    rcases segs_shift_mem_of_mem_tie h s t hq with ⟨_, -⟩ | ⟨_, -⟩ <;> omega
  | tie v g i k t =>
    obtain ⟨-, o, -⟩ := s.tie v t
    rw [Nat.odd_iff] at o
    have e₀ (i : Fin (n / 2 + 1)) : (sh 0 i : Fin (n + 1)).1 = i := (FlaggedLoci.sh_val i (by omega)).trans (zero_add _)
    have e₁ (i : Fin (n / 2 + 1)) : (sh (n / 2 + 1) i : Fin (n + 1)).1 = n / 2 + 1 + i := FlaggedLoci.sh_val i (by omega)
    have := e₀ i; have := e₀ k; have := e₁ i; have := e₁ k; have := i.2; have := k.2
    refine sub_eq_zero.2 ?_
    change emb _ _ _ _ = emb _ _ _ _
    by_cases e : ∃ q ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) q (sh 0 i : Fin (n + 1)) ∧ InBlockInterval (2 * D.b) q (sh 0 k : Fin (n + 1))
    · obtain ⟨q, hq, hi, hk⟩ := e
      obtain ⟨hi₁, hi₂⟩ := id hi
      obtain ⟨hk₁, hk₂⟩ := id hk
      obtain ⟨hl, hq'⟩ | ⟨hl, -⟩ := segs_shift_mem_of_mem_tie h s t hq
      · have hi' : InBlockInterval (2 * D.b) (q + (n / 2 + 1)) (sh (n / 2 + 1) i : Fin (n + 1)) := ⟨by omega, by omega⟩
        have hk' : InBlockInterval (2 * D.b) (q + (n / 2 + 1)) (sh (n / 2 + 1) k : Fin (n + 1)) := ⟨by omega, by omega⟩
        rw [emb_in (disjointIntervals_segs h s v) _ hq hi hk, emb_in (disjointIntervals_segs h s v) _ hq' hi' hk']
        rw [show ix (2 * D.b) q (sh 0 i : Fin (n + 1)) = ix (2 * D.b) (q + (n / 2 + 1)) (sh (n / 2 + 1) i : Fin (n + 1)) from
            Fin.ext (by rw [indexInInterval_val hi, indexInInterval_val hi']; omega),
          show ix (2 * D.b) q (sh 0 k : Fin (n + 1)) = ix (2 * D.b) (q + (n / 2 + 1)) (sh (n / 2 + 1) k : Fin (n + 1)) from
            Fin.ext (by rw [indexInInterval_val hk, indexInInterval_val hk']; omega)]
      · omega
    · have e' : ¬ ∃ q ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) q (sh (n / 2 + 1) i : Fin (n + 1)) ∧ InBlockInterval (2 * D.b) q (sh (n / 2 + 1) k : Fin (n + 1)) := by
        rintro ⟨q, hq, ⟨hi₁, hi₂⟩, hk₁, hk₂⟩
        obtain ⟨hl, -⟩ | ⟨hl, hq'⟩ := segs_shift_mem_of_mem_tie h s t hq
        · omega
        · exact e ⟨_, hq', ⟨by omega, by omega⟩, by omega, by omega⟩
      rw [emb_out _ e, emb_out _ e']
      refine if_congr ?_ rfl rfl
      simp only [Fin.ext_iff]; omega

theorem sec_wt (v : WildPrime D.K) : ∃ H : Fin (n + 1) → ℤ, (∀ i, (D.κ : ℤ) ∣ H i) ∧
    ∀ (g : Dec v.1), g.1.1 ∈ v.1.place.I → ∀ i, (sec n b 𝔠 P).δ v g i = epow O g.1 (H i) := by
  refine ⟨fun i => if e : v ∈ DistinguishedWildPrimes D ∧ ∃ q ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) q i then
    (if up v.1 then 1 else -1) * D.κ * (D.b + 0 - ((ix (2 * D.b) e.2.choose i).1 : ℕ) : ℤ) else 0, fun i => ?_, fun g hg i => ?_⟩
  · simp only; split
    · exact (dvd_mul_left _ _).mul_right _
    · exact dvd_zero _
  · simp only; split
    · rename_i e
      rw [sec_δ]
      rw [dl_apply_of_mem_interval (disjointIntervals_segs h s v) _ e.2.choose_spec.1 e.2.choose_spec.2, dif_pos e.1]
      exact hB.wt ⟨v, e.1⟩ g _ _ (FlaggedLoci.blk_wt.2 ⟨⟨e.1, Nat.zero_le _, by have := (ix (2 * D.b) e.2.choose i).2; omega⟩, by simp⟩) hg
    · rename_i e
      rw [show epow O g.1 0 = (1 : B) by simp [epow]]
      rw [sec_δ]
      by_cases e' : ∃ q ∈ blockCopyStarts n b 𝔠 v, InBlockInterval (2 * D.b) q i
      · obtain ⟨q, hq, hi⟩ := e'
        rw [dl_apply_of_mem_interval (disjointIntervals_segs h s v) _ hq hi, dif_neg fun hv => e ⟨hv, q, hq, hi⟩]
      · exact dl_eq_one_of_not_mem_interval _ e'
end section'

theorem isCompleteNoetherianLocal_quot_triB {𝔩 : Ideal (𝔹 O D)} (q : 𝔩.IsPrime) (l : ordinaryBlockIdeal O D ≤ 𝔩) : IsCNL (𝔹 O D ⧸ ordinaryBlockIdeal O D) :=
  Smo.isCompleteNoetherianLocal_quotient_of_le le_sup_left l q

theorem eq_bot_of_p {I : Ideal O} (q : I.IsPrime) (hp : (p : O) ∉ I) {x : O} (m : x ∈ I) : x = 0 := by
  by_contra ne
  have : I.IsMaximal := q.isMaximal fun e => ne (Ideal.mem_bot.1 (e ▸ m))
  exact hp ((IsLocalRing.eq_maximalIdeal this).symm ▸ IsScal.p_mem)

variable {𝔶 : Ideal (𝒰 O D.K n)} {𝔠 : Cond D.K}

set_option maxHeartbeats 1000000 in
theorem core (U : IsUnobstructed₃ 𝔶 S) (h : b + 2 * D.b ≤ n) (s : 𝔠.Std n b) (h0 : ¬ 𝔠.modp)
    (c : ∀ v ∈ DistinguishedWildPrimes D, ∀ j ∈ 𝔠.cut v, v ∉ 𝔠.tie ∧ (j < b ∨ b + 2 * D.b ≤ j)) :
    ordinaryBlockIdeal O D ≤ (𝔠.locus 𝔶 S).comap (blockMap O D n b) ∧
    ∃ 𝔩 : Ideal (𝔹 O D), 𝔩.IsPrime ∧ ordinaryBlockIdeal O D ≤ 𝔩 ∧ (p : 𝔹 O D) ∉ 𝔩 ∧
      (𝔠.locus 𝔶 S).comap (blockMap O D n b) ≤ sat (ordinaryBlockIdeal O D) 𝔩 := by
  have hA := U.at_of_std s
  have V := s.valid
  have sd : 𝔠.diag.Std n b := ⟨s.wt, s.tie⟩
  have qd := V.prime_diag (O := O) D.f1
  let L : 𝔹 O D →ₐ[O] 𝕃 O D.K n := ((uL O D.K n).block D b).hom O
  have mL : (uB O D).map L = (uL O D.K n).block D b :=
    Blk.map_hom (Rep.block_mem D (fun a => by rw [uL, Rep.loc_co_of]; exact Ser.X_mem a) h)
  have map_comp {B : Type} [CommRing B] [Algebra O B] (f : 𝕃 O D.K n →ₐ[O] B) :
      (uB O D).map (f.comp L) = ((uL O D.K n).map f).block D b :=
    calc (uB O D).map (f.comp L) = ((uB O D).map L).map f := Blk.ext rfl rfl rfl
      _ = ((uL O D.K n).block D b).map f := by rw [mL]
      _ = _ := map_block f.toRingHom _
  have hbm : (toLoc O D.K n).comp L = blockMap O D n b := by
    rw [← Blk.hom_map ((toLoc O D.K n).comp L), map_comp, map_toLoc]; rfl
  have ge : ordinaryBlockIdeal O D ≤ (𝔠.locus 𝔶 S).comap (blockMap O D n b) := by
    have := U.isCompleteNoetherianLocal_locus hA
    have := FlaggedLoci.local_mk (O := O) (𝔠.locus 𝔶 S)
    have := Rep.local_comp (mkₐ O (𝔠.locus 𝔶 S)) (toLoc O D.K n)
    let f := (mkₐ O (𝔠.locus 𝔶 S)).comp (toLoc O D.K n)
    have l : 𝔠.loc O n ≤ RingHom.ker f := fun r m => eq_zero_iff_mem.2 (U.loc_le hA m)
    have Q : IsLoc ((uL O D.K n).map f) := FlaggedLoci.isLoc l
    have T v g := FlaggedLoci.y_tri l v g
    have := Rep.local_comp f L
    have E : (uB O D).map (f.comp L) = ((uL O D.K n).map f).block D b := map_comp f
    have bc (v : DistinguishedWildPrimes D) (g) := block_c h ((uL O D.K n).map f) v g (T v.1 g)
    have isb : IsBlk O ((uB O D).map (f.comp L)) := by
      rw [E]
      refine ⟨fun v i => Q.chr v.1 (sh b i), fun v g i x a hg => ?_, fun v g g' => ?_, fun v i k => ?_⟩
      · obtain ⟨⟨hv, -, l'⟩, rfl⟩ := FlaggedLoci.blk_wt.1 a
        have ei := FlaggedLoci.sh_val i h
        have := sub_eq_zero.1 ((map_sub f _ _).symm.trans (FlaggedLoci.eqn l (.wt v.1 g (sh b i) _ (by
          rw [s.wt v.1 _ (sh b i : Fin (n + 1)).is_le, FlaggedLoci.blk_wt]; exact ⟨⟨hv, by omega, by omega⟩, rfl⟩) hg)))
        refine this.trans ((f.commutes _).trans ?_)
        simp only [epow]
        congr 4; rw [ei]; congr 1; omega
      · rw [bc, bc, bc]
        have e : (((uL O D.K n).map f).c v.1 (g * g')).y = _ := FlaggedLoci.y_mul l v.1 g g'
        rw [e]
        ext i k
        rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
        refine (Fintype.sum_of_injective (sh b) (sh_inj h) _ _ (fun j hj => ?_) fun _ => rfl).symm
        by_cases o : Out (up v.1.1) (sh b i : Fin (n + 1)) j
        · rw [T v.1 g _ _ o, zero_mul]
        by_cases o' : Out (up v.1.1) j (sh b k)
        · rw [T v.1 g' _ _ o', mul_zero]
        exfalso
        have ei := FlaggedLoci.sh_val i h; have ek := FlaggedLoci.sh_val k h
        have hij : b ≤ j.1 ∧ j.1 ≤ b + 2 * D.b := by
          have := i.2; have := k.2
          cases hu : up v.1.1 <;> simp only [Out, hu, Fin.lt_def, Bool.false_eq_true, if_true, if_false] at o o' <;> omega
        exact hj ⟨⟨j.1 - b, by omega⟩, Fin.ext ((FlaggedLoci.sh_val _ h).trans (by simp only; omega))⟩
      · simp only [bc]
        exact FlaggedLoci.y_cont l v.1 (sh b i) (sh b k)
    have k : ordinaryBlockIdeal O D ≤ RingHom.ker (f.comp L) := by
      refine sup_le ((blks_le_ker_iff_isBlk _).2 isb) (Ideal.span_le.2 ?_)
      rintro r (rfl | ⟨v, g, i, k, ⟨o, rfl⟩ | rfl⟩) <;> simp only [SetLike.mem_coe, RingHom.mem_ker]
      · exact (congrArg Blk.w E).trans (FlaggedLoci.eqn l .w)
      · exact (congrFun₂ (congrFun₂ (congrArg Blk.c E) v g) i k).trans
          ((congrFun₂ (bc v g) i k).trans (T v.1 g _ _ ((out_sh h _ i k).2 o)))
      · rw [map_sub, sub_eq_zero]
        exact (congrFun₂ (congrFun₂ (congrArg Blk.c E) v g) i i).trans (((congrFun₂ (bc v g) i i).trans (FlaggedLoci.y_diag l v.1 g _)).trans
          (congrFun (congrFun₂ (congrArg Blk.δ E) v g) i).symm)
    intro r m
    rw [← hbm, Ideal.mem_comap]
    exact eq_zero_iff_mem.1 (show mk (𝔠.locus 𝔶 S) ((toLoc O D.K n).comp L r) = 0 from k m)
  let 𝔩 : Ideal (𝔹 O D) := (𝔠.diag.loc O n).comap L
  have ql : 𝔩.IsPrime := Ideal.IsPrime.comap L
  have mem {r} (m : r ∈ (𝔠.locus 𝔶 S).comap (blockMap O D n b)) : L r ∈ sat (𝔠.loc O n) (𝔠.diag.loc O n) := by
    rw [← U.comap_locus hA]; rw [← hbm] at m; exact m
  have tl : ordinaryBlockIdeal O D ≤ 𝔩 := fun r m => sat_le qd FlaggedLoci.loc_le le_rfl (mem (ge m))
  have pl : (p : 𝔹 O D) ∉ 𝔩 := fun m => by
    rw [Ideal.mem_comap, map_natCast] at m
    have := U.loc_le (U.at_of_std sd) m
    rw [Ideal.mem_comap, map_natCast, U.p_mem (U.at_of_std sd)] at this
    exact h0 this
  have offl (v g) {i k : Fin D.N} (ne : i ≠ k) : (uB O D).c v g i k ∈ 𝔩 := by
    rw [Ideal.mem_comap, show L ((uB O D).c v g i k) = ((uL O D.K n).block D b).c v g i k from congrFun₂ (congrFun₂ (congrArg Blk.c mL) v g) i k]
    have y {i' k' : Fin D.N} (ne : i' ≠ k') : ((uL O D.K n).c v.1 g).y (sh b i') (sh b k') ∈ 𝔠.diag.loc O n :=
      Ideal.mem_sup_right (Cond.Eqn.cut v.1 g _ _ (FlaggedLoci.across_univ (Fin.val_ne_of_ne ((sh_inj h).ne ne)))).mem
    simp only [Loc.block]
    split <;> simp only [toMat_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    · exact Ideal.mul_mem_left _ _ (y ne)
    · exact Ideal.mul_mem_left _ _ (y ne)
  refine ⟨ge, 𝔩, ql, tl, pl, fun r m => ?_⟩
  have := isCompleteNoetherianLocal_quot_triB (O := O) (D := D) ql tl
  have := FlaggedLoci.local_mk (O := O) (ordinaryBlockIdeal O D)
  let M := mkₐ O (ordinaryBlockIdeal O D)
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom M
  let P := (uB O D).map M
  have hP (a) : P.co a ∈ maximalIdeal _ := by
    rw [show P.co a = M (Ser.X O a) by simp only [P, uB, Rep.blk_map_of, Rep.blk_co_of]]
    exact fun u => Ser.X_mem a (isUnit_of_map_unit M _ u)
  have hB : IsBlk O P := (blks_le_ker_iff_isBlk M).1 fun x m => eq_zero_iff_mem.2 (Ideal.mem_sup_left m)
  have hS {x} (m : x = (uB O D).w ∨ ∃ (v : DistinguishedWildPrimes D) (g : _) (i k : _), Out (up v.1.1) i k ∧ x = (uB O D).c v g i k ∨
      x = (uB O D).c v g i i - (uB O D).δ v g i) : M x = 0 := eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span m))
  have ht (v g) : P.c v g ∈ tri (2 * D.b) _ (up v.1.1) := fun i k o => hS (.inr ⟨v, g, i, k, .inl ⟨o, rfl⟩⟩)
  have hd (v g i) : P.c v g i i = P.δ v g i := sub_eq_zero.1 ((map_sub M _ _).symm.trans (hS (.inr ⟨v, g, i, i, .inr rfl⟩)))
  have hw : P.w = 0 := hS (.inl rfl)
  let Q := sec n b 𝔠 P
  have hQ := sec_mem h s hP (𝔠 := 𝔠)
  let σ := Q.hom O
  have := (Ser.isLocalHom_iff σ).2 fun a => by rw [show σ (Ser.X O a) = Q.co a from Ser.ev_X hQ a]; exact hQ a
  have eQ : (uL O D.K n).map σ = Q := Loc.map_hom hQ
  have σL : σ.comp L = M := by
    have := Rep.local_comp σ L
    rw [← Blk.hom_map (σ.comp L), map_comp, eQ, sec_block (O := O) h s hP hB ht hd,
      show ({ P with w := 0 } : Blk D _) = P from Blk.ext hw.symm rfl rfl]
    exact Blk.hom_map M
  have kσ : 𝔠.loc O n ≤ RingHom.ker σ := by
    refine sup_le ((locs_le_ker_iff_isLoc σ).2 (by rw [eQ]; exact sec_isLoc (O := O) h s hP hB ht hd)) ((Ideal.map_eq_bot_iff_le_ker _).1 ?_)
    rw [Cond.map_ideal, eQ]
    exact le_bot_iff.1 (Ideal.span_le.2 fun x e => Ideal.mem_bot.2 (sec_eqn (O := O) h s hB ht hd h0 c e))
  let 𝔪 := 𝔩.map M
  have qm : 𝔪.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime tl
  have mm {x} : M x ∈ 𝔪 ↔ x ∈ 𝔩 := Ideal.mem_quotient_iff_mem tl
  let 𝔭 := 𝔪.comap σ
  have qp : 𝔭.IsPrime := Ideal.IsPrime.comap σ
  have dp : 𝔠.diag.loc O n ≤ 𝔭 := by
    have kp : RingHom.ker σ ≤ 𝔭 := fun x e => by rw [Ideal.mem_comap, show σ x = 0 from e]; exact zero_mem 𝔪
    refine sup_le ((le_sup_left.trans kσ).trans kp) ?_
    rw [FlaggedLoci.diag_ideal]
    refine sup_le ((le_sup_right.trans kσ).trans kp) (Ideal.span_le.2 ?_)
    rintro _ ⟨v, g, i, k, ne, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, show σ (((uL O D.K n).c v g).y i k) = (Q.c v g).y i k from congrArg (fun R : Loc D.K n _ => (R.c v g).y i k) eQ]
    refine emb_off 𝔪 (disjointIntervals_segs h s v) _ (fun a a' ne => ?_) ne
    split
    · exact mm.2 (offl ⟨v, by assumption⟩ g ne)
    · simp [Matrix.one_apply_ne ne]
  have av : (uL O D.K n).Avoids O 1 𝔭 := fun v i k _ => by
    obtain ⟨H, hH, e⟩ := sec_wt (O := O) h s hP hB ht hd (𝔠 := 𝔠) v
    obtain ⟨z, hz, fo⟩ := exists_inertia v
    refine ⟨z, fun m => ?_⟩
    have eδ (i) : σ ((uL O D.K n).δ v z i) = epow O z.1 (H i) :=
      (congrArg (fun R : Loc D.K n _ => R.δ v z i) eQ).trans (e z hz i)
    rw [Ideal.mem_comap, map_sub, map_mul, FlaggedLoci.map_epow, eδ, eδ] at m
    simp only [epow] at m
    rw [← map_mul, ← map_mul, ← Units.val_mul, ← zpow_add, ← map_sub] at m
    have h1 : algebraMap O (𝔹 O D) _ ∈ 𝔩 := mm.1 ((M.commutes _).symm ▸ m)
    have h2 := eq_bot_of_p (O := O) (Ideal.IsPrime.comap (algebraMap O (𝔹 O D)) (hK := ql)) (by simpa using pl) h1
    have h3 := injective_zpow_iff_not_isOfFinOrder.2 fo (Units.ext (padicIntHom_inj (sub_eq_zero.1 h2)))
    have := Int.le_of_dvd one_pos ((dvd_add_left (hH k)).1 (h3 ▸ hH i))
    have := Nat.le_of_dvd D.κ_pos ((dvd_mul_right 2 _).trans D.dvd_κ)
    omega
  have R : RegAt (𝔠.loc O n) 𝔭 := (V.smooth D.f1 qp (FlaggedLoci.loc_le.trans dp) av).regAt FlaggedLoci.reg_coef
  have := mem m
  rw [R.sat_eq qd FlaggedLoci.loc_le dp] at this
  obtain ⟨u, hu, hr⟩ := (mem_sat qp).1 this
  obtain ⟨u', hu'⟩ := mk_surjective (σ u)
  refine (mem_sat ql).2 ⟨u', fun a => hu (Ideal.mem_comap.2 (hu' ▸ mm.2 a)), eq_zero_iff_mem.1 ?_⟩
  have := kσ hr
  rw [RingHom.mem_ker, map_mul] at this
  rw [map_mul, hu', show mk (ordinaryBlockIdeal O D) r = σ (L r) from (DFunLike.congr_fun σL r).symm]
  exact this
end ArtinAllFieldsProofs.LocusBlockSection
