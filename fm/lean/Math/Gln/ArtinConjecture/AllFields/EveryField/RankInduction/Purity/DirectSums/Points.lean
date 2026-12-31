import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.BlockDiagonal
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.DirectSums.LiftingProperty
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.GeometryDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Summands₂
open Ideal.Quotient (mkₐ eq_zero_iff_mem)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n b c k : ℕ} {S : D.K.Lev} {C : Cut n}
  {R B U : Type} [CommRing R] [CommRing B] [Algebra O B] [CommRing U] [Algebra O U] {W : WildPrime D.K → ℕ → Option ℤ}

def pt (f : 𝒰 O D.K n →ₐ[O] B) : Sol D.K n B := (uS O D.K n).map f
variable (W) in
abbrev wc : Cond D.K := { wt := W }
variable (D b c) in
abbrev part : Cond D.K := wc fun v i => (RankInduction₂.blk D b).wt v (c + i)

section
variable (f : 𝒰 O D.K n →ₐ[O] B)
theorem pt_comp (g : B →ₐ[O] U) : pt (g.comp f) = (pt f).map g := rfl
theorem pt_co (a) : (pt f).co a = f (Ser.X O a) := by rw [pt, co_map, universalSolution_coord_eq_X]
theorem pt_dat : (pt f).dat = (uT O D.K n).map (f.comp (data O D.K n)) :=
  (Sol.dat_map _ f.toRingHom).trans (congrArg (Dat.map f) map_data.symm)
theorem dat_comp (g : B →ₐ[O] U) : (pt (g.comp f)).dat = (pt f).dat.map g.toRingHom := Sol.dat_map (pt f) g.toRingHom
theorem dat_co (a) : (pt f).dat.co a = f (data O D.K n (Ser.X O a)) := by
  rw [pt_dat]; exact (Rep.dat_co_map (f.comp (data O D.K n)).toRingHom _ a).trans (congrArg _ (Rep.dat_co_of _ a))
variable [IsLocalHom f]
theorem pt_sub (h : c + k ≤ n) : pt (f.comp (subMap O D.K n c k)) = (pt f).sub c k := by rw [pt_comp, pt, map_subMap h, sub_map, pt]
theorem pt_mem [IsLocalRing B] (a) : (pt f).co a ∈ maximalIdeal B := by rw [pt_co]; exact fun u => Ser.X_mem a (.of_map f _ u)
variable {f}
theorem pt_inj [IsLocalRing B] [AnalyticLocalRing O B] {g} (e : pt f = pt g) : f = g := Ser.hom_ext _ _ fun a => by rw [← pt_co, ← pt_co, e]
end

theorem blockParameter_cut (h : Half C c k) (t : Fin n → R) : blockParameter₂ c k (fun i => if i.1 = C.edge then 0 else t i) = blockParameter₂ c k t := funext fun j => by
  rw [blockParameter_eq h.le, blockParameter_eq h.le, ed_val_eq_add, if_neg (by rw [half_iff] at h; omega)]
theorem sumSol_sub (h : Half C c k) (P : Sol D.K n R) : (sumSol C.edge P).sub c k = P.sub c k := by
  have s := (half_iff C).1 h
  have m (g : El n R) : mn (fun i => if i.1 = C.edge then 0 else P.t i) (c + k) (sumElement C.edge g).y = mn P.t (c + k) g.y := by
    unfold mn tl; congr 1; ext ⟨i, a⟩ ⟨l, b⟩
    simp only [Matrix.submatrix_apply, toMat_apply, sumElement, Matrix.of_apply, across, wt]
    rw [if_neg (by omega)]; congr 2; ext j; split_ifs <;> first | rfl | omega
  have e (g : El n R) : submatrixElement c k (fun i => if i.1 = C.edge then 0 else P.t i) (sumElement C.edge g) = submatrixElement c k P.t g := by
    ext
    · simp [submatrixElement_y, sumElement, h.within]
    · rw [submatrixElement_e, submatrixElement_e, m]; simp only [sumElement, blockParameter_cut h]
  simp only [Sol.sub, Loc.sub, sumSol, e, blockParameter_cut h]
theorem isSum_sumSol (P : Sol D.K n R) : IsSum C (sumSol C.edge P) :=
  have e (g : El n R) : Dg C (sumElement C.edge g) := ⟨fun _ _ a => by simp [sumElement, a], fun _ a => if_pos a⟩
  ⟨fun _ a => if_pos a, fun _ _ => e _, fun _ => e _, fun _ => e _⟩
theorem IsSum.eq {P : Sol D.K n R} (h : IsSum C P) : sumSol C.edge P = P :=
  have t {t : Fin n → R} (z : BlockDiagonalParameter C t) : (fun i : Fin n => if i.1 = C.edge then 0 else t i) = t := funext fun j => ite_eq_right_iff.2 fun a => (z j a).symm
  have e {g : El n R} (z : Dg C g) : sumElement C.edge g = g := El.ext (by ext i l; simpa [sumElement] using fun a => (z.y i l a).symm) (t z.e)
  Sol.ext rfl rfl (t h.t) (funext₂ fun _ _ => e (h.c _ _)) (funext fun _ => e (h.x _)) rfl (funext fun _ => e (h.j _))

theorem _root_.ArtinAllFields.EF.RankInduction₂.Purity₃.map_sumMap : (uS O D.K n).map (sumMap O D C) = sumSol C.edge (uS O D.K n) := by
  have e {R : Type} [CommRing R] {I : Ideal R} {g : El n R} (a : ElementCoordinate n) (m : a.val g ∈ I) : a.val (sumElement C.edge g) ∈ I := by
    cases a <;> simp only [ElementCoordinate.val, sumElement, Matrix.sub_apply, Matrix.of_apply] <;> split_ifs with x
    exacts [by rw [BlockDiagonalMatrix₂.one _ _ x, sub_self]; exact zero_mem _, m, zero_mem _, m]
  refine Sol.map_hom fun a => ?_
  have m := Summands₂.universalSolution_coord_mem (O := O) a
  rcases a with (_ | _ | _) | _ | _ | _
  exacts [m, ite_mem.2 ⟨fun _ => zero_mem _, fun _ => m⟩, e _ m, e _ m, m, e _ m]
theorem pt_sumMap (f : 𝒰 O D.K n →ₐ[O] B) : pt (f.comp (sumMap O D C)) = sumSol C.edge (pt f) := by
  rw [pt_comp, pt, map_sumMap, pt]; ext <;> simp [sumSol, sumElement, apply_ite f]
theorem sumMap_sub (h : Half C c k) : (sumMap O D C).comp (subMap O D.K n c k) = subMap O D.K n c k :=
  pt_inj (by rw [pt_sub _ h.le, pt, map_sumMap, sumSol_sub h, pt, map_subMap h.le])
theorem sumMap_other : (sumMap O D C).comp (C.other O D.K) = C.other O D.K := by
  have := congrArg pt (sumMap_sub (O := O) (D := D) (half₂ C))
  rw [pt_comp, pt, map_subMap (cut_le' C)] at this
  refine pt_inj ?_
  rw [pt_comp, pt, C.map_other]
  exact congrArg₂ withParameterW this (map_zero (sumMap O D C))
theorem other_eq {f : 𝒰 O D.K n →ₐ[O] B} (w : (pt f).w = 0) : f.comp (C.other O D.K) = f.comp (subMap O D.K n C.c' C.k') := AlgHom.ext fun r => by
  simpa [show f (uS O D.K n).w = 0 from w, sub_eq_zero] using map_dvd f (C.other_sub r)

variable (O S W) in
structure Good (P : Sol D.K n B) : Prop where
  sol : IsSol S P
  w : P.w = 0
  tri : ∀ (v : WildPrime D.K) g i k, Out (up v.1) i k → (P.c v g).y i k = 0
  chr : ∀ v g i, (P.c v g).y i i - P.δ v g i = 0
  tors : ∀ (v : WildPrime D.K) (g : Dec v.1) j, ↑g ∈ Tors v.1 → (P.c v g).e j = 0
  wt : ∀ (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) h, W v i = some h → g.1.1 ∈ v.1.place.I → P.δ v g i - epow O g.1 h = 0

theorem isCNL_quotient_of_all_le {𝔠 : Cond D.K} {I} (l : 𝔠.all O n S ≤ I) (ne : I ≠ ⊤) : IsCNL (𝒰 O D.K n ⧸ I) :=
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective (show sols O n S ≤ I from le_sup_left.trans l)); Ser.isCompleteNoetherianLocal_series_quotient ne

theorem mem_of_pts {𝔠 : Cond D.K} {r}
    (H : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] [Res O B] (f : 𝒰 O D.K n →ₐ[O] B), 𝔠.all O n S ≤ RingHom.ker f → f r = 0) : r ∈ 𝔠.all O n S := by
  by_cases ne : 𝔠.all O n S = ⊤
  · simp [ne]
  have := isCNL_quotient_of_all_le le_rfl ne
  exact eq_zero_iff_mem.1 (H _ (mkₐ O (𝔠.all O n S)) (le_ker_mk le_rfl))
theorem eqn_ker {𝔠 : Cond D.K} {f : 𝒰 O D.K n →ₐ[O] B} : 𝔠.ideal O (uS O D.K n).toLoc ≤ RingHom.ker f ↔ ∀ r, 𝔠.Eqn O (pt f).toLoc r → r = 0 := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal]; exact Ideal.span_eq_bot

section
variable [IsCNL B] [Res O B] {f : 𝒰 O D.K n →ₐ[O] B}

theorem good {𝔠 : Cond D.K} (l : 𝔠.all O n S ≤ RingHom.ker f) : Good O S 𝔠.wt (pt f) :=
  have e := eqn_ker.1 (le_sup_right.trans l)
  ⟨(sols_le_ker f).1 (le_sup_left.trans l), e _ .w, fun v g i k a => e _ (.tri v g i k a), fun v g i => e _ (.chr v g i), fun v g j a => e _ (.tors v g j a),
    fun v g i h a b => e _ (.wt v g i h a b)⟩
theorem Good.ker (h : Good O S W (pt f)) : (wc W).all O n S ≤ RingHom.ker f := sup_le ((sols_le_ker f).2 h.sol) (eqn_ker.2 fun r e => by
  induction e with
  | w => exact h.w
  | tri v g i k a => exact h.tri v g i k a
  | chr v g i => exact h.chr v g i
  | tors v g j a => exact h.tors v g j a
  | wt v g i x a b => exact h.wt v g i x a b
  | zero _ a | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => exact False.elim a
  | cut _ _ _ _ a => exact a.elim fun _ a => False.elim a.1)
theorem Good.sheet (h : Good O S W (pt f)) : Cond.all O n {} S ≤ RingHom.ker f := Good.ker (W := fun _ _ => none) { h with wt := by simp }

theorem Good.sub (G : Good O S W (pt f)) (z : BlockDiagonalParameter C (pt f).t) (h : Half C c k) : Good O S (fun v i => W v (c + i)) (pt (f.comp (subMap O D.K n c k))) := by
  rw [pt_sub _ h.le]
  exact ⟨isSol_sub G.sol (pt_mem f) h.le (z.ends h), G.w,
    fun v g i l o => G.tri v g (sh c i) (sh c l) (by simpa only [Out, Fin.lt_def, sh_val h.le, add_lt_add_iff_left] using o), fun v g i => G.chr v g (sh c i),
    fun v g j a => mul_eq_zero_of_left ((blockParameter_eq h.le ..).trans (G.tors v g _ a)) _, fun v g i x a => G.wt v g (sh c i) x (by rwa [sh_val h.le])⟩

theorem sums_isSum (l : sums O C b S ≤ RingHom.ker f) : IsSum C (pt f) := by
  rw [show f = f.comp (sumMap O D C) from AlgHom.ext fun r => (RingHom.sub_mem_ker_iff f).1 (l (Ideal.mem_sup_right (Ideal.subset_span ⟨r, rfl⟩))), pt_sumMap]
  exact isSum_sumSol _
theorem sums_good (l : sums O C b S ≤ RingHom.ker f) : Good O S (RankInduction₂.blk D b).wt (pt f) := good (le_sup_left.trans l)
theorem sums_part (l : sums O C b S ≤ RingHom.ker f) (h : Half C c k) : (part D b c).all O k S ≤ RingHom.ker (f.comp (subMap O D.K n c k)) :=
  ((sums_good l).sub (sums_isSum l).t h).ker

theorem IsSum.ker (d : IsSum C (pt f)) (K : ∀ c k, Half C c k → (part D b c).all O k S ≤ RingHom.ker (f.comp (subMap O D.K n c k)))
    (η : ∀ v : TamePrime D.K, v.1 ∉ S.primes → (pt f).η v = 0) : sums O C b S ≤ RingHom.ker f := by
  have H (c k) (h : Half C c k) : Good O S (part D b c).wt ((pt f).sub c k) := pt_sub f h.le ▸ good (K c k h)
  have e : f.comp (sumMap O D C) = f := pt_inj ((pt_sumMap f).trans d.eq)
  refine sup_le (Good.ker (W := (RankInduction₂.blk D b).wt) ⟨d.isSol (pt_mem f) (fun c k h => (H c k h).sol) η, (H _ _ (half₁ C)).w, fun v g i l o => ?_, fun v g i => ?_,
    fun v g j a => ?_, fun v g i x a => ?_⟩) (Ideal.span_le.2 (Set.range_subset_iff.2 fun r => (RingHom.sub_mem_ker_iff f).2 (AlgHom.congr_fun e r).symm))
  · obtain z | ⟨c, k, h, ⟨i, rfl⟩, l, rfl⟩ := cov C i l
    · exact (d.c v g).y i l z
    · exact (H c k h).tri v g i l (by simpa only [Out, Fin.lt_def, sh_val h.le, add_lt_add_iff_left] using o)
  · obtain ⟨c, k, h, i, rfl⟩ := cov₁ C i; exact (H c k h).chr v g i
  · obtain z | ⟨c, k, h, j, rfl⟩ := eq_edge_or_exists_half C j
    · exact (d.c v g).e j z
    · exact (e_eq (t := (pt f).t) h.le (isUnit_mn fun a => pt_mem f (.loc (.c v g a))) j).trans (mul_eq_zero_of_left ((H c k h).tors v g j a) _)
  · obtain ⟨c, k, h, i, rfl⟩ := cov₁ C i; rw [sh_val h.le] at a; exact (H c k h).wt v g i x a

theorem lift_sum [IsCNL U] [Res O U] (ε : B →ₐ[O] U) {x : 𝒰 O D.K n →ₐ[O] U} (kx : sums O C b S ≤ RingHom.ker x) {y₁ : 𝒰 O D.K C.k →ₐ[O] B} {y₂ : 𝒰 O D.K C.k' →ₐ[O] B}
    (k₁ : (part D b C.c).all O _ S ≤ RingHom.ker y₁) (k₂ : (part D b C.c').all O _ S ≤ RingHom.ker y₂)
    (e₁ : ε.comp y₁ = x.comp (subMap O D.K n C.c C.k)) (e₂ : ε.comp y₂ = x.comp (subMap O D.K n C.c' C.k'))
    (η : TamePrime D.K → Fin (n + 1) → B) (hη : ∀ v i, ε (η v i) = (pt x).η v i) (z : ∀ v : TamePrime D.K, v.1 ∉ S.primes → η v = 0)
    (r₁ : ∀ v i, err (pt y₁).dat v (η v) i = 0) (r₂ : ∀ v i, err (pt y₂).dat v (η v) i = 0) :
    ∃ y : 𝒰 O D.K n →ₐ[O] B, sums O C b S ≤ RingHom.ker y ∧ ε.comp y = x ∧ y.comp (subMap O D.K n C.c C.k) = y₁ ∧ y.comp (subMap O D.K n C.c' C.k') = y₂ ∧ (pt y).η = η := by
  obtain ⟨P, d, m, rfl, s₁, s₂⟩ := exists_sum C _ _ (pt_mem y₁) (pt_mem y₂) ((good k₁).w.trans (good k₂).w.symm) η
    (fun v i u => pt_mem x (.η v i) (show IsUnit ((pt x).η v i) from hη v i ▸ u.map ε)) r₁ r₂
  obtain ⟨y, rfl⟩ : ∃ y : 𝒰 O D.K n →ₐ[O] B, pt y = P := ⟨_, Sol.map_hom m⟩
  obtain rfl := pt_inj ((pt_sub y (cut_le C)).trans s₁)
  obtain rfl := pt_inj ((pt_sub y (cut_le' C)).trans s₂)
  have K := d.ker (b := b) (halves k₁ k₂) z
  refine ⟨y, K, pt_inj ((sums_isSum (ker_comp K ε)).ext (sums_isSum kx) (pt_mem _) (halves ?_ ?_) (funext₂ hη)), rfl, rfl, rfl⟩
  · rw [← pt_sub _ (cut_le C), ← pt_sub _ (cut_le C), AlgHom.comp_assoc, e₁]
  · rw [← pt_sub _ (cut_le' C), ← pt_sub _ (cut_le' C), AlgHom.comp_assoc, e₂]

theorem good_point_summand_of_le_ker (l : (zer D b {C.edge}).all O n S ≤ RingHom.ker f) (h : Half C c k) : Good O S (part D b c).wt (pt (f.comp (subMap O D.K n c k))) :=
  (good l).sub (fun j e => eqn_ker.1 (le_sup_right.trans l) _ (.zero j e)) h
end

theorem part_le (h : Half C c k) : (part D b c).all O k S ≤ summand ((zer D b {C.edge}).all O n S) c k :=
  fun _ m => Ideal.mem_comap.2 (mem_of_pts fun _ _ _ _ _ _ l => (good_point_summand_of_le_ker l h).ker m)
theorem other_le : Cond.all O C.k' {} S ≤ ((zer D b {C.edge}).all O n S).comap (C.other O D.K) :=
  fun r m => Ideal.mem_comap.2 (mem_of_pts fun _ _ _ _ _ _ l => (AlgHom.congr_fun (other_eq (good l).w) r).trans ((good_point_summand_of_le_ker l (half₂ C)).sheet m))
theorem sums_le : sums O C b S ≤ sum C ((zer D b {C.edge}).all O n S) := fun _ m => Ideal.mem_comap.2 (mem_of_pts fun _ _ _ _ _ f l =>
  IsSum.ker (f := f.comp (sumMap O D C)) (by rw [pt_sumMap]; exact isSum_sumSol _) (fun c k h => by rw [AlgHom.comp_assoc, sumMap_sub h]; exact (good_point_summand_of_le_ker l h).ker)
    (by rw [pt_sumMap]; exact (good l).sol.η_zero) m)

end ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
