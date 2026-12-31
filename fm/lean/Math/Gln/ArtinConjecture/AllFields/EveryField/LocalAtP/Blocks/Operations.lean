import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Blocks.Ribbon
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open Lo (pull)
variable {R R' B σ τ G H : Type} [CommRing R] [CommRing R'] [CommRing B] [Algebra O B] [Group G] [Group H] {s : Bool}

def sd (s : Bool) (c : G → Mat n R) (g : G) : Mat n R := if s then c g else (c g⁻¹)ᵀ
def sg (s : Bool) (g : G) : G := if s then g else g⁻¹
@[simp] theorem sd_true (c : G → Mat n R) : sd true c = c := rfl
@[simp] theorem sd_sd (c : G → Mat n R) : sd s (sd s c) = c := by funext g; cases s <;> simp [sd]
theorem sd_map (f : R → R') (c : G → Mat n R) (g) : (sd s c g).map f = sd s (fun g => (c g).map f) g := by cases s <;> rfl
@[simp] theorem sd_one : sd s (fun _ : G => (1 : Mat n R)) = fun _ => 1 := by funext g; cases s <;> simp [sd]
theorem out_iff {i k : Fin (n + 1)} : Out s i k ↔ if s then k < i else i < k := by cases s <;> simp [Out]
theorem out_ne {i k : Fin (n + 1)} (h : Out s i k) : i ≠ k := by rintro rfl; simp [out_iff] at h

section
variable (Λ : Type) [CommRing Λ] [Algebra Λ R] [TopologicalSpace G] [TopologicalSpace H]
structure IsBlockRepresentation (c : G → Mat n R) : Prop where
  mul : ∀ g h, c (g * h) = c g * c h
  cont : ∀ i k, IsCont Λ fun g => c g i k
variable {Λ} {c : G → Mat n R}
theorem cont_comp {u : G → R} (h : IsCont Λ u) {φ : H → G} (c : Continuous φ) : IsCont Λ fun g => u (φ g) :=
  let ⟨N, a, b, e⟩ := h; ⟨N, a, fun _ => b _, fun n t => (c.tendsto t).eventually (e n _)⟩
theorem cont_const (a : R) : IsCont Λ fun _ : G => a := ⟨_, Submodule.fg_span_singleton a, fun _ => Submodule.subset_span rfl, by simp⟩
theorem IsBlockRepresentation.comp (h : IsBlockRepresentation Λ c) (φ : H →* G) (k : Continuous φ) : IsBlockRepresentation Λ fun g => c (φ g) := ⟨by simp [h.mul], fun i j => cont_comp (h.cont i j) k⟩
theorem IsBlockRepresentation.sd [ContinuousInv G] (h : IsBlockRepresentation Λ c) : ∀ s, IsBlockRepresentation Λ (sd s c)
  | true => h
  | false => ⟨by simp [LocalBlocks₂.sd, h.mul], fun i j => cont_comp (h.cont j i) continuous_inv⟩
end

theorem one_tors {v : D.K.Prime} : (1 : Dec v).1 ∈ Tors v := by
  have : cl v.D Set.univ 1 = 1 := by rw [cl, dif_pos (one_mem _)]; exact map_one _
  simp [Tors, this]

abbrev bs (v : DistinguishedWildPrimes D) : DistinguishedWildPrimes D := ⟨base D v, (Lo.base_mem_VV_iff _).2 v.2⟩
def decompositionGroupPullbackEquiv (v : WildPrime D.K) : Dec v.1 ≃* Dec (base D v).1 :=
  .ofBijective (pull v) ⟨fun a b e => Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg (·.1.1) e)))), Lo.pull_onto⟩
@[simp] theorem pull_symm (v : WildPrime D.K) (g) : pull v ((decompositionGroupPullbackEquiv v).symm g) = g := (decompositionGroupPullbackEquiv v).apply_symm_apply g
@[simp] theorem symm_pull (v : WildPrime D.K) (g) : (decompositionGroupPullbackEquiv v).symm (pull v g) = g := (decompositionGroupPullbackEquiv v).symm_apply_apply g

def triv : Blk D R := ⟨0, fun _ _ _ => 1, fun _ _ => 1⟩
def dg (P : Blk D R) : Blk D R := ⟨0, P.δ, fun v g => .diagonal (P.δ v g)⟩
def pr (P : Blk D R) : Blk D R :=
  ⟨P.w, fun v g => P.δ (bs v) (pull v.1 (sg (up v.1.1) g)), fun v => sd (up v.1.1) fun g => P.c (bs v) (pull v.1 g)⟩
def mv (u : DistinguishedWildPrimes D) (P : Blk D R) : Blk D R := { P with c := Function.update P.c (bs u) fun g => sd (up u.1.1) (P.c u) ((decompositionGroupPullbackEquiv u.1).symm g) }
def nm (d : Fin (n + 1) → R) (c : Mat n R) : Mat n R := .of fun i k => if i = k then d i else c i k
def toB (Q : Loc D.K (2 * D.b) R) : Blk D R := ⟨0, fun v => Q.δ v, fun v g => nm (Q.δ v g) (Q.c v g).y⟩
def yL (c : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Mat (2 * D.b) R) : Lo.TriangularComponentFamily D (2 * D.b) R := fun v g => if h : v ∈ DistinguishedWildPrimes D then c ⟨v, h⟩ g else 1
def toL (P : Blk D R) : Loc D.K (2 * D.b) R := Lo.flag 0 (yL fun v g => nm (P.δ v g) (P.c v g))

structure IsTri (P : Blk D R) : Prop where
  w : P.w = 0
  tri : ∀ (v : DistinguishedWildPrimes D) g i k, Out (up v.1.1) i k → P.c v g i k = 0
  diag : ∀ v g i, P.c v g i i = P.δ v g i

theorem normalise_eq_of_diag_eq {d} {c : Mat n R} (h : ∀ i, c i i = d i) : nm d c = c := by ext i k; simp +contextual [nm, h]

section
variable {P : Blk D R} (f : R →+* R') {u : DistinguishedWildPrimes D}
theorem diagonalBlock_map₂ : (dg P).map f = dg (P.map f) := Blk.ext (map_zero f) rfl (funext₂ fun _ _ => Matrix.diagonal_map (map_zero f))
theorem parallelBlock_map : (pr P).map f = pr (P.map f) := Blk.ext rfl rfl (funext₂ fun v g => by simp only [pr, Blk.map, sd_map])
theorem mv_map : (mv u P).map f = mv u (P.map f) := Blk.ext rfl rfl (funext₂ fun v g => by
  obtain rfl | h := eq_or_ne v (bs u)
  · simp only [mv, Blk.map, Function.update_self, sd_map]
  · simp only [mv, Blk.map, Function.update_of_ne h])
theorem toB_map {Q : Loc D.K (2 * D.b) R} : (toB Q).map f = toB (Q.map f) := Blk.ext (map_zero f) rfl (by ext; exact apply_ite f ..)
theorem toLocal_map : (toL P).map f = toL (P.map f) := by
  have k (v g i j) : f (yL (fun v g => nm (P.δ v g) (P.c v g)) v g i j) = yL (fun v g => nm ((P.map f).δ v g) ((P.map f).c v g)) v g i j := by
    unfold yL; split_ifs <;> simp [nm, apply_ite f, Matrix.one_apply]
  ext
  exacts [map_zero f, k .., map_zero f, k .., map_zero f]

theorem parallelBlock_diagonalBlock : pr (dg P) = dg (pr P) := Blk.ext rfl rfl (funext₂ fun v g => by simp only [pr, dg, sd, sg]; split_ifs <;> simp)
theorem map_action_compat : (pr (mv u P)).c u = P.c u := by simp [pr, mv]
theorem mv_par (h : pr P = P) : mv u P = P := Blk.ext rfl rfl (Function.update_eq_self_iff.2 (by
  rw [← congrArg (·.c u) h]; simp [pr]))

theorem at_base {α : Type} (F : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → α) (g) : F (bs (bs u)) (pull (base D u) g) = F (bs u) g := by
  have := Lo.par_base (n := 0) (y := fun v g => .of fun _ _ => if h : v ∈ DistinguishedWildPrimes D then some (F ⟨v, h⟩ g) else none) (Lo.base_base u.1) g
  simpa [Lo.par, Lo.up_base, Lo.base_mem_VV_iff] using congrFun₂ this 0 0

theorem pr_apply_bs : (pr P).δ (bs u) = P.δ (bs u) ∧ (pr P).c (bs u) = P.c (bs u) := by
  simp only [pr, Lo.up_base, sd_true, sg, if_true, at_base P.δ, at_base P.c, and_self]
theorem parallelBlock_congr {Q : Blk D R} (w : P.w = Q.w) (h : ∀ u, P.δ (bs u) = Q.δ (bs u) ∧ P.c (bs u) = Q.c (bs u)) : pr P = pr Q := by simp only [pr, w, h]
theorem parallelBlock_idem : pr (pr P) = pr P := parallelBlock_congr rfl fun _ => pr_apply_bs

theorem isTriangular_diagonalBlock : IsTri (dg P) := ⟨rfl, fun _ _ _ _ o => Matrix.diagonal_apply_ne _ (out_ne o), fun _ _ _ => Matrix.diagonal_apply_eq ..⟩
theorem IsTri.pr (h : IsTri P) : IsTri (pr P) := by
  refine ⟨h.w, fun v g i k => ?_, fun v g i => ?_⟩ <;> simp only [LocalBlocks₂.pr] <;> cases up v.1.1
  iterate 2 exact fun o => h.tri (bs v) _ _ _ (by simpa [out_iff, Lo.up_base] using o)
  all_goals exact h.diag ..

theorem IsTri.toLocal_eq_flag (h : IsTri P) : toL P = Lo.flag 0 (yL P.c) := by simp only [toL, normalise_eq_of_diag_eq (h.diag _ _)]
theorem IsTri.toBlock_toLocal₂ (h : IsTri P) : toB (toL P) = P := by
  rw [h.toLocal_eq_flag]; ext <;> simp +contextual [toB, Lo.flag, yL, nm, h.w, h.diag]

theorem small_iff [IsLocalRing R] : (∀ a, P.co a ∈ maximalIdeal R) ↔ P.map (residue R) = triv := by
  simp only [← residue_eq_zero_iff]
  refine ⟨fun h => Blk.ext (h .w) ?_ ?_, fun h => ?_⟩
  · ext v g i; exact sub_eq_zero.1 (h (.δ v g i))
  · ext v g i k; simpa [Blk.co, triv, sub_eq_zero, Matrix.one_apply] using h (.c v g i k)
  · rintro (_ | ⟨v, g, i⟩ | ⟨v, g, i, k⟩)
    · exact congrArg Blk.w h
    · simpa [Blk.co, triv, sub_eq_zero] using congrArg (·.δ v g i) h
    · simpa [Blk.co, triv, sub_eq_zero, Matrix.one_apply] using congrArg (·.c v g i k) h
end

section
variable {P : Blk D B} (h : IsBlk O P)
include h
theorem rp (v) : IsBlockRepresentation B (P.c v) := ⟨h.mul v, h.cont v⟩
theorem isBlk_with {w c} (k : ∀ v : DistinguishedWildPrimes D, IsBlockRepresentation B (G := Dec v.1.1) ((c : ∀ v : DistinguishedWildPrimes D, Dec v.1.1 → Mat (2 * D.b) B) v)) : IsBlk O ⟨w, P.δ, c⟩ :=
  ⟨h.chr, h.wt, fun v => (k v).mul, fun v => (k v).cont⟩

theorem isBlock_diagonalBlock : IsBlk O (dg P) := isBlk_with h fun v => ⟨by simp [(h.chr v _).mul], fun i k => by
  by_cases e : i = k <;> simp only [Matrix.diagonal_apply, e, if_true, if_false]
  exacts [(h.chr v k).cont, cont_const _]⟩

theorem isBlk_mv (u) : IsBlk O (mv u P) := isBlk_with h fun v => by
  obtain rfl | ne := eq_or_ne v (bs u)
  · rw [Function.update_self]
    refine ((rp h u).sd _).comp (decompositionGroupPullbackEquiv u.1).symm.toMonoidHom (continuous_induced_rng.2 (continuous_induced_rng.2 ?_))
    exact Continuous.congr (f := fun g => carry D u * g.1.1 * (carry D u)⁻¹) (by fun_prop) fun g =>
      mul_inv_eq_of_eq_mul (Lo.pull_iff.1 (pull_symm _ g)).symm
  · rw [Function.update_of_ne ne]; exact rp h v

theorem isBlock_parallelBlock : IsBlk O (pr P) := by
  have k (v : DistinguishedWildPrimes D) := ((rp h (bs v)).comp _ Lo.pull_cont).sd (up v.1.1)
  refine ⟨fun v i => ?_, fun v g i m e I => ?_, fun v => (k v).mul, fun v => (k v).cont⟩ <;> simp only [pr]
  · have c := h.chr (bs v) i
    cases up v.1.1
    · exact ⟨fun a b => by simp only [sg, Bool.false_eq_true, if_false, mul_inv_rev, map_mul]; exact (c.mul _ _).trans (mul_comm _ _), cont_comp c.cont (Lo.pull_cont.comp continuous_inv), fun g t => c.tors _ (Lo.pull_tors (Lo.inv_tors t))⟩
    · exact ⟨by simp [sg, c.mul], cont_comp c.cont Lo.pull_cont, fun g t => c.tors _ (Lo.pull_tors t)⟩
  · rw [(Lo.par_blk (n := 0)).wt] at e
    obtain ⟨m, e', rfl⟩ := Option.map_eq_some_iff.1 e
    rw [h.wt (bs v) _ i m e' (Lo.pull_I (g := sg (up v.1.1) g) (by cases up v.1.1; exacts [inv_mem I, I])), epow, Lo.pull_ε]
    cases up v.1.1 <;> simp [sg, epow]

theorem flag_of_isTriangular (t : IsTri P) {z c} (d : ∀ v g (i k : Fin D.N), Across c i k → P.c v g i k = 0) :
    Lo.Flag { RankInduction₂.blk D 0 with zero := z, cut := fun _ => c } O B (0 : Fin (2 * D.b) → B) (yL P.c) := by
  refine ⟨fun _ _ => rfl, nofun, fun v => ?_⟩
  unfold yL
  by_cases m : v ∈ DistinguishedWildPrimes D <;> simp only [m, dite_true, dite_false]
  · have one : P.c ⟨v, m⟩ 1 = 1 := by
      have d : (P.c ⟨v, m⟩ 1).det = ∏ i, P.c ⟨v, m⟩ 1 i i := by
        cases e : up v.1
        exacts [Matrix.det_of_lowerTriangular _ fun i k o => t.tri _ _ _ _ (by simpa [out_iff, e] using o),
          Matrix.det_of_upperTriangular fun i k o => t.tri _ _ _ _ (by simpa [out_iff, e] using o)]
      simp only [t.diag, fun i => (h.chr ⟨v, m⟩ i).tors 1 one_tors, Finset.prod_const_one] at d
      exact ((Matrix.isUnit_iff_isUnit_det _).2 (d ▸ isUnit_one)).mul_eq_left.1 (by rw [← h.mul, one_mul])
    exact ⟨fun g => t.tri ⟨v, m⟩ g, one, h.mul ⟨v, m⟩, h.cont ⟨v, m⟩, fun g i k => (t.diag ..).trans ((h.chr ⟨v, m⟩ i).tors g k),
      fun g i a e I => (t.diag ..).trans (h.wt ⟨v, m⟩ g i a e I), d ⟨v, m⟩, nofun, nofun⟩
  · exact ⟨fun g i k o => Matrix.one_apply_ne (out_ne o), rfl, by simp, fun _ _ => cont_const _, by simp, by simp [RankInduction₂.blk, m],
      fun _ i k ⟨j, _, a⟩ => Matrix.one_apply_ne (by omega), nofun, nofun⟩
end

theorem of_flag {𝔠 : Cond D.K} {Q : Loc D.K (2 * D.b) B} (h : Lo.Flag 𝔠 O B Q.t (Lo.ys Q)) (wt : 𝔠.wt = (RankInduction₂.blk D 0).wt)
    (d : ∀ v g i, (Q.c v g).y i i = Q.δ v g i) : IsBlk O (toB Q) ∧ IsTri (toB Q) := by
  rw [show toB Q = ⟨0, fun v g i => Lo.ys Q v g i i, fun v => Lo.ys Q v⟩ from Blk.ext rfl (funext₃ fun _ _ _ => (d ..).symm) (funext₂ fun _ _ => normalise_eq_of_diag_eq (d _ _))]
  exact ⟨⟨fun v i => ⟨fun a b => (h.loc v).diag a b i, (h.loc v).cont i i, fun g => (h.loc v).tors g i⟩, fun v => wt ▸ (h.loc v).wt,
    fun v => (h.loc v).mul, fun v => (h.loc v).cont⟩, rfl, fun v g => (h.loc v).tri g, fun _ _ _ => rfl⟩

abbrev bk (f : 𝔹 O D →ₐ[O] B) : Blk D B := (uB O D).map f

theorem bk_co_eq_apply_X (f : 𝔹 O D →ₐ[O] B) (a) : (bk f).co a = f (Ser.X O a) := by
  cases a <;> simp [Blk.co, uB, Blk.of, Matrix.one_apply]

theorem uB_map_residue : (uB O D).map (residue _) = triv := small_iff.1 fun a => by
  have := Ser.X_mem (O := O) a
  rwa [← show (uB O D).co a = Ser.X O a from bk_co_eq_apply_X (.id O _) a] at this

theorem bk_comp_hom_eq_map {P : Blk D (Ser O σ)} (h : P.map (residue _) = triv) (f : _ →ₐ[O] B) : bk (f.comp (P.hom O)) = P.map f.toRingHom :=
  congrArg (Blk.map f) (Blk.map_hom (O := O) (small_iff.2 h))

section
variable (O D)
@[irreducible] def dgH : 𝔹 O D →ₐ[O] 𝔹 O D := (dg (uB O D)).hom O
@[irreducible] def prH : 𝔹 O D →ₐ[O] 𝔹 O D := (pr (uB O D)).hom O
@[irreducible] def mvH (u : DistinguishedWildPrimes D) : 𝔹 O D →ₐ[O] 𝔹 O D := (mv u (uB O D)).hom O
@[irreducible] def toBlockAlgHom : 𝔹 O D →ₐ[O] 𝕃 O D.K (2 * D.b) := (toB (uL O D.K _)).hom O
@[irreducible] def toLocalAlgHom : 𝕃 O D.K (2 * D.b) →ₐ[O] 𝔹 O D := (toL (uB O D)).hom O
end

section
variable (f : 𝔹 O D →ₐ[O] B)
theorem bk_comp_dgH : bk (f.comp (dgH O D)) = dg (bk f) := by rw [dgH, bk_comp_hom_eq_map (by rw [diagonalBlock_map₂, uB_map_residue]; rfl), diagonalBlock_map₂]; rfl
theorem bk_comp_prH : bk (f.comp (prH O D)) = pr (bk f) := by rw [prH, bk_comp_hom_eq_map (by rw [parallelBlock_map, uB_map_residue]; simp [pr, triv]), parallelBlock_map]; rfl
theorem bk_comp_mvH (u) : bk (f.comp (mvH O D u)) = mv u (bk f) := by rw [mvH, bk_comp_hom_eq_map (by rw [mv_map, uB_map_residue]; simp [mv, triv]), mv_map]; rfl

theorem bk_comp_toBlockAlgHom (f : _ →ₐ[O] B) : bk (f.comp (toBlockAlgHom O D)) = toB ((uL O D.K _).map f) := by
  rw [toBlockAlgHom, bk_comp_hom_eq_map, toB_map]; · rfl
  have z (a : LCo D.K (2 * D.b)) := (residue_eq_zero_iff _).2 (Ser.X_mem (O := O) a)
  ext <;> simp +contextual [toB, triv, nm, uL, Loc.of, Par.of, ElementCoordinate.of, z, apply_ite (residue _), Matrix.one_apply]

theorem map_comp_toLocalAlgHom_eq_toLocal : (uL O D.K _).map (f.comp (toLocalAlgHom O D)) = toL (bk f) := by
  rw [toLocalAlgHom, Lo.map_comp, Loc.map_hom]; · exact toLocal_map f.toRingHom
  intro a
  rw [← residue_eq_zero_iff, ← Rep.loc_co_map, toLocal_map, uB_map_residue, show toL triv = Lo.flag 0 (yL triv.c) from (isTriangular_diagonalBlock (P := triv)).toLocal_eq_flag]
  obtain (_ | _) | _ | ⟨_, _, _ | _⟩ := a <;> simp [Loc.co, Par.co, ElementCoordinate.val, Lo.flag, yL, triv]

theorem parallelBlockIdeal_le_ker_iff : parallelBlockIdeal O D ≤ RingHom.ker f ↔ pr (bk f) = bk f := by
  have a (v : DistinguishedWildPrimes D) (g i) : f ((uB O D).δ v g i - (uB O D).δ (bs v) (if up v.1.1 then pull v.1 g else (pull v.1 g)⁻¹) i) = 0 ↔
      (bk f).δ v g i = (pr (bk f)).δ v g i := by simp [sub_eq_zero, pr, sg, apply_ite (pull v.1)]
  have b (v : DistinguishedWildPrimes D) (g i k) : f ((uB O D).c v g i k - if up v.1.1 then (uB O D).c (bs v) (pull v.1 g) i k else (uB O D).c (bs v) (pull v.1 g)⁻¹ k i) = 0 ↔
      (bk f).c v g i k = (pr (bk f)).c v g i k := by simp only [pr]; cases up v.1.1 <;> simp [sub_eq_zero, sd]
  refine Ideal.span_le.trans ⟨fun h => (Blk.ext rfl ?_ ?_ : bk f = pr (bk f)).symm, ?_⟩
  · ext v g i; exact (a v g i).1 (h ⟨v, bs v, g, _, rfl, Lo.pull_iff.1 rfl, i, i, .inl rfl⟩)
  · ext v g i k; exact (b v g i k).1 (h ⟨v, bs v, g, _, rfl, Lo.pull_iff.1 rfl, i, k, .inr rfl⟩)
  · rintro e r ⟨v, u, g, h, eu, eh, i, k, hr⟩
    obtain rfl : u = bs v := Subtype.ext eu
    obtain rfl := Lo.pull_iff.2 eh
    obtain rfl | rfl := hr
    exacts [(a v g i).2 (by rw [e]), (b v g i k).2 (by rw [e])]

theorem triangularBlockIdeal_le_ker_iff : ordinaryBlockIdeal O D ≤ RingHom.ker f ↔ blks O D ≤ RingHom.ker f ∧ IsTri (bk f) := by
  refine sup_le_iff.trans (and_congr_right' (Ideal.span_le.trans ⟨fun h => ⟨h (.inl rfl), fun v g i k o => h (.inr ⟨v, g, i, k, .inl ⟨o, rfl⟩⟩),
    fun v g i => (RingHom.sub_mem_ker_iff f).1 (h (.inr ⟨v, g, i, i, .inr rfl⟩))⟩, ?_⟩))
  rintro h r (rfl | ⟨v, g, i, k, ⟨o, rfl⟩ | rfl⟩)
  exacts [h.w, h.tri v g i k o, (RingHom.sub_mem_ker_iff f).2 (h.diag v g i)]
end

open scoped ArtinAllFields.EF.LocalAtP.Lo
theorem algHom_ext_of_block_eq [IsLocalRing B] [AnalyticLocalRing O B] {f g : 𝔹 O D →ₐ[O] B} [IsLocalHom f] (h : bk f = bk g) : f = g :=
  Ser.hom_ext _ _ fun i => by rw [← bk_co_eq_apply_X, h, bk_co_eq_apply_X]

theorem noeth {I : Ideal (𝔹 O D)} (l : blks O D ≤ I) : IsNoetherianRing (_ ⧸ I) :=
  isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective l)

theorem le_comap [IsCNL O] {I : Ideal (Ser O σ)} {J : Ideal (Ser O τ)} {g : Ser O τ →ₐ[O] Ser O σ} (n : IsNoetherianRing (_ ⧸ I))
    (h : ∀ {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f], I ≤ RingHom.ker f → J ≤ RingHom.ker (f.comp g)) :
    J ≤ I.comap g := fun _ m => Ideal.mem_comap.2 (Lo.mem_of_forall_isLocalHom_eq_zero n fun _ _ _ _ f _ l => h f l m)

theorem sub_mem_of {I : Ideal (𝔹 O D)} (l : blks O D ≤ I) (g : 𝔹 O D →ₐ[O] 𝔹 O D)
    (h : ∀ {B : Type} [CommRing B] [Algebra O B] (f : 𝔹 O D →ₐ[O] B), I ≤ RingHom.ker f → bk (f.comp g) = bk f) (r) : r - g r ∈ I :=
  Lo.mem_of_forall_isLocalHom_eq_zero (noeth l) fun B _ _ _ f _ l => by
    have : IsLocalHom (algebraMap O B) := ⟨fun a u => by simpa using (IsUnit.of_map f (algebraMap O _ a) (by rwa [f.commutes])).map (Ser.const O)⟩
    rw [map_sub, ← AlgHom.comp_apply, algHom_ext_of_block_eq (h f l), sub_self]

theorem triangularBlockIdeal_le_comap_diagonalHom : ordinaryBlockIdeal O D ≤ (blks O D).comap (dgH O D) := le_comap (noeth le_rfl) fun f _ l => by
  rw [triangularBlockIdeal_le_ker_iff, blks_le_ker_iff_isBlk, ← bk, bk_comp_dgH]; exact ⟨isBlock_diagonalBlock ((blks_le_ker_iff_isBlk f).1 l), isTriangular_diagonalBlock⟩

theorem parallelBlockIdeal_le_comap_diagonalHom : parallelBlockIdeal O D ≤ (blks O D ⊔ parallelBlockIdeal O D).comap (dgH O D) := le_comap (noeth le_sup_left) fun f _ l => by
  rw [parallelBlockIdeal_le_ker_iff, bk_comp_dgH, parallelBlock_diagonalBlock, (parallelBlockIdeal_le_ker_iff f).1 (le_sup_right.trans l)]

theorem blks_sup_parB_le_comap_prH : blks O D ⊔ parallelBlockIdeal O D ≤ (blks O D).comap (prH O D) := le_comap (noeth le_rfl) fun f _ l => by
  rw [sup_le_iff, parallelBlockIdeal_le_ker_iff, blks_le_ker_iff_isBlk, ← bk, bk_comp_prH]; exact ⟨isBlock_parallelBlock ((blks_le_ker_iff_isBlk f).1 l), parallelBlock_idem⟩

theorem triB_sup_parB_le_comap_prH : ordinaryBlockIdeal O D ⊔ parallelBlockIdeal O D ≤ (ordinaryBlockIdeal O D).comap (prH O D) := le_comap (noeth le_sup_left) fun f _ l => by
  rw [triangularBlockIdeal_le_ker_iff, blks_le_ker_iff_isBlk] at l
  rw [sup_le_iff, parallelBlockIdeal_le_ker_iff, triangularBlockIdeal_le_ker_iff, blks_le_ker_iff_isBlk, ← bk, bk_comp_prH]; exact ⟨⟨isBlock_parallelBlock l.1, l.2.pr⟩, parallelBlock_idem⟩

theorem blks_le_comap_mvH (u) : blks O D ≤ (blks O D).comap (mvH O D u) := le_comap (noeth le_rfl) fun f _ l => by
  rw [blks_le_ker_iff_isBlk, ← bk, bk_comp_mvH]; exact isBlk_mv ((blks_le_ker_iff_isBlk f).1 l) u

theorem sub_parallelHom_mem (r) : r - prH O D r ∈ blks O D ⊔ parallelBlockIdeal O D :=
  sub_mem_of le_sup_left _ (fun f l => by rw [bk_comp_prH, (parallelBlockIdeal_le_ker_iff f).1 (le_sup_right.trans l)]) r

theorem sub_mv (u r) : r - mvH O D u r ∈ blks O D ⊔ parallelBlockIdeal O D :=
  sub_mem_of le_sup_left _ (fun f l => by rw [bk_comp_mvH, mv_par ((parallelBlockIdeal_le_ker_iff f).1 (le_sup_right.trans l))]) r

theorem diagonalHom_idem (r) : dgH O D (dgH O D r) = dgH O D r :=
  DFunLike.congr_fun (algHom_ext_of_block_eq (f := ((AlgHom.id O _).comp (dgH O D)).comp (dgH O D)) (g := (AlgHom.id O _).comp (dgH O D)) (by simp only [bk_comp_dgH]; rfl)) r

theorem parallelHom_diagonalHom_comm (r) : prH O D (dgH O D r) = dgH O D (prH O D r) :=
  DFunLike.congr_fun (algHom_ext_of_block_eq (f := ((AlgHom.id O _).comp (prH O D)).comp (dgH O D)) (g := ((AlgHom.id O _).comp (dgH O D)).comp (prH O D))
    (by simp only [bk_comp_dgH, bk_comp_prH, parallelBlock_diagonalBlock])) r

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
