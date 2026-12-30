import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Lattices.StepLattice

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  Finset GlobalLattices MetricLattice

noncomputable section

variable {ι κ ρ R : Type} [Fintype ι] [Fintype κ] [Fintype ρ] [CommRing R]

namespace PlaceModule

variable {P : PlaceModule R}

theorem residueLength_fromCols_zero {T : Type} (V : T → P.genericFibre.Sub Unit) (a : κ → T)
    (a' : ι → T) (v : Matrix ρ κ R) (n d) :
    residueLength (.box (V <| Sum.elim a a' ·)) (v.fromCols 0) n d =
      residueLength (.box (V <| a ·)) v n d := by
  have box {μ} [Fintype μ] (b : μ → T) : (Sub.box (V <| b ·)).1 n = .box fun i => (V (b i)).1 n :=
    (isLax_ray n).map_box _
  have image (D) : ((Sub.box (V <| Sum.elim a a' ·)).1 n).mapSup (v.fromCols 0) D =
      ((Sub.box (V <| a ·)).1 n).mapSup v D := eq_of_forall_ge_iff fun _ => by
    simp [box, Sub.mapSup_le_iff, Sub.mem_box_hom, ← Pi.zero_def]
  rw [residueLength, image, residueLength]

theorem residueLength_fromRows_sub_mem_Icc {A Z : P.genericFibre.Sub κ} {v : Matrix ρ κ R}
    (solves : Z ≤ A.infKer v) {d φ} (le : ∀ j, d j ≤ φ) (p : Matrix ι κ R) (n : ℕ) :
    residueLength A (v.fromRows p) (n + φ) (Sum.elim (n + d ·) fun _ => n) - residueLength A v φ d ∈
      Set.Icc (residueLength A (v.fromRows p) n) (n * (dim A - dim Z) + residueLength Z p n) := by
  let D {ρ} [Fintype ρ] (d : ρ → ℕ) := Sub.box fun j => P.ball (d j) Unit
  let S {ρ} [Fintype ρ] (A : P.genericFibre.Sub κ) (v : Matrix ρ κ R) (m d) :=
    (A.1 m).infComap v (D d)
  have length {ρ} [Fintype ρ] (A) (v : Matrix ρ κ R) (m : ℕ) (d) :
      residueLength A v m d = m * (dim A - Fintype.card κ) - val (S A v m d) := by
    have degree : val (A.1 m) = m * (dim A - Fintype.card κ) := val_ray A m
    rw [← degree, residueLength, sub_eq_sub_iff_add_eq_add, val_mapSup_add_val_infComap]
  let Y := S A (v.fromRows p) (n + φ) (Sum.elim (n + d ·) fun _ => n)
  let B (ι : Type) [Fintype ι] := P.ball n ι
  let X := S A v (n + φ) (n + d ·)
  have Y_eq : Y = X.infComap p (B ι) := by
    simp [X, Y, S, D, B, Sub.ext_iff, ball_eq_box (ι := ι), onTuples_fromRows, and_assoc]
  have depths : twist (-n) (D (n + d ·)) = D d :=
    ((P.twistHom _).app_box _).trans (by simp [D, ← twist.eq_1, twist_ball])
  have divided := calc P.ball 0 κ ⊓ twist (-n) Y
    _ = P.ball 0 κ ⊓ (twist (-n) X).infComap p (P.ball 0 ι) := by
        rw [Y_eq, twist_infComap, twist_ball, neg_add_cancel]
    _ = P.ball 0 κ ⊓ twist (-n) X := by
        simp +contextual [Sub.ext_iff, Sub.mem_hom.1 (mem_ball_hom_ball p 0)]
    _ = (P.ball 0 κ ⊓ twist (-n) (A.1 (n + φ))).infComap v (D d) := by
        simp [X, S, twist_infComap, depths, Sub.ext_iff, and_assoc]
    _ = S A v φ d := by rw [A.2.ball_inf_twist]
  have split : val Y - val (S A v φ d) = val (Y ⊔ B κ) := by
    rw [← divided, val_ball_inf_twist, sub_sub_cancel]
  have deeper {ρ} [Fintype ρ] {d d' : ρ → ℕ} (le : ∀ j, d j ≤ d' j) : D d' ≤ D d :=
    Sub.box_mono fun j => ball_antitone (mod_cast le j)
  have inside := calc Z.1 (n + φ)
    _ ≤ (A.1 (n + φ)).infComap v (P.ball (n + φ : ℕ) ρ) :=
        (ray_le_iff.1 solves _).trans ((isLax_ray _).le_infComap ..)
    _ ≤ X := Sub.infComap_mono le_rfl ((ball_eq_box _).trans_le (deeper (by simpa)))
  have lower := calc S Z p n fun _ => n
    _ = (Z.1 (n + φ) ⊔ B κ).infComap p (B ι) := by
        simp only [S, D, B, Z.2.sup_ball le_self_add, ← ball_eq_box]
    _ = (Z.1 (n + φ)).infComap p (B ι) ⊔ B κ := by
        classical
        simpa only [Matrix.mul_one, Sub.mapSup_one] using
          Sub.mapSup_infComap (mem_ball_hom_ball p n) 1 (Z.1 (n + φ))
    _ ≤ Y ⊔ B κ := by grw [inside, Y_eq]
  have upper : Y ⊔ B κ ≤ S A (v.fromRows p) n fun _ => n := by
    have points : A.1 (n + φ) ≤ A.1 n := le_sup_left.trans_eq (A.2.sup_ball le_self_add)
    exact sup_le (Sub.infComap_mono points (deeper (by simp)))
      (ball_le_infComap _ (A.2.mem_Icc n).1 (ball_eq_box _).le)
  have new : residueLength A (v.fromRows p) (n + φ) (Sum.elim (n + d ·) fun _ => n) -
      residueLength A v φ d = n * (dim A - Fintype.card κ) - val (Y ⊔ B κ) := by
    rw [length, length, ← split, Nat.cast_add]
    ring
  rw [new, length, length]
  exact ⟨by linarith [val_mono upper], by linarith [val_mono lower]⟩

end PlaceModule

namespace Gaussian.IsLocalDegreeFamily

variable {K : Type} [Field K] [NumberField K] {J : LabelledMatrixFun K (PartitionProfile × ℝ)} {Δ}
  (h : IsLocalDegreeFamily J Δ)

theorem defect_add_truncatedIndex_le (𝔭) (v : Matrix ρ κ (𝓞 K)) (a) {φ d} (le : ∀ j, d j ≤ φ)
    (p : Matrix ι κ (𝓞 K)) {n} (ne : n ≠ 0) :
    letI Z := (Sub.box (h.model.step <| a ·)).infKer (v.mapAlgebraMap K)
    h.defect 𝔭 v a φ d + (h.localLattices 𝔭).truncatedIndex p Z n ≤
      h.defect 𝔭 (v.fromRows p) a (n + φ) (Sum.elim (n + d ·) fun _ => n) := by
  set U := Sub.box (h.model.step <| a ·)
  set Z := U.infKer (v.mapAlgebraMap K)
  set L := h.localLattices 𝔭
  set d' := Sum.elim (n + d ·) fun _ : ι => n
  let w := v.fromRows p
  let V := Sub.box (h.step <| a ·)
  have over_K : n * dim (U.map (w.mapAlgebraMap K)) ≤
      residueLength V (w.mapAlgebraMap K) (n + φ) d' - residueLength V (v.mapAlgebraMap K) φ d := by
    simpa only [w, V, fromRows_map, h.residueLength_eq_mul _ _ ne, ← h.dim_span_step] using!
      (residueLength_fromRows_sub_mem_Icc (A := V) bot_le le (p.mapAlgebraMap K) n).1
  have solves : L.app Z ≤ (L.app U).infKer (v.mapAlgebraMap _) := by
    simpa only [Reduction.app_bot] using! L.isLax.le_infComap U v ⊥
  have at_prime : residueLength (L.app U) (w.mapAlgebraMap _) (n + φ) d' -
      residueLength (L.app U) (v.mapAlgebraMap _) φ d ≤
        n * (dim U - dim Z) + residueLength (L.app Z) (p.mapAlgebraMap _) n := by
    simpa only [w, fromRows_map, L.dim_app] using
      (residueLength_fromRows_sub_mem_Icc solves le (p.mapAlgebraMap _) n).2
  have index : L.truncatedIndex p Z n =
      n * dim (Z.map (p.mapAlgebraMap K)) - residueLength (L.app Z) (p.mapAlgebraMap _) n := by
    simp only [IntegralStructure.truncatedIndex, residueLength, L.val_lattice, ← ball_eq_box,
      val_ball]
    linarith!
  have rank : dim (U.map (w.mapAlgebraMap K)) =
      dim U - dim Z + dim (Z.map (p.mapAlgebraMap K)) := by
    simp [w, Z, fromRows_map, dim_map_infKer, ← dim_map_add_dim_infKer (v.mapAlgebraMap K) U]
  have steps : L.app U = .box ((h.isConvexDegree 𝔭).step <| a ·) :=
    (L.app_box _).trans (congrArg _ (funext fun _ => h.localLattices_step ..))
  rw [steps] at at_prime
  rw [rank] at over_K
  unfold defect
  linarith!

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix selectionMatrix_map onTuples_mul Sum.elim_eq_iff

theorem hadamardBound : HadamardBound h.localLattices (Set.range h.model.step) := by
  let U {μ} [Fintype μ] (a : μ → _) := Sub.box (h.model.step <| a ·)
  let Claim {κ} [Fintype κ] (A : h.model.M.Sub κ) (x : ℝ) :=
    ∀ {μ ρ} [Fintype μ] [Fintype ρ] a (v : Matrix ρ μ (𝓞 K)) w φ d, (∀ j, d j ≤ φ) →
      A = ((U a).infKer (v.mapAlgebraMap K)).map (selectionMatrix K w) →
      ∀ᶠ s in .atTop, ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * h.defect 𝔭 v a φ d ≤
        Fintype.card μ * Real.log 2 + v.hadamardSize + x
  suffices all : ∀ {κ} [Fintype κ] {A : h.model.M.Sub κ} {x}, IsBuiltFrom _ _ ⊥ A x → Claim A x by
    intro x built
    obtain ⟨s, le⟩ :=
      (all built Empty.elim (0 : Matrix Empty _ _) id 0 0 nofun (Subsingleton.elim ..)).exists
    simpa [hadamardSize] using (neg_le_of_abs_le (h.abs_sum_defect_le s _ _ nofun)).trans le
  intro κ _ A x built
  induction built with
  | refl =>
    exact fun a v _ _ _ le _ => .of_forall fun s => by
      simpa using le_of_abs_le (h.abs_sum_defect_le s v a le)
  | map f _ eq claim =>
    rintro μ ρ _ _ a v w φ d le rfl
    exact claim a v (w ∘ f) φ d le (by simp [eq, Function.comp_assoc])
  | @box _ μ' _ _ _ V _ mem _ claim =>
    rintro μ ρ _ _ a v w φ d le rfl
    choose a' eq using mem
    let v' : Matrix ρ (μ ⊕ μ') (𝓞 K) := v.fromCols 0
    have form : (((U a).infKer (v.mapAlgebraMap K)).map (selectionMatrix K w)).directSum (.box V) =
        ((U (Sum.elim a a')).infKer (v'.mapAlgebraMap K)).map
          (selectionMatrix K (Sum.map w id)) := by
      simp [U, v', fromCols_map, onTuples_fromCols, Sum.elim_comp_map, eq]
      grind
    have same (𝔭) : h.defect 𝔭 v' (Sum.elim a a') φ d = h.defect 𝔭 v a φ d := by
      simp [v', defect, fromCols_map, residueLength_fromCols_zero]
    have size : v'.hadamardSize = v.hadamardSize := by simp [v', hadamardSize]
    filter_upwards [claim _ v' _ φ d le form] with s bound
    simp only [same, size, Fintype.card_sum, Nat.cast_add] at bound
    linarith
  | @infKer _ ι _ _ _ p s n x y _ price claim =>
    rintro μ ρ _ _ a v w φ d le rfl
    set Z := (U a).infKer (v.mapAlgebraMap K)
    let p' := p * selectionMatrix (𝓞 K) w
    let m := n + 1
    let d' := Sum.elim (m + d ·) fun _ : ι => m
    have form : (Z.map (selectionMatrix K w)).infKer (p.mapAlgebraMap K) =
        ((U a).infKer ((v.fromRows p').mapAlgebraMap K)).map (selectionMatrix K w) := by
      simp [Z, p', fromRows_map, onTuples_fromRows, Sum.elim_eq_zero_iff]
      grind
    have size : (v.fromRows p').hadamardSize = v.hadamardSize + p'.hadamardSize := by
      simp [hadamardSize, rowNorm]
    filter_upwards [claim a _ w (m + φ) d' (by simpa [d']) form, Filter.eventually_ge_atTop s]
      with s' bound subset
    have grows : ∑ 𝔭 ∈ s', 𝔭.normalizedLogNorm * h.defect 𝔭 v a φ d +
        index h.localLattices s n p' Z ≤
          ∑ 𝔭 ∈ s', 𝔭.normalizedLogNorm * h.defect 𝔭 (v.fromRows p') a (m + φ) d' := by
      grw [index_mono _ subset n.le_succ, index, ← sum_add_distrib]
      refine sum_le_sum fun 𝔭 _ => (mul_add ..).ge.trans ?_
      exact mul_le_mul_of_nonneg_left (h.defect_add_truncatedIndex_le 𝔭 v a le p' n.succ_ne_zero)
        𝔭.normalizedLogNorm_pos.le
    linarith [hadamardSize_mul_add_index_le (L := h.localLattices) Z w p s n]

end Gaussian.IsLocalDegreeFamily
