import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Cone.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.LatticeMeans

noncomputable section

namespace FormsAsCovers.Summit.Far.Cone

open FormsAsCovers.Bound.Flat GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Words Tiles Finset
open Boxes (Surface Cross Sheet Reference)
open Ser (C)
open scoped ENNReal Pointwise

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

variable {K F P G ι : Type} [OpField K] [OpField F] [Consts K F] {Λ Θ : Degrees K F} {A 𝔠 : Subring F} {w q r n a M : ℕ} {x : G → F} {S : Surface K F P} {D₀ D₁ : S.Excess}
  {f s : P → ℝ} {ρ : Reference S r D₀} {B : Sheet S r D₁} {W : Word G} {X : Cross S f}

theorem AreLetters.eq_of_onto (h : AreLetters A 𝔠 x) (fits : W.Fits x) {V : Values} {N N' : Type} [AddCommGroup N] [Module V.R N] [AddCommGroup N'] [Module V.R N']
    {φ : F →+* Module.End V.R N} {ψ : F →+* Module.End V.R N'} (θ : N →ₗ[V.R] N') (comm : ∀ a v, θ (φ a v) = ψ a (θ v)) {Y Z Y' Z'} (keeps : 𝔠 ≤ subspaceStabilizer₂ φ Y ⊓ subspaceStabilizer₂ φ Z)
    (keeps' : 𝔠 ≤ subspaceStabilizer₂ ψ Y' ⊓ subspaceStabilizer₂ ψ Z') (a : Y ≤ Y'.comap θ) (b : Z ≤ Z'.comap θ) (le : Z' ≤ Y') (onto : Y' ≤ Y.map θ ⊔ Z')
    (fin' : length V (word (length V) ψ A Y') (word (length V) ψ A Z') ≠ ∞) (back : times φ A Y ⊓ (times ψ A Z').comap θ ≤ times φ A Z) :
    W.of (φ <| x ·) (word (length V) φ A Y) (word (length V) φ A Z) = W.of (ψ <| x ·) (word (length V) ψ A Y') (word (length V) ψ A Z') := by
  have len : length V (word (length V) φ A Y) (word (length V) φ A Z) ≤ length V (word (length V) ψ A Y') (word (length V) ψ A Z') := by
    simp only [word, Gauge.closure_left, Gauge.closure_right]
    refine ((length V).anti_right back).trans ?_
    rw [Gauge.self_inf, ← Gauge.map_left]
    exact Gauge.mono_left _ (Submodule.map_le_iff_le_comap.2 (times_le.2 fun c m v k => by rw [Submodule.mem_comap, comm]; exact mem_times m (a k)))
  have fin := ne_top_of_le_ne_top fin' len
  have takes {Y Y'} (l : Y ≤ Submodule.comap θ Y') : word (length V) φ A Y ≤ (word (length V) ψ A Y').comap θ :=
    closure_le_comap (Gauge.eq_zero _ (Submodule.map_le_iff_le_comap.2 (times_le.2 fun a m v k => by rw [Submodule.mem_comap, comm]; exact mem_times m (l k))))
  let P := mkPair _ _ fin; let Q := mkPair _ _ fin'
  have p (g) : φ (x g) ∈ P.ring := ⟨h.kept_word (times_le.2 fun _ m => (keeps m).1) g, h.kept_word (times_le.2 fun _ m => (keeps m).2) g⟩
  have q (g) : ψ (x g) ∈ Q.ring := ⟨h.kept_word (times_le.2 fun _ m => (keeps' m).1) g, h.kept_word (times_le.2 fun _ m => (keeps' m).2) g⟩
  rw [W.of_eq _ P, W.of_eq _ Q]
  refine (W.R.gauge_congr (P.valid (fits.map φ)) (Q.valid (fits.map ψ)) one_pos ((Ops.IsHom.type_eq (X := P.ops (φ <| x ·)) (Y := Q.ops (ψ <| x ·))
    (f := Submodule.mapQ _ _ (θ.restrict (takes a)) fun _ m => takes b m) (fun g _ => P.cls_surjective.forall.2 fun v => ?_) ⟨?_, ENNReal.toReal_mono fin' len⟩).trans (one_smul ..).symm) ..).trans (one_mul _)
  · exact (congrArg _ (Pair.act_cls (p g) v)).trans ((congrArg Q.cls (Subtype.ext (comm _ v))).trans (Pair.act_cls (q g) ⟨_, takes a v.2⟩).symm)
  refine (codim_eq' _).ge.trans (ENNReal.toReal_le_of_le_ofReal le_rfl (((length_top Q _).trans ((Gauge.closure_left ..).trans (Gauge.eq_zero _ (times_le.2 fun c m _ k => ?_)))).trans_le zero_le))
  obtain ⟨_, ⟨v, i, rfl⟩, z, j, rfl⟩ := Submodule.mem_sup.1 (onto k); have mem : φ c v ∈ P.hi := Gauge.le_closure _ _ (mem_times m i)
  rw [map_add, ← comm]; exact add_mem ⟨⟨_, takes a mem⟩, ⟨P.cls ⟨_, mem⟩, rfl⟩, rfl⟩
    (Q.le_preimage (Gauge.closure_mono _ (times_le.2 fun _ m _ k => mem_times m (le k))) _ (Gauge.le_closure _ _ (mem_times m j)))

variable (B n) in
def copies [NeZero n] : Sheet S r D₁ := ⟨B.V, Fin n → B.N, ⟨⟨⟨fun a => (B.φ a).compLeft _, by rw [map_one]; rfl⟩, fun _ _ => by dsimp only; rw [map_mul]; rfl⟩, by dsimp only; rw [map_zero]; rfl,
  fun _ _ => by dsimp only; rw [map_add]; rfl⟩, .pi (fun _ => B.rows) fun _ => rfl⟩

variable [Variable B.φ]

variable (B n) in
def early : Amb B.φ →ₗ[B.V.R] Fin n → B.N := .pi (out B.φ ·)

variable (B n) in
def sumOf : (Fin n → B.N) →ₗ[B.V.R] Amb B.φ := ∑ i : Fin n, into B.φ i ∘ₗ .proj i

theorem early_sumOf (v) : early n B (sumOf n B v) = v := by ext; simp [early, sumOf, Fin.val_inj]

theorem early_act [NeZero n] {Z v} (m : v ∈ graded B.φ Z) (c) : early n B (induced B.φ (C c) v) = (copies n B).φ c (early n B v) := funext fun i =>
  (graded_le (Z := LinearMap.eqLocus (out B.φ i ∘ₗ induced B.φ (C c)) (B.φ c ∘ₗ out B.φ i))).2 (by simp [apply_ite (B.φ c)]) m

omit [Variable B.φ] in
theorem hi_copies [NeZero n] (D) : X.top (copies n B) D = Submodule.pi (R := B.V.R) .univ fun _ : Fin n => X.top B D := Lat.iSup_pi fun (k : ℕ) (_ : Fin n) => B.rows.row (D + k • X.A)

omit [Variable B.φ] in
theorem lo_copies [NeZero n] : X.bot (copies n B) a a 0 = Submodule.pi (R := B.V.R) .univ fun _ : Fin n => X.bot B a a 0 := (congrArg₂ (· ⊔ ·) (hi_copies _) (hi_copies _)).trans <| by
  simpa only [iSup_bool_eq] using! Lat.iSup_pi fun b (_ : Fin n) => cond b (X.top B (0 - a • X.U)) (X.top B (0 - a • X.z))

section

variable [NeZero n] {Y Z : Submodule B.V.R (Amb B.φ)} (y : (flat Θ (square w a X B) n).Between Y) (z : (flat Θ (square w a X B) n).Between Z) (le : Z ≤ Y)
include y

theorem le_top_of : Y ≤ graded B.φ fun _ => X.top B 0 := y.hi.trans ((Chain.const Θ n (square w a X B)).hi_eq.trans_le (graded_mono fun _ => (hi_square X B).le))

include z le

theorem piece_early : X.Piece (copies n B) a a 0 (Y.map (early n B)) (Z.map (early n B)) := by
  have stable {Z : Submodule B.V.R (Amb B.φ)} (z : (flat Θ (square w a X B) n).Between Z) : Boxes.Stable X.degrees (copies n B).φ (Z.map (early n B)) := by
    rintro c x m _ ⟨_, ⟨v, k, rfl⟩, rfl⟩
    exact ⟨_, z.stable (c := c) (S.mono (nsmul_le_nsmul_left X.nonneg (Nat.le_mul_of_pos_right c w.succ_pos)) m) _ k, early_act (le_top_of z k) x⟩
  refine ⟨X.flat.zero_mem, lo_copies.trans_le fun v m => ⟨_, ?_, early_sumOf (B := B) v⟩, Submodule.map_mono le, ?_, stable y, stable z⟩
  · rw [sumOf, LinearMap.sum_apply]; exact sum_mem fun i _ => z.lo (into_mem (φ := B.φ) (X := (Chain.const Θ n (square w a X B)).cut) (by rw [Chain.cut, ite_eq_left i.2]; exact m i trivial))
  rw [hi_copies]; rintro _ ⟨v, m, rfl⟩ i -; exact out_mem i.1 (le_top_of y m)

theorem AreLetters.of_early (h : AreLetters A 𝔠 x) (twists : AreTwists X.degrees Θ 𝔠 (w + 1)) (fits : W.Fits x) (t : X.degrees.IsTame A) : letI φ := (induced B.φ).comp C.toRingHom
    length B.V (word (length B.V) φ A Y) (word (length B.V) φ A Z) ≠ ∞ → W.of ((copies n B).φ <| x ·) (word (length _) (copies n B).φ A (Y.map (early n B)))
      (word (length _) (copies n B).φ A (Z.map (early n B))) = W.of (φ <| x ·) (word (length B.V) φ A Y) (word (length B.V) φ A Z) := fun fin => by
  have p := piece_early y z le
  have k : 𝔠 ≤ subspaceStabilizer₂ ((induced B.φ).comp C.toRingHom) Y ⊓ subspaceStabilizer₂ ((induced B.φ).comp C.toRingHom) Z := fun x m =>
    (twists.ring x m).2.elim fun c m => ⟨y.stable (c := c) m, z.stable (c := c) m⟩
  have b : 𝔠 ≤ subspaceStabilizer₂ (copies n B).φ (Y.map (early n B)) ⊓ subspaceStabilizer₂ (copies n B).φ (Z.map (early n B)) := fun x m =>
    (twists.ring x m).2.elim fun _ m => ⟨fun _ k => p.stable.1 m ⟨_, k, rfl⟩, fun _ k => p.stable.2 m ⟨_, k, rfl⟩⟩
  have rest : Y ≤ Z.comap (.id - sumOf n B ∘ₗ early n B) := (le_top_of y).trans <| graded_le.2 fun i v m => by
    simp only [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply, sumOf, LinearMap.sum_apply, early, LinearMap.proj_apply, LinearMap.pi_apply, out_into, apply_ite (into B.φ _), map_zero]
    rw [← Finset.sum_range fun j => if j = i then into B.φ j v else 0]
    by_cases l : i < n; exacts [by simp [l], 
      by simpa [l] using! z.lo (into_mem (φ := B.φ) (X := (Chain.const Θ n (square w a X B)).cut) (n := i) (v := v) (by rw [Chain.cut, ite_eq_right l]; exact (hi_square X B).ge m))]
  exact h.eq_of_onto fits (φ := (copies n B).φ) (sumOf n B)
    (fun c v => by simp [sumOf, copies]) b k (Submodule.map_le_iff_le_comap.2 fun v m => (Y.sub_mem_iff_right m).1 (le (rest m)))
    (Submodule.map_le_iff_le_comap.2 fun v m => (Z.sub_mem_iff_right m).1 (rest (le m))) le (fun v m => Submodule.mem_sup.2 ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, _, rest m, add_sub_cancel ..⟩)
    fin fun v i => early_sumOf (B := B) v ▸ (times_le (Z' := (times (copies n B).φ A (Z.map (early n B))).comap (early n B))).2 (fun c m v k => (congrArg (· ∈ times (copies n B).φ A (Z.map (early n B))) (early_act (le_top_of z k) c)).mpr
      (mem_times (φ := (copies n B).φ) (Z := Z.map (early n B)) m ⟨v, k, rfl⟩)) i.2

end

theorem IsTightWithSymbols.mono {Y : Lat Λ} {η δ} (h : IsTightWithSymbols A Y η x) (l : η ≤ δ) : IsTightWithSymbols A Y δ x :=
  ⟨⟨h.nonneg.trans l, h.ker.trans (ENNReal.ofReal_le_ofReal l), fun _ z => (h.coker z).trans (ENNReal.ofReal_le_ofReal l)⟩, h.tame, h.kept⟩

variable (X Θ) in
structure Generates (ξ : F) : Prop where
  scalar : Lies ∅ ξ
  mem : ξ ∈ X.degrees.sec 1
  nil : ∃ k : ℕ, ξ ^ k ∈ S.sec (f - X.z)
  le (c : ℕ) : X.degrees.sec c ⊆ AddSubgroup.closure (Submonoid.powers ξ * ({x | ∃ m, x ∈ X.degrees.sec m} ∩ Θ.sec 1) : Set F)

variable (ρ B W A 𝔠 x w q M) in
structure Word.Suits (D e : ℝ) : Prop where
  wide : IsWide ρ.cross.degrees A 𝔠 (w + 1) (q ^ 6)
  letters : AreLetters A 𝔠 x
  tame : ρ.cross.degrees.IsTame A
  fits : W.Fits x
  cost : W.cost ≤ D
  near : ∃ δ ∈ Set.Icc 0 (3 * M * D), letI k : ℕ := q * (w + 1); letI n : ℕ := q * (q * (q * k)); letI a : ℕ := q ^ 6 * (w + 1)
    W.box A x ρ.cross ρ.sheet k n ≤ δ * (k * (n * ρ.rows.u)) ∧ (δ - D * e) * (a * (a * B.rows.u)) ≤ W.box A x ρ.cross B a a

omit [Variable B.φ] in
theorem Word.Suits.mono {D D' e} (h : W.Suits A 𝔠 w q M x ρ B D e) (l : D ≤ D') (p : 0 ≤ e) : W.Suits A 𝔠 w q M x ρ B D' e :=
  ⟨h.1, h.2, h.3, h.4, h.5.trans l, h.near.imp fun _ => .imp (.imp_right (le_trans · (by gcongr))) (.imp_right (le_trans (by have := B.rows.pos; gcongr)))⟩

variable [Serves K F] [Algebra ℚ F] (h : IsContracted 𝔠 M s ρ) (large : IsLarge w q r D₁ ρ.cross M) (large₀ : IsLarge w q r D₀ ρ.cross M) (twists : AreTwists ρ.cross.degrees Θ 𝔠 (w + 1)) {D e : ℝ}
include h large large₀ twists

theorem Word.Suits.adds (k : W.Suits A 𝔠 w q M x ρ B D e) (le : M ^ 6 ≤ q * e) (e1 : e ≤ 1) : IsTightWithSymbols (A.map C.toRingHom) (big Θ w q B ρ.cross) (e * (10 * M * bulk w q B) / 6) (C.toRingHom <| x ·) ∧
    W.Adds (A.map C.toRingHom) (big Θ w q B ρ.cross) (D * (e * (10 * M * bulk w q B) / 2)) (C.toRingHom <| x ·) := by
  have M1 : (1 : ℝ) < M := mod_cast ((Nat.le_mul_of_pos_right _ (by positivity)).trans h.bound.big).trans_lt' (by simp)
  have lt : M < q := mod_cast (lt_self_pow₀ M1 (by simp : 1 < 6)).trans_le (le.trans (mul_le_of_le_one_right q.cast_nonneg e1))
  have q1 : (1 : ℝ) ≤ q := mod_cast lt.pos
  have pos : 0 ≤ bulk w q B := mul_nonneg (by positivity) B.rows.pos.le
  rw [← div_le_iff₀' (one_pos.trans_le q1)] at le
  have e0 := le.trans' (by positivity : (0 : ℝ) ≤ _); have c0 := W.cost_gauge_bound_nonneg; have D0 := c0.trans k.cost
  obtain ⟨δ, ⟨δ0, top⟩, thin, whole⟩ := k.near
  refine ⟨(h.isTightWithSymbols_big lt large twists k.wide k.letters k.tame).mono ?_, fun _ _ _ a b c i j =>
    (h.adds lt large twists k.wide k.letters k.tame k.fits large₀ δ0 thin whole a b c i j).trans (add_le_add le_rfl ?_)⟩
  · have : (5 : ℝ) ≤ M := mod_cast ((Nat.le_mul_of_pos_right _ (by positivity)).trans h.bound.big).trans' (by simp)
    grw [← le, ← le_self_pow₀ q1 (by simp : 6 ≠ 0), pow_le_pow_right₀ M1.le (by simp : 3 ≤ 6)]
    linear_combination 10 / 6 * (M ^ 6 / q * bulk w q B) * this + (by positivity : 0 ≤ M ^ 6 / q * bulk w q B / 3)
  grw [mul_div_assoc, le, sub_sub_cancel, top, k.cost]; linear_combination 2 * D * e * bulk w q B * M1.le

theorem exists_pieces [Fintype ι] [Nonempty ι] [NeZero q] {W : ι → Word G} {A : ι → Subring F} {x : ι → G → F} {ξ} (skoda : Generates Θ ρ.cross ξ) (D0 : 0 < D) (e0 : 0 < e) (e1 : e ≤ 1)
    (le : M ^ 6 ≤ q * e ^ 3) (k : ∀ i, (W i).Suits (A i) 𝔠 w q M (x i) ρ B D (e ^ 3)) {Y Z} (y : (big Θ w q B ρ.cross).Between Y) (z : (big Θ w q B ρ.cross).Between Z) (sub : Z ≤ Y) :
    letI a : ℕ := q ^ 6 * (w + 1); letI B' := copies (q ^ 6) B; ∃ N > 0, ∃ U V : Fin N → B'.Sub, (∀ j, ρ.cross.Piece B' a a 0 (U j) (V j)) ∧
      ∀ i, |∑ j, ((W i).of (B'.φ <| x i ·) (word (length _) B'.φ (A i) (U j)) (word (length _) B'.φ (A i) (V j)) -
        (W i).piece ((A i).map C.toRingHom) (big Θ w q B ρ.cross) (C.toRingHom <| x i ·) Y Z)| ≤ N * (D * (183 * Fintype.card ι * (e * (10 * M * bulk w q B)))) := by
  have M1 : (1 : ℝ) ≤ M := mod_cast h.bound.big.trans_lt' (by positivity : 0 < _)
  have q1 : (1 : ℝ) ≤ q := mod_cast NeZero.pos q
  have u0 := B.rows.pos; have pos : 0 < bulk w q B := by unfold bulk; positivity
  have more {m n x} (l : m ≤ n) : x ∈ ρ.cross.degrees.sec m → x ∈ ρ.cross.degrees.sec n := (S.mono (nsmul_le_nsmul_left ρ.cross.nonneg l) ·)
  let 𝒪 : Subring F := ⟨⟨⟨⟨{x | ∃ m, x ∈ ρ.cross.degrees.sec m}, fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, Degrees.mul _ a b⟩⟩, 0, map_one (emb K F) ▸ Degrees.const _ 0 1⟩,
    fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, (S.sec _).add_mem (more le_self_add a) (more le_add_self b)⟩, 0, (S.sec _).zero_mem⟩, Exists.imp fun _ => (S.sec _).neg_mem⟩
  have box : length _ (square w (q ^ 6 * (w + 1)) ρ.cross B).hi (square w (q ^ 6 * (w + 1)) ρ.cross B).lo ≤ ENNReal.ofReal (10 * M * bulk w q B / q ^ 6) := by
    have width : ρ.cross.width + ((q ^ 6 : ℕ) : ℝ)⁻¹ ≤ 10 * M := by
      have a := S.nonneg ρ.cross.band.2 ρ.cross.fast.1; have b := (Cross.Under.chart 1).dot_le h.bound.fast h.bound.dot
      rw [map_sub, LinearMap.sub_apply] at a; push_cast at b; unfold Cross.width; linarith [(q ^ 6).cast_inv_le_one (α := ℝ)]
    rw [hi_square]; refine (large.box B).trans (ENNReal.ofReal_le_ofReal ?_)
    grw [width]; apply le_of_eq; unfold bulk; push_cast; field_simp
  have key (i) := (k i).adds h large large₀ twists le (pow_le_one₀ e0.le e1)
  obtain ⟨j, nil⟩ := skoda.nil
  have pow (n : ℕ) : (ξ ^ j) ^ n ∈ S.sec (n • (ρ.f - ρ.cross.z)) := by induction n with | zero => simpa using S.one | succ n i => rw [pow_succ, succ_nsmul]; exact S.mul i nil
  obtain ⟨N, N0, U, V, p, near⟩ := exists_reference (S := Θ) (P := square w (q ^ 6 * (w + 1)) ρ.cross B) (n := q ^ 6) (c := 1) (𝒪 := 𝒪) (w := W) (k := j * (q ^ 6 * (w + 1))) D0 e0 e1
    (by positivity : 0 < 10 * M * bulk w q B) (len_coneOf.trans_le (by rw [Nat.cast_pow, ← le_div_iff₀' (by positivity)]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) box))
    (by
      rw [Nat.cast_one, one_mul]; refine (ENNReal.toReal_le_of_le_ofReal (by positivity) box).trans ?_
      grw [← le_self_pow₀ q1 (by simp : 6 ≠ 0), div_le_iff₀' (by positivity), ← mul_assoc _ e, ← pow_le_of_le_one e0.le e1 three_ne_zero, ← le, ← one_le_pow₀ M1, one_mul])
    (fun i => ⟨(key i).1, (k i).fits.map _, (k i).cost, (key i).2⟩) (fun _ => ⟨.imp fun m => more (Nat.le_mul_of_pos_right m w.succ_pos), fun ⟨_, m⟩ => ⟨_, m⟩⟩) ⟨_, skoda.mem⟩ skoda.scalar
    (pow_mul ξ .. ▸ Submodule.map_le_iff_le_comap.1 (le_sup_of_le_right ((B.rows.bundle.map_loc _ (nsmul_mem ρ.cross.fast.2.1 _) (pow _) 0).trans' (Submodule.map_mono (hi_square ..).le) |>.trans
      (B.rows.bundle.loc_le _ (q ^ 6 * (w + 1)) (by grw [smul_sub, nsmul_le_nsmul_right ρ.cross.fast.2.2.2]; exact le_of_eq (by module))))))
    (fun _ ⟨c, m⟩ => skoda.le c m) y z sub
  refine ⟨N, N0, (U · |>.map (early _ B)), (V · |>.map (early _ B)), fun j => piece_early (p j).2.1 (p j).2.2 (p j).1, fun i => le_of_eq_of_le (congrArg _ (sum_congr rfl fun j _ => ?_)) (near i)⟩
  have fin := (key i).1.fin (span_mono (P := big Θ w q B ρ.cross) (p j).2.1.hi) (span_mono (P := big Θ w q B ρ.cross) (p j).2.2.lo)
  simp only [Word.piece, span_map] at fin ⊢
  exact congrArg (· - _) ((k i).letters.of_early (p j).2.1 (p j).2.2 (p j).1 twists (k i).fits (k i).tame fin)

end FormsAsCovers.Summit.Far.Cone
