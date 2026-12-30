import Gln.GaussianModel.Arakelov.InfinitePlaces.ApproximateIsometries
import Gln.GaussianModel.Arakelov.Places.WeilGroup
import Gln.GaussianModel.QuaternionForms.Length.Packing.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open GaussianCohomology Matrix GaussianFoundations GaussianFoundations.Laurent Filter Topology GaussianVarieties Setting Ground
open QuaternionForms (VField rks)
open Arakelov.Places (Over powers spot)
open Arakelov.Transfer (Link Ruler)
open Arakelov.Eigen (ops)
open RankTwoForms.Planes (Adm)
open Fintype (card)
open scoped Kronecker
variable [Ground] [Plain] {v : L.Place} {o : Over none v} {J α β κ Λ E : Type} [Fintype J] [Fintype α] [Fintype β] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ] [VField E] {ε : ℝ}

variable (o) in
structure General : Prop where
  lines : IsGeneral o
  measures : Places.Measures o
  periods : Arakelov.Places.periods v = QuaternionForms.Cone.Spot.periods none

open Maass.Reduction.ValuationRanks.Valuations hiding spot in
theorem General.finite (h : General o) (y : F) : toOps y ∈ tight o := fun ε p => by
  have lim (f : Mat (Unit ⊕ Unit) Unit) := ((Places.numbers none).scalesPos o f (toMap (toOps y)).graph).tendsto o (.inr rfl)
    ((h.measures.finite h.periods f (graph_toOps y ▸ graphIn_mem y)).const_sub _)
  simp only [sub_sub_cancel, depth] at lim ⊢; generalize toMap (toOps y) = a at lim
  obtain ⟨t, l⟩ := ((lim .fst).eventually_const_lt (u := 1 - ε) (by simpa [a.graph_total])).exists
  have e := isProj v a.graph
  obtain ⟨c, -, k⟩ := (powers o).exists_smith .top (a := (Lin.Map.ofMat .fst).comp (proj v a.graph)) trivial t
  refine ⟨-t, ((powers o).r_le_add_rk _ a (((Lin.Map.ofMat .snd).comp (proj v a.graph)).comp c)).trans (add_le_of_nonpos_of_le ?_ ?_)⟩
  · exact ((powers o).r_comp_left _ (a := (proj v a.graph).comp c) (pol_neutral (.ofMat .snd)).le).trans (((powers o).r_comp_left _ e.pol).trans k.r_inv)
  generalize hd : a - _ = d
  have := k.rk_eq.ge.trans (rk_mono (show _ ≤ d.ker from Lin.Map.image_le_iff.2 fun x _ => by
    simpa [← hd, sub_eq_zero, by simpa using k.inv] using a.rel_graph.1 (Lin.Sub.mem_iff_rel.1 (e.range.le (Lin.Map.mem_image.2 ⟨_, by simp, rfl⟩)))))
  have sum := d.rk_ker_add_range; replace l := lt_of_lt_of_le l this; simp at sum; linarith

theorem mrank_pack {N : Type} [Ring N] [Norm N] [Neumann N] {e : N} (P : QuaternionForms.Mx.Packing e κ) (full : P.Full) (A : Matrix κ κ N) (h : ∀ p q i j, Commute (A i j) (P.inj p * P.proj q)) :
    mrank A = card κ * ‖∑ j, ∑ i, P.inj i * P.proj j * A i j‖ := by
  let W : Matrix κ κ N := of fun p q => P.inj q * P.proj p
  have k (p i j q) : W p i * W j q = if p = q then P.inj i * P.proj j else 0 := by
    rw [show W p i * W j q = P.inj i * (P.proj p * P.inj q) * P.proj j by simp only [W, of_apply, mul_assoc]]; split_ifs with h <;> simp [h, P.proj_inj, P.proj_inj_of_ne, P.inj_mul]
  have sq : W * W = 1 := by ext; simp [mul_apply, k, one_apply, show _ = _ from full]
  have le (A : Matrix κ κ N) := (mrank_mul_le_left (W * A) W).trans (mrank_mul_le_right ..)
  rw [← (le A).antisymm (by simpa [← mul_assoc, sq, mul_assoc A] using le (W * A * W)), show W * A * W = diagonal fun _ => ∑ j, ∑ i, P.inj i * P.proj j * A i j by
    ext; simp [mul_apply, Finset.sum_mul, fun p q i j => Commute.right_comm (c := W q p) (h p q i j), k, diagonal_apply], mrank_diagonal]; simp

namespace Local
variable (𝔏 : Local o E)

def loss (A : Matrix α β (tight o)) := mrank (A.map (tight o).subtype) - mrank (A.map 𝔏.hom)

theorem mrank_le (A : Matrix α β (tight o)) : mrank (A.map 𝔏.hom) ≤ mrank (A.map (tight o).subtype) := by
  classical
  suffices ∀ A : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) (tight o), mrank (A.map 𝔏.hom) ≤ mrank (A.map (tight o).subtype) by
    specialize this (letI I : Matrix (Option (α ⊕ β)) (Option (α ⊕ β)) (tight o) := 1; I.submatrix id (some <| .inl ·) * A * I.submatrix (some <| .inr ·) id)
    refine le_trans (congrArg _ (by ext; simp [mul_apply, one_apply])).le ((mrank_submatrix_le _ (some <| .inl ·) (some <| .inr ·)).trans (this.trans ?_))
    grw [Matrix.map_mul, Matrix.map_mul, mrank_mul_le_left, mrank_mul_le_right]
  intro A
  obtain ⟨e, P, -, -, full, apart⟩ := QuaternionForms.Mx.exists_full R (Option (α ⊕ β)) fun i j => (A i j).1
  let c : R →+* tight o := ((toOps : F →+* Ops).comp (const : R →+* F)).codRestrict _ fun t => tight_of_le (depth_const o t)
  have one {x} (h : x ⫫ fun i j => (A i j).1) (i j) : Commute (A i j) (c x) := .of_map (tight o).subtype_injective <| h.elim fun _ h =>
    (Eigen.commute (toOps.lies_iff.2 (const.lies_iff.2 h.1)) (h.2.of fun _ e => congrFun₂ e i j)).symm
  have comm (p q i j) := (one (apart.2 p).1 i j).mul_right (one (apart.2 q).2 i j)
  have eq {N : Type} [Ring N] [Norm N] [Neumann N] (φ : tight o →+* N) : mrank (A.map φ) = card (Option (α ⊕ β)) * ‖φ (∑ j, ∑ i, c (P.inj i) * c (P.proj j) * A i j)‖ := by
    simpa [-Fintype.sum_option] using mrank_pack _ ((full.map c).map φ) (A.map φ) fun p q i j => by simpa using (comm p q i j).map φ
  grw [eq, eq, 𝔏.norm_le]; rfl

theorem loss_le (A B : Matrix α β (tight o)) : 𝔏.loss A ≤ 𝔏.loss B + 2 * mrank ((A - B).map (tight o).subtype) := by
  have a := mrank_add_le ((A - B).map (tight o).subtype) (B.map (tight o).subtype); have b := mrank_add_le (A.map 𝔏.hom) (-(A - B).map 𝔏.hom)
  rw [← Matrix.map_add _ (map_add _), sub_add_cancel] at a; rw [mrank_neg, show _ + _ = B.map 𝔏.hom by ext; simp] at b
  unfold loss; linarith [𝔏.mrank_le (A - B)]

end Local

theorem rank_rest (c) (w m n : ℕ) : ((of fun p q : Fin w => rest c m p q) - of fun p q : Fin w => rest c n p q).rank ≤ |(m - n : ℝ)| := by
  wlog l : n ≤ m generalizing m n
  · rw [abs_sub_comm, ← neg_sub, ← neg_one_mul]; grw [Matrix.rank_mul_le_right, this n m (by omega)]
  obtain ⟨k, rfl⟩ := exists_add_of_le l
  open Polynomial in
  have monic (n) := (monic_X_sub_C c).pow n
  open Polynomial in
  rw [show _ - _ = (of fun (p : Fin w) (e : Fin k) => (X ^ p.1 %ₘ (X - C c) ^ (n + k) /ₘ (X - C c) ^ n).coeff e) * of fun (e : Fin k) (q : Fin w) => ((X - C c) ^ n * X ^ e.1).coeff q from ?_]
  · grw [Matrix.rank_mul_le_left, rank_le_card_width]; simp
  ext p q
  open Polynomial in
  have d : (X ^ p.1 %ₘ (X - C c) ^ (n + k) /ₘ (X - C c) ^ n).degree < k := by
    obtain l | l := lt_or_ge (X ^ p.1 %ₘ (X - C c) ^ (n + k)).degree ((X - C c) ^ n).degree
    · simp [(divByMonic_eq_zero_iff (monic n)).2 l]
    exact lt_of_add_lt_add_left (((degree_add_divByMonic (monic n) l).trans_lt (degree_modByMonic_lt _ (monic _))).trans_eq (by simp))
  open Polynomial in
  rw [Matrix.sub_apply, of_apply, of_apply, rest, rest, ← modByMonic_eq_of_dvd_sub (monic n) ((pow_dvd_pow _ l).trans (dvd_modByMonic_sub (X ^ p.1) _)), modByMonic_eq_sub_mul_div (_ %ₘ _), coeff_sub,
    sub_sub_cancel, ← sum_C_mul_X_pow_eq (_ /ₘ _), ← sum_fin _ (by simp) d]
  simp [mul_apply, Finset.mul_sum, mul_left_comm _ (Polynomial.C _)]

theorem commute_slot {A : Type} [Ring A] {a b : Matrix κ κ A} {j k : Λ} (ne : j ≠ k) (h : ∀ p q r s, Commute (a p q) (b r s)) : Commute (slot j a) (slot k b) := by
  have eq (a : Matrix κ κ A) (j : Λ) (x p) : (slot j a *ᵥ x) p = ∑ t, a (p.2 j) t * x ((), Function.update p.2 j t) :=
    .symm (Fintype.sum_of_injective (fun t => ((), Function.update p.2 j t)) (fun _ _ e => by simpa using congr(($e).2 j)) _ _
      (fun q n => mul_eq_zero_of_left ((slot_apply ..).trans (ite_eq_right fun h => n ⟨q.2 j, Prod.ext rfl (Function.update_eq_iff.2 ⟨rfl, h⟩)⟩)) _) (by simp +contextual [slot_apply]))
  refine ext_of_mulVec_single fun _ => funext fun p => ?_
  simp only [← mulVec_mulVec, eq, Finset.mul_sum, Function.update_of_ne ne, Function.update_of_ne ne.symm, (h ..).left_comm, Function.update_comm ne]; exact Finset.sum_comm

theorem slot_map {A B : Type} [Ring A] [Ring B] {φ : A → B} (h : φ 0 = 0) (k : Λ) (a : Matrix κ κ A) : (slot k a).map φ = slot k (a.map φ) := by ext; simp [slot_apply, apply_ite φ, h]
theorem slot_scalar {A : Type} [Ring A] (k : Λ) (x : A) : slot k (scalar κ x) = scalar _ x := by ext p q; simp [slot_apply, diagonal_apply, Prod.ext_iff, funext_iff]; grind

theorem adm_slot {w : τ → ℕ} {a : ∀ i, Matrix (Fin (w i)) (Fin (w i)) Qbar} (h : Entries Adm a) (k : Λ) : Entries Adm fun i => slot k (a i) :=
  Entries.mono h fun _ _ _ => by rw [slot_apply]; split_ifs; exacts [.inr ⟨_, _, rfl⟩, .inl rfl]

theorem rank_slot (k : Λ) (a : Matrix κ κ Qbar) : (slot k a).rank ≤ a.rank * card κ ^ (card Λ - 1) := by
  rw [show slot k a = (a ⊗ₖ (1 : Matrix ({j // j ≠ k} → κ) _ _)).submatrix (Equiv.funSplitAt k κ ·.2) (Equiv.funSplitAt k κ ·.2) by ext; simp [slot_apply, one_apply, funext_iff]]
  grw [rank_submatrix_le, LegsAndSites.rank_copies]; simp

theorem rest_zero (n p q) : rest 0 n p q = if p = q ∧ p < n then 1 else 0 := by
  rw [rest, map_zero, sub_zero]
  obtain l | l := lt_or_ge p n
  · simp [(Polynomial.modByMonic_eq_self_iff (p := (.X ^ p : Polynomial Qbar)) (Polynomial.monic_X_pow n)).2 (by simpa), l, eq_comm (a := q)]
  · simp [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow (R := Qbar) n)).2 (pow_dvd_pow _ l), l]

set_option maxHeartbeats 500000 in
theorem General.exists_base (h : General o) (l : Λ ↪ Site) {S : Set Site} (big : ¬S.Countable) (mem : ∀ k, l k ∈ S) (β : ℕ+) {q : J → ℕ+} {z : J → Z} (mod : ∀ j, modulus (z j) = q j) :
    ∃ X : ∀ j, (Matrix (Unit × (Λ → Fin (β * q j))) _ (vanishingPoleSequences o))ˣ, (∀ j n x, Lies Sᶜ x → rep o (X j) n x = scalar _ x) ∧
      ∀ {U} (ι : ∀ j, Link τ U (β * q j)) k c {t} {n : J → τ → ℕ}, (∀ j, Tendsto (fun i => (n j i / U.w (ι j i) : ℝ)) τ.𝒰 (𝓝 t)) →
        (fun j => admissibleSiteAction.mat l ((ι j).place Λ Unit) ((ι j).place Λ Unit) fun i => slot k (of fun p q => rest (gal (z j) c) (n j i) p.1 q.1)) ∈
          ops (atTop.map fun n j => (rep o (X j) n).comp ((toOps : F →+* Ops).comp (actOp (z j) : F →+* F))) := by
  obtain ⟨T, sub, own, large, off⟩ : ∃ T : Λ → Set Site, (∀ k, T k ⊆ S) ∧ (∀ k, l k ∈ T k) ∧ (∀ k, ¬(T k).Countable) ∧ Pairwise fun j k => Disjoint (T j) (T k) := by
    have rest : ¬(S \ .range l).Countable := (big <| ·.of_sdiff (Set.countable_range _))
    have : Infinite ↥(S \ .range l) := Set.Infinite.to_subtype (rest ·.countable)
    obtain ⟨e⟩ : Nonempty (Λ × ↥(S \ .range l) ↪ ↥(S \ .range l)) := (Cardinal.le_def ..).1 <| by
      rw [← Cardinal.mul_def]; exact Cardinal.mul_le_of_le (Cardinal.aleph0_le_mk _) (Cardinal.mk_le_aleph0.trans (Cardinal.aleph0_le_mk _)) le_rfl
    have ne (x k) : (e x).1 ≠ l k := fun h => (e x).2.2 ⟨k, h.symm⟩
    exact ⟨fun k => insert (l k) (.range fun s => e (k, s)), fun k => Set.insert_subset (mem k) (Set.range_subset_iff.2 fun _ => (e _).2.1), by simp, fun k c =>
      rest (Set.countable_univ_iff.1 ((c.preimage (f := fun s => (e (k, s)).1) fun _ _ => by simp [Subtype.val_inj]).mono fun s _ => .inr ⟨s, rfl⟩)),
      fun j k n => Set.disjoint_iff_forall_ne.2 (by rintro _ (rfl | ⟨_, rfl⟩) _ (rfl | ⟨_, rfl⟩) <;> simp [n, ne, (ne _ _).symm, Subtype.val_inj])⟩
  choose y lies k using fun k => h.lines β _ (own k) (large k) (Finset.univ.sup q)
  choose X inside lim using fun t j => k t (q j) (Finset.le_sup (Finset.mem_univ j))
  let W (j k) := (X k j).map (slot k).1
  have comm {j k x y} (ne : j ≠ k) (a : Lies (T j) (x : Ops)) (b : Lies (T k) y) : Commute x y := Eigen.commute a (b.mono (off ne).subset_compl_left)
  have map (j k n) : (W j k).1.map (term o n) = slot k ((X k j).1.map (term o n)) := slot_map (map_zero _) ..
  have fix {j k n x} (h : Lies (T k)ᶜ x) : Commute ((W j k).1.map (term o n)) (scalar _ x) := by
    rw [← slot_scalar k, map]
    exact .map (Matrix.ext fun p q => by simpa using (Apart.commute ⟨_, inside k j p q n, h⟩).eq) _
  have prod {j n a} (s : List Λ) (h : ∀ k ∈ s, Commute ((W j k).1.map (term o n)) a) : Commute ((term o n).mapMatrix (s.map (W j)).prod.1) a := by
    induction s with | nil => simp | cons k s p => rw [List.map_cons, List.prod_cons, Units.val_mul, map_mul]; exact (h k (by simp)).mul_left (p fun k m => h k (by simp [m]))
  have conj {j n x a} {X : (Matrix (Unit × (Λ → Fin (β * q j))) _ (vanishingPoleSequences o))ˣ} (h : SemiconjBy ((term o n).mapMatrix X.1) (scalar _ x) a) : rep o X n x = a :=
    by simp only [rep_eq, ← RingHom.mapMatrix_apply]; rw [h.eq, mul_assoc, ← map_mul, X.mul_inv, map_one, mul_one]
  refine ⟨fun j => (Finset.univ.toList.map (W j)).prod, fun j n x h => conj (prod _ fun k _ => fix (h.mono (compl_le_compl (sub k)))), fun {U} ι k c t m ratio ε pos => ?_⟩
  have one (j n x) (h : Lies (T k) x) : rep o (Finset.univ.toList.map (W j)).prod n x = slot k (rep o (X k j) n x) := conj <| by
    have c {a b} (ne : a ≠ b) : Commute (W j a) (W j b) :=
      Units.ext (commute_slot (a := (X a j).1) (b := (X b j).1) ne fun p q r s => Subtype.ext (funext fun n => (comm ne (inside a j p q n) (inside b j r s n)).eq)).eq
    rw [((List.perm_cons_erase (Finset.mem_toList.2 (Finset.mem_univ k))).map _).prod_eq' (List.pairwise_map.2 ((Finset.nodup_toList _).imp c)), List.map_cons, List.prod_cons, Units.val_mul, map_mul]
    have rest := prod (j := j) (n := n) (a := scalar _ x) (Finset.univ.toList.erase k) fun t m => fix (h.mono (off ((Finset.nodup_toList _).mem_erase_iff.1 m).1).subset_compl_left)
    refine SemiconjBy.mul_left ?_ rest.semiconjBy
    rw [← slot_scalar k, RingHom.mapMatrix_apply, map, SemiconjBy, ← map_mul, ← map_mul, rep_eq, mul_assoc (_ * _), ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  obtain ⟨s, near⟩ := Rat.denseRange_cast.mem_nhds (x := t) (eventually_all.2 fun j =>
    (show ContinuousAt (fun s => |t - max s 0| * (β * q j : ℕ) ^ card Λ) t by fun_prop).eventually_lt_const (u := ε / 2) (by
      simpa [ge_of_tendsto' (a := t) (b := 0) (ratio j) fun _ => by positivity]))
  refine eventually_map.2 ((eventually_all.2 fun j => (tendsto_finsetSum .univ fun (p : Unit × _) _ => tendsto_finsetSum .univ fun (r : Unit × _) _ =>
    lim k j _ (mod j) (c, s) ((p.2 : Λ → _) k) ((r.2 : Λ → _) k)).eventually_le_const (u := ε / 2) (by simpa)).mono fun n small => ⟨y k (c, s) n, fun j => ?_⟩)
  have adm (n) := adm_slot (adm_rest (gal (z j) c) (n := n) (ι j).short) k
  rw [← sub_add_sub_cancel _ (admissibleSiteAction.mat l ((ι j).place Λ Unit) ((ι j).place Λ Unit) fun i => slot k (of fun p r => rest (gal (z j) c) ⌈(s * U.w (ι j i) : ℝ)⌉₊ p.1 r.1)), ← add_halves ε]
  refine (mrank_add_le ..).trans (add_le_add ?_ ((mrank_le_sum _).trans (le_trans (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun r _ => ?_) (small j))))
  · have sub (m n) := admissibleSiteAction.mat_add (l := l) ((ι j).place Λ Unit) ((ι j).place Λ Unit) ((adm m).sub (adm n)) (adm n)
    simp only [sub_add_cancel] at sub; rw [sub_eq_of_eq_add (sub ..)]
    refine admissibleSiteAction_le l _ _ ((adm _).sub (adm _)) (((((ratio j).sub ((tendsto_nat_ceil_mul_div_atTop (le_max_right (s : ℝ) 0)).comp
      (U.big.comp (ι j).tendsto))).abs.mul_const _).eventually_le_const (near j)).mono fun i h => ?_)
    have := τ.N_pos i; have : Nonempty Λ := ⟨k⟩
    grw [← h, ← map_sub, rank_slot, Nat.cast_mul, rank_rest]
    simp only [Function.comp, ← sub_div, abs_div, Nat.abs_cast, mul_assoc, ← mul_pow, ← Nat.cast_mul, ← (ι j).eq, max_mul_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) _), Nat.ceil_mono.map_max]
    rw [← mul_pow_sub_one (n := card Λ) Fintype.card_ne_zero, ← mul_assoc, div_mul_cancel₀ _ (by rw [(ι j).eq]; positivity)]; simp
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  rw [Matrix.sub_apply, Action.mat, mat_slot, one j n (toOps (actOp (z j) _)) (toOps.lies_iff.2 ((actOp (z j)).lies_iff.2 (lies ..)))]
  rw [map_apply, slot_apply, slot_apply]
  split_ifs
  · rw [show (fun i => rest (gal (z j) c) ⌈(s * U.w (ι j i) : ℝ)⌉₊) = fun i => rest (gal (z j) c) ⌈(s * (β * q j * τ.N i : ℕ) : ℝ)⌉₊ from funext fun i => by rw [(ι j).eq]]
  · rw [Action.op_zero, sub_zero, norm_zero]; exact norm_nonneg _

end Arakelov.Arch
