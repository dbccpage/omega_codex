import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.KonigWongSequence
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Main

namespace FormsAsCovers.Hall.Angles

open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset Filter RamanujanBound
open Tuples (img pre mem_img mem_pre img_le_iff img_mul)
open Leibniz (kept)

variable {R : Type} [OpField R] {N : Lin} {ρ : R →+* Op N} {𝔞 : Set (Op N)} {ι κ : Type} [Fintype ι] [Fintype κ] {S T U : Set Site} {a b w : Op N} {ε δ : ℝ}

variable (ρ 𝔞) in
def formulas : Class N where
  Mem X := ∀ᶠ s : Finset R in atTop, ∀ v ∈ Subring.centralizer 𝔞, (∀ x ∈ s, Commute (ρ x) v) → kept v X
  top := by simp
  inf h k := (h.and k).mono fun _ h v a b => (kept v).inf (h.1 v a b) (h.2 v a b)
  map h := h.mono fun _ h v a b => (kept v).map (h v a b)
  comap h := h.mono fun _ h v a b => (kept v).comap (h v a b)

variable (ρ 𝔞) in
abbrev words : Subring (Op N) := .closure (Set.range ρ ∪ 𝔞)

theorem act_mem_words (x) : ρ x ∈ words ρ 𝔞 := Subring.subset_closure (by simp)

theorem words_commute (h : a ∈ words ρ 𝔞) : ∀ᶠ s : Finset R in atTop, ∀ v ∈ Subring.centralizer 𝔞, (∀ x ∈ s, Commute (ρ x) v) → Commute a v := by
  induction h using Subring.closure_induction with
  | mem _ m =>
    obtain ⟨x, rfl⟩ | m := m
    exacts [(eventually_ge_atTop {x}).mono fun s l v _ c => c x (by simpa using l), .of_forall fun _ _ h _ => h _ m]
  | zero | one => simp
  | add _ _ _ _ h k => exact (h.and k).mono fun _ h v a b => (h.1 v a b).add_left (h.2 v a b)
  | neg _ _ h => simpa using h
  | mul _ _ _ _ h k => exact (h.and k).mono fun _ h v a b => (h.1 v a b).mul_left (h.2 v a b)

theorem formulas_graph (h : a ∈ words ρ 𝔞) : formulas ρ 𝔞 a.graph := (words_commute h).mono fun _ h v a b => Leibniz.kept_graph (h v a b)

theorem img_finsetSup {α : Type} (E : Finset α) (X : α → N.Sub Unit) : img a (E.sup X) = E.sup fun i => img a (X i) := by
  induction E using Finset.cons_induction <;> simp [*, Tuples.img_sup]

variable [Ranked N]

theorem exists_finset_excess_sup_le (pos : 0 < δ) : ∃ n, ∀ {α : Type} (X : α → N.Sub Unit), ∃ E : Finset α, #E ≤ n ∧ ∀ a, exc (X a) (E.sup X) ≤ δ := by
  classical
  refine (exists_lt_nsmul pos 1).imp fun n l α X => ?_
  by_contra! h
  have : ∀ t ≤ n, ∃ E : Finset α, #E ≤ t ∧ t • δ ≤ rk (E.sup X) := fun t => by
    induction t with
    | zero => simp
    | succ t k =>
      intro l
      obtain ⟨E, a, b⟩ := k (by lia)
      obtain ⟨x, c⟩ := h E (by lia)
      exact ⟨insert x E, (card_insert_le ..).trans (by lia), by rw [sup_insert, succ_nsmul]; rw [exc] at c; linarith⟩
  obtain ⟨E, -, k⟩ := this n le_rfl
  exact l.not_ge (k.trans (rk_le_one _))

theorem exists_commutant (𝔞 : Set (Op N)) : ∃ (N' : Lin) (_ : Ranked N') (j : Op N' ≃+* Subring.centralizer 𝔞), ∀ x, ‖(j x).1‖ = ‖x‖ := by
  let P : Class N := ⟨fun X => ∀ a ∈ 𝔞, kept a X, by simp, fun h k a m => (kept a).inf (h a m) (k a m), fun h a m => (kept a).map (h a m),
    fun h a m => (kept a).comap (h a m)⟩
  have mem (x) : Op.mapHom P.incl x ∈ Subring.centralizer 𝔞 := fun a m => Op.ext fun v => by
    have : kept a (x.map P.incl).graph := Op.graph_map _ x ▸ P.incl_mem x.graph a m
    exact (Leibniz.mem_graph.1 (this (Sum.elim (fun _ => v) fun _ => x.map P.incl v) (Leibniz.mem_graph.2 rfl))).symm
  have inj {ι : Type} [Finite ι] {X Y : P.lin.Sub ι} (e : P.incl X = P.incl Y) : X = Y := le_antisymm (fun _ m => e.le m) fun _ m => e.ge m
  refine ⟨P.lin, inferInstance, .ofBijective ((Op.mapHom P.incl).codRestrict _ mem)
    ⟨fun x y e => Op.graph_inj.1 (inj ((Op.graph_map ..).symm.trans (congr(($e).1.graph).trans (Op.graph_map ..)))), fun y => ?_⟩,
    fun x => (congrArg rk (Op.range_map _)).trans (P.emb.rk_eq _)⟩
  obtain ⟨Γ, e⟩ : ∃ Γ, P.incl Γ = y.1.graph := ⟨P.toLin _ fun a m => Leibniz.kept_graph (y.2 a m).symm, rfl⟩
  obtain ⟨x, rfl⟩ := (Op.exists_graph (Γ := Γ)).2 ⟨inj (by rw [Hom.map_map, e]; simp), inj (by rw [Hom.map_comap, e]; simp)⟩
  exact ⟨x, Subtype.ext (Op.graph_inj.1 ((Op.graph_map ..).trans e))⟩

variable (central : ∀ x, ρ x ∈ Subring.centralizer 𝔞)
include central

omit [Ranked N] in
theorem words_le : words ρ 𝔞 ≤ wilds ρ := Subring.closure_le.2 <| Set.union_subset (Set.range_subset_iff.2 (act_mem_wilds ρ)) fun a m =>
  mem_wilds.2 ⟨∅, by simp, mem_wild.2 fun x _ => (central x a m).symm⟩

theorem follows_wild {𝓛 : AddSubgroup (Op N)} (t : T.Countable) (c : U.Countable) (d : Disjoint U T) (m : w ∈ wild ρ U) (hw : w ∈ Subring.centralizer 𝔞)
    (hb : b ∈ words ρ 𝔞) (mem : ∀ x : lying R Tᶜ, a * ρ x * b ∈ 𝓛) : Follows 𝓛 (formulas ρ 𝔞) (a * w * b) := fun δ pos => by
  classical
  refine (exists_finset_excess_sup_le (N := N) pos).imp fun n h K k => ?_
  obtain ⟨E, few, span⟩ := h fun x : lying R Tᶜ => img (ρ x * b) K
  obtain ⟨s, keeps⟩ := Eventually.exists (sup_img_mem (fun x : lying R Tᶜ => formulas_graph (mul_mem (act_mem_words x.1) hb)) k E)
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 s.countable_toSet
  obtain ⟨S, cS, l⟩ := exists_lies x
  obtain ⟨g, fix, off⟩ := Site.exists_move_off t cS c d.symm
  obtain ⟨_, ⟨u, rfl⟩, o, swap⟩ := OpField.swaps g T x t fix
  replace keeps := keeps (ρ ↑u⁻¹ * w * ρ u) (mul_mem (mul_mem (central _) hw) (central _)) fun _ j => by
    obtain ⟨i, rfl⟩ := all j
    exact Eq.symm ((((SemiconjBy.units_inv_symm_left (swap i)).map ρ).mul_left (wild_commute m ((l.apply i).image g) off).symm).mul_left (SemiconjBy.map (swap i) ρ))
  refine ⟨E.image fun x => ⟨_, mem (⟨u, o⟩ * x)⟩, card_image_le.trans few,
    le_trans (excess_mono₃ ?_ ?_) ((Tuples.Stable.exc_img_img_le (a * ρ u * (ρ ↑u⁻¹ * w * ρ u)) ..).trans (span ⟨_, Leibniz.lies_inv o⟩))⟩
  · have this (y) : ρ u * (ρ ↑u⁻¹ * y) = y := by rw [← mul_assoc, ← map_mul]; simp
    simp only [← img_mul, mul_assoc, this, le_rfl]
  rw [img_mul]
  refine (Tuples.img_mono (img_le_iff.2 fun v m => mem_pre.2 (keeps v m))).trans ?_
  simp only [img_finsetSup, sup_image, Function.comp_def, ← img_mul, Subring.coe_mul, map_mul, mul_assoc, le_rfl]

theorem exists_general_words {T U : ι → Set Site} (t : ∀ l, (T l).Countable) (c : ∀ l, (U l).Countable) (d : ∀ l, Disjoint (U l) (T l)) {a b w : ι → Op N}
    (m : ∀ l, w l ∈ wild ρ (U l)) (hw : ∀ l, w l ∈ Subring.centralizer 𝔞) (ha : ∀ l, a l ∈ words ρ 𝔞) (hb : ∀ l, b l ∈ words ρ 𝔞) (pos : 0 < ε) :
    ∃ x : ι → R, (∀ l, Lies (T l)ᶜ (x l)) ∧ ‖∑ l, a l * w l * b l‖ ≤ ‖∑ l, a l * ρ (x l) * b l‖ + ε := by
  classical
  let Λ : (∀ l, lying R (T l)ᶜ) →+ Op N := .mk' (fun x => ∑ l, a l * ρ (x l) * b l) (by simp [mul_add, add_mul, sum_add_distrib])
  have mem : ∀ M : Λ.range, M.1 ∈ words ρ 𝔞 := by rintro ⟨_, x, rfl⟩; exact sum_mem fun l _ => mul_mem (mul_mem (ha l) (act_mem_words _)) (hb l)
  have : Follows Λ.range (formulas ρ 𝔞) (∑ l, a l * w l * b l) := sum_induction _ _ (fun _ _ => .add) .zero fun l _ =>
    follows_wild central (t l) (c l) (d l) (m l) (hw l) (hb l) fun x => ⟨Pi.single l x, (Fintype.sum_eq_single l fun k n => by simp [n]).trans (by simp)⟩
  obtain ⟨⟨_, x, rfl⟩, h⟩ := this.norm_le (fun M => formulas_graph (mem M)) (fun μ _ _ X => by
    obtain ⟨S, s, hX, h⟩ := Site.exists_large ((eventually_all.2 fun p : μ × μ => show ∀ᶠ S in Site.large, (X p.1 p.2).1 ∈ wild ρ S from words_le central (mem _)).and
      (eventually_all.2 fun l => (Site.eventually_subset (t l)).and (words_le central (ha l))))
    obtain ⟨E, V, u, -, off, o⟩ := exists_units μ R s
    choose x e using fun p q => (X p q).2
    refine ⟨⟨_, fun l => ∑ p, ∑ q, ⟨E p q, (o p q).mono (off.mono_left (h l).1).subset_compl_left⟩ * x p q l, ?_⟩,
      le_rk_null (u.map ρ) fun i j p q => wild_commute (hX (p, q)) (o i j) off⟩
    simp [← e, Λ, mul_sum, sum_mul, mul_assoc, fun l p q => (wild_commute (h l).2 (o p q) off).left_comm]
    rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm) pos
  exact ⟨(x ·), fun l => (x l).2, h⟩

variable [IsHard (lin R)]

theorem hall_commute_words (c : S.Countable) {φ a b : κ → Op N} (m : ∀ k, φ k ∈ wild ρ S) (hφ : ∀ k, φ k ∈ Subring.centralizer 𝔞) {z : ι → R}
    (comm : ∀ k l, Commute (ρ (z l)) (φ k)) (ha : ∀ k, a k ∈ words ρ 𝔞) (hb : ∀ k, b k ∈ words ρ 𝔞) (pos : 0 < ε) :
    ∃ ψ : κ → R, (∀ k l, ‖ψ k * z l - z l * ψ k‖ ≤ ε) ∧ ‖∑ k, a k * φ k * b k‖ ≤ ‖∑ k, a k * ρ (ψ k) * b k‖ + ε := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (Fintype.card κ + 1)
  obtain ⟨N', _, j, iso⟩ := exists_commutant 𝔞
  let σ := ρ.comp (ofOp R).toRingHom
  let σ' := j.symm.toRingHom.comp (σ.codRestrict _ fun _ => central _)
  have iff (x v) : Commute (σ' x) v ↔ Commute (σ x) (j v) := by rw [commute_iff_eq, ← j.injective.eq_iff, Subtype.ext_iff]; simp [σ', commute_iff_eq]
  have le : words ρ 𝔞 ≤ words σ 𝔞 := Subring.closure_mono (Set.union_subset_union_left _ (Set.range_subset_iff.2 fun x => ⟨toOp R x, by simp [σ]⟩))
  have this (k) := Leibniz.splits_op (ρ := σ') (φ := j.symm ⟨_, hφ k⟩) (y := fun l => toOp R (z l)) c
    (mem_wild.2 fun x o => by simpa [iff] using! mem_wild.1 (m k) _ ((ofOp R).lies_iff.2 o)) (by simpa [iff, σ] using comm k) η0
  choose U T μ _ p q w u t d mem near comm using this
  obtain ⟨x, o, large⟩ := exists_general_words (ι := Σ k, μ k) (ρ := σ) (fun _ => central _) (t ·.1) (u ·.1) (d ·.1) (w := fun l => j (w l.1 l.2))
    (fun l => mem_wild.2 fun x o => (iff ..).1 (mem_wild.1 (mem _ _) x o)) (fun _ => Subtype.prop _)
    (fun l => mul_mem (le (ha l.1)) (act_mem_words (p l.1 l.2))) (fun l => mul_mem (act_mem_words (q l.1 l.2)) (le (hb l.1))) η0
  have : 0 ≤ Fintype.card κ * η := by positivity
  refine ⟨fun k => ofOp R (∑ i, p k i * x ⟨k, i⟩ * q k i), fun k l =>
    le_trans (by simp) (((ofOp R).rank_map _).trans_le ((comm k _ (fun i => o ⟨k, i⟩) l).trans (by linarith))), ?_⟩
  have := (IsRank.add_le _ _).trans (add_le_add (IsRank.sum_le_card fun k => (IsRank.mid (a k) _ (b k)).trans ((iso _).trans_le (near k))) large)
  simp [σ', σ, Fintype.sum_sigma, mul_sub, sub_mul, mul_sum, sum_mul, mul_assoc] at this ⊢; linarith

theorem hall_hom_words {φ φ' a b : κ → Op N} (m : ∀ k, φ k ∈ wilds ρ ⊓ .centralizer 𝔞) (m' : ∀ k, φ' k ∈ wilds ρ ⊓ .centralizer 𝔞) {x y : κ → ι → R}
    (hom : ∀ k l, φ k * ρ (y k l) = ρ (x k l) * φ' k) (ha : ∀ k, a k ∈ words ρ 𝔞) (hb : ∀ k, b k ∈ words ρ 𝔞) (pos : 0 < ε) :
    ∃ ψ ψ' : κ → R, (∀ k l, ‖ψ k * y k l - x k l * ψ' k‖ ≤ ε) ∧ ‖∑ k, a k * φ k * b k‖ ≤ ‖∑ k, a k * ρ (ψ k) * b k‖ + ε := by
  classical
  obtain ⟨U, cU, lies⟩ := exists_lies (x, y)
  simp only [lies_prod, lies_pi] at lies
  obtain ⟨S, c, sub, h⟩ := Site.exists_large ((Site.eventually_subset cU).and (eventually_all.2 fun k =>
    Eventually.and (Eventually.and (m k).1 (m' k).1) (Eventually.and (words_le central (ha k)) (words_le central (hb k)))))
  obtain ⟨E, T, u, t, off, o⟩ := exists_units (Option (κ × Fin 4)) R c
  have cw {w} (m : w ∈ wild ρ S) (i j) := wild_commute m (o i j) off
  have cU {x : R} (l : Lies U x) (i j) := ((o i j).apart (l.mono sub) off.symm).commute
  have wE (i j) : ρ (E i j) ∈ wild ρ (S ∪ T) := wild_of_lies ((o ..).mono (by simp))
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt pos (Fintype.card (Option (κ × Fin 4)))
  obtain ⟨ψ, comm, large⟩ := hall_commute_words central (c.union t)
    (φ := fun k => ρ (E (some (k, 3)) (some (k, 1))) * φ k + ρ (E (some (k, 2)) (some (k, 0))) * φ' k)
    (fun k => add_mem (mul_mem (wE _ _) (wild_mono (h k).1.1 (by simp))) (mul_mem (wE _ _) (wild_mono (h k).1.2 (by simp))))
    (fun k => add_mem (mul_mem (central _) (m k).2) (mul_mem (central _) (m' k).2))
    (z := fun p : κ × ι => E (some (p.1, 3)) (some (p.1, 2)) * x p.1 p.2 + E (some (p.1, 1)) (some (p.1, 0)) * y p.1 p.2) (fun k ⟨j, l⟩ => by
      simp [Commute, SemiconjBy, mul_add, add_mul, mul_assoc, ← (cw (h k).1.1 _ _).left_comm, ← (cw (h k).1.2 _ _).left_comm,
        ← ((cU (lies.1 j l) _ _).map ρ).left_comm, ← ((cU (lies.2 j l) _ _).map ρ).left_comm, (u.map ρ).mul', eq_comm (a := k)]
      split <;> simp [*])
    (fun k => mul_mem (act_mem_words (E none (some (k, 3)))) (ha k)) (fun k => mul_mem (act_mem_words (E (some (k, 1)) none)) (hb k)) η0
  refine ⟨fun k => entry E (some (k, 3)) (some (k, 1)) (ψ k), fun k => entry E (some (k, 2)) (some (k, 0)) (ψ k), fun k l => ?_, ?_⟩
  · have : ‖entry E (some (k, 3)) (some (k, 0)) _‖ ≤ ε := (IsRank.sum_le_card fun _ => (IsRank.mid ..).trans (comm k (k, l))).trans small.le
    simpa [mul_add, add_mul, u.entry_mul (cU (lies.1 k l)), u.entry_mul (cU (lies.2 k l)), u.entry_mul' (cU (lies.1 k l)), u.entry_mul' (cU (lies.2 k l))] using this
  have corner (v : κ → Op N) (c : ∀ k i j, Commute (ρ (E i j)) (v k)) := (u.map ρ).norm_corner (x := ∑ k, a k * v k * b k)
    (fun i j => .sum_right _ _ _ fun k _ => ((cw (h k).2.1 i j).mul_right (c k i j)).mul_right (cw (h k).2.2 i j)) none
  rw [← corner _ fun k => cw (h k).1.1, ← corner _ fun k i j => (u.commute ..).map ρ]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left large (Nat.cast_nonneg _)).trans ((mul_add ..).trans_le (add_le_add (le_of_eq ?_) small.le)))
  · simp [mul_sum, mul_assoc, fun k i j => (cw (h k).2.1 i j).symm.left_comm, fun k i j => (cw (h k).1.1 i j).symm.left_comm,
      fun k i j => (cw (h k).1.2 i j).symm.left_comm, mul_add, (u.map ρ).mul']
  rw [mul_sum]; congr! 3 with k
  simp only [mul_assoc, (cw (h k).2.1 _ _).left_comm]; congr 1
  simp only [← mul_assoc, ← map_mul, u.mul_entry]

end FormsAsCovers.Hall.Angles
