import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.FlatProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ThickPoint
import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Seeds Filter
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span subset_span span_le)
open scoped ENNReal Pointwise

theorem exists_tiny {K Φ M : Type} [OpField K] [OpField Φ] [Consts K Φ] [Serves K Φ] [AddCommGroup M] [Module Φᵐᵒᵖ M] (L : Finset M) (W : Submodule Φᵐᵒᵖ M) {p : Φ} (z : p ≠ 0) :
    ∃ (m : ℕ) (w : Fin m → L) (c : Fin m → K), m * ‖p‖ₑ ≤ Rk (span Φᵐᵒᵖ (range fun l => op p • op (emb K Φ (c l)) • (w l).1)) W ∧
      Rk (span Φᵐᵒᵖ (L : Set M)) W ≤ (m + L.card) * ‖p‖ₑ := by
  by_contra! no
  have upper {m} (u : Fin m → M) : Rk (span Φᵐᵒᵖ (range (op p • u ·))) W ≤ m * ‖p‖ₑ := by
    grw [Submodule.span_range_eq_iSup, Rk.iSup_le_sum, Finset.sum_le_card_nsmul _ _ ‖p‖ₑ fun l _ => ?_]
    · simp
    obtain ⟨π, -, k⟩ := exists_functional (op p • u l) W
    grw [k, map_smul, op_smul_eq_mul, rank_mul_le_right, ofReal_norm]
  have all (m : ℕ) : ∃ (w : Fin m → L) (c : Fin m → K), m * ‖p‖ₑ ≤ Rk (span Φᵐᵒᵖ (range fun l => op p • op (emb K Φ (c l)) • (w l).1)) W := by
    induction m with
    | zero => exact ⟨Fin.elim0, 0, by simp⟩
    | succ m i =>
      obtain ⟨w, c, h⟩ := i
      have big := no m w c h
      specialize upper fun l => op (emb K Φ (c l)) • (w l).1
      set Y := span Φᵐᵒᵖ (range fun l => op p • op (emb K Φ (c l)) • (w l).1)
      obtain ⟨v, k⟩ : ∃ v : L, ‖p‖ₑ < Rk (Φᵐᵒᵖ ∙ v.1) (Y ⊔ W) := by
        contrapose! big
        grw [Rk.triangle _ (Y ⊔ W), Rk.sup_self, upper, ← Subtype.range_coe (s := (L : Set M)), Submodule.span_range_eq_iSup, Rk.iSup_le_sum]
        exact (add_le_add_left (Finset.sum_le_sum fun v _ => big v) _).trans (by simp [add_mul, add_comm])
      obtain ⟨π, ker, l⟩ := exists_functional v.1 (Y ⊔ W)
      obtain ⟨γ, e⟩ := exists_rank_mul_const K (π v) p
      rw [min_eq_right (by simpa [enorm_le_iff_norm_le] using k.le.trans l)] at e
      refine ⟨Fin.cons v w, Fin.cons γ c, le_trans ?_ (Rk.mono_left (X := Y ⊔ Φᵐᵒᵖ ∙ op p • op (emb K Φ γ) • v.1) (sup_le
        (Submodule.span_mono (range_subset_iff.2 fun l => ⟨l.succ, rfl⟩)) (Submodule.span_mono (singleton_subset_iff.2 ⟨0, rfl⟩))))⟩
      grw [Rk.sup_left, ← h, ker, ← Rk.map_bot, Submodule.map_span, image_singleton, Nat.cast_succ, add_one_mul]
      gcongr; rw [← ofReal_norm, ← e]; simp only [map_smul]; exact (Rk_img (π v * emb K Φ γ * p)).ge
  obtain ⟨m, l⟩ := ENNReal.exists_nat_mul_gt (enorm_ne_zero.2 z) (Rk_ne_top (Submodule.fg_span (R := Φᵐᵒᵖ) L.finite_toSet) W)
  obtain ⟨w, c, h⟩ := all m
  exact l.not_ge (h.trans (Rk.mono_left (span_le.2 (range_subset_iff.2 fun l => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (subset_span (w l).2))))))

namespace Pairing
variable {P K : Type} [Divisors P] {d : ℕ} {X : Model P d} {S : Pairing X} [OpField K] [Consts K S.Φ] [Serves K S.Φ] {D : P → ℝ} {A T : Set Site} {V : Set S.U}

variable (S A) in
structure Basis (L : Set S.U) (W : Submodule S.Φᵐᵒᵖ S.U) where
  (n m : ℕ)
  E : Fin (n + 1) → Fin (n + 1) → S.Φ
  u : Fin m → S.U
  units : Hall.IsUnits E
  const (i j) : E i j ∈ S.consts
  mem (l) : u l ∈ L
  commute {s} (i j) : Lies A s → Commute (E i j) (S.onSeed s)
  y_smul {s} (l) : Lies A s → S.y s • u l = op (S.onSeed s) • u l
  le : m / (n + 1) ≤ Rk (span S.Φᵐᵒᵖ (range (op (E 0 0) • u ·))) W

theorem IsPlain.exists_basis (h : S.IsPlain K V) (free : S.IsFree) (sub : A ⊆ range even) (count : T.Countable) (off : T ⊆ Aᶜ) {g N : Set S.E} (fin : g.Finite)
    (lies : ∀ f ∈ g ∪ N, Lies T f) (cv : IsConvex D) {ε : ℝ≥0∞} (pos : ε ≠ 0) :
    ∃ b : S.Basis A (g • S.lat D) (S.ideal N), Rk (S.image g (S.gen D)) (S.ideal N) ≤ b.m / (b.n + 1) + ε := by
  classical
  have half := (ENNReal.half_pos pos).ne'
  have dense : Rk (S.image g (S.gen D)) (span _ (g • S.part (secs X D ∩ {a | Lies (range odd) a}) V)) = 0 :=
    Rk.iSup_eq_zero.2 fun f => Rk.iSup_eq_zero.2 fun m => nonpos_iff_eq_zero.1 ((Rk.anti_right ((Submodule.map_span_le ..).2 fun _ x => subset_span (Set.smul_mem_smul m x))).trans
      ((Rk.map_le (S.act f) ..).trans (h.fresh (fun _ f => (exists_move_on odd f.countable).imp fun _ e a m => by rw [← e a m]; exact lies_range_odd_oddEmbedding a) (free.finite cv)).le))
  have into : g • S.part (secs X D ∩ {a | Lies (range odd) a}) V ⊆ g • S.lat D := smul_subset_smul_left (image2_subset inter_subset_left h.subset_seed)
  have := fin.fintype
  obtain ⟨Y, le, fg, near⟩ := Rk.exists_fg_near (X := span S.Φᵐᵒᵖ (g • S.part (secs X D ∩ {a | Lies (range odd) a}) V)) (Y := ⊥) (ne_top_of_le_ne_top
    (ENNReal.sum_ne_top.2 fun _ _ => (Rk.map_bot ..).trans_ne (free.ne_top cv _)) ((Rk.mono_left (span_le.2 (into.trans (smul_subset_iff.2 fun f m u x =>
      Submodule.mem_iSup_of_mem (p := fun f : g => (S.gen D).map (S.act f)) ⟨f, m⟩ ⟨u, lat_subset x, rfl⟩)))).trans (Rk.iSup_le_sum (fun f : g => (S.gen D).map (S.act f)) ⊥))) half
  obtain ⟨L, mem, le⟩ := fg.elim fun s e => (Submodule.subset_span_finite_of_subset_span (span_le.1 (e ▸ le))).imp fun _ => And.imp_right fun k => e ▸ span_le.2 k
  obtain ⟨n, small⟩ := (((ENNReal.Tendsto.const_mul (a := L.card) ENNReal.tendsto_inv_nat_nhds_zero (by simp)).comp (tendsto_add_atTop_nat 1)).eventually_le_const
    (u := ε / 2) (by simpa)).exists
  obtain ⟨E, mul, one, rank⟩ := exists_matrix_units K (Fin (n + 1))
  have size : ‖emb K S.Φ (E 0 0)‖ₑ = (n + 1 : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm, OpHom.rank_map, rank]; simp [ENNReal.ofReal_inv_of_pos n.cast_add_one_pos, ENNReal.ofReal_add]
  obtain ⟨m, w, c, low, high⟩ := exists_tiny (K := K) L (S.ideal N) (p := emb K S.Φ (E 0 0)) (enorm_ne_zero.1 (by simp [size]))
  choose f mf _ part e using fun l => mem (w l).2
  choose a ma v mv e' using part
  obtain ⟨U, cU, on⟩ := exists_lies (E, c)
  obtain ⟨T', odds, cT, at'⟩ := (lies_pi.2 fun l => (ma l).2).exists_countable
  have room : range odd ⊆ Aᶜ := (disjoint_halves.mono_left sub).subset_compl_left
  obtain ⟨γ, fix, out⟩ := Near.Diagonal.exists_into (S := Aᶜ) (count.union cT) ((cU.preimage even.injective).preimage even.injective) (union_subset off (odds.trans room))
    ((Rule.infinite_odd (count.union cT)).mono (sdiff_subset_sdiff_left room))
  have commute {s} (l : Lies A s) {c : K} (k : Lies U c) : Commute (emb K S.Φ (spare (spare γ) • c)) (S.onSeed s) := by
    refine (((emb K S.Φ).lies_iff.2 (k.image _)).apart (lies_move even (lies_move even (S.ι.lies_iff.2 l))) (disjoint_left.2 ?_)).commute
    rintro _ ⟨x, i, rfl⟩ ⟨_, ⟨y, j, rfl⟩, e⟩
    obtain rfl : even (even (γ⁻¹ y)) = x := (spare (spare γ)).injective (by simpa)
    exact out ⟨_, i, rfl⟩ (by simpa)
  have eq (l) : (w l).1 = (f l * S.x (a l)) • v l := by rw [← e, ← e', mul_smul]
  have fixed (l) : Lies (T ∪ T') (f l * S.x (a l)) := (lying S.E _).mul_mem ((lies _ (.inl (mf l))).mono (by simp)) (S.x.lies_iff.2 ((at'.apply l).mono (by simp)))
  refine ⟨⟨n, m, fun i j => emb K S.Φ (spare (spare γ) • E i j), fun l => op (emb K S.Φ (spare (spare γ) • c l)) • (w l).1,
    Hall.IsUnits.map ⟨mul, one⟩ ((emb K S.Φ).toRingHom.comp (MulSemiringAction.toRingHom 𝔖 K _)), fun _ _ => h.emb_mem _, fun l => ?_,
    fun i j l => commute l (((lies_prod.1 on).1.apply i).apply j), fun {s} l k => ?_, ?_⟩, ?_⟩
  · exact ⟨_, mf l, _, ⟨_, (ma l).1, _, h.seed.ge ⟨_, h.emb_mem (spare (spare γ) • c l), _, mv l, rfl⟩, rfl⟩, by simp only [eq, ← mul_smul, smul_comm (f l * _)]⟩
  · rw [smul_comm, eq, ← mul_smul (S.y s), (commute_of_lies (S.y.lies_iff.2 k) ((fixed l).mono (union_subset off (odds.trans room)))).eq, mul_smul, h.y_smul s _ (mv l),
      smul_comm (f l * _), smul_smul, smul_smul (op _), (commute k ((lies_prod.1 on).2.apply l)).op.eq]
  · obtain ⟨τ, turn, -, le⟩ := h.exists_turn γ⁻¹
    have back : ∀ s ∈ T ∪ T', γ⁻¹ s = s := fun s m => Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm
    refine le_trans ?_ (le _ N)
    rw [EqOn.image_eq_self (s := N) fun f m => ((lies f (.inr m)).mono (by simp)).fixed back, ← range_comp', div_eq_mul_inv, ← size]
    convert low using 5 with l
    rw [eq, smul_smul, ← MulOpposite.op_mul, turn _ _ _ (mv l), (fixed l).fixed back]
    simp only [map_smul, smul_mul', map_inv, inv_smul_smul, MulOpposite.op_mul, mul_smul]
  · rw [sup_bot_eq] at near
    dsimp only
    grw [Rk.triangle _ (span _ _), dense, Rk.triangle _ Y, near, le, high, size, zero_add, add_mul, show L.card * (n + 1 : ℝ≥0∞)⁻¹ ≤ ε / 2 by simpa using small,
      add_left_comm, ENNReal.add_halves]; rfl

end Pairing

end FormsAsCovers.Summit.Diagonal
