import Gln.GaussianModel.FiniteCovers.ApproximateModules.SubmoduleSpace
import Gln.GaussianModel.FiniteCovers.ApproximateModules.SumsAndIntersections
import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Chains

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.Spectrum Set Equiv Filter MeasureTheory
open GaussianFoundations.Nullstellensatz.Imaginaries (Hide)
open GaussianFoundations.Nullstellensatz.Imaginaries.Hide (out out_perm)

variable {F : Lin} [Tensor F] {J κ β : Type} [MeasurableSpace β] {R T : Set Site} {A : J → F.Sub Unit}

structure Climbs {α : Type*} [Preorder α] [OrderBot α] (X : ℕ → α) (n : ℕ) (B : α) : Prop where
  mono : Monotone X
  bot : X 0 = ⊥
  top : ∀ a ≥ n, X a = B

theorem exists_climbs {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Fintype κ] {G : κ → α → α → ℝ} {d : κ → α → ℝ} (c : ∀ k, Cuts (G k))
    (h : ∀ k, IsMean (G k) (d k)) {B s} (l : ∑ k, d k B < s) : ∃ X n, Climbs X n B ∧ ∑ a ∈ .range n, ∑ k, G k (X a) (X (a + 1)) < s := by
  let S (B) := {r | ∃ X n, Climbs X n B ∧ ∑ a ∈ .range n, ∑ k, G k (X a) (X (a + 1)) = r}
  have zero : 0 ∈ S ⊥ := ⟨⊥, 0, ⟨monotone_const, rfl, fun _ _ => rfl⟩, rfl⟩
  have step {A B r} (l : A ≤ B) : r ∈ S A → r + ∑ k, G k A B ∈ S B := by
    rintro ⟨X, n, x, rfl⟩
    refine ⟨fun a => if a ≤ n then X a else B, n + 1, ⟨fun a b k => ?_, by simp [x.bot], by grind⟩, ?_⟩
    · split_ifs with u
      exacts [x.mono k, (x.mono u).trans (x.top n le_rfl ▸ l), by omega, le_rfl]
    · rw [Finset.sum_range_succ]; congr 1
      exacts [Finset.sum_congr rfl (by grind), by simp [x.top n le_rfl]]
  have ne (B) : (S B).Nonempty := ⟨_, step bot_le zero⟩
  have bd (B) : BddBelow (S B) := ⟨0, fun _ ⟨_, _, x, e⟩ => e ▸ Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun k _ => (c k).nonneg (x.mono a.le_succ)⟩
  have := IsMean.sum (e := fun A B => sInf (S B) - sInf (S A) - (∑ k, d k B - ∑ k, d k A)) c h .univ (fun _ _ _ _ _ => by linarith) (fun A B l => by
    have := le_csInf (ne A) fun r m => sub_le_iff_le_add.2 (csInf_le (bd B) (step l m))
    simp only [Finset.sum_sub_distrib]; linarith) (bot_le (a := B))
  simp only [(h _).bot, Finset.sum_const_zero] at this
  obtain ⟨_, ⟨X, n, x, rfl⟩, k⟩ := exists_lt_of_csInf_lt (b := s) (ne B) (by linarith [csInf_le (bd ⊥) zero])
  exact ⟨X, n, x, k⟩

variable (R T A) in
structure Eigen where
  Ξ : Type
  [space : MeasurableSpace Ξ]
  U : Label F Ξ
  θ : J → J → Ξ → ℝ
  measurable (p q) : Measurable (θ p q)
  lies : U.In (On R)
  submod (V) : Submod T A (U V)
  point (p q s x) : 0 ≤ θ p q x ∧ θ p q x = θ q p x ∧ θ p q x + θ q s x ≤ rk (A q) + θ p s x
  mem {P : Class F} {p q} : P.Closed → (∀ ⦃ι : Type⦄ [Finite ι] (g) ⦃X : F.Sub ι⦄, (∀ s ∈ R, g s = s) → P X → P (perm g X)) →
    P (A p) → P (A q) → (U.map _ (measurable p q)).In P
  move {g : Perm Site} {p q p' q'} : (∀ s ∉ R, g s = s) → perm g (A p) = A p' → perm g (A q) = A q' →
    (U.map _ (measurable p q)).image (perm g) = U.map _ (measurable p' q')
  le {κ : Type} [Fintype κ] (p q : κ → J) {X' X c} : Submod T A X' → Submod T A X → X' ≤ X → X ≤ U {x | ∑ k, θ (p k) (q k) x ≤ c} →
    ∑ k, meet (A (p k)) (A (q k)) X' X ≤ c * (rk X - rk X')
  chain {κ : Type} [Fintype κ] (p q : κ → J) {B c s} : Submod T A B → On R B → B ≠ ⊥ → s < c * (rk B - rk (B ⊓ U {x | ∑ k, θ (p k) (q k) x < c})) →
    ∃ X n, Climbs X n B ∧ (∀ a, Submod T A (X a)) ∧ s < ∑ a ∈ .range n, ∑ k, meet (A (p k)) (A (q k)) (X a) (X (a + 1))

attribute [instance] Eigen.space
attribute [fun_prop] Eigen.measurable

theorem Members.eigen [Complete F] (h : Members R T A) (pk : (⊤ : SubField F).HasPackings) : Nonempty (Eigen R T A) := by
  obtain ⟨u, rfl⟩ := exists_range_eq h.space
  obtain ⟨Y, rfl⟩ : ∃ Y : J → (Hide u F).Sub Unit, (fun a => out (Y a)) = A := ⟨(by unfold Hide; exact A), by with_unfolding_all rfl⟩
  obtain ⟨L, _, _, σ, i, y, sc, free, e, sub⟩ := h.exists_space pk
  obtain rfl := funext e
  have s (p q) := isLevelFunctionOf_theta_specFlag (free p) (free q)
  have lies : ((stone L).image (out.comp σ.toEmb)).In (On (range u)ᶜ) := fun V => by simpa using on_hide.1 (σ.on (stone_on V))
  have piece {X' X : L.Sub Unit} (x' : On Tᶜ (out (σ X'))) (x : On Tᶜ (out (σ X))) (l : X' ≤ X) (p q) :
      meet (out (σ (y p))) (out (σ (y q))) (out (σ X')) (out (σ X)) = (rk (y p) + rk (y q)) * (rk X - rk X') - onPiece (y p) (y q) X' X := by
    have ind {X : L.Sub Unit} (x : On Tᶜ (out (σ X))) (a) : Indep (y a) X := (h.indep_hide x a).imp fun _ => .imp σ.on_iff.1 σ.on_iff.1
    have := ind x; have := ind x'
    have k := rk_sup_add_inf (on (out (σ X')) (out (σ X)) (out (σ (y p)))) (on (out (σ X')) (out (σ X)) (out (σ (y q))))
    simp only [h.rk_on ((sub _).2 ⟨x', _, rfl⟩) ((sub _).2 ⟨x, _, rfl⟩) (by simpa)] at k
    rw [onPiece_of_indep (by indep), exc, sup_sup_distrib_right]
    simp only [meet, on, ← Hom.map_inf, ← Hom.map_sup, Emb.rk_eq] at k ⊢; linarith
  have int (S : Subquot L Unit) (p q) : Integrable (fun x => rk (y p) + rk (y q) - theta (y p) (y q) x) (pieceLaw S) ∧
      ∫ x, (rk (y p) + rk (y q) - theta (y p) (y q) x) ∂pieceLaw S =
        (rk (y p) + rk (y q)) * (rk S.top - rk S.bot) - (meanRk (y p) (y q) S.top - meanRk (y p) (y q) S.bot) := by
    have := integrable_stone S (s p q).continuous (s p q).1
    refine ⟨(integrable_const _).sub this, ?_⟩
    rw [integral_sub (integrable_const _) this, (s p q).integral]; simp [meanOn_specFlag (free p) (free q), Subquot.size, mul_comm]
  have m (p q) : Measurable fun x => rk (y p) + rk (y q) - theta (y p) (y q) x := (s p q).1.const_sub _
  refine ⟨⟨Stone L, (stone L).image (out.comp σ.toEmb), _, m, lies, fun V => (sub _).2 ⟨On.compl (lies V) h.disjoint.symm, _, rfl⟩,
    fun p q r x => ?_, fun {P p q} cl inv a b => ?_, fun {g p q p' q'} f a b => ?_, fun {κ} _ p q X' X c x' x l k => ?_, fun {κ} _ p q B c r b o ne l => ?_⟩⟩
  · obtain ⟨Ω, _, _, φ, g, t⟩ := exists_point sc x
    simp only [← t (free _) (free _), Emb.rk_eq, ← g.rk_eq (free _)]
    have := excess_triangle₄ (φ (y p)) (φ (y q)) (φ (y r))
    exact ⟨sub_nonneg.2 (rk_sup_le ..), by rw [sup_comm, add_comm], by unfold exc at this; linarith⟩
  · have := (theta_mem ⟨P.preimage (out.comp σ.toEmb).toHom, cl.preimage _, fun g X x => show P (out (σ _)) by
      rw [σ.map_perm, out_perm]; exact inv _ (via_fix g) x⟩ (free p) (free q) a b).map (f := (rk (y p) + rk (y q) - ·)) (k := by fun_prop)
    rw [Label.map_map] at this; rw [← Label.image_map]; exact this
  · have com (k : Perm Site) : Commute g (k.viaEmbedding u) := Perm.Disjoint.commute fun s => (em' _).imp (f s) (via_fix k s)
    have := theta_eq (Imaginaries.Hide.lift (u := u) ((perm g).comp (out.comp σ.toEmb)) fun k X => by simp [← perm_mul, (com k).eq]) σ
      (free p) (free q) (free p') (free q') (out.eq_iff.1 a.symm) (out.eq_iff.1 b.symm)
    refine Label.ext fun V v => ?_
    have w := (measurable_const_sub (rk (y p) + rk (y q))) v
    have e : rk (y p') = rk (y p) ∧ rk (y q') = rk (y q) := ⟨by simpa using congrArg rk a.symm, by simpa using congrArg rk b.symm⟩
    have := congr(out ($this ((rk (y p) + rk (y q) - ·) ⁻¹' V)))
    simp only [Label.image_apply, Label.map_apply _ w, Label.map_apply _ v, e] at this ⊢; exact this
  · obtain ⟨o', X', rfl⟩ := (sub _).1 x'; obtain ⟨o, X, rfl⟩ := (sub _).1 x
    simp only [Label.image_apply, Emb.comp_apply, Emb.le_iff] at l k
    simp only [piece o' o l, Emb.rk_eq]
    rcases l.eq_or_lt with rfl | lt
    · simpa using Finset.sum_nonneg fun k _ => (cuts (loose (free (p k))) (loose (free (q k)))).nonneg l
    have w := measurableSet_le (Finset.measurable_sum .univ fun k _ => m (p k) (q k)) (measurable_const (a := c))
    have := integral_mono_ae (integrable_finsetSum .univ fun k _ => (int ⟨X', X, lt⟩ (p k) (q k)).1) (integrable_const c)
      ((measureReal_eq_zero_iff).1 <| (measureReal_compl w).trans (by rw [pieceLaw_apply _ w, inf_eq_left.2 k, inf_eq_left.2 (l.trans k)]; simp [Subquot.size]))
    rw [integral_finsetSum _ fun k _ => (int ..).1] at this
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (this.trans (by simp [Subquot.size, mul_comm]))
    rw [(int ..).2]; exact sub_le_sub_left ((isMean (loose (free _)) (loose (free _))).le l) _
  · obtain ⟨oB, B, rfl⟩ := (sub _).1 b
    let S : Subquot L Unit := ⟨⊥, B, Ne.bot_lt (by rintro rfl; simp at ne)⟩
    have w := measurableSet_lt (Finset.measurable_sum .univ fun k _ => m (p k) (q k)) (measurable_const (a := c))
    have := mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => Finset.sum_nonneg fun k _ => by
      obtain ⟨Ω, _, _, φ, g, t⟩ := exists_point sc x
      simpa only [← t (free _) (free _), ← g.rk_eq (free _), sub_nonneg] using rk_sup_le _ _) (integrable_finsetSum .univ fun k _ => (int S (p k) (q k)).1) c
    have k := measureReal_compl (μ := pieceLaw S) w
    simp only [compl_ofPred, not_lt] at k
    rw [integral_finsetSum _ fun k _ => (int ..).1, k, pieceLaw_apply _ w] at this
    simp only [(int ..).2, pieceLaw_univ, S, Subquot.size, bot_inf_eq, rk_bot, sub_zero, (isMean (loose (free _)) (loose (free _))).bot,
      Finset.sum_sub_distrib] at this
    simp only [Label.image_apply, Emb.comp_apply, ← Hom.map_inf, Emb.rk_eq, Finset.sum_sub_distrib] at l
    obtain ⟨X, n, x, lt⟩ := exists_climbs (fun k => cuts (loose (free (p k))) (loose (free (q k)))) (fun k => isMean (loose (free _)) (loose (free _)))
      (lt_sub_comm.1 (l.trans_le this))
    obtain ⟨g, off⟩ := ((eventually_all_finset (.range n)).2 fun a _ => h.far_off (σ (X a))).exists
    have fix : perm g B = B := On.fixed (S := ∅) (σ.on_iff.1 (on_hide.2 (On.inl o))) (by simp)
    have off (a) : On Tᶜ (out (σ (perm g (X a)))) := by
      rcases lt_or_ge a n with l | l
      exacts [by simpa using off a (by simpa), by rwa [x.top a l, fix]]
    refine ⟨fun a => out (σ (perm g (X a))), n, ⟨fun _ _ l => by simpa using x.mono l, by simp [x.bot], fun a l => by rw [x.top a l, fix]⟩,
      fun a => (sub _).2 ⟨off a, _, rfl⟩, ?_⟩
    simp only [fun a => piece (off a) (off (a + 1)) (by simpa using x.mono a.le_succ), onPiece_perm, Emb.rk_eq]
    simp only [Finset.sum_sub_distrib (s := Finset.univ), ← Finset.sum_mul] at lt ⊢
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_range_sub fun a => rk (X a), x.top n le_rfl, x.bot, rk_bot, sub_zero]; linarith

theorem pi_generate : (inferInstance : MeasurableSpace (κ → ℝ)) = .generateFrom (⋃ a, {W | ∃ V, MeasurableSet V ∧ (· a) ⁻¹' V = W}) := by
  rw [← MeasurableSpace.iSup_generateFrom]; simp only [← MeasurableSpace.comap_eq_generateFrom]; rfl

namespace Eigen
variable (e : Eigen R T A) (p q : κ → J) {f : (κ → ℝ) → β} (m : Measurable f)

theorem mem_fun {P : Class F} (cl : P.Closed) (inv : ∀ ⦃ι : Type⦄ [Finite ι] (g) ⦃X : F.Sub ι⦄, (∀ s ∈ R, g s = s) → P X → P (perm g X))
    (a : ∀ k, P (A (p k))) (b : ∀ k, P (A (q k))) : (e.U.map fun x => f fun k => e.θ (p k) (q k) x).In P := by
  have : (e.U.map fun x k => e.θ (p k) (q k) x).In P := Label.in_of_generators _ pi_generate cl fun _ w => by
    obtain ⟨k, V, v, rfl⟩ := mem_iUnion.1 w
    have h {V : Set ℝ} (v : MeasurableSet V) : P ((e.U.map fun x k => e.θ (p k) (q k) x) ((· k) ⁻¹' V)) := by
      have := e.mem cl inv (a k) (b k) V
      rw [Label.map_apply _ v] at this; rwa [Label.map_apply _ (v.preimage (by fun_prop))]
    exact ⟨h v, h v.compl⟩
  simpa using this.map (k := m)

theorem move_fun (p' q' : κ → J) {g : Perm Site} (fix : ∀ s ∉ R, g s = s) (a : ∀ k, perm g (A (p k)) = A (p' k)) (b : ∀ k, perm g (A (q k)) = A (q' k)) :
    (e.U.map fun x => f fun k => e.θ (p k) (q k) x).image (perm g) = e.U.map fun x => f fun k => e.θ (p' k) (q' k) x := by
  have : (e.U.map fun x k => e.θ (p k) (q k) x).image (perm g) = e.U.map fun x k => e.θ (p' k) (q' k) x := Label.ext_of_generators pi_generate fun _ w => by
    obtain ⟨k, V, v, rfl⟩ := mem_iUnion.1 w
    have h {V : Set ℝ} (v : MeasurableSet V) : perm g ((e.U.map fun x k => e.θ (p k) (q k) x) ((· k) ⁻¹' V)) =
        (e.U.map fun x k => e.θ (p' k) (q' k) x) ((· k) ⁻¹' V) := by
      have := congr($(e.move fix (a k) (b k)) V)
      simp only [Label.image_apply, Label.map_apply _ v] at this
      rwa [Label.map_apply _ (v.preimage (by fun_prop)), Label.map_apply _ (v.preimage (by fun_prop))]
    exact ⟨h v, h v.compl⟩
  simpa [← Label.image_map] using congr(($this).map f m)

end Eigen
end FiniteCoverTheory.ApproximateModules
