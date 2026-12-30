import Gln.GaussianModel.AllRanks.Theta.FirstLeg.LawOfLargeNumbers
import Gln.GaussianModel.AllRanks.Theta.ThinCell
noncomputable section
namespace Grand.Theta
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Function
variable {L : Lin} [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {A ψ z : Profile G} {g : G → ℝ} {s δ w : ℝ}

theorem le_integral_of_local {D : Profile G → ℝ} (c : Continuous g) (sup : ∀ β β', D (β ⊔ β') ≤ D β + D β') (ne : A ≠ 0)
    (h : ∀ u ∈ tsupport A, ∃ U ∈ 𝓝 u, ∀ β ≤ A, support β ⊆ U → D β ≤ ∫ u, β u * g u) : D A ≤ ∫ u, A u * g u := by
  suffices ∃ U, IsOpen U ∧ tsupport A ⊆ U ∧ ∀ β ≤ A, tsupport β ⊆ U → D β ≤ ∫ u, β u * g u from this.elim fun U h => h.2.2 A le_rfl h.2.1
  refine IsCompact.induction_on A.hasCompactSupport ⟨∅, by simp, le_rfl, fun β l e => ?_⟩ (fun _ _ l ⟨U, o, a, h⟩ => ⟨U, o, l.trans a, h⟩)
    (fun _ _ ⟨U, o, a, h⟩ ⟨V, o', a', h'⟩ => ⟨U ∪ V, o.union o', Set.union_subset_union a a', fun β l sub => ?_⟩) fun u m =>
      have ⟨U, n, h⟩ := h u m
      ⟨interior U, mem_nhdsWithin_of_mem_nhds (by simpa), _, isOpen_interior, le_rfl, fun β l s => h β l ((subset_tsupport _).trans (s.trans interior_subset))⟩
  · obtain ⟨u, m⟩ := DFunLike.ne_iff.1 ne
    obtain ⟨U, -, h⟩ := h u (subset_tsupport _ m)
    exact h β l ((subset_tsupport _).trans (e.trans (by simp)))
  obtain ⟨χ, zero, one, -⟩ := exists_continuous_zero_one_of_isCompact (IsCompact.diff β.hasCompactSupport o) ((isClosed_tsupport β).sdiff o')
    (Set.disjoint_left.2 fun u a b => (sub a.1).elim a.2 b.2)
  have := β.continuous
  have key (m : ℕ) : m * (D β - ∫ u, β u * g u) ≤ 2 * ∫ u, β u * ‖g u‖ := by
    let r (j : ℕ) (u) : ℝ := max 0 (min 1 ((m + 3) * χ u - (j + 1)))
    have cr (j) : Continuous (r j) := by fun_prop
    have cut (f : G → ℝ) (c : Continuous f) (p : ∀ u, 0 ≤ f u ∧ f u ≤ 1) : ∃ α ≤ A, ⇑α = fun u => β u * f u :=
      ⟨.ofFun _ (fun u => mul_nonneg (β.nonneg u) (p u).1) (by fun_prop) β.hasCompactSupport.mul_right,
        le_trans (fun u => mul_le_of_le_one_right (β.nonneg u) (p u).2) l, rfl⟩
    have step j (lt : j ∈ Finset.range m) : D β - ∫ u, β u * g u ≤ (∫ u, β u * (r j u * g u)) - ∫ u, β u * (r (j + 1) u * g u) := by
      obtain ⟨α, l, e⟩ := cut (r j) (cr j) (by simp [r])
      obtain ⟨α', l', e'⟩ := cut (1 - r (j + 1) ·) (by fun_prop) (by simp [r])
      have lt : (j : ℝ) < m := by simpa using lt
      have j0 := j.cast_nonneg (α := ℝ)
      have h₁ := h α l fun u i => by_contra fun n => by
        rw [e] at i
        have : (j + 1 : ℝ) ≤ (m + 3) * χ u := closure_minimal (t := {u | j + 1 ≤ (m + 3) * χ u}) (fun u => by simp +contextual [r, le_of_lt])
          (isClosed_le (by fun_prop) (by fun_prop)) (tsupport_mul_subset_right i)
        rw [zero ⟨tsupport_mul_subset_left i, n⟩, Pi.zero_apply] at this; linarith
      have h₂ := h' α' l' fun u i => by_contra fun n => by
        rw [e'] at i
        have : (m + 3) * χ u ≤ j + 3 := closure_minimal (t := {u | (m + 3) * χ u ≤ j + 3}) (fun u => by simp [r]; grind)
          (isClosed_le (by fun_prop) (by fun_prop)) (tsupport_mul_subset_right i)
        rw [one ⟨tsupport_mul_subset_left i, n⟩, Pi.one_apply] at this; linarith
      have h₃ := sup α α'
      rw [show α ⊔ α' = β from Divisor.ext fun u => by
        rw [Divisor.sup_apply, e, e', ← mul_max_of_nonneg _ _ (β.nonneg u), show max (r j u) _ = 1 by simp only [r, Nat.cast_succ]; grind, mul_one]] at h₃
      simp only [e, e', mul_assoc, one_sub_mul] at h₁ h₂
      simp only [mul_sub] at h₂
      rw [integral_sub (by exact integrable_smul β c) (by exact integrable_smul β ((cr _).mul c))] at h₂; linarith
    have bound (j) : ‖∫ u, β u * (r j u * g u)‖ ≤ ∫ u, β u * ‖g u‖ := norm_integral_le_of_norm_le (integrable_smul β c.norm) <| .of_forall fun u => by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (β.nonneg u), Real.norm_of_nonneg (le_max_left ..)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (by simp)) (β.nonneg u)
    have := Finset.sum_le_sum step
    rw [Finset.sum_range_sub' (fun j => ∫ u, β u * (r j u * g u)), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    linarith [le_of_abs_le (bound 0), neg_le_of_abs_le (bound m)]
  refine not_lt.1 fun lt => ?_
  obtain ⟨m, l⟩ := exists_lt_nsmul (sub_pos.2 lt) (2 * ∫ u, β u * ‖g u‖)
  exact (key m).not_gt (by rwa [← nsmul_eq_mul])

theorem tiltHt_relComp_indep {Z : L.Sub (Unit ⊕ Unit)} {d : Auto L} {S} (b : Bdl Z) (o : On S Z) (o' : On Sᶜ d.1.graph) :
    tiltHt 1 (d.1.graph.relComp Z) ≤ 3 * ht Z + exc (Z.map .snd) (Z.comap .inr) * tiltHt 1 d.1.graph := by
  obtain ⟨D, k, lies, e⟩ := exists_tiltHt' zero_le_one d.1.graph
  have le : Z.comap .inr ≤ Z.map .snd := fun y m => mem_map_snd.2 ⟨0, mem_comap_inr.1 m⟩
  have i {Y : L.Sub (Unit ⊕ Unit)} {ι : Type} [Finite ι] {X : L.Sub ι} (y : On Sᶜ Y) (x : On S X) : Indep Y X := Indep.symm ⟨S, x, y⟩
  have x : On S (Z.map .snd) := by in_class
  have x' : On S (Z.comap .inr) := by in_class
  have h := (adds_layer (isSubbundlePair_bot k) ⟨Bdl.comap b, Bdl.map b, le⟩ (Indep.symm ⟨S, (On S).prod x' x, (On _).prod (Class.bot _) (lies _ o')⟩)).ht_eq
  simp only [bot_inf_eq, sup_bot_eq, ht_pow (Bdl.comap b), ht_bot, rk_bot, Nat.card_sum, Nat.card_unique] at h
  have size := (HasSize.relComp ⟨_, by in_class, le_rfl, (dist_layer_pow (i (lies _ o') x) (i (lies _ o') x') (i o' x) (i o' x') le).le⟩
    (.of_height_le₂ b le_rfl)).tiltHt_le zero_le_one
  have mem {X : L.Sub Unit} (x : On S X) {y} (m : y ∈ X) : d.1 y ∈ X := ((Adic.image_of_indep (i o' x)).le (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)).2
  rw [show Lin.Sub.relComp _ Z = d.1.graph.relComp Z from rel_ext fun u v => by
    simp only [rel_relComp, Lin.Map.rel_graph]
    refine ⟨fun ⟨y, r, m⟩ => ?_, fun ⟨y, r, e⟩ => ⟨y, r, Lin.Sub.mem_sup.2 ⟨0, zero_mem _, _, mem_inf.2 ⟨Lin.Map.rel_graph.2 e, mem_pow.2 <|
      Sum.rec (fun _ => mem_map_snd.2 ⟨u, r⟩) fun _ => e ▸ mem x (mem_map_snd.2 ⟨u, r⟩)⟩, zero_add _⟩⟩⟩
    obtain ⟨p, a, q, ⟨c, -⟩, e⟩ := Lin.Sub.mem_sup.1 m
    have inv := ((Adic.image_of_indep (i (Auto.inv_mem o') x')).le (Lin.Map.mem_image.2 ⟨_, mem_pow.1 a (.inr ()), rfl⟩)).2
    obtain rfl : (fun _ => p (.inl ())) + (fun k => q (.inl k)) = y := funext fun k => congrFun e (.inl k)
    obtain rfl : (fun _ => p (.inr ())) + (fun k => q (.inr k)) = v := funext fun k => congrFun e (.inr k)
    exact ⟨_, by simpa using (mem_comap_inr.1 inv).add (r.sub (mem_comap_inr.1 (mem_pow.1 a (.inl ())))),
      by rw [map_add, Lin.Map.mem_graph.1 c, ← Lin.Map.mul_apply, Units.mul_inv, Lin.Map.one_apply]⟩] at size
  have r : rk D ≤ 2 := by simpa using rk_mono (le_top (a := D))
  rw [excess_of_ge₂ le, ← e]; push_cast at h
  nlinarith [ht_map_le .snd b, ht_comap_le .inr b, rk_nonneg D]

variable {T : Frame L G P} {x : P} {f : L.Map Unit Unit} {ρ : G → Auto L} {E : L.Sub Unit}

structure Scales (T : Frame L G P) (x : P) (E : L.Sub Unit) (f : L.Map Unit Unit) (ρ : G → Auto L) (A : Profile G) (s : ℝ) : Prop where
  pos : 0 < s
  scalar (u) : On ∅ (ρ u).1.graph
  small : ∀ u ∈ tsupport A, ∃ U ∈ 𝓝 u, ∀ β ≤ A, support β ⊆ U → HasSize (ratioRel (T.K (β.about x)) E f (ρ u)) (T.unit * β.mass * s) 0

theorem excess_top_le_unit_mul_mass (top : T.K 0 = ⊤) (A : Profile G) : exc ⊤ (T.K (A.about x)) ≤ T.unit * A.mass := by
  rw [← top, excess_of_ge₂ (T.K_le _), T.rk_K, T.rk_K, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (by have := A.mass_nonneg; simp only [Divisor.mass_zero, Divisor.mass_about]; grind) T.unit_pos.le

theorem Scales.tilt_le (h : Scales T x E f ρ A s) (free : ∀ β β' : Profile G, (β ⊔ β').about x = β.about x ⊔ β'.about x)
    (top : T.K 0 = ⊤) (ne : A ≠ 0) {b : Auto L} {S} (t : T.sites ⊆ S) (e : On S E) (o : On S f.graph)
    (o' : On Sᶜ b.1.graph) (c : Continuous g) (le : ∀ u ∈ tsupport A, (matrixClass (ρ u) * matrixClass b).tilt 1 ≤ g u) :
    tiltHt 1 (b.1.graph.relComp (ratioRel (T.K (A.about x)) E f 1)) ≤ ∫ u, A u * (T.unit * (g u + 4 * s)) := by
  refine le_integral_of_local (D := fun A => tiltHt 1 (b.1.graph.relComp (ratioRel (T.K (A.about x)) E f 1))) (by fun_prop)
    (fun β β' => le_of_eq_of_le (congrArg _ (rel_ext fun u v => ?_)) (tiltHt_inf_le zero_le_one ..)) ne fun u m => ?_
  · obtain ⟨v, rfl⟩ := (Auto.bijective b).2 v
    simp [free, T.K_sup, (Auto.bijective b).1.eq_iff]; tauto
  obtain ⟨U, n, small⟩ := h.small u m
  refine ⟨_, inter_mem n ((c.tendsto u).eventually_const_le (sub_lt_self _ h.pos)), fun β l sub => ?_⟩
  have ⟨bdl, size⟩ := hasSize_zero.1 (small β l fun _ m => (sub m).1)
  have any (S) : On S (ρ u).1.graph := On.mono (h.scalar u) (by simp)
  have mem (X : L.Sub Unit) (y) : (ρ u).1 y ∈ X ↔ y ∈ X := by
    have := Adic.image_of_indep (X := X) ⟨∅, h.scalar u, by simp⟩
    rw [(ρ u).1.surjective_iff.1 (Auto.bijective _).2, top_inf_eq] at this
    conv_lhs => rw [← this]
    simp [(Auto.bijective (ρ u)).1.eq_iff]
  have key := tiltHt_relComp_indep bdl (ratioRel_mem (On.mono (T.on_K _) t) e o (any _)) (Auto.mul_mem o' (any _))
  have r : exc ((ratioRel (T.K (β.about x)) E f (ρ u)).map .snd) ((ratioRel (T.K (β.about x)) E f (ρ u)).comap .inr) ≤ T.unit * β.mass :=
    ((excess_inf_right_le ⊤ (T.K (β.about x)) E).trans (excess_top_le_unit_mul_mass top β)).trans' <|
      excess_mono₃ (fun y m => have ⟨_, r⟩ := mem_map_snd.1 m; ⟨trivial, (rel_ratioRel.1 r).1.2⟩) fun y m => mem_comap_inr.2 (by simpa [mem, and_comm] using m)
  have p := T.unit_pos; have q := β.mass_nonneg; have := tiltHt_nonneg zero_le_one (b * ρ u).1.graph
  grw [r, size, ← InvertibleMatrixClass.tilt_matrixClass, matrixClass_mul_of_indep ⟨Sᶜ, o', any _⟩, mul_comm (matrixClass b), le u m] at key
  refine le_of_eq_of_le (congrArg _ (rel_ext fun y v => ?_)) (key.trans ?_)
  · simp only [rel_relComp]; rw [(Auto.bijective (ρ u)).2.exists]; simp [mem]
  calc _ = ∫ y, β y * (T.unit * (g u + 3 * s)) := by rw [integral_mul_const, ← Divisor.mass_eq_integral]; ring
    _ ≤ _ := integral_mono (integrable_smul β continuous_const) (integrable_smul β (by fun_prop)) fun y => by
      by_cases z : β y = 0; simp [z]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith [show g u - s ≤ g y from (sub z).2]) p.le) (β.nonneg y)

end Grand.Theta
