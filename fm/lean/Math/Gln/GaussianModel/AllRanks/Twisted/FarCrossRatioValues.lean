import Gln.GaussianModel.AllRanks.Twisted.Shear

noncomputable section

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function Values

variable {k E Ω : Lin} [Tensor k] [Tensor E] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} [Points G G] [Waves G] {V : Set G} {η r W : ℝ}
  {A : Curve k G G} {q : Quad G} {C : Curve Ω G G} {T U : Frame Ω G G} {ξ b : G}

omit [Complete Ω] [IsRich Ω] [Waves G] in
theorem Whole.abs_rk_le (t : Whole C W T) {X : Profile G} {m} (l : m ≤ W) (h : |X.mass - m| ≤ r * W) : |rk (T.K X) - (1 - m / W)| ≤ r := by
  rw [t.rk_K, ← max_eq_left (sub_nonneg.2 ((div_le_one t.pos).2 l))]
  grw [abs_max_sub_max_le_abs, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos t.pos, abs_sub_comm, div_le_iff₀ t.pos, h]

omit [Points G G] in
theorem disjoint_ripple {ψ β : Profile G} (d : Disjoint ψ β) (κ h θ ξ) : Disjoint (((PhaseProfile.ripple ψ κ h).turn θ).profileAtFrequency ξ) β :=
  Divisor.disjoint_def.2 fun u => (Divisor.disjoint_def.1 d u).imp_left fun z => by simp [PhaseProfile.ripple_apply, z, norm_le_zero_iff.1 ((h u).trans z.le)]

namespace ShearData
variable (P : ShearData V A q η) (e : SitedFieldEmbedding k Ω)

structure Seen (T : Frame Ω G G) (ξ : G) (Y : PhaseProfile G → P.J → Ω.Sub Unit) (g : Auto Ω) : Prop where
  whole : Whole C q.width T
  sites : T.sites ⊆ P.T.sites
  off : On P.dials.S₂ᶜ g.1.graph
  mark (a) : dist (g • (P.dials.map e).fst.Q.mix fun i => T.K (P.mark ξ a i)) ((P.dials.map e).fst.Q.mix (Y (P.B a))) ≤ 98 * P.δ
  fix (X) : dist (g • T.K X) (T.K X) ≤ 10 * P.δ

omit [Complete Ω] [IsRich Ω] in
theorem off_K (l : T.sites ⊆ P.T.sites) (X) : On (P.dials.S₁ ∪ P.dials.S₂)ᶜ (T.K X) := On.compl (T.on_K X) (P.apart.mono_left l).symm

theorem exists_seen (pl : Plain V C) (t : Whole C q.width T) (l : T.sites ⊆ P.T.sites) (u : Whole C P.D.ε U) (d : Disjoint P.sites U.sites)
    (parts : Parts P.D.α P.δ fun j => P.D.ε • (P.D.A j).profileAtFrequency ξ) {Y : PhaseProfile G → P.J → Ω.Sub Unit} (o : ∀ a i, On P.dials.S₁ᶜ (Y (P.B a) i))
    (h : ∀ a i, dist (P.D.glued T U ξ (P.B a) i) (Y (P.B a) i) ≤ 90 * P.δ) :
    ∃ g, P.Seen (C := C) e T ξ Y g ∧ dist g.1.graph (swap (fun j => T.D U (P.D.ε • (P.D.A j).profileAtFrequency ξ)) (P.dials.map e).fst.turn) ≤ 5 * P.δ := by
  rw [Set.disjoint_union_left] at d; rw [← P.D.mass] at u
  have dT := d.1.mono_left l
  have oD (α) : On (P.dials.S₁ ∪ P.dials.S₂)ᶜ (T.D U α) := On.compl (T.on_D U α) ((P.apart.mono_left l).symm.union_right d.2)
  have o₁ {X : Ω.Sub Unit} (h : On (P.dials.S₁ ∪ P.dials.S₂)ᶜ X) : On P.dials.S₁ᶜ X := On.mono h (by simp)
  have sp := parts.split_le t u dT pl (P.D.cells.light.trans P.D.cells.sq_le)
  have od := (P.dials.map e).on_fst
  obtain ⟨g, -, og, near, mix, fix⟩ := (P.dials.map e).fst.exists_swap rich_top ⟨fun _ => trivial, fun _ => trivial⟩ (fun _ => trivial) od
    (fun _ => o₁ (oD _)) (Set.countable_union.1 P.dials.countable).2 P.dials.disjoint.symm (fun _ => On.mono (oD _) (by simp)) (parts.rk_inf_le t u dT)
    (t.top ▸ sp 0)
  refine ⟨g, ⟨t, l, og, fun a => (dist_triangle ..).trans ((add_le_add (mix _ (fun _ => o₁ (P.off_K l _)) fun _ => sp _)
    (Partition.dist_mix_le _ (fun _ => ?_) (fun i => od.1.off (o a i)) (h a))).trans (by linarith)), fun X => fix _ (o₁ (P.off_K l X)) (sp X)⟩, near⟩
  exact od.1.off (glue_mem (fun _ => o₁ (oD _)) fun _ => o₁ (P.off_K l _))

def Balanced (r : ℝ) (ξ : G) : Prop := ∀ χ ∈ q.pair, ∀ p, |((χ.turn (P.phase p)).profileAtFrequency ξ).mass - χ.mass| ≤ r * q.width

theorem eventually_balanced (p : 0 < r) (b) : ∀ᶠ ξ in cocompact G, P.Balanced r (ξ * b) :=
  (Homeomorph.mulRight b).map_cocompact.le (show ∀ᶠ ξ in _, P.Balanced r ξ from q.pair.eventually_all.2 fun χ _ => eventually_all.2 fun i => by
    simpa [Real.dist_eq] using (χ.turn (P.phase i)).tendsto_mass.eventually (Metric.closedBall_mem_nhds _ (mul_pos p q.width_pos)))

def term (T : Frame Ω G G) (ξ b : G) (χ : PhaseProfile G) (a : P.K) : Ω.Sub Unit :=
  (P.dials.map e).fst.Q.mix (T.K <| P.mark ξ a ·) ⊔ (P.dials.map e).snd.Q.mix (T.K <| P.slice b χ a ·)

def Room (ξ b : G) : Prop := ∀ χ ∈ q.pair, ∀ i i' a, (P.mark ξ a i).mass + (P.slice b χ a i').mass ≤ q.width

omit [IsRich Ω]

theorem rk_term (t : Whole C q.width T) (l : T.sites ⊆ P.T.sites) (room : P.Room ξ b) {χ} (m : χ ∈ q.pair) (a) : rk (P.term e T ξ b χ a) =
    1 - (∑ i', ∑ i, (P.mark ξ a i ⊓ P.slice b χ a i').mass) / (Fintype.card P.J ^ 2 * q.width) := by
  have k (i i') : rk (T.K (P.mark ξ a i) ⊔ T.K (P.slice b χ a i')) = 1 - (P.mark ξ a i ⊓ P.slice b χ a i').mass / q.width := by
    have := room χ m i i' a; rw [← Divisor.mass_sup_add_inf] at this
    rw [← T.K_inf (t.width ▸ le_trans (by simp) this), t.rk_K, max_eq_left (sub_nonneg.2 ((div_le_one t.pos).2 (le_trans (by simp) this)))]
  rw [term, Dials.sup_mix _ (fun _ => P.off_K l _) fun _ => P.off_K l _,
    Partition.rk_mix _ fun _ => (P.dials.map e).on_Q.off (Class.sup _ (P.off_K l _) (P.off_K l _))]
  simp only [k, mul_sub, Finset.sum_sub_distrib, Partition.mean_const]
  simp only [Dials.rk_Q, Fintype.sum_prod_type_right, Finset.sum_div]; congr! 3; ring

theorem dist_terms (t : Whole C q.width T) (l : T.sites ⊆ P.T.sites) (room : P.Room ξ b) {χ} (m : χ ∈ q.pair) :
    dist (Finset.univ.inf (P.term e T ξ b χ)) ((P.dials.map e).Q.mix fun p => T.K ((χ.turn (P.phase p)).profileAtFrequency (ξ * b))) ≤ η := by
  have o (X) := (P.dials.map e).on_Q.off (P.off_K l X)
  rw [show Finset.univ.inf (P.term e T ξ b χ) = _ from (P.dials.map e).sheared_eq (fun _ _ => P.off_K l _) fun _ _ => P.off_K l _]
  exact Partition.dist_mix_le _ (fun _ => glue_mem (fun _ => o _) fun _ => o _) (fun _ => o _) fun p => P.marks.dist_le m t (room χ m p.1 p.2)

theorem abs_rk_mix (t : Whole C q.width T) (l : T.sites ⊆ P.T.sites) (h : P.Balanced r ξ) {χ} (m : χ ∈ q.pair) :
    rk ((P.dials.map e).Q.mix fun p => T.K ((χ.turn (P.phase p)).profileAtFrequency ξ)) ∈ Set.Icc (1 - χ.mass / q.width - r) (1 - χ.mass / q.width + r) := by
  have k (p) := abs_le.1 (t.abs_rk_le (q.mass_lt χ m).le (h χ m p))
  rw [Partition.rk_mix _ fun _ => (P.dials.map e).on_Q.off (P.off_K l _)]
  exact ⟨Partition.le_mean _ fun p _ => by linarith [k p], Partition.mean_le _ fun p _ => by linarith [k p]⟩

def model (T : Frame Ω G G) (ξ : G) : Ω.Sub (Unit ⊕ Unit) := (P.dials.map e).Q.mix fun p => q.cross (T.K <| ·.profileAtFrequency ξ) (P.phase p)

def Agrees (T : Frame Ω G G) (b : G) : Prop := ∀ χ ∈ P.S, ∀ i, dist (T.K ((χ.turn (P.θ i)).profileAtFrequency b)) (e (P.T.K ((χ.turn (P.θ i)).profileAtFrequency b))) ≤ P.δ

variable {e} (x : Values E Ω (cocompact G)) {j : SitedFieldEmbedding k E} (ov : ∀ ξ, (x.val ξ).Over j e) {Y : PhaseProfile G → P.J → E.Sub Unit}
  (oY : ∀ a i, On P.dials.S₁ᶜ (Y (P.B a) i)) {g : Auto Ω}
include ov oY

theorem dist_parts (s : P.Seen (C := C) e T ξ (x.val ξ <| Y · ·) g) (ag : P.Agrees e T b) {χ} (m : χ ∈ q.pair) (a) :
    dist (g • (P.dials.map e).fst.Q.mix (T.K <| P.mark ξ a ·)) (x.val ξ ((P.dials.map j).fst.Q.mix (Y (P.B a)))) +
      dist (g • (P.dials.map e).snd.Q.mix (T.K <| P.slice b χ a ·)) (x.val ξ ((P.dials.map j).snd.Q.mix fun i => j (P.T.K (P.slice b χ a i)))) ≤ 109 * P.δ := by
  have o₁ (X) : On P.dials.S₂ᶜ (P.T.K X) := On.mono (P.off_K le_rfl X) (by simp)
  have od := (P.dials.map e).on_snd.1
  rw [(x.val ξ).map_mix (Q' := (P.dials.map e).fst.Q) (fun _ => (ov ξ).1 _) fun i => (P.dials.map j).on_fst.1.off (oY a i),
    (x.val ξ).map_mix (Q' := (P.dials.map e).snd.Q) (fun _ => (ov ξ).1 _) fun i => (P.dials.map j).on_snd.1.off (j.on (o₁ _)), smul_mix od s.off]
  simp only [(ov ξ).1]
  refine (add_le_add (s.mark a) (Partition.dist_mix_le _ (fun _ => od.off (Auto.smul_mem s.off (On.mono (P.off_K s.sites _) (by simp))))
    (fun _ => od.off (e.on (o₁ _))) fun i => (dist_triangle ..).trans (add_le_add (s.fix _) (ag _ (P.mem_turn χ m a) i)))).trans (by linarith)

variable (far : ∀ᶠ ξ in cocompact G, P.Room ξ b ∧ ∃ g, P.Seen (C := C) e (P.T.map e) ξ (x.val ξ <| Y · ·) g)
  (s : P.Seen (C := C) e T ξ (x.val ξ <| Y · ·) g) (ag : P.Agrees e T b) (room : P.Room ξ b) (bal : P.Balanced r (ξ * b))
include far s ag room bal

theorem dist_kernel {χ} (m : χ ∈ q.pair) :
    dist (g • (P.dials.map e).Q.mix fun p => T.K ((χ.turn (P.phase p)).profileAtFrequency (ξ * b))) (x.val ξ (P.kernel j Y b χ)) ≤ 800 * η + r := by
  let Z (a) := (P.dials.map j).fst.Q.mix (Y (P.B a)) ⊔ (P.dials.map j).snd.Q.mix fun i => j (P.T.K (P.slice b χ a i))
  have p := P.δ_pos
  obtain ⟨ξ', ⟨⟨room', g', s'⟩, bal'⟩, sup, inf⟩ := ((far.and (P.eventually_balanced p b)).and ((eventually_all.2 fun a =>
    (x.follows_self ((P.dials.map j).fst.Q.mix (Y (P.B a)))).sup (x.follows_self ((P.dials.map j).snd.Q.mix fun i => j (P.T.K (P.slice b χ a i)))) _ p).and
    (Follows.finsetInf (s := .univ) (fun a _ => x.follows_self (Z a)) _ p))).exists
  have gen (a) : dist (g' • P.term e (P.T.map e) ξ' b χ a) (x.val ξ' (Z a)) ≤ 110 * P.δ := by
    rw [term, Auto.smul_sup]
    exact (dist_triangle_right ..).trans ((add_le_add ((dist_sup_sup ..).trans (P.dist_parts x ov oY s' (by simp [Agrees, p.le]) m a)) (sup a)).trans (by linarith))
  have here (a) : dist (g • P.term e T ξ b χ a) (x.val ξ (Z a)) ≤ 329 * P.δ := by
    have h := dist_val_sup (x.val ξ) ((P.dials.map j).fst.Q.mix (Y (P.B a))) ((P.dials.map j).snd.Q.mix fun i => j (P.T.K (P.slice b χ a i)))
      (g • (P.dials.map e).fst.Q.mix (T.K <| P.mark ξ a ·)) (g • (P.dials.map e).snd.Q.mix (T.K <| P.slice b χ a ·))
    have r := (abs_le.1 ((abs_rk_sub_le ..).trans (gen a))).1
    rw [← Auto.smul_sup, ← term, Auto.rk_smul] at h; rw [Auto.rk_smul, (x.val ξ').rk_eq] at r
    have : rk (P.term e (P.T.map e) ξ' b χ a) ≤ rk (P.term e T ξ b χ a) + P.δ := by
      have := q.width_pos
      rw [P.rk_term e s'.whole s'.sites room' m, P.rk_term e s.whole s.sites room m]
      grw [Finset.sum_le_sum fun i' _ => show ∑ i, (P.mark ξ a i ⊓ P.slice b χ a i').mass ≤ ∑ i, (P.mark ξ' a i ⊓ _).mass + _ from P.even a ξ ξ' _]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact le_of_eq (by field_simp; ring)
    linarith [P.dist_parts x ov oY s ag m a]
  have a := dist_val_inf (x.val ξ) Z (g • P.term e T ξ b χ ·)
  have a' := Finset.univ.sum_le_card_nsmul _ _ fun a _ => here a
  have c := (dist_finsetInf ..).trans (Finset.univ.sum_le_card_nsmul _ _ fun a _ => gen a)
  have c' := (abs_le.1 ((abs_rk_sub_le ..).trans ((dist_triangle_right ..).trans (add_le_add c inf)))).2
  have d := P.dist_terms e s.whole s.sites room m
  have d₁ := (abs_le.1 ((abs_rk_sub_le ..).trans d)).2; have d₂ := (abs_le.1 ((abs_rk_sub_le ..).trans (P.dist_terms e s'.whole s'.sites room' m))).1
  simp only [← Auto.smul_finsetInf, Auto.rk_smul, (x.val ξ').rk_eq, Finset.card_univ, nsmul_eq_mul] at a a' c'
  refine (dist_triangle_left ..).trans ((add_le_add ((dist_smul g _ _).trans_le d) a).trans ?_)
  linarith [(P.abs_rk_mix e s.whole s.sites bal m).2, (P.abs_rk_mix e s'.whole s'.sites bal' m).1, P.small, P.δ_le]

theorem dist_ratio : dist (g • P.model e T (ξ * b)) (x.val ξ (P.ratio j Y b)) ≤ 5000 * η + 12 * r ∧ rk (P.T.K q.ψ) ≤ rk (P.ratio j Y b) + 5000 * η + 18 * r := by
  have t := s.whole; have := t.pos
  have o (X) := (P.dials.map e).on_Q.off (P.off_K s.sites X)
  have m₁ : q.zeros ∈ q.pair := by simp [Quad.pair]
  have m₂ : q.cell ∈ q.pair := by simp [Quad.pair]
  let X (χ : PhaseProfile G) := (P.dials.map e).Q.mix fun p => T.K ((χ.turn (P.phase p)).profileAtFrequency (ξ * b))
  have eq : P.model e T (ξ * b) = _ := mix_cross (P.dials.map e).Q (fun _ => o _) (fun _ => o q.ψ) (fun _ => o _) fun _ => o q.β
  have fl : generalPositionDefect (X q.zeros) _ (X q.cell) _ ≤ 6 * r := (flaw_mix_eq_sum (P.dials.map e).Q (fun _ => o _) (fun _ => o q.ψ) (fun _ => o _) fun _ => o q.β).trans_le
    (Partition.mean_le _ fun p _ => by
      have a := bal _ m₁ p; have c := bal _ m₂ p
      have a₁ := (abs_le.1 (t.abs_rk_le (q.mass_lt _ m₁).le a)).1; have c₁ := (abs_le.1 (t.abs_rk_le (q.mass_lt _ m₂).le c)).1
      rw [show q.zeros.mass = _ from PhaseProfile.mass_ripple ..] at a a₁; rw [show q.cell.mass = _ from PhaseProfile.mass_ripple ..] at c c₁
      have a₂ := (abs_le.1 (t.abs_rk_le (X := (q.zeros.turn (P.phase p)).profileAtFrequency (ξ * b) + q.β) le_rfl (le_of_eq_of_le (by simp [Quad.width]) a))).2
      have c₂ := (abs_le.1 (t.abs_rk_le (X := q.ψ + (q.cell.turn (P.phase p)).profileAtFrequency (ξ * b)) le_rfl (le_of_eq_of_le (by simp [Quad.width]) c))).2
      rw [T.K_add (by exact disjoint_ripple q.disjoint ..)] at a₂; rw [T.K_add (by exact (disjoint_ripple q.disjoint.symm ..).symm)] at c₂
      have l (X : Profile G) := (le_max_left ..).trans (t.rk_K X).ge
      unfold generalPositionDefect; linarith [l q.ψ, l q.β, div_self this.ne', show q.width / q.width = _ from add_div ..])
  simp only [Partition.mix_const _ (o _), PhaseProfile.frequency_flat, X] at eq fl
  have flat {ψ} (m : .flat ψ ∈ P.S) : dist (g • T.K ψ) (x.val ξ (j (P.T.K ψ))) ≤ 10 * P.δ + P.δ := by
    rw [(ov ξ).1]; exact (dist_triangle ..).trans (add_le_add (s.fix ψ) (ag _ m 0))
  have d : dist (g • P.model e T (ξ * b)) (x.val ξ (P.ratio j Y b)) ≤ 5000 * η + 12 * r := by
    grw [eq, smul_cross, ratio, dist_val_cross, generalPositionDefect_smul, fl, flat P.mem_flat.1, flat P.mem_flat.2, P.dist_kernel x ov oY far s ag room bal m₁,
      P.dist_kernel x ov oY far s ag room bal m₂]
    linarith [P.δ_le, P.δ_pos]
  have k := (abs_le.1 ((abs_rk_sub_le ..).trans d)).2; rw [Auto.rk_smul, eq, (x.val ξ).rk_eq] at k
  exact ⟨d, by linarith [le_rk_cross (X q.zeros) (T.K q.ψ) (X q.cell) (T.K q.β), t.rk_K q.ψ, P.whole.rk_K q.ψ]⟩

end ShearData
end Grand.Twisted
