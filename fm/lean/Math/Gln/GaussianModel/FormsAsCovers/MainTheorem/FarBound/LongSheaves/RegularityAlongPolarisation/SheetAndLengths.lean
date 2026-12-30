import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding PartialClassEmbedding.Test Native Subquotient₃ LatticeTranslates
open GaussianFoundations.TestsBoundedBy (odd)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P I ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t ζ ζ' ν : ℝ} {l : Filter I}

variable (κ ζ) in
def Forced (Q : κ.S.Rule → Prop) : Prop := ∀ ⦃T : Set Site⦄, T.Countable → ∃ r : κ.S.Rule, r.RuleLiesOnSites (.range odd \ T) ∧ κ.C.Slight ζ r.B ∧ ∀ p : κ.S.Rule, r.ker ≤ p.ker → Q p

theorem Forced.all {Q : ι → κ.S.Rule → Prop} (s : Finset ι) (k : ∀ i ∈ s, Forced κ ζ (Q i)) : Forced κ (s.card * ζ) (∀ i ∈ s, Q i ·) := fun T count => by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, .one, by simpa using! κ.C.empty, by simp⟩
  | cons i s _ ih =>
  rw [Finset.forall_mem_cons] at k
  obtain ⟨p, off, thin, rest⟩ := ih k.2; obtain ⟨O, small, on⟩ := p.exists_on; obtain ⟨r, fresh, slight, one⟩ := k.1 (count.union small)
  have ker := sup_le_iff.1 (ker_le_mul κ.free (fresh.mono (Set.sdiff_subset_sdiff_right Set.subset_union_right)) on)
  exact ⟨r * p, (fresh.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)).mul off, κ.C.mono (by simp [add_mul, add_comm]) le_rfl (κ.C.union slight thin),
    fun q le => (Finset.forall_mem_cons ..).2 ⟨one q (ker.1.trans le), rest q (ker.2.trans le)⟩⟩

variable (κ l ζ ν) in
def HasRules (R : I → κ.S.Rule → Prop) : Prop := ∃ (O : Set Site) (r : I → κ.S.Rule), O.Countable ∧ O ⊆ .range odd ∧ (∀ i, (r i).RuleLiesOnSites O ∧ κ.C.Slight ζ (r i).B) ∧
  ∀ᶠ i in l, ∀ ⦃q : κ.S.Rule⦄, q.RuleLiesOnSites (.range odd \ O) → κ.C.Slight ν q.B → R i (q * r i)

theorem HasRules.and [Countable I] {R Q : I → κ.S.Rule → Prop} (k : HasRules κ ζ ν l R) (pos : 0 ≤ ζ') (more : ∀ᶠ i in l, Forced κ ζ' (Q i)) :
    HasRules κ (ζ' + ζ) (ν - ζ') l fun i p => R i p ∧ Q i p ∧ p.RuleLiesOnSites (.range odd) ∧ κ.C.Slight (ν + ζ) p.B := by
  obtain ⟨O, r, count, sub, each, k⟩ := k
  have some (i) : ∃ s : κ.S.Rule, s.RuleLiesOnSites (.range odd \ O) ∧ κ.C.Slight ζ' s.B ∧ (Forced κ ζ' (Q i) → ∀ p : κ.S.Rule, s.ker ≤ p.ker → Q i p) :=
    (em (Forced κ ζ' (Q i))).elim (fun f => (f count).imp fun _ => .imp_right (.imp_right fun k _ => k)) fun n => ⟨1, .one, κ.C.mono pos le_rfl κ.C.empty, (n · |>.elim)⟩
  choose s fresh slight forces using some; choose T small on using fun i => (s i).exists_on
  refine ⟨O ∪ (⋃ i, T i) ∩ .range odd, s * r, count.union ((Set.countable_iUnion small).mono Set.inter_subset_left), Set.union_subset sub Set.inter_subset_right, fun i =>
    ⟨(((on i).inter (fresh i)).mono fun _ m => .inr ⟨Set.mem_iUnion_of_mem i m.1, m.2.1⟩).mul ((each i).1.mono Set.subset_union_left), κ.C.union (slight i) (each i).2⟩, ?_⟩
  filter_upwards [k, more] with i k more q off thin
  have both := (off.mono (Set.sdiff_subset_sdiff_right Set.subset_union_left)).mul (fresh i)
  replace thin : κ.C.Slight ν (q * s i).B := sub_add_cancel ν ζ' ▸ κ.C.union thin (slight i)
  rw [Pi.mul_apply, ← mul_assoc]
  exact ⟨k both thin, forces i more _ (le_sup_right.trans ((ker_le_mul κ.free (off.mono fun _ m => ⟨m.1, fun j => m.2 (.inr ⟨Set.mem_iUnion_of_mem i j, m.1⟩)⟩) (on i)).trans
    (le_sup_left.trans (ker_le_mul κ.free both (each i).1)))), (both.mono Set.sdiff_subset).mul ((each i).1.mono sub), κ.C.union thin (each i).2⟩

theorem HasRules.mono {R : I → κ.S.Rule → Prop} {ν'} (k : HasRules κ ζ ν l R) (le : ν' ≤ ν) : HasRules κ ζ ν' l R :=
  k.imp fun _ => .imp fun _ => .imp_right (.imp_right (.imp_right (·.mono fun _ k _ o s => k o (κ.C.mono le le_rfl s))))

variable {c : Numbers P} {f : ScaledKernel κ t} {L : A.Limit} {dom : H.1 ∈ Deg h}

set_option maxHeartbeats 800000 in
theorem Numbers.Measures.forced (k : c.Measures f L dom ζ) {Z} (regular : IsRegular c.N c.δ c.m c.η dom Z) (keeps : ∀ D, L.Keeps (Z D)) (le : H.1 ≤ h.1) (large : IsLarge H.1)
    (above : (2 * d : ℝ) • H.1 ≤ c.U) (shrinks : Shrinks X c.U ((2 * d + c.θ) • H.1) c.θ) (pos : 0 < c.θ) (small : (4 * c.N + 32) * c.θ ≤ c.δ) (one : c.δ ≤ 1) (far : c.b + 3 + 3 * d ≤ c.N)
    (t0 : 0 ≤ t) {Δ} {y : ℝ≥0} (error : (((d + 2) ^ c.N + 2) * more d c.N + 1) * c.η ≤ y) (room : lengths (Z <| lift dom ·) (c.b + 3) + 2 * y ≤ c.m + c.η)
    (near : ∀ n ≤ c.b + 3, 𝔤 (spanned X.self.wide L.w Δ ((n : ℝ) • H.1 + (c.δ / 8) • h.1)) (L.lim (Z (lift dom ((n + 3 * d : ℝ) • 𝐩 H)))) ≤ y) :
    Forced κ ζ fun p => p.RuleLiesOnSites (.range odd) → κ.C.Slight (c.ν - ζ) p.B → ∀ Γ ≤ Δ ⊔ L.hull (Z (lift dom (d • 𝐩 H))) (c.U + (c.δ / 8) • h.1), ∀ n ≤ c.b,
      𝔤 (f.row L.host p ((t * (n + c.δ / 16)) • H.1) Γ) ⊥ ≤ c.μ * (c.size H h L Γ n + ↑((4 * c.C + 2) * y)) := fun T count => by
  have zero : (0 : ℝ) ≤ c.N * c.θ := by positivity
  have pδ : 0 < c.δ := small.trans_lt' (by positivity); have tiny : c.η ≤ y := (le_mul_of_one_le_left' le_add_self).trans error
  have size {Γ} (sub : Γ ≤ Δ ⊔ L.hull (Z (lift dom (d • 𝐩 H))) (c.U + (c.δ / 8) • h.1)) (n) (o : n ≤ c.b + 3) : c.size H h L Γ n ≤ ↑(lengths (Z <| lift dom ·) n + 2 * y) := by
    have gap := (Gauge.sup_le_add ..).trans (add_le_add (near n o) ((regular.gap_le (n := n) le L large shrinks pos (by linarith only [small, pos]) one (by omega) keeps above).trans (ENNReal.coe_le_coe.2 error)))
    refine (Gauge.triangle ..).trans ((add_le_add (gap.trans' (Gauge.mono_left _ (spanned_le fun s m v j => ?_))) (L.gauge_bot _)).trans_eq
      (by push_cast; rw [lengths, ENNReal.coe_toNNReal (regular.finite _)]; ring))
    obtain ⟨a, x, b, z, rfl⟩ := Submodule.mem_sup.1 (sub j)
    rw [map_add]; exact Submodule.add_mem_sup (mem_spanned m x) (spanned_keeps (Summit.Model.Over.wideSec_mono (le_of_eq (by module)) m) z)
  have bound {Γ} (sub) := (@size Γ sub _ le_rfl).trans (ENNReal.coe_le_coe.2 room)
  refine (k.high (bound le_rfl) count).imp fun r => .imp_right (.imp_right fun short p ker odds slight Γ sub n low => ?_)
  replace short := ((row_le f ker le_rfl le_rfl).trans (short n low)).trans (mul_le_mul_right (add_le_add (size le_rfl n (le_add_right low)) le_rfl) _)
  refine (k.sub (y := ↑(c.μ * ((3 * c.C + 2) * y))) odds slight sub low (bound sub) (ne_top_of_le_ne_top (by finiteness) short) fun q on thin => short.trans ?_).trans
    (by grw [tiny]; push_cast; exact le_of_eq (by ring))
  obtain ⟨_, -, plain⟩ := exists_plain X large.nonneg; obtain ⟨_, tame⟩ := regular.exists_tame le pδ.le plain
  have exact : L.hull (Z (lift dom (d • 𝐩 H))) (((0 : ℕ) + 2 * d : ℝ) • H.1) ≤ L.hull _ (c.U + (c.δ / 8) • h.1) :=
    spanned_mono (le_add_of_le_of_nonneg (by simpa using above) (smul_nonneg (by positivity) (large.nonneg.trans le)))
  have := (k.low (y := y) on thin regular keeps (fun a => spanned_keeps (F := X.self.wide) (w := L.w) (Summit.Model.Over.wideSec_mono (sub_self _).ge (wild_const a))) exact ((ENNReal.coe_toNNReal (regular.finite _)).trans_le
    ((tame.len_le L (large.isBig H.2 le_rfl) (fun _ => keeps _) pδ.le (by omega)).trans ((add_comm ..).trans_le (add_le_add le_rfl (ENNReal.coe_le_coe.2
      (((mul_assoc ..).ge.trans (mul_le_mul_left (le_add_right (mul_le_mul_left (add_le_add le_rfl one_le_two) _)) _)).trans error)))))) low).trans
        (add_le_add (row_le f le_rfl (smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_left (show _ ≤ n + c.δ / 16 by linarith only [small, zero]) t0) large.nonneg)
          (le_sup_of_le_right (a := Δ) exact)) le_rfl)
  refine le_of_eq_of_le (b := ENNReal.ofNNReal (c.μ * lengths (Z <| lift dom ·) n) + ENNReal.ofNNReal (c.μ * (2 * y + c.C * c.η))) (by push_cast; ring) ((add_le_add this le_rfl).trans ?_)
  grw [tiny]; push_cast; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Far.Slow
