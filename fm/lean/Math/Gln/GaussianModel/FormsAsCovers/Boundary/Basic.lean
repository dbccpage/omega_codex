import Gln.GaussianModel.FormsAsCovers.Boundary.InductionStages
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology
variable {P : Type} {n N M : ℕ} {c : P → Chain n} {u v H Z Z' a a' : P → ℝ} {l l' m m' : Multiset (P → ℝ)}

theorem zp_le_zp_of_dvd (c : Chain n) (d : N ∣ M) (z : M ≠ 0) : c.zp N ≤ c.zp M := by
  obtain ⟨K, rfl⟩ := d
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 z
  obtain s | s := mul_eq_zero.1 (c.z_mul_fibreWeight N)
  · have := c.anomaly_mul (k := N) (l := K) (by simpa) (by simpa)
    rw [← Nat.cast_mul, c.anomaly_nat z, c.anomaly_nat a, c.anomaly_nat b, s] at this
    linarith [c.fibreWeight_nonneg K]
  · exact s.trans_le (c.fibreWeight_nonneg _)

theorem legs_nonneg (c : Chain n) (N) : 0 ≤ legs c N :=
  add_nonneg (add_nonneg (add_nonneg c.z_nonneg (Chain.z_nonneg _)) (c.fibreWeight_nonneg N)) (Chain.fibreWeight_nonneg _ N)

theorem legs_mono (c : Chain n) (d : N ∣ M) (z : M ≠ 0) : legs c N ≤ legs c M := by
  unfold legs; gcongr <;> exact zp_le_zp_of_dvd _ d z

namespace Small

protected theorem zero : Small c 0 := ⟨1, one_ne_zero, 0, le_rfl, by simp⟩

protected theorem legs (z : N ≠ 0) : Small c fun p => legs (c p) N := ⟨N, z, 1, zero_le_one, by simp [abs_of_nonneg (legs_nonneg ..)]⟩

theorem of_le (h : Small c u) (le : ∀ p, |v p| ≤ |u p|) : Small c v :=
  have ⟨N, z, C, q, b⟩ := h; ⟨N, z, C, q, fun p => (le p).trans (b p)⟩

theorem congr (h : Small c u) (e : ∀ p, u p = v p) : Small c v := funext e ▸ h

protected theorem abs (h : Small c u) : Small c |u| := h.of_le (by simp)

protected theorem neg (h : Small c u) : Small c (-u) := h.of_le (by simp)

protected theorem add : Small c u → Small c v → Small c (u + v)
  | ⟨N, z, C, q, b⟩, ⟨M, z', D, q', b'⟩ => ⟨N * M, mul_ne_zero z z', C + D, add_nonneg q q', fun p => by
    grw [Pi.add_apply, abs_add_le, b, b', add_mul]
    gcongr <;> exact legs_mono _ (by simp) (mul_ne_zero z z')⟩

protected theorem sub (h : Small c u) (k : Small c v) : Small c (u - v) := h.add k.neg

protected theorem smul (h : Small c u) (r : ℝ) : Small c (r • u) :=
  have ⟨N, z, C, q, b⟩ := h
  ⟨N, z, |r| * C, by positivity, fun p => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, b, mul_assoc]⟩

end Small

def Under (l' l : Multiset (P → ℝ)) : Prop := ∀ u ∈ l, ∃ v ∈ l', ∃ C : ℝ, ∀ p, |v p| ≤ C * |u p|

theorem Under.of_subset (h : l ⊆ l') : Under l' l := fun u m => ⟨u, h m, 1, by simp⟩

protected theorem Under.rfl : Under l l := .of_subset fun _ => id

theorem Under.trans (h : Under m l') (k : Under l' l) : Under m l := fun u e =>
  have ⟨v, e, C, a⟩ := k u e
  have ⟨w, e, D, b⟩ := h v e
  ⟨w, e, |D| * C, fun p => by grw [b, le_abs_self D, a, mul_assoc]⟩

theorem Under.add (h : Under l' l) (k : Under m' m) : Under (l' + m') (l + m) := fun u e =>
  (Multiset.mem_add.1 e).elim (fun e => (h u e).imp fun _ => .imp_left (by simp +contextual)) fun e => (k u e).imp fun _ => .imp_left (by simp +contextual)

theorem Under.cons (k : Under l' l) (C : ℝ) (h : ∀ p, |v p| ≤ C * |u p|) : Under (v ::ₘ l') (u ::ₘ l) :=
  Under.add (l' := {v}) (l := {u}) (by simpa [Under] using ⟨C, h⟩) k

theorem Under.apart (h : Under l' l) (k : Apart a Z l) : ∃ C : ℝ, 0 ≤ C ∧ Apart a (C • |Z|) l' := by
  obtain ⟨C, one, b⟩ := ((eventually_ge_atTop (1 : ℝ)).and <| (eventually_all_finite l.finite_toSet
    (p := fun u C => ∃ v ∈ l', ∀ p, |v p| ≤ C * |u p|)).2 fun u e =>
      have ⟨v, e, C, b⟩ := h u e
      (eventually_ge_atTop C).mono fun _ le => ⟨v, e, fun p => by grw [b, le]⟩).exists
  refine ⟨C, by positivity, fun p => (k p).imp (·.trans <| (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) one)) fun ⟨u, e, le⟩ => ?_⟩
  exact (b u e).imp fun _ => .imp_right fun b => (b p).trans (mul_le_mul_of_nonneg_left (le.trans (le_abs_self _)) (by positivity))

theorem Apart.mono (h : Apart a Z l) (le : Z ≤ Z') : Apart a Z' l := fun p => (h p).imp (·.trans (le p)) (.imp fun _ => .imp_right (·.trans (le p)))

theorem Apart.anti (h : Apart a Z l) (le : a' ≤ a) : Apart a' Z l := fun p => (h p).imp_left (le p).trans

def IsLower (Q : Multiset (P → ℝ) → Prop) : Prop := ∀ ⦃l l'⦄, Q l → Under l' l → Q l'

namespace Support
variable {S : Support P n}

theorem isLower_null : IsLower S.Null := fun _ _ ⟨a, e, _, s, k⟩ h => have ⟨C, _, k⟩ := h.apart k; ⟨a, e, _, s.abs.smul C, k⟩

theorem isLower_vertical : IsLower S.Vertical := fun _ _ ⟨a, e, R, Z, s, k⟩ h =>
  have ⟨C, q, k⟩ := h.apart k
  ⟨a, e, C * |R|, _, s.abs.smul C, k.mono fun p => by
    simp only [Pi.smul_apply, Pi.abs_apply, Pi.add_apply, smul_eq_mul]
    grw [abs_add_le, abs_mul, abs_of_nonneg (S.band_nonneg p), mul_add, mul_assoc]⟩

theorem Null.vertical : S.Null l → S.Vertical l | ⟨a, e, Z, s, k⟩ => ⟨a, e, 0, Z, s, by simpa⟩

theorem null_of_small (h : Small S.chain u) (e : u ∈ l) : S.Null l := have ⟨a, m⟩ := S.nonempty; ⟨a, m, _, h.abs, fun _ => .inr ⟨u, e, le_rfl⟩⟩

variable [Divisors P]

theorem Convex.of_convex (h : IsConvex u) : S.Convex u := ⟨u, h, by simpa using .zero⟩

theorem Convex.congr (h : S.Convex u) (e : ∀ p, u p = v p) : S.Convex v := funext e ▸ h

theorem Convex.of_small : S.Convex u → Small S.chain (v - u) → S.Convex v | ⟨_, c, s⟩, t => ⟨_, c, (t.add s).congr (by simp)⟩

theorem Convex.add : S.Convex u → S.Convex v → S.Convex (u + v)
  | ⟨_, d, s⟩, ⟨_, e, t⟩ => ⟨_, d.add e, (s.add t).congr fun p => by simp; ring⟩

theorem Convex.smul {r : ℝ} : S.Convex u → 0 ≤ r → S.Convex (r • u) | ⟨_, d, s⟩, l => ⟨_, d.const_mul l, (s.smul r).congr (by simp [mul_sub])⟩

theorem Dom.smul (h : S.Dom H u) {r R : ℝ} (le : |r| ≤ R) : S.Dom (R • H) (r • u) := by
  have a : 0 ≤ (R + r) / 2 := by linarith [abs_le.1 le]
  have b : 0 ≤ (R - r) / 2 := by linarith [abs_le.1 le]
  exact ⟨((h.1.smul a).add (h.2.smul b)).congr fun p => by simp; ring, ((h.1.smul b).add (h.2.smul a)).congr fun p => by simp; ring⟩

theorem Dom.of_dominates (d : Dominates H v) (s : Small S.chain (u - v)) : S.Dom H u :=
  ⟨⟨_, d.1, s.congr (by simp)⟩, _, d.2, s.neg.congr (by simp)⟩

theorem Dom.isDiv : S.Dom H u → S.IsDiv u
  | ⟨⟨_, d, s⟩, _, e, t⟩ => ⟨_, _, (d.dominates.sub e.dominates).const_mul (c := 2⁻¹) (by simp), ((s.sub t).smul 2⁻¹).congr fun p => by simp; ring⟩

theorem IsDiv.exists_dom : S.IsDiv u → ∃ H, S.Dom H u | ⟨H, _, d, s⟩ => ⟨H, .of_dominates d s⟩

theorem Dom.convex (h : S.Dom H u) : S.Convex H := ((h.1.add h.2).smul (r := 2⁻¹) (by simp)).congr fun p => by simp; ring

theorem Dom.add {K} (h : S.Dom H u) (k : S.Dom K v) : S.Dom (H + K) (u + v) :=
  ⟨(h.1.add k.1).congr fun p => by simp; ring, (h.2.add k.2).congr fun p => by simp; ring⟩

theorem Dom.add_convex {K} (h : S.Dom H u) (k : S.Convex K) : S.Dom (H + K) u := by simpa using h.add (v := 0) (by simpa [Dom])

theorem isDiv_iff : S.IsDiv u ↔ ∃ v, IsDivisor v ∧ Small S.chain (u - v) :=
  ⟨fun ⟨H, v, d, s⟩ => ⟨v, ⟨H, d⟩, s⟩, fun ⟨v, ⟨H, d⟩, s⟩ => ⟨H, v, d, s⟩⟩

namespace IsDiv

theorem of_divisor (h : IsDivisor u) : S.IsDiv u := isDiv_iff.2 ⟨u, h, by simpa using .zero⟩

theorem of_small (h : Small S.chain u) : S.IsDiv u := isDiv_iff.2 ⟨0, .zero, by simpa⟩

protected theorem zero : S.IsDiv 0 := of_small .zero

protected theorem add : S.IsDiv u → S.IsDiv v → S.IsDiv (u + v)
  | ⟨_, _, d, s⟩, ⟨_, _, e, t⟩ => ⟨_, _, d.add e, (s.add t).congr fun p => by simp; ring⟩

protected theorem smul (h : S.IsDiv u) (r : ℝ) : S.IsDiv (r • u) := have ⟨_, d⟩ := h.exists_dom; (d.smul le_rfl).isDiv

protected theorem neg (h : S.IsDiv u) : S.IsDiv (-u) := by simpa using h.smul (-1)

protected theorem sub (h : S.IsDiv u) (k : S.IsDiv v) : S.IsDiv (u - v) := h.add k.neg

protected theorem sup (h : S.IsDiv u) (k : S.IsDiv v) : S.IsDiv (u ⊔ v) :=
  have ⟨_, d, s⟩ := isDiv_iff.1 h
  have ⟨_, e, t⟩ := isDiv_iff.1 k
  isDiv_iff.2 ⟨_, d.max e, (s.abs.add t.abs).of_le fun _ => (abs_max_sub_max_le_max ..).trans <|
    (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _)).trans (le_abs_self _)⟩

protected theorem inf (h : S.IsDiv u) (k : S.IsDiv v) : S.IsDiv (u ⊓ v) := by simpa [neg_sup] using (h.neg.sup k.neg).neg

protected theorem abs (h : S.IsDiv u) : S.IsDiv |u| := h.sup h.neg

end IsDiv
end Support

variable [HasField n] {j : ℕ} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {Q Q' : Multiset (P → ℝ) → Prop} {Λ : Frame n j}

theorem IsBump.eventually {φ : Test (Fin n) ℝ} {x} (h : IsBump φ x) : ∀ᶠ y in 𝓝 x, IsBump φ y :=
  (((φ.continuous.comp (continuous_adelicCoordinates₃ n)).tendsto x).eventually (lt_mem_nhds h.pos)).mono fun _ => .mk h.1 h.2

theorem exists_isBump {x : AdelicVector n} (z : x ≠ 0) : ∃ φ, IsBump φ x :=
  have ⟨φ, one, b, _, s⟩ := Test.exists_plateau (isCompact_singleton (x := adelicCoordinates n x)) (isOpen_compl_singleton (x := 0)) 
    (Set.singleton_subset_iff.2 (EmbeddingLike.map_ne_zero_iff.2 z))
  ⟨φ, fun y => (b y).1, image_eq_zero_of_notMem_tsupport fun m => s m rfl, by simp [one]⟩

theorem Near.eventually : Near late Q l Λ → ∀ᶠ Λ' in 𝓝 Λ, Near late Q l Λ'
  | ⟨g, b, q⟩ => (eventually_all.2 fun i => ((continuous_apply i).tendsto Λ).eventually (b i).eventually).mono fun _ b => ⟨g, b, q⟩

theorem Near.mono (h : Near late Q l Λ) (q : IsLower Q) (le : Under l' l) : Near late Q l' Λ := h.imp fun _ => .imp_right (q · (le.add .rfl))

theorem Near.vertical {S : Support P n} (h : Near late S.Null l Λ) : Near late S.Vertical l Λ := h.imp fun _ => .imp_right (·.vertical)

theorem Good.eventually [Divisors P] {S : Support P n} : ∀ {j} {Λ : Frame n j}, Good early late S j l Λ → ∀ᶠ Λ' in 𝓝 Λ, Good early late S j l Λ'
  | 0, _, h => .of_forall fun _ => h
  | _ + 1, _, h => Eventually.eventually_nhds h

end FormsAsCovers.Boundary
