import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.KoszulComplex
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.PolytopeLimits
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.TowerFiltration

namespace FormsAsCovers.Cover.Model
open Grand Grand.Variety GaussianFoundations.Laurent QuaternionForms Filter Topology FormsAsCovers.Tests Sec Tower Stage FormsAsCovers.Graph Grand.Limit
variable {K E E' : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] {r j : ℕ} {X : Variety K E r} {X' : Variety K E' r}

variable (X X') in
structure Inclusion where
  ring : X.Lim →+* X'.Lim
  exp : E →+ E'
  const (c : UltraPower K late) : ring (emb _ _ c) = emb _ _ c
  unit (φ) : ring (X.unit φ) = X'.unit (exp φ)
  mem {D s} : s ∈ X.𝒜 D → ring s ∈ X'.𝒜 fun G => D (G.comp exp)

theorem Inclusion.mem_of_eq (f : Inclusion X X') {D D' s s'} (m : s ∈ X.𝒜 D) (e : s' = f.ring s) (l : ∀ G, D' G = D (G.comp f.exp)) : s' ∈ X'.𝒜 D' := by
  rw [e, funext l]; exact (f.mem m :)

noncomputable def Inclusion.comp {E₀ : Type} [AddCommGroup E₀] [Module ℚ E₀] {X₀ : Variety K E₀ r} (g : Inclusion X X') (f : Inclusion X₀ X) : Inclusion X₀ X' :=
  ⟨g.ring.comp f.ring, g.exp.comp f.exp, by simp [f.const, g.const], by simp [f.unit, g.unit], fun m => g.mem_of_eq (f.mem m :) (RingHom.comp_apply ..) fun _ => rfl⟩

theorem Inclusion.isParams (f : Inclusion X X') {L x y} (l : IsPolytope L) (h : IsParams X L x) (e : ∀ i, (y i : Cen X').1 = f.ring (x i)) :
    IsParams X' (fun G => L (G.comp f.exp)) y := by
  obtain ⟨s, le, ge⟩ := isPolytope_iff.1 l
  refine isParams_of_reaches (φ := fun φ : s => f.exp φ) (l.comp f.exp) (fun i => f.mem_of_eq (h.mem i) (e i) fun _ => rfl) (fun φ G => le φ φ.2 (G.comp f.exp))
    (fun G => let ⟨φ, m, e⟩ := ge (G.comp f.exp); ⟨⟨φ, m⟩, le_of_eq (by simp_all)⟩) fun φ => ?_
  obtain ⟨b, m, eq⟩ := reaches h (le φ φ.2)
  refine ⟨(f.ring <| b ·), fun i => f.mem_of_eq (m i) rfl fun _ => rfl, ?_⟩
  rw [← map_nsmul, ← f.unit, ← eq, map_sum]; simp only [e, map_mul]

variable (X) in
def IsFraction (s : X.Lim) (Q N : Val E → ℝ) (j : ℕ) : Prop :=
  ∃ (σ : X.Limˣ) (c : UltraPower K late), σ.1 ∈ X.𝒜 N ∧ ‖c‖ ≤ (2 ^ j)⁻¹ ∧ s * (σ - emb _ _ c) ∈ X.𝒜 (Q + N)

theorem Inclusion.isFraction (f : Inclusion X X') {s Q N} : IsFraction X s Q N j → IsFraction X' (f.ring s) (fun G => Q (G.comp f.exp)) (fun G => N (G.comp f.exp)) j
  | ⟨σ, c, a, l, b⟩ => ⟨σ.map f.ring.toMonoidHom, c, f.mem a, l, by have := f.mem b; rwa [map_mul, map_sub, f.const] at this⟩

theorem isFraction {s Q N} (p : 0 ≤ N) (l : 2 ^ j * Rk ((X.Γ N).map (X.act s)) (X.Γ (Q + N)) < Rk (X.Γ N) ⊥) : IsFraction X s Q N j := by
  obtain ⟨b, q, m, e, r, z⟩ := exists_greatest (X := X) (fun _ : Unit => ![-s, 1]) ![N, Q + N] 0
  obtain ⟨c, k, u⟩ := exists_isUnit_add (UltraPower K late) (b 0)
  rw [Rk.map_left] at l
  have small : ‖q‖ ≤ (2 ^ j)⁻¹ := le_of_not_ge fun big => l.not_ge <| by
    obtain ⟨c, -, r, e⟩ := exists_half X N j
    grw [← e, reach_const_le (r ▸ big), Sec.reach, Rk.map_bot, ← Rk.self_inf _ (Submodule.comap _ (X.Γ _))]
    gcongr 2 ^ j * Rk _ ?_
    exact fun ξ ⟨m, n⟩ => z ![ξ, s • ξ] (Fin.forall_fin_two.2 ⟨m, n⟩) (by simp)
  replace e : s * b 0 = b 1 := by simpa [neg_add_eq_zero] using e ()
  exact ⟨u.unit, c, add_mem (m 0) (X.𝒜_mono p (X.const_mem c)), by linarith, by simpa [e] using m 1⟩

variable {P : Type} {D U : P → ℝ} {F : P → P} {T T' : Tower K r P}

theorem mem_sec_of_fractions {Q N} {s : T.Ring} {J : ℕ → ℕ} (q : T.Near D Q) (zero : T.Near 0 N) (top : Tendsto J late atTop)
    (f : ∀ n, IsFraction (T.X n) (s n) (Q n) (N n) (J n)) : s ∈ T.sec D := by
  choose σ c mσ small mem using f
  have thin : T.IsNarrow N := fun _ _ r => almost_Γ (T.add r zero) r (by simp)
  have m := ((thin.maps q mem).sub (maps_small (T := T) (t := fun n => emb _ _ (c n)) top (fun n R => by
    obtain ⟨f, -, k, e⟩ := exists_half (T.X n) R (J n)
    grw [← e, reach_const_le (q := emb _ _ f) (by rw [norm_map, k]; exact small n)]) (-s) Q)).mul (thin.inv mσ) T.zero
  rw [add_zero] at m
  refine (mem_sec q).2 ((congrArg _ (funext fun n => ?_)).mp m)
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
  rw [neg_mul, sub_neg_eq_add, ← mul_add, sub_add_cancel, Units.mul_inv_cancel_right]

theorem transfer {g : ∀ n, T.E n →+ T'.E n} (near : ∀ {U Q}, T.Near U Q → T'.Near (U <| F ·) fun n G => Q n (G.comp (g n))) {N : ℕ → T.Deg} (pos : ∀ j, 0 ≤ N j)
    (big : ∀ j, ∃ V, T.Near V (N j) ∧ 0 < T.vol V) (zero : ∀ J : ℕ → ℕ, Tendsto J late atTop → T.Near 0 fun n => N (J n) n) {s : T.Ring} {s' : T'.Ring} (z : s = 0 → s' = 0)
    (h : ∀ᶠ n in late, ∃ f : Inclusion (T.X n) (T'.X n), f.exp = g n ∧ f.ring (s n) = s' n) (m : s ∈ T.sec D) : s' ∈ T'.sec (D <| F ·) := by
  obtain e | ⟨U, Q, q, le, m⟩ := m
  · exact .inl (z e)
  obtain ⟨J, top, f⟩ := exists_slow (F := fun n j => IsFraction (T'.X n) (s' n) (fun G => Q n (G.comp (g n))) (fun G => N j n (G.comp (g n))) j)
    (fun n => ⟨1, 1, one_mem_𝒜 fun G => pos 0 n (G.comp (g n)), by simp, by simp⟩) fun j => by
      obtain ⟨V, low, big⟩ := big j
      filter_upwards [h, (ENNReal.Tendsto.const_mul (a := 2 ^ j) (m low) (by simp)).eventually_lt (ENNReal.tendsto_ofReal (T.tendsto low)) (by simpa)] with n ⟨f, a, e⟩ l
      rw [← a, ← e]
      exact f.isFraction (isFraction (pos j n) (by rwa [Rk_Γ]))
  exact sec_mono (fun p => le (F p)) (mem_sec_of_fractions (near q) (near (zero J top)) top f)

variable {d : ℕ} [Meets d P] {S S' : ℕ → Stage K P}

structure Bounded (F : P → P) : Prop where
  le : ∃ C > 0, ∀ p, weak (F p) ≤ C * weak p
  convex {u : P → ℝ} : IsConvex u → IsConvex (u <| F ·)

theorem Bounded.id : Bounded (id : P → P) := ⟨⟨1, by simp⟩, fun h => h⟩

theorem Bounded.near (b : Bounded F) {g : ∀ n, (S n).E →+ (S' n).E} (h : ∀ᶠ n in late, ∀ p, ((S' n).val p).comp (g n) = (S n).val (F p)) {Q} (q : Stage.Near S D Q) :
    Stage.Near S' (D <| F ·) fun n G => Q n (G.comp (g n)) := by
  obtain ⟨C, pos, le⟩ := b.le
  refine ⟨b.convex q.1, fun n => (q.2 n).comp _, fun ε e => ?_⟩
  filter_upwards [h, q.3 _ (div_pos e pos)] with n h l p
  rw [Function.comp_apply, h]
  exact (l _).trans (by grw [le, ← mul_assoc, div_mul_cancel₀ _ pos.ne'])

theorem Bounded.mem_sec (b : Bounded F) {big big'} {s : (tower S big).Ring} {s' : (tower S' big').Ring} (zero : s = 0 → s' = 0)
    (h : ∀ᶠ n in late, ∃ f : Inclusion (S n).X (S' n).X, (∀ p, ((S' n).val p).comp f.exp = (S n).val (F p)) ∧ f.ring (s n) = s' n) (m : s ∈ (tower S big).sec D) :
    s' ∈ (tower S' big').sec (D <| F ·) := by
  obtain ⟨g, h⟩ := Filter.skolem.1 (h.mono fun n ⟨f, h⟩ => (⟨_, f, rfl, h⟩ :
    ∃ g, ∃ f : Inclusion (S n).X (S' n).X, f.exp = g ∧ (∀ p, ((S' n).val p).comp g = (S n).val (F p)) ∧ f.ring (s n) = s' n))
  obtain ⟨V, B, near, pos⟩ := _root_.id big
  replace near := near.sup .zero
  refine transfer (T := tower S big) (T' := tower S' big') (g := g) (b.near (h.mono fun _ ⟨_, _, h, _⟩ => h)) (N := fun j n => ((1 / (j + 1) : ℚ) : ℝ) • (B ⊔ 0) n)
    (fun j n G => mul_nonneg (by positivity) le_sup_right) (fun j => ⟨_, near.smul (q := fun _ => 1 / (j + 1)) (fun _ => by positivity) tendsto_const_nhds, ?_⟩)
    (fun J top => zero_smul ℝ (V ⊔ 0) ▸ near.smul (q := fun n => 1 / (J n + 1)) (fun _ => by positivity) ?_) zero (h.mono fun _ ⟨f, a, _, e⟩ => ⟨f, a, e⟩) m
  · change 0 < Tests.volume _
    rw [Tests.volume, map_smul, smul_pow, map_smul, smul_eq_mul, mul_div_assoc]; exact mul_pos (by positivity) pos
  · push_cast; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp top

end FormsAsCovers.Cover.Model
