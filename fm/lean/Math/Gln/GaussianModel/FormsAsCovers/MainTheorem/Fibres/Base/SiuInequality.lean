import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.SiuInequality

noncomputable section
namespace FormsAsCovers.Summit.Model
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Finset Tests.Sec

theorem exists_relation {Λ C M k σ : Type} [Ring Λ] [CommRing C] [AddCommGroup M] [Module Λ M] [Module C M] [SMulCommClass C Λ M] [CommRing k] [Algebra k C] [LinearOrder σ]
    [Fintype σ] {t : ℝ → k} {N : ℕ → Submodule Λ M} {u : σ → C} {V : Submodule k C} {f : C} (many : Pairwise fun x y => IsUnit (t x - t y)) (G : QuaternionForms.Gauge Λ)
    (closed : ∀ X Y : Submodule Λ M, Y.FG → G X Y = 0 → X ≤ Y) (fg : ∀ a, (N a).FG) (fin : ∀ a, G (N a) ⊥ ≠ ⊤) (r : ∀ f ∈ V, Raises N f) (mem : ∀ i, u i ∈ V)
    (exact : ExactMod u N ⊥ 0) (up : Raises N f) (unit : IsUnit f) (lt : G (N 1) ⊥ < 2 * G (N 0) ⊥) : ∃ η ∈ N 0, η ≠ 0 ∧ ∀ i, ∃ v ∈ N 0, u i • η = f • v := by
  let I := enlarge N ⊥ f
  have zero (f : C) : Raises (⊥ : ℕ → Submodule Λ M) f := by simp +contextual [Raises]
  have r' (g) (m : g ∈ V) : Raises I g := (r g m).enlarge (zero g)
  have first : I 1 = (N 0).map (Tests.Sec.mul Λ M f) := bot_sup_eq _
  obtain ⟨g, m, generic⟩ := Tests.Sec.exists_generic (N := fun _ : Unit => N) (fun _ => r') many G (fun _ => fin) mem univ
  have inj {v} (p : v ∈ N 1) (q : g • v ∈ I 2) : v ∈ I 1 := by
    refine closed (N 1 ⊓ tors I g 1) _ (first ▸ (fg 0).map _) (nonpos_iff_eq_zero.1 ((G.anti_right ?_).trans ((G.self_inf ..).trans (generic () 1)).le))
      ⟨p, (r' g m).mem_tors.2 ⟨1, by simpa⟩⟩
    exact fun v ⟨p, q⟩ => (exact.enlarge (r _ <| mem ·) (zero <| u ·) up (zero f) fun _ _ _ _ => unit.smul_eq_zero.1).mem (r _ <| mem ·) (r' _ <| mem ·) le_rfl p.1
      (by simpa using q)
  obtain ⟨η, ⟨i, j⟩, ne⟩ : ∃ η ∈ N 0 ⊓ (I 1).comap (Tests.Sec.mul Λ M g), η ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun z => lt.not_ge <| by
    rw [two_mul, ← G.add_of_le (first.trans_le (Submodule.map_le_iff_le_comap.2 fun _ m => up m) : I 1 ≤ N 1) bot_le]
    refine add_le_add ?_ (by rw [first, G.map_bot, LinearMap.ker_eq_bot'.2 fun _ => unit.smul_eq_zero.1])
    rw [← z, G.self_inf, ← G.map_left]
    exact G.mono_left (Submodule.map_le_iff_le_comap.2 fun _ k => r g m k)
  exact ⟨η, i, ne, fun k => (first.le (inj (r _ (mem k) i) (smul_comm (u k) g η ▸ r' _ (mem k) (a := 1) j))).imp fun _ => .imp_right Eq.symm⟩

theorem exists_of_vector {K E ι : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype ι] {d : ℕ} {X : Variety K E d} {A D ξ} (x : ι → Cen X) (m : ξ ∈ X.Γ D) (ne : ξ ≠ 0)
    (h : ∀ i, (x i).1 • ξ ∈ X.Γ A) : ∃ σ, IsUnit σ ∧ ∀ i, (x i).1 * σ ∈ X.𝒜 A := by
  classical
  have := X.exists_isUnit (g := fun k (j : Option ι) => j.elim (-(x k).1) fun j => if j = k then 1 else 0) (p := (·.elim 1 0)) (D := (·.elim D fun _ => A))
    (ξ := (·.elim ξ fun k => (x k).1 • ξ))
  simp only [Option.forall, Fintype.sum_option, Option.elim, Pi.zero_apply] at this
  obtain ⟨σ, m, e, unit⟩ := this (fun k => ⟨fun s => .neg_left (Subring.mem_center_iff.1 (x k).2 s).symm, fun j s => by split <;> simp⟩) (by simp) ⟨m, h⟩ (by simp) (by simpa)
  exact ⟨σ none, by simpa using unit, fun i => Set.mem_of_eq_of_mem (by simpa [neg_add_eq_zero] using e i) (m.2 i)⟩

theorem exists_quotient {K E : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {A B x} (a : IsPolytope A) (b : IsPolytope B)
    (par : IsParams X B x) (h : X.vol (A + B) < 2 * X.vol A) : ∃ σ, IsUnit σ ∧ ∀ i, (x i).1 * σ ∈ X.𝒜 A := by
  obtain ⟨⟨φ, -, le⟩, t, many⟩ := And.intro (b.exists_vertex 0) (exists_scalars X)
  have up {f : Cen X} (m : f.1 ∈ X.𝒜 B) : Raises (fun k : ℕ => X.Γ (A + k • B)) f := fun k v h => X.Γ_mono (le_of_eq (by module)) (m _ v h)
  have mem {f} (m : f ∈ Submodule.span (scalars X) (.range x)) : f.1 ∈ X.𝒜 B := Submodule.span_induction (p := fun (f : Cen X) _ => f.1 ∈ X.𝒜 B)
    (by rintro _ ⟨i, rfl⟩; exact par.mem i) (X.𝒜 B).zero_mem (fun _ _ _ _ => (X.𝒜 B).add_mem) (fun c _ _ h => zero_add B ▸ X.mul_mem c.2 h) m
  obtain ⟨η, i, ne, k⟩ := exists_relation (u := x) (V := .span (scalars X) (.range x)) (N := fun k : ℕ => X.Γ (A + k • B)) (f := cenUnit X φ) many Rk (fun _ _ => le_of_Rk X)
    (fun _ => X.fg_Γ _) (fun _ => Rk_ne_top (X.fg_Γ _) _) (fun _ m => up (mem m)) (fun i => Submodule.subset_span ⟨i, rfl⟩) (par.exact a) (up (X.unit_mem le))
    ((cenUnit X).val_isUnit φ) (by
      rwa [X.Rk_Γ, X.Rk_Γ, one_smul, zero_smul, add_zero, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show 0 ≤ X.vol _ from ENNReal.toReal_nonneg)])
  simp only [zero_smul, add_zero] at i k
  have all (j) : (x j).1 • X.unit (-φ) • η ∈ X.Γ A := by
    obtain ⟨v, m, e : (x j).1 • η = X.unit φ • v⟩ := k j
    rwa [smul_smul, ← Subring.mem_center_iff.1 (x j).2, mul_smul, e, smul_smul, ← X.unit.map_add_eq_mul, neg_add_cancel, X.unit.map_zero_eq_one, one_smul]
  have inv := X.unit_mem (φ := -φ) fun _ => le_rfl
  exact exists_of_vector x (inv A η i) (mt (X.unit.val_isUnit (-φ)).smul_eq_zero.1 ne) all

theorem Effective.sub {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {A B : P → ℝ} (a : IsConvex A) (b : IsConvex B) (h : X.vol (A + B) < 2 * X.vol A) :
    X.Effective (A - B) := fun Y => by
  obtain ⟨x, chart, -⟩ := Y.all.params b
  suffices k : ∃ t : Y.Ring, IsUnit t ∧ ∀ i, x i * t ∈ Y.all.sec A from
    k.imp fun t => .imp_right fun k => ⟨B, A, b, a, by simp, fun _ => Over.mul_mem_of_chart chart b k a (add_comm ..).le⟩
  obtain ⟨(L : ∀ k, Val (X.E k) → ℝ), y, l, params, rfl⟩ := chart
  obtain ⟨Q, q⟩ := X.exists_near a
  have (k : ℕ) : ∃ σ : (Y.variety k).Lim, IsUnit σ ∧ ((Y.variety k).vol (Q k + L k) < 2 * (Y.variety k).vol (Q k) → ∀ i, (y k i).1 * σ ∈ (Y.variety k).𝒜 (Q k)) :=
    (em _).elim (fun lt => (exists_quotient (q.2 k) (Y.tower.polytope l k) (params k) lt).imp fun _ => .imp_right fun h _ => h) fun lt => ⟨1, isUnit_one, (absurd · lt)⟩
  choose t unit late using this
  refine ⟨t, Pi.isUnit_iff.2 unit, fun i => (Tests.Tower.mem_sec (T := Y.tower) q).2 fun _ R _ => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [(Y.tower.tendsto (q.add l)).eventually_lt ((Y.tower.tendsto q).const_mul 2) h] with k lt
  exact (Rk.eq_zero (map_le_Γ (late k lt i) _)).symm

end FormsAsCovers.Summit.Model
