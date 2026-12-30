import Gln.GaussianModel.AllRanks.Variety.CommonDenominators
import Gln.GaussianModel.Foundations.Ultralimits.Diagonal
import Gln.GaussianModel.QuaternionForms.Length.Packing.Tensor
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Basic.TightFamilies
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.GeneratedField

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology

variable {I J K F R G ι κ : Type} [OpField K] [OpField F] [OpField R] [OpField G] {U : Ultrafilter I}

variable (I R) in
abbrev Fam : Type := onSites (I → R) univ

instance : MulSemiringAction 𝔖 (Fam I R) where
  smul g x := ⟨g • x.1, (x.2.image g).mono (subset_univ _)⟩
  one_smul x := Subtype.ext (one_smul 𝔖 x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.1 y.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g x y := Subtype.ext (smul_mul' g x.1 y.1)

instance : Nominal (Fam I R) := ⟨fun x => Lies.of (x := x.1) x.2 fun _ e => Subtype.ext e⟩

theorem tendsto_norm_lim (x : I → R) : Tendsto (fun i => ‖x i‖) U (𝓝 (limUnder U fun i => ‖x i‖)) :=
  tendsto_nhds_limUnder <| ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds' (U.map fun i => ‖x i‖)
    (Ultrafilter.mem_map.2 (univ_mem' fun _ => ⟨norm_nonneg _, GaussianFoundations.Laurent.rank_le_one _⟩))).imp fun _ => And.right

variable (U R) in
def preField : PreField (Fam I R) :=
  have at' {x y : Fam I R} (h : x = y) i : x.1 i = y.1 i := by rw [h]
  have ap {x y : Fam I R} (h : x ⫫ y) i : x.1 i ⫫ y.1 i := ((h.symm.of fun _ e => at' e i).symm).of fun _ e => at' e i
  have t := tendsto_norm_lim (R := R) (U := U)
  { rank x := limUnder U fun i => ‖x.1 i‖
    one := Tendsto.limUnder_eq (by simp)
    add_le x y := le_of_tendsto_of_tendsto' (t _) ((t x).add (t y)) fun _ => norm_add_le ..
    mul_le_left _ _ := le_of_tendsto_of_tendsto' (t _) (t _) fun _ => rank_mul_le_left ..
    mul_le_right _ _ := le_of_tendsto_of_tendsto' (t _) (t _) fun _ => rank_mul_le_right ..
    add {e f} a b c d := (((t e).add (t f)).congr fun i => (rank_add (at' a i) (at' b i) (at' c i) (at' d i)).symm).limUnder_eq
    regular x ε p := by
      obtain ⟨y, l, e⟩ := Family.choice (P := fun i (y : R) => x.1 i * y * x.1 i = x.1 i) x.2 (fun i => OpField.regular _)
        fun g i y h e => by simpa [h] using congrArg (g • ·) e
      obtain ⟨y, e⟩ : ∃ y, x * y * x = x := ⟨⟨y, l⟩, Subtype.ext (funext e)⟩
      exact ⟨y * x * y, by linear_combination (norm := noncomm_ring) y * e * (y * x * y + y), (Tendsto.limUnder_eq (by simp only [← mul_assoc, e]; simp)).trans_lt p⟩
    lies := Nominal.lies
    commute h := Subtype.ext (funext fun i => (ap h i).commute)
    tensor {e f} _ _ h := (((t e).mul (t f)).congr fun i => (ap h i).rank_mul.symm).limUnder_eq
    exists_fraction := let ⟨x, h⟩ := OpField.exists_fraction (R := R)
      ⟨⟨fun _ => x, (Nominal.lies x).of fun _ e => funext fun _ => e⟩, by simpa only [tendsto_const_nhds.limUnder_eq]⟩
    swaps g T x c f := by
      obtain ⟨S, -, s, l⟩ := (lies_pi.2 fun n => (x n).2).exists_countable
      obtain ⟨θ, k, e⟩ := Family.choice_on (P := fun i (θ : R × R) => θ.1 * θ.2 = 1 ∧ Lies Tᶜ θ.1 ∧ ∀ n, θ.1 * (x n).1 i = g • (x n).1 i * θ.1)
        (c.union (s.union (s.image g))) (fun i => let ⟨θ, u, l, e⟩ := OpField.swaps g T (fun n => (x n).1 i) c f; ⟨(θ, _), u.mul_val_inv, l, e⟩)
        fun h f i θ ⟨u, o, e⟩ => ⟨by simp [← smul_mul', u], (o.image h).mono fun _ ⟨t, n, e⟩ m => n (h.injective ((f _ (.inl m)).trans e.symm) ▸ m), fun n => by
          simpa [((l.apply n).apply i).fixed fun t m => f t (.inr (.inl m)), (((l.apply n).apply i).image g).fixed fun t m => f t (.inr (.inr m))]
            using congrArg (h • ·) (e n)⟩
      obtain ⟨A, -, a, o⟩ := k.exists_countable
      refine ⟨⟨fun i => (θ i).1, Family.lies_of k fun _ _ => congrArg Prod.fst⟩, isUnit_iff_exists.2 ⟨⟨fun i => (θ i).2,
        Family.lies_of k fun _ _ => congrArg Prod.snd⟩, Subtype.ext (funext fun i => (e i).1), Subtype.ext (funext fun i => mul_eq_one_symm (e i).1)⟩,
        ⟨A ∩ Tᶜ, inter_subset_right, a.mono inter_subset_left, fun h f => ?_⟩, fun n => Subtype.ext (funext fun i => (e i).2.2 n)⟩
      exact Subtype.ext (funext fun i => ((lies_prod.1 (o.apply i)).1.inter (e i).2.1).fixed f) }

variable (U R) in
def Power : Type := (preField R U).Completion

instance : OpField (Power R U) := (preField R U).instOpFieldCompletion

def Rep (x : I → R) (s : Power R U) : Prop := ∃ h : Lies univ x, (preField R U).of ⟨x, h⟩ = s

namespace Rep

variable {x y : I → R} {s t : Power R U}

theorem zero : Rep (fun _ => 0) (0 : Power R U) := ⟨_, map_zero (preField R U).of⟩

theorem one : Rep (fun _ => 1) (1 : Power R U) := ⟨_, map_one (preField R U).of⟩

theorem add : Rep x s → Rep y t → Rep (fun i => x i + y i) (s + t) := by rintro ⟨h, rfl⟩ ⟨k, rfl⟩; exact ⟨_, map_add (preField R U).of ⟨x, h⟩ ⟨y, k⟩⟩

theorem sub : Rep x s → Rep y t → Rep (fun i => x i - y i) (s - t) := by rintro ⟨h, rfl⟩ ⟨k, rfl⟩; exact ⟨_, map_sub (preField R U).of ⟨x, h⟩ ⟨y, k⟩⟩

theorem mul : Rep x s → Rep y t → Rep (fun i => x i * y i) (s * t) := by rintro ⟨h, rfl⟩ ⟨k, rfl⟩; exact ⟨_, map_mul (preField R U).of ⟨x, h⟩ ⟨y, k⟩⟩

theorem smul (g : 𝔖) : Rep x s → Rep (fun i => g • x i) (g • s) := by rintro ⟨h, rfl⟩; exact ⟨_, (preField R U).of_smul g ⟨x, h⟩⟩

protected theorem move (J : Site ↪ Site) : Rep x s → Rep (fun i => move J (x i)) (move J s) := by
  rintro ⟨h, rfl⟩
  obtain ⟨x, rfl⟩ : ∃ y : Fam I R, y.1 = x := ⟨⟨x, h⟩, rfl⟩
  rw [← funext fun i => map_move J (fun x : Fam I R => x.1 i) (fun _ _ => rfl) x]
  exact ⟨(move J x).2, map_move J _ (preField R U).of_smul x⟩

theorem tendsto : Rep x s → Tendsto (fun i => ‖x i‖) U (𝓝 ‖s‖) := by
  rintro ⟨h, rfl⟩; exact (tendsto_norm_lim x).trans (congrArg 𝓝 ((preField R U).rank_of ⟨x, h⟩)).ge

theorem sum [Fintype ι] {x : ι → I → R} {s : ι → Power R U} (h : ∀ a, Rep (x a) (s a)) : Rep (fun i => ∑ a, x a i) (∑ a, s a) := by
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact zero
  | cons a _ _ k => simpa only [Finset.sum_cons] using (h a).add k

theorem eq_iff (h : Rep x s) (k : Rep y t) : s = t ↔ Tendsto (fun i => x i - y i) U (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, ← norm_sub_eq_zero_iff]
  exact ⟨fun e => e ▸ (h.sub k).tendsto, tendsto_nhds_unique (h.sub k).tendsto⟩

end Rep

theorem exists_rep [GaussianFoundations.Unbounded (U : Filter I)] (s : Power R U) : ∃ x, Rep x s := by
  have this (n : ℕ) : ∃ x t, Rep x t ∧ dist s t < 1 / (n + 1) :=
    let ⟨x, h⟩ := (preField R U).denseRange_of.exists_dist_lt s (Nat.one_div_pos_of_nat (n := n)); ⟨x, _, ⟨x.2, rfl⟩, h⟩
  choose x t r d using this
  obtain ⟨k, h⟩ := GaussianFoundations.exists_diagonal_nat (l := U) (A := fun _ => ℕ) (p := fun n i k => ‖x k i - x n i‖ ≤ 2 * (1 / (n + 1))) fun k =>
    ((finite_Iic k).eventually_all (p := fun n i => ‖x k i - x n i‖ ≤ 2 * (1 / (n + 1))) |>.2 fun n (l : n ≤ k) => ((r k).sub (r n)).tendsto.eventually_le_const (by
      linarith [d k, d n, Nat.one_div_le_one_div (α := ℝ) l, dist_eq_norm (t k) (t n), dist_triangle_left (t k) (t n) s])).mono fun i h => ⟨k, h⟩
  obtain ⟨u, e⟩ : ∃ u : Power R U, Rep (fun i => x (k i) i) u := ⟨_, (lies_pi.2 fun n => (r n).1).of fun _ e => funext fun i => congrFun₂ e _ i, rfl⟩
  refine ⟨_, dist_le_zero.1 ((ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3) fun n => ?_).trans (by simp) : dist u s ≤ 0) ▸ e⟩
  linarith [le_of_tendsto (e.sub (r n)).tendsto (h n), d n, dist_eq_norm u (t n) ▸ dist_triangle_right u s (t n)]

theorem exists_hom {f : I → F → R} (lies : ∀ s, Lies univ (f · s)) (one : Tendsto (fun i => f i 1 - 1) U (𝓝 0))
    (add : ∀ s t, Tendsto (fun i => f i (s + t) - (f i s + f i t)) U (𝓝 0)) (mul : ∀ s t, Tendsto (fun i => f i (s * t) - f i s * f i t) U (𝓝 0))
    (smul : ∀ (g : 𝔖) s, Tendsto (fun i => f i (g • s) - g • f i s) U (𝓝 0)) : ∃ φ : F →ₒ Power R U, ∀ s, Rep (f · s) (φ s) := by
  choose φ r using fun s => (⟨_, lies s, rfl⟩ : ∃ t : Power R U, Rep (f · s) t)
  let ψ : F →+* Power R U := .mk' ⟨⟨φ, ((r 1).eq_iff .one).2 one⟩, fun s t => ((r _).eq_iff ((r s).mul (r t))).2 (mul s t)⟩
    fun s t => ((r _).eq_iff ((r s).add (r t))).2 (add s t)
  exact ⟨⟨ψ, fun g s => ((r _).eq_iff ((r s).smul g)).2 (smul g s), norm_hom ψ⟩, r⟩

variable (R U) in
theorem exists_diag : ∃ φ : R →ₒ Power R U, ∀ s, Rep (fun _ => s) (φ s) :=
  exists_hom (f := fun _ s => s) (fun s => (Nominal.lies s).of fun _ e => funext fun _ => e) (by simp) (by simp) (by simp) (by simp)

variable (U) in
def Power.diag : R →ₒ Power R U := (exists_diag R U).choose

theorem Rep.const (s : R) : Rep (fun _ => s) (Power.diag U s) := (exists_diag R U).choose_spec s

variable (R ι κ) in
theorem exists_pack [Fintype ι] [Fintype κ] {T : Set Site} (c : T.Countable) : ∃ (u : ι → R) (v : κ → R) (r : ℝ), ∀ {R' : Type} [OpField R'] (φ : R →ₒ R')
    (a : ι → κ → R'), Lies T a → Mx.rk (.of a) = ‖∑ i, ∑ j, φ (u i) * a i j * φ (v j)‖ / r := by
  classical
  obtain ⟨E, e, -, n⟩ := exists_matrix_units R (Option (ι ⊕ κ))
  obtain ⟨g, o⟩ := exists_copy_off (E none none) c
  refine ⟨fun i => g • E (some (.inl i)) none, fun j => g • E none (some (.inr j)), ‖E none none‖, fun φ a l => ?_⟩
  let P {α} (f : α ↪ ι ⊕ κ) : Mx.Packing (φ (g • E none none)) α := by
    refine ⟨fun i => φ (g • E (f i) none), fun i => φ (g • E none (f i)), ?_, ?_, ?_, ?_⟩ <;> simp +contextual [-map_smul, ← map_mul, ← smul_mul', e]
  exact eq_div_of_mul_eq (by rw [n]; positivity) (.symm ((Mx.rk_pack (a := .of a) (P .inl) (P .inr) ((φ.lies_iff.2 o).apart l disjoint_compl_left)).trans
    (by simp [mul_comm])))

theorem Rep.tendsto_rk [Fintype ι] [Fintype κ] {a : ι → κ → I → R} {s : ι → κ → Power R U} (h : ∀ i j, Rep (a i j) (s i j)) :
    Tendsto (fun ω => Mx.rk (.of (a · · ω))) U (𝓝 (Mx.rk (.of s))) := by
  obtain ⟨T, -, c, l⟩ := (lies_prod.2 ⟨lies_pi.2 fun i => lies_pi.2 fun j => (h i j).1, Nominal.lies s⟩).exists_countable
  obtain ⟨u, v, r, pack⟩ := exists_pack R ι κ c
  rw [pack (Power.diag U) s (lies_prod.1 l).2]
  refine ((sum fun i => sum fun j => ((const _).mul (h i j)).mul (const _)).tendsto.div_const _).congr fun ω => (pack (.id R) _ ?_).symm
  exact (lies_prod.1 l).1.of fun _ e => funext₂ fun i j => congrFun₃ e i j ω

theorem tendsto_rk_mk [Countable I] [Fintype ι] [Fintype κ] (U : Ultrafilter I) (a : ι → κ → I → R) :
    Tendsto (fun ω => Mx.rk (.of (a · · ω))) U (𝓝 (Mx.rk (.of fun i j => UltraPower.mk U (a i j)))) := by
  obtain ⟨T, c, l⟩ := exists_lies (a, fun i j => UltraPower.mk U (a i j))
  obtain ⟨u, v, r, pack⟩ := exists_pack R ι κ c
  simp only [pack (UltraPower.diag U) _ (lies_prod.1 l).2, ← UltraPower.mk_const, ← map_mul, ← map_sum]
  refine ((UltraPower.tendsto_rank U _).div_const _).congr fun ω => ?_
  simp [pack (.id R) (a · · ω) ((lies_prod.1 l).1.of fun _ e => funext₂ fun i j => congrFun₃ e i j ω)]

theorem tendsto_hom (j : K →ₒ R) {l : Filter I} {x : I → K} (h : Tendsto x l (𝓝 0)) : Tendsto (fun i => j (x i)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢; simpa

theorem exists_lift (i : G →ₒ R) (φ : F →ₒ R) (h : ∀ s, φ s ∈ range i) : ∃ ψ : F →ₒ G, ∀ s, i (ψ s) = φ s := by
  choose ψ e using h
  exact ⟨⟨.mk' ⟨⟨ψ, i.injective (by simp [e])⟩, fun _ _ => i.injective (by simp [e])⟩ fun _ _ => i.injective (by simp [e]),
    fun g s => i.injective (show i (ψ (g • s)) = i (g • ψ s) by simp [e]), norm_hom _⟩, e⟩

variable [Consts K F] {p : I → F → K}

theorem IsPoints.comp (h : IsPoints U p) {W : Ultrafilter J} {f : J → I} (t : Tendsto f W U) : IsPoints W fun w => p (f w) :=
  ⟨fun a => (h.const a).comp t, fun _ _ => (h.add ..).comp t, fun _ _ => (h.mul ..).comp t, fun _ _ => (h.smul ..).comp t,
    fun s => (h.lies s).of fun _ e => funext fun _ => congrFun e _⟩

theorem IsPoints.exists_hom (h : IsPoints U p) (j : K →ₒ R) :
    ∃ φ : F →ₒ Power R U, (∀ s, Rep (fun ω => j (p ω s)) (φ s)) ∧ ∀ a, φ (emb K F a) = Power.diag U (j a) :=
  (Variety.exists_hom (f := fun ω s => j (p ω s)) (fun s => Family.lies_of (h.lies s) fun _ _ e => by rw [← map_smul, e])
    (by simpa using tendsto_hom j (h.const 1)) (fun s t => by simpa using tendsto_hom j (h.add s t)) (fun s t => by simpa using tendsto_hom j (h.mul s t))
    fun g s => by simpa using tendsto_hom j (h.smul g s)).imp fun _ r => ⟨r, fun a => ((r _).eq_iff (.const _)).2 (by simpa using tendsto_hom j (h.const a))⟩

variable (K F) in
theorem HasPoints.exists_unbounded [h : HasPoints K F] :
    ∃ (I : Type) (U : Ultrafilter I) (p : I → F → K), GaussianFoundations.Unbounded (U : Filter I) ∧ IsPoints U p :=
  let ⟨I, U, _, h⟩ := h.points
  ⟨I × ℕ, .of (↑U ×ˢ atTop), _, ⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩, h.comp (tendsto_fst.mono_left (Ultrafilter.of_le _))⟩

theorem HasPoints.of_power [h : HasPoints K F] [Consts K G] [Serves K G] [GaussianFoundations.Unbounded (U : Filter I)] (i : G →ₒ Power F U)
    (e : ∀ a, i (emb K G a) = Power.diag U (emb K F a)) : HasPoints K G := by
  obtain ⟨J, V, p, h⟩ := h.points
  obtain ⟨φ, r, c⟩ := h.exists_hom (.id K)
  choose y hy using fun s => exists_rep (i s)
  have this s : ∃ x : I → J → K, Lies univ x ∧ ∀ ω, Rep (x ω) (φ (y s ω)) := by
    obtain ⟨x, l, k⟩ := Family.choice (P := fun ω (x : Fam J K) => Rep x.1 (φ (y s ω))) (hy s).1 (fun ω => ⟨⟨_, (r _).1⟩, r _⟩)
      fun g ω x e r => by simpa only [← map_smul, e] using! r.smul g
    exact ⟨fun ω => (x ω).1, Family.lies_of l fun _ _ => congrArg Subtype.val, k⟩
  choose x l hx using this
  obtain ⟨W, iff⟩ : ∃ W : Ultrafilter (I × J), ∀ P : I × J → Prop, (∀ᶠ q in W, P q) ↔ ∀ᶠ ω in U, ∀ᶠ j in V, P (ω, j) :=
    ⟨U.bind fun ω => V.map (ω, ·), fun _ => .rfl⟩
  have key {x' : I → J → K} {y' : I → F} s (b : Rep y' (i s)) (d : ∀ ω, Rep (x' ω) (φ (y' ω))) : Tendsto (fun q : I × J => x s q.1 q.2 - x' q.1 q.2) W (𝓝 0) := by
    refine NormedAddGroup.tendsto_nhds_zero.2 fun ε q => (iff _).2 ?_
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 (((hy s).eq_iff b).1 rfl) ε q] with ω l
    exact ((hx s ω).sub (d ω)).tendsto.eventually_lt_const (by rwa [← map_sub, φ.rank_map])
  refine ⟨_, W, fun q s => x s q.1 q.2, fun a => ?_, fun s t => ?_, fun s t => ?_, fun g s => ?_, fun s => (l s).of fun _ e => funext fun q => congrFun₂ e q.1 q.2⟩
  · exact key (x' := fun _ _ => a) (y' := fun _ => emb K F a) (emb K G a) (by rw [e]; exact .const _) fun _ => by rw [c]; exact .const a
  · exact key (x' := fun ω j => x s ω j + x t ω j) (y' := fun ω => y s ω + y t ω) (s + t) (by rw [map_add]; exact (hy s).add (hy t))
      fun ω => by rw [map_add]; exact (hx s ω).add (hx t ω)
  · exact key (x' := fun ω j => x s ω j * x t ω j) (y' := fun ω => y s ω * y t ω) (s * t) (by rw [map_mul]; exact (hy s).mul (hy t))
      fun ω => by rw [map_mul]; exact (hx s ω).mul (hx t ω)
  · exact key (x' := fun ω j => g • x s ω j) (y' := fun ω => g • y s ω) (g • s) (by rw [map_smul]; exact (hy s).smul g)
      fun ω => by rw [map_smul]; exact (hx s ω).smul g

theorem exists_serves (k : K →ₒ R) : ∃ (G : Type) (_ : OpField G) (_ : Consts K G) (i : G →ₒ R), Serves K G ∧ (∀ a, i (emb K G a) = k a) ∧
    (∀ s, (∀ g : 𝔖, g • s = s) → s ∈ range i) ∧ ∀ (F : Type) [OpField F] [Consts K F] [Serves K F] (φ : F →ₒ R),
      (∀ a, φ (emb K F a) = k a) → ∃ ψ : F →ₒ G, (∀ s, i (ψ s) = φ s) ∧ ∀ a, ψ (emb K F a) = emb K G a := by
  obtain ⟨G, _, i, c, r⟩ := SubAux.exists_served k
  obtain ⟨j, e⟩ := exists_lift i k fun a => r.ge (SubAux.map_mem_served a)
  let _ : Consts K G := ⟨j⟩
  have : Serves K G := ⟨fun g T x n f => by
    obtain ⟨θ, m, u, l, h⟩ := CField.swaps_const g T x n f
    obtain ⟨a, k⟩ := c.le ⟨θ, m, rfl⟩
    obtain rfl := i.injective ((e a).trans k)
    exact ⟨a, by simpa [isUnit_iff_rank] using u, j.lies_iff.1 l, h⟩⟩
  refine ⟨G, _, inferInstance, i, this, e, fun s f => r.ge fun g => ⟨1, by simp [f]⟩, fun F' _ _ _ φ h => ?_⟩
  refine (exists_lift i φ fun s => r.ge fun g => ?_).imp fun ψ k => ⟨k, fun a => i.injective ((k _).trans ((h a).trans (e a).symm))⟩
  obtain ⟨θ, u, -, k⟩ := Serves.out (K := K) g ∅ (fun _ => s) countable_empty nofun
  exact ⟨θ, u, by simpa [h] using congrArg φ (k 0)⟩

end Grand.Variety
