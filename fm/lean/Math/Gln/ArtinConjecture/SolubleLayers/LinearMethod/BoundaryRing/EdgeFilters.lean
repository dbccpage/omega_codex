import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Edge
open ArtinSoluble.L.Pow ArtinSoluble.L.Chars
variable {p : ℕ} [hp : Fact p.Prime] {α G H C C' : Type} [CommGroup G] [TopologicalSpace G] [CommGroup H]
  [TopologicalSpace H] [NormedField C] [NormedField C'] {r : ℝ} {c c' : ℕ} {χ : Chars G C}
  {E : Edge p G} {E' : Edge p H} {φ : G →ₜ* H}

theorem IsHom.comp {K : Type} [CommGroup K] [TopologicalSpace K] {E'' : Edge p K} {ψ : H →ₜ* K} (k : E'.IsHom E'' ψ)
    (h : E.IsHom E' φ) : E.IsHom E'' (ψ.comp φ) :=
  ⟨fun d hd => k.mem _ (h.mem d hd), fun d hd => (k.ker _ (h.mem d hd)).trans (h.ker d hd)⟩
theorem IsHom.of_mul (h : ∀ d ∈ E.D, φ d ∈ E'.D) {a : ℚ_[p]} (ha : a ≠ 0)
    (k : ∀ d ∈ E.D, (E'.ℓ (φ d)).toAdd = a * (E.ℓ d).toAdd) : E.IsHom E' φ :=
  ⟨h, fun d hd => by rw [← toAdd_eq_zero, k d hd]; simp [ha]⟩
theorem θ_comp (h : ∀ g, E'.ℓ (φ g) = E.ℓ g) (z : Roots p C) (n : ℕ) : (E'.θ z n).comp φ = E.θ z n :=
  ext_val fun g => by simp [θ_apply, h]
theorem θ_comp_zpow {k : ℤ} (h : ∀ g, E'.ℓ (φ g) = E.ℓ g ^ k) (z : Roots p C) (n : ℕ) : (E'.θ z n).comp φ = E.θ z n ^ k :=
  ContinuousMonoidHom.ext fun g => by
    rw [Chars.zpow_apply, θ_apply, ← map_zpow, ← ofAdd_zsmul, ← smul_div_assoc, ← toAdd_zpow, ← h]; rfl
theorem Far.of_forall {P : ℕ → Chars G C → Prop} (h : ∀ n δ, Even n → P n δ) : E.Far P := fun _ _ => .of_forall fun n e δ _ => h n δ e
theorem Far.of_eventually {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : E.Far fun n (_ : Chars G C) => P n :=
  fun _ _ => h.mono fun _ h _ _ _ => h
theorem Far.all [Finite α] {P : α → ℕ → Chars G C → Prop} (h : ∀ i, E.Far (P i)) : E.Far fun n δ => ∀ i, P i n δ :=
  E.far_iff.2 (eventually_all.2 fun i => E.far_iff.1 (h i))
theorem Far.shift {P : ℕ → Chars G C → Prop} {k : ℕ} (hk : Even k) : (E.Far fun n δ => P (n + k) δ) ↔ E.Far P :=
  forall₂_congr fun r _ => by
    conv_rhs => rw [← map_add_atTop_eq_nat k]
    simp only [eventually_map, Nat.even_add, hk, iff_true]
theorem Far.comp {P : ℕ → Chars G C → Prop} (h : E.Far P) (hφ : ∀ d ∈ E.D, φ d ∈ E'.D) : E'.Far fun n δ => P n (δ.comp φ) :=
  fun r hr => (h r hr).mono fun _ h e _ k => h e _ (comp_mem_ball hφ k)

variable (E)
instance far_neBot : (E.far C).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h =>
  let ⟨_, e, h⟩ := (Nat.frequently_even.and_eventually (h 0 one_pos)).exists; ⟨_, h e 1 (one_mem_ball le_rfl)⟩
theorem θ_eq_one (z : Roots p C) (n : ℕ) {g : G} (h : E.ℓ g = 1) : E.θ z n g = 1 := by simp [θ_apply, h]
theorem θ_pow (z : Roots p C) (n k : ℕ) : E.θ z (n + k) ^ p ^ k = E.θ z n := ContinuousMonoidHom.ext fun g => by
  have : (p : ℚ_[p]) ≠ 0 := by simp [hp.out.ne_zero]
  rw [Chars.pow_apply, θ_apply, θ_apply, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, pow_add, Nat.cast_pow]
  congr 2; field_simp
theorem θ_eventually (z : Roots p C) (n : ℕ) : ∀ᶠ g in 𝓝 1, E.θ z n g = 1 :=
  ((continuous_ofAdd.comp ((continuous_toAdd.comp (map_continuous E.ℓ)).div_const ((p : ℚ_[p]) ^ n))).tendsto' 1 1
    (by simp)).eventually z.eventually_eq_one
theorem isOfFinOrder_θ [IsTopologicalGroup G] [CompactSpace G] (z : Roots p C) (n : ℕ) : IsOfFinOrder (E.θ z n) :=
  isOfFinOrder_of_eventually (E.θ_eventually z n)
theorem map_θ (f : C →+* C') (hf) (z : Roots p C) (n : ℕ) : Chars.map f hf (E.θ z n) = E.θ (z.map f) n := ext_val fun _ => rfl
@[simp] theorem t_map (f : C →+* C') (hf) (χ : Chars G C) : E.t (Chars.map f hf χ) = f (E.t χ) := by simp [t]
@[simp] theorem map_mem_nearSet (f : C →+* C') (hf) : Chars.map f hf χ ∈ E.nearSet C' c ↔ χ ∈ E.nearSet C c :=
  and_congr (by rw [t_map, hf]) (by simp only [t_map, hf, norm_map_sub_one])

def top [IsFiniteZpModule p G] : Edge p G := .of E.ℓ ⊤ (.subgroup ⊤ isClosed_univ) ⟨E.γ, trivial, E.ℓ_γ⟩
@[simp] theorem top_ℓ [IsFiniteZpModule p G] : E.top.ℓ = E.ℓ := rfl
@[simp] theorem top_D [IsFiniteZpModule p G] : E.top.D = ⊤ := rfl
@[simp] theorem top_θ [IsFiniteZpModule p G] (z : Roots p C) : E.top.θ z = E.θ z := rfl
theorem isHom_top [IsFiniteZpModule p G] : E.IsHom E.top (.id G) := by exact ⟨fun _ _ => trivial, fun _ _ => Iff.rfl⟩

def along (δ : Chars G C) : Filter (Chars G C) := E.near C ⊓ 𝓟 {χ | ∀ g, E.ℓ g = 1 → χ g = δ g}
theorem along_le (δ : Chars G C) : E.along δ ≤ E.near C := by exact inf_le_left

variable (C) in
theorem eventually_nearSet (c : ℕ) : ∀ᶠ χ in E.near C, χ ∈ E.nearSet C c := mem_iInf_of_mem c (mem_principal_self _)
theorem tendsto_near {l : Filter α} {f : α → Chars G C} : Tendsto f l (E.near C) ↔ ∀ c, ∀ᶠ i in l, f i ∈ E.nearSet C c := by
  simp only [near, tendsto_iInf, tendsto_principal]
theorem tendsto_map (f : C →+* C') (hf) : Tendsto (Chars.map f hf) (E.near C) (E.near C') :=
  E.tendsto_near.2 (by simpa only [map_mem_nearSet] using E.eventually_nearSet C)
theorem t_ne_zero [NeZero c] (h : χ ∈ E.nearSet C c) : E.t χ ≠ 0 := fun e =>
  (inv_p_pos p).not_ge (h.1.trans (by simp [e, NeZero.ne c]))
variable (C) in
theorem eventually_le_pow (hr : r < 1) (c : ℕ) : ∀ᶠ χ in E.near C, r ≤ ‖E.t χ‖ ^ c := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_p_pos p) hr
  exact (E.eventually_nearSet C (c * k)).mono fun χ h =>
    (lt_of_pow_lt_pow_left₀ k (by positivity) ((hk.trans_le h.1).trans_eq (pow_mul ..))).le

variable [IsUltrametricDist C] [NormedAlgebra ℚ_[p] C]
theorem norm_t_lt (χ : Chars G C) : ‖E.t χ‖ < 1 :=
  norm_sub_one_lt (χ.comp E.incl) ⟨_, E.γ_mem⟩
theorem norm_lt_of_mem (χ : Chars G C) {d : G} (hd : d ∈ E.D) : ‖(χ d : C) - 1‖ < 1 := norm_sub_one_lt (χ.comp E.incl) ⟨d, hd⟩
theorem pow_t_anti (χ : Chars G C) (h : c ≤ c') : ‖E.t χ‖ ^ c' ≤ ‖E.t χ‖ ^ c :=
  pow_le_pow_of_le_one (norm_nonneg _) (E.norm_t_lt χ).le h
theorem pow_t_lt (χ : Chars G C) (c : ℕ) [NeZero c] : ‖E.t χ‖ ^ c < 1 := pow_lt_one₀ (norm_nonneg _) (E.norm_t_lt χ) (NeZero.ne c)
theorem nearSet_anti (h : c ≤ c') : E.nearSet C c' ⊆ E.nearSet C c := fun χ k =>
  ⟨k.1.trans (E.pow_t_anti χ h), fun d a b => (k.2 d a b).trans (E.pow_t_anti χ h)⟩
variable (C) in
theorem hasBasis_near : (E.near C).HasAntitoneBasis (E.nearSet C) := .iInf_principal fun _ _ => E.nearSet_anti
theorem eventually_near {P : Chars G C → Prop} : (∀ᶠ χ in E.near C, P χ) ↔ ∃ c, ∀ χ ∈ E.nearSet C c, P χ :=
  (E.hasBasis_near C).mem_iff
theorem eventually_near' {P : Chars G C → Prop} : (∀ᶠ χ in E.near C, P χ) ↔ ∀ᶠ c in atTop, ∀ χ ∈ E.nearSet C (c + 1), P χ :=
  E.eventually_near.trans ⟨fun ⟨c, h⟩ => (eventually_ge_atTop c).mono fun _ k χ hχ => h χ (E.nearSet_anti (by omega) hχ),
    fun h => h.exists.elim fun _ h => ⟨_, h⟩⟩
theorem le_norm_t [NeZero c] (h : χ ∈ E.nearSet C c) : (p : ℝ)⁻¹ ≤ ‖E.t χ‖ := by
  simpa using (E.nearSet_anti NeZero.one_le h).1
variable (C) in
theorem tendsto_norm_t : Tendsto (fun χ => ‖E.t χ‖) (E.near C) (𝓝 1) :=
  tendsto_order.2 ⟨fun _ h => let ⟨_, a, b⟩ := exists_between h; (E.eventually_le_pow C b 1).mono fun _ k => by linarith,
    fun _ h => .of_forall fun χ => (E.norm_t_lt χ).trans h⟩
theorem norm_le_of_ℓ [NeZero c] (h : χ ∈ E.nearSet C c) {d g : G} (hd : d ∈ E.D) (hg : g ∈ E.D)
    (hl : ‖(E.ℓ g).toAdd‖ ≤ ‖(E.ℓ d).toAdd‖) (k : ‖(χ d : C) - 1‖ ≤ ‖E.t χ‖ ^ c) : ‖(χ g : C) - 1‖ ≤ ‖E.t χ‖ ^ c :=
  E.mem_of_norm_le hd hg hl (U := (nearOne C (by positivity) (E.pow_t_lt χ c)).comap χ.toMonoidHom)
    (isClosed_le ((continuous_val χ).sub continuous_const).norm continuous_const) k h.2
theorem mem_ball_t [NeZero c] (h : χ ∈ E.nearSet C c) : χ ∈ ball C E.D ‖E.t χ‖ := fun d hd => by
  simpa using E.norm_le_of_ℓ (E.nearSet_anti NeZero.one_le h) E.γ_mem hd (E.norm_le d hd) (pow_one _).ge
theorem norm_t_mul_sub (χ δ : Chars G C) : ‖E.t (χ * δ) - E.t χ‖ = ‖E.t δ‖ := by
  rw [show E.t (χ * δ) - E.t χ = χ E.γ * E.t δ by simp [t, mul_sub], norm_mul, norm_of_sub_one (E.norm_t_lt χ), one_mul]
theorem norm_t_mul {δ : Chars G C} (h : ‖E.t δ‖ < ‖E.t χ‖) : ‖E.t (χ * δ)‖ = ‖E.t χ‖ := by
  rw [← E.norm_t_mul_sub χ δ] at h
  simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
theorem eventually_mul_ball {P : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, P χ) (hr : r < 1) :
    ∀ᶠ χ in E.near C, ∀ δ ∈ ball C E.D r, P (χ * δ) := by
  obtain ⟨c, h⟩ := E.eventually_near.1 h
  filter_upwards [E.eventually_nearSet C c, E.eventually_le_pow C hr c, (E.tendsto_norm_t C).eventually_const_lt hr] with χ a b k δ hδ
  refine h _ ⟨?_, fun d hd e => ?_⟩ <;> rw [E.norm_t_mul ((hδ _ E.γ_mem).trans_lt k)]
  exacts [a.1, mul_sub_one_le (pow_le_one₀ (norm_nonneg _) (E.norm_t_lt χ).le) (a.2 d hd e) ((hδ d hd).trans b)]
theorem tendsto_mul (χ₀ : Chars G C) : Tendsto (χ₀ * ·) (E.near C) (E.near C) := tendsto_iff_eventually.2 fun _ h =>
  let ⟨_, _, a, b⟩ := exists_ball_on χ₀ E.D; (E.eventually_mul_ball h a).mono fun χ h => mul_comm χ χ₀ ▸ h _ b
variable (C) in
theorem exists_pow_near {d : G} (hd : d ∈ E.D) (h : E.ℓ d ≠ 1) :
    ∃ a m : ℕ, ∀ χ ∈ E.nearSet C (m + 1), ‖(χ d : C) ^ a - 1 - E.t χ ^ m‖ ≤ ‖E.t χ‖ ^ (m + 1) := by
  obtain ⟨k, hk⟩ := E.exists_norm_pow_le h E.γ
  obtain ⟨a, ha⟩ := (PadicInt.denseRange_natCast (p := p)).exists_mem_open
    (s := {a : ℤ_[p] | ‖(a : ℚ_[p]) * (E.ℓ d).toAdd - (E.ℓ (E.γ ^ p ^ k)).toAdd‖ < ‖(E.ℓ (E.γ ^ p ^ (k + 1))).toAdd‖})
    (isOpen_lt ((continuous_subtype_val.mul continuous_const).sub continuous_const).norm continuous_const)
    ⟨⟨_, (norm_div _ _).trans_le (div_le_one_of_le₀ hk (norm_nonneg _))⟩, by
      change ‖_ / (E.ℓ d).toAdd * (E.ℓ d).toAdd - _‖ < _
      rw [div_mul_cancel₀ _ (show (E.ℓ d).toAdd ≠ 0 from h), sub_self, norm_zero, norm_pos_iff]; simp [hp.out.ne_zero, E.ℓ_γ]⟩
  refine ⟨a, p ^ k, fun χ hχ => ?_⟩
  have fr (j) : ‖(χ E.γ : C) ^ p ^ j - 1 - E.t χ ^ p ^ j‖ ≤ _ := (frob p (E.norm_t_lt χ).le j).trans hχ.1
  have := E.norm_le_of_ℓ hχ (pow_mem E.γ_mem (p ^ (k + 1))) (div_mem (pow_mem hd a) (pow_mem E.γ_mem (p ^ k)))
    (le_of_lt (by simpa using ha))
    (add_le (fr (k + 1)) ((norm_pow _ _).trans_le (E.pow_t_anti χ (Nat.pow_lt_pow_succ hp.out.one_lt))) (by simp))
  exact add_le (fr k) (unit_mul_le (E.norm_lt_of_mem χ (pow_mem E.γ_mem (p ^ k))).le this) (by simp; field_simp; ring)
variable (C) in
theorem exists_pow_le {d : G} (hd : d ∈ E.D) (h : E.ℓ d ≠ 1) : ∃ m : ℕ, ∀ᶠ χ in E.near C, ‖E.t χ‖ ^ m ≤ ‖(χ d : C) - 1‖ := by
  obtain ⟨a, m, k⟩ := E.exists_pow_near C hd h
  refine ⟨m, (E.eventually_nearSet C (m + 1)).mono fun χ hχ => ?_⟩
  have := sub_le (le_max_of_le_left (pow_sub_one_le (E.norm_lt_of_mem χ hd).le le_rfl a)) (le_max_of_le_right (k χ hχ)) rfl
  rw [sub_sub_cancel, norm_pow, le_max_iff] at this
  exact this.resolve_right (pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 (E.t_ne_zero hχ)) (E.norm_t_lt χ) m.lt_add_one).not_ge
theorem tendsto_θ (z : Roots p C) : Tendsto (E.θ z) atTop (E.near C) := by
  suffices h : Tendsto (fun n => ‖E.t (E.θ z n)‖) atTop (𝓝 1) from E.tendsto_near.2 fun c =>
    ((h.pow c).eventually_const_le ((inv_p_lt p).trans_eq (one_pow c).symm)).mono fun n k =>
      ⟨k, fun d _ e => by simp [E.θ_eq_one z n e]⟩
  refine tendsto_order.2 ⟨fun r hr => ?_, fun _ h => .of_forall fun _ => (E.norm_t_lt _).trans h⟩
  obtain ⟨ε, h0, h1⟩ := exists_between (inv_p_pos p)
  obtain ⟨k, hk⟩ := (eventually_pow p C hr h0).exists
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.eventually_lt_const
    (u := ‖(p ^ k : ℕ) * (E.ℓ E.γ).toAdd‖) (by rw [norm_zero, norm_pos_iff]; simp [hp.out.ne_zero, E.ℓ_γ])] with n hn
  by_contra! h
  obtain ⟨j, hj⟩ := z.exists_pow_eq_one ((E.ℓ E.γ).toAdd / (p : ℚ_[p]) ^ n)
  have := eq_one_of_pow p (pow_ne_zero j hp.out.ne_zero) ((hk _ h).trans_lt h1) (by rw [pow_right_comm, θ_apply, hj, one_pow])
  rw [θ_apply, z.pow_eq_one_iff, ← mul_div_assoc, norm_div, div_le_one (norm_pos_iff.2 (by simp [hp.out.ne_zero]))] at this
  exact hn.not_ge this
theorem tendsto_θ_mul (z : Roots p C) (δ : Chars G C) : Tendsto (fun n => E.θ z n * δ) atTop (E.near C) :=
  ((E.tendsto_mul δ).comp (E.tendsto_θ z)).congr fun _ => mul_comm _ _
theorem tendsto_along (z : Roots p C) (δ : Chars G C) : Tendsto (fun n => E.θ z n * δ) atTop (E.along δ) :=
  tendsto_inf.2 ⟨E.tendsto_θ_mul z δ, tendsto_principal.2 (.of_forall fun n g h => by simp [E.θ_eq_one z n h])⟩
theorem far_of_near (z : Roots p C) {P : Chars G C → Prop} (h : ∀ᶠ χ in E.near C, P χ) : E.Far fun n δ => P (E.θ z n * δ) :=
  fun _ hr => ((E.tendsto_θ z).eventually (E.eventually_mul_ball h hr)).mono fun _ h _ => h
theorem tendsto_far (z : Roots p C) : Tendsto (fun x => E.θ z x.1 * x.2) (E.far C) (E.near C) := by exact fun _ => E.far_of_near z
instance along_neBot [IsAlgClosed C] (δ : Chars G C) : (E.along δ).NeBot := by exact (E.tendsto_along (Classical.arbitrary _) δ).neBot
instance near_neBot [IsAlgClosed C] : (E.near C).NeBot := by exact (E.tendsto_θ (Classical.arbitrary _)).neBot

variable {E} {P : ℕ → Chars G C → Prop}
variable (C) in
theorem IsHom.tendsto (h : E.IsHom E' φ) : Tendsto (fun χ : Chars H C => χ.comp φ) (E'.near C) (E.near C) := by
  obtain ⟨m, hm⟩ := E'.exists_pow_le C (h.mem _ E.γ_mem) (mt (h.ker _ E.γ_mem).1 E.ℓ_γ)
  refine E.tendsto_near.2 fun c => ?_
  filter_upwards [hm, E'.eventually_nearSet C (m * c)] with χ a b
  replace a := (pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) a c)
  exact ⟨b.1.trans a, fun d hd e => (b.2 _ (h.mem d hd) ((h.ker d hd).2 e)).trans a⟩
variable (C) in
theorem IsHom.near_le {E' : Edge p G} (h : E.IsHom E' (.id G)) : E'.near C ≤ E.near C :=
  tendsto_id'.1 ((h.tendsto C).congr fun _ => rfl)
theorem IsHom.tendsto_affine (h : E.IsHom E' φ) (χ₀ : Chars G C) :
    Tendsto (fun χ : Chars H C => χ₀ * χ.comp φ) (E'.near C) (E.near C) := by exact (E.tendsto_mul χ₀).comp (h.tendsto C)
theorem along_congr {E' : Edge p G} (h : ∀ g, E.ℓ g = 1 ↔ E'.ℓ g = 1) (hD : E.D ≤ E'.D) (δ : Chars G C) : E'.along δ = E.along δ := by
  refine (inf_le_inf (IsHom.near_le C ⟨hD, fun d _ => (h d).symm⟩) (by simp only [h, le_rfl])).antisymm
    (le_inf (tendsto_id'.1 (E'.tendsto_near.2 fun c => eventually_inf_principal.2 ?_)) (by simp only [h, inf_le_right]))
  obtain ⟨r, h0, h1, hδ⟩ := exists_ball_on δ E'.D
  filter_upwards [E.eventually_nearSet C c, E.eventually_le_pow C h1 c, (E.tendsto_norm_t C).eventually_const_lt h1] with χ a b k e
  have hχ (d) (hd : d ∈ E'.D) (hl : E'.ℓ d = 1) : ‖(χ d : C) - 1‖ ≤ r := e d ((h d).2 hl) ▸ hδ d hd
  have : ‖E.t χ‖ ≤ max r ‖E'.t χ‖ := E'.mem_of_norm_le E'.γ_mem (hD E.γ_mem) (E'.norm_le _ (hD E.γ_mem))
    (U := (nearOne C (by positivity) (max_lt h1 (E'.norm_t_lt χ))).comap χ.toMonoidHom)
    (isClosed_le ((continuous_val χ).sub continuous_const).norm continuous_const) (le_max_right r ‖E'.t χ‖) fun d hd hl => le_max_of_le_left (hχ d hd hl)
  have := pow_le_pow_left₀ (norm_nonneg _) ((le_max_iff.1 this).resolve_left k.not_ge) c
  exact ⟨a.1.trans this, fun d hd hl => (hχ d hd hl).trans (b.trans this)⟩
theorem Far.affinoid (h : E.Far P) {U : Set (Chars G C)} (hU : Affinoid U) : ∀ᶠ n in atTop, Even n → ∀ δ ∈ U, P n δ :=
  let ⟨r, _, a, b⟩ := hU.subset_ball_on E.D; (h r a).mono fun _ h e δ k => h e δ (b k)
theorem Far.at (h : E.Far P) (δ : Chars G C) : ∀ᶠ n in atTop, Even n → P n δ :=
  (h.affinoid (.singleton δ)).mono fun _ h e => h e δ rfl
theorem Far.frequently (h : E.Far P) (δ : Chars G C) : ∃ᶠ n in atTop, Even n ∧ P n δ :=
  (Nat.frequently_even.and_eventually (h.at δ)).mono fun _ h => ⟨h.1, h.2 h.1⟩
theorem Far.translate (h : E.Far P) (χ₀ : Chars G C) : E.Far fun n δ => P n (χ₀ * δ) := fun r hr =>
  let ⟨s, _, a, b⟩ := exists_ball_on χ₀ E.D
  (h _ (max_lt hr a)).mono fun _ h e _ k =>
    h e _ (mul_mem_ball (max_lt hr a) (ball_mono (le_max_right r s) b) (ball_mono (le_max_left r s) k))
theorem Far.affine (h : E.Far P) (χ₀ : Chars G C) (hφ : ∀ d ∈ E.D, φ d ∈ E'.D) : E'.Far fun n δ => P n (χ₀ * δ.comp φ) := by
  exact (h.translate χ₀).comp hφ
theorem Far.affine_θ {z : Roots p C} (h : E.Far fun n δ => P n (E.θ z n * δ)) (χ₀ : Chars G C) (hφ : ∀ d ∈ E.D, φ d ∈ E'.D)
    (hℓ : ∀ d ∈ E.D, E'.ℓ (φ d) = E.ℓ d) : E'.Far fun n δ => P n (χ₀ * (E'.θ z n * δ).comp φ) := fun r hr =>
  (h.translate χ₀ r hr).mono fun n h e δ k => by
    have := h e ((E'.θ z n * δ).comp φ / E.θ z n) fun d hd => by simpa [θ_apply, hℓ d hd] using k _ (hφ d hd)
    beta_reduce at this
    rwa [mul_left_comm, mul_div_cancel] at this
end ArtinSoluble.L.Edge
