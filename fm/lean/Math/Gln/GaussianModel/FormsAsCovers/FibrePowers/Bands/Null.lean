import Gln.GaussianModel.Foundations.CurveSquare.Energy
import Gln.GaussianModel.Foundations.CurveSquare.Jets
import Gln.GaussianModel.Foundations.CurveSquare.WidthIndependence.Ideal
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations Rules Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} {θ φ ψ α β : Z → ℝ} {δ ε t : ℝ}

def carry (z z' : Z) (θ : Z → ℝ) : Z → ℝ := Z.shift z' (Z.pullback z θ)

theorem carry_apply (z z' σ : Z) : carry z z' θ σ = Z.exp z * θ (z * (σ * z'⁻¹)) := rfl
@[simp] theorem carry_one : carry 1 1 θ = θ := by ext; simp [carry_apply]
@[simp] theorem mass_carry (z z' : Z) : mass (carry z z' θ) = Z.exp z * mass θ := by simp [carry]
theorem integrable_carry (i : Integrable θ) (z z' : Z) : Integrable (carry z z' θ) := ((i.comp_mul_left z).comp_mul_right z'⁻¹).const_mul _
theorem isOpen_carry (h : IsOpenProfile θ) (z z' : Z) : IsOpenProfile (carry z z' θ) := by simpa [carry, adj_shift] using (h.adj.shift z).adj.shift z'

variable (C) in
structure Null (θ : Z → ℝ) : Prop where
  nonneg : 0 ≤ θ
  continuous : Continuous θ
  integrable : Integrable θ
  integrable_adj : Integrable (Z.adj θ)
  le_V {ψ a b} : IsOpenProfile ψ → ψ ≤ θ → 0 < a → 0 < b → a * b ≤ C.V ψ (mass θ + a) (comass θ + b)

theorem Null.adj [C.Wide] (h : Null C θ) : Null C (Z.adj θ) :=
  ⟨by simpa using adj_mono h.nonneg, continuous_adj h.continuous, h.integrable_adj, by simpa using h.integrable, fun {ψ a b} o l p q => by
    simpa [mul_comm, Square.V_adj o] using h.le_V o.adj (by simpa using adj_mono l) q p⟩

theorem exists_open_le (p : 0 ≤ θ) (c : Continuous θ) (i : Integrable θ) (e : 0 < ε) : ∃ ψ, IsOpenProfile ψ ∧ ψ ≤ θ ∧ mass θ - ε < mass ψ := by
  have t := (aecover_ball (μ := volume) (x := (1 : Z)) tendsto_natCast_atTop_atTop).integral_tendsto_of_countably_generated i
  obtain ⟨n, l⟩ := (t.eventually_const_lt (sub_lt_self _ e)).exists
  let ψ (σ : Z) := θ σ * min 1 (max 0 (n + 1 - dist σ 1))
  have k : HasCompactSupport ψ := .intro (isCompact_closedBall 1 (n + 1)) fun σ m => by
    simp only [Metric.mem_closedBall, not_le] at m; simp [ψ, m.le]
  have c' : Continuous ψ := by fun_prop
  have z : 0 ≤ ψ := fun σ => mul_nonneg (p σ) (by simp)
  refine ⟨ψ, ⟨z, c'.lowerSemicontinuous, c'.bddAbove_range_of_hasCompactSupport k, k⟩, fun σ => mul_le_of_le_one_right (p σ) (by simp), l.trans_le ?_⟩
  refine (setIntegral_congr_fun measurableSet_ball fun σ m => ?_).trans_le (setIntegral_le_integral (c'.integrable_of_hasCompactSupport k) (.of_forall z))
  have : 1 ≤ n + 1 - dist σ 1 := by linarith [Metric.mem_ball.1 m]
  simp [ψ, this]

theorem Null.mass_nonneg (h : Null C θ) : 0 ≤ mass θ := integral_nonneg h.nonneg
theorem Null.mass_le (h : Null C θ) (o : IsOpenProfile ψ) (l : ψ ≤ θ) : mass ψ ≤ mass θ := integral_mono o.profile.2 h.integrable l

theorem Null.exists_above (h : Null C θ) (o : IsOpenProfile φ) (l : φ ≤ θ) (e : 0 < ε) : ∃ ψ, IsOpenProfile ψ ∧ φ ≤ ψ ∧ ψ ≤ θ ∧ comass θ - ε < comass ψ := by
  obtain ⟨ψ, a, b, c⟩ := exists_open_le (by simpa using adj_mono h.nonneg) (continuous_adj h.continuous) h.integrable_adj e
  exact ⟨_, o.sup a.adj, le_sup_left, sup_le l (by simpa using adj_mono b),
    lt_of_lt_of_le (by simpa using c) (comass_mono a.adj.profile (o.sup a.adj).profile le_sup_right)⟩

theorem Null.exists_within (h : Null C θ) (p : 0 ≤ t) (l : t < 1) : ∃ φ ψ, Within φ ψ ∧ IsOpenProfile ψ ∧ ψ ≤ θ ∧ mass φ = t * mass θ := by
  obtain z | z := h.mass_nonneg.eq_or_lt
  · exact ⟨0, 0, .zero, .zero, h.nonneg, by simp [← z]⟩
  have e : 0 < (1 - t) * mass θ / 2 := half_pos (mul_pos (sub_pos.2 l) z)
  obtain ⟨ψ, o, le, a⟩ := exists_open_le h.nonneg h.continuous h.integrable e
  obtain ⟨φ, w, b, -⟩ := o.exists_within e
  have lt : t * mass θ < mass φ := by linarith
  have q := (mul_nonneg p z.le).trans_lt lt
  refine ⟨(t * mass θ / mass φ) • φ, ψ, ⟨(w.isOpen.smul (by positivity)).profile, w.continuous.const_smul _, fun σ m => ?_⟩, o, le, by simp [q.ne']⟩
  exact (mul_le_of_le_one_left (w.profile.1 σ) ((div_le_one q).2 lt.le)).trans_lt (w.lt σ (tsupport_smul_subset_right (fun _ => t * mass θ / mass φ) φ m))

variable [C.Wide] {F G : Rules.Factor C}

def polys (F G : Rules.Factor C) (ψ : Z → ℝ) (w w' : ℝ) : L.Sub Unit := G.Γ (F.K ψ) ⊓ F.T w ⊓ G.T w'

theorem polys_swap (d : Disjoint F.sites G.sites) (o : IsOpenProfile ψ) (w w') : polys G F (Z.adj ψ) w' w = polys F G ψ w w' := by
  rw [polys, polys, Rules.Factor.symm d o, inf_right_comm]

def Vanishes (F G : Rules.Factor C) (α β φ : Z → ℝ) (M : L.Sub Unit) : Prop :=
  ∃ B, Bdl B ∧ On G.sites B ∧ M ≤ F.K α ⊔ B ∧ ∀ᶠ y in C.generic, C.len (C.graph y φ) B (G.van (C.graph y β)) ≤ 0

variable (C) in
theorem exists_vanishes (w : Within φ ψ) (o : IsOpenProfile ψ) : ∀ᶠ δ in 𝓝[>] 0, ∀ {F G : Rules.Factor C}, Disjoint F.sites G.sites → ∀ {z z' α β},
    Thin δ z α → Thin δ z' β → ∀ {ψ'}, IsOpenProfile ψ' → ψ ≤ ψ' → ∀ w w', Vanishes F G α β (carry z z' φ) (polys F G ψ' w w') := by
  obtain ⟨χ, e, w₁, w₂⟩ := C.exists_elementary w o
  obtain ⟨δ₁, p₁, lead⟩ := Rules.Factor.leading C w₂ o
  obtain ⟨δ₂, p₂, fits⟩ := C.exists_fits w₁.adj e.isOpen.adj
  filter_upwards [Ioo_mem_nhdsGT p₁, Ioo_mem_nhdsGT p₂] with δ l₁ l₂ F G d z z' α β s t ψ' o' le _ _
  have fin := (e.fin.adj.shift z).1
  have zero := (IsOpenProfile.zero (Z := Z)).profile
  refine ⟨G.K (Z.shift z (Z.adj χ)), G.bundle_kernel_of_finite fin, G.on_K _, inf_le_left.trans (inf_le_left.trans ((G.Γ_mono (F.K_anti o.profile o'.profile le)).trans ?_)), ?_⟩
  · simpa using lead d (s.mono l₁.2.le) zero zero
  · exact G.len_box fin.profile t.profile (isOpen_carry w.isOpen z z').profile (by simpa [adj_shift, carry] using fits z z' β (t.mono l₂.2.le)) (G.reg_K _)
      (G.bundle_kernel_of_finite fin) (G.on_K _) le_rfl

variable (C) in
theorem exists_injective (w : Within φ ψ) (o : IsOpenProfile ψ) : ∀ᶠ δ in 𝓝[>] 0, ∀ {F G : Rules.Factor C}, Disjoint F.sites G.sites → ∀ {z α β},
    IsProfile α → Thin δ z β → mass β ≤ G.width → ∀ {ψ'}, IsOpenProfile ψ' → ψ ≤ ψ' → ∀ {w w'}, w ≤ F.width → w' ≤ G.width → ∀ᶠ y in C.generic,
      F.width * G.width * rk (polys F G ψ' w w' ⊓ (F.K α ⊔ C.val y (G.K β))) ≤ max (w - mass φ - mass α) 0 * mass β + C.V ψ' w (w' - mass β) := by
  obtain ⟨δ₁, p₁, lead⟩ := Rules.Factor.leading C w.adj o.adj
  filter_upwards [Ioo_mem_nhdsGT p₁] with δ l₁ F G d z α β s t lb ψ' o' le v v' l l'
  have zero := (IsOpenProfile.zero (Z := Z)).profile
  have pφ := (w.isOpen.shift z).profile
  have cM : C.Const (polys F G ψ' v v') := by unfold polys; member
  have sub : polys F G ψ' v v' ≤ F.K (Z.shift z φ) ⊔ G.K β := by
    refine inf_le_left.trans (inf_le_left.trans ((G.Γ_mono (F.K_anti o.profile o'.profile le)).trans ?_))
    simpa [Rules.Factor.symm d o, sup_comm] using lead d.symm (t.mono l₁.2.le) zero zero
  filter_upwards [F.val_K, G.val_K, C.val_const cM, C.eventually_dom (C.const_alg cM)] with y f g e dom
  replace sub := (C.val y).mono dom (Class.sup _ (f _ pφ).1 (g _ t.profile).1) sub
  rw [(C.val y).map_sup (f _ pφ).1 (g _ t.profile).1] at sub
  rw [e, (f _ pφ).2, (g _ t.profile).2] at sub
  rw [(g _ t.profile).2]
  have r₁ : F.width * (G.width * rk (polys F G ψ' v v' ⊓ G.van (C.graph y β))) = C.V ψ' v (v' - mass β) := by
    rw [← F.h0_K_T o' l, ← C.degree_graph y t.profile, ← G.rk_sections (by member) (by member) l', G.Γ_inf, G.Γ_eq (F.T v), polys, inf_right_comm]
  have r₂ := F.rk_van_K (C.graph y (Z.shift z φ)) s l
  have r₃ := G.rk_van (C.graph y β)
  rw [C.degree_graph y pφ, mass_shift] at r₂
  rw [C.degree_graph y t.profile, max_eq_left (sub_nonneg.2 lb)] at r₃
  have i {X : L.Sub Unit} (x : On F.sites X) : Indep X (G.van (C.graph y β)) := On.indep x (G.on_van _) d
  have oP := F.on_van (C.graph y (Z.shift z φ))
  have oX : On F.sites (F.van (C.graph y (Z.shift z φ)) ⊓ F.K α ⊓ F.T v) := by member
  have inT : polys F G ψ' v v' ≤ F.T v := inf_le_left.trans inf_le_right
  generalize G.van (C.graph y β) = Y at *
  generalize F.van (C.graph y (Z.shift z φ)) = P at *
  generalize polys F G ψ' v v' = M at *
  have k : M ⊓ (F.K α ⊔ Y) ⊔ Y ≤ P ⊓ F.K α ⊓ F.T v ⊔ Y := by
    refine sup_le ?_ le_sup_right
    rw [inf_sup_indep (i (Class.inf _ oP (F.on_K _))) (i (F.on_T _)), inf_sup_indep (i oP) (i (F.on_K _))]
    exact le_inf (inf_le_inf_right _ sub) (inf_le_left.trans (le_sup_of_le_left inT))
  replace k := rk_mono k
  rw [(i oX).rk_sup] at k
  have m := rk_sup_add_inf (M ⊓ (F.K α ⊔ Y)) Y
  rw [inf_assoc, inf_eq_right.2 (le_sup_right : Y ≤ _)] at m
  rw [← r₁, ← r₂, show mass β = G.width * (1 - rk Y) by linarith]
  linarith [mul_le_mul_of_nonneg_left (show rk (M ⊓ (F.K α ⊔ Y)) ≤ rk (P ⊓ F.K α ⊓ F.T v) * (1 - rk Y) + rk (M ⊓ Y) by linarith)
    (mul_pos F.width_pos G.width_pos).le]
end FormsAsCovers.Powers.Bands
