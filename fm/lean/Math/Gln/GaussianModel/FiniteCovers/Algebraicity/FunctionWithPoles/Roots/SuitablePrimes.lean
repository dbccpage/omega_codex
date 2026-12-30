import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.NearlyPrimaryMarking

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Roots
open Carrier Filter Index Model Model.Noise

variable {I : Index} {X : Primes} {T : Theory I X} {ε : I.K} {M : Model I} {φ : (Pairs I X).Hom (int I)}

def rel (V : M.Noise (Pairs I X)) (K : M.Noise (int I)) (φ : (Pairs I X).Hom (int I)) : Rel M :=
  V.map (Pairs.z.prod φ) ⊔ K.prod K

theorem stuck_le (r : M.Rank) (t b) (Γ : Rel M) {K K'} (le : K' ≤ K) :
    stuck r t (Γ ⊔ K.prod K) ≤ r.gap (M.β t) (M.β b ⊔ K') + r.gap (M.β b) (Γ.map (.fst _ _)) := by
  rw [stuck, Noise.map_sup, map_fst]
  exact (r.gap_triangle ..).trans (add_le_add le_rfl ((r.gap_sup_sup ..).trans (by rw [r.gap_of_le le, add_zero])))

theorem hasResidue_rel {Q : M.Quot} {V : M.Noise (Pairs I X)} {K : M.Noise (int I)} {A₀ A₁ : I.Z} (ker : ∀ y ∈ K, y ∈ Q.ideal)
    (h : ∀ y ∈ V, A₀ • φ y - A₁ • Pairs.z y ∈ Q.ideal) : HasResidue Q (rel V K φ) A₀ A₁ :=
  HasResidue.sup (ker := ker) fun z y m => by
    obtain ⟨v, k, e⟩ := Noise.mem_map.1 m
    rw [Hom.prod_app, couple_inj] at e
    exact e.1 ▸ e.2 ▸ h v k

structure Fine.Pole (L : Fine T ε) (q : I.P) : Prop where
  primary : L.Primary q (L.P ^ 2)
  onto : L.Onto q (L.P ^ 3 / L.ℓ)
  narrow (γ) : (L.marking₂ q γ (L.P ^ 3 / L.ℓ)).gap (T.loc.β L.W) (T.loc.β (L.ℓ * L.P) ⊔ T.hat (T.piece L.B L.W 0 100⁻¹)) ≤ L.P⁻¹
  smul (γ) (c : I.Z) : L.w + 5 * L.P ^ 3 + c.size ≤ L.w + L.P ^ 4 →
    (L.marking₂ q γ (L.P ^ 3 / L.ℓ)).gap (c • T.loc.β (L.w + 5 * L.P ^ 3)) (T.hat L.K₂) ≤
      (L.marking₂ q γ (L.P ^ 3 / L.ℓ)).gap (c • T.loc.β (L.ℓ * L.P)) (T.hat L.K₂) + ε * L.μ / 2

structure Setting (T : Theory I X) (ε : I.K) extends Fine T ε where
  graph : Graph T toMarkedPrimeParameters {q | toFine.Pole q}
  x : I.K
  d : I.N
  x_pos : 0 < x
  x_le : x ≤ P / ℓ ^ 9
  le_d : 2 * ℓ ^ 3 * P ≤ d.val * x
  d_le : d.val * graph.θ ≤ (ℓ ^ 5)⁻¹

namespace Setting
variable (L : Setting T ε)

def V := L.graph.V (L.ℓ * L.P) 0 25⁻¹
abbrev Γ (φ) := rel L.V L.K₁ φ
abbrev Γ' (φ) := rel (T.hat L.V) (T.hat L.K₁) φ
abbrev chains (φ) := chain L.W L.d (L.Γ φ)

theorem x_le_P : L.x ≤ L.P := L.x_le.trans (L.div_pow_le L.P_pos 9)

theorem d_pos : 0 < L.d := by
  have := L.ℓ_pos; have := L.P_pos
  exact N.val_pos.1 (pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) L.le_d) L.x_pos.le)

theorem width_mem : L.ℓ * L.P ∈ Set.Ioc 0 (L.P / L.graph.θ ^ 2) := by
  have h := L.graph.slight.pow two_ne_zero
  exact ⟨mul_pos L.ℓ_pos L.P_pos, (le_div_iff₀ h.pos).2 (by nlinarith [(L.mild_ℓ.mul_slight h).lt_one, L.P_pos])⟩

theorem mem_box {t u} {y} (m : y ∈ L.graph.V t 0 u) : Pairs.z y ∈ T.gen.β t ∧ ∀ σ, Pairs.y σ y ∈ T.gen.β (L.w + t) := by
  simpa using L.graph.le_prod t 0 u m

theorem Γ_le (h : ∀ y ∈ L.V, φ y ∈ T.gen.β L.W) : L.Γ φ ≤ (T.gen.β L.W).prod (T.gen.β L.W) :=
  sup_le (map_le_iff.2 fun y m => by simpa using ⟨β_mono (by linarith [L.sizes]) (L.mem_box m).1, h y m⟩)
    (Noise.prod_mono L.K₁_le L.K₁_le)

theorem exists_ht (φ) : ∃ H, T.Ht 0 (L.chains φ) H :=
  let ⟨_, h⟩ := L.graph.ht (L.ℓ * L.P); ⟨_, ht_chain (((h 0 _).map _).sup (L.ht_K₁.prod L.ht_K₁))⟩

theorem d_mul_le {a} (h : a ≤ L.P⁻¹ + L.graph.θ) : 2 * L.d.val * a ≤ ε * L.μ := by
  have h₁ := L.graph.le_θ.trans (pow_le_of_le_one L.graph.slight.pos.le L.graph.slight.lt_one.le (by simp))
  have h₂ := L.div_le 4 (pow_le_pow_right₀ L.large_ℓ.one_le (by simp : 3 ≤ 5))
  rw [Nat.cast_ofNat, div_eq_mul_inv] at h₂
  nlinarith [L.d_le, L.d.val_nonneg]

theorem ae_total (φ) : ∀ᶠ p in L.big.family.ae, ∀ γ, (L.marking₂ p γ L.x).gap (T.hat (L.Γ φ)) (L.Γ' φ) = 0 ∧
    2 * L.d.val * stuck (L.marking₂ p γ L.x) L.W (L.Γ' φ) ≤ ε * L.μ := by
  obtain ⟨_, h⟩ := L.graph.ht (L.ℓ * L.P)
  obtain ⟨Y, -, total⟩ := L.graph.total L.width_mem
  have k := L.typical L.ht_K₁ L.x
  have t := ((L.typical (h 0 25⁻¹) L.x).map (Pairs.z.prod φ)).sup (k.prod k)
  filter_upwards [same t, gap_eq (.β L.W) (t.map (.fst _ _))] with p a b γ
  refine ⟨(a γ).le, L.d_mul_le <| (b γ).trans_le <| (stuck_le _ _ _ _ (L.le_K₁ le_rfl (by linarith [L.sizes]))).trans <|
    add_le_add (L.narrow ⟨by linarith [L.sizes], by linarith [L.sizes]⟩) ((T.rk.gap_mono le_rfl ?_).trans (total 0).1)⟩
  have le := (total 0).2 0 (by simpa using K.log_nonpos L.graph.slight.pos L.graph.slight.lt_one.le)
  exact map_le_iff.2 fun y m => Noise.mem_map.2 ⟨_, app_mem_map _ (le m), by simp⟩

theorem prod_le_hat : (T.hat L.K₁).prod (T.hat L.K₁) ≤ T.hat (L.Γ φ) := T.hat_prod _ _ ▸ T.hat_mono le_sup_right

theorem Γ'_le : L.Γ' φ ≤ T.hat (L.Γ φ) := sup_le ((T.map_hat_le ..).trans (T.hat_mono le_sup_left)) L.prod_le_hat

abbrev Kills (p : I.P) (N : I.Z) : Prop := N.size ≤ L.ℓ * L.P ∧
  Fintype.card X.G * (L.marking₂ p none L.x).gap (N • T.loc.β (L.w + 5 * L.P ^ 3)) (T.hat L.K₂) ≤ ε * L.μ

abbrev IsResidue (p : I.P) (γ σ : X.G) (A₀ A₁ : I.Z) : Prop := 2 * L.d.val * A₀.size ≤ L.x / L.ℓ ^ 4 ∧
  A₁.size ≤ L.ℓ ^ 2 * L.P ∧ (L.marking₂ p γ L.x).gap
    ((T.hat (L.graph.V (2 * L.ℓ * L.P) 0 20⁻¹)).map (A₀ • Pairs.y σ - A₁ • Pairs.z)) (T.hat L.K₂) ≤ 10 * ε * L.μ

def HasResidues : Prop := ∀ᶠ p in L.big.family.ae, p.Has X.Split →
  ∃ (A₀ : I.Z) (A : X.G → I.Z), A₀ ≠ 0 ∧ ∀ γ σ, L.IsResidue p γ σ A₀ (A (σ * γ⁻¹))

theorem ae_kills : ∀ᶠ p in L.big.family.ae, ∃ N ≠ 0, L.Kills p N := by
  have s := L.sizes
  have := L.ℓ_pos; have := L.w_pos; have := L.x_pos
  refine (L.killer_deep (w := L.w + L.P ^ 4) (η := (L.ℓ ^ 4)⁻¹) ⟨by linarith, by linarith⟩
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ L.large_ℓ.one_le)⟩).mono fun p _ ⟨N, ne, size, h⟩ => ⟨N, ne, size, ?_⟩
  refine (mul_le_mul_of_nonneg_left ((T.image_mono _ _ _ _ ?_).trans <|
    (Rank.gap_mono _ (smul_mono (β_mono ?_)) (T.hat_mono (T.piece_mono _ _ le_rfl ?_))).trans h) card_pos.le).trans <|
    (L.div_le (Fintype.card X.G) le_rfl).trans_eq' (by field_simp)
  · exact K.log_le_log (by positivity) ((div_le_div_of_nonneg_right L.x_le L.w_pos.le).trans_eq (by field_simp))
  all_goals linarith

theorem size_le {p γ σ A₀ A₁} (h : L.IsResidue p γ σ A₀ A₁) : A₀.size ≤ L.ℓ ^ 2 * L.P := by
  have := le_mul_of_one_le_left A₀.size_nonneg (N.one_le_val L.d_pos)
  linarith [h.1, L.div_pow_le L.x_pos 4, L.x_le_P, L.sizes, A₀.size_nonneg]

structure Models (p : I.P) (γ σ : X.G) (A₀ A₁ A₂ : I.Z) (Q : T.loc.Quot) : Prop where
  size : Q.N.size ≤ L.W
  ker : ∀ y ∈ T.hat L.K₁, y ∈ Q.ideal
  onto : L.μ - 22 * (ε * L.μ) ≤ Q.image (L.marking₂ p γ L.x) ((A₀ * A₀).npow L.d)
  primary : L.Primary p 1 → Q.image (L.marking₂ p γ L.x) (p.pow 1) ≤ L.μ / 10
  residue : HasResidue Q (L.Γ' (Pairs.y 1)) A₀ A₁
  diff (c : I.Z) : HasResidue Q (L.Γ' (c • (Pairs.y 1 - Pairs.y σ))) A₀ (c * (A₁ - A₂))

variable {L} in
theorem Models.onto' {p γ σ A₀ A₁ A₂ Q} (h : L.Models p γ σ A₀ A₁ A₂ Q) :
    L.μ - 22 * (ε * L.μ) ≤ Q.image (L.marking₂ p γ L.x) (A₀.npow L.d) :=
  h.onto.trans (Q.image_le_of_dvd _ ⟨_, Z.mul_npow ..⟩)

theorem ae_models : ∀ᶠ p in L.big.family.ae, ∀ ⦃γ σ N A₀ A₁ A₂⦄, N ≠ 0 → L.Kills p N → A₀ ≠ 0 → L.IsResidue p γ 1 A₀ A₁ →
    L.IsResidue p γ σ A₀ A₂ → ∃ Q, Q.N = N ∧ L.Models p γ σ A₀ A₁ A₂ Q := by
  have s := L.sizes
  have := L.x_le_P; have := L.div_pow_le L.x_pos 4
  filter_upwards [L.onto L.x_pos (by linarith), L.big.family.ae_mem] with p onto mem γ σ N A₀ A₁ A₂ ne ⟨size, kill⟩ ne' h₁ h₂
  set r := L.marking₂ p γ L.x
  let E (σ) (A : I.Z) := (T.hat (L.graph.V (2 * L.ℓ * L.P) 0 20⁻¹)).map (A₀ • Pairs.y σ - A • Pairs.z)
  have box {σ A} (h : L.IsResidue p γ σ A₀ A) : E σ A ≤ T.loc.β (L.w + 5 * L.P ^ 3) :=
    (T.map_hat_le ..).trans <| T.hat_le_β <| map_le_iff.2 fun y m => by
      simp only [Hom.sub_app, Hom.smul_app]
      exact sub_mem (smul_mem ((L.mem_box m).2 σ) (by linarith [L.size_le h])) (smul_mem (L.mem_box m).1 (by linarith [h.2.1]))
  obtain ⟨Q, rfl, le, ker, image⟩ := L.exists_quot r ne (by linarith) (sup_le (box h₁) (box h₂))
  have res {σ A} (le : E σ A ≤ Q.R) (y) (m : y ∈ T.hat L.V) : A₀ • Pairs.y σ y - A • Pairs.z y ∈ Q.ideal :=
    Q.mem_ideal fun c h => le <| Noise.mem_map.2 ⟨_, T.smul_hat_le (L.graph.smul_le (N := c) 0 (by linarith) (by norm_num))
      (smul_mem_smul c m), by rw [Hom.app_smul]; simp⟩
  have small : ((A₀ * A₀).npow L.d).size ≤ L.x / L.ℓ ^ 4 := by rw [Z.size_npow, Z.size_mul ne' ne']; linarith [h₁.1]
  refine ⟨Q, rfl, by linarith, ker, ?_, fun h => ?_, hasResidue_rel ker (res (le_sup_left.trans le)), fun c =>
    hasResidue_rel ker fun y m => ?_⟩
  · linarith [(image _ (small.trans (by linarith))).2, onto γ _ (Z.npow_ne_zero (mul_ne_zero ne' ne') _) small,
      (T.gap_le_none p γ ..).trans kill, (r.gap_sup_le (E 1 A₁) (E σ A₂) _).trans (add_le_add h₁.2.2 h₂.2.2)]
  · have := L.ℓ_pos; have := L.P_pos
    refine (image _ ?_).1.trans (h _ _ L.x_pos (L.x_le.trans ?_))
    · rw [p.size_pow zero_le_one]; linarith [PrimeSet.log_le L.large_P (L.big.mem_family.1 mem)]
    · rw [one_mul]; gcongr; exact le_self_pow₀ L.large_ℓ.one_le (by simp)
  · convert Q.ideal.smul_mem c (sub_mem (res (le_sup_left.trans le) y m) (res (le_sup_right.trans le) y m)) using 1
    simp only [Hom.smul_app, Hom.sub_app]; module

theorem diff_le {N : I.Z} (h : N.size = 2 * L.P ^ 3) (σ) :
    L.Γ (N • (Pairs.y 1 - Pairs.y σ)) ≤ (T.gen.β L.W).prod (T.gen.β L.W) := L.Γ_le fun y m => by
  rw [Hom.smul_app, Hom.sub_app]
  exact smul_mem (sub_mem ((L.mem_box m).2 1) ((L.mem_box m).2 σ)) (by linarith [L.sizes])

theorem exists_pole {σ} (ne : σ ≠ 1) : ∃ N : I.Z, N.size = 2 * L.P ^ 3 ∧
    4 / 5 * L.μ ≤ T.rk.gap ((L.chains (N • (Pairs.y 1 - Pairs.y σ))).map (term L.d L.d)) L.K₁ := by
  have s := L.sizes
  have := L.ℓ_pos; have := L.P_pos
  obtain ⟨q, (pole : L.Pole q), N, ρ, D, size, ⟨c, eq⟩, D_ne, D_le, span, total⟩ := L.graph.pole L.width_mem ne
  obtain ⟨a, b, span⟩ := Ideal.mem_span_pair.1 span
  rw [← div_div] at total
  have N_ne : N ≠ 0 := by rintro rfl; rw [Z.size_zero] at size; linarith
  obtain ⟨Q, rfl, -, ker, image⟩ := L.exists_quot (L.marking₂ q (some 1) (L.P ^ 3 / L.ℓ)) N_ne size.le bot_le
  have small : (D.npow L.d).size ≤ L.P ^ 3 / L.ℓ ^ 5 := by
    rw [Z.size_npow, div_eq_inv_mul]
    calc _ ≤ L.d.val * (L.graph.θ * L.P ^ 3) := mul_le_mul_of_nonneg_left D_le L.d.val_nonneg
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right L.d_le (by positivity)
  have h₁ := pole.onto (some 1) _ (Z.npow_ne_zero D_ne L.d) (small.trans_eq (by field_simp))
  have h₂ := (image _ (small.trans (L.div_pow_le (by positivity) 5))).2
  have h₃ : (L.marking₂ q (some 1) (L.P ^ 3 / L.ℓ)).gap (Q.N • T.loc.β (L.ℓ * L.P)) (T.hat L.K₂) ≤ L.μ / 10 := by
    refine (Rank.gap_mono _ ?_ le_rfl).trans (pole.primary _ _ (by positivity) (by rw [pow_succ]))
    have := Z.size_le_of_dvd (Dvd.intro_left _ eq.symm) N_ne
    rw [eq, mul_smul]; exact smul_mono (smul_β_le (by linarith))
  have h₄ := L.d_mul_le ((stuck_le _ _ _ _ (L.le_K₁ le_rfl (by linarith) |> T.hat_mono)).trans (add_le_add (pole.narrow _) total))
  have h₅ := (image_le_gap q (some 1) _ ((HasResidue.sup (A₀ := a) (A₁ := D) ?_ ker).term le_rfl) ker (by linarith)
    (L.diff_le size σ) (sup_le (pull_le.trans (T.hat_mono ?_)) L.prod_le_hat)).trans (add_le_add (T.gap_map_hat_le ..) h₄)
  · rw [Rank.bot_gap] at h₂
    exact ⟨_, size, by linarith [pole.smul (some 1) Q.N (by linarith), L.errors]⟩
  · intro z y m
    obtain ⟨v, -, e⟩ : ∃ v ∈ T.loc.β (2 * L.w), Q.N • v = y - ρ • z := by simpa using (Noise.mem_pull.1 m).2
    convert Q.smul_mem_ideal (a • v - b • z) using 1
    rw [← span, ← sub_add_cancel y (ρ • z), ← e]; module
  · exact sup_le_sup_left (Noise.prod_mono bot_le (L.le_K₁ le_rfl (by linarith))) _

theorem ae_differ {σ} (ne : σ ≠ 1) : ∀ᶠ p in L.big.family.ae, ∀ ⦃γ A₀ A₁ A₂ Q⦄, L.Models p γ σ A₀ A₁ A₂ Q →
    L.μ / 2 ≤ Q.image (L.marking₂ p γ L.x) ((A₀ * (A₁ - A₂)).npow L.d) := by
  obtain ⟨N, size, pole⟩ := L.exists_pole ne
  obtain ⟨H, ht⟩ := L.exists_ht (N • (Pairs.y 1 - Pairs.y σ))
  filter_upwards [L.ae_total (N • (Pairs.y 1 - Pairs.y σ)), gap_eq ((L.typical ht L.x).map (term L.d L.d)) (L.typical L.ht_K₁ L.x)]
    with p total eq γ A₀ A₁ A₂ Q h
  have h₁ := gap_le_image p γ _ (((h.diff N).mul A₀).term (d := L.d) le_rfl) h.ker h.size (map_term_le le_rfl) (total γ).1
  have h₂ := Q.image_le_of_dvd (L.marking₂ p γ L.x) (c := (A₀ * (A₁ - A₂)).npow L.d) (v := (A₀ * (N * (A₁ - A₂))).npow L.d)
    ⟨N.npow L.d, by rw [← Z.mul_npow]; ring_nf⟩
  linarith [eq γ, h.onto, L.gap_hat_K₁ p γ (L.x / L.w).log, L.errors]

theorem ae_value {W K Z} (wide : L.Wide W K Z) (pos : 0 ≤ W) : ∀ᶠ p in L.big.family.ae, ∀ ⦃γ σ A₀ A₁ A₂ Q a⦄,
    L.Models p γ σ A₀ A₁ A₂ Q → Internal a → (∀ k, Index.Z.size (a k) ≤ W) →
    |(L.marking₂ p γ L.x).gap ((T.hat (L.chains (Pairs.y 1))).map (form L.d a)) (T.hat K) -
      Q.image (L.marking₂ p γ L.x) (value L.d a A₀ A₁)| ≤ 24 * (ε * L.μ) := by
  have t : T.Typical L.big (L.x / L.w).log K Z :=
    let ⟨A, f, Y, h, e⟩ := wide.spans; Pretheory.Spans.typical ⟨A, f, Y, h.vanish (L.logU_le_log_add_logCard _), e⟩
  filter_upwards [L.ae_total (Pairs.y 1), same t, gap_eq (.β (L.W + W)) t] with p total same eq γ σ A₀ A₁ A₂ Q a h ha size
  have res := h.residue.form (t := L.W) (d := L.d) ha
  have h₁ := image_le_gap p γ (L.x / L.w).log res (wide.ker h.ker) h.size
    (L.Γ_le fun y m => β_mono (by linarith [L.sizes]) ((L.mem_box m).2 1)) L.Γ'_le
  have h₂ := gap_le_image p γ _ res (wide.ker h.ker) (by linarith [h.size]) (map_form_le ha size) (total γ).1
  rw [Rank.Same.rfl.gap_eq (same γ), abs_le]
  constructor <;> linarith [(total γ).2, eq γ, wide.gap, h.onto', L.errors]

end Setting
end FiniteCoverTheory.DivisibilityMarkings.Roots
