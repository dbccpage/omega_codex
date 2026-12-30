import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.HeightTwoPeriods
noncomputable section
open Classical
namespace PadicSections.G.LtL_Bd_F
open PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels

variable {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)

theorem xc (s : ℕ) {a b : R} (h : P.X ^ s * a = P.X ^ s * b) : a = b := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    apply ih
    have h' : P.X * (P.X ^ s * a - P.X ^ s * b) = 0 := by
      rw [mul_sub, ← mul_assoc, ← mul_assoc, ← pow_succ', h, sub_self]
    exact sub_eq_zero.1 ((P.nm.1 _).2.2.2.1 h')

def qt (s : ℕ) (v : R) : R := if h : P.X ^ s ∣ v then Classical.choose h else 0

theorem eq_X_pow_mul_qt {s : ℕ} {v : R} (h : P.X ^ s ∣ v) : v = P.X ^ s * qt P s v := by
  simp only [qt, h, dif_pos]
  exact Classical.choose_spec h

theorem qt_eq_of_eq_pow_mul {s : ℕ} {v y : R} (h : v = P.X ^ s * y) : qt P s v = y :=
  xc P s ((eq_X_pow_mul_qt P ⟨y, h⟩).symm.trans h)

theorem th_X : P.θ P.X = 0 := (P.nm.1 P.X).2.2.2.2.1.2 (dvd_refl _)

theorem b_ne : P.b ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, hb, -⟩ := P.ul
  exact hb

variable {M I : Type} [AddCommGroup M] [Module ℚ_[l] M] [Fintype I] (w : I → M →+ R)

def vv (c : I → k.1) (x : M) : R := ∑ i, P.al (c i) * w i x

theorem weightBound_combination_add (a b : I → k.1) (x : M) : vv P w (a + b) x = vv P w a x + vv P w b x := by
  simp [vv, map_add, add_mul, Finset.sum_add_distrib]

theorem weightBound_combination_smul (r : k.1) (c : I → k.1) (x : M) : vv P w (r • c) x = P.al r * vv P w c x := by
  simp [vv, map_mul, Finset.mul_sum, mul_assoc]

theorem vv_add_right (c : I → k.1) (x y : M) : vv P w c (x + y) = vv P w c x + vv P w c y := by
  simp [vv, map_add, mul_add, Finset.sum_add_distrib]

def PowerFiltration₃ (s : ℕ) : Submodule k.1 (I → k.1) where
  carrier := {c | ∀ x, P.X ^ s ∣ vv P w c x}
  add_mem' := by
    intro a b ha hb x
    rw [Set.mem_ofPred_eq] at ha hb
    show P.X ^ s ∣ vv P w (a + b) x
    rw [weightBound_combination_add]
    exact dvd_add (ha x) (hb x)
  zero_mem' := by
    intro x
    simp [vv]
  smul_mem' := by
    intro r c hc x
    rw [Set.mem_ofPred_eq] at hc
    show P.X ^ s ∣ vv P w (r • c) x
    rw [weightBound_combination_smul]
    exact dvd_mul_of_dvd_right (hc x) _

theorem mem_Fs {s : ℕ} {c : I → k.1} : c ∈ PowerFiltration₃ P w s ↔ ∀ x, P.X ^ s ∣ vv P w c x := Iff.rfl

theorem Fs_anti {s t : ℕ} (h : s ≤ t) : PowerFiltration₃ P w t ≤ PowerFiltration₃ P w s := fun c hc x =>
  (pow_dvd_pow _ h).trans (hc x)

theorem Fs_zero : PowerFiltration₃ P w 0 = ⊤ := by
  ext c
  simp [mem_Fs]

def lam (s : ℕ) : PowerFiltration₃ P w s →ₗ[k.1] (M → ℂ_[l]) where
  toFun c := fun x => P.θ (qt P s (vv P w c.1 x)) / P.b ^ s
  map_add' a b := by
    funext x
    have ha := eq_X_pow_mul_qt P (a.2 x)
    have hb := eq_X_pow_mul_qt P (b.2 x)
    have h : qt P s (vv P w (a.1 + b.1) x) = qt P s (vv P w a.1 x) + qt P s (vv P w b.1 x) :=
      qt_eq_of_eq_pow_mul P (by rw [weightBound_combination_add, mul_add, ← ha, ← hb])
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [h, map_add, add_div]
  map_smul' r c := by
    funext x
    have hc := eq_X_pow_mul_qt P (c.2 x)
    have h : qt P s (vv P w (r • c.1) x) = P.al r * qt P s (vv P w c.1 x) :=
      qt_eq_of_eq_pow_mul P (by rw [weightBound_combination_smul]; (conv_lhs => rw [hc]); ring)
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    rw [h, map_mul, (P.cs r).1, Algebra.smul_def, mul_div_assoc]
    rfl

theorem lam_apply (s : ℕ) (c : PowerFiltration₃ P w s) (x : M) : lam P w s c x = P.θ (qt P s (vv P w c.1 x)) / P.b ^ s := rfl

theorem lam_zero_iff {s : ℕ} (c : PowerFiltration₃ P w s) : lam P w s c = 0 ↔ (c : I → k.1) ∈ PowerFiltration₃ P w (s + 1) := by
  constructor
  · intro h x
    have h1 : P.θ (qt P s (vv P w c.1 x)) / P.b ^ s = 0 := congrFun h x
    have h2 : P.θ (qt P s (vv P w c.1 x)) = 0 := by
      rcases div_eq_zero_iff.1 h1 with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ (b_ne P))
    obtain ⟨z, hz⟩ := (P.nm.1 _).2.2.2.2.1.1 h2
    refine ⟨z, ?_⟩
    calc vv P w c.1 x = P.X ^ s * qt P s (vv P w c.1 x) := eq_X_pow_mul_qt P (c.2 x)
      _ = P.X ^ s * (P.X * z) := by rw [hz]
      _ = P.X ^ (s + 1) * z := by ring
  · intro h
    funext x
    obtain ⟨z, hz⟩ := h x
    have h1 : qt P s (vv P w c.1 x) = P.X * z := qt_eq_of_eq_pow_mul P (by rw [hz]; ring)
    show P.θ (qt P s (vv P w c.1 x)) / P.b ^ s = 0
    rw [h1, map_mul, th_X, zero_mul, zero_div]

theorem Fs_inter (hr : ∀ i x, w i x ∈ P.Φ.range) (hli : P.PeriodsIndependent w) {c : I → k.1} (hc : ∀ s, c ∈ PowerFiltration₃ P w s) :
    c = 0 := by
  apply hli
  intro x
  show vv P w c x = 0
  have hm : vv P w c x ∈ P.Φ.range :=
    Subring.sum_mem _ fun i _ => Subring.mul_mem _ (RingHom.mem_range.2 ⟨_, (P.cs (c i)).2.1⟩) (hr i x)
  obtain ⟨y, hy⟩ := RingHom.mem_range.1 hm
  have := (P.nm.1 y).2.2.2.2.2 (fun n => by rw [hy]; exact hc n x)
  rw [← hy, this]

theorem lam_add_right {s : ℕ} (c : PowerFiltration₃ P w s) (x y : M) : lam P w s c (x + y) = lam P w s c x + lam P w s c y := by
  have h1 : qt P s (vv P w c.1 (x + y)) = qt P s (vv P w c.1 x) + qt P s (vv P w c.1 y) :=
    qt_eq_of_eq_pow_mul P (by rw [vv_add_right, mul_add, ← eq_X_pow_mul_qt P (c.2 x), ← eq_X_pow_mul_qt P (c.2 y)])
  rw [lam_apply, lam_apply, lam_apply, h1, map_add, add_div]

theorem lam_zero_eq_sum (c : PowerFiltration₃ P w 0) (x : M) : lam P w 0 c x = ∑ i, (c.1 i : ℂ_[l]) * P.θ (w i x) := by
  have h1 : qt P 0 (vv P w c.1 x) = vv P w c.1 x := qt_eq_of_eq_pow_mul P (by rw [pow_zero, one_mul])
  rw [lam_apply, h1, pow_zero, div_one]
  unfold vv
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, (P.cs _).1]

variable (g : Au l → M →ₗ[ℚ_[l]] M)

theorem lam_smul (hP : ∀ i, P.IsPeriod₂ g (w i)) {s : ℕ} (c : PowerFiltration₃ P w s) (q : ℚ_[l]) (x : M) :
    lam P w s c (q • x) = algebraMap ℚ_[l] ℂ_[l] q * lam P w s c x := by
  have hv : vv P w c.1 (q • x) = P.al (algebraMap _ _ q) * vv P w c.1 x := by
    unfold vv
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(hP i x).2.1 q]; ring
  have hq := eq_X_pow_mul_qt P (c.2 x)
  have h1 : qt P s (vv P w c.1 (q • x)) = P.al (algebraMap _ _ q) * qt P s (vv P w c.1 x) := by
    apply qt_eq_of_eq_pow_mul P
    rw [hv]
    (conv_lhs => rw [hq])
    ring
  rw [lam_apply, lam_apply, h1, map_mul, (P.cs _).1, mul_div_assoc]
  rfl

theorem lam_wt (hP : ∀ i, P.IsPeriod₂ g (w i)) {s : ℕ} (c : PowerFiltration₃ P w s) (σ : Au l) (hσ : IsIsometryFixingField k σ) (x : M) :
    lam P w s c (g σ x) = chi σ ^ s * σ (lam P w s c x) := by
  obtain ⟨hX, hu, hal, -, hth⟩ := P.ga σ hσ
  have hv : vv P w c.1 (g σ x) = P.ac σ (vv P w c.1 x) := by
    unfold vv
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(hP i x).2.2 σ hσ, map_mul, hal]
  have hq := eq_X_pow_mul_qt P (c.2 x)
  have h1 : qt P s (vv P w c.1 (g σ x)) = P.u σ ^ s * P.ac σ (qt P s (vv P w c.1 x)) := by
    apply qt_eq_of_eq_pow_mul P
    rw [hv]
    (conv_lhs => rw [hq])
    rw [map_mul, map_pow, hX]
    ring
  rw [lam_apply, lam_apply, h1, map_mul, map_pow, (hth _).1]
  have hσb : σ P.b ≠ 0 := (map_ne_zero σ).2 (b_ne P)
  have hu' : P.θ (P.u σ) = chi σ * P.b / σ P.b := by rw [eq_div_iff hσb]; exact hu
  have hb := b_ne P
  rw [hu', map_div₀, map_pow]
  field_simp
  rw [div_pow, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hσb)]
  ring
