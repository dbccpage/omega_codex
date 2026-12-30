import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.VanishingOrder

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Index Model Model.Noise

variable {I : Index} {X : Primes} {A B C : Carrier I} {S : Type*} [Plots I S] {ι : Type} {F : Elements I} {a : I.K}

def Mark.Cong (m : Mark A) (p : I.P) (x : F.E A) : Prop := ∃ y, m.form p x = m.modulus p • y

theorem Mark.layer_of {m : Mark A} {m' : Mark B} {f : A.Hom B} {p u} {x : Point A} (pos : 0 < a)
    (pole : m.pole p x = x → m.up = 0 ∨ f x = 0 ∨ m.up ≤ a * m'.up ∧ m'.pole p (f x) = f x)
    (cong : m'.down ≠ 0 → (a * m'.down ≤ m.down → m.Cong p x) → m'.Cong p (f x)) (h : m.Layer p (a * u) x) :
    m'.Layer p u (f x) := by
  have key (hu : 0 < u) : f x = 0 ∨ u ≤ m'.up ∧ m'.pole p (f x) = f x := by
    obtain lt | le := lt_or_ge m.up (a * u)
    · simp [h.1 lt]
    · exact ((pole (h.2.1 (mul_pos pos hu))).resolve_left ((mul_pos pos hu).trans_le le).ne').imp_right
        (.imp_left fun k => le_of_mul_le_mul_left (le.trans k) pos)
  have top (hu : 0 < u) : m'.pole p (f x) = f x := (key hu).elim (by simp [·]) And.right
  refine ⟨fun lt => (key (m'.up_nonneg.trans_lt lt)).resolve_right (lt.not_ge ·.1), top, fun lt => ?_⟩
  by_cases z : m'.down = 0
  · exact ⟨0, by rw [← top (by simpa [z] using lt), m'.form_pole, smul_zero]⟩
  · exact cong z fun le => h.2.2 (by nlinarith)

namespace Marking
variable (M : Marking X ι A) (σ σ' : X.G)

def up [Fintype ι] : I.K := ∑ b, (∑ γ, (M.mark b γ).up) / Fintype.card X.G

def down [Fintype ι] : I.K := ∑ b, (∑ γ, (M.mark b γ).down) / Fintype.card X.G

theorem up_nonneg [Fintype ι] : 0 ≤ M.up :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => Mark.up_nonneg _) (by simp)
theorem down_nonneg [Fintype ι] : 0 ≤ M.down :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => Mark.down_nonneg _) (by simp)

@[simp] theorem turn_one : M.turn 1 = M := by simp [turn]
@[simp] theorem turn_turn : (M.turn σ).turn σ' = M.turn (σ * σ') := by simp [turn, mul_assoc]
@[simp] theorem turn_width : (M.turn σ).width = M.width := rfl
@[simp] theorem turn_primes : (M.turn σ).primes = M.primes := rfl
@[simp] theorem turn_mark (b γ) : (M.turn σ).mark b γ = M.mark b (γ * σ⁻¹) := rfl
@[simp] theorem turn_up [Fintype ι] : (M.turn σ).up = M.up :=
  Finset.sum_congr rfl fun b _ => congrArg (· / _) (Equiv.sum_comp (.mulRight σ⁻¹) fun γ => (M.mark b γ).up)
@[simp] theorem turn_down [Fintype ι] : (M.turn σ).down = M.down :=
  Finset.sum_congr rfl fun b _ => congrArg (· / _) (Equiv.sum_comp (.mulRight σ⁻¹) fun γ => (M.mark b γ).down)

section
variable (s : PrimeSet I) (good : ∀ p ∈ s, p.Has X.Good) (θ : I.K)
@[simp] theorem dvd_turn : (dvd s good θ).turn σ = dvd s good θ := rfl
@[simp] theorem dvd_width : (dvd s good θ).width = 0 := rfl
@[simp] theorem dvd_primes (b) : (dvd s good θ).primes b = s := rfl
@[simp] theorem dvd_up : (dvd s good θ).up = 0 := by simp [up, dvd]
@[simp] theorem dvd_down : (dvd s good θ).down = 1 := by simp [down, dvd]
theorem maps_dvd (N : I.Z) (pos : 0 < a) (le : a ≤ 1) : (dvd s good θ).Maps (dvd s good θ) (N • .id _) a :=
  ⟨rfl, pos, fun _ => Mark.layer_of pos (fun _ => .inl rfl) fun _ h => by
    obtain ⟨y, e⟩ := h ((mul_one a).trans_le le)
    simp only [dvd, Hom.id_app] at e
    exact ⟨N • y, by simp [dvd, e]⟩⟩
end

theorem maps_id : M.Maps M (.id A) 1 := ⟨rfl, one_pos, by simp⟩

namespace Maps
variable {M} {M' : Marking X ι B} {M'' : Marking X ι C} {f f' : A.Hom B}

protected theorem smul (h : M.Maps M' f a) (N : I.Z) : M.Maps M' (N • f) a :=
  ⟨h.1, h.2, fun m l => let ⟨a, b, c⟩ := h.3 m l
    ⟨(by simp [a ·]), (by simp [b ·]), fun lt => let ⟨y, e⟩ := c lt; ⟨N • y, by simp [e, smul_comm N]⟩⟩⟩
protected theorem add (h : M.Maps M' f a) (k : M.Maps M' f' a) : M.Maps M' (f + f') a :=
  ⟨h.1, h.2, fun m l => let ⟨a, b, c⟩ := h.3 m l; let ⟨a', b', c'⟩ := k.3 m l
    ⟨fun lt => by simp [a lt, a' lt], fun lt => by simp [b lt, b' lt], fun lt =>
      let ⟨y, e⟩ := c lt; let ⟨y', e'⟩ := c' lt; ⟨y + y', by simp [e, e']⟩⟩⟩
protected theorem comp {g : B.Hom C} {b} (k : M'.Maps M'' g b) (h : M.Maps M' f a) : M.Maps M'' (g.comp f) (a * b) :=
  ⟨h.1.trans k.1, mul_pos h.2 k.2, fun m l => by rw [Hom.comp_app]; exact k.3 (h.1 ▸ m) (h.3 m (by rwa [← mul_assoc]))⟩
protected theorem turn (h : M.Maps M' f a) (σ) : (M.turn σ).Maps (M'.turn σ) f a := ⟨h.1, h.2, h.3⟩

end Maps
end Marking

def Pretheory.term (T : Pretheory I X) (m : Mark A) (s : PrimeSet I) (γ : X.G) (ξ : I.K) (Y : T.gen.Noise A) : I.K :=
  (m.up + m.down) * s.family.mean (T.fit m · γ (ξ + (m.up + m.down).log - s.logCard) Y) - m.down * T.rk.dim Y

namespace Internal
variable {T : Reductions I X} {Y : S → T.gen.Noise A} {ξ : S → I.K}

@[fun_prop] theorem internal_localTerm₂ {m : Mark A} {p : S → I.P} {γ} (hp : Internal p) (hξ : Internal ξ) (h : Internal Y) :
    Internal fun x => T.fit m (p x) γ (ξ x) (Y x) := (T.internalMeanRank m γ).comp₂ hp (hξ.prodMk h)
@[fun_prop] theorem gain [Fintype ι] {M : Marking X ι A} (hξ : Internal ξ) (h : Internal Y) :
    Internal fun x => T.gain M (ξ x) (Y x) := by unfold Pretheory.gain; dsimp only; fun_prop

end Internal

namespace Reductions
variable (T : Reductions I X)

section
variable (m : Mark A) (p : I.P) (γ : X.G) (δ ξ : I.K) (s : PrimeSet I) (Y : T.gen.Noise A)

theorem exists_fits : ∃ Z : T.loc.Noise A,
    ∀ x, x ∈ Z ↔ x ∈ T.hat Y ∧ x - m.pole p x ∈ T.O (m.up / (m.up + m.down)) ∧ m.Cong p x := by
  obtain ⟨t, le⟩ := T.loc.le_box ((T.hat Y).map (m.form p))
  let f := Hom.id A - m.pole p
  refine ⟨((T.hat Y).pull f (T.deep ((T.hat Y).map f) (m.up / (m.up + m.down)))).pull (m.form p) (m.modulus p • T.loc.box 0 t), fun x => ?_⟩
  simp only [Noise.mem_pull, and_assoc, mem_deep]
  refine and_congr_right fun h => (and_iff_right (app_mem_map f h)).trans (and_congr (by simp [f]) (mem_smul.trans ?_))
  exact exists_congr fun y => ⟨(·.2.symm), fun e => ⟨mem_box_of_smul (m.modulus_ne_zero p) (e ▸ le _ (app_mem_map _ h)), e.symm⟩⟩

def fits : T.loc.Noise A := (T.exists_fits m p Y).choose

theorem mem_fits {m : Mark A} {p Y x} :
    x ∈ T.fits m p Y ↔ x ∈ T.hat Y ∧ x - m.pole p x ∈ T.O (m.up / (m.up + m.down)) ∧ m.Cong p x :=
  (T.exists_fits m p Y).choose_spec x

theorem fit_eq_dim_mrk_fits : T.fit m p γ δ Y = (T.marking₂ p (some γ) δ).dim (T.fits m p Y) := T.meanRankEq γ δ fun _ => T.mem_fits
theorem localTerm_fit_nonneg : 0 ≤ T.fit m p γ δ Y := by rw [fit_eq_dim_mrk_fits]; apply Rank.dim_nonneg
theorem fit_le_dim : T.fit m p γ δ Y ≤ T.rk.dim Y := by
  rw [fit_eq_dim_mrk_fits, ← T.dim_hat p γ δ]; exact Rank.mono _ fun _ h => (T.mem_fits.1 h).1
theorem fit_le_fit_add_gap (Z) : T.fit m p γ δ Y ≤ T.fit m p γ δ Z + T.rk.gap Y Z := by
  have a := ((T.marking₂ p γ δ).gap_mono (Y := T.fits m p Y) (fun _ h => (T.mem_fits.1 h).1) le_rfl).trans (T.gap_hat_le p γ δ Y Z)
  have b := (T.marking₂ p γ δ).mono (Y := T.fits m p Y ⊓ T.hat Z) (Z := T.fits m p Z) (by simp +contextual [le_iff, mem_fits])
  rw [Rank.gap_eq] at a
  rw [fit_eq_dim_mrk_fits, fit_eq_dim_mrk_fits]; linarith

theorem fit_map_sublattice {m : Mark A} {m' : Mark B} {p} {f : A.Hom B} (g : B.Hom A) (γ δ Y) (inv : ∀ x : T.gen.E A, g (f x) = x)
    (h : ∀ x ∈ T.hat Y, f x - m'.pole p (f x) ∈ T.O (m'.up / (m'.up + m'.down)) ∧ m'.Cong p (f x) ↔
      x - m.pole p x ∈ T.O (m.up / (m.up + m.down)) ∧ m.Cong p x) : T.fit m' p γ δ (Y.map f) = T.fit m p γ δ Y := by
  have k := T.app_eq_on_hat (Y := Y) (f := g.comp f) (g := .id A) (by simp [inv])
  rw [fit_eq_dim_mrk_fits, fit_eq_dim_mrk_fits, ← Rank.dim_map_of_injective _ (Y := T.fits m p Y) (f := f) fun x m e => by
    simpa [e] using (k x (T.mem_fits.1 m).1).symm]
  congr 1
  ext y
  simp only [mem_fits, T.hat_map_of_inverse f Y g fun x _ => inv x, Noise.mem_map]
  exact ⟨fun ⟨⟨x, m, e⟩, a⟩ => ⟨x, ⟨m, (h x m).1 (e ▸ a)⟩, e⟩, fun ⟨x, ⟨m, a⟩, e⟩ => ⟨⟨x, m, e⟩, e ▸ (h x m).2 a⟩⟩

theorem term_le_add (Z) : T.term m s γ ξ Y ≤ T.term m s γ ξ Z + m.up * T.rk.gap Y Z + m.down * T.rk.gap Z Y := by
  unfold Pretheory.term
  generalize ξ + _ - _ = δ
  have := s.family.mean_mono fun p _ => T.fit_le_fit_add_gap m p γ δ Y Z
  rw [Family.mean_add _, Family.mean_const] at this
  linear_combination mul_le_mul_of_nonneg_left this (add_nonneg m.up_nonneg m.down_nonneg) + m.down * T.rk.gap_comm Y Z

end

variable [Fintype ι] (M : Marking X ι A) (ξ : I.K) (Y Z : T.gen.Noise A)

theorem gain_eq : T.gain M ξ Y = ∑ b, (∑ γ, T.term (M.mark b γ) (M.primes b) γ ξ Y) / Fintype.card X.G := rfl
@[simp] theorem gain_bot : T.gain M ξ ⊥ = 0 := by
  have (m : Mark A) (p γ δ) : T.fit m p γ δ ⊥ = 0 := (T.localTerm_fit_nonneg ..).antisymm' ((T.fit_le_dim ..).trans_eq T.rk.dim_bot)
  simp [Pretheory.gain, this]
theorem gain_le_add : T.gain M ξ Y ≤ T.gain M ξ Z + M.up * T.rk.gap Y Z + M.down * T.rk.gap Z Y := by
  simp only [gain_eq, Marking.up, Marking.down, Finset.sum_mul, div_mul_eq_mul_div, ← Finset.sum_add_distrib, ← add_div]
  gcongr
  apply term_le_add

theorem gain_dvd (s : PrimeSet I) (good) {θ w} {Y : T.gen.Noise (int I)} (h : Y ≤ T.gen.β w) :
    T.gain (.dvd s good θ) ξ Y =
      -s.family.mean fun p => (T.marking₂ p none (ξ - s.logCard)).gap (T.hat Y) (p.pow θ • T.loc.β (w - (p.pow θ).size)) := by
  have (p : I.P) (γ δ) : T.fit ((Marking.dvd s good θ).mark () γ) p γ δ Y =
      T.rk.dim Y - (T.marking₂ p γ δ).gap (T.hat Y) (p.pow θ • T.loc.β (w - (p.pow θ).size)) := by
    rw [Rank.gap_eq, dim_hat, sub_sub_cancel]
    refine T.meanRankEq γ δ fun x => mem_inf.trans (and_congr_right fun m => ?_)
    simp only [mem_smul_β (p.pow_ne_zero θ), Marking.dvd]
    simp [T.hat_le_β h m, T.mem_O_zero]
  have n : (Fintype.card X.G : I.K) ≠ 0 := by simp
  simp only [gain_eq, Pretheory.term, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, this]
  simp only [Marking.dvd, zero_add, one_mul, K.log_one, add_zero]
  rw [div_eq_iff n, neg_mul, mul_comm, ← Family.mean_const_mul _ _]
  simp only [gap_none]
  rw [Family.mean_finset_sum _ _, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun γ _ => by rw [Family.mean_sub _, Family.mean_const]; ring

end Reductions
end FiniteCoverTheory.DivisibilityMarkings
