import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitUnfolding.IwasawaIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.SplitUnfoldingIwasawa
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QS

variable {x : LocalCorrespondence.LF}

instance maximalCompact_borelSpace (r : ℕ) : BorelSpace (RamanujanSelberg.KO x.v r) := ⟨rfl⟩

theorem map_count_equiv {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α] (e : α ≃ᵐ α) :
    (Measure.count : Measure α).map e = Measure.count := by
  refine le_antisymm (e.injective.map_count_le e.measurable) ?_
  have h := e.symm.injective.map_count_le e.symm.measurable
  calc (Measure.count : Measure α) = (Measure.count.map e.symm).map e := by
        rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ ≤ Measure.count.map e := Measure.map_mono h e.measurable

theorem unit_dec (D : LocalCorrespondence.Ms x) (l : x.Kˣ) : ∃ (v : ℤ) (u : x.Kˣ), Valued.v (u : x.K) = 1 ∧ l = D.ϖ ^ v * u := by
  have h0 : Valued.v (l : x.K) ≠ 0 := by simp
  refine ⟨-(WithZero.log (Valued.v (l : x.K))), D.ϖ ^ (WithZero.log (Valued.v (l : x.K))) * l, ?_, ?_⟩
  · have hu : Valued.v ((D.ϖ : x.K)) = WithZero.exp (-1 : ℤ) := D.unif
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hu, ← WithZero.exp_zsmul]
    have hl : Valued.v (l : x.K) = WithZero.exp (WithZero.log (Valued.v (l : x.K))) := (WithZero.exp_log h0).symm
    rw [hl, ← WithZero.exp_add, WithZero.exp_log h0]
    rw [show WithZero.log (Valued.v (l : x.K)) • (-1 : ℤ) + WithZero.log (Valued.v (l : x.K)) = 0 by simp]
    rfl
  · rw [← mul_assoc, ← _root_.zpow_add, neg_add_cancel, _root_.zpow_zero, one_mul]


theorem prod_zpow' {ι K : Type} [Field K] (s : Finset ι) {a : K} (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add₀ ha]

theorem sum_lin (r : ℕ) : ∑ j : Fin r, (((r : ℕ) : ℤ) - 1 - 2 * (j.val : ℤ)) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ((r : ℤ) - 1 - 2 * (j : ℤ))) r]
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 * (j : ℤ)) = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, h]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem one_lt_residueCard₂ (x : LocalCorrespondence.LF) : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v

theorem q_ne (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have : 0 < x.q := lt_trans one_pos (one_lt_residueCard₂ x)
  exact_mod_cast this.ne'

def uO (u : x.Kˣ) (h : Valued.v (u : x.K) = 1) : (x.v.adicCompletionIntegers x.F)ˣ where
  val := ⟨u, (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h.le⟩
  inv := ⟨((u⁻¹ : x.Kˣ) : x.K), (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one])⟩
  val_inv := Subtype.ext (by simp)
  inv_val := Subtype.ext (by simp)

def sc (r : ℕ) (u : x.Kˣ) (h : Valued.v (u : x.K) = 1) : RamanujanSelberg.KO x.v r :=
  ⟨GeneralLinearGroup.map (x.v.adicCompletionIntegers x.F).subtype (RamanujanSelberg.blockScalarDiagonal r (uO u h)), ⟨_, rfl⟩⟩

theorem sc_val (r : ℕ) (u : x.Kˣ) (h : Valued.v (u : x.K) = 1) :
    (sc r u h).1.val = diagonal fun _ => (u : x.K) := by
  ext i j
  simp [sc, RamanujanSelberg.blockScalarDiagonal, diagonal_apply, uO]
  split_ifs <;> simp

def TmE (r : ℕ) (v : ℤ) (g : RamanujanSelberg.KO x.v r) : IwasawaIndex x r ≃ IwasawaIndex x r where
  toFun i := (i.1 + fun _ => v, g * i.2)
  invFun i := (i.1 - fun _ => v, g⁻¹ * i.2)
  left_inv i := by simp; rfl
  right_inv i := by simp; rfl

def Tm (r : ℕ) (v : ℤ) (g : RamanujanSelberg.KO x.v r) : IwasawaIndex x r ≃ᵐ IwasawaIndex x r where
  toEquiv := TmE r v g
  measurable_toFun := by
    show Measurable fun i : IwasawaIndex x r => ((i.1 + fun _ => v, g * i.2) : IwasawaIndex x r)
    exact ((measurable_of_countable (fun μ : Fin r → ℤ => μ + fun _ => v)).comp measurable_fst).prodMk
      ((continuous_const_mul g).measurable.comp measurable_snd)
  measurable_invFun := by
    show Measurable fun i : IwasawaIndex x r => ((i.1 - fun _ => v, g⁻¹ * i.2) : IwasawaIndex x r)
    exact ((measurable_of_countable (fun μ : Fin r → ℤ => μ - fun _ => v)).comp measurable_fst).prodMk
      ((continuous_const_mul g⁻¹).measurable.comp measurable_snd)

theorem iwasawaShift_apply (r : ℕ) (v : ℤ) (g : RamanujanSelberg.KO x.v r) (i : IwasawaIndex x r) :
    Tm r v g i = ((i.1 + fun _ => v, g * i.2) : IwasawaIndex x r) := rfl

theorem measurePreserving_iwasawaShift (D : LocalCorrespondence.Ms x) (r : ℕ) [SFinite (D.dk r)] (v : ℤ) (g : RamanujanSelberg.KO x.v r) :
    MeasurePreserving (Tm r v g) (νI D r) (νI D r) := by
  have := D.haarK r
  let e₁ : (Fin r → ℤ) ≃ᵐ (Fin r → ℤ) :=
    { toEquiv := Equiv.addRight fun _ => v, measurable_toFun := measurable_of_countable _,
      measurable_invFun := measurable_of_countable _ }
  have h1 : MeasurePreserving e₁ Measure.count Measure.count := ⟨e₁.measurable, map_count_equiv e₁⟩
  have h2 : MeasurePreserving (g * ·) (D.dk r) (D.dk r) := measurePreserving_mul_left _ g
  have e : (Tm r v g : IwasawaIndex x r → IwasawaIndex x r) = Prod.map e₁ (g * ·) := funext fun i => rfl
  rw [e]
  exact h1.prod h2

theorem dl_Tm_eq_self {r : ℕ} (v : ℤ) (g : RamanujanSelberg.KO x.v r) (i : IwasawaIndex x r) : dl (Tm r v g i) = dl i := by
  rw [iwasawaShift_apply]
  unfold dl
  simp only [Pi.add_apply, mul_add, zpow_add₀ (q_ne x), Finset.prod_mul_distrib]
  rw [prod_zpow' _ (q_ne x) (fun j : Fin r => (((r : ℕ) : ℤ) - 1 - 2 * (j.val : ℤ)) * v), ← Finset.sum_mul, sum_lin,
    zero_mul, zpow_zero, mul_one]

theorem iwasawaMatrix_iwasawaShift (D : LocalCorrespondence.Ms x) {r : ℕ} (v : ℤ) (u : x.Kˣ) (h : Valued.v (u : x.K) = 1) (i : IwasawaIndex x r) :
    IwasawaMatrix D (Tm r v (sc r u h) i) = ((D.ϖ ^ v * u : x.Kˣ) : x.K) • IwasawaMatrix D i := by
  rw [iwasawaShift_apply]
  unfold IwasawaMatrix
  dsimp only
  rw [Subgroup.coe_mul, Units.val_mul, sc_val, ← Matrix.mul_assoc, diagonal_mul_diagonal, ← Matrix.smul_mul]
  congr 1
  ext a b
  by_cases hab : a = b
  · subst hab
    simp only [diagonal_apply_eq, Matrix.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [_root_.zpow_add, Units.val_mul, Units.val_mul]
    ring_nf
  · simp [hab]


theorem scale (D : LocalCorrespondence.Ms x) (r : ℕ) [SFinite (D.dk r)] (l : x.Kˣ) : ∃ T : IwasawaIndex x r ≃ᵐ IwasawaIndex x r,
    MeasurePreserving T (νI D r) (νI D r) ∧ ∀ i, IwasawaMatrix D (T i) = (l : x.K) • IwasawaMatrix D i ∧ dl (T i) = dl i := by
  obtain ⟨v, u, hu, rfl⟩ := unit_dec D l
  exact ⟨Tm r v (sc r u hu), measurePreserving_iwasawaShift D r v _, fun i => ⟨iwasawaMatrix_iwasawaShift D v u hu i, dl_Tm_eq_self v _ i⟩⟩

end ArtinGaloisProofs.SplitUnfoldingIwasawa
