import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.GaussNormReduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.CoordinatesAndLaws

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

section Poly

variable {k : Type} [Field k] {σ τ : Type}

theorem bind_mem_subalgebra_of_supported {s : Set σ} {c : MvPolynomial σ k} (hc : c ∈ MvPolynomial.supported k s)
    {a : σ → MvPolynomial τ k} {T : Subalgebra k (MvPolynomial τ k)} (ha : ∀ v ∈ s, a v ∈ T) :
    MvPolynomial.bind₁ a c ∈ T := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨v, hv, rfl⟩ := hx; rw [MvPolynomial.bind₁_X_right]; exact ha v hv
  | algebraMap r => rw [AlgHom.commutes]; exact T.algebraMap_mem r
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem bind_eq_C_constantCoeff_of_supported {s : Set σ} {c : MvPolynomial σ k} (hc : c ∈ MvPolynomial.supported k s)
    {a : σ → MvPolynomial τ k} (ha : ∀ v ∈ s, a v = 0) :
    MvPolynomial.bind₁ a c = MvPolynomial.C (MvPolynomial.constantCoeff c) := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨v, hv, rfl⟩ := hx; simp [ha v hv]
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, map_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, map_mul, map_mul]

variable {g : ℕ}

def polyLawNsmul (F : Fin g → MvPolynomial (Fin g ⊕ Fin g) k) : ℕ → Fin g → MvPolynomial (Fin g) k
  | 0 => fun _ => 0
  | m + 1 => fun i => MvPolynomial.bind₁ (Sum.elim (polyLawNsmul F m) MvPolynomial.X) (F i)

theorem multiplicationIterate_sub_mem_supported_lower {F : Fin g → MvPolynomial (Fin g ⊕ Fin g) k} (hF : IsTriangularPolyLaw F) (m : ℕ) :
    ∀ i : Fin g, polyLawNsmul F m i - (m : MvPolynomial (Fin g) k) * MvPolynomial.X i ∈
      MvPolynomial.supported k {l : Fin g | l < i} := by
  induction m with
  | zero => intro i; simp [polyLawNsmul]
  | succ m ih =>
    intro i
    have h1 := bind_mem_subalgebra_of_supported (hF i) (a := Sum.elim (polyLawNsmul F m) MvPolynomial.X)
      (T := MvPolynomial.supported k {l : Fin g | l < i}) (by
        rintro (l | l) hl
        · have hl' : l < i := hl
          have e : polyLawNsmul F m l = (polyLawNsmul F m l - (m : MvPolynomial (Fin g) k) * MvPolynomial.X l) +
              (m : MvPolynomial (Fin g) k) * MvPolynomial.X l := by ring
          rw [Sum.elim_inl, e]
          exact add_mem (MvPolynomial.supported_mono (fun x (hx : x < l) => hx.trans hl') (ih l))
            (mul_mem (natCast_mem _ m) (MvPolynomial.X_mem_supported.2 hl'))
        · exact MvPolynomial.X_mem_supported.2 (show l < i from hl))
    rw [map_sub, map_sub, MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_X_right, Sum.elim_inl,
      Sum.elim_inr] at h1
    have h2 := add_mem h1 (ih i)
    convert h2 using 1
    simp only [polyLawNsmul]
    push_cast
    ring

end Poly

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {g : ℕ}

def seriesLawNsmul (F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K) : ℕ → Fin g → MvPowerSeries (Fin g) K
  | 0 => fun _ => 0
  | m + 1 => fun i => subst (Sum.elim (seriesLawNsmul F m) X) (F i)

theorem elim_const {a : Fin g → MvPowerSeries (Fin g) K} (ha : ∀ i, constantCoeff (a i) = 0)
    (v : Fin g ⊕ Fin g) : constantCoeff (Sum.elim a (X : Fin g → MvPowerSeries (Fin g) K) v) = 0 := by
  rcases v with v | v
  · exact ha v
  · simp

theorem constantCoeff_seriesLawNsmul {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K}
    (hF : ∀ i, constantCoeff (F i) = 0) (m : ℕ) : ∀ i, constantCoeff (seriesLawNsmul F m i) = 0 := by
  induction m with
  | zero => intro i; simp [seriesLawNsmul]
  | succ m ih => intro i; rw [seriesLawNsmul, constantCoeff_subst_of_zero (elim_const ih), hF]

theorem m_red {r : Red p K} {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K}
    {Fb : Fin g → MvPolynomial (Fin g ⊕ Fin g) r.k} (hF : ∀ i, constantCoeff (F i) = 0)
    (h : ∀ i, IsRed r (F i) (Fb i)) (m : ℕ) : ∀ i, IsRed r (seriesLawNsmul F m i) (polyLawNsmul Fb m i) := by
  induction m with
  | zero => intro i; exact isRed_zero
  | succ m ih =>
    intro i
    refine IsRed.subst (elim_const (constantCoeff_seriesLawNsmul hF m)) ?_ (h i)
    rintro (v | v)
    · exact ih v
    · exact isRed_X v

theorem hasSubst_C_mul_X₂ (c : K) : HasSubst fun i : Fin g => (C c * X i : MvPowerSeries (Fin g) K) :=
  hasSubst_of_constantCoeff_zero (by simp)

theorem m_subst {Z : Fin g → MvPowerSeries (Fin g) K}
    {F : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K} (hZ : Coord Z) (hL : Law Z F)
    (hF : ∀ i, constantCoeff (F i) = 0) (m : ℕ) :
    ∀ i, subst Z (seriesLawNsmul F m i) = scale (m : K) (Z i) := by
  have sZ := hZ.hasSubst
  induction m with
  | zero =>
    intro i
    have : (fun i : Fin g => (C ((0 : ℕ) : K) * X i : MvPowerSeries (Fin g) K)) = 0 := by
      funext i; simp
    rw [scale, this, subst_zero_of_constantCoeff_zero (hZ.1 i), seriesLawNsmul, ← coe_substAlgHom sZ,
      map_zero]
  | succ m ih =>
    intro i
    have s1 := hasSubst_of_constantCoeff_zero (elim_const (constantCoeff_seriesLawNsmul hF m))
    have sθ : HasSubst (Sum.elim (fun i : Fin g => (C (m : K) * X i : MvPowerSeries (Fin g) K)) X) :=
      hasSubst_of_constantCoeff_zero (elim_const (by simp))
    have sb := hasSubst_of_constantCoeff_zero (both_const hZ.1)
    have hA : HasSubst fun i : Fin g =>
        (X (Sum.inl i) + X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hl : HasSubst fun i : Fin g => (X (Sum.inl i) : MvPowerSeries (Fin g ⊕ Fin g) K) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have hr : HasSubst fun i : Fin g => (X (Sum.inr i) : MvPowerSeries (Fin g ⊕ Fin g) K) :=
      hasSubst_of_constantCoeff_zero (by simp)
    have e := congrArg (subst
      (Sum.elim (fun i : Fin g => (C (m : K) * X i : MvPowerSeries (Fin g) K)) X)) (hL i)
    rw [addV, subst_comp_subst_apply hA sθ, subst_comp_subst_apply sb sθ] at e
    rw [seriesLawNsmul, subst_comp_subst_apply s1 sZ, scale]
    convert e.symm using 2
    · funext v
      rcases v with v | v
      · rw [Sum.elim_inl, ih, both, Sum.elim_inl, inL, subst_comp_subst_apply hl sθ, scale]
        congr 1; funext l; rw [subst_X sθ, Sum.elim_inl]
      · rw [Sum.elim_inr, subst_X sZ, both, Sum.elim_inr, inR, subst_comp_subst_apply hr sθ]
        have : (fun l : Fin g => subst (Sum.elim
            (fun i : Fin g => (C (m : K) * X i : MvPowerSeries (Fin g) K)) X)
            (X (Sum.inr l) : MvPowerSeries (Fin g ⊕ Fin g) K)) = X := by
          funext l; rw [subst_X sθ, Sum.elim_inr]
        rw [this, subst_self, id]
    · funext l
      rw [subst_add sθ, subst_X sθ, subst_X sθ, Sum.elim_inl, Sum.elim_inr]
      push_cast
      rw [map_add, map_one]
      ring

theorem scale_scale₂ (c d : K) (f : MvPowerSeries (Fin g) K) :
    scale c (scale d f) = scale (c * d) f := by
  rw [scale, scale, subst_comp_subst_apply (hasSubst_C_mul_X₂ d) (hasSubst_C_mul_X₂ c), scale]
  congr 1; funext i
  rw [subst_mul (hasSubst_C_mul_X₂ c), subst_C, subst_X (hasSubst_C_mul_X₂ c), map_mul]
  ring

theorem iteratedMulPVanishesModMaximal_holds : IteratedMulPVanishesModMaximal p := by
  intro K _ _ _ g Z F hp hZ hL hT
  have sZ := hZ.hasSubst
  have hF : ∀ i, constantCoeff (F i) = 0 := fun i => (hT i).2.2.1
  obtain ⟨r⟩ := exists_red (p := p) (K := K) (by
    rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  choose Fb hFb using fun i => exists_isRed r (hT i).1 (hT i).2.1
  have hTb : IsTriangularPolyLaw Fb := (tri_iff hFb hF).1 hT
  have hPr := m_red hF hFb p
  have hPc := constantCoeff_seriesLawNsmul hF p
  have hPl : ∀ i, polyLawNsmul Fb p i ∈ MvPolynomial.supported r.k {l : Fin g | l < i} := fun i => by
    simpa using multiplicationIterate_sub_mem_supported_lower hTb p i
  have hP0 : ∀ i, MvPolynomial.constantCoeff (polyLawNsmul Fb p i) = 0 := fun i => by
    rw [CompatibilityTheory.MvPolynomial.constantCoeff_eq, ← (hPr i).2.2 0, coeff_zero_eq_constantCoeff_apply, hPc,
      r.res_zero]
  have key : ∀ n : ℕ, ∃ (a : Fin g → MvPowerSeries (Fin g) K) (b : Fin g → MvPolynomial (Fin g) r.k),
      (∀ i, constantCoeff (a i) = 0) ∧ (∀ i, IsRed r (a i) (b i)) ∧
      (∀ i : Fin g, (i : ℕ) < n → b i = 0) ∧ ∀ i, subst Z (a i) = scale ((p : K) ^ n) (Z i) := by
    intro n
    induction n with
    | zero =>
      refine ⟨X, MvPolynomial.X, by simp, isRed_X, by simp, fun i => ?_⟩
      have : (fun i : Fin g => (C ((p : K) ^ 0) * X i : MvPowerSeries (Fin g) K)) = X := by
        funext i; simp
      rw [subst_X sZ, scale, this, subst_self, id]
    | succ n ih =>
      obtain ⟨a, b, h0, h1, h2, h3⟩ := ih
      refine ⟨fun i => subst a (seriesLawNsmul F p i), fun i => MvPolynomial.bind₁ b (polyLawNsmul Fb p i),
        fun i => by rw [constantCoeff_subst_of_zero h0, hPc], fun i => IsRed.subst h0 h1 (hPr i),
        fun i hi => ?_, fun i => ?_⟩
      · beta_reduce
        rw [bind_eq_C_constantCoeff_of_supported (hPl i) fun l (hl : l < i) => h2 l (by have : (l : ℕ) < i := hl; omega),
          hP0, map_zero]
      · rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0) sZ, pow_succ,
          ← scale_scale₂, ← m_subst hZ hL hF p i, scale, subst_comp_subst_apply sZ (hasSubst_C_mul_X₂ _)]
        congr 1; funext l
        rw [h3, scale]
  obtain ⟨a, b, -, h1, h2, h3⟩ := key g
  intro i
  refine ⟨a i, (h1 i).1, (isRed_zero_iff (r := r) (h1 i).1).1 ?_, h3 i⟩
  rw [← h2 i i.2]
  exact h1 i

end

end AbsoluteGrothendieck.UltrametricPolydiscs
