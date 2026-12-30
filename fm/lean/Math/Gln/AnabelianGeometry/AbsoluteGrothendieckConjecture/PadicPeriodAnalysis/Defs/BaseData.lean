import Mathlib

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

open scoped BigOperators

abbrev padicRationalSpace (p : ℕ) [Fact p.Prime] (h : ℕ) : Type := Fin h → ℚ_[p]

noncomputable def expConvergenceRadius (p : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))

structure W4Base (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] where
  norm_p : ‖(p : Cp)‖ = (p : ℝ)⁻¹
  isom : ∀ (σ : G) (x : Cp), ‖σ • x‖ = ‖x‖
  G_compact : CompactSpace G
  orbit_cont : ∀ x : Cp, Continuous fun σ : G => σ • x
  ι : ℤ_[p] →+* Cp
  ι_cont : Continuous ι
  C : Subfield Cp
  C_closed : IsClosed (C : Set Cp)
  C_stable : ∀ σ : G, ∀ x ∈ C, σ • x ∈ C
  F' : Subfield Cp
  F'_closed : IsClosed (F' : Set Cp)
  C_le_F' : C ≤ F'
  F'_stable : ∀ σ : G, ∀ x ∈ F', σ • x ∈ F'
  dense_alg : ∀ x : Cp, ∀ ε : ℝ, 0 < ε → ∃ y : Cp, IsAlgebraic F' y ∧ ‖x - y‖ < ε
  galois : ∀ (L : IntermediateField F' Cp), FiniteDimensional F' L → IsGalois F' L →
    ∀ e : L ≃ₐ[F'] L, ∃ σ : G, (∀ x ∈ F', σ • x = x) ∧ ∀ y : L, σ • (y : Cp) = (e y : Cp)
  chi : G →* ℤ_[p]ˣ
  chi_cont : Continuous fun σ : G => ((chi σ : ℤ_[p]ˣ) : ℤ_[p])
  chi_cyc : ∀ (n : ℕ) (ζ : Cp), ζ ^ (p ^ n) = 1 → ∀ σ : G,
    σ • ζ = ζ ^ ((PadicInt.toZModPow n (chi σ : ℤ_[p])).val)
  chi_eq_one_of_fixes : ∀ σ : G, (∀ x ∈ F', σ • x = x) → chi σ = 1
  h : ℕ
  act : G →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)
  act_lat : ∀ (σ : G) (a : padicRationalSpace p h), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1
  act_cont : ∀ a : padicRationalSpace p h, Continuous fun σ : G => act σ a
  act_eq_self_of_fixes : ∀ σ : G, (∀ x ∈ F', σ • x = x) → ∀ a, act σ a = a
  d : ℕ
  e : ℕ
  c : Fin (d + 1) → (padicRationalSpace p h →+ Cp)
  c_cont : ∀ j, Continuous (c j)
  c_mem : ∀ j a, c j a ∈ C
  c_inj : ∀ a, (∀ j, c j a = 0) → a = 0
  c_equiv : ∀ (σ : G) j a, c j (act σ a) = ι (chi σ : ℤ_[p]) * σ • c j a
  up : Fin e → (padicRationalSpace p h →+ Cp)
  up_cont : ∀ l, Continuous (up l)
  up_mem : ∀ l a, up l a ∈ C
  up_equiv : ∀ (σ : G) l a, up l (act σ a) = σ • up l a
  ta : Fin (d + 1) → Cp
  K' : Subfield Cp
  K'_closed : IsClosed (K' : Set Cp)
  K'_le_C : K' ≤ C
  K'_fix : ∀ σ : G, ∀ x ∈ K', σ • x = x
  K'_discrete : ∃ π ∈ K', 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ∀ x ∈ K', x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖π‖ ^ n
  vr : Cp
  vr' : Fin e → Cp
  varrho_mem : vr ∈ K'
  vr'_mem : ∀ l, vr' l ∈ K'
  baseElementNeZero : vr ≠ 0
  vr'_ne : ∀ l, vr' l ≠ 0
  K'_res : ∀ P : Polynomial K', P.Monic → 0 < P.natDegree → (∀ i, ‖(P.coeff i : Cp)‖ ≤ 1) →
    ∃ x ∈ K', ‖x‖ ≤ 1 ∧ ‖Polynomial.aeval x P‖ < 1
  KPrimeExtensionsTotallyRamified : ∀ E : IntermediateField K' Cp, FiniteDimensional K' E →
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧ (∃ π ∈ K', ‖π‖ = ‖vp‖ ^ Module.finrank K' E) ∧
      (∀ x ∈ K', x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank K' E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank K' E) → Cp, (∀ i, a i ∈ K') ∧
        z = ∑ i, a i * vp ^ (i : ℕ))
  C_alg : ∀ y : Cp, IsAlgebraic K' y → y ∈ C
  C_dense : ∀ x ∈ C, ∀ ε : ℝ, 0 < ε → ∃ y : Cp, IsAlgebraic K' y ∧ ‖x - y‖ < ε
  C_algClosed : ∀ P : Polynomial C, 0 < P.natDegree → ∃ x : C, P.IsRoot x
  h_eq : h = d + 1 + e
  ht_indep : ∀ (lc : Fin (d + 1) → Cp) (lu : Fin e → Cp), (∀ j, lc j ∈ C) → (∀ l, lu l ∈ C) →
    (∀ a, ∑ j, lc j * c j a + ∑ l, lu l * up l a = 0) → lc = 0 ∧ lu = 0
  galK : ∀ (L : IntermediateField K' Cp), FiniteDimensional K' L → IsGalois K' L →
    ∀ e : L ≃ₐ[K'] L, ∃ σ : G, ∀ y : L, σ • (y : Cp) = (e y : Cp)
  m2 : ℕ
  y : Fin (d + m2) → Cp
  y_ne : ∀ i, y i ≠ 0
  y_z : ∀ i : Fin d, y (Fin.castAdd m2 i) ∈ Subfield.closure ((K' : Set Cp) ∪ Set.range ta)
  pointCoordAlgebraic : ∀ j, IsAlgebraic
    (Subfield.closure ((K' : Set Cp) ∪ Set.range fun i : Fin d => y (Fin.castAdd m2 i))) (ta j)
  y_gauss : ∀ i : Fin m2, ‖y (Fin.natAdd d i)‖ = 1
  y_indep : ∀ n : Fin (d + m2) → ℤ, (∀ i, ‖y i‖ = 1 → n i = 0) →
    (∃ q : ℚ, ∏ i, ‖y i‖ ^ n i = (p : ℝ) ^ (q : ℝ)) → n = 0
  y_monomial : ∀ P : MvPolynomial (Fin (d + m2)) Cp, (∀ I, P.coeff I ∈ K') →
    ‖MvPolynomial.eval y P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i)
  y_monomialC : ∀ P : MvPolynomial (Fin (d + m2)) Cp, (∀ I, P.coeff I ∈ C) →
    ‖MvPolynomial.eval y P‖ = ⨆ I, ‖P.coeff I‖ * ∏ i, ‖y i‖ ^ (I i)
  Ph0 : Subfield Cp
  Ph0_closed : IsClosed (Ph0 : Set Cp)
  Ph0_gen : Subfield.closure ((K' : Set Cp) ∪ Set.range y) ≤ Ph0
  Ph0_dense : ∀ x ∈ Ph0, ∀ ε : ℝ, 0 < ε →
    ∃ z ∈ Subfield.closure ((K' : Set Cp) ∪ Set.range y), ‖x - z‖ < ε
  H' : Subfield Cp
  Hgen : Finset Cp
  HgenIsAlgebraic : ∀ x ∈ Hgen, IsAlgebraic Ph0 x
  H'_eq : H' = Subfield.closure ((Ph0 : Set Cp) ∪ (Hgen : Set Cp))
  H'_reg : ∀ x ∈ H', IsAlgebraic K' x → x ∈ K'
  H'_fix : ∀ (σ : G), ∀ x ∈ H', σ • x = x
  H'_le_F' : H' ≤ F'
  F'_dense : ∀ x ∈ F', ∀ ε : ℝ, 0 < ε →
    ∃ z ∈ Subfield.closure ((H' : Set Cp) ∪ {w | IsAlgebraic K' w}), ‖x - z‖ < ε
  F'_fin : ∃ bs : Finset Cp, (bs : Set Cp) ⊆ H' ∧ ∀ x ∈ F', ∃ a : Cp → Cp,
    (∀ b ∈ bs, ∀ ε : ℝ, 0 < ε →
      ∃ w ∈ Subfield.closure ((C : Set Cp) ∪ Set.range y), ‖a b - w‖ < ε) ∧
    x = ∑ b ∈ bs, a b * b
  pointCoordMem : ∀ j, ta j ∈ H'
  auxiliary_zero_case : ta 0 = 1
  tau_linearIndependent : ∀ a : Fin (d + 1) → Cp, (∀ j, a j ∈ K') → ∑ j, a j * ta j = 0 → a = 0

namespace W4Base

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

def De : Subgroup G where
  carrier := {σ | ∀ x ∈ S.F', σ • x = x}
  one_mem' := by intro x _; simp
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_smul, hb x hx, ha x hx]
  inv_mem' := by
    intro a ha x hx
    rw [inv_smul_eq_iff, ha x hx]

def fix (H : Subgroup G) : Subfield Cp where
  carrier := {x | ∀ σ ∈ H ⊓ S.De, σ • x = x}
  zero_mem' := by intro σ _; simp
  one_mem' := by intro σ _; simp
  add_mem' := by
    intro a b ha hb σ hσ
    rw [smul_add, ha σ hσ, hb σ hσ]
  mul_mem' := by
    intro a b ha hb σ hσ
    rw [smul_mul', ha σ hσ, hb σ hσ]
  neg_mem' := by
    intro a ha σ hσ
    rw [smul_neg, ha σ hσ]
  inv_mem' := by
    intro a ha σ hσ
    rw [smul_inv'', ha σ hσ]

def finOverF' (F : Subfield Cp) : Prop :=
  ∃ bs : Finset Cp, ∀ x ∈ F, ∃ a : Cp → Cp, (∀ b, a b ∈ S.F') ∧ x = ∑ b ∈ bs, a b * b

def be (a : padicRationalSpace p S.h) : Cp := ∑ j, S.c j a * S.ta j

abbrev g : ℕ := S.e + 1

def lin (a : padicRationalSpace p S.h) : Fin S.g → Cp := Fin.cons (S.be a) fun l => S.up l a

def rad : Fin S.g → ℝ := Fin.cons ‖S.vr‖ fun l => ‖S.vr' l‖

noncomputable def gnorm (a : padicRationalSpace p S.h) : ℝ := ⨆ i, S.rad i * ‖S.lin a i‖

def lat (n : ℕ) : AddSubgroup (padicRationalSpace p S.h) where
  carrier := {a | ∀ i, ‖a i‖ ≤ (p : ℝ) ^ n}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    exact (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha i) (hb i))
  neg_mem' := by intro a ha i; simpa using ha i

def sDom : Prop := ∀ (a : padicRationalSpace p S.h) (l : Fin S.e), ‖S.vr' l‖ * ‖S.up l a‖ ≤ ‖S.vr‖ * ‖S.be a‖

def taAreMonomialVariables : Prop := ∀ i : Fin S.d, S.y (Fin.castAdd S.m2 i) = S.ta i.succ

def T : Set (padicRationalSpace p S.h) := {a | S.gnorm a < expConvergenceRadius p}

end

end W4Base

structure W4Norm {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) : Prop where
  pos : ∀ a, a ≠ 0 → S.gnorm a ≠ 0
  ne_expConvergenceRadius : ∀ a, S.gnorm a ≠ expConvergenceRadius p
  T_sub : ∃ n0 : ℕ, S.T ⊆ (S.lat n0 : Set (padicRationalSpace p S.h))


namespace W4Base

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

abbrev PS : Type := MvPowerSeries (Fin S.g) Cp

def coeffIn (F : Subfield Cp) : Subring S.PS where
  carrier := {f | ∀ I, MvPowerSeries.coeff I f ∈ F}
  zero_mem' := by intro I; simp
  one_mem' := by
    intro I
    rw [MvPowerSeries.coeff_one]
    split_ifs
    · exact one_mem F
    · exact zero_mem F
  add_mem' := by
    intro a b ha hb I
    rw [map_add]
    exact add_mem (ha I) (hb I)
  neg_mem' := by
    intro a ha I
    rw [map_neg]
    exact neg_mem (ha I)
  mul_mem' := by
    intro a b ha hb I
    rw [MvPowerSeries.coeff_mul]
    exact sum_mem fun x _ => mul_mem (ha _) (hb _)

def PolydiscTateAlgebra (F : Subfield Cp) : Subring S.PS :=
  MvPowerSeries.IsRestricted.subring S.rad ⊓ S.coeffIn F

def gauss (f : S.PS) : ℝ := MvPowerSeries.gaussNorm (fun a : Cp => ‖a‖) S.rad f

def expLin (lam : Fin S.g → Cp) : S.PS :=
  fun I => ∏ i, lam i ^ I i / ((I i).factorial : Cp)

def rel : Set (AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :=
  {x | ∃ t ∈ S.T, x = AddMonoidAlgebra.single t 1 - AddMonoidAlgebra.single 0 (S.expLin (S.lin t))}

abbrev Ainf : Type := AddMonoidAlgebra S.PS (padicRationalSpace p S.h) ⧸ Ideal.span S.rel

def mono (a : padicRationalSpace p S.h) (f : S.PS) : S.Ainf :=
  Ideal.Quotient.mk _ (AddMonoidAlgebra.single a f)

def A (n : ℕ) (F : Subfield Cp) : Subring S.Ainf :=
  Subring.closure {x | ∃ a ∈ S.lat n, ∃ f ∈ S.PolydiscTateAlgebra F, x = S.mono a f}

theorem lat_mono {m n : ℕ} (h : m ≤ n) : S.lat m ≤ S.lat n := by
  intro a ha i
  exact (ha i).trans (pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) h)

theorem A_mono {m n : ℕ} (h : m ≤ n) (F : Subfield Cp) : S.A m F ≤ S.A n F := by
  apply Subring.closure_mono
  rintro x ⟨a, ha, f, hf, rfl⟩
  exact ⟨a, S.lat_mono h ha, f, hf, rfl⟩

theorem levelAlgebra_mono_subfield (n : ℕ) {F F₂ : Subfield Cp} (h : F ≤ F₂) : S.A n F ≤ S.A n F₂ := by
  apply Subring.closure_mono
  rintro x ⟨a, ha, f, hf, rfl⟩
  refine ⟨a, ha, f, ⟨hf.1, fun I => h (hf.2 I)⟩, rfl⟩

def repNorm (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) : ℝ := ⨆ a, S.gauss (y.coeff a)

def qnorm (x : S.Ainf) : ℝ :=
  ⨅ y : {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = x}, S.repNorm y.1

def snorm (x : S.Ainf) : ℝ := ⨅ k : ℕ, S.qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))

def powerSeriesFamilyIterate (pp : Fin S.g → MvPowerSeries (Fin S.g) Cp) :
    ℕ → Fin S.g → MvPowerSeries (Fin S.g) Cp
  | 0 => fun i => MvPowerSeries.X i
  | k + 1 => fun i => MvPowerSeries.subst (powerSeriesFamilyIterate pp k) (pp i)

def semilinearActPowerSeries (σ : G) (f : S.PS) : S.PS :=
  fun I => S.ι (S.chi σ : ℤ_[p]) ^ (I 0) * σ • MvPowerSeries.coeff I f

def E : S.PS →ₗ[Cp] S.PS :=
  (LinearMap.mulLeft Cp (MvPowerSeries.X (0 : Fin S.g))).comp (MvPowerSeries.pderiv (R := Cp) (0 : Fin S.g)).toLinearMap

def integralPowerSeries : Subring (MvPowerSeries (Fin S.g) Cp) where
  carrier := {f | ∀ I, ‖MvPowerSeries.coeff I f‖ ≤ 1}
  zero_mem' := by intro I; simp
  one_mem' := by
    intro I
    rw [MvPowerSeries.coeff_one]
    split_ifs <;> simp
  add_mem' := by
    intro a b ha hb I
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha I) (hb I))
  neg_mem' := by
    intro a ha I
    rw [map_neg, norm_neg]
    exact ha I
  mul_mem' := by
    intro a b ha hb I
    rw [MvPowerSeries.coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (ha _) (norm_nonneg _) (hb _)

end

end W4Base

end AbsoluteGrothendieck.PadicPeriodAnalysis.Defs
