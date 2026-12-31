import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Northcott
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open Complex MeasureTheory Set Filter Topology CellEstimates.ExpPolynomialsAndLatticeHeights
noncomputable section
namespace UnitaryConverseTheorem.NonvanishingMellinArgument

theorem strip {P Lf U : ℂ → ℂ} {ς s0 : ℝ} (h0 : 0 ≤ s0) (hP : Differentiable ℂ P) (hR : Rapid P 0 ς)
    (hL : DifferentiableOn ℂ Lf {s | 0 < s.re}) (hLb : ∀ a > 0, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → ‖Lf s‖ ≤ K)
    (hUc : ContinuousOn U {s | 0 ≤ s.re ∧ s.re ≤ ς}) (hUd : DifferentiableOn ℂ U {s | 0 < s.re ∧ s.re < ς})
    (hUb : ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → ‖U s‖ ≤ K) :
    ∀ a, s0 < a → ∃ K, Strip (fun s => (s - s0)⁻¹ * P s * Lf s * U s) a ς K := fun a ha => by
  obtain ⟨K₃, hK₃⟩ := hUb
  have a0 : 0 < a := h0.trans_lt ha
  obtain ⟨K₁, hK₁⟩ := hR 2
  obtain ⟨K₂, hK₂⟩ := hLb a a0
  have ne : ∀ s : ℂ, a ≤ s.re → a - s0 ≤ ‖s - s0‖ := fun s hs =>
    le_trans (by simpa using hs) (re_le_norm (s - s0))
  have ne' : ∀ s : ℂ, a ≤ s.re → s - s0 ≠ 0 := fun s hs => norm_pos_iff.1 (by linarith [ne s hs])
  have dI : DifferentiableOn ℂ (fun s : ℂ => (s - s0)⁻¹) {s | a ≤ s.re} :=
    DifferentiableOn.inv (by fun_prop) ne'
  refine ⟨(a - s0)⁻¹ * K₁ * K₂ * K₃, ?_, ?_, fun s h1 h2 => ?_⟩
  · exact (((dI.continuousOn.mono fun s hs => hs.1).mul hP.continuous.continuousOn).mul
      (hL.continuousOn.mono fun s hs => a0.trans_le hs.1)).mul
      (hUc.mono fun s hs => ⟨a0.le.trans hs.1, hs.2⟩)
  · exact (((dI.mono fun s hs => hs.1.le).mul hP.differentiableOn).mul
      (hL.mono fun s hs => a0.trans hs.1)).mul (hUd.mono fun s hs => ⟨a0.trans hs.1, hs.2⟩)
  · have b1 := hK₁ s (a0.le.trans h1) h2
    have b2 := hK₂ s h1
    have b3 := hK₃ s (a0.le.trans h1) h2
    have k1 : 0 ≤ K₁ := le_trans (by positivity) b1
    have k2 : 0 ≤ K₂ := le_trans (by positivity) b2
    have d0 : 0 < a - s0 := by linarith
    have b0 : ‖(s - s0)⁻¹‖ ≤ (a - s0)⁻¹ := by rw [norm_inv]; exact inv_anti₀ d0 (ne s h1)
    calc _ = ‖(s - s0)⁻¹‖ * (‖P s‖ * (1 + |s.im|) ^ 2) * ‖Lf s‖ * ‖U s‖ := by
          simp only [norm_mul]; ring
      _ ≤ _ := by gcongr

theorem mellin_eq_zero_of_frequently_le_norm (P Lf U : ℂ → ℂ) (c : ℝ → ℂ) (C ς s0 : ℝ) (hC : C + 1 < ς) (hς : 1 < ς) (h0 : 0 ≤ s0)
    (h1 : s0 < 1 / 2) (hP : Differentiable ℂ P) (hP0 : P s0 ≠ 0) (hR : Rapid P 0 ς)
    (hL : DifferentiableOn ℂ Lf {s | 0 < s.re}) (hL0 : ∀ s : ℂ, 0 < s.re → Lf s ≠ 0)
    (hLb : ∀ a > 0, ∃ K : ℝ, ∀ s : ℂ, a ≤ s.re → ‖Lf s‖ ≤ K)
    (hM : s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖Lf x‖)
    (hUc : ContinuousOn U {s | 0 ≤ s.re ∧ s.re ≤ ς}) (hUd : DifferentiableOn ℂ U {s | 0 < s.re ∧ s.re < ς})
    (hUb : ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → ‖U s‖ ≤ K)
    (hc : ∀ u > 0, c u = inverseMellinIntegral ς (fun s => (s - s0)⁻¹ * P s * Lf s * U s) u)
    (hK : ∃ K : ℝ, (∀ u > 0, ‖c u‖ ≤ K * u ^ ς) ∧ ∀ u ≥ 1, ‖c u‖ ≤ K * u ^ (C - ς)) : U s0 = 0 := by
  obtain ⟨K, hK1, hK2⟩ := hK
  have S := strip h0 hP hR hL hLb hUc hUd hUb
  have F : ∀ s : ℂ, s0 < s.re → s.re < ς → mellinTransform c s = (s - s0)⁻¹ * P s * Lf s * U s := by
    intro s h1 h2
    obtain ⟨K, S⟩ := S ((s0 + s.re) / 2) (by linarith)
    rw [mellinTransform_congr hc, S.mellinTransform_inverse_of_strip (by linarith) h2]
  have cc : ContinuousOn c (Ioi 0) := by
    obtain ⟨K, S⟩ := S ς (by linarith)
    exact (S.invM_cont le_rfl).congr hc
  have cF : ContinuousAt (mellinTransform c) (s0 : ℂ) := (mellin_integrableOn_and_differentiableAt cc (fun u hu _ => hK1 u hu) hK2
    (by rw [ofReal_re]; linarith) (by rw [ofReal_re]; linarith)).2.continuousAt
  have t0 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] s0) (𝓝 (s0 : ℂ)) :=
    continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ev := Ioo_mem_nhdsGT (show s0 < ς by linarith)
  have cU : Tendsto (fun x : ℝ => U x) (𝓝[>] s0) (𝓝 (U s0)) :=
    (hUc s0 ⟨h0, by rw [ofReal_re]; linarith⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨t0, by
      filter_upwards [ev] with x hx
      exact ⟨h0.trans hx.1.le, hx.2.le⟩⟩)
  have l2 := (hP.continuous.continuousAt.tendsto.comp t0).mul cU
  rcases h0.lt_or_eq with h0 | h0
  · have p : 0 < (s0 : ℂ).re := h0
    have hl := (((hL.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
        p)).continuousAt.tendsto).comp t0).inv₀ (hL0 _ p)
    have l1 := ((t0.sub_const (s0 : ℂ)).mul (cF.tendsto.comp t0)).mul hl
    have e := tendsto_nhds_unique_of_eventuallyEq l1 l2 (by
      filter_upwards [ev] with x hx
      simp only [Function.comp]
      rw [F x hx.1 hx.2]
      have := hL0 x (h0.trans hx.1)
      have : (x : ℂ) - s0 ≠ 0 := by exact_mod_cast (sub_pos.2 hx.1).ne'
      field_simp)
    rw [sub_self, zero_mul, zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hP0
  · subst h0
    set B := ‖mellinTransform c ((0 : ℝ) : ℂ)‖ + 1
    have hB : 0 < B := by positivity
    have eB : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖mellinTransform c x‖ ≤ B :=
      (cF.norm.tendsto.comp t0).eventually (ge_mem_nhds (lt_add_one _))
    have key : ∀ δ > (0 : ℝ), ‖P ((0 : ℝ) : ℂ) * U ((0 : ℝ) : ℂ)‖ ≤ δ * B := by
      intro δ hδ
      refine (isClosed_le continuous_norm continuous_const).mem_of_frequently_of_tendsto ?_ l2
      refine ((hM rfl δ hδ).and_eventually (eB.and ev)).mono fun x ⟨hx, hb, hx1, hx2⟩ => ?_
      have hLx := hL0 x (by simpa using hx1)
      have e : P x * U x = x * mellinTransform c x / Lf x := by
        rw [F x (by simpa using hx1) (by simpa using hx2)]
        have : (x : ℂ) ≠ 0 := by exact_mod_cast hx1.ne'
        simp only [Complex.ofReal_zero, sub_zero]; field_simp
      have hn : 0 < ‖Lf x‖ := norm_pos_iff.2 hLx
      show ‖P x * U x‖ ≤ δ * B
      rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx1.le, div_le_iff₀ hn]
      calc x * ‖mellinTransform c x‖ ≤ (δ * ‖Lf x‖) * B := mul_le_mul hx hb (norm_nonneg _) (by positivity)
        _ = _ := by ring
    by_contra hU
    have hpos : 0 < ‖P ((0 : ℝ) : ℂ) * U ((0 : ℝ) : ℂ)‖ := norm_pos_iff.2 (mul_ne_zero hP0 hU)
    have := key (‖P ((0 : ℝ) : ℂ) * U ((0 : ℝ) : ℂ)‖ / (2 * B)) (by positivity)
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hB.ne'] at this
    linarith

end UnitaryConverseTheorem.NonvanishingMellinArgument
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
def lowerRowsMinor {R : Type} [CommRing R] {m : ℕ} (a : Matrix (Fin m) (Fin m) R) (k : ℕ)
    (s : {i : Fin m // k ≤ i.1} → Fin m) : R := ((rowsFrom a k).submatrix id s).det
def rh {R : Type} [NormedCommRing R] {m : ℕ} (a : Matrix (Fin m) (Fin m) R) (k : ℕ) : ℝ := ‖lowerRowsMinor a k‖
def tau {R : Type} [NormedCommRing R] (n : ℕ) (a : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R) : ℝ :=
  ∏ k ∈ Finset.Ioo n (2 * n + 1), max (rh a k / rh a (k + 1)) (rh a (k + 1) / rh a k)
def AntidiagonalMatrix₃ (A : Type) [CommRing A] (m : ℕ) : Matrix (Fin m) (Fin m) A := of fun i j => if j = i.rev then 1 else 0
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
abbrev cj (K : Type) [Field K] [NumberField K] [IsCMField K] : K →+* K := (IsCMField.complexConj K).toRingEquiv.toRingHom
def RationalUnitaryGroup (K : Type) [Field K] [NumberField K] [IsCMField K] (n : ℕ) : Subgroup (GL (Fin (2 * n + 1)) K) where
  carrier := {g | g.val * AntidiagonalMatrix₃ K _ * (g.val.map (cj K))ᵀ = AntidiagonalMatrix₃ K _}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    have ha : a.val * AntidiagonalMatrix₃ K _ * (a.val.map (cj K))ᵀ = AntidiagonalMatrix₃ K _ := ha
    have hb : b.val * AntidiagonalMatrix₃ K _ * (b.val.map (cj K))ᵀ = AntidiagonalMatrix₃ K _ := hb
    show (a * b).val * AntidiagonalMatrix₃ K _ * ((a * b).val.map (cj K))ᵀ = AntidiagonalMatrix₃ K _
    rw [Units.val_mul, Matrix.map_mul, transpose_mul]
    calc _ = a.val * (b.val * AntidiagonalMatrix₃ K _ * (b.val.map (cj K))ᵀ) * (a.val.map (cj K))ᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb, ha]
  inv_mem' := fun {a} ha => by
    have ha : a.val * AntidiagonalMatrix₃ K _ * (a.val.map (cj K))ᵀ = AntidiagonalMatrix₃ K _ := ha
    show (a⁻¹).val * AntidiagonalMatrix₃ K _ * ((a⁻¹).val.map (cj K))ᵀ = AntidiagonalMatrix₃ K _
    conv_lhs => rw [← ha]
    calc _ = ((a⁻¹).val * a.val) * AntidiagonalMatrix₃ K _ * (((a⁻¹).val * a.val).map (cj K))ᵀ := by
          rw [Matrix.map_mul, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Units.inv_mul]; simp
def lo (n : ℕ) (i : Fin n) : Fin (2 * n + 1) := ⟨i, by omega⟩
def mid (n : ℕ) : Fin (2 * n + 1) := ⟨n, by omega⟩
def hi (n : ℕ) (i : Fin n) : Fin (2 * n + 1) := ⟨n + 1 + i, by omega⟩
abbrev mq (γ : RationalUnitaryGroup K n) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K := γ.1.val
def mv (v : Pl K) (γ : RationalUnitaryGroup K n) := (mq γ).map (toV v)
def IsLeviEmbedding (a : GL (Fin n) K) (γ : RationalUnitaryGroup K n) : Prop := (∀ i j, mq γ (lo n i) (lo n j) = a.val i j) ∧
  ∀ i j : Fin (2 * n + 1), (i.1 ≤ n ∨ j.1 ≤ n) → (n ≤ i.1 ∨ n ≤ j.1) → mq γ i j = if i = j then 1 else 0
def rationalSuperdiagSum (γ : RationalUnitaryGroup K n) : K := ∑ i : Fin n, mq γ (lo n i) ⟨i + 1, by omega⟩
def InP (γ : RationalUnitaryGroup K n) : Prop := ∀ i (j : Fin (2 * n + 1)), j.1 ≤ n → mq γ (hi n i) j = 0
def lowerLeftBlock₂ (γ : RationalUnitaryGroup K n) : Matrix (Fin n) (Fin n) K := (mq γ).submatrix (hi n) (lo n)
def fB (γ : RationalUnitaryGroup K n) (p : Fin n × Fin (2 * n + 1)) : K := ((lowerLeftBlock₂ γ)⁻¹ * (mq γ).submatrix (hi n) id) p.1 p.2
def fv (γ : RationalUnitaryGroup K n) (i : Fin n) : K := fB γ (i, mid n)
def pv (γ : RationalUnitaryGroup K n) (p : Σ k : Fin (2 * n + 1), {i : Fin (2 * n + 1) // k.1 ≤ i.1} → Fin (2 * n + 1)) : K :=
  if n ≤ p.1.1 then lowerRowsMinor (mq γ) p.1 p.2 else 0
def ht (γ : RationalUnitaryGroup K n) : ℝ := hf ∅ (pv γ) * max 1 (nA (pv γ))
def IsRepsN (Rp : Set (RationalUnitaryGroup K n)) : Prop := ∀ γ, ∃! r, r ∈ Rp ∧ ∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ γ = ν * r
structure SemilocalUnitaryGroup (S : Finset (Pl K)) (n : ℕ) where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  ρ : RationalUnitaryGroup K n →* G
  j : G →* GL (Fin (2 * n + 1)) (AdeleRingProduct K)
  j_cont : Continuous j
  j_ρ : ∀ γ a b, EqR S ((j (ρ γ)).val a b) (φK K (mq γ a b))
  mid : ∃ C, ∀ g w, rh ((j g).val.map (eC w)) n ≤ C * rh ((j g).val.map (eC w)) (n + 1)
  mm : GL (Fin n) K →* RationalUnitaryGroup K n
  isM : ∀ a, IsLeviEmbedding a (mm a)
  cjS : ∀ v ∈ S, ∃ v' ∈ S, ∀ x : K, ‖toV v x‖ = ‖toV v' (cj K x)‖
attribute [instance] SemilocalUnitaryGroup.grp SemilocalUnitaryGroup.top SemilocalUnitaryGroup.tg
variable (𝒢 : SemilocalUnitaryGroup S n)
def SemilocalUnitaryGroup.mC (g : 𝒢.G) (w : AutomorphicRepresentationsGL.CP K) := (𝒢.j g).val.map (eC w)
def SemilocalUnitaryGroup.mS (g : 𝒢.G) (v : Pl K) := (𝒢.j g).val.map (eV v)
def SemilocalUnitaryGroup.nG (g : 𝒢.G) : ℝ := 1 + ‖fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)‖ + ‖fun a b => (((𝒢.j g⁻¹).val a b).1 : ArchimedeanCompletionProduct K)‖
def SemilocalUnitaryGroup.IsBoundedAtPlaces (C : ℝ) (g : 𝒢.G) : Prop := ∀ v ∈ S, ∀ a b, ‖𝒢.mS g v a b‖ ≤ C ∧ ‖𝒢.mS g⁻¹ v a b‖ ≤ C
def SemilocalUnitaryGroup.mT (T : Kˣ) : 𝒢.G := 𝒢.ρ (𝒢.mm (GeneralLinearGroup.scalar (Fin n) T))
def SemilocalUnitaryGroup.br (g : 𝒢.G) : ℝ := ∏ w, (1 + rh (𝒢.mC g w) (n + 2) / rh (𝒢.mC g w) (n + 1))
structure SemilocalUnitaryGroup.W2 (χ : AddChar (AdeleRingProduct K) ℂ) (κ : ℝ) (w : 𝒢.G → ℂ) : Prop where
  cont : Continuous w
  eqv : ∀ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 → ∀ g, w (𝒢.ρ ν * g) = semilocalAddCharRational S χ (rationalSuperdiagSum ν) * w g
  inf : ∃ C, ∀ g, ‖w g‖ ≤ C * (∏ x, tau n (𝒢.mC g x)) ^ (-κ)
  fin : ∃ C, ∀ g, w g ≠ 0 → ∀ v ∈ S, ∀ k, n ≤ k → C⁻¹ ≤ rh (𝒢.mS g v) k ∧ rh (𝒢.mS g v) k ≤ C
def FiniteMinorNormProduct (S : Finset (Pl K)) (γ : RationalUnitaryGroup K n) : ℝ := ∏ᶠ v : SymplecticTransfer.Pf K S, rh (mv v.1 γ) (n + 1)
structure Fin1 (S : Finset (Pl K)) (lev : ℕ) (sg ς b1 : ℝ) (Kx : ℕ → RationalUnitaryGroup K n → ℝ → ℂ) : Prop where
  cont : ∀ N γ, ContinuousOn (Kx N γ) (Set.Ioi 0)
  bd : ∃ (Cv : SymplecticTransfer.Pf K S → ℝ) (C : ℝ), {v | Cv v ≠ 1}.Finite ∧ (∀ v, 1 ≤ Cv v) ∧ ∀ N, lev ∣ N → N ≠ 0 → ∀ γ, ∀ u > 0,
    Kx N γ u ≠ 0 → (∀ v : SymplecticTransfer.Pf K S, (∃ y : Fin (2 * n + 1) → Fv K v.1,
        ‖y - Pi.single (mid n) 1‖ ≤ ‖toV v.1 (N : K)‖ ∧ ∀ i : Fin (2 * n + 1), n ≤ i.1 →
          (mv v.1 γ *ᵥ y) i = if i = mid n then 1 else 0) ∧ rh (mv v.1 γ) n = rh (mv v.1 γ) (n + 1) ∧
        ∀ k, n < k → k ≤ 2 * n → ‖toV v.1 (N : K)‖ * rh (mv v.1 γ) (k + 1) ≤ Cv v * rh (mv v.1 γ) k) ∧
      ‖Kx N γ u‖ ≤ C * u ^ (sg * ς) * FiniteMinorNormProduct S γ ^ (-(ς + 1 + n / 2)) * (∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 γ)) ^ b1
structure Data (b0 b1 ς κ : ℝ) where
  χ : AddChar (AdeleRingProduct K) ℂ
  ps : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ
  triv : IsTrivialOnIntegralOutside S χ
  cond : ∃ e : ℕ, 1 ≤ e ∧ ∀ y : K, (∀ x : 𝓞 K, semilocalAddCharRational S χ (y * x) = 1) → (e : K) * y ∈ SIntegerRing₂ S
  wA : 𝒢.G → ℂ
  wB : 𝒢.G → ℂ
  hA : 𝒢.W2 χ κ wA
  hB : 𝒢.W2 χ κ wB
  lev : ℕ
  lev_ne : lev ≠ 0
  KA : ℕ → RationalUnitaryGroup K n → ℝ → ℂ
  KB : ℕ → RationalUnitaryGroup K n → ℝ → ℂ
  fA : Fin1 S lev 1 ς b1 KA
  fB : Fin1 S lev (-1) ς b1 KB
  kernel_unipotent_mul : ∀ N (ν : RationalUnitaryGroup K n), SymplecticTransfer.UniT ν.1 → ∀ γ u, semilocalAddCharRational S χ (rationalSuperdiagSum ν) * KA N (ν * γ) u = KA N γ u
  k : ℝ → ℂ
  W : GL (Fin n) K → ℂ
  V : ℕ → ℝ
  hV : ∀ N, lev ∣ N → N ≠ 0 → 0 < V N ∧ (V N)⁻¹ ≤ (N : ℝ) ^ (Module.finrank ℚ K * n)
  cell : ∀ N, lev ∣ N → N ≠ 0 → ∀ a, ∀ u > 0, KA N (𝒢.mm a) u =
    open Classical in if ∀ x : Fin n → 𝓞 K, semilocalAddCharRational S χ (N * ((SymplecticTransfer.eA n K ᵥ* a.val) ⬝ᵥ fun i => (x i : K))) = 1 then
      (V N : ℂ) * (dS S a ^ (1 + n / 2 : ℝ) : ℝ) * k (u * dS S a) * W a else 0
  ω : ℕ → ℂ
  hω : ∀ (T : ℕ) (t : Kˣ), t.val = T → ω T ≠ 0 ∧ ‖ω T‖ ≤ (T : ℝ) ^ (Module.finrank ℚ K * n * b0) ∧
    ∀ a, W (GeneralLinearGroup.scalar (Fin n) t * a) = ω T * W a
  trans : ∀ N, lev ∣ N → N ≠ 0 → ∀ γ, ∀ u > 0, KB N γ u ≠ 0 → (lowerLeftBlock₂ γ).det ≠ 0
  Rp : Set (RationalUnitaryGroup K n)
  hRp : IsRepsN Rp
  AB : ∀ N, lev ∣ N → N ≠ 0 → ∀ g, ∀ u > 0,
    ∑' γ : Rp, wA (𝒢.ρ γ * g) * KA N γ u = ∑' γ : Rp, wB (𝒢.ρ γ * g) * KB N γ u
  Rep : (Fin n → K) → Set (GL (Fin n) K)
  hRep : IsReps Rep
variable {𝒢} {b0 b1 ς κ : ℝ}
def Data.tm (𝒟 : Data 𝒢 b0 b1 ς κ) (g : 𝒢.G) (u : ℝ) (a : GL (Fin n) K) : ℂ :=
  𝒟.wA (𝒢.ρ (𝒢.mm a) * g) * (dS S a ^ (1 + n / 2 : ℝ) : ℝ) * 𝒟.k (u * dS S a) * 𝒟.W a
open Classical in
def Data.c (𝒟 : Data 𝒢 b0 b1 ς κ) (r : Fin n → K) (g : 𝒢.G) (u : ℝ) : ℂ :=
  if r = 0 then 0 else ∑' a : 𝒟.Rep r, 𝒟.tm g u a
variable (𝒢) in
abbrev SemilocalUnitaryGroup.Par (C : ℝ) := {p : 𝒢.G × ℝ // 𝒢.IsBoundedAtPlaces C p.1 ∧ 0 < p.2}
def SemilocalUnitaryGroup.sz {C : ℝ} (p : 𝒢.Par C) : ℝ := 𝒢.nG p.1.1 + p.1.2 + p.1.2⁻¹
variable (𝒢) in
def SemilocalUnitaryGroup.CellHeight (γ : RationalUnitaryGroup K n) (g : 𝒢.G) : ℝ := FiniteMinorNormProduct S γ * (∏ v ∈ S, rh (𝒢.mS (𝒢.ρ γ * g) v) (n + 1)) *
  ∏ w, rh (𝒢.mC (𝒢.ρ γ * g) w) (n + 1) ^ 2
def ForAllCMSemilocal (n d : ℕ) (Q : ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (S : Finset (Pl K)), SemilocalUnitaryGroup S n → Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (S : Finset (Pl K)) (𝒢 : SemilocalUnitaryGroup S n), Module.finrank ℚ K = d → Q K S 𝒢
def UnitarySeriesConvergenceBound : Prop := ∀ (n d n0 : ℕ) (b0 b1 : ℝ), 1 ≤ n → 0 ≤ b0 → 0 ≤ b1 → ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∃ κ0 M : ℝ, ∀ κ ≥ κ0,
  ForAllCMSemilocal n d fun _ _ _ _ S 𝒢 => S.card = n0 → ∀ 𝒟 : Data 𝒢 b0 b1 ς κ,
    (∀ C, Prop46 S n (SemilocalUnitaryGroup.sz (C := C)) (fun r p => 𝒟.c r p.1.1 p.1.2) M) ∧
    ∀ r, ∀ u > 0, LocallyUniformAbsConv fun (a : 𝒟.Rep r) g => 𝒟.tm g u a
def Lem56 : Prop := ∀ (n d : ℕ) (b0 b1 : ℝ), 1 ≤ n → 0 ≤ b0 → 0 ≤ b1 → ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ForAllCMSemilocal n d fun K _ _ _ _ 𝒢 => ∀ 𝒟 : Data 𝒢 b0 b1 ς κ, ∀ g, ∃ C : ℝ,
    (∀ u > 0, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ ς) ∧ ∀ u ≥ 1, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ (-2 : ℝ)
def W1 (𝒢 : SemilocalUnitaryGroup S n) (b1 : ℝ) (W : GL (Fin n) K → ℂ) : Prop := ∃ (Cv : SymplecticTransfer.Pf K S → ℝ) (C : ℝ),
  {v | Cv v ≠ 1}.Finite ∧ (∀ v, 1 ≤ Cv v) ∧ ∀ a, SymplecticTransfer.eA n K ᵥ* a.val = SymplecticTransfer.eA n K → W a ≠ 0 →
    (∀ (v : SymplecticTransfer.Pf K S) k, n < k → k ≤ 2 * n → rh (mv v.1 (𝒢.mm a)) (k + 1) ≤ Cv v * rh (mv v.1 (𝒢.mm a)) k) ∧
    ‖W a‖ ≤ C * (∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 (𝒢.mm a))) ^ b1
def CjS (S : Finset (Pl K)) : Prop := ∀ x : K, x ≠ 0 →
  ∏ᶠ v : SymplecticTransfer.Pf K S, ‖toV v.1 (cj K x)‖ = ∏ᶠ v : SymplecticTransfer.Pf K S, ‖toV v.1 x‖
def SeriesMajorantOnStrip : Prop := ∀ (n d : ℕ) (b1 ς : ℝ), 1 ≤ n → 0 ≤ b1 → 0 ≤ ς → ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ForAllCMSemilocal n d fun K _ _ _ S 𝒢 => ∀ χ w W Rep, CjS S → 𝒢.W2 χ κ w → W1 𝒢 b1 W → IsReps Rep → ∀ g₀, ∃ U ∈ nhds g₀,
    ∃ μ : Rep (SymplecticTransfer.eA n K) → ℝ, Summable μ ∧ ∀ g ∈ U, ∀ x ∈ Set.Icc 0 ς, ∀ a : Rep (SymplecticTransfer.eA n K),
      ‖w (𝒢.ρ (𝒢.mm a.1) * g)‖ * dS S a.1 ^ (x + 1 + n / 2) * ‖W a.1‖ ≤ μ a
def TCount : Prop := ∀ n d : ℕ, ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (K : Type) [Field K] [NumberField K] [IsCMField K],
  Module.finrank ℚ K = d → ∀ Rp : Set (RationalUnitaryGroup K n), IsRepsN Rp → Summable fun γ : Rp => ht γ.1 ^ (-C1)
def PointwiseSeriesTermBound : Prop := ∀ (n d : ℕ) (b1 C1 : ℝ), 1 ≤ n → 0 ≤ b1 → 0 ≤ C1 → ∃ C3 b3 : ℝ, 0 ≤ C3 ∧ 0 ≤ b3 ∧ ∀ ς ≥ C3,
  ∀ A ≥ (0 : ℝ), ∀ κ ≥ 2 * n * ς + C1 * n + A, ForAllCMSemilocal n d fun K _ _ _ S 𝒢 => ∀ χ w lev sg Kx, 𝒢.W2 χ κ w → Fin1 S lev sg ς b1 Kx →
    ∀ CS : ℝ, ∃ C : ℝ, ∀ N, lev ∣ N → N ≠ 0 → ∀ (γ : RationalUnitaryGroup K n) g, ∀ u > 0, 𝒢.IsBoundedAtPlaces CS g →
      ‖w (𝒢.ρ γ * g) * Kx N γ u‖ ≤ C * u ^ (sg * ς) * 𝒢.CellHeight γ g ^ (-(ς - C3)) * (N * 𝒢.nG g) ^ b3 * ht γ ^ (-C1) *
        𝒢.br (𝒢.ρ γ * g) ^ (-A)
def UniformCellHeightBound : Prop := ∀ n d : ℕ, 1 ≤ n → ForAllCMSemilocal n d fun K _ _ _ S 𝒢 => ∀ CS : ℝ, ∃ c : ℝ, 0 < c ∧
  ∀ (γ : RationalUnitaryGroup K n) (T : ℕ) (t : Kˣ) g, t.val = T → PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g →
    c * (𝒢.nG g * T) ^ (-(n * d : ℝ)) ≤ 𝒢.CellHeight γ (𝒢.mT t * g) ∧
    (¬ InP γ → c * (𝒢.nG g * T) ^ (-(n * d : ℝ)) * (T : ℝ) ^ d ≤ 𝒢.CellHeight γ (𝒢.mT t * g)) ∧
    ((lowerLeftBlock₂ γ).det ≠ 0 → c * 𝒢.nG g ^ (-(n * d : ℝ)) * (T : ℝ) ^ (n * d) * (hf ∅ (fB γ) *
      max 1 (nA fun i => fv γ i / T)) ≤ 𝒢.CellHeight γ (𝒢.mT t * g)) ∧
    ∀ a, c * (nA (SymplecticTransfer.eA n K ᵥ* a.val) / 𝒢.nG g) ≤ 𝒢.br (𝒢.ρ (𝒢.mm a) * g) ∧
      (∀ v ∈ S, ∀ i, c * ‖toV v (cj K ((SymplecticTransfer.eA n K ᵥ* a.val) i))‖ * rh (𝒢.mS (𝒢.ρ (𝒢.mm a) * g) v) (n + 1) ≤
        rh (𝒢.mS (𝒢.ρ (𝒢.mm a) * g) v) (n + 2)) ∧
      c * 𝒢.CellHeight (𝒢.mm a) g ≤ 𝒢.nG g ^ (n * d) ∧ (CjS S → FiniteMinorNormProduct S (𝒢.mm a) = (dS S a)⁻¹)
def UnipotentCellAlgebra : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (n : ℕ) (mm : GL (Fin n) K →* RationalUnitaryGroup K n),
  1 ≤ n → (∀ a, IsLeviEmbedding a (mm a)) →
  (∃ (uc : (Fin n → 𝓞 K) → RationalUnitaryGroup K n) (C : ℝ), ∀ c, SymplecticTransfer.UniT (uc c).1 ∧
    (∀ a b, IsIntegral ℤ (mq (uc c) a b) ∧ IsIntegral ℤ (mq (uc c)⁻¹ a b)) ∧
    (∀ a b, nA (mq (uc c) a) ≤ C * (1 + nA fun i => (c i : K)) ^ 2 ∧ nA (mq (uc c)⁻¹ b) ≤ C * (1 + nA fun i => (c i : K)) ^ 2) ∧
    (∀ a, SymplecticTransfer.UniT (mm a * uc c * (mm a)⁻¹).1 ∧
      rationalSuperdiagSum (mm a * uc c * (mm a)⁻¹) = (SymplecticTransfer.eA n K ᵥ* a.val) ⬝ᵥ fun i => 2 * (c i : K)) ∧
    ∀ γ : RationalUnitaryGroup K n, (InP (γ * uc c) ↔ InP γ) ∧ lowerLeftBlock₂ (γ * uc c) = lowerLeftBlock₂ γ ∧
      ((lowerLeftBlock₂ γ).det ≠ 0 → ∀ i, fv (γ * uc c) i = fv γ i + 2 * (c i : K))) ∧
  (∀ γ : RationalUnitaryGroup K n, InP γ → mq γ (mid n) (mid n) * cj K (mq γ (mid n) (mid n)) = 1 ∧ (∀ j, mq γ (mid n) (lo n j) = 0) ∧
    (mq γ (mid n) (mid n) = 1 → ∃ (ν : RationalUnitaryGroup K n) (a : _), SymplecticTransfer.UniT ν.1 ∧ γ = ν * mm a)) ∧
  (∀ a, InP (mm a)) ∧ (∀ (ν γ : RationalUnitaryGroup K n), SymplecticTransfer.UniT ν.1 → (InP (ν * γ) ↔ InP γ)) ∧
  ∀ a a', (∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ mm a = ν * mm a') ↔ ∃ ν, SymplecticTransfer.UniT ν ∧ a = ν * a'
def ConvergenceBoundFromCells : Prop := TStep → TCells → CommonDenominatorHeightBound → TCount → PointwiseSeriesTermBound → UniformCellHeightBound → UnipotentCellAlgebra → UnitarySeriesConvergenceBound ∧ Lem56
def SeriesMajorantFromCells : Prop := TCount → PointwiseSeriesTermBound → UniformCellHeightBound → UnipotentCellAlgebra → SeriesMajorantOnStrip
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
structure KernelIdentityFamily (P : LocalFunctionSpaces S n) (𝒢 : SemilocalUnitaryGroup S n) (b0 b1 ς κ : ℝ) (k : ℝ → ℂ) where
  χ : AddChar (AdeleRingProduct K) ℂ
  w : 𝒢.G → ℂ
  g₀ : 𝒢.G
  w_ne : w g₀ ≠ 0
  mA : GLAdeles K n →* 𝒢.G
  continuousLeviMap : Continuous mA
  leviMapRational : ∀ a, mA (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ a) = 𝒢.ρ (𝒢.mm a)
  leviMapNormLe : ∃ C, ∀ a, 𝒢.nG (mA a * g₀) ≤ C * hI a
  compact_semilocal_bound : ∀ Ω : Set (GLFiniteAdeles K n), IsCompact Ω → ∃ C, ∀ a : GLAdeles K n, a.2 ∈ Ω → 𝒢.IsBoundedAtPlaces C (mA a * g₀)
  whittakerDataTranslate : SemilocalWhittakerData P χ fun a => w (mA a * g₀)
  Rep : (Fin n → K) → Set (GL (Fin n) K)
  hRep : IsReps Rep
  𝔛 : Set (GLFiniteAdeles K n → ℂ)
  span : Submodule.span ℂ 𝔛 = Pif P
  dat : ∀ ξ ∈ 𝔛, ∃ (𝒟 : Data 𝒢 b0 b1 ς κ) (A : ℝ), 0 < A ∧ 𝒟.χ = χ ∧ 𝒟.wA = w ∧ (𝒟.k = fun x => k (A * x)) ∧
    (𝒟.W = fun a => ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ a).2) ∧ 𝒟.Rep = Rep ∧ W1 𝒢 b1 𝒟.W
def MainTheoremFromIdentity : Prop := ∀ (n d n0 : ℕ) (b0 b1 : ℝ), 1 ≤ n → 0 ≤ b0 → 0 ≤ b1 → ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ForAllCMSemilocal n d fun _ _ _ _ S 𝒢 => S.card = n0 → ∀ (P : LocalFunctionSpaces S n) k, LocFam P → (∃ u, 0 < u ∧ k u ≠ 0) →
    KernelIdentityFamily P 𝒢 b0 b1 ς κ k → Concl P
def NonvanishingFromIdentity : Prop := ∀ (n d : ℕ) (b0 b1 : ℝ), 1 ≤ n → 0 ≤ b0 → 0 ≤ b1 → ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ForAllCMSemilocal n d fun _ _ _ _ S 𝒢 => CjS S → ∀ (P : LocalFunctionSpaces S n) (Q L : ℂ → ℂ) (s0 : ℝ), LocFam P → 0 ≤ s0 → s0 < 1 / 2 →
    Differentiable ℂ Q → Q s0 ≠ 0 → CellEstimates.ExpPolynomialsAndLatticeHeights.Rapid Q 0 ς →
    DifferentiableOn ℂ L {s | 0 < s.re} → (∀ s : ℂ, 0 < s.re → L s ≠ 0) →
    (∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C) →
    (s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖) →
    IsEmpty (KernelIdentityFamily P 𝒢 b0 b1 ς κ (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => (s - s0)⁻¹ * Q s * L s))
def TPk : Prop := UnitarySeriesConvergenceBound → SemilocalConverseTheorem → MainTheoremFromIdentity
def TNv : Prop := Lem56 → SeriesMajorantOnStrip → WhittakerCoefficientFormula → NonvanishingFromIdentity
end UnitaryConverseTheorem
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
namespace GLAdeles
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}

theorem cj_involutive_apply (x : K) : cj K (cj K x) = x := IsCMField.complexConj_apply_apply K x

def bl (n : ℕ) (i : Fin (2 * n + 1)) : ℕ := if i.1 < n then 0 else if i.1 = n then 1 else 2

theorem blockIndex_mono₃ {i j : Fin (2 * n + 1)} (h : j ≤ i) : bl n j ≤ bl n i := by
  rw [Fin.le_def] at h; unfold bl; split_ifs <;> omega

theorem lo_inj : Function.Injective (lo n) := fun a b h => Fin.ext (by simpa [lo] using congrArg Fin.val h)
theorem hi_inj : Function.Injective (hi n) := fun a b h => Fin.ext (by have := congrArg Fin.val h; simp [hi] at this; omega)

theorem cases3 {P : Fin (2 * n + 1) → Prop} (h1 : ∀ i, P (lo n i)) (h2 : P (mid n)) (h3 : ∀ i, P (hi n i))
    (k : Fin (2 * n + 1)) : P k := by
  rcases lt_trichotomy k.1 n with h | h | h
  · have : k = lo n ⟨k.1, h⟩ := Fin.ext rfl
    rw [this]; exact h1 _
  · have : k = mid n := Fin.ext h
    rw [this]; exact h2
  · have : k = hi n ⟨k.1 - n - 1, by omega⟩ := Fin.ext (by simp [hi]; omega)
    rw [this]; exact h3 _

@[simp] theorem blockIndex_lo (i : Fin n) : bl n (lo n i) = 0 := by simp [bl, lo]
@[simp] theorem bl_mid_eq_one : bl n (mid n) = 1 := by simp [bl, mid]
@[simp] theorem blockIndex_hi (i : Fin n) : bl n (hi n i) = 2 := by
  show (if n + 1 + i.1 < n then 0 else if n + 1 + i.1 = n then 1 else 2) = 2
  rw [if_neg (by omega), if_neg (by omega)]
theorem lo_rev (i : Fin n) : (lo n i).rev = hi n i.rev := Fin.ext (by simp [lo, hi, Fin.val_rev]; omega)
theorem hi_rev (i : Fin n) : (hi n i).rev = lo n i.rev := Fin.ext (by simp [lo, hi, Fin.val_rev]; omega)
theorem mid_rev : (mid n).rev = mid n := Fin.ext (by simp [mid, Fin.val_rev]; omega)
@[simp] theorem lo_ne_mid (i : Fin n) : lo n i ≠ mid n := fun h => by have := congrArg Fin.val h; simp [lo, mid] at this; omega
@[simp] theorem mid_ne_lo (i : Fin n) : mid n ≠ lo n i := fun h => lo_ne_mid i h.symm
@[simp] theorem hi_ne_mid (i : Fin n) : hi n i ≠ mid n := fun h => by have := congrArg Fin.val h; simp [hi, mid] at this; omega
@[simp] theorem mid_ne_hi (i : Fin n) : mid n ≠ hi n i := fun h => hi_ne_mid i h.symm
@[simp] theorem lo_ne_hi (i j : Fin n) : lo n i ≠ hi n j := fun h => by have := congrArg Fin.val h; simp [lo, hi] at this; omega
@[simp] theorem hi_ne_lo (i j : Fin n) : hi n i ≠ lo n j := fun h => lo_ne_hi j i h.symm
@[simp] theorem lo_eq_lo (i j : Fin n) : lo n i = lo n j ↔ i = j := lo_inj.eq_iff
@[simp] theorem hi_eq_hi (i j : Fin n) : hi n i = hi n j ↔ i = j := hi_inj.eq_iff

theorem sum_lo (f : Fin (2 * n + 1) → K) (hf : ∀ k : Fin (2 * n + 1), n ≤ k.1 → f k = 0) :
    ∑ k, f k = ∑ i : Fin n, f (lo n i) := by
  rw [show ∑ i : Fin n, f (lo n i) = ∑ k ∈ Finset.univ.map ⟨lo n, lo_inj⟩, f k by rw [Finset.sum_map]; rfl]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k ?_).symm
  by_contra h
  exact hk (Finset.mem_map.2 ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

theorem sum_hi (f : Fin (2 * n + 1) → K) (hf : ∀ k : Fin (2 * n + 1), k.1 ≤ n → f k = 0) :
    ∑ k, f k = ∑ i : Fin n, f (hi n i) := by
  rw [show ∑ i : Fin n, f (hi n i) = ∑ k ∈ Finset.univ.map ⟨hi n, hi_inj⟩, f k by rw [Finset.sum_map]; rfl]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hf k ?_).symm
  by_contra h
  exact hk (Finset.mem_map.2 ⟨⟨k.1 - n - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [hi]; omega)⟩)

abbrev OddAntidiagonalMatrix (K : Type) [Field K] (n : ℕ) := AntidiagonalMatrix₃ K (2 * n + 1)
def hc (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K :=
  (A.map (cj K))ᵀ
@[simp] theorem hc_apply (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) (a b) : hc A a b = cj K (A b a) := rfl

theorem rev_iff {m : ℕ} (k l : Fin m) : l = k.rev ↔ k = l.rev :=
  ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩

theorem mul_J (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) (a l) : (A * OddAntidiagonalMatrix K n) a l = A a l.rev := by
  rw [mul_apply]; simp only [AntidiagonalMatrix₃, of_apply, mul_ite, mul_one, mul_zero]
  simp_rw [rev_iff _ l]; simp

theorem mul_J_mul (A B : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) (a b) :
    (A * OddAntidiagonalMatrix K n * B) a b = ∑ k, A a k * B k.rev b := by
  rw [mul_apply]; simp_rw [mul_J]
  rw [← Equiv.sum_comp Fin.revPerm]; simp [Fin.revPerm_apply]

theorem J_mul_J : OddAntidiagonalMatrix K n * OddAntidiagonalMatrix K n = 1 := by
  ext a b; rw [mul_J]; simp only [AntidiagonalMatrix₃, of_apply, one_apply, eq_comm, Fin.rev_inj]

theorem J_apply (a b : Fin (2 * n + 1)) : OddAntidiagonalMatrix K n a b = if b = a.rev then 1 else 0 := rfl
end GLAdeles
end UnitaryConverseTheorem
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
namespace GLAdeles
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}

theorem cases3' (k : Fin (2 * n + 1)) : (∃ i, k = lo n i) ∨ k = mid n ∨ ∃ i, k = hi n i :=
  cases3 (P := fun k => (∃ i, k = lo n i) ∨ k = mid n ∨ ∃ i, k = hi n i) (fun i => Or.inl ⟨i, rfl⟩)
    (Or.inr (Or.inl rfl)) (fun i => Or.inr (Or.inr ⟨i, rfl⟩)) k
theorem lo_le_lo {i j : Fin n} : lo n j ≤ lo n i ↔ j ≤ i := by rw [Fin.le_def, Fin.le_def]; rfl
theorem hi_le_hi {i j : Fin n} : hi n j ≤ hi n i ↔ j ≤ i := by
  rw [Fin.le_def, Fin.le_def]; show n + 1 + j.1 ≤ n + 1 + i.1 ↔ _; omega
theorem not_mid_le_lo (i : Fin n) : ¬ mid n ≤ lo n i := by simp [Fin.le_def, lo, mid]
theorem not_hi_le_lo (i j : Fin n) : ¬ hi n j ≤ lo n i := by simp [Fin.le_def, lo, hi]; omega
theorem not_hi_le_mid (j : Fin n) : ¬ hi n j ≤ mid n := by simp [Fin.le_def, mid, hi]; omega

theorem rationalMatrix_mul₂ (γ h : RationalUnitaryGroup K n) : mq (γ * h) = mq γ * mq h := rfl

theorem leviEmbedding_apply_eq_zero_of_block_ne {a : GL (Fin n) K} {γ : RationalUnitaryGroup K n} (h : IsLeviEmbedding a γ) {i k : Fin (2 * n + 1)} (hb : bl n i ≠ bl n k) :
    mq γ i k = 0 := by
  have h1 : i.1 ≤ n ∨ k.1 ≤ n := by unfold bl at hb; split_ifs at hb <;> omega
  have h2 : n ≤ i.1 ∨ n ≤ k.1 := by unfold bl at hb; split_ifs at hb <;> omega
  rw [h.2 i k h1 h2, if_neg]; rintro rfl; exact hb rfl
theorem leviEmbedding_apply_mid_column {a : GL (Fin n) K} {γ : RationalUnitaryGroup K n} (h : IsLeviEmbedding a γ) (i : Fin (2 * n + 1)) :
    mq γ i (mid n) = if i = mid n then 1 else 0 := h.2 i (mid n) (Or.inr (le_refl n)) (Or.inr (le_refl n))

theorem parabolic_apply_eq_zero {γ : RationalUnitaryGroup K n} (h : InP γ) (k j : Fin (2 * n + 1)) (hk : n < k.1) (hj : j.1 ≤ n) : mq γ k j = 0 := by
  have := h ⟨k.1 - n - 1, by omega⟩ j hj
  rwa [show hi n ⟨k.1 - n - 1, by omega⟩ = k from Fin.ext (by simp [hi]; omega)] at this

theorem inParabolic_mul_of_block_zero {γ h : RationalUnitaryGroup K n} (hγ : InP γ) (hh : ∀ k j : Fin (2 * n + 1), n < k.1 → j.1 ≤ n → mq h k j = 0) :
    InP (γ * h) := by
  intro i j hj; rw [rationalMatrix_mul₂, mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k.1 ≤ n
  · rw [hγ i k hk, zero_mul]
  · rw [hh k j (by omega) hj, mul_zero]
theorem inParabolic_mul₂ {γ h : RationalUnitaryGroup K n} (hγ : InP γ) (hh : InP h) : InP (γ * h) := inParabolic_mul_of_block_zero hγ (parabolic_apply_eq_zero hh)

theorem inParabolic_mul_unitriangular_iff (γ h : RationalUnitaryGroup K n) (hu : SymplecticTransfer.UniT h.1) : InP (γ * h) ↔ InP γ := by
  have key : ∀ (γ h : RationalUnitaryGroup K n), SymplecticTransfer.UniT h.1 → InP γ → InP (γ * h) := fun γ h hu hγ => inParabolic_mul_of_block_zero hγ fun k j hk hj => by
    rw [show mq h k j = (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) k j from hu k j (by rw [Fin.le_def]; omega),
      one_apply_ne (by intro e; rw [e] at hk; omega)]
  refine ⟨fun H => ?_, key γ h hu⟩
  have := key _ h⁻¹ (SymplecticTransfer.UniT.inv hu) H
  rwa [mul_inv_cancel_right] at this

theorem inParabolic_unitriangular_mul_iff (ν γ : RationalUnitaryGroup K n) (hu : SymplecticTransfer.UniT ν.1) : InP (ν * γ) ↔ InP γ := by
  have key : ∀ (ν γ : RationalUnitaryGroup K n), SymplecticTransfer.UniT ν.1 → InP γ → InP (ν * γ) := fun ν γ hu hγ i j hj => by
    rw [rationalMatrix_mul₂, mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : n < k.1
    · rw [parabolic_apply_eq_zero hγ k j hk hj, mul_zero]
    · rw [show mq ν (hi n i) k = (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) (hi n i) k from
        hu _ k (by rw [Fin.le_def]; simp [hi]; omega), one_apply_ne (by intro e; rw [← e] at hk; simp [hi] at hk; omega), zero_mul]
  refine ⟨fun H => ?_, key ν γ hu⟩
  have := key ν⁻¹ _ (SymplecticTransfer.UniT.inv hu) H
  rwa [inv_mul_cancel_left] at this

theorem inParabolic_of_isLeviEmbedding {a : GL (Fin n) K} {γ : RationalUnitaryGroup K n} (h : IsLeviEmbedding a γ) : InP γ := fun i j hj =>
  leviEmbedding_apply_eq_zero_of_block_ne h (by rw [blockIndex_hi]; unfold bl; split_ifs <;> omega)

theorem mul_antidiagonal_mul_conjTranspose_via_hermitian (γ : RationalUnitaryGroup K n) : mq γ * OddAntidiagonalMatrix K n * hc (mq γ) = OddAntidiagonalMatrix K n := γ.2

theorem hermitian_conjTranspose_mul_antidiagonal_mul (γ : RationalUnitaryGroup K n) : hc (mq γ) * OddAntidiagonalMatrix K n * mq γ = OddAntidiagonalMatrix K n := by
  set G := mq γ
  set G' := (γ.1⁻¹).val
  have h1 : G' * G = 1 := γ.1.inv_mul
  have h2 : OddAntidiagonalMatrix K n * hc G = G' * OddAntidiagonalMatrix K n := by
    calc OddAntidiagonalMatrix K n * hc G = G' * G * OddAntidiagonalMatrix K n * hc G := by rw [h1, Matrix.one_mul]
      _ = G' * (G * OddAntidiagonalMatrix K n * hc G) := by simp only [Matrix.mul_assoc]
      _ = G' * OddAntidiagonalMatrix K n := by rw [mul_antidiagonal_mul_conjTranspose_via_hermitian]
  calc hc G * OddAntidiagonalMatrix K n * G = (OddAntidiagonalMatrix K n * OddAntidiagonalMatrix K n) * (hc G * OddAntidiagonalMatrix K n * G) := by rw [J_mul_J, Matrix.one_mul]
    _ = OddAntidiagonalMatrix K n * (OddAntidiagonalMatrix K n * hc G) * OddAntidiagonalMatrix K n * G := by simp only [Matrix.mul_assoc]
    _ = OddAntidiagonalMatrix K n * (G' * OddAntidiagonalMatrix K n) * OddAntidiagonalMatrix K n * G := by rw [h2]
    _ = OddAntidiagonalMatrix K n * G' * (OddAntidiagonalMatrix K n * OddAntidiagonalMatrix K n) * G := by simp only [Matrix.mul_assoc]
    _ = OddAntidiagonalMatrix K n := by rw [J_mul_J, Matrix.mul_one, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem col_mid {γ : RationalUnitaryGroup K n} (hγ : InP γ) (c : Fin (2 * n + 1)) (hc' : c.1 ≤ n) :
    cj K (mq γ (mid n) c) * mq γ (mid n) c = OddAntidiagonalMatrix K n c c := by
  have := congrFun (congrFun (hermitian_conjTranspose_mul_antidiagonal_mul γ) c) c
  rw [mul_J_mul, Finset.sum_eq_single (mid n)] at this
  · simpa only [hc_apply, mid_rev] using this
  · intro k _ hk
    rcases cases3' k with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
    · rw [lo_rev, hγ i.rev c hc', mul_zero]
    · exact absurd rfl hk
    · rw [hc_apply, hγ i c hc', map_zero, zero_mul]
  · simp

theorem mid_lo {γ : RationalUnitaryGroup K n} (hγ : InP γ) (i : Fin n) : mq γ (mid n) (lo n i) = 0 := by
  have := col_mid hγ (lo n i) (by simp [lo])
  rw [J_apply, if_neg (by rw [lo_rev]; exact lo_ne_hi _ _)] at this
  rcases mul_eq_zero.1 this with h | h
  · exact (map_eq_zero (cj K)).1 h
  · exact h

theorem mid_mid {γ : RationalUnitaryGroup K n} (hγ : InP γ) : mq γ (mid n) (mid n) * cj K (mq γ (mid n) (mid n)) = 1 := by
  rw [mul_comm, col_mid hγ (mid n) (le_refl n), J_apply, if_pos mid_rev.symm]
end GLAdeles
end UnitaryConverseTheorem
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
namespace GLAdeles
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}

def qm (γ : RationalUnitaryGroup K n) : Matrix (Fin n) (Fin n) K := of fun k j => cj K (mq γ (hi n j.rev) (hi n k.rev))

theorem aq (γ : RationalUnitaryGroup K n) (hγ : InP γ) : (mq γ).submatrix (lo n) (lo n) * qm γ = 1 := by
  ext i j
  have := congrFun (congrFun (mul_antidiagonal_mul_conjTranspose_via_hermitian γ) (lo n i)) (hi n j.rev)
  rw [mul_J_mul, sum_lo] at this
  · rw [mul_apply]; simp only [submatrix_apply, qm, of_apply]
    convert this using 1
    · refine Finset.sum_congr rfl fun k _ => ?_; rw [lo_rev, hc_apply]
    · rw [J_apply, lo_rev, one_apply]; simp only [hi_eq_hi, Fin.rev_inj, eq_comm]
  · intro k hk
    rw [hc_apply, parabolic_apply_eq_zero hγ (hi n j.rev) k.rev (by simp [hi]; omega) (by rw [Fin.val_rev]; omega), map_zero, mul_zero]

def uA (γ : RationalUnitaryGroup K n) (hγ : InP γ) : GL (Fin n) K := ⟨_, qm γ, aq γ hγ, mul_eq_one_comm.1 (aq γ hγ)⟩

theorem unitriangular_of_inParabolic (γ : RationalUnitaryGroup K n) (hγ : InP γ) (h1 : mq γ (mid n) (mid n) = 1)
    (hA : ∀ i j : Fin n, j ≤ i → mq γ (lo n i) (lo n j) = (1 : Matrix (Fin n) (Fin n) K) i j) : SymplecticTransfer.UniT γ.1 := by
  have hu : SymplecticTransfer.UniT (uA γ hγ) := fun i j hij => hA i j hij
  have hq := SymplecticTransfer.UniT.inv hu
  intro r s hsr
  rcases cases3' r with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ <;> rcases cases3' s with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
  · show mq γ _ _ = _; rw [hA i j (lo_le_lo.1 hsr)]; simp only [one_apply, lo_eq_lo]
  · exact absurd hsr (not_mid_le_lo i)
  · exact absurd hsr (not_hi_le_lo i j)
  · show mq γ _ _ = _; rw [mid_lo hγ j, one_apply_ne (mid_ne_lo j)]
  · show mq γ _ _ = _; rw [h1, one_apply_eq]
  · exact absurd hsr (not_hi_le_mid j)
  · show mq γ _ _ = _; rw [hγ i (lo n j) (by simp [lo]), one_apply_ne (hi_ne_lo i j)]
  · show mq γ _ _ = _; rw [hγ i (mid n) (le_refl n), one_apply_ne (hi_ne_mid i)]
  · have e := hq j.rev i.rev (Fin.rev_le_rev.2 (hi_le_hi.1 hsr))
    change qm γ j.rev i.rev = _ at e
    simp only [qm, of_apply, Fin.rev_rev] at e
    show mq γ _ _ = _
    rw [← cj_involutive_apply (mq γ (hi n i) (hi n j)), e, one_apply, one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (by simpa [Fin.rev_inj, eq_comm] using hij), if_neg (by simpa using hij), map_zero]

variable {mm : GL (Fin n) K →* RationalUnitaryGroup K n}

theorem mq_mul_mm_lo_lo (hmm : ∀ a, IsLeviEmbedding a (mm a)) (γ : RationalUnitaryGroup K n) (b : GL (Fin n) K) (i j : Fin n) :
    mq (γ * mm b) (lo n i) (lo n j) = ((mq γ).submatrix (lo n) (lo n) * b.val) i j := by
  rw [rationalMatrix_mul₂, mul_apply, sum_lo, mul_apply]
  · simp only [submatrix_apply, (hmm b).1]
  · intro k hk; rw [leviEmbedding_apply_eq_zero_of_block_ne (hmm b) (by rw [blockIndex_lo]; unfold bl; split_ifs <;> omega), mul_zero]

theorem mq_mul_mm_mid_mid (hmm : ∀ a, IsLeviEmbedding a (mm a)) (γ : RationalUnitaryGroup K n) (b : GL (Fin n) K) :
    mq (γ * mm b) (mid n) (mid n) = mq γ (mid n) (mid n) := by
  rw [rationalMatrix_mul₂, mul_apply]; simp [leviEmbedding_apply_mid_column (hmm b)]

theorem exists_eq_unitriangular_mul_levi (hmm : ∀ a, IsLeviEmbedding a (mm a)) (γ : RationalUnitaryGroup K n) (hγ : InP γ) (h1 : mq γ (mid n) (mid n) = 1) :
    ∃ (ν : RationalUnitaryGroup K n) (a : GL (Fin n) K), SymplecticTransfer.UniT ν.1 ∧ γ = ν * mm a := by
  refine ⟨γ * mm (uA γ hγ)⁻¹, uA γ hγ, unitriangular_of_inParabolic _ (inParabolic_mul₂ hγ (inParabolic_of_isLeviEmbedding (hmm _))) ?_ ?_, ?_⟩
  · rw [mq_mul_mm_mid_mid hmm, h1]
  · intro i j _; rw [mq_mul_mm_lo_lo hmm]; exact congrFun (congrFun (uA γ hγ).mul_inv i) j
  · rw [map_inv, inv_mul_cancel_right]

theorem mm_unipotent_coset_iff (hmm : ∀ a, IsLeviEmbedding a (mm a)) (a a' : GL (Fin n) K) :
    (∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ mm a = ν * mm a') ↔ ∃ ν, SymplecticTransfer.UniT ν ∧ a = ν * a' := by
  constructor
  · rintro ⟨ν, hν, e⟩
    refine ⟨a * a'⁻¹, fun i j hij => ?_, (inv_mul_cancel_right a a').symm⟩
    have e' : ν = mm (a * a'⁻¹) := by rw [map_mul, map_inv, e, mul_inv_cancel_right]
    have := hν (lo n i) (lo n j) (lo_le_lo.2 hij)
    rw [e', show (mm (a * a'⁻¹)).1.val (lo n i) (lo n j) = (a * a'⁻¹).val i j from (hmm _).1 i j] at this
    rw [this]; simp only [one_apply, lo_eq_lo]
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨mm ν, unitriangular_of_inParabolic _ (inParabolic_of_isLeviEmbedding (hmm ν)) ?_ fun i j hij => ?_, map_mul _ _ _⟩
    · rw [leviEmbedding_apply_mid_column (hmm ν), if_pos rfl]
    · rw [(hmm ν).1]; exact hν i j hij
end GLAdeles
end UnitaryConverseTheorem
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
namespace GLAdeles
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}

def ext (x : Fin n → K) (i : Fin (2 * n + 1)) : K := if h : i.1 < n then x ⟨i.1, h⟩ else 0
def ev (n : ℕ) (K : Type) [Field K] (i : Fin (2 * n + 1)) : K := if i = mid n then 1 else 0
def wv (x : Fin n → K) (j : Fin (2 * n + 1)) : K := -cj K (ext x j.rev)
def UnipotentLinearPart (x : Fin n → K) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K :=
  vecMulVec (ext x) (ev n K) + vecMulVec (ev n K) (wv x)
def UnipotentQuadraticPart (x : Fin n → K) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K := vecMulVec (ext x) (wv x)
def UnipotentExpMatrix (x : Fin n → K) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K := 1 + UnipotentLinearPart x + (2 : K)⁻¹ • UnipotentQuadraticPart x

theorem ext_zero {x : Fin n → K} {i : Fin (2 * n + 1)} (h : n ≤ i.1) : ext x i = 0 := dif_neg (by omega)
theorem ext_lo (x : Fin n → K) (i : Fin n) : ext x (lo n i) = x i := dif_pos i.2
theorem wv_eq_zero_of_le {x : Fin n → K} {j : Fin (2 * n + 1)} (h : j.1 ≤ n) : wv x j = 0 := by
  rw [wv, ext_zero (by rw [Fin.val_rev]; omega), map_zero, neg_zero]
theorem ev_zero {i : Fin (2 * n + 1)} (h : i ≠ mid n) : ev n K i = 0 := if_neg h
theorem ne_mid {i : Fin (2 * n + 1)} (h : i.1 < n) : i ≠ mid n := fun e => by rw [e] at h; exact lt_irrefl n h
theorem ext_neg (x : Fin n → K) : ext (-x) = -ext x := by
  funext i; simp only [ext, Pi.neg_apply]; split_ifs <;> simp
theorem wv_neg_eq_neg (x : Fin n → K) : wv (-x) = -wv x := by ext j; simp [wv, ext_neg]

theorem Um_entry_eq (x : Fin n → K) (i j) : UnipotentExpMatrix x i j = (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) i j +
    ext x i * ev n K j + ev n K i * wv x j + (2 : K)⁻¹ * (ext x i * wv x j) := by
  simp [UnipotentExpMatrix, UnipotentLinearPart, UnipotentQuadraticPart, vecMulVec_apply]; ring

theorem d1 (x : Fin n → K) : ev n K ⬝ᵥ ext x = 0 := by
  rw [dotProduct, Finset.sum_eq_single (mid n)]
  · rw [ext_zero (le_refl n), mul_zero]
  · intro b _ hb; rw [ev_zero hb, zero_mul]
  · simp
theorem d2 (y : Fin n → K) : wv y ⬝ᵥ ev n K = 0 := by
  rw [dotProduct]; refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i = mid n
  · subst h; rw [wv_eq_zero_of_le (le_refl n), zero_mul]
  · rw [ev_zero h, mul_zero]
theorem d3 (x y : Fin n → K) : wv y ⬝ᵥ ext x = 0 := by
  rw [dotProduct]; refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i.1 < n
  · rw [wv, ext_zero (by rw [Fin.val_rev]; omega), map_zero, neg_zero, zero_mul]
  · rw [ext_zero (by omega), mul_zero]
theorem d4 : ev n K ⬝ᵥ ev n K = 1 := by
  rw [dotProduct, Finset.sum_eq_single (mid n)]
  · simp [ev]
  · intro b _ hb; rw [ev_zero hb, zero_mul]
  · simp

theorem NN (x : Fin n → K) : UnipotentLinearPart x * UnipotentLinearPart x = UnipotentQuadraticPart x := by
  simp only [UnipotentLinearPart, UnipotentQuadraticPart, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec, d1, d2, d3, d4, zero_smul, one_smul]
  ext i j; simp [vecMulVec_apply]
theorem linearPart_mul_quadraticPart_eq_zero (x : Fin n → K) : UnipotentLinearPart x * UnipotentQuadraticPart x = 0 := by
  simp only [UnipotentLinearPart, UnipotentQuadraticPart, Matrix.add_mul, vecMulVec_mul_vecMulVec, d1, d3, zero_smul]
  ext i j; simp [vecMulVec_apply]
theorem quadraticPart_mul_linearPart_eq_zero (x : Fin n → K) : UnipotentQuadraticPart x * UnipotentLinearPart x = 0 := by
  simp only [UnipotentLinearPart, UnipotentQuadraticPart, Matrix.mul_add, vecMulVec_mul_vecMulVec, d2, d3, zero_smul]
  ext i j; simp [vecMulVec_apply]
theorem MM (x : Fin n → K) : UnipotentQuadraticPart x * UnipotentQuadraticPart x = 0 := by
  simp only [UnipotentQuadraticPart, vecMulVec_mul_vecMulVec, d3, zero_smul]
  ext i j; simp [vecMulVec_apply]
theorem unipotentLinearPart_neg (x : Fin n → K) : UnipotentLinearPart (-x) = -UnipotentLinearPart x := by
  simp only [UnipotentLinearPart, ext_neg, wv_neg_eq_neg, neg_vecMulVec, vecMulVec_neg, neg_add]
theorem unipotentQuadraticPart_neg (x : Fin n → K) : UnipotentQuadraticPart (-x) = UnipotentQuadraticPart x := by
  simp only [UnipotentQuadraticPart, ext_neg, wv_neg_eq_neg, neg_vecMulVec, vecMulVec_neg, neg_neg]

theorem Um_mul_Um_neg (x : Fin n → K) : UnipotentExpMatrix x * UnipotentExpMatrix (-x) = 1 := by
  rw [UnipotentExpMatrix, UnipotentExpMatrix, unipotentLinearPart_neg, unipotentQuadraticPart_neg]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, NN, linearPart_mul_quadraticPart_eq_zero, quadraticPart_mul_linearPart_eq_zero, MM, smul_zero, neg_zero]
  module

theorem J_mul (A : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) (a b) : (OddAntidiagonalMatrix K n * A) a b = A a.rev b := by
  rw [mul_apply]; simp only [J_apply, ite_mul, one_mul, zero_mul]; simp [Finset.sum_ite_eq']

theorem ev_rev (b : Fin (2 * n + 1)) : ev n K b.rev = ev n K b := by
  have : b.rev = mid n ↔ b = mid n := ⟨fun h => by rw [← Fin.rev_rev b, h, mid_rev], fun h => by rw [h, mid_rev]⟩
  simp only [ev, this]
theorem conj_ev_eq_self (b : Fin (2 * n + 1)) : cj K (ev n K b) = ev n K b := by unfold ev; split_ifs <;> simp
theorem conj_one_apply_eq_rev (a b : Fin (2 * n + 1)) : cj K ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) b a) =
    (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) a.rev b.rev := by
  simp only [one_apply, Fin.rev_inj]; by_cases h : a = b
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, map_zero]

theorem conjTranspose_unipotentExpMatrix (x : Fin n → K) : hc (UnipotentExpMatrix x) = OddAntidiagonalMatrix K n * UnipotentExpMatrix (-x) * OddAntidiagonalMatrix K n := by
  ext a b; rw [mul_J, J_mul, hc_apply, Um_entry_eq, Um_entry_eq]
  simp only [map_add, map_mul, map_neg, wv, ext_neg, Pi.neg_apply, cj_involutive_apply, Fin.rev_rev, map_inv₀, map_ofNat, conj_ev_eq_self,
    ev_rev, conj_one_apply_eq_rev]
  ring

theorem hermitian_Um_mul_JJ_mul_hc (x : Fin n → K) : UnipotentExpMatrix x * OddAntidiagonalMatrix K n * hc (UnipotentExpMatrix x) = OddAntidiagonalMatrix K n := by
  rw [conjTranspose_unipotentExpMatrix]
  calc UnipotentExpMatrix x * OddAntidiagonalMatrix K n * (OddAntidiagonalMatrix K n * UnipotentExpMatrix (-x) * OddAntidiagonalMatrix K n) = UnipotentExpMatrix x * (OddAntidiagonalMatrix K n * OddAntidiagonalMatrix K n) * UnipotentExpMatrix (-x) * OddAntidiagonalMatrix K n := by
        simp only [Matrix.mul_assoc]
    _ = OddAntidiagonalMatrix K n := by rw [J_mul_J, Matrix.mul_one, Um_mul_Um_neg, Matrix.one_mul]

def unipotentGL (x : Fin n → K) : GL (Fin (2 * n + 1)) K :=
  ⟨UnipotentExpMatrix x, UnipotentExpMatrix (-x), Um_mul_Um_neg x, by have := Um_mul_Um_neg (-x); rwa [neg_neg] at this⟩
def unipotentUnitaryElement (x : Fin n → K) : RationalUnitaryGroup K n := ⟨unipotentGL x, hermitian_Um_mul_JJ_mul_hc x⟩
theorem mq_unipotentUnitaryElement (x : Fin n → K) : mq (unipotentUnitaryElement x) = UnipotentExpMatrix x := rfl
theorem mq_unipotentUnitaryElement_inv (x : Fin n → K) : mq (unipotentUnitaryElement x)⁻¹ = UnipotentExpMatrix (-x) := rfl

theorem unitriangular_unipotentUnitaryElement (x : Fin n → K) : SymplecticTransfer.UniT (unipotentUnitaryElement x).1 := by
  intro i j hji
  rw [Fin.le_def] at hji
  show UnipotentExpMatrix x i j = _
  rw [Um_entry_eq]
  by_cases hi : i.1 < n
  · rw [ev_zero (ne_mid (by omega : j.1 < n)), ev_zero (ne_mid hi), wv_eq_zero_of_le (by omega)]; ring
  · rw [ext_zero (by omega)]
    by_cases hm : i = mid n
    · rw [wv_eq_zero_of_le (by rw [hm] at hji; exact hji)]; ring
    · rw [ev_zero hm]; ring

theorem Um_apply_mid (x : Fin n → K) (k : Fin (2 * n + 1)) :
    UnipotentExpMatrix x k (mid n) = (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) k (mid n) + ext x k := by
  rw [Um_entry_eq, wv_eq_zero_of_le (le_refl n)]; simp [ev]
theorem Um_apply_lo (x : Fin n → K) (k : Fin (2 * n + 1)) (j : Fin n) :
    UnipotentExpMatrix x k (lo n j) = (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) k (lo n j) := by
  rw [Um_entry_eq, wv_eq_zero_of_le (by show j.1 ≤ n; omega), ev_zero (lo_ne_mid j)]; ring
theorem Um_apply_eq_one_apply_of_block (x : Fin n → K) {k l : Fin (2 * n + 1)} (h : ¬ bl n k < bl n l) :
    UnipotentExpMatrix x k l = (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) k l := by
  rw [Um_entry_eq]
  unfold bl at h
  by_cases hk : k.1 < n
  · rw [if_pos hk] at h
    rw [ev_zero (ne_mid (by split_ifs at h <;> omega : l.1 < n)), ev_zero (ne_mid hk), wv_eq_zero_of_le (by split_ifs at h <;> omega)]
    ring
  · rw [ext_zero (by omega)]
    by_cases hm : k = mid n
    · rw [wv_eq_zero_of_le (by rw [hm] at h; simp [mid] at h; split_ifs at h <;> omega)]; ring
    · rw [ev_zero hm]; ring
end GLAdeles
end UnitaryConverseTheorem
end
end
section
open NumberField Matrix
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
namespace GLAdeles
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ}

def tc (c : Fin n → 𝓞 K) : Fin n → K := fun i => 2 * (c i : K)

theorem ext_two (z : Fin n → K) (k) : ext (fun i => 2 * z i) k = 2 * ext z k := by
  unfold ext; split_ifs <;> simp

theorem Um_two_mul_apply (z : Fin n → K) (i j) : UnipotentExpMatrix (fun i => 2 * z i) i j = (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) i j +
    2 * ext z i * ev n K j - ev n K i * (2 * cj K (ext z j.rev)) - 2 * (ext z i * cj K (ext z j.rev)) := by
  rw [Um_entry_eq, wv, ext_two, ext_two, map_mul, map_ofNat]; ring

theorem neg_integralVector_eq (c : Fin n → 𝓞 K) : -tc c = tc (-c) := by funext i; simp [tc]

theorem isIntegral_unipotentExpMatrix (c : Fin n → 𝓞 K) (a b) : IsIntegral ℤ (UnipotentExpMatrix (tc c) a b) := by
  have hz : ∀ k, IsIntegral ℤ (ext (fun i => (c i : K)) k) := fun k => by
    unfold ext; split_ifs
    · exact RingOfIntegers.isIntegral_coe _
    · exact isIntegral_zero
  have hz' : ∀ k, IsIntegral ℤ (cj K (ext (fun i => (c i : K)) k)) := fun k => (hz k).map (cj K).toIntAlgHom
  have h01 : ∀ (p : Prop) [Decidable p], IsIntegral ℤ (if p then (1 : K) else 0) := fun p _ => by
    split_ifs; exacts [isIntegral_one, isIntegral_zero]
  have h2 : IsIntegral ℤ (2 : K) := by
    have := (isIntegral_one (R := ℤ) (B := K)).add isIntegral_one; rwa [one_add_one_eq_two] at this
  show IsIntegral ℤ (UnipotentExpMatrix (fun i => 2 * (c i : K)) a b)
  rw [Um_two_mul_apply, one_apply]; unfold ev
  exact (((h01 _).add ((h2.mul (hz a)).mul (h01 _))).sub ((h01 _).mul (h2.mul (hz' _)))).sub
    (h2.mul ((hz a).mul (hz' _)))

def nr (y : K) : ℝ := ‖(φK K y).1‖
theorem nr_add (y z : K) : nr (y + z) ≤ nr y + nr z := by unfold nr; rw [map_add, Prod.fst_add]; exact norm_add_le _ _
theorem nr_sub (y z : K) : nr (y - z) ≤ nr y + nr z := by unfold nr; rw [map_sub, Prod.fst_sub]; exact norm_sub_le _ _
theorem nr_mul (y z : K) : nr (y * z) ≤ nr y * nr z := by unfold nr; rw [map_mul, Prod.fst_mul]; exact norm_mul_le _ _
theorem nr_01 (p : Prop) [Decidable p] : nr (if p then (1 : K) else 0) ≤ 1 := by unfold nr; split_ifs <;> simp
theorem nr_two : nr (2 : K) ≤ 2 := by
  have := nr_add (1 : K) 1; rw [one_add_one_eq_two] at this
  have h1 := nr_01 (K := K) True; rw [if_pos trivial] at h1; linarith
theorem nr_mul_le {p q : K} {P Q : ℝ} (hp : nr p ≤ P) (hq : nr q ≤ Q) (hP : 0 ≤ P) : nr (p * q) ≤ P * Q :=
  (nr_mul p q).trans (mul_le_mul hp hq (norm_nonneg _) hP)
theorem nr_conj_le (y : K) : nr (cj K y) ≤ nr y := by
  unfold nr
  refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => absurd w.2
    (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_)
  show ‖AutomorphicRepresentationsGL.coE w (cj K y)‖ ≤ _
  rw [AutomorphicRepresentationsGL.coE, show cj K y = IsCMField.complexConj K y from rfl, IsCMField.complexEmbedding_complexConj,
    Complex.norm_conj]
  exact (norm_le_pi_norm (fun w => AutomorphicRepresentationsGL.coE w y) w).trans (norm_snd_le (φK K y).1)
theorem nr_ext (z : Fin n → K) (k) : nr (ext z k) ≤ nA z := by
  unfold ext; split_ifs
  · exact norm_le_pi_norm (fun i => (φK K (z i)).1) _
  · simp only [nr, map_zero, Prod.fst_zero, norm_zero]; exact norm_nonneg _

theorem nr4 (p q r s : K) : nr (p + q - r - s) ≤ nr p + nr q + nr r + nr s := by
  have := nr_sub (p + q - r) s; have := nr_sub (p + q) r; have := nr_add p q; linarith

theorem nr_unipotentExpMatrix_le (c : Fin n → 𝓞 K) (a b) : nr (UnipotentExpMatrix (tc c) a b) ≤ 2 * (1 + nA fun i => (c i : K)) ^ 2 := by
  set M := nA fun i => (c i : K)
  have hM : 0 ≤ M := norm_nonneg _
  have hX := nr_ext (fun i => (c i : K)) a
  have hY : ∀ k, nr (cj K (ext (fun i => (c i : K)) k)) ≤ M := fun k => (nr_conj_le _).trans (nr_ext _ k)
  have he : ∀ k, nr (ev n K k) ≤ 1 := fun k => nr_01 _
  have h1 : nr ((1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) a b) ≤ 1 := by rw [one_apply]; exact nr_01 _
  have hB := nr_mul_le (nr_mul_le nr_two hX (by norm_num)) (he b) (by positivity)
  have hC := nr_mul_le (he a) (nr_mul_le nr_two (hY b.rev) (by norm_num)) zero_le_one
  have hD := nr_mul_le nr_two (nr_mul_le hX (hY b.rev) hM) (by norm_num)
  show nr (UnipotentExpMatrix (fun i => 2 * (c i : K)) a b) ≤ _
  rw [Um_two_mul_apply]
  refine (nr4 _ _ _ _).trans ?_
  nlinarith [hB, hC, hD, h1]

theorem nA_Um_tc_le (c : Fin n → 𝓞 K) (a) : nA (UnipotentExpMatrix (tc c) a) ≤ 2 * (1 + nA fun i => (c i : K)) ^ 2 :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => nr_unipotentExpMatrix_le c a b

theorem nA_neg_coe (c : Fin n → 𝓞 K) : (nA fun i => ((-c) i : K)) = nA fun i => (c i : K) := by
  show ‖fun i => (φK K ((-c) i : K)).1‖ = ‖fun i => (φK K (c i : K)).1‖
  rw [← norm_neg]; congr 1; funext i; simp
end GLAdeles
end UnitaryConverseTheorem
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
namespace GLAdeles
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {n : ℕ} {mm : GL (Fin n) K →* RationalUnitaryGroup K n}

theorem conj_eq (hmm : ∀ a, IsLeviEmbedding a (mm a)) (a : GL (Fin n) K) (x : Fin n → K) {r s : Fin (2 * n + 1)}
    (hb : ¬ bl n r < bl n s) :
    (mq (mm a) * UnipotentExpMatrix x * mq (mm a⁻¹)) r s = (mq (mm a) * mq (mm a⁻¹)) r s := by
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : bl n l = bl n s
  · congr 1
    calc (mq (mm a) * UnipotentExpMatrix x) r l = (mq (mm a) * (1 : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K)) r l := by
          rw [mul_apply, mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : bl n r = bl n k
          · rw [Um_apply_eq_one_apply_of_block x (by omega)]
          · rw [leviEmbedding_apply_eq_zero_of_block_ne (hmm a) hk, zero_mul, zero_mul]
      _ = _ := by rw [Matrix.mul_one]
  · rw [leviEmbedding_apply_eq_zero_of_block_ne (hmm a⁻¹) hl, mul_zero, mul_zero]

theorem conj_one (hmm : ∀ a, IsLeviEmbedding a (mm a)) (a : GL (Fin n) K) : mq (mm a) * mq (mm a⁻¹) = 1 := by
  rw [← rationalMatrix_mul₂, ← map_mul, mul_inv_cancel, map_one]; rfl

theorem conj_uni (hmm : ∀ a, IsLeviEmbedding a (mm a)) (a : GL (Fin n) K) (x : Fin n → K) :
    SymplecticTransfer.UniT (mm a * unipotentUnitaryElement x * (mm a)⁻¹).1 := by
  intro r s hsr
  show (mq (mm a) * UnipotentExpMatrix x * mq (mm a)⁻¹) r s = _
  rw [← map_inv, conj_eq hmm a x (not_lt.2 (blockIndex_mono₃ hsr)), conj_one hmm]

theorem conj_lo_mid (hmm : ∀ a, IsLeviEmbedding a (mm a)) (a : GL (Fin n) K) (x : Fin n → K) (i : Fin n) :
    (mq (mm a) * UnipotentExpMatrix x * mq (mm a⁻¹)) (lo n i) (mid n) = (a.val *ᵥ x) i := by
  rw [mul_apply, Finset.sum_eq_single (mid n)]
  · rw [leviEmbedding_apply_mid_column (hmm _), if_pos rfl, mul_one, mul_apply]
    simp_rw [Um_apply_mid, mul_add]
    rw [Finset.sum_add_distrib, ← mul_apply, Matrix.mul_one, leviEmbedding_apply_eq_zero_of_block_ne (hmm a) (by simp), zero_add, sum_lo]
    · simp only [(hmm a).1, ext_lo]; rfl
    · intro k hk; rw [ext_zero hk, mul_zero]
  · intro l _ hl; rw [leviEmbedding_apply_mid_column (hmm _), if_neg hl, mul_zero]
  · simp

theorem rationalSuperdiagSum_levi_conj (hmm : ∀ a, IsLeviEmbedding a (mm a)) (a : GL (Fin n) K) (x : Fin n → K) :
    rationalSuperdiagSum (mm a * unipotentUnitaryElement x * (mm a)⁻¹) = (SymplecticTransfer.eA n K ᵥ* a.val) ⬝ᵥ x := by
  unfold rationalSuperdiagSum
  rw [← dotProduct_mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (mq (mm a) * UnipotentExpMatrix x * mq (mm a)⁻¹) (lo n i) _ = _
  rw [← map_inv]
  simp only [SymplecticTransfer.eA]
  by_cases h : (i : ℕ) + 1 = n
  · rw [if_pos h, one_mul, show (Fin.mk (i.1 + 1) (by omega) : Fin (2 * n + 1)) = mid n from Fin.ext h,
      conj_lo_mid hmm]
  · rw [if_neg h, zero_mul, show (Fin.mk (i.1 + 1) (by omega) : Fin (2 * n + 1)) = lo n ⟨i.1 + 1, by omega⟩ from rfl,
      conj_eq hmm a x (by simp), conj_one hmm, one_apply_ne (by rw [Ne, lo_eq_lo, Fin.ext_iff]; simp)]

theorem lowerLeftBlock_mul_unipotent (γ : RationalUnitaryGroup K n) (x : Fin n → K) : lowerLeftBlock₂ (γ * unipotentUnitaryElement x) = lowerLeftBlock₂ γ := by
  ext i j
  show (mq γ * UnipotentExpMatrix x) (hi n i) (lo n j) = mq γ (hi n i) (lo n j)
  rw [mul_apply]; simp_rw [Um_apply_lo]; rw [← mul_apply, Matrix.mul_one]

theorem col_mid_mul (γ : RationalUnitaryGroup K n) (x : Fin n → K) (k : Fin n) :
    mq (γ * unipotentUnitaryElement x) (hi n k) (mid n) = mq γ (hi n k) (mid n) + (lowerLeftBlock₂ γ *ᵥ x) k := by
  show (mq γ * UnipotentExpMatrix x) (hi n k) (mid n) = _
  rw [mul_apply]; simp_rw [Um_apply_mid, mul_add]
  rw [Finset.sum_add_distrib, ← mul_apply, Matrix.mul_one, sum_lo]
  · simp only [ext_lo]; rfl
  · intro l hl; rw [ext_zero hl, mul_zero]

theorem fv_mul_unipotentUnitaryElement (γ : RationalUnitaryGroup K n) (x : Fin n → K) (hd : (lowerLeftBlock₂ γ).det ≠ 0) (i : Fin n) :
    fv (γ * unipotentUnitaryElement x) i = fv γ i + x i := by
  unfold fv fB
  rw [lowerLeftBlock_mul_unipotent]
  simp only [mul_apply, submatrix_apply, id]
  simp_rw [col_mid_mul, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  change ((lowerLeftBlock₂ γ)⁻¹ *ᵥ (lowerLeftBlock₂ γ *ᵥ x)) i = x i
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hd), one_mulVec]

end GLAdeles
open GLAdeles in
theorem tAlg : UnipotentCellAlgebra := by
  intro K _ _ _ n mm _ hmm
  refine ⟨⟨fun c => unipotentUnitaryElement (tc c), 2, fun c => ⟨unitriangular_unipotentUnitaryElement _, fun a b => ⟨isIntegral_unipotentExpMatrix c a b, ?_⟩, fun a b => ⟨nA_Um_tc_le c a, ?_⟩,
    fun a => ⟨conj_uni hmm a _, rationalSuperdiagSum_levi_conj hmm a _⟩,
    fun γ => ⟨inParabolic_mul_unitriangular_iff _ _ (unitriangular_unipotentUnitaryElement _), lowerLeftBlock_mul_unipotent γ _, fun hd i => fv_mul_unipotentUnitaryElement γ _ hd i⟩⟩⟩,
    fun γ hγ => ⟨mid_mid hγ, mid_lo hγ, exists_eq_unitriangular_mul_levi hmm γ hγ⟩, fun a => inParabolic_of_isLeviEmbedding (hmm a),
    fun ν γ hν => inParabolic_unitriangular_mul_iff ν γ hν, fun a a' => mm_unipotent_coset_iff hmm a a'⟩
  · show IsIntegral ℤ (UnipotentExpMatrix (-tc c) a b)
    rw [neg_integralVector_eq]; exact isIntegral_unipotentExpMatrix (-c) a b
  · show nA (UnipotentExpMatrix (-tc c) b) ≤ 2 * _
    rw [neg_integralVector_eq, ← nA_neg_coe c]; exact nA_Um_tc_le (-c) b

end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
namespace NonvanishingMellinArgument
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}

theorem locallyUniformAbsConv_comp {ι X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : ι → X → ℂ} (h : LocallyUniformAbsConv f)
    {φ : Y → X} (hφ : Continuous φ) : LocallyUniformAbsConv fun i y => f i (φ y) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s ∘ φ, hs.comp φ hφ⟩

def xR (S : Finset (Pl K)) (x : Fin n → AdeleRingProduct K) : SemilocalVectorSpace S n := (fun i => (x i).1, fun i v => AutomorphicRepresentationsGL.ev v.1 (x i).2)

theorem continuous_xR : Continuous (xR (K := K) S (n := n)) := by
  refine Continuous.prodMk (continuous_pi fun i => continuous_fst.comp (continuous_apply i))
    (continuous_pi fun i => continuous_pi fun v => ?_)
  exact (RestrictedProduct.continuous_eval v.1).comp (continuous_snd.comp (continuous_apply i))

theorem xR_rat_eq_emb (r : Fin n → K) : xR S (fun i => φK K (r i)) = emb S r := rfl

theorem xR_congr_of_eqR {x x' : Fin n → AdeleRingProduct K} (h : ∀ i, EqR S (x i) (x' i)) : xR S x = xR S x' := by
  refine Prod.ext (funext fun i => (h i).1) (funext fun i => funext fun v => (h i).2 v.1 v.2)

theorem term_eq {P : LocalFunctionSpaces S n} {𝒢 : SemilocalUnitaryGroup S n} {b0 b1 ς κ : ℝ} {k : ℝ → ℂ} (pk : KernelIdentityFamily P 𝒢 b0 b1 ς κ k)
    {ξ : GLFiniteAdeles K n → ℂ} (𝒟 : Data 𝒢 b0 b1 ς κ) {A : ℝ} (hA : 0 < A) (hw : 𝒟.wA = pk.w)
    (hk : 𝒟.k = fun x => k (A * x)) (hW : 𝒟.W = fun a => ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ a).2) (a : GLAdeles K n) (u : ℝ)
    (γ : GL (Fin n) K) :
    term S (fun a => pk.w (pk.mA a * pk.g₀)) k ξ a u γ = 𝒟.tm (pk.mA a * pk.g₀) (u / A) γ := by
  have e : A * (u / A * dS S γ) = u * dS S γ := by field_simp
  simp only [term, Data.tm, hw, hk, hW, map_mul, pk.leviMapRational, mul_assoc, e]

theorem pow_bd {t B L C M : ℝ} (ht : 1 ≤ t) (hB : 1 ≤ B) (hL : 1 ≤ L) (htB : t ≤ L * B) :
    C * t ^ M ≤ |C| * L ^ |M| * B ^ |M| := by
  have h0 : 0 ≤ t ^ M := Real.rpow_nonneg (by linarith) _
  calc C * t ^ M ≤ |C| * t ^ M := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ |C| * t ^ |M| := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (le_abs_self M)) (abs_nonneg C)
    _ ≤ |C| * (L * B) ^ |M| := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith) htB (abs_nonneg M)) (abs_nonneg C)
    _ = _ := by rw [Real.mul_rpow (by linarith) (by linarith), mul_assoc]

theorem hI_ge (a : GLAdeles K n) : 1 ≤ hI a := by
  unfold hI nI; have := norm_nonneg (fun i j : Fin n => (((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1 : ArchimedeanCompletionProduct K))
  have := norm_nonneg (fun i j : Fin n => (((LocalHarmonicAnalysis.FlathNumberField.jG a⁻¹).val i j).1 : ArchimedeanCompletionProduct K)); linarith

end NonvanishingMellinArgument
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
namespace NonvanishingMellinArgument
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
variable {P : LocalFunctionSpaces S n} {𝒢 : SemilocalUnitaryGroup S n} {b0 b1 ς κ M : ℝ} {k : ℝ → ℂ}

def H4 (𝒢 : SemilocalUnitaryGroup S n) (b0 b1 ς κ M : ℝ) : Prop := ∀ 𝒟 : Data 𝒢 b0 b1 ς κ,
  (∀ C, Prop46 S n (SemilocalUnitaryGroup.sz (C := C)) (fun r p => 𝒟.c r p.1.1 p.1.2) M) ∧
    ∀ r, ∀ u > 0, LocallyUniformAbsConv fun (a : 𝒟.Rep r) g => 𝒟.tm g u a

theorem locallyUniformAbsConv_series_terms (pk : KernelIdentityFamily P 𝒢 b0 b1 ς κ k) (h4 : H4 𝒢 b0 b1 ς κ M) : ∀ ξ ∈ pk.𝔛, ∀ r, ∀ u > 0,
    LocallyUniformAbsConv fun (γ : pk.Rep r) a => term S (fun a => pk.w (pk.mA a * pk.g₀)) k ξ a u γ := by
  intro ξ hξ r u hu
  obtain ⟨𝒟, A, hA, -, hw, hk, hW, hR, -⟩ := pk.dat ξ hξ
  have h := (h4 𝒟).2 r (u / A) (div_pos hu hA)
  rw [hR] at h
  have h' := locallyUniformAbsConv_comp h (φ := fun a : GLAdeles K n => pk.mA a * pk.g₀) (pk.continuousLeviMap.mul continuous_const)
  have e : (fun (γ : pk.Rep r) (a : GLAdeles K n) => term S (fun a => pk.w (pk.mA a * pk.g₀)) k ξ a u γ) =
      fun (γ : pk.Rep r) (a : GLAdeles K n) => 𝒟.tm (pk.mA a * pk.g₀) (u / A) γ := funext fun γ => funext fun a => term_eq pk 𝒟 hA hw hk hW a u γ
  rw [e]; exact h'


theorem one_le_nG₂ (g : 𝒢.G) : 1 ≤ 𝒢.nG g := by
  unfold SemilocalUnitaryGroup.nG
  have := norm_nonneg (fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K))
  have := norm_nonneg (fun a b => (((𝒢.j g⁻¹).val a b).1 : ArchimedeanCompletionProduct K)); linarith

theorem exists_series_extension_polynomial_bound (pk : KernelIdentityFamily P 𝒢 b0 b1 ς κ k) (h4 : H4 𝒢 b0 b1 ς κ M) : ∀ ξ ∈ pk.𝔛, ∀ Ω : Set (GLFiniteAdeles K n),
    IsCompact Ω → ∃ (Cf : (Fin n → AdeleRingProduct K) → GLAdeles K n → ℝ → ℂ) (C M : ℝ),
    ContinuousOn (fun p : (Fin n → AdeleRingProduct K) × GLAdeles K n × ℝ => Cf p.1 p.2.1 p.2.2) {p | p.2.1.2 ∈ Ω ∧ 0 < p.2.2} ∧
    (∀ x x', (∀ i, EqR S (x i) (x' i)) → Cf x = Cf x') ∧
    (∀ r a u, r ≠ 0 → a.2 ∈ Ω → 0 < u → Cf (fun i => φK K (r i)) a u =
      ∑' γ : pk.Rep r, term S (fun a => pk.w (pk.mA a * pk.g₀)) k ξ a u γ) ∧
    ∀ x a u, a.2 ∈ Ω → 0 < u → ‖Cf x a u‖ ≤ C * (‖fun i => (x i).1‖ + hI a + u + u⁻¹) ^ M := by
  classical
  intro ξ hξ Ω hΩ
  obtain ⟨𝒟, A, hA, -, hw, hk, hW, hR, -⟩ := pk.dat ξ hξ
  obtain ⟨C, hC⟩ := pk.compact_semilocal_bound Ω hΩ
  obtain ⟨Cx, hcont, hint, C', hbd⟩ := (h4 𝒟).1 C
  obtain ⟨C0, hC0⟩ := pk.leviMapNormLe
  let par : ∀ (a : GLAdeles K n) (u : ℝ), a.2 ∈ Ω ∧ 0 < u → 𝒢.Par C :=
    fun a u h => ⟨(pk.mA a * pk.g₀, u / A), hC a h.1, div_pos h.2 hA⟩
  refine ⟨fun x a u => if h : a.2 ∈ Ω ∧ 0 < u then Cx (xR S x) (par a u h) else 0,
    |C'| * (3 + |C0| + A + A⁻¹) ^ |M|, |M|, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have hc : Continuous fun p : {p : (Fin n → AdeleRingProduct K) × GLAdeles K n × ℝ | p.2.1.2 ∈ Ω ∧ 0 < p.2.2} =>
        Function.uncurry Cx (xR S p.1.1, par p.1.2.1 p.1.2.2 p.2) := by
      refine hcont.comp (Continuous.prodMk (continuous_xR.comp (continuous_fst.comp continuous_subtype_val)) ?_)
      exact Continuous.subtype_mk (Continuous.prodMk
        ((pk.continuousLeviMap.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).mul continuous_const)
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).div_const A)) _
    convert hc using 1
    funext p
    exact dif_pos p.2
  · intro x x' h; simp only [xR_congr_of_eqR h]
  · intro r a u hr ha hu
    simp only [dif_pos (And.intro ha hu), xR_rat_eq_emb, hint, par, Data.c, if_neg hr]
    rw [hR]
    exact tsum_congr fun γ => (term_eq pk 𝒟 hA hw hk hW a u γ).symm
  · intro x a u ha hu
    simp only [dif_pos (And.intro ha hu)]
    refine (hbd _ _).trans (pow_bd ?_ ?_ ?_ ?_)
    · have := one_le_nG₂ (pk.mA a * pk.g₀)
      have := norm_nonneg (xR S x).1
      have : 0 < u / A := div_pos hu hA
      have : 0 < (u / A)⁻¹ := by positivity
      simp only [SemilocalUnitaryGroup.sz, par]; linarith
    · have := hI_ge a; have := norm_nonneg (fun i => (x i).1); have : 0 < u⁻¹ := inv_pos.2 hu; linarith
    · have : 0 < A⁻¹ := inv_pos.2 hA; have := abs_nonneg C0; linarith
    · have h1 := hI_ge a; have hX := norm_nonneg (fun i => (x i).1)
      have hu' : 0 < u⁻¹ := inv_pos.2 hu; have hA' : 0 < A⁻¹ := inv_pos.2 hA
      have hc := abs_nonneg C0
      have hng : 𝒢.nG (pk.mA a * pk.g₀) ≤ |C0| * hI a :=
        (hC0 a).trans (mul_le_mul_of_nonneg_right (le_abs_self C0) (by linarith))
      have e1 : u / A = A⁻¹ * u := by rw [div_eq_inv_mul]
      have e2 : (A⁻¹ * u)⁻¹ = A * u⁻¹ := by rw [mul_inv, inv_inv]
      have ex : ‖(xR S x).1‖ = ‖fun i => (x i).1‖ := rfl
      simp only [SemilocalUnitaryGroup.sz, par, e1, e2, ex]
      set L := 3 + |C0| + A + A⁻¹
      have p1 : ‖fun i => (x i).1‖ ≤ L * ‖fun i => (x i).1‖ := le_mul_of_one_le_left hX (by linarith)
      have p2 : 2 + |C0| * hI a ≤ L * hI a := by nlinarith
      have p3 : A⁻¹ * u ≤ L * u := mul_le_mul_of_nonneg_right (by linarith) hu.le
      have p4 : A * u⁻¹ ≤ L * u⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hu'.le
      nlinarith

end NonvanishingMellinArgument
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
namespace NonvanishingMellinArgument
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
variable {P : LocalFunctionSpaces S n} {𝒢 : SemilocalUnitaryGroup S n} {b0 b1 ς κ M : ℝ} {k : ℝ → ℂ}

def hyp (pk : KernelIdentityFamily P 𝒢 b0 b1 ς κ k) (hk : ∃ u, 0 < u ∧ k u ≠ 0) (h4 : H4 𝒢 b0 b1 ς κ M) : SemilocalConverseData P where
  χ := pk.χ
  w a := pk.w (pk.mA a * pk.g₀)
  semilocalWhittakerData₂ := pk.whittakerDataTranslate
  w_one := by simpa using pk.w_ne
  k := k
  k_ne := hk
  Rep := pk.Rep
  hRep := pk.hRep
  𝔛 := pk.𝔛
  span := pk.span
  conv := locallyUniformAbsConv_series_terms pk h4
  ext := exists_series_extension_polynomial_bound pk h4

theorem tPk' : TPk := by
  intro h4 h5 n d n0 b0 b1 hn hb0 hb1
  obtain ⟨ς0, hς⟩ := h4 n d n0 b0 b1 hn hb0 hb1
  refine ⟨ς0, fun ς hς' => ?_⟩
  obtain ⟨κ0, M, hκ⟩ := hς ς hς'
  refine ⟨κ0, fun κ hκ' K _ _ _ S 𝒢 hd hS P k hP hk pk => ?_⟩
  exact h5 K S n P hn hP (hyp pk hk (hκ κ hκ' K S 𝒢 hd hS))

end NonvanishingMellinArgument
end UnitaryConverseTheorem
end
end
section
open NumberField
noncomputable section
namespace UnitaryConverseTheorem.NonvanishingMellinArgument
theorem cK (K : Type) [Field K] [NumberField K] : Countable K :=
  Function.Injective.countable (Module.finBasis ℚ K).equivFun.injective
theorem cGL (K : Type) [Field K] [NumberField K] (n : ℕ) : Countable (GL (Fin n) K) := by
  have := cK K
  have : Countable (Matrix (Fin n) (Fin n) K) := (inferInstance : Countable (Fin n → Fin n → K))
  exact Function.Injective.countable Units.val_injective
end UnitaryConverseTheorem.NonvanishingMellinArgument
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Complex MeasureTheory CellEstimates.ExpPolynomialsAndLatticeHeights
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
namespace NonvanishingMellinArgument
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
variable {𝒢 : SemilocalUnitaryGroup S n} {b0 b1 ς κ : ℝ}

theorem dS_rational_pos (a : GL (Fin n) K) : 0 < dS S a :=
  finprod_induction (fun x : ℝ => 0 < x) one_pos (fun _ _ => mul_pos) fun _ =>
    norm_pos_iff.2 ((map_ne_zero _).2 ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero)

def uA (𝒟 : Data 𝒢 b0 b1 ς κ) (g : 𝒢.G) (s : ℂ) (a : GL (Fin n) K) : ℂ :=
  𝒟.wA (𝒢.ρ (𝒢.mm a) * g) * ((dS S a : ℝ) : ℂ) ^ (s + 1 + (n : ℂ) / 2) * 𝒟.W a

theorem norm_leviSeriesTerm (𝒟 : Data 𝒢 b0 b1 ς κ) (g : 𝒢.G) (s : ℂ) (a : GL (Fin n) K) :
    ‖uA 𝒟 g s a‖ = ‖𝒟.wA (𝒢.ρ (𝒢.mm a) * g)‖ * dS S a ^ (s.re + 1 + n / 2) * ‖𝒟.W a‖ := by
  simp only [uA, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (dS_rational_pos a)]
  congr 3
  simp

theorem U_props (𝒟 : Data 𝒢 b0 b1 ς κ) (g : 𝒢.G) (r : Fin n → K) {μ : 𝒟.Rep r → ℝ} (hμ : Summable μ)
    (h0 : ∀ a : 𝒟.Rep r, ‖uA 𝒟 g ((0 : ℝ) : ℂ) a.1‖ ≤ μ a) (h1 : ∀ a : 𝒟.Rep r, ‖uA 𝒟 g (ς : ℂ) a.1‖ ≤ μ a) :
    ContinuousOn (fun s => ∑' a : 𝒟.Rep r, uA 𝒟 g s a) {s | 0 ≤ s.re ∧ s.re ≤ ς} ∧
    DifferentiableOn ℂ (fun s => ∑' a : 𝒟.Rep r, uA 𝒟 g s a) {s | 0 < s.re ∧ s.re < ς} ∧
    ∃ K : ℝ, ∀ s : ℂ, 0 ≤ s.re → s.re ≤ ς → ‖∑' a : 𝒟.Rep r, uA 𝒟 g s a‖ ≤ K :=
  TemperedForms.dirichlet (c := fun a : 𝒟.Rep r => 𝒟.wA (𝒢.ρ (𝒢.mm a.1) * g)) (d := fun a => 𝒟.W a.1)
    (x := fun a => dS S a.1) (fun a => dS_rational_pos a.1) ((n : ℂ) / 2)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h0 hμ)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h1 hμ)

theorem pt {A u d : ℝ} (hA : 0 < A) (hu : 0 < u) (hd : 0 < d) (s : ℂ) :
    ((d ^ (1 + n / 2 : ℝ) : ℝ) : ℂ) * (((A * (u * d) : ℝ)) : ℂ) ^ s =
      (u : ℂ) ^ s * (A : ℂ) ^ s * (d : ℂ) ^ (s + 1 + (n : ℂ) / 2) := by
  rw [Complex.ofReal_cpow hd.le, Complex.ofReal_mul A (u * d),
    Complex.mul_cpow_ofReal_nonneg hA.le (by positivity), Complex.ofReal_mul u d,
    Complex.mul_cpow_ofReal_nonneg hu.le hd.le,
    show s + 1 + (n : ℂ) / 2 = ((1 + n / 2 : ℝ) : ℂ) + s by push_cast; ring,
    Complex.cpow_add _ _ (by exact_mod_cast hd.ne')]
  ring

end NonvanishingMellinArgument
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Complex MeasureTheory CellEstimates.ExpPolynomialsAndLatticeHeights
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
namespace NonvanishingMellinArgument
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
variable {𝒢 : SemilocalUnitaryGroup S n} {b0 b1 ς κ : ℝ}

theorem c_eq (𝒟 : Data 𝒢 b0 b1 ς κ) (g : 𝒢.G) {k : ℝ → ℂ} {h0 : ℂ → ℂ} {A : ℝ} (hA : 0 < A)
    (hk : 𝒟.k = fun x => k (A * x)) (hk0 : k = inverseMellinIntegral ς h0) (hint : Integrable fun t : ℝ => h0 (ς + t * I))
    {μ : 𝒟.Rep (SymplecticTransfer.eA n K) → ℝ} (hμ : Summable μ) (hb : ∀ a : 𝒟.Rep (SymplecticTransfer.eA n K), ‖uA 𝒟 g (ς : ℂ) a.1‖ ≤ μ a)
    (hne : SymplecticTransfer.eA n K ≠ 0) {u : ℝ} (hu : 0 < u) :
    𝒟.c (SymplecticTransfer.eA n K) g u =
      inverseMellinIntegral ς (fun s => (A : ℂ) ^ s * h0 s * ∑' a : 𝒟.Rep (SymplecticTransfer.eA n K), uA 𝒟 g s a) u := by
  have := cGL K n
  let φ : 𝒟.Rep (SymplecticTransfer.eA n K) → ℝ → ℂ := fun a t =>
    (u : ℂ) ^ ((ς : ℂ) + t * I) * (A : ℂ) ^ ((ς : ℂ) + t * I) * uA 𝒟 g ((ς : ℂ) + t * I) a.1
  let Fn : 𝒟.Rep (SymplecticTransfer.eA n K) → ℝ → ℂ := fun a t => φ a t * h0 ((ς : ℂ) + t * I)
  have nφ : ∀ a t, ‖φ a t‖ = u ^ ς * A ^ ς * ‖uA 𝒟 g (ς : ℂ) a.1‖ := by
    intro a t
    simp only [φ, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_cpow_eq_rpow_re_of_pos hA,
      norm_leviSeriesTerm]
    simp
  have st : Continuous fun t : ℝ => (ς : ℂ) + t * I := by fun_prop
  have cφ : ∀ a, Continuous (φ a) := by
    intro a
    have hd : ((dS S a.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (dS_rational_pos a.1).ne'
    have c1 := st.const_cpow (Or.inl (ofReal_ne_zero.2 hu.ne'))
    have c2 := st.const_cpow (Or.inl (ofReal_ne_zero.2 hA.ne'))
    have c3 := ((st.add continuous_const).add continuous_const).const_cpow (Or.inl hd)
      (f := fun t : ℝ => (ς : ℂ) + t * I + 1 + (n : ℂ) / 2)
    exact (c1.mul c2).mul ((continuous_const.mul c3).mul continuous_const)
  have iF : ∀ a, Integrable (Fn a) := fun a =>
    (hint.norm.const_mul (u ^ ς * A ^ ς * ‖uA 𝒟 g (ς : ℂ) a.1‖)).mono'
      ((cφ a).aestronglyMeasurable.mul hint.1) (Eventually.of_forall fun t => le_of_eq (by
        simp only [Fn, norm_mul, nφ]))
  have sF : Summable fun a => ∫ t, ‖Fn a t‖ := by
    have e : ∀ a, ∫ t, ‖Fn a t‖ = (u ^ ς * A ^ ς * ∫ t : ℝ, ‖h0 ((ς : ℂ) + t * I)‖) * ‖uA 𝒟 g (ς : ℂ) a.1‖ := by
      intro a
      simp only [Fn, norm_mul, nφ]
      rw [integral_const_mul]; ring
    have h0' : 0 ≤ u ^ ς * A ^ ς * ∫ t : ℝ, ‖h0 ((ς : ℂ) + t * I)‖ :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    exact Summable.of_nonneg_of_le (fun a => integral_nonneg fun t => norm_nonneg _)
      (fun a => (e a).le.trans (mul_le_mul_of_nonneg_left (hb a) h0')) (hμ.mul_left _)
  have e1 : ∀ a : 𝒟.Rep (SymplecticTransfer.eA n K), 𝒟.tm g u a = (1 / (2 * Real.pi) : ℂ) * ∫ t, Fn a t := by
    intro a
    have hpt := fun t : ℝ => pt (n := n) hA hu (dS_rational_pos (S := S) a.1) ((ς : ℂ) + t * I)
    calc 𝒟.tm g u a = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (𝒟.wA (𝒢.ρ (𝒢.mm a.1) * g) * 𝒟.W a.1 *
          ((dS S a.1 ^ (1 + n / 2 : ℝ) : ℝ) : ℂ)) * ((((A * (u * dS S a.1)) : ℝ) : ℂ) ^ ((ς : ℂ) + t * I) *
          h0 ((ς : ℂ) + t * I)) := by
          rw [integral_const_mul]; simp only [Data.tm, hk, hk0, inverseMellinIntegral]; ring
      _ = _ := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          simp only [Fn, φ, uA]
          linear_combination (𝒟.wA (𝒢.ρ (𝒢.mm a.1) * g) * 𝒟.W a.1 * h0 ((ς : ℂ) + t * I)) * hpt t
  rw [Data.c, if_neg hne, tsum_congr e1, tsum_mul_left, integral_tsum_of_summable_integral_norm iF sF, inverseMellinIntegral]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Fn, φ, tsum_mul_right, tsum_mul_left]
  ring

end NonvanishingMellinArgument
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Complex MeasureTheory CellEstimates.ExpPolynomialsAndLatticeHeights
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
namespace NonvanishingMellinArgument
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
variable {𝒢 : SemilocalUnitaryGroup S n} {b0 b1 ς κ : ℝ}

theorem eA_ne_zero_of_one_le (hn : 1 ≤ n) : SymplecticTransfer.eA n K ≠ 0 := fun e => by
  have := congrFun e ⟨n - 1, by omega⟩
  simp [SymplecticTransfer.eA, Nat.sub_add_cancel hn] at this

theorem rapid_mul {Q : ℂ → ℂ} {A ς : ℝ} (hA : 0 < A) (hς : 0 ≤ ς) (hR : Rapid Q 0 ς) :
    Rapid (fun s => (A : ℂ) ^ s * Q s) 0 ς := by
  intro N
  obtain ⟨KQ, hKQ⟩ := hR N
  have k0 : 0 ≤ KQ := le_trans (by positivity) (hKQ 0 (by simp) (by simpa using hς))
  refine ⟨(1 + A ^ ς) * KQ, fun s h1 h2 => ?_⟩
  have hb : ‖(A : ℂ) ^ s‖ ≤ 1 + A ^ ς := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hA]
    rcases le_total 1 A with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h h2; linarith
    · have := Real.rpow_le_one hA.le h h1; have := Real.rpow_nonneg hA.le ς; linarith
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hb (hKQ s h1 h2) (by positivity) (by positivity)

theorem u_zero (𝒟 : Data 𝒢 b0 b1 ς κ) (g : 𝒢.G) {Q L : ℂ → ℂ} {s0 : ℝ} {A : ℝ} (hA : 0 < A)
    (hk : 𝒟.k = fun x => inverseMellinIntegral ς (fun s => (s - s0)⁻¹ * Q s * L s) (A * x)) (hς : 2 ≤ ς)
    (h0 : 0 ≤ s0) (h1 : s0 < 1 / 2) (hQ : Differentiable ℂ Q) (hQ0 : Q s0 ≠ 0) (hR : Rapid Q 0 ς)
    (hL : DifferentiableOn ℂ L {s | 0 < s.re}) (hL0 : ∀ s : ℂ, 0 < s.re → L s ≠ 0)
    (hLb : ∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C)
    (hM : s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖)
    {μ : 𝒟.Rep (SymplecticTransfer.eA n K) → ℝ} (hμ : Summable μ) (hmaj : ∀ x ∈ Set.Icc 0 ς, ∀ a : 𝒟.Rep (SymplecticTransfer.eA n K),
      ‖𝒟.wA (𝒢.ρ (𝒢.mm a.1) * g)‖ * dS S a.1 ^ (x + 1 + n / 2) * ‖𝒟.W a.1‖ ≤ μ a)
    (h56 : ∃ C : ℝ, (∀ u > 0, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ ς) ∧
      ∀ u ≥ 1, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ (-2 : ℝ)) (hne : SymplecticTransfer.eA n K ≠ 0) :
    ∑' a : 𝒟.Rep (SymplecticTransfer.eA n K), uA 𝒟 g (s0 : ℂ) a = 0 := by
  have hb : ∀ x : ℝ, x ∈ Set.Icc 0 ς → ∀ a : 𝒟.Rep (SymplecticTransfer.eA n K), ‖uA 𝒟 g (x : ℂ) a.1‖ ≤ μ a := by
    intro x hx a; rw [norm_leviSeriesTerm, ofReal_re]; exact hmaj x hx a
  obtain ⟨hUc, hUd, hUb⟩ := U_props 𝒟 g (SymplecticTransfer.eA n K) hμ (hb 0 ⟨le_rfl, by linarith⟩) (hb ς ⟨by linarith, le_rfl⟩)
  obtain ⟨K1, S1⟩ := strip (U := fun _ => 1) h0 hQ hR hL hLb continuousOn_const (differentiableOn_const 1)
    ⟨1, fun s _ _ => by simp⟩ ς (by linarith)
  have hint : Integrable fun t : ℝ => (fun s : ℂ => (s - s0)⁻¹ * Q s * L s) ((ς : ℂ) + t * I) := by
    simpa using S1.line_int le_rfl le_rfl
  have hA' : (A : ℂ) ≠ 0 := ofReal_ne_zero.2 hA.ne'
  refine mellin_eq_zero_of_frequently_le_norm (fun s => (A : ℂ) ^ s * Q s) L _ (fun u => 𝒟.c (SymplecticTransfer.eA n K) g u) (ς - 2) ς s0 (by linarith)
    (by linarith) h0 h1 ((differentiable_id.const_cpow (Or.inl hA')).mul hQ)
    (mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hA']; exact Complex.exp_ne_zero _) hQ0)
    (rapid_mul hA (by linarith) hR) hL hL0 hLb hM hUc hUd hUb (fun u hu => ?_) ?_
  · rw [c_eq 𝒟 g hA hk rfl hint hμ (fun a => hb ς ⟨by linarith, le_rfl⟩ a) hne hu]
    congr 1; funext s; ring
  · obtain ⟨C, hC1, hC2⟩ := h56
    exact ⟨C, hC1, fun u hu => by rw [show ς - 2 - ς = (-2 : ℝ) by ring]; exact hC2 u hu⟩

end NonvanishingMellinArgument
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology Complex MeasureTheory CellEstimates.ExpPolynomialsAndLatticeHeights
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
namespace NonvanishingMellinArgument
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
variable {P : LocalFunctionSpaces S n} {𝒢 : SemilocalUnitaryGroup S n} {b0 b1 ς κ : ℝ}

theorem pt2 {d s0 : ℝ} (hd : 0 < d) :
    ((d ^ (1 + n / 2 : ℝ) : ℝ) : ℂ) * ((d : ℝ) : ℂ) ^ (s0 : ℂ) = (d : ℂ) ^ ((s0 : ℂ) + 1 + (n : ℂ) / 2) := by
  rw [Complex.ofReal_cpow hd.le, ← Complex.cpow_add _ _ (by exact_mod_cast hd.ne')]
  congr 1; push_cast; ring

theorem term_cpow_eq_leviSeriesTerm {k : ℝ → ℂ} (pk : KernelIdentityFamily P 𝒢 b0 b1 ς κ k) {ξ : GLFiniteAdeles K n → ℂ} (𝒟 : Data 𝒢 b0 b1 ς κ)
    (hw : 𝒟.wA = pk.w) (hW : 𝒟.W = fun a => ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ a).2) (s0 : ℝ) (a : GLAdeles K n) (γ : GL (Fin n) K) :
    term S (fun a => pk.w (pk.mA a * pk.g₀)) (fun x => (x : ℂ) ^ (s0 : ℂ)) ξ a 1 γ =
      uA 𝒟 (pk.mA a * pk.g₀) s0 γ := by
  have h := pt2 (n := n) (s0 := s0) (dS_rational_pos (S := S) γ)
  simp only [term, uA, hw, hW, map_mul, pk.leviMapRational, mul_assoc, one_mul]
  linear_combination (pk.w (𝒢.ρ (𝒢.mm γ) * (pk.mA a * pk.g₀)) * ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ).2) * h

theorem nonvanishing_of_mellin_bounds (hn : 1 ≤ n) (hP : LocFam P) (h58 : WhittakerCoefficientFormula) (hς : 2 ≤ ς) (hCj : CjS S)
    (h56 : ∀ 𝒟 : Data 𝒢 b0 b1 ς κ, ∀ g, ∃ C : ℝ, (∀ u > 0, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ ς) ∧
      ∀ u ≥ 1, ‖𝒟.c (SymplecticTransfer.eA n K) g u‖ ≤ C * u ^ (-2 : ℝ))
    (hU : ∀ χ w W Rep, CjS S → 𝒢.W2 χ κ w → W1 𝒢 b1 W → IsReps Rep → ∀ g₀, ∃ U ∈ nhds g₀,
      ∃ μ : Rep (SymplecticTransfer.eA n K) → ℝ, Summable μ ∧ ∀ g ∈ U, ∀ x ∈ Set.Icc 0 ς, ∀ a : Rep (SymplecticTransfer.eA n K),
        ‖w (𝒢.ρ (𝒢.mm a.1) * g)‖ * dS S a.1 ^ (x + 1 + n / 2) * ‖W a.1‖ ≤ μ a)
    {Q L : ℂ → ℂ} {s0 : ℝ} (h0 : 0 ≤ s0) (h1 : s0 < 1 / 2) (hQ : Differentiable ℂ Q) (hQ0 : Q s0 ≠ 0)
    (hR : Rapid Q 0 ς) (hL : DifferentiableOn ℂ L {s | 0 < s.re}) (hL0 : ∀ s : ℂ, 0 < s.re → L s ≠ 0)
    (hLb : ∀ a > 0, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → ‖L s‖ ≤ C)
    (hM : s0 = 0 → ∀ δ > (0 : ℝ), ∃ᶠ x : ℝ in 𝓝[>] 0, x ≤ δ * ‖L x‖)
    (pk : KernelIdentityFamily P 𝒢 b0 b1 ς κ (inverseMellinIntegral ς fun s => (s - s0)⁻¹ * Q s * L s)) : False := by
  apply pk.w_ne
  have h := h58 K S n P hn hP pk.χ (fun a => pk.w (pk.mA a * pk.g₀)) pk.Rep pk.𝔛
    (fun x => (x : ℂ) ^ (s0 : ℂ)) pk.whittakerDataTranslate pk.hRep pk.span (by simp) (fun ξ hξ => ?_)
  · simpa using h
  obtain ⟨𝒟, A, hA, -, hw, hk, hW, hR', hW1⟩ := pk.dat ξ hξ
  simp only [term_cpow_eq_leviSeriesTerm pk 𝒟 hw hW s0]
  rw [← hR']
  refine ⟨⟨fun a => ∑' γ : 𝒟.Rep (SymplecticTransfer.eA n K), ‖uA 𝒟 (pk.mA a * pk.g₀) s0 γ‖, fun u hu a0 => ?_⟩, fun a => ?_⟩
  · obtain ⟨V, hV, μ, hμ, hb⟩ := hU 𝒟.χ 𝒟.wA 𝒟.W 𝒟.Rep hCj 𝒟.hA hW1 𝒟.hRep (pk.mA a0 * pk.g₀)
    refine ⟨(fun a => pk.mA a * pk.g₀) ⁻¹' V,
      (pk.continuousLeviMap.mul continuous_const).continuousAt.preimage_mem_nhds hV, ?_⟩
    exact tendstoUniformlyOn_tsum hμ (fun γ a ha => by
      rw [norm_norm, norm_leviSeriesTerm, ofReal_re]; exact hb _ ha s0 ⟨h0, by linarith⟩ γ) u hu
  · obtain ⟨V, hV, μ, hμ, hb⟩ := hU 𝒟.χ 𝒟.wA 𝒟.W 𝒟.Rep hCj 𝒟.hA hW1 𝒟.hRep (pk.mA a * pk.g₀)
    exact u_zero 𝒟 _ hA hk hς h0 h1 hQ hQ0 hR hL hL0 hLb hM hμ (hb _ (mem_of_mem_nhds hV)) (h56 𝒟 _)
      (eA_ne_zero_of_one_le hn)

theorem tNv' : TNv := by
  intro h56 hU h58 n d b0 b1 hn hb0 hb1
  obtain ⟨ς1, hς1⟩ := h56 n d b0 b1 hn hb0 hb1
  refine ⟨max ς1 2, fun ς hς => ?_⟩
  have hς2 : 2 ≤ ς := le_trans (le_max_right _ _) hς
  obtain ⟨κ1, hκ1⟩ := hς1 ς (le_trans (le_max_left _ _) hς)
  obtain ⟨κ2, hκ2⟩ := hU n d b1 ς hn hb1 (by linarith)
  refine ⟨max κ1 κ2, fun κ hκ K _ _ _ S 𝒢 hd hCj P Q L s0 hP h0 h1 hQ hQ0 hR hL hL0 hLb hM =>
    ⟨fun pk => ?_⟩⟩
  exact nonvanishing_of_mellin_bounds hn hP h58 hς2 hCj (hκ1 κ (le_trans (le_max_left _ _) hκ) K S 𝒢 hd)
    (hκ2 κ (le_trans (le_max_right _ _) hκ) K S 𝒢 hd) h0 h1 hQ hQ0 hR hL hL0 hLb hM pk

end NonvanishingMellinArgument
end UnitaryConverseTheorem
end
end
section
namespace UnitaryConverseTheorem
theorem tPk : TPk := NonvanishingMellinArgument.tPk'
theorem tNv : TNv := NonvanishingMellinArgument.tNv'
end UnitaryConverseTheorem
end
