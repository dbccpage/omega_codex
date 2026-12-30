import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.OpenCell
import Gln.Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.ComplexMeasures
section
open Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] {n : ℕ}
def Blk (l : ℕ) (h : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, (l ≤ i ∨ l ≤ j) → h i j = (1 : Matrix (Fin n) (Fin n) R) i j
def columnElementaryGL (c : Fin n → R) (q : Fin n) : GL (Fin n) R := toGL (1 + vecMulVec c (Pi.single q 1))
theorem det_one_add_vecMulVec (c d : Fin n → R) : (1 + vecMulVec c d).det = 1 + d ⬝ᵥ c := by
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
theorem columnElementaryGL_val {c : Fin n → R} {q : Fin n} (h : c q = 0) : (columnElementaryGL c q).val = 1 + vecMulVec c (Pi.single q 1) :=
  toGL_val ((Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_one_add_vecMulVec]; simp [h]))
theorem columnElementaryGL_unitriangular {c : Fin n → R} {q : Fin n} (h : ∀ i, q ≤ i → c i = 0) : UniT (columnElementaryGL c q) := fun i j hij => by
  rw [columnElementaryGL_val (h q le_rfl), Matrix.add_apply, vecMulVec_apply]
  by_cases e : j = q
  · rw [h i (e ▸ hij)]; simp
  · simp [e]
theorem superdiagonal_columnElementaryGL {c : Fin n → R} {p q : Fin n} (hq : (q : ℕ) = p + 1) (h : c q = 0) : supA (columnElementaryGL c q).val = c p := by
  rw [columnElementaryGL_val h, superdiagonalSum_fin, Finset.sum_eq_single p, Finset.sum_eq_single q]
  · have : p ≠ q := fun e => by rw [e] at hq; omega
    simp [hq, vecMulVec_apply, this]
  · intro j _ hj; rw [if_neg fun e => hj (Fin.ext (e.trans hq.symm))]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with e
    · have h1 : i ≠ j := fun e' => by rw [e'] at e; omega
      have h2 : j ≠ q := fun e' => hi (Fin.ext (by rw [e'] at e; omega))
      simp [vecMulVec_apply, h1, h2]
    · rfl
  · simp
def trunc (p : Fin n) (y : Fin n → R) : Fin n → R := fun j => if j ≤ p then y j else 0
theorem exists_unitriangular_conj_elementary {h : GL (Fin n) R} {p q : Fin n} (hq : (q : ℕ) = p + 1) (hh : Blk (p + 1) h.val) (y : Fin n → R) :
    ∃ u, UniT u ∧ supA u.val = h.val p ⬝ᵥ y ∧ h * columnElementaryGL (trunc p y) q = u * h := by
  have hc : ∀ i, q ≤ i → (h.val *ᵥ trunc p y) i = 0 := fun i hi => by
    have hi' : (q : ℕ) ≤ i := hi
    show ∑ j, h.val i j * trunc p y j = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases e : j ≤ p
    · have e' : (j : ℕ) ≤ p := e
      rw [hh i j (Or.inl (by omega)), Matrix.one_apply_ne (fun e'' => by rw [e''] at hi'; omega), zero_mul]
    · simp [trunc, e]
  have hqp : ¬ q ≤ p := fun e => by have : (q : ℕ) ≤ p := e; omega
  refine ⟨columnElementaryGL (h.val *ᵥ trunc p y) q, columnElementaryGL_unitriangular hc, ?_, Units.ext ?_⟩
  · rw [superdiagonal_columnElementaryGL hq (hc q le_rfl)]
    show ∑ j, h.val p j * trunc p y j = ∑ j, h.val p j * y j
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases e : j ≤ p
    · simp [trunc, e]
    · have e' : (p : ℕ) < j := not_le.1 e
      rw [hh p j (Or.inr e'), Matrix.one_apply_ne (fun e'' => by rw [e''] at e'; omega)]; simp
  · rw [Units.val_mul, Units.val_mul, columnElementaryGL_val (hc q le_rfl), columnElementaryGL_val (by simp [trunc, hqp]), Matrix.mul_add,
      Matrix.add_mul, mul_vecMulVec, vecMulVec_mul, Matrix.mul_one, Matrix.one_mul]
    congr 2
    funext j
    rw [single_one_vecMul, Matrix.row_apply, hh q j (Or.inl hq.ge), Matrix.one_apply, Pi.single_apply]
    simp [eq_comm]
def gam (p : Fin n) (θ : Fin n → R) : GL (Fin n) R := toGL (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1))
theorem gam_unit {p : Fin n} {θ : Fin n → R} (h : IsUnit (θ p)) :
    IsUnit (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1) : Matrix (Fin n) (Fin n) R) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (by rw [det_one_add_vecMulVec]; simpa using h)
theorem gam_one (p : Fin n) : gam p (Pi.single p (1 : R)) = 1 := by
  rw [gam, sub_self, vecMulVec_zero, add_zero, ← Units.val_one, toGL_coe]
theorem gam_mat_cont (p : Fin n) : Continuous fun θ : Fin n → R =>
    (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1) : Matrix (Fin n) (Fin n) R) :=
  continuous_const.add (continuous_const.matrix_vecMulVec (continuous_id.sub continuous_const))
theorem gam_contAt {p : Fin n} {θ : Fin n → R} (h : IsUnit (θ p)) : ContinuousAt (gam p) θ :=
  ContinuousAt.comp (f := fun θ : Fin n → R => (1 + vecMulVec (Pi.single p 1) (θ - Pi.single p 1) :
    Matrix (Fin n) (Fin n) R)) (toGL_contAt (gam_unit h)) (gam_mat_cont p).continuousAt
theorem toGL_meas [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → Matrix (Fin n) (Fin n) R} (hf : Continuous f) :
    Measurable fun x => toGL (f x) := by
  classical
  have := ContinuousOn.measurable_piecewise (s := {x | IsUnit (f x)}) (f := fun x => toGL (f x)) (g := fun _ => 1)
    (fun x hx => ((toGL_contAt hx).comp hf.continuousAt).continuousWithinAt) continuousOn_const
    (unit_open.preimage hf).measurableSet
  convert this using 2 with x
  by_cases h : IsUnit (f x) <;> simp [Set.piecewise, h, toGL_not]
theorem dec {h : GL (Fin n) R} {p : Fin n} (hh : Blk (p + 1) h.val) (hu : IsUnit (h.val p p)) :
    ∃ u h' : GL (Fin n) R, UniT u ∧ Blk p h'.val ∧ h = u * h' * gam p (h.val p) := by
  obtain ⟨t, ht⟩ := hu
  let c : Fin n → R := fun i => if i < p then h.val i p * (t⁻¹).val else 0
  let M : Matrix (Fin n) (Fin n) R := of fun i j => if i = p then Pi.single (M := fun _ => R) p 1 j else h.val i j - c i * h.val p j
  have hc : ∀ i, p ≤ i → c i = 0 := fun i hi => if_neg (not_lt.2 hi)
  have hM : Blk p M := fun i j hij => by
    by_cases e : i = p
    · subst e; simp [M, Matrix.one_apply, Pi.single_apply, eq_comm]
    simp only [M, of_apply, if_neg e]
    rcases lt_or_gt_of_ne e with l | l
    · have l' : (i : ℕ) < p := l
      have hj : (p : ℕ) ≤ j := by omega
      rcases eq_or_lt_of_le hj with e' | e'
      · obtain rfl : p = j := Fin.ext e'
        simp [c, l, ← ht, mul_assoc, Matrix.one_apply_ne e]
      · rw [hh i j (Or.inr e'), hh p j (Or.inr e'), Matrix.one_apply_ne (i := p) (fun e'' => by rw [e''] at e'; omega)]
        simp
    · rw [hc i l.le, hh i j (Or.inl l)]; simp
  have hMp : M *ᵥ Pi.single p 1 = Pi.single p 1 := by
    funext i
    rw [mulVec_single_one, Matrix.col_apply, hM i p (Or.inr le_rfl), Matrix.one_apply, Pi.single_apply]
  have key : (columnElementaryGL c p).val * M * (gam p (h.val p)).val = h.val := by
    rw [gam, toGL_val (gam_unit ⟨t, ht⟩), columnElementaryGL_val (hc p le_rfl), Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one,
      mul_vecMulVec, hMp, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, single_one_vecMul]
    ext i j
    by_cases e : i = p
    · subst e; simp [M, vecMulVec_apply, hc i le_rfl]
    · simp [M, vecMulVec_apply, e]
  refine ⟨columnElementaryGL c p, (columnElementaryGL c p)⁻¹ * h * (gam p (h.val p))⁻¹, columnElementaryGL_unitriangular hc, ?_, by group⟩
  have : ((columnElementaryGL c p)⁻¹ * h * (gam p (h.val p))⁻¹).val = M := by
    rw [Units.val_mul, Units.val_mul]
    conv_lhs => enter [1, 2]; rw [← key]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
  rwa [this]
section
variable {A : Type} [CommRing A]
def sc (n : ℕ) (ε : Aˣ) : GL (Fin n) A := dg fun _ => ε
theorem sc_val (ε : Aˣ) : (sc n ε).val = ε.val • (1 : Matrix (Fin n) (Fin n) A) := by
  rw [sc, diagonalGL_val, smul_one_eq_diagonal]
theorem sc_comm (ε : Aˣ) (a : GL (Fin n) A) : sc n ε * a = a * sc n ε := Units.ext (by simp [sc_val])
theorem sc_mul (ε ε' : Aˣ) : sc n (ε * ε') = sc n ε * sc n ε' := diagonalGL_mul₂ (fun _ => ε) fun _ => ε'
theorem sc_one : sc n (1 : Aˣ) = 1 := Units.ext (by simp [sc_val])
theorem siegelLevi_scalar_val {ε : Aˣ} (h : ε * ε = 1) : (mS (sc n ε)).val = ε.val • (1 : Mat n A) := by
  have : (sc n ε)⁻¹ = sc n ε := inv_eq_of_mul_eq_one_left (by rw [← sc_mul, h, sc_one])
  rw [siegelLevi_val, this, sc_val, ← fromBlocks_one, fromBlocks_smul]; simp
theorem siegelLevi_scalar_comm {ε : Aˣ} (h : ε * ε = 1) (g : Sp n A) : mS (sc n ε) * g = g * mS (sc n ε) :=
  Subtype.ext (by simp [siegelLevi_scalar_val h])
abbrev Zs (A : Type) [CommRing A] := rootsOfUnity 2 A
theorem sign_mul_self_eq_one (ε : Zs A) : ε.1 * ε.1 = 1 := by have := ε.2; rwa [mem_rootsOfUnity, sq] at this
def centralSign (n : ℕ) (ε : Zs A) : Sp n A := mS (sc n ε.1)
theorem centralSign_mul (ε ε' : Zs A) : centralSign n (ε * ε') = centralSign n ε * centralSign n ε' := by simp [centralSign, sc_mul, siegelLevi_mul]
theorem centralSign_comm₂ (ε : Zs A) (g) : centralSign n ε * g = g * centralSign n ε := siegelLevi_scalar_comm (sign_mul_self_eq_one ε) g
theorem centralSign_one : centralSign n (1 : Zs A) = 1 := by rw [centralSign, OneMemClass.coe_one, sc_one]; exact siegelLeviHom₂.map_one
end
theorem read_row {u h : GL (Fin n) R} {ε : Rˣ} (b : Sym n R) {p z : Fin n} (hz : (z : ℕ) + 1 = n) (hpz : (p : ℕ) < z)
    (hu : UniT u) (hε : ε * ε = 1) (hh : Blk (p + 1) h.val) :
    trunc p (fun j => (nS b * mS (u * sc n ε * h)).val (.inl p) (.inl j) *
      (nS b * mS (u * sc n ε * h)).val (.inl z) (.inl z)) = h.val p := by
  have e : ∀ i j, (nS b * mS (u * sc n ε * h)).val (.inl i) (.inl j) = ε.val * (u.val * h.val) i j := fun i j => by
    rw [siegelUnipotent_mul_siegelLevi, siegelLevi_mul_siegelUnipotent_val, fromBlocks_apply₁₁]; simp [sc_val]
  have r : ∀ i j : Fin n, (∀ k, i < k → h.val k j = 0) → (u.val * h.val) i j = h.val i j := fun i j hk => by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu i i le_rfl]; simp
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with l | l
      · rw [hu i k l.le, Matrix.one_apply_ne hki.symm, zero_mul]
      · rw [hk k l, mul_zero]
    · simp
  funext j
  by_cases hj : j ≤ p
  · have hj' : (j : ℕ) ≤ p := hj
    simp only [trunc, if_pos hj, e]
    rw [r p j fun k hk => ?_, r z z fun k hk => ?_, hh z z (Or.inl hpz), Matrix.one_apply_eq, mul_one, mul_right_comm,
      ← Units.val_mul, hε]; simp
    · have : (z : ℕ) < k := hk
      omega
    · have : (p : ℕ) < k := hk
      rw [hh k j (Or.inl this), Matrix.one_apply_ne (fun e => by rw [e] at this; omega)]
  · have : (p : ℕ) < j := not_le.1 hj
    rw [hh p j (Or.inr this), Matrix.one_apply_ne (fun e => by rw [e] at this; omega)]; simp [trunc, hj]
end SymplecticTransfer.E5
end
end
section
open Matrix Filter Topology MeasureTheory BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R] {n : ℕ}
structure Chr (R : Type) [NormedCommRing R] where
  f : R → ℂ
  add : ∀ s t, f (s + t) = f s * f t
  norm : ∀ t, ‖f t‖ = 1
  cont : Continuous f
  nd : ∀ t ≠ 0, ∃ y, f (t * y) ≠ 1
  hf : R
  two : hf * 2 = 1
variable (ψ : Chr R)
theorem Chr.ne (t : R) : ψ.f t ≠ 0 := norm_ne_zero_iff.1 (by rw [ψ.norm]; exact one_ne_zero)
theorem Chr.zero : ψ.f 0 = 1 := mul_left_cancel₀ (ψ.ne 0) (by rw [← ψ.add]; simp)
theorem Chr.neg (t : R) : ψ.f (-t) = (ψ.f t)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← ψ.add]; simp [ψ.zero])
def Chr.ch {κ : Type} [Fintype κ] (y : κ → R) : (κ → R) →ᵇ ℂ :=
  ofNormedAddCommGroup (fun θ => (ψ.f (θ ⬝ᵥ y))⁻¹)
    ((ψ.cont.comp (continuous_id.dotProduct continuous_const)).inv₀ fun _ => ψ.ne _) 1 fun θ => by simp [ψ.norm]
theorem refine_ψ {X κ : Type} [Fintype κ] {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    (h𝒜 : 𝒜 ≤ mX) {a : X → ℂ} (ha : Integrable a μ) {θ : X → κ → R} (hθ : Measurable θ)
    (h : ∀ y, Van 𝒜 μ fun x => a x * (ψ.f (θ x ⬝ᵥ y))⁻¹) :
    Van (𝒜 ⊔ MeasurableSpace.comap θ inferInstance) μ a := by
  classical
  refine vanishing_sup_comap_of_characters h𝒜 ha hθ ψ.ch (by ext θ; simp [Chr.ch, ψ.zero]) (fun s t => ?_) (fun t => ?_) (fun x x' hx => ?_) h
  · ext θ; simp [Chr.ch, ψ.add, mul_comm]
  · ext θ; simp [Chr.ch, ψ.neg]; rw [← Complex.inv_eq_conj (ψ.norm _), inv_inv]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    obtain ⟨y, hy⟩ := ψ.nd _ (sub_ne_zero.2 hi)
    refine ⟨Pi.single i y, fun e => hy ?_⟩
    simp only [Chr.ch, coe_ofNormedAddCommGroup, dotProduct_single, _root_.inv_inj] at e
    rw [sub_mul, sub_eq_add_neg, ψ.add, ψ.neg, e, mul_inv_cancel₀ (ψ.ne _)]
theorem Van.shrink {X : Type} {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} (h𝒜 : 𝒜 ≤ mX)
    {a : X → ℂ} {O O' : Set X} (h : Van 𝒜 (μ.restrict O) a) (hO : MeasurableSet[𝒜] O') :
    Van 𝒜 (μ.restrict (O' ∩ O)) a := fun E hE => by
  rw [← Measure.restrict_restrict (h𝒜 _ hO), Measure.restrict_restrict (h𝒜 _ hE)]
  exact h _ (hE.inter hO)
theorem Van.congr {X : Type} {𝒜 : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
    {a a' : X → ℂ} {O : Set X} (h : Van 𝒜 (μ.restrict O) a) (hO : MeasurableSet O) (e : ∀ x ∈ O, a x = a' x) :
    Van 𝒜 (μ.restrict O) a' := fun E hE => by
  rw [← h E hE]
  exact integral_congr_ae (ae_restrict_of_ae ((ae_restrict_mem hO).mono fun x hx => (e x hx).symm))
structure SubSigmaAlgebra (X : Type) [mX : MeasurableSpace X] where
  m : MeasurableSpace X
  le : m ≤ mX
def SubSigmaAlgebra.adj {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (𝒜 : SubSigmaAlgebra X) {θ : X → Y} (h : Measurable θ) : SubSigmaAlgebra X :=
  ⟨𝒜.m ⊔ MeasurableSpace.comap θ inferInstance, sup_le 𝒜.le h.comap_le⟩
theorem SubSigmaAlgebra.adj_new {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (𝒜 : SubSigmaAlgebra X) {θ : X → Y} (h : Measurable θ) :
    Measurable[(𝒜.adj h).m] θ := (comap_measurable θ).mono le_sup_right le_rfl
theorem SubSigmaAlgebra.measurable_adj_of_measurable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (𝒜 : SubSigmaAlgebra X) {θ : X → Y}
    (h : Measurable θ) {s : X → Z} (hs : Measurable[𝒜.m] s) : Measurable[(𝒜.adj h).m] s := hs.mono le_sup_left le_rfl
structure IsBoundedWhittaker (W : Sp n R → ℂ) : Prop where
  cont : Continuous W
  bd : ∃ C, ∀ g, ‖W g‖ ≤ C
  m : ∀ u g, UniT u → W (mS u * g) = (ψ.f (supA u.val))⁻¹ * W g
  n : ∀ b g, W (nS b * g) = (ψ.f ((eA n R ᵥ* b.1) ⬝ᵥ eA n R * ψ.hf))⁻¹ * W g
variable {ψ} {W : Sp n R → ℂ} {μ : Measure (Sp n R)} {ι : Type} {a : ι → Sp n R → ℂ}
theorem IsBoundedWhittaker.int (hW : IsBoundedWhittaker ψ W) {a : Sp n R → ℂ} (ha : Integrable a μ) (g) : Integrable (fun x => a x * W (x * g)) μ :=
  let ⟨_, hC⟩ := hW.bd
  int_bdd ha (hW.cont.comp (continuous_mul_const g)).aestronglyMeasurable fun _ => hC _
theorem step (hW : IsBoundedWhittaker ψ W) (𝒜 : SubSigmaAlgebra (Sp n R)) {a : Sp n R → ℂ} {O : Set (Sp n R)}
    (hO : MeasurableSet O) (ha : Integrable a μ) (h : ∀ g, Van 𝒜.m (μ.restrict O) fun x => a x * W (x * g))
    {κ : Type} [Fintype κ] {θ : Sp n R → κ → R} (hθ : Measurable θ) (δ : (κ → R) → Sp n R → Sp n R)
    (hδ : ∀ y, Measurable[𝒜.m] (δ y))
    (e : ∀ y g, ∀ x ∈ O, W (x * δ y x * g) = (ψ.f (θ x ⬝ᵥ y))⁻¹ * W (x * g)) (g) :
    Van (𝒜.adj hθ).m (μ.restrict O) fun x => a x * W (x * g) := by
  obtain ⟨C, hC⟩ := hW.bd
  refine refine_ψ ψ 𝒜.le (hW.int ha g).restrict hθ fun y => ?_
  have := upgrade 𝒜.le (μ := μ.restrict O) (K := fun x t => a x * W (x * t)) (ha.norm.mul_const C).restrict
    (fun x t => by rw [norm_mul]; gcongr; exact hC _)
    (fun x => continuous_const.mul (hW.cont.comp (continuous_const_mul x))) (fun t => (hW.int ha t).restrict.1) h
    (γ := fun x => δ y x * g) ((measurable_mul_const g).comp (hδ y))
  refine this.congr hO fun x hx => ?_
  rw [← mul_assoc, e y g x hx]; ring
variable (W μ a) in
def Inv (l : ℕ) : Prop := ∃ (𝒜 : SubSigmaAlgebra (Sp n R)) (O : Set (Sp n R)) (s : Sp n R → Sp n R),
  MeasurableSet O ∧ O ∈ 𝓝 (wSp n R) ∧ Measurable[𝒜.m] s ∧ ContinuousAt s (wSp n R) ∧
  s (wSp n R) = wSp n R ∧ (∀ i g, Van 𝒜.m (μ.restrict O) fun x => a i x * W (x * g)) ∧
  ∀ x ∈ O, ∃ (b : Sym n R) (u h : GL (Fin n) R) (ε : Rˣ), UniT u ∧ ε * ε = 1 ∧ Blk l h.val ∧
    x = nS b * mS (u * sc n ε * h) * s x
theorem sec_meas {X : Type} [MeasurableSpace X] {θ : X → Fin n → R} {s : X → Sp n R} (p : Fin n)
    (hθ : Measurable θ) (hs : Measurable s) : Measurable fun x => mS (gam p (θ x)) * s x :=
  (continuous_siegelLevi₂.measurable.comp ((toGL_meas (gam_mat_cont p)).comp hθ)).mul hs
theorem conj_meas {X : Type} [MeasurableSpace X] {s : X → Sp n R} (t : Sp n R)
    (hs : Measurable s) : Measurable fun x => (s x)⁻¹ * t * s x := (hs.inv.mul_const t).mul hs
theorem exists_T {p z : Fin n} (hz : (z : ℕ) + 1 = n) (hp : (p : ℕ) < z) : ∃ T : Sp n R → Fin n → R,
    Continuous T ∧ T 1 = Pi.single p 1 ∧ ∀ (b : Sym n R) (u h : GL (Fin n) R) (ε : Rˣ), UniT u → ε * ε = 1 →
      Blk (p + 1) h.val → T (nS b * mS (u * sc n ε * h)) = h.val p := by
  refine ⟨fun A => trunc p fun j => A.val (.inl p) (.inl j) * A.val (.inl z) (.inl z), continuous_pi fun j => ?_, ?_,
    fun b u h ε hu hε hh => read_row b hz hp hu hε hh⟩
  · by_cases e : j ≤ p
    · simp only [trunc, if_pos e]; exact (continuous_symplectic_entry _ _).mul (continuous_symplectic_entry _ _)
    · simp only [trunc, if_neg e]; exact continuous_const
  · funext j
    simp only [trunc, OneMemClass.coe_one, Matrix.one_apply, Pi.single_apply]
    by_cases e : j = p
    · simp [e]
    · simp [e, Ne.symm e]
theorem sc_left (ε : Rˣ) (a b : GL (Fin n) R) : sc n ε * (a * b) = a * (sc n ε * b) := by
  rw [← mul_assoc, sc_comm, mul_assoc]
theorem whittaker_mul_columnElementaryGL (hW : IsBoundedWhittaker ψ W) {p q : Fin n} (hq : (q : ℕ) = p + 1) {b : Sym n R} {u h : GL (Fin n) R} {ε : Rˣ}
    (hu : UniT u) (hh : Blk (p + 1) h.val) (y : Fin n → R) (t g : Sp n R) :
    W (nS b * mS (u * sc n ε * h) * t * (t⁻¹ * mS (columnElementaryGL (trunc p y) q) * t) * g) =
      (ψ.f (h.val p ⬝ᵥ y))⁻¹ * W (nS b * mS (u * sc n ε * h) * t * g) := by
  obtain ⟨u', hu', su, e'⟩ := exists_unitriangular_conj_elementary hq hh y
  have : u * sc n ε * h * columnElementaryGL (trunc p y) q = u * (u' * (sc n ε * h)) := by
    rw [mul_assoc, mul_assoc, e', sc_left]
  calc _ = W (nS b * (mS (u * sc n ε * h * columnElementaryGL (trunc p y) q) * (t * g))) := by congr 1; simp only [siegelLevi_mul]; group
    _ = _ := by
      rw [this, ← su]
      simp only [siegelLevi_mul, mul_assoc, hW.n, hW.m _ _ hu, hW.m _ _ hu']; ring
theorem exists_siegelLevi_block_decomposition {p : Fin n} {u h : GL (Fin n) R} (ε : Rˣ) (hu : UniT u) (hh : Blk (p + 1) h.val)
    (hx : IsUnit (h.val p p)) : ∃ u' h' : GL (Fin n) R, UniT u' ∧ Blk p h'.val ∧
      mS (u * sc n ε * h) = mS (u' * sc n ε * h') * mS (gam p (h.val p)) := by
  obtain ⟨u', h', hu', hh', e'⟩ := dec hh hx
  refine ⟨u * u', h', hu.mul hu', hh', ?_⟩
  rw [← siegelLevi_mul]; congr 1
  conv_lhs => rw [e']
  simp only [mul_assoc]; rw [sc_left ε u']
theorem SubSigmaAlgebra.sec (𝒜 : SubSigmaAlgebra (Sp n R)) {θ : Sp n R → Fin n → R} {s : Sp n R → Sp n R} (p : Fin n)
    (hθ : Measurable[𝒜.m] θ) (hs : Measurable[𝒜.m] s) : Measurable[𝒜.m] fun x => mS (gam p (θ x)) * s x :=
  @sec_meas R _ _ _ _ _ n _ 𝒜.m _ _ p hθ hs
theorem SubSigmaAlgebra.conj (𝒜 : SubSigmaAlgebra (Sp n R)) {s : Sp n R → Sp n R} (t : Sp n R)
    (hs : Measurable[𝒜.m] s) : Measurable[𝒜.m] fun x => (s x)⁻¹ * t * s x :=
  @conj_meas R _ _ _ _ _ n _ 𝒜.m _ t hs
theorem SubSigmaAlgebra.comp {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] (𝒜 : SubSigmaAlgebra X) {θ : X → Y}
    {f : Y → Z} (hf : Measurable f) (h : Measurable[𝒜.m] θ) : Measurable[𝒜.m] fun x => f (θ x) := hf.comp h
theorem sec_cont {θ : Sp n R → Fin n → R} {s : Sp n R → Sp n R} {p : Fin n} {w : Sp n R} (cθ : ContinuousAt θ w)
    (cs : ContinuousAt s w) (θw : θ w = Pi.single p 1) : ContinuousAt (fun x => mS (gam p (θ x)) * s x) w :=
  (continuous_siegelLevi₂.continuousAt.comp (ContinuousAt.comp (f := θ) (gam_contAt (by simp [θw])) cθ)).mul cs
end SymplecticTransfer.E5
end
end
section
open Matrix Filter Topology MeasureTheory BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R] {n : ℕ} {ψ : Chr R} {W : Sp n R → ℂ} {μ : Measure (Sp n R)} {ι : Type} {a : ι → Sp n R → ℂ}
theorem unit_nhds {X : Type} [TopologicalSpace X] {f : X → R} {w : X} (h : ContinuousAt f w) (hu : IsUnit (f w)) :
    {x | IsUnit (f x)} ∈ 𝓝 w := h.preimage_mem_nhds (Units.isOpen.mem_nhds hu)
theorem inv_step (hW : IsBoundedWhittaker ψ W) (ha : ∀ i, Integrable (a i) μ) {p z : Fin n} (hz : (z : ℕ) + 1 = n)
    (hp : (p : ℕ) < z) (H : Inv W μ a (p + 1)) : Inv W μ a p := by
  obtain ⟨𝒜, O, s, hO, hOw, hs, cs, sw, hV, hd⟩ := H
  obtain ⟨T, hT, T1, hr⟩ := exists_T (R := R) hz hp
  obtain ⟨θ, hθ, cθ, θw, rd⟩ : ∃ θ : Sp n R → Fin n → R, Measurable θ ∧ ContinuousAt θ (wSp n R) ∧
      θ (wSp n R) = Pi.single p 1 ∧ ∀ (x : Sp n R) (b : Sym n R) (u h : GL (Fin n) R) (ε : Rˣ), UniT u → ε * ε = 1 → Blk (p + 1) h.val →
        x = nS b * mS (u * sc n ε * h) * s x → θ x = h.val p := by
    have hs' : Measurable s := hs.mono 𝒜.le le_rfl
    have h1 : Measurable fun x => x * (s x)⁻¹ := measurable_id.mul hs'.inv
    have h2 : ContinuousAt (fun x => x * (s x)⁻¹) (wSp n R) := continuousAt_id.mul cs.inv
    refine ⟨fun x => T (x * (s x)⁻¹), hT.measurable.comp h1, hT.continuousAt.comp h2,
      by simp only [sw, mul_inv_cancel, T1], fun x b u h ε hu hε hh e => ?_⟩
    rw [← hr b u h ε hu hε hh, eq_mul_inv_iff_mul_eq.2 e.symm]
  obtain ⟨q, hq⟩ : ∃ q : Fin n, (q : ℕ) = p + 1 := ⟨⟨p + 1, by omega⟩, rfl⟩
  have mO : MeasurableSet[(𝒜.adj hθ).m] {x | IsUnit (θ x p)} :=
    (SubSigmaAlgebra.comp _ (measurable_pi_apply p) (𝒜.adj_new hθ)) Units.isOpen.measurableSet
  refine ⟨𝒜.adj hθ, {x | IsUnit (θ x p)} ∩ O, fun x => mS (gam p (θ x)) * s x, (SubSigmaAlgebra.le _ _ mO).inter hO,
    inter_mem ?_ hOw, SubSigmaAlgebra.sec _ p (𝒜.adj_new hθ) (𝒜.measurable_adj_of_measurable hθ hs), sec_cont cθ cs θw, ?_, fun i g => ?_, ?_⟩
  · have : ContinuousAt (fun x => θ x p) (wSp n R) := (continuous_apply p).continuousAt.comp cθ
    exact unit_nhds this (by rw [θw]; simp)
  · show mS (gam p (θ (wSp n R))) * s (wSp n R) = wSp n R
    rw [θw, gam_one, sw, show mS (1 : GL (Fin n) R) = 1 from siegelLeviHom₂.map_one, one_mul]
  · refine Van.shrink (SubSigmaAlgebra.le _) (step hW 𝒜 hO (ha i) (hV i) hθ
      (fun y x => (s x)⁻¹ * mS (columnElementaryGL (trunc p y) q) * s x)
      (fun y => 𝒜.conj (mS (columnElementaryGL (trunc p y) q)) hs) (fun y g x hx => ?_) g) mO
    obtain ⟨b, u, h, ε, hu, hε, hh, e⟩ := hd x hx
    have := whittaker_mul_columnElementaryGL hW (b := b) (ε := ε) hq hu hh y (s x) g
    rwa [← e, ← rd x b u h ε hu hε hh e] at this
  · rintro x ⟨hx', hx⟩
    obtain ⟨b, u, h, ε, hu, hε, hh, e⟩ := hd x hx
    have r := rd x b u h ε hu hε hh e
    obtain ⟨u', h', hu', hh', e'⟩ := exists_siegelLevi_block_decomposition ε hu hh (by rw [← r]; exact hx')
    refine ⟨b, u', h', ε, hu', hε, hh', e.trans ?_⟩
    rw [e']; simp only [r, mul_assoc]
theorem exists_measurable_inv_sqrt : ∃ (B : Set R) (ρ : R → R), IsUnit (2 : R) → B ∈ 𝓝 1 ∧ MeasurableSet ((fun t => t * t) '' B) ∧
    Measurable ρ ∧ ∀ t ∈ B, ρ (t * t) * t = 1 := by
  by_cases h2 : IsUnit (2 : R)
  swap
  · exact ⟨∅, id, fun h => (h2 h).elim⟩
  have h : {p : R × R | IsUnit (p.1 + p.2) ∧ IsUnit p.1} ∈ 𝓝 (1, 1) := by
    refine IsOpen.mem_nhds ((Units.isOpen.preimage (by fun_prop)).inter (Units.isOpen.preimage continuous_fst)) ?_
    exact ⟨by simpa [one_add_one_eq_two] using h2, isUnit_one⟩
  obtain ⟨U, hU, V, hV, h⟩ := mem_nhds_prod_iff.1 h
  obtain ⟨B, hB, ho, h1⟩ := mem_nhds_iff.1 (inter_mem hU hV)
  have hu : ∀ t ∈ B, ∀ t' ∈ B, IsUnit (t + t') ∧ IsUnit t := fun t ht t' ht' => h (a := (t, t')) ⟨(hB ht).1, (hB ht').2⟩
  have he : MeasurableEmbedding (B.domRestrict fun t : R => t * t) :=
    ContinuousOn.measurableEmbedding ho.measurableSet (by fun_prop) fun t ht t' ht' e => by
      have : (t + t') * (t - t') = 0 := by linear_combination e
      exact sub_eq_zero.1 ((hu t ht t' ht').1.mul_right_eq_zero.1 this)
  have hc : Continuous fun t : B => Ring.inverse t.1 := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨u, hu⟩ := (hu t t.2 t t.2).2
    exact ContinuousAt.comp (f := fun t : B => t.1) (hu ▸ NormedRing.inverse_continuousAt u) continuous_subtype_val.continuousAt
  obtain ⟨ρ, hρ, e⟩ := he.exists_measurable_extend hc.measurable fun _ => ⟨0⟩
  refine ⟨B, ρ, fun _ => ⟨ho.mem_nhds h1, ?_, hρ, fun t ht => ?_⟩⟩
  · simpa using he.measurableSet_range
  · have := congrFun e ⟨t, ht⟩
    simp only [Function.comp, Set.domRestrict_apply] at this
    rw [this, Ring.inverse_mul_cancel _ (hu t ht t ht).2]
def cellCoordinates₃ (x : Sp n R) : Fin n × Fin n → R := fun p => piC x p.1 p.2
theorem measurable_pC : Measurable (cellCoordinates₃ : Sp n R → _) := by
  classical
  have h : ContinuousOn cellCoordinates₃ (Cell n R) := continuousOn_pi.2 fun p =>
    ((continuous_id.matrix_elem p.1 p.2).comp_continuousOn continuousOn_openCellCoordinate)
  have := ContinuousOn.measurable_piecewise (s := Cell n R) (f := cellCoordinates₃) (g := fun _ => 0) h continuousOn_const
    Cell_open.measurableSet
  convert this using 1
  funext x
  by_cases hx : x ∈ Cell n R
  · simp [hx]
  · have : (x.val.toBlocks₂₁)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ fun h => hx ((Matrix.isUnit_iff_isUnit_det _).2 h)
    funext p; simp [hx, cellCoordinates₃, piC, this]
def symmetrization (c : R) (y : Fin n × Fin n → R) : Sym n R := ⟨of fun i j => c * (y (i, j) + y (j, i)), by
  ext i j; simp [add_comm]⟩
theorem continuous_symz (c : R) : Continuous (symmetrization (n := n) c) :=
  Continuous.subtype_mk (continuous_matrix fun i j => by simp only [of_apply]; fun_prop) _
def s0 (ψ : Chr R) (x : Sp n R) : Sp n R := wSp n R * nS (symmetrization ψ.hf (cellCoordinates₃ x))
theorem s0_dec {x : Sp n R} (hx : x ∈ Cell n R) : ∃ b : Sym n R, x = nS b * mS (openCellLeviPart x) * s0 ψ x := by
  obtain ⟨b, β, h, e⟩ := cell_dec hx
  have : symmetrization ψ.hf (cellCoordinates₃ x) = β := Subtype.ext (by
    ext i j
    have : β.1 j i = β.1 i j := congrFun (congrFun β.2 i) j
    simp only [symmetrization, cellCoordinates₃, of_apply, ← h, this]; linear_combination β.1 i j * ψ.two)
  exact ⟨_, by rw [s0, this, ← siegelLevi_mul_siegelUnipotent]; exact e⟩
theorem s0_w : s0 ψ (wSp n R) = wSp n R := by
  have : symmetrization ψ.hf (cellCoordinates₃ (wSp n R)) = 0 := Subtype.ext (by ext i j; simp [symmetrization, cellCoordinates₃, openCellCoordinate_weyl])
  rw [s0, this]; simp
theorem s0_cont : ContinuousAt (s0 ψ) (wSp n R) := by
  have h : ContinuousAt cellCoordinates₃ (wSp n R) := continuousAt_pi.2 fun p =>
    ((continuous_id.matrix_elem p.1 p.2).continuousAt.comp (continuousOn_openCellCoordinate.continuousAt (Cell_open.mem_nhds w_mem)))
  exact continuousAt_const.mul ((continuous_siegelUnipotent.comp (continuous_symz _)).continuousAt.comp h)
theorem eA_eq_single_last {z : Fin n} (hz : (z : ℕ) + 1 = n) : eA n R = Pi.single z 1 := by
  funext i
  by_cases e : i = z
  · simp [eA, e, hz]
  · have : ¬ (i : ℕ) + 1 = n := fun h => e (Fin.ext (by omega))
    simp [eA, e, this]
theorem whittaker_mul_siegelUnipotent_symmetrization (hW : IsBoundedWhittaker ψ W) {z : Fin n} (hz : (z : ℕ) + 1 = n) (b : Sym n R) (h : GL (Fin n) R)
    (y : Fin n × Fin n → R) (t g : Sp n R) : W (nS b * mS h * t * (t⁻¹ * nS (symmetrization 1 y) * t) * g) =
      (ψ.f ((fun p : Fin n × Fin n => h.val z p.1 * h.val z p.2) ⬝ᵥ y))⁻¹ * W (nS b * mS h * t * g) := by
  have : (eA n R ᵥ* (symCongruence h.val (symmetrization 1 y)).1) ⬝ᵥ eA n R * ψ.hf =
      (fun p : Fin n × Fin n => h.val z p.1 * h.val z p.2) ⬝ᵥ y := by
    rw [eA_eq_single_last hz, single_one_vecMul, dotProduct_single_one, Matrix.row_apply]
    simp only [symCongruence, symmetrization, Matrix.mul_apply, of_apply, transpose_apply, dotProduct, Fintype.sum_prod_type, one_mul,
      mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination h.val z i * h.val z j * y (i, j) * ψ.two
  calc _ = W (nS b * (mS h * nS (symmetrization 1 y) * (t * g))) := by congr 1; group
    _ = _ := by rw [siegelLevi_mul_siegelUnipotent, ← this]; simp only [mul_assoc, hW.n]; ring
end SymplecticTransfer.E5
end
end
section
open Matrix Filter Topology MeasureTheory BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R] {n : ℕ} {ψ : Chr R} {W : Sp n R → ℂ} {μ : Measure (Sp n R)} {ι : Type} {a : ι → Sp n R → ℂ}
theorem siegelLevi_one : mS (1 : GL (Fin n) R) = 1 := siegelLeviHom₂.map_one
theorem exists_siegelLevi_signed_block_decomposition {z : Fin n} (hz : (z : ℕ) + 1 = n) (h : GL (Fin n) R) {r t : R} (hr : r * t = 1)
    (ht : t * t = h.val z z * h.val z z) : ∃ (u h' : GL (Fin n) R) (ε : Rˣ), UniT u ∧ ε * ε = 1 ∧ Blk z h'.val ∧
      mS h = mS (u * sc n ε * h') * mS (gam z fun j => r * (h.val z z * h.val z j)) := by
  have e : r * h.val z z * (r * h.val z z) = 1 := by linear_combination (r * t + 1) * hr - r * r * ht
  let ε : Rˣ := ⟨r * h.val z z, r * h.val z z, e, e⟩
  have hε : ε * ε = 1 := Units.ext e
  have row : (sc n ε * h).val z = fun j => r * (h.val z z * h.val z j) := by
    funext j; simp [sc_val, ε, mul_assoc]
  obtain ⟨u, h', hu, hh, e'⟩ := exists_siegelLevi_block_decomposition (p := z) (h := sc n ε * h) ε UniT.one (fun i j hij => by omega) (by
    rw [row]; exact IsUnit.of_mul_eq_one r (by linear_combination (r * t + 1) * hr - r * r * ht))
  refine ⟨u, h', ε, hu, hε, hh, ?_⟩
  rw [← row, ← e', one_mul, ← mul_assoc, ← sc_mul, hε, sc_one, one_mul]
theorem inv_top (hW : IsBoundedWhittaker ψ W) (ha : ∀ i, Integrable (a i) μ) {z : Fin n} (hz : (z : ℕ) + 1 = n) (𝒜 : SubSigmaAlgebra (Sp n R))
    (hπ : Measurable[𝒜.m] cellCoordinates₃) (hV : ∀ i g, Van 𝒜.m (μ.restrict (Cell n R)) fun x => a i x * W (x * g)) :
    Inv W μ a z := by
  obtain ⟨B, ρ, hB⟩ := exists_measurable_inv_sqrt (R := R)
  obtain ⟨B1, Bm, hρ, ρB⟩ := hB (IsUnit.of_mul_eq_one ψ.hf (by rw [mul_comm, ψ.two]))
  have hs : Measurable[𝒜.m] (s0 ψ) :=
    𝒜.comp (f := fun y => wSp n R * nS (symmetrization ψ.hf y))
      (continuous_const.mul (continuous_siegelUnipotent.comp (continuous_symz _))).measurable hπ
  have lm : Measurable (openCellLeviPart : Sp n R → _) := continuous_invTranspose₂.measurable.comp (toGL_meas continuous_toBlocks_lowerLeft.neg)
  have lc : ContinuousAt openCellLeviPart (wSp n R) := continuousOn_openCellLeviPart.continuousAt (Cell_open.mem_nhds w_mem)
  obtain ⟨Q, hQ⟩ : ∃ Q : Sp n R → Fin n × Fin n → R, Q = fun x p => (openCellLeviPart x).val z p.1 * (openCellLeviPart x).val z p.2 := ⟨_, rfl⟩
  have Qm : Measurable Q := hQ ▸ measurable_pi_lambda fun p =>
    ((gl_entry_cont z p.1).measurable.comp lm).mul ((gl_entry_cont z p.2).measurable.comp lm)
  have Qz : ∀ j, Measurable[(𝒜.adj Qm).m] fun x => Q x (z, j) := fun j =>
    SubSigmaAlgebra.comp _ (measurable_pi_apply (z, j)) (𝒜.adj_new Qm)
  obtain ⟨θ, hθ⟩ : ∃ θ : Sp n R → Fin n → R, θ = fun x j => ρ (Q x (z, z)) * Q x (z, j) := ⟨_, rfl⟩
  have θm : Measurable[(𝒜.adj Qm).m] θ := hθ ▸ SubSigmaAlgebra.comp _ (f := fun y j => ρ (y (z, z)) * y (z, j))
    (measurable_pi_lambda fun j => (hρ.comp (measurable_pi_apply _)).mul (measurable_pi_apply _)) (𝒜.adj_new Qm)
  have mO : MeasurableSet[(𝒜.adj Qm).m] {x | Q x (z, z) ∈ (fun t => t * t) '' B} := Qz z Bm
  have nb : ∀ᶠ x in 𝓝 (wSp n R), (openCellLeviPart x).val z z ∈ B := by
    have : ContinuousAt (fun x => (openCellLeviPart x).val z z) (wSp n R) := (gl_entry_cont z z).continuousAt.comp lc
    exact this.preimage_mem_nhds (by rw [openCellLeviPart_weyl]; simpa using B1)
  have θe : ∀ x, (openCellLeviPart x).val z z ∈ B → θ x = (openCellLeviPart x).val z := fun x hx => by
    funext j; simp only [hθ, hQ]; rw [← mul_assoc, ρB _ hx, one_mul]
  have θw : θ (wSp n R) = Pi.single z 1 := by
    rw [θe _ nb.self_of_nhds, openCellLeviPart_weyl]; funext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have cθ : ContinuousAt θ (wSp n R) := by
    have : ContinuousAt (fun x => (openCellLeviPart x).val z) (wSp n R) :=
      continuousAt_pi.2 fun j => (gl_entry_cont z j).continuousAt.comp lc
    exact this.congr (nb.mono fun x hx => (θe x hx).symm)
  refine ⟨𝒜.adj Qm, _ ∩ Cell n R, fun x => mS (gam z (θ x)) * s0 ψ x, (SubSigmaAlgebra.le _ _ mO).inter Cell_open.measurableSet,
    inter_mem (nb.mono fun x hx => ⟨_, hx, by simp only [hQ]⟩) (Cell_open.mem_nhds w_mem),
    SubSigmaAlgebra.sec _ z θm (𝒜.measurable_adj_of_measurable Qm hs), sec_cont cθ s0_cont θw, ?_, fun i g => ?_, ?_⟩
  · show mS (gam z (θ (wSp n R))) * s0 ψ (wSp n R) = wSp n R
    rw [θw, gam_one, s0_w, siegelLevi_one, one_mul]
  · refine Van.shrink (SubSigmaAlgebra.le _) (step hW 𝒜 Cell_open.measurableSet (ha i) (hV i) Qm
      (fun y x => (s0 ψ x)⁻¹ * nS (symmetrization 1 y) * s0 ψ x) (fun y => 𝒜.conj (nS (symmetrization 1 y)) hs) (fun y g x hx => ?_) g) mO
    obtain ⟨b, e⟩ := s0_dec (ψ := ψ) hx
    have := whittaker_mul_siegelUnipotent_symmetrization hW hz b (openCellLeviPart x) y (s0 ψ x) g
    rw [← e] at this
    rw [hQ]; exact this
  · rintro x ⟨⟨t, ht, ht'⟩, hx⟩
    obtain ⟨b, e⟩ := s0_dec (ψ := ψ) hx
    simp only [hQ] at ht'
    obtain ⟨u, h', ε, hu, hε, hh, e'⟩ := exists_siegelLevi_signed_block_decomposition hz (openCellLeviPart x) (ρB t ht) ht'
    refine ⟨b, u, h', ε, hu, hε, hh, e.trans ?_⟩
    rw [e']; simp only [hθ, hQ, ht', mul_assoc]
theorem inv_zero (hW : IsBoundedWhittaker ψ W) (ha : ∀ i, Integrable (a i) μ) {z : Fin n} (hz : (z : ℕ) + 1 = n)
    (H : Inv W μ a z) : Inv W μ a 0 := by
  have : ∀ k, k ≤ (z : ℕ) → Inv W μ a (z - k) := fun k => by
    induction k with
    | zero => exact fun _ => H
    | succ k ih =>
      intro hk
      refine inv_step hW ha (p := ⟨z - (k + 1), by omega⟩) hz (by simp; omega) ?_
      have := ih (by omega)
      rwa [show (z : ℕ) - k = z - (k + 1) + 1 by omega] at this
  simpa using this z le_rfl
theorem final {X : Type} [MeasurableSpace X] {ν : Measure X} (𝒜 : SubSigmaAlgebra X) {b : X → ℝ} {M M' : X → ℂ} (b0 : ∀ x, 0 ≤ b x)
    (hi : Integrable (fun x => (b x : ℂ) * M x) ν) (h : Van 𝒜.m ν fun x => (b x : ℂ) * M x)
    (hM : Measurable[𝒜.m] M') (e : M' =ᵐ[ν] M) : ∀ᵐ x ∂ν, (b x : ℂ) * M x = 0 := by
  have bd : ∀ t : ℂ, ‖starRingEnd ℂ t / (1 + ‖t‖ : ℝ)‖ ≤ 1 := fun t => by
    have : 0 < 1 + ‖t‖ := by positivity
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg this.le, div_le_one this]; linarith
  have ct : Continuous fun t : ℂ => starRingEnd ℂ t / (1 + ‖t‖ : ℝ) :=
    Complex.continuous_conj.div (by fun_prop) fun t => Complex.ofReal_ne_zero.2 (by positivity)
  have := upgrade 𝒜.le (μ := ν) (K := fun x t => (b x : ℂ) * M x * (starRingEnd ℂ t / (1 + ‖t‖ : ℝ))) hi.norm
    (fun x t => by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (bd t))
    (fun x => continuous_const.mul ct) (fun t => (hi.mul_const _).1)
    (fun t E hE => by rw [integral_mul_const, h E hE, zero_mul]) hM Set.univ .univ
  have e2 : (fun x => (b x : ℂ) * M x * (starRingEnd ℂ (M' x) / (1 + ‖M' x‖ : ℝ))) =ᵐ[ν]
      fun x => ((b x * (‖M x‖ ^ 2 / (1 + ‖M x‖)) : ℝ) : ℂ) := e.mono fun x hx => by
    simp only [hx]
    rw [mul_assoc, ← mul_div_assoc, Complex.mul_conj']; push_cast; rfl
  have i2 := (int_bdd hi (ct.measurable.comp (hM.mono 𝒜.le le_rfl)).aestronglyMeasurable fun x => bd _).congr e2
  rw [Measure.restrict_univ, integral_congr_ae e2, integral_complex_ofReal, Complex.ofReal_eq_zero,
    integral_eq_zero_iff_of_nonneg (fun x => by have := b0 x; positivity) (by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using i2.re)] at this
  filter_upwards [this] with x hx
  have : (1 + ‖M x‖) ≠ 0 := by positivity
  simpa [this] using hx
theorem abs_main [LocallyCompactSpace R] [Fintype (Zs R)] [μ.IsOpenPosMeasure] (hn : 1 ≤ n) (hW : IsBoundedWhittaker ψ W)
    {β : Sp n R → ℝ} (βc : Continuous β) (β0 : ∀ x, 0 ≤ β x) {w : Sp n R → ℂ} (wc : Continuous w)
    (wm : ∀ u g, UniT u → w (mS u * g) = ψ.f (supA u.val) * w g)
    (wn : ∀ b g, w (nS b * g) = ψ.f ((eA n R ᵥ* b.1) ⬝ᵥ eA n R * ψ.hf) * w g)
    (hi : ∀ ε, Integrable (fun x => β x * w (x * centralSign n ε)) μ)
    (H : ∀ c : Sp n R → ℂ, Continuous c → (∃ C, ∀ x, ‖c x‖ ≤ C) → (∀ a b x, c (mS a * nS b * x) = c x) →
      ∀ ε g, ∫ x, β x * w (x * centralSign n ε) * c x * W (x * g) ∂μ = 0) (hβ : β (wSp n R) ≠ 0) (g : Sp n R) :
    ∑ ε, w (wSp n R * centralSign n ε) * W (wSp n R * centralSign n ε * g) = 0 := by
  obtain ⟨κ, κ1, -, κs, κ0⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (0 : Matrix (Fin n) (Fin n) R))) isClosed_empty (by simp)
  have κc : Continuous fun y => (κ y : ℂ) := by fun_prop
  have κs' : HasCompactSupport fun y => (κ y : ℂ) := κs.comp_left (g := Complex.ofReal) rfl
  have κb : ∀ y, ‖(κ y : ℂ)‖ ≤ 1 := fun y => by
    rw [Complex.norm_real, Real.norm_of_nonneg (κ0 y).1]; exact (κ0 y).2
  have πc : ContinuousOn cellCoordinates₃ (Cell n R) := continuousOn_pi.2 fun p =>
    ((continuous_id.matrix_elem p.1 p.2).comp_continuousOn continuousOn_openCellCoordinate)
  have πm : Measurable fun x : Sp n R => κ (piC x) :=
    (κ.continuous.comp (continuous_matrix (f := fun (y : Fin n × Fin n → R) => of fun i j => y (i, j))
      fun i j => continuous_apply (i, j))).measurable.comp measurable_pC
  obtain ⟨a, ha⟩ : ∃ a : Zs R → Sp n R → ℂ, a = fun ε x => β x * w (x * centralSign n ε) * κ (piC x) := ⟨_, rfl⟩
  have ai : ∀ ε, Integrable (a ε) μ := fun ε =>
    ha ▸ int_bdd (hi ε) (Complex.measurable_ofReal.comp πm).aestronglyMeasurable fun x => κb _
  have V0 : ∀ ε g, Van (SubSigmaAlgebra.adj ⟨⊥, bot_le⟩ measurable_pC).m (μ.restrict (Cell n R)) fun x => a ε x * W (x * g) := fun ε g => by
    refine refine_ψ ψ bot_le (hW.int (ai ε) g).restrict measurable_pC fun y E hE => ?_
    rcases MeasurableSpace.measurableSet_bot_iff.1 hE with rfl | rfl
    · simp
    have := H _ (cut_cont κc κs' (G := fun x => ψ.ch y (cellCoordinates₃ x)) ((ψ.ch y).continuous.comp_continuousOn πc))
      ⟨1, fun x => (norm_indicator_le_norm_self _ _).trans (by simpa [Chr.ch, ψ.norm] using κb _)⟩ (fun a b x => by
        have e : cellCoordinates₃ (mS a * nS b * x) = cellCoordinates₃ x := by unfold cellCoordinates₃; rw [openCellCoordinate_parabolic_mul]
        classical
        simp only [Set.indicator_apply, Cell_P, openCellCoordinate_parabolic_mul, e]) ε g
    rw [Measure.restrict_univ, ← this, ← integral_indicator Cell_open.measurableSet]
    congr 1; funext x
    by_cases hx : x ∈ Cell n R
    · simp only [Set.indicator_of_mem hx, ha, Chr.ch, coe_ofNormedAddCommGroup]; ring
    · simp [hx]
  obtain ⟨𝒜, O, s, hO, hOw, hs, -, -, hV, hd⟩ := inv_zero hW ai (z := ⟨n - 1, by omega⟩) (by simp; omega)
    (inv_top hW ai (by simp; omega) _ (SubSigmaAlgebra.adj_new _ measurable_pC) V0)
  obtain ⟨M, hM⟩ : ∃ M : Sp n R → ℂ, M = fun x => ∑ ε, w (x * centralSign n ε) * W (x * centralSign n ε * g) := ⟨_, rfl⟩
  have Mc : Continuous M := hM ▸ continuous_finsetSum _ fun ε _ => (wc.comp (continuous_mul_const _)).mul
    (hW.cont.comp ((continuous_mul_const _).mul continuous_const))
  have Ms : ∀ x ∈ O, M (s x) = M x := fun x hx => by
    obtain ⟨b, u, h, ε, hu, hε, hh, e⟩ := hd x hx
    obtain rfl : h = 1 := Units.ext (Matrix.ext fun i j => hh i j (Or.inl (Nat.zero_le _)))
    let ε' : Zs R := ⟨ε, by rw [mem_rootsOfUnity, sq, hε]⟩
    have e' : ∀ δ, x * centralSign n δ = nS b * (mS u * (s x * centralSign n (ε' * δ))) := fun δ => by
      conv_lhs => rw [e]
      rw [centralSign_mul, ← mul_assoc (s x), ← centralSign_comm₂ ε', mul_one, siegelLevi_mul]; simp only [mul_assoc]; rfl
    simp only [hM, e']
    refine (Fintype.sum_equiv (Equiv.mulLeft ε') _ _ fun δ => ?_).symm
    simp only [mul_assoc, wn, hW.n, wm _ _ hu, hW.m _ _ hu, Equiv.coe_mulLeft]
    field_simp [ψ.ne]
  have e : ∀ x, ((β x * κ (piC x) : ℝ) : ℂ) * M x = ∑ ε, a ε x * W (x * (centralSign n ε * g)) := fun x => by
    simp only [hM, ha, Finset.mul_sum, mul_assoc]; push_cast
    exact Finset.sum_congr rfl fun _ _ => by ring
  have := final (ν := μ.restrict O) 𝒜 (b := fun x => β x * κ (piC x)) (M := M) (fun x => mul_nonneg (β0 x) (κ0 _).1)
    (by simp only [e]; exact integrable_finsetSum _ fun ε _ => (hW.int (ai ε) _).restrict)
    (fun E hE => by
      simp only [e]
      rw [integral_finsetSum _ fun ε _ => (hW.int (ai ε) _).restrict.restrict]
      exact Finset.sum_eq_zero fun ε _ => hV ε _ E hE)
    (𝒜.comp Mc.measurable hs) ((ae_restrict_mem hO).mono Ms)
  by_contra hne
  have cw : ContinuousAt (fun x => ((β x * κ (piC x) : ℝ) : ℂ) * M x) (wSp n R) :=
    (Complex.continuous_ofReal.continuousAt.comp (βc.continuousAt.mul (κ.continuous.continuousAt.comp
      (continuousOn_openCellCoordinate.continuousAt (Cell_open.mem_nhds w_mem))))).mul Mc.continuousAt
  have h1 := cw.eventually_ne (y := 0) (mul_ne_zero (by simpa [openCellCoordinate_weyl, κ1 rfl] using hβ) (by rw [hM]; exact hne))
  rw [ae_restrict_iff' hO, ae_iff] at this
  refine (Measure.measure_pos_of_mem_nhds μ (inter_mem hOw h1)).ne' (measure_mono_null (fun x hx => ?_) this)
  exact fun h => hx.2 (h hx.1)
end SymplecticTransfer.E5
end
end
