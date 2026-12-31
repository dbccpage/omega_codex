import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis (ra)
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top
open scoped Matrix.Norms.Operator
namespace Key
open Base
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}

lemma logNormDet_map_mul (g h : G k m) : lnd (g * h) = lnd g + lnd h := by rw [lnd, map_mul]; exact (adelic_analysis_logarithm_statement k).mul _ _
lemma logNormDet_scalarMatrix₂ (z : (Ad k)ˣ) : lnd (blockScalarDiagonal m z : G k m) = m * ln z := by
  have e : GeneralLinearGroup.det (blockScalarDiagonal m z : G k m) = z ^ m := by ext1; simp [scalarMatrix_val₃]
  have := map_pow (MonoidHom.mk' (fun a : (Ad k)ˣ => Multiplicative.ofAdd (ln a)) (adelic_analysis_logarithm_statement k).mul) z m
  rw [lnd, e]; exact (congrArg Multiplicative.toAdd this).trans (nsmul_eq_mul _ _)
lemma logNormDet_rational (γ : GL (Fin m) k) : lnd (rat γ : G k m) = 0 := by
  have e : GeneralLinearGroup.det (rat γ : G k m) = Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) :=
    Units.ext ((algebraMap k (Ad k)).map_det γ.val).symm
  rw [lnd, e]; exact (adelic_analysis_logarithm_statement k).rat _
lemma logNormDet_blockEmbedding (h : n ≤ m) (g : G k n) : lnd (up h g) = lnd g := by rw [lnd, ((reductionTheory_matrix_holds _ m).up n h g).1]; rfl
lemma logNormDet_continuous : Continuous (lnd : G k m → ℝ) := (adelic_analysis_logarithm_statement k).cont.comp (Units.continuous_iff.2 ⟨Units.continuous_val.matrix_det, Units.continuous_coe_inv.matrix_det⟩)
lemma rational_scalarMatrix (c : kˣ) : (rat (blockScalarDiagonal m c) : G k m) = blockScalarDiagonal m (Units.map (algebraMap k (Ad k)).toMonoidHom c) := by
  ext a b : 2; simp [rat, scalarMatrix_val₃, one_apply, apply_ite (algebraMap k (Ad k))]
lemma scalarMatrix_one_eq_one₂ {R : Type} [CommRing R] : (blockScalarDiagonal m 1 : GL (Fin m) R) = 1 := Units.ext (by simp [scalarMatrix_val₃])
lemma lastRow_mul_scalar {R : Type} [CommRing R] (g d : GL (Fin m) R) (c : R) (hd : d.val = c • 1) : lastRow₄ (g * d) = c • lastRow₄ g := by
  rw [(reductionTheory_matrix_holds R m).lrow, hd, vecMul_smul, vecMul_one]

def IsRightEquivariant₃ (y : G k m) (c : ℂ) (φ : G k m → ℂ) : Prop := ∀ g, φ (g * y) = c * φ g
lemma IsRightEquivariant₃.ser {y : G k m} {c φ} (h : IsRightEquivariant₃ y c φ) (p l) : IsRightEquivariant₃ y c (ser p l φ) := fun g => by
  simp only [Steinberg.ser, mul_finsum, ← mul_assoc, h _, mul_ite, mul_zero]
lemma IsRightEquivariant₃.cv {y : G k m} {c φ} (h : IsRightEquivariant₃ y c φ) {X : Type} [MeasurableSpace X] (ν : Measure X) (κ : X → ℂ) {j : X → G k m}
    (hj : ∀ x, Commute (j x) y) : IsRightEquivariant₃ y c (cv ν κ j φ) := fun g => by
  simp only [Steinberg.cv, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only []
  rw [mul_assoc, ← (hj x).eq, ← mul_assoc, h]; ring
lemma fix_of {v : Pl k} {U} {φ ψ : G k m → ℂ} (H : ∀ x c, IsRightEquivariant₃ (finitePlaceEmbedding v x) c φ → IsRightEquivariant₃ (finitePlaceEmbedding v x) c ψ) (h : Fix v (finitePlaceEmbedding v) U φ) : Fix v (finitePlaceEmbedding v) U ψ :=
  fun x hx g => by simpa using H x 1 (fun g => by simpa using h x hx g) g
lemma rightCondition_of_isRightEquivariant (D : Data k n) {τ} {φ ψ : G k m → ℂ} (H : ∀ v ∈ D.S, ∀ x c, IsRightEquivariant₃ (finitePlaceEmbedding v x) c φ → IsRightEquivariant₃ (finitePlaceEmbedding v x) c ψ) (h : D.RightConditionsAtPlaces τ φ) : D.RightConditionsAtPlaces τ ψ :=
  ⟨fun u x g e => H _ (Finset.mem_sdiff.1 D.sets.2.1).1 x _ (fun g => h.1 u x g e) g, fun v hv => fix_of (H v (D.sets.1 hv)) (h.2.1 v hv),
    fix_of (H _ (Finset.mem_sdiff.1 D.sets.2.2.1).1) h.2.2.1, fun v hv a b c => fix_of (H v hv) (h.2.2.2 v hv a b c)⟩

lemma int_of {X : Type} [TopologicalSpace X] [Group X] [IsTopologicalGroup X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ζ : X → ℂ} (c : Continuous ζ) (s : HasCompactSupport ζ) : Integrable ζ .haar := c.integrable_of_hasCompactSupport s
def Cpt (κ : G k m → ℂ) : Prop := Integrable κ .haar ∧ ∃ Ω, IsCompact Ω ∧ ∀ y, κ y ≠ 0 → y ∈ Ω
lemma cpt_of {β : G k m → ℂ} (c : Continuous β) (s : HasCompactSupport β) : Cpt β := ⟨int_of c s, _, s, fun _ h => subset_tsupport _ h⟩
lemma cpt_near {D : Data k n} {h : n + 1 < m} {ε κ} (K : D.Kern h ε κ) {η : ℝ → ℂ} (c : Continuous η) (s : HasCompactSupport η) (x : ℝ) : Cpt (near η x κ) := by
  obtain ⟨B, hB⟩ := c.bounded_above_of_compact_support s
  obtain ⟨R, hR⟩ := s.isCompact.bddAbove
  obtain ⟨Ω, o, hΩ⟩ := K.good.2.2.2.2 (R + x)
  refine ⟨K.good.2.1.bdd_mul (c := B) (c.comp (logNormDet_continuous.neg.sub continuous_const)).aestronglyMeasurable (.of_forall fun y => hB _), Ω, o, fun y e => ?_⟩
  have := hR (subset_tsupport _ (left_ne_zero_of_mul e))
  exact hΩ y (right_ne_zero_of_mul e) (by linarith)

section
variable (hs : St_ser k) (hc : ConvolutionProperties k)
include hs in
lemma series_centralIntegral_comm {ε ζ p Ω} {A : G k m → ℂ} (Z : Zeta ε ζ) (d : Depth p Ω A) : (∃ Ω', Depth p Ω' (cz ζ A)) ∧ ∀ l, ser p l (cz ζ A) = cz ζ (ser p l A) := by
  have := hs.cv m p Ω (blockScalarDiagonal m '' tsupport ζ) A _ .haar ζ (blockScalarDiagonal m) d (int_of Z.1 Z.2.1) continuous_scalarMatrix₃.measurable (Z.2.1.isCompact.image continuous_scalarMatrix₃)
    fun x e => ⟨x, subset_tsupport _ e, rfl⟩
  exact ⟨⟨_, this.1⟩, this.2⟩
include hs in
lemma series_convolution_comm {p Ω} {κ A : G k m → ℂ} {j : G k m → G k m} (K : Cpt κ) (c : Continuous j) (d : Depth p Ω A) :
    (∃ Ω', Depth p Ω' (cv .haar κ j A)) ∧ ∀ l, ser p l (cv .haar κ j A) = cv .haar κ j (ser p l A) := by
  obtain ⟨i, C, o, h⟩ := K
  have := hs.cv m p Ω (j '' C) A _ .haar κ j d i c.measurable (o.image c) fun x e => ⟨x, h x e, rfl⟩
  exact ⟨⟨_, this.1⟩, this.2⟩
include hc in
lemma centralIntegral_act {ε ζ} {f : G k m → ℂ} (Z : Zeta ε ζ) (b : Arcs.Bc f) (μ) : cz ζ (act μ f) = act μ (cz ζ f) :=
  (hc.one m _ .haar ζ (blockScalarDiagonal m) f (int_of Z.1 Z.2.1) continuous_scalarMatrix₃.measurable b).2.2.2.1 μ fun x y _ => scalarMatrix_commute₃ x y
include hc in
lemma cz_cv_comm {ε ζ} {f κ : G k m → ℂ} {j : G k m → G k m} (Z : Zeta ε ζ) (b : Arcs.Bc f) (i : Integrable κ .haar) (c : Continuous j) :
    cz ζ (cv .haar κ j f) = cv .haar κ j (cz ζ f) :=
  (hc.one m _ .haar ζ (blockScalarDiagonal m) f (int_of Z.1 Z.2.1) continuous_scalarMatrix₃.measurable b).2.2.2.2 _ .haar κ j i c.measurable fun x _ => scalarMatrix_commute₃ x _
include hc in
lemma boundedContinuous_act {f : G k m → ℂ} (b : Arcs.Bc f) (μ) : Arcs.Bc (act μ f) := ((hc.act m μ).choose_spec f b).1
include hc in
lemma aut_act {f : G k m → ℂ} (b : Arcs.Aut f) (μ) : Arcs.Aut (act μ f) := (((hc.act m μ).choose_spec f b.1).2.2 b).1
include hc in
lemma automorphic_convolution {f κ : G k m → ℂ} {j : G k m → G k m} (b : Arcs.Aut f) (i : Integrable κ .haar) (c : Continuous j) : Arcs.Aut (cv .haar κ j f) :=
  ((hc.one m _ .haar κ j f i c.measurable b.1).2.2.1 b).1

variable {D : Data k n} {h : n + 1 < m} {ε : ℝ} (X : ConverseChoices D h ε)
include hs hc in
lemma ser_T {κ f : G k m → ℂ} {Ω} (K : Cpt κ) (d : Depth 0 Ω f) (Λ) : (∃ Ω', Depth 0 Ω' (cz X.ζ (X.T κ (act Λ f)))) ∧
    X.T κ (act Λ (cz X.ζ (ser 0 m f))) = ser 0 m (cz X.ζ (X.T κ (act Λ f))) := by
  have B := cpt_of X.beta.1 X.beta.2.1
  have c := cont_off (n := m) D.S
  obtain ⟨d1, e1⟩ := hs.act m 0 Ω f Λ d
  obtain ⟨⟨_, d2⟩, e2⟩ := series_convolution_comm hs K c.fun_inv d1
  obtain ⟨d3, e3⟩ := hs.act m 0 _ _ X.μ d2
  obtain ⟨⟨_, d4⟩, e4⟩ := series_convolution_comm hs B c d3
  obtain ⟨d5, e5⟩ := series_centralIntegral_comm hs X.zeta d4
  refine ⟨d5, ?_⟩
  have a := (hs.inv m 0 Ω f d).2.1
  have a1 := aut_act hc a Λ
  have a2 := automorphic_convolution hc a1 K.1 c.fun_inv
  unfold ConverseChoices.T opD opS
  rw [e5, e4, e3, e2, e1, cz_cv_comm hc X.zeta (aut_act hc a2 X.μ).1 B.1 c, centralIntegral_act hc X.zeta a2.1, cz_cv_comm hc X.zeta a1.1 K.1 c.fun_inv, centralIntegral_act hc X.zeta a.1]
include hs hc in
lemma vec (hb : ∀ v : Pl k, IwahoriBraidRelations v m) {ζ} (Z : Zeta ε ζ) {f : G k m → ℂ} {Ω τ} (d : Depth 0 Ω f) (r : D.RightConditionsAtPlaces τ f) (u : D.Unr f) (o : D.OddK f) :
    letI φ := cz ζ (ser 0 m f)
    Arcs.Aut φ ∧ Arcs.n2 φ ≤ (∫⁻ x, ‖ζ x‖ₑ ∂.haar) * Arcs.n2 (ser 0 m f) ∧ (∀ z g, ln z = 0 → φ (blockScalarDiagonal m z * g) = φ g) ∧ D.RightConditionsAtPlaces τ φ ∧ D.Unr φ ∧ D.OddK φ := by
  have a := (hs.inv m 0 Ω f d).2.1
  have H (y c) (e : IsRightEquivariant₃ y c f) : IsRightEquivariant₃ y c (cz ζ (ser 0 m f)) := (e.ser 0 m).cv _ _ fun x => scalarMatrix_commute₃ x y
  have A := (hc.one m _ .haar ζ (blockScalarDiagonal m) _ (int_of Z.1 Z.2.1) continuous_scalarMatrix₃.measurable a.1).2.2.1 a
  refine ⟨A.1, A.2, fun z g e => ?_, rightCondition_of_isRightEquivariant D (fun v _ x => H _) r, fun v hv => fix_of (fun x => H _) (u v hv), fun v hv i hi => ?_⟩
  · have := Z.2.2.2.2 (fun w => ser 0 m f (g * blockScalarDiagonal m w)) z (a.1.1.comp (continuous_const.mul continuous_scalarMatrix₃)) (fun c w => by
      rw [scalarMatrix_mul₅, ← mul_assoc, ← (scalarMatrix_commute₃ _ g).eq, mul_assoc, ← rational_scalarMatrix]; exact a.2 _ _) e
    simp only [scalarMatrix_mul₅, ← mul_assoc, ← (scalarMatrix_commute₃ z g).eq] at this
    exact this
  · obtain ⟨e, -, he⟩ := (hb v).fin i
    have z := o v hv i hi
    rw [he] at z ⊢
    rw [← centralIntegral_act hc Z a.1, ← (hs.act m 0 Ω f _ d).2, z]
    ext g; simp [cz, cv, ser]
end

lemma support_centralIntegral (hh : St_ht k) (hm : 0 < m) {ε ζ} (Z : Zeta ε ζ) {A : G k m → ℂ} {u : Pl k} {τ} {Δ : ℝ} (H : ∀ g, A g ≠ 0 → ht (lastRow₄ g) ≤ Δ ∧ Line u τ g)
    (g) (e : cz ζ A g ≠ 0) : ht (lastRow₄ g) ≤ Real.exp ε * max Δ 0 ∧ Line u τ g := by
  obtain ⟨z, hz⟩ : ∃ z, ζ z * A (g * blockScalarDiagonal m z) ≠ 0 := by
    by_contra c
    exact e (by simp only [cz, cv, not_not.1 (not_exists.1 c _), integral_zero])
  obtain ⟨h1, h2⟩ := H _ (right_ne_zero_of_mul hz)
  have l := abs_le.1 ((Z.2.2.2.1 z).2 (left_ne_zero_of_mul hz))
  refine ⟨?_, fun b hb => ?_⟩
  · rw [lastRow_mul_scalar g _ _ (scalarMatrix_val₃ z), ((hh.smul z).2 _ _ ((hh.prim m g).2 hm)).2] at h1
    calc ht (lastRow₄ g) = Real.exp (-ln z) * (Real.exp (ln z) * ht (lastRow₄ g)) := by rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-ln z) * max Δ 0 := by gcongr; exact h1.trans (le_max_left _ _)
      _ ≤ _ := by gcongr; linarith
  · have := h2 b hb
    have p : 0 < ‖pv u z.val‖ := norm_pos_iff.2 (z.isUnit.map (pv u)).ne_zero
    rw [map_mul, lastRow_mul_scalar _ _ _ (localComponent_scalarMatrix u z), norm_smul, Pi.smul_apply, norm_smul, mul_left_comm] at this
    exact le_of_mul_le_mul_left this p
lemma ser_same (h : n + 1 < m) {ε ζ} (Z : Zeta ε ζ) (hε : m * ε ≤ 1 / 2) {A E : G k m → ℂ} {c : ℂ} (g : G k (n + 1))
    (H : ∀ z p, IsUnipotentFromRow (m - 1) p → |lnd (blockScalarDiagonal m z * p) + -lnd g| ≤ 1 / 2 → A (blockScalarDiagonal m z * p) = c * E (blockScalarDiagonal m z * p)) :
    ser 0 n (cz ζ A) (up h.le g) = c * ser 0 n (cz ζ E) (up h.le g) := by
  simp only [ser, mul_finsum]
  refine finsum_congr fun γ => ?_
  split_ifs with q
  swap; · simp
  obtain ⟨a, q⟩ := q
  simp only [cz, cv, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  by_cases e : ζ z = 0
  · simp [e]
  have M := reductionTheory_matrix_holds (Ad k) m
  have q1 : IsUnipotentFromRow n (rat (blockScalarDiagonal m a * γ.out) : G k m) := (((reductionTheory_matrix_holds k m).map _ _).2.2.2 _).2.2.1 n q
  have q2 : IsUnipotentFromRow (n + 1) (up h.le g) := ((M.up _ h.le g).2.1 _ le_rfl).2 ((reductionTheory_matrix_holds _ _).z0 g).2.2.2.2.1
  have E1 : rat γ.out * up h.le g * blockScalarDiagonal m z = blockScalarDiagonal m (z * (Units.map (algebraMap k (Ad k)).toMonoidHom a)⁻¹) * (rat (blockScalarDiagonal m a * γ.out) * up h.le g) := by
    rw [map_mul, rational_scalarMatrix, ← mul_assoc, ← mul_assoc, ← scalarMatrix_mul₅, inv_mul_cancel_right, mul_assoc (blockScalarDiagonal m z), (scalarMatrix_commute₃ z _).eq]
  have := H (z * (Units.map (algebraMap k (Ad k)).toMonoidHom a)⁻¹) _ ((M.qs (m - 1)).2.1 _ _ (fun a b x => q1 a b (by omega)) fun a b x => q2 a b (by omega)) (by
    rw [← E1, logNormDet_map_mul, logNormDet_map_mul, logNormDet_rational, logNormDet_blockEmbedding, logNormDet_scalarMatrix₂, show (0 + lnd g + m * ln z + -lnd g : ℝ) = m * ln z by ring, abs_mul, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left ((Z.2.2.2.1 z).2 e) m.cast_nonneg).trans hε)
  simp only []
  rw [E1, this]; ring

end Key
end GeneralLinearForms.Steinberg
