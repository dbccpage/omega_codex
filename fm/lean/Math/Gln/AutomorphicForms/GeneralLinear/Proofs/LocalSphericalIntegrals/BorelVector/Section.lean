import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.BorelVector.RootElements

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.BorelVectorSection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool}

theorem order_units_mul (hm : LocalHaarMeasureProperties) (c c' : (kv v)ˣ) : od (c * c').val = od c.val + od c'.val :=
  ((hm k v).2.2.2.1 c).2.2.2.2 c'

theorem order_units_one (hm : LocalHaarMeasureProperties) : od ((1 : (kv v)ˣ)).val = 0 := by
  have h := order_units_mul hm (1 : (kv v)ˣ) 1
  rw [mul_one] at h
  omega

theorem zpow_order_prod (hm : LocalHaarMeasureProperties) (Y : ℂ) (hY : Y ≠ 0) (t : Fin n → (kv v)ˣ) (s : Finset (Fin n)) :
    Y ^ od (∏ i ∈ s, t i : (kv v)ˣ).val = ∏ i ∈ s, Y ^ od (t i).val := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, order_units_one hm, zpow_zero]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, order_units_mul hm, zpow_add₀ hY, ih]

theorem om (hm : LocalHaarMeasureProperties) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hi : SymmetricFunctions.LocalIwasawaDecomposition₃) (M : ReductionTheory.MatApi (kv v) n) (c : Fin n → ℂ) (hc : ∀ i, c i ≠ 0)
    (ω : GL (Fin n) (kv v) → ℂ)
    (hB : ∀ y (t : Fin n → (kv v)ˣ) x, Uni y → x ∈ KO v n → ω (y * dg t * x) = ∏ i, c i ^ od (t i).val)
    (u : GL (Fin n) (kv v)) (hu : Uni u) (t : Fin n → (kv v)ˣ) (h : GL (Fin n) (kv v)) :
    ω (u * dg t * h) = (∏ i, c i ^ od (t i).val) * ω h := by
  obtain ⟨ϖ, hϖ⟩ := (hp k n v).1
  obtain ⟨l, ⟨y, x, hy, hx, rfl⟩, _⟩ := hi k v n ϖ hϖ h
  have e : u * dg t * (y * dg (fun j => ϖ ^ l j) * x) =
      (u * (dg t * y * (dg t)⁻¹)) * dg (t * fun j => ϖ ^ l j) * x := by
    rw [M.dg.1]; group
  rw [e, hB _ _ _ (uni_mul M hu (unipotent_diagonal_mul_mul_inv M t hy)) hx, hB _ _ _ hy hx, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, order_units_mul hm, zpow_add₀ (hc i)]

theorem key (hm : LocalHaarMeasureProperties) (P : SpinorGroup.ParabolicSubgroupProperties (kv v) n d) (hk : IwasawaDecompositionLocal) (θ : ℤ) (ε Y : ℂ) (ω : GL (Fin n) (kv v) → ℂ)
    (F : SpinorGL (kv v) n → ℂ) (hε : ε ≠ 0) (hY : Y ≠ 0) (hS : IsSec d θ ε Y ω F) (b : ParabolicCoordinates d n (kv v)) (c : ℂ)
    (hc : ∀ h, ω (b.2.2 * h) = c * ω h) (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser (kv v) n d) :
    F (pp b * g) = ε ^ (2 * od b.2.1.val) * Y ^ od (GeneralLinearGroup.det b.2.2).val * c * F g := by
  obtain ⟨a, κ, r, hκ, hK, rfl⟩ := hk k v n d θ g hg
  rw [← mul_assoc, ← (P.mul.2 b a), hS _ κ r hκ hK, hS a κ r hκ hK]
  show ε ^ (2 * od (b.2.1 * a.2.1).val + r) * Y ^ od (GeneralLinearGroup.det (b.2.2 * a.2.2)).val * ω (b.2.2 * a.2.2) = _
  rw [map_mul, order_units_mul hm, order_units_mul hm, hc, zpow_add₀ hY,
    show 2 * (od b.2.1.val + od a.2.1.val) + r = 2 * od b.2.1.val + (2 * od a.2.1.val + r) by ring, zpow_add₀ hε]
  ring

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_cmp → ReductionTheory.St_mat → SymmetricFunctions.LocalIwasawaDecomposition₃ → SpinorGroup.AllLeviEmbeddingProperties → SpinorGroup.St_nn → SpinorGroup.AllParabolicSubgroupProperties → SpinorGroup.St_rot →
    SpinorGroup.St_wall → LocalHaarMeasureProperties → LocalSphericalDataStatement → IwasawaDecompositionLocal → St_ch0 := by
  intro hq hp _ hM hi hT hN hP hO hW hm hK hk k _ _ v n d θ ε Y z ω F hε hY hz hB hS
  have M := hM (kv v) n
  have T := hT (kv v) n
  have N := hN (kv v) n d
  have P := hP (kv v) n d
  have O := hO (kv v) n d
  have hq0 : ((√(q v) : ℝ) : ℂ) ≠ 0 := by
    have h0 : 0 < q v := by linarith [(hq k).1 v]
    exact_mod_cast (Real.sqrt_pos.2 h0).ne'
  have hc : ∀ i : Fin n, z i * ((√(q v) : ℝ) : ℂ) ^ (2 * (i.val : ℤ) + 1 - n) ≠ 0 :=
    fun i => mul_ne_zero (hz i) (zpow_ne_zero _ hq0)
  have hom := om hm hp hi M _ hc ω hB
  have p1 : ∀ c : Fin n → ℂ, ∏ i, c i ^ od ((1 : Fin n → (kv v)ˣ) i).val = 1 := fun c =>
    Finset.prod_eq_one fun i _ => by rw [Pi.one_apply, order_units_one hm, zpow_zero]
  have hom1 : ∀ u, Uni u → ∀ h, ω (u * h) = 1 * ω h := by
    intro u hu h
    have h1 := hom u hu 1 h
    rw [diagonal_units_one M, mul_one, p1] at h1
    exact h1
  have hω1 : ω 1 = 1 := by
    have h1 := hB 1 1 1 (uni_one M) (one_mem _)
    rw [diagonal_units_one M, mul_one, mul_one, p1] at h1
    exact h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := hS (0, 1, 1) 1 0 (one_mem _) (hK k v n d θ).one
    rw [P.mul.1, mul_one] at h1
    rw [h1]
    show ε ^ (2 * od ((1 : (kv v)ˣ)).val + 0) * Y ^ od (GeneralLinearGroup.det (1 : GL (Fin n) (kv v))).val * ω 1 = 1
    rw [map_one, order_units_one hm, hω1]
    simp
  · intro g hg κ hκ r hr
    obtain ⟨a, κ0, r0, hκ0, hK0, rfl⟩ := hk k v n d θ g hg
    rw [mul_assoc, hS a _ (r0 + r) (mul_mem hκ0 hκ) (((hK k v n d θ).mul r0 r κ0 κ hK0).1 hr), hS a κ0 r0 hκ0 hK0,
      ← add_assoc, zpow_add₀ hε]
    ring
  · intro g hg z' t
    rw [← pp_zero_eq_dia_mul_lv (d := d) T N, key hm P hk θ ε Y ω F hε hY hS (0, z', dg t) _
      (fun h => by have h1 := hom 1 (uni_one M) t h; rwa [one_mul] at h1) g hg]
    show ε ^ (2 * od z'.val) * Y ^ od (GeneralLinearGroup.det (dg t)).val * _ * F g = _
    rw [M.dg.2.1, zpow_order_prod hm Y hY, mul_assoc (ε ^ _), ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_zpow _ Y, mul_comm]
  · intro g hg a b y hab
    obtain ⟨x, u, hu, e⟩ := exists_rootElement_eq_parabolic T N O hW M a b y hab
    rw [e, key hm P hk θ ε Y ω F hε hY hS (x, 1, u) 1 (hom1 u hu) g hg]
    show ε ^ (2 * od ((1 : (kv v)ˣ)).val) * Y ^ od (GeneralLinearGroup.det u).val * 1 * F g = F g
    rw [(M.z0 u).2.2.2.2.2.2 hu, order_units_one hm]
    simp

end GeneralLinearForms.Proofs₂.BorelVectorSection
