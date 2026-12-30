import Gln.Functoriality.SmallRank.AutomorphicForms.WeightCongruences.AbstractCongruence
import Gln.ForMathlib.Compatibility.Statements
import Mathlib.Analysis.Fourier.ZMod
section
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement UnitarySimilitudeShimura.Cl
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.SmallMatrixCongruences
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {G Γ κ : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ]
theorem padicNorm_sum_le {X : Type} (s : Finset X) (f : X → ℂ) {c : ℝ} (h0 : 0 ≤ c) (h : ∀ x, ‖ι.symm (f x)‖ ≤ c) :
    ‖ι.symm (∑ x ∈ s, f x)‖ ≤ c := by
  rw [map_sum]; exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun x _ => h x
theorem nm_add {a b : ℂ} {c : ℝ} (h : ‖ι.symm a‖ ≤ c) (h' : ‖ι.symm b‖ ≤ c) : ‖ι.symm (a + b)‖ ≤ c := by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
theorem padicNorm_mul_le {a b : ℂ} {c d : ℝ} (h : ‖ι.symm a‖ ≤ c) (h' : ‖ι.symm b‖ ≤ d) : ‖ι.symm (a * b)‖ ≤ c * d := by
  rw [map_mul, norm_mul]; exact mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)
theorem padicNorm_mulVec_le {A : Matrix κ κ ℂ} {v : κ → ℂ} {ε r : ℝ} (hA : ∀ a b, ‖ι.symm (A a b)‖ ≤ ε)
    (hv : ∀ a, ‖ι.symm (v a)‖ ≤ r) (a : κ) : ‖ι.symm ((A *ᵥ v) a)‖ ≤ ε * r :=
  padicNorm_sum_le _ _ (mul_nonneg ((norm_nonneg _).trans (hA a a)) ((norm_nonneg _).trans (hv a))) fun b => padicNorm_mul_le (hA a b) (hv b)
variable (ι) in
def IsNearIdentityMatrix (ε : ℝ) (A : Matrix κ κ ℂ) : Prop := ∀ a b, ‖ι.symm ((A - 1) a b)‖ ≤ ε
theorem IsNearIdentityMatrix.mul {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {A B : Matrix κ κ ℂ} (h : IsNearIdentityMatrix ι ε A) (h' : IsNearIdentityMatrix ι ε B) : IsNearIdentityMatrix ι ε (A * B) :=
  fun a b => by
    have e : A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) := by noncomm_ring
    rw [e]
    refine nm_add (nm_add ?_ (h a b)) (h' a b)
    exact padicNorm_sum_le _ _ h0 fun c => (padicNorm_mul_le (h a c) (h' c b)).trans (by nlinarith)
variable (ι) in
def NearIdentitySubgroup (τ : G →* Matrix κ κ ℂ) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Subgroup G where
  carrier := {u | IsNearIdentityMatrix ι ε (τ u) ∧ IsNearIdentityMatrix ι ε (τ u⁻¹)}
  one_mem' := by constructor <;> intro a b <;> simpa using h0
  mul_mem' {a b} ha hb := ⟨by rw [map_mul]; exact ha.1.mul h0 h1 hb.1, by rw [mul_inv_rev, map_mul]; exact hb.2.mul h0 h1 ha.2⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
theorem mem_We_of_eq_one {τ : G →* Matrix κ κ ℂ} {ε h0 h1} {u} (h : τ u = 1) : u ∈ NearIdentitySubgroup ι τ ε h0 h1 := by
  have h' : τ u⁻¹ = 1 := by rw [← mul_one (τ u⁻¹), ← h, ← map_mul, inv_mul_cancel, map_one, h]
  constructor <;> intro a b <;> simpa [h, h'] using h0
theorem isOpen_We [TopologicalSpace G] [IsTopologicalGroup G] {τ : G →* Matrix κ κ ℂ}
    (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b)) {ε : ℝ} (h0 : 0 < ε) (h1) : IsOpen (NearIdentitySubgroup ι τ ε h0.le h1 : Set G) := by
  have k : ∀ f : G → G, Continuous f → f 1 = 1 → ∀ᶠ u in 𝓝 1, IsNearIdentityMatrix ι ε (τ (f u)) := fun f c e => by
    simp only [IsNearIdentityMatrix, Filter.eventually_all]
    intro a b
    have c' : Continuous fun u => ‖ι.symm ((τ (f u) - 1) a b)‖ := by
      simp only [Matrix.sub_apply, map_sub]
      exact (((hτ a b).comp c).sub continuous_const).norm
    exact c'.continuousAt.eventually_le_const (by simpa [e] using h0)
  exact Subgroup.isOpen_of_mem_nhds _ (g := 1) ((k id continuous_id rfl).and (k _ continuous_inv inv_one))
theorem sec (j : Γ →* G) (U : Subgroup G) (fr : ∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1) :
    ∃ s : G → G, (∀ g, s g ∈ U) ∧ ∀ γ g, ∀ u ∈ U, s (j γ * g * u) = s g * u := by
  have ex : ∀ g, ∃ u ∈ U, ∃ γ, g = j γ * (DoubleCoset.mk j.range U g).out * u := fun g => by
    obtain ⟨_, u, ⟨γ, rfl⟩, hu, e⟩ := CompatibilityTheory.DoubleCoset.mk_out_eq_mul j.range U g
    exact ⟨u⁻¹, inv_mem hu, γ⁻¹, by rw [e, map_inv]; group⟩
  choose s hs c hc using ex
  refine ⟨s, hs, fun γ g u hu => ?_⟩
  have h1 := hc (j γ * g * u)
  rw [← (CompatibilityTheory.DoubleCoset.eq j.range U g _).2 ⟨_, ⟨γ, rfl⟩, u, hu, rfl⟩] at h1
  have h2 := hc g
  generalize (DoubleCoset.mk j.range U g).out = x at h1 h2
  generalize s (j γ * g * u) = v, c (j γ * g * u) = δ, hs (j γ * g * u) = hv at h1
  have e : x⁻¹ * j (δ⁻¹ * γ * c g) * x = v * (s g * u)⁻¹ := by
    have : v = x⁻¹ * (j δ)⁻¹ * (j γ * (j (c g) * x * s g) * u) := by rw [← h2, h1]; group
    rw [this, map_mul, map_mul, map_inv]; group
  have := fr _ x (e ▸ mul_mem hv (inv_mem (mul_mem (hs g) hu)))
  rw [this, map_one, mul_one, inv_mul_cancel, eq_comm, mul_inv_eq_one] at e
  exact e
theorem four {N : ℕ} [NeZero N] {V : Type} [AddCommGroup V] [Module ℂ V] (c : ZMod N → V)
    (h : ∀ ψ : AddChar (ZMod N) ℂ, ψ ≠ 1 → ∑ z, ψ z • c z = 0) : ∑ z, c z = (N : ℂ) • c 0 := by
  have k : ∀ z, c z = (N : ℂ)⁻¹ • ZMod.dft c 0 := fun z => by
    conv_lhs => rw [← ZMod.dft.symm_apply_apply c, ZMod.invDFT_apply]
    rw [Finset.sum_eq_single 0 (fun a _ a0 => ?_) (by simp)]
    · simp
    have := h (ZMod.stdAddChar.mulShift (-a)) (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.2 a0))
    rw [ZMod.dft_apply, ← smul_zero (ZMod.stdAddChar (a * z)), ← this]
    simp [mul_comm]
  rw [Finset.sum_congr rfl fun z _ => (k z).trans (k 0).symm]
  simp [Nat.cast_smul_eq_nsmul]
def TT (J : Finset G) : Module.End ℂ (G → κ → ℂ) where
  toFun f x := ∑ a ∈ J, f (x * a)
  map_add' f g := by ext x; simp [Finset.sum_add_distrib]
  map_smul' c f := by ext x; simp [Finset.mul_sum]
theorem ctr_one_TT (J : Finset G) : HasOperatorNormLe₂ ι 1 (TT (κ := κ) J) := fun f r hf x y => by
  rw [one_mul]
  simp only [TT, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  exact padicNorm_sum_le _ _ ((norm_nonneg _).trans (hf x y)) fun a => hf _ _
def tw (τ : G →* Matrix κ κ ℂ) : Module.End ℂ (G → κ → ℂ) where
  toFun F h := τ h⁻¹ *ᵥ F h
  map_add' F F' := by ext h; simp [Matrix.mulVec_add]
  map_smul' c F := by ext h; simp [Matrix.mulVec_smul]
theorem tw_apply (τ : G →* Matrix κ κ ℂ) (F g) : tw τ F g = τ g⁻¹ *ᵥ F g := rfl
theorem twist_apply_mul_right (τ : G →* Matrix κ κ ℂ) (F g u) : tw τ F (g * u) = τ u⁻¹ *ᵥ τ g⁻¹ *ᵥ F (g * u) := by
  rw [tw_apply, mul_inv_rev, map_mul, Matrix.mulVec_mulVec]
theorem tw_ne {τ : G →* Matrix κ κ ℂ} {F} (h : F ≠ 0) : tw τ F ≠ 0 := fun e => h (funext fun g => by
  have : τ g *ᵥ tw τ F g = F g := by rw [tw_apply, Matrix.mulVec_mulVec, ← map_mul]; simp
  rw [← this, e]; simp)
theorem tw_TT {τ : G →* Matrix κ κ ℂ} {J : Finset G} (h : ∀ a ∈ J, τ a = 1) (F) : TT J (tw τ F) = tw τ (TT J F) := by
  funext x
  show ∑ a ∈ J, tw τ F (x * a) = τ x⁻¹ *ᵥ ∑ a ∈ J, F (x * a)
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h' : τ a⁻¹ = 1 := by rw [← mul_one (τ a⁻¹), ← h a ha, ← map_mul, inv_mul_cancel, map_one, h a ha]
  rw [twist_apply_mul_right, h', Matrix.one_mulVec]
theorem tw_left {j : Γ →* G} {τ : G →* Matrix κ κ ℂ} {F : G → κ → ℂ} (h : ∀ γ g, F (j γ * g) = τ (j γ) *ᵥ F g) (γ g) :
    tw τ F (j γ * g) = tw τ F g := by
  rw [tw_apply, tw_apply, h, Matrix.mulVec_mulVec, ← map_mul]; simp
def IsEquivariantSmoothForm [TopologicalSpace G] (j : Γ →* G) (ρ : Γ →* Matrix κ κ ℂ) (F : G → κ → ℂ) : Prop := (∀ γ g, F (j γ * g) = ρ γ *ᵥ F g) ∧
  ∃ U : Subgroup G, IsOpen (U : Set G) ∧ ∀ u ∈ U, ∀ g, F (g * u) = F g
theorem tw_bd [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G} {τ : G →* Matrix κ κ ℂ}
    (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q)
    (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b)) {F} (hF : IsEquivariantSmoothForm j (τ.comp j) F) : ∃ r, 0 < r ∧ Bd ι (tw τ F) r := by
  obtain ⟨Q, cQ, hQ⟩ := hc
  obtain ⟨U, oU, hU⟩ := hF.2
  have lc : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [(oU.preimage (continuous_const_mul x⁻¹)).mem_nhds (show x⁻¹ * x ∈ U by simp)] with y hy
    rw [← hU _ hy x]; simp
  have c : Continuous fun g => fun a => ι.symm (tw τ F g a) := continuous_pi fun a => by
    simp only [tw_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
    exact continuous_finsetSum _ fun z _ => ((hτ _ _).comp continuous_inv).mul (lc.comp fun v => ι.symm (v z)).continuous
  obtain ⟨r, r0, hr⟩ := (cQ.image c).isBounded.exists_pos_norm_le
  refine ⟨r, r0, fun x y => ?_⟩
  obtain ⟨γ, q, hq, rfl⟩ := hQ x
  rw [tw_left hF.1]
  exact (norm_le_pi_norm (fun a => ι.symm (tw τ F q a)) y).trans (hr _ ⟨q, hq, rfl⟩)
end UnitaryTraceFormula.SmallMatrixCongruences
end
end
section
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement UnitarySimilitudeShimura.Cl
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.SmallMatrixCongruences
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {G Γ κ κ' : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G}
theorem eigenvalues_mem_finite_extension (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q) {ρ : Γ →* Matrix κ κ ℂ}
    (E₀ : IntermediateField ℚ_[l] (Ql l)) [FiniteDimensional ℚ_[l] E₀] (hρ : ∀ γ a b, ι.symm (ρ γ a b) ∈ E₀) {F}
    (hF : IsEquivariantSmoothForm j ρ F) (F0 : F ≠ 0) {I : Type} (JJ : I → Finset G) (t : I → ℂ) (ht : ∀ i, TT (JJ i) F = t i • F) :
    ∃ E' : IntermediateField ℚ_[l] (Ql l), FiniteDimensional ℚ_[l] E' ∧ ∀ i, ι.symm (t i) ∈ E' := by
  obtain ⟨Q, cQ, hQ⟩ := hc
  obtain ⟨U, oU, hU⟩ := hF.2
  obtain ⟨Y, hY⟩ := cQ.elim_finite_subcover (fun a => {x | a⁻¹ * x ∈ U}) (fun a => oU.preimage (continuous_const_mul _))
    (fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩)
  let s : Set (Ql l) := Set.range fun p : Y × κ => ι.symm (F p.1 p.2)
  haveI : Finite s := Set.finite_range _
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ_[l]) (S := s) fun x _ => Algebra.IsIntegral.isIntegral x
  let E' := E₀ ⊔ IntermediateField.adjoin ℚ_[l] s
  have v : ∀ g a, ι.symm (F g a) ∈ E' := fun g a => by
    obtain ⟨γ, q, hq, rfl⟩ := hQ g
    obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.1 (hY hq)
    have : F q = F x := by rw [← hU _ h x]; simp
    rw [hF.1, this]
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    exact sum_mem fun b _ => mul_mem ((le_sup_left : E₀ ≤ E') (hρ γ a b))
      ((le_sup_right : _ ≤ E') (IntermediateField.subset_adjoin _ _ ⟨(⟨x, hx⟩, b), rfl⟩))
  refine ⟨E', inferInstance, fun i => ?_⟩
  obtain ⟨g, hg⟩ := Function.ne_iff.1 F0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hg
  have e : (∑ x ∈ JJ i, F (g * x)) a = t i * F g a := congrFun (congrFun (ht i) g) a
  have n : ι.symm (F g a) ≠ 0 := by simpa using ha
  rw [show ι.symm (t i) = ι.symm (t i * F g a) / ι.symm (F g a) by rw [map_mul]; field_simp, ← e, Finset.sum_apply, map_sum]
  exact div_mem (sum_mem fun x _ => v _ _) (v _ _)
theorem core [Nonempty κ'] (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q)
    {τ : G →* Matrix κ κ ℂ} {τ' : G →* Matrix κ' κ' ℂ} (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b))
    (hτ' : ∀ a b, Continuous fun g => ι.symm (τ' g a b)) {F} (hl : ∀ γ g, F (j γ * g) = τ (j γ) *ᵥ F g) (F0 : F ≠ 0)
    (W₀ : Subgroup G) (oW : IsOpen (W₀ : Set G)) (hW : ∀ u ∈ W₀, ∀ g, F (g * u) = F g)
    (U₀ : Set G) (hU : ∀ g ∈ U₀, g ∈ W₀ ∧ τ g = 1 ∧ τ' g = 1) {I : Type} (JJ : I → Finset G)
    (hJ : ∀ i, ∀ g ∈ JJ i, τ g = 1 ∧ τ' g = 1) (t : I → ℂ) (ht : ∀ i, TT (JJ i) F = t i • F) {β : Type} (P : β → (I → ℂ) → Prop)
    (lev : ∀ W : Subgroup G, IsOpen (W : Set G) → U₀ ⊆ W → ∀ k₀, ∃ (U : Subgroup G) (k : ℕ) (χ : G → ZMod (l ^ k)), U ≤ W ∧
      k₀ ≤ k ∧ (∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod (l ^ k)) ℂ, ψ ≠ 1 → ∀ Φ : G → κ' → ℂ, (∀ γ g, Φ (j γ * g) = τ' (j γ) *ᵥ Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = ψ (χ u) • Φ g) → Φ ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm j (τ'.comp j) Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, P b s ∧ ∀ i, TT (JJ i) Ψ = s i • Ψ}) :
    ∃ α : I → Ol l, (∀ i, ι (α i) = t i) ∧ ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (y : J → β) (b : J → I → Ol l),
      (∀ x, P (y x) fun i => ι (b x i)) ∧
      ∀ Q, (∀ x, MvPolynomial.eval (b x) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q := by
  obtain ⟨r, r0, hr⟩ := tw_bd (ι := ι) hc hτ (F := F) ⟨hl, W₀, oW, hW⟩
  have TF : ∀ i, TT (JJ i) (tw τ F) = t i • tw τ F := fun i => by rw [tw_TT fun a h => (hJ i a h).1, ht, map_smul]
  let α : I → Ol l := fun i => ⟨ι.symm (t i), int_eig (ctr_one_TT _) hr (tw_ne F0) (TF i)⟩
  have hα : ∀ i, ι (α i) = t i := fun i => ι.apply_symm_apply _
  refine ⟨α, hα, fun m => ?_⟩
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 (tw_ne (τ := τ) F0)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  have p0 : 0 < ‖ι.symm (tw τ F x₀ a)‖ := norm_pos_iff.2 (by simpa using ha)
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have l1 : ‖(l : Ql l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']; exact Padic.norm_p_lt_one
  set ε := ‖(l : Ql l) ^ m‖ * ‖ι.symm (tw τ F x₀ a)‖ / r with hε
  have ε0 : 0 < ε := div_pos (mul_pos (norm_pos_iff.2 (pow_ne_zero _ l0)) p0) r0
  have ε1 : ε ≤ 1 := (div_le_one r0).2 ((mul_le_of_le_one_left p0.le (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l1.le)).trans (hr _ _))
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one ε0 l1
  obtain ⟨U, k, χ, UW, kk, fr, χm, up⟩ := lev (W₀ ⊓ NearIdentitySubgroup ι τ ε ε0.le ε1 ⊓ NearIdentitySubgroup ι τ' ε ε0.le ε1)
    ((oW.inter (isOpen_We hτ ε0 ε1)).inter (isOpen_We hτ' ε0 ε1))
    (fun g hg => ⟨⟨(hU g hg).1, mem_We_of_eq_one (hU g hg).2.1⟩, mem_We_of_eq_one (hU g hg).2.2⟩) k₀
  haveI : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨s, sU, hs⟩ := sec j U fr
  let h : G → ℂ := fun g => tw τ F g a
  let f : G → κ' → ℂ := fun g _ => h g
  let H : G → κ' → ℂ := fun g => h (g * (s g)⁻¹) • τ' (s g)⁻¹ *ᵥ fun _ => 1
  let Φ : AddChar (ZMod (l ^ k)) ℂ → G → κ' → ℂ := fun ψ g => ψ (χ (s g)) • h (g * (s g)⁻¹) • τ' (g * (s g)⁻¹) *ᵥ fun _ => 1
  let Hz : ZMod (l ^ k) → G → κ' → ℂ := fun z g => if χ (s g) = z then H g else 0
  have e1 : ∀ ψ, tw τ' (Φ ψ) = ∑ z, ψ z • Hz z := fun ψ => funext fun g => by
    simp only [tw_apply, Φ, Hz, H, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul,
      inv_mul_cancel_left, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : ∑ z, Hz z = H := funext fun g => by simp [Hz, Finset.sum_apply]
  have b1 : Bd ι (f - H) (ε * r) := fun g y => by
    have w := UW (sU g)
    have q1 : tw τ F g = τ (s g)⁻¹ *ᵥ tw τ F (g * (s g)⁻¹) := by
      conv_lhs => rw [← inv_mul_cancel_right g (s g), twist_apply_mul_right, hW _ w.1.1]
      rfl
    have q : (f - H) g y = ((τ (s g)⁻¹ - 1) *ᵥ tw τ F (g * (s g)⁻¹)) a +
        (-h (g * (s g)⁻¹)) * ((τ' (s g)⁻¹ - 1) *ᵥ fun _ => 1) y := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← q1, Pi.sub_apply, f, H, h, Pi.smul_apply, smul_eq_mul]
      ring
    rw [q]
    refine nm_add (padicNorm_mulVec_le w.1.2.2 (hr _) a) ((padicNorm_mul_le (c := r) (d := ε * 1) ?_ (padicNorm_mulVec_le w.2.2 (by simp) y)).trans (by linarith))
    simpa using hr _ a
  have b2 : Bd ι (Hz 0) r := fun g y => by
    by_cases e : χ (s g) = 0
    · have := ((show Bd ι f r from fun g _ => hr g a).add ((b1.smul (-1)).mono (s := r) fun _ => by
        simpa using mul_le_of_le_one_left r0.le ε1)) g y
      simpa [Hz, e] using this
    · simpa [Hz, e] using r0.le
  have sp : ∀ ψ : {ψ : AddChar (ZMod (l ^ k)) ℂ // ψ ≠ 1}, _ := fun ψ => Submodule.mem_span_set'.1 (up ψ.1 ψ.2 (Φ ψ.1)
    (fun γ g => by
      have := hs γ g 1 (one_mem _)
      rw [mul_one, mul_one] at this
      simp only [Φ, h, this, mul_assoc, tw_left hl, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul])
    fun u hu g => by
      have := hs 1 g u hu
      rw [map_one, one_mul] at this
      simp only [Φ, this, χm _ (sU g) u hu, AddChar.map_add_eq_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left, smul_smul]
      congr 1; ring)
  choose n cf y hy using sp
  choose b s' Pb hb using fun ψ x => (y ψ x).2.2.2
  have hb' : ∀ ψ x i, TT (JJ i) (tw τ' (y ψ x).1) = s' ψ x i • tw τ' (y ψ x).1 := fun ψ x i => by
    rw [tw_TT fun a h => (hJ i a h).2, hb, map_smul]
  let c : (Σ ψ, Fin (n ψ)) → I → Ol l := fun x i => ⟨ι.symm (s' x.1 x.2 i),
    (tw_bd (ι := ι) hc hτ' (y x.1 x.2).2.1).elim fun _ h => int_eig (ctr_one_TT _) h.2 (tw_ne (y x.1 x.2).2.2.1) (hb' _ _ i)⟩
  refine ⟨Σ ψ, Fin (n ψ), inferInstance, fun x => b x.1 x.2, c, fun x => by simpa [c] using Pb x.1 x.2, fun Q hQ => ?_⟩
  obtain ⟨D, d1, d2⟩ := ex_D (ι := ι) (fun i => TT (κ := κ') (JJ i)) (fun i => ctr_one_TT _) Q
  have f1 : D H = ((l ^ k : ℕ) : ℂ) • D (Hz 0) := by
    rw [← e2, map_sum]
    refine four (fun z => D (Hz z)) fun ψ h1 => ?_
    simp only [← map_smul, ← map_sum, ← e1]
    rw [← hy ⟨ψ, h1⟩, map_sum, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_smul, map_smul, d2 _ (c ⟨⟨ψ, h1⟩, x⟩) fun i => by simpa [c] using hb' _ x i, hQ]
    simp
  have f2 : D f = ι (MvPolynomial.eval α Q : Ol l) • f := d2 f α fun i => funext fun g => funext fun z => by
    have := congrFun (congrFun (TF i) g) a
    simpa [TT, f, h, hα] using this
  have f3 : Bd ι (D f) (ε * r) := by
    rw [← sub_add_cancel f H, map_add, f1]
    refine ((d1 _ _ b1).mono fun _ => by linarith).add (((d1 _ _ b2).smul _).mono fun _ => ?_)
    rw [map_natCast, Nat.cast_pow, norm_pow, one_mul]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (norm_nonneg _) l1.le kk).trans hk₀.le) r0.le
  have := f3 x₀ (Classical.arbitrary _)
  rw [f2, hε, div_mul_cancel₀ _ r0.ne'] at this
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, RingEquiv.symm_apply_apply, f, h] at this
  have h3 := le_of_mul_le_mul_right this p0
  refine ⟨⟨(MvPolynomial.eval α Q : Ol l) / (l : Ql l) ^ m, mem_Ol.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h3 (norm_nonneg _)
  · push_cast; field_simp
end UnitaryTraceFormula.SmallMatrixCongruences
end
end
section
open scoped Matrix Classical Topology
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.RationalDefiniteModel
open UnitaryTraceFormula.SmallMatrixCongruences
variable {G Γ κ : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ] [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G}
theorem nf_ext (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q) {ρ : Γ →* Matrix κ κ ℂ}
    (A : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] (hρ : ∀ γ a b, ρ γ a b ∈ A) {F : G → κ → ℂ}
    (hF : IsEquivariantSmoothForm j ρ F) (F0 : F ≠ 0) (T : Set ℂ) (ht : ∀ t ∈ T, ∃ J : Finset G, TT J F = t • F) :
    ∃ M : IntermediateField ℚ ℂ, FiniteDimensional ℚ M ∧ A ≤ M ∧ T ⊆ M := by
  obtain ⟨Q, cQ, hQ⟩ := hc
  obtain ⟨U, oU, hU⟩ := hF.2
  obtain ⟨Y, hY⟩ := cQ.elim_finite_subcover (fun a => {x | a⁻¹ * x ∈ U}) (fun a => oU.preimage (continuous_const_mul _))
    (fun x _ => Set.mem_iUnion.2 ⟨x, by simp⟩)
  let Z : Set ℂ := Set.range fun p : Y × κ => F p.1 p.2
  haveI : Finite Z := Set.finite_range _
  let Am : Submodule ℚ ℂ := Subalgebra.toSubmodule A.toSubalgebra
  let L : Submodule ℚ ℂ := Am * Submodule.span ℚ Z
  have fL : L.FG := Submodule.FG.mul (Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite ℚ A)))
    (Submodule.fg_span (Set.toFinite Z))
  have v : ∀ g a, F g a ∈ L := fun g a => by
    obtain ⟨γ, q, hq, rfl⟩ := hQ g
    obtain ⟨x, hx, h⟩ := Set.mem_iUnion₂.1 (hY hq)
    have : F q = F x := by rw [← hU _ h x]; simp
    rw [hF.1, this]
    simp only [Matrix.mulVec, dotProduct]
    exact sum_mem fun b _ => Submodule.mul_mem_mul (hρ γ a b) (Submodule.subset_span ⟨(⟨x, hx⟩, b), rfl⟩)
  have kL : ∀ k ∈ A, ∀ x ∈ L, k * x ∈ L := fun k hk x hx => by
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha z hz =>
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (show k * a ∈ Am from A.mul_mem hk ha) hz
    | add x _ y _ hx hy => rw [mul_add]; exact add_mem hx hy
  have tL : ∀ t ∈ T, ∀ x ∈ L, t * x ∈ L := fun t htT x hx => by
    obtain ⟨J, hJ⟩ := ht t htT
    have hz : ∀ z ∈ Submodule.span ℚ Z, t * z ∈ L := fun z hz => by
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨p, rfl⟩ := hx
        have e : (∑ x ∈ J, F (p.1.1 * x)) p.2 = t * F p.1 p.2 := congrFun (congrFun hJ p.1) p.2
        show t * F p.1 p.2 ∈ L
        rw [← e, Finset.sum_apply]
        exact sum_mem fun x _ => v _ _
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | smul c x _ hx => rw [mul_smul_comm]; exact L.smul_mem c hx
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem a ha z hz' =>
      rw [mul_left_comm]
      exact kL a ha _ (hz z hz')
    | add x _ y _ hx hy => rw [mul_add]; exact add_mem hx hy
  let R := Algebra.adjoin ℚ ((A : Set ℂ) ∪ T)
  have hR : ∀ r ∈ R, ∀ x ∈ L, r * x ∈ L := fun r hr => by
    induction hr using Algebra.adjoin_induction with
    | mem r hr => exact fun x hx => hr.elim (fun h => kL r h x hx) fun h => tL r h x hx
    | algebraMap q => exact fun x hx => by rw [← Algebra.smul_def]; exact L.smul_mem q hx
    | add a b _ _ ha hb => exact fun x hx => by rw [add_mul]; exact add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb => exact fun x hx => by rw [mul_assoc]; exact ha _ (hb x hx)
  obtain ⟨g, hg⟩ := Function.ne_iff.1 F0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hg
  let ψ : R →ₗ[ℚ] L :=
    { toFun := fun r => ⟨r.1 * F g a, hR _ r.2 _ (v g a)⟩
      map_add' := fun x y => Subtype.ext (by simp [add_mul])
      map_smul' := fun c x => Subtype.ext (by simp) }
  have iψ : Function.Injective ψ := fun x y e => Subtype.ext (mul_right_cancel₀ (show F g a ≠ 0 from ha) (congrArg Subtype.val e))
  haveI : Module.Finite ℚ L := Module.Finite.iff_fg.2 fL
  haveI : Module.Finite ℚ R := Module.Finite.of_injective ψ iψ
  have al : ∀ x ∈ (A : Set ℂ) ∪ T, IsAlgebraic ℚ x := fun x hx => by
    have : IsIntegral ℚ (⟨x, Algebra.subset_adjoin hx⟩ : R) := Algebra.IsIntegral.isIntegral _
    exact (this.map R.val).isAlgebraic
  let M := IntermediateField.adjoin ℚ ((A : Set ℂ) ∪ T)
  have e : M.toSubalgebra = R := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic al
  have fM : Module.Finite ℚ M.toSubalgebra := by rw [e]; infer_instance
  exact ⟨M, fM, fun x hx => IntermediateField.subset_adjoin _ _ (.inl hx), fun x hx => IntermediateField.subset_adjoin _ _ (.inr hx)⟩
end UnitaryTraceFormula.RationalDefiniteModel
end
end
section
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement UnitarySimilitudeShimura.Cl UnitaryTraceFormula.SmallMatrixCongruences
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.HeckeEigenvalueField₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {G Γ κ κ' : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G}
theorem norm_matrix_mul_entry_le {X Y Z : Type} [Fintype Y] {A : Matrix X Y ℂ} {B : Matrix Y Z ℂ} {c d : ℝ} (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (hA : ∀ a b, ‖ι.symm (A a b)‖ ≤ c) (hB : ∀ a b, ‖ι.symm (B a b)‖ ≤ d) (a b) : ‖ι.symm ((A * B) a b)‖ ≤ c * d :=
  padicNorm_sum_le _ _ (mul_nonneg c0 d0) fun _ => padicNorm_mul_le (hA _ _) (hB _ _)
theorem padicNorm_mulVec_le_of_nonneg {X Y : Type} [Fintype Y] {A : Matrix X Y ℂ} {v : Y → ℂ} {c d : ℝ} (c0 : 0 ≤ c) (d0 : 0 ≤ d)
    (hA : ∀ a b, ‖ι.symm (A a b)‖ ≤ c) (hv : ∀ a, ‖ι.symm (v a)‖ ≤ d) (a) : ‖ι.symm ((A *ᵥ v) a)‖ ≤ c * d :=
  padicNorm_sum_le _ _ (mul_nonneg c0 d0) fun _ => padicNorm_mul_le (hA _ _) (hv _)
theorem bdd {τ : G →* Matrix κ κ ℂ} (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b)) {K : Set G} (cK : IsCompact K) :
    ∃ c, 0 < c ∧ ∀ g ∈ K, ∀ a b, ‖ι.symm (τ g a b)‖ ≤ c := by
  have c : Continuous fun g => fun x : κ × κ => ι.symm (τ g x.1 x.2) := continuous_pi fun x => hτ _ _
  obtain ⟨r, r0, hr⟩ := (cK.image c).isBounded.exists_pos_norm_le
  exact ⟨r, r0, fun g hg a b => (norm_le_pi_norm (fun x : κ × κ => ι.symm (τ g x.1 x.2)) (a, b)).trans (hr _ ⟨g, hg, rfl⟩)⟩
theorem exW {τ : G →* Matrix κ κ ℂ} {τ' : G →* Matrix κ' κ' ℂ} (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b))
    (hτ' : ∀ a b, Continuous fun g => ι.symm (τ' g a b)) (A : Matrix κ' κ ℂ) (K : Subgroup G) (cK : IsCompact (K : Set G))
    (oK : IsOpen (K : Set G)) {ε : ℝ} (ε0 : 0 < ε) : ∃ W : Subgroup G, IsOpen (W : Set G) ∧
      (∀ g ∈ K, A * τ g = τ' g * A → g ∈ W) ∧ ∀ u ∈ W, ∀ a b, ‖ι.symm ((A * τ u - τ' u * A) a b)‖ ≤ ε := by
  obtain ⟨c, c0, hc⟩ := bdd hτ cK
  obtain ⟨c', c0', hc'⟩ := bdd hτ' cK
  let W : Subgroup G :=
    { carrier := {u | u ∈ K ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ a b, ‖ι.symm ((τ' x * (A * τ u - τ' u * A) * τ y) a b)‖ ≤ ε}
      one_mem' := ⟨one_mem _, fun x _ y _ a b => by simpa using ε0.le⟩
      mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1, fun x hx y hy a b => by
        have e : τ' x * (A * τ (u * v) - τ' (u * v) * A) * τ y =
            τ' x * (A * τ u - τ' u * A) * τ (v * y) + τ' (x * u) * (A * τ v - τ' v * A) * τ y := by
          simp only [map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
        rw [e]
        exact nm_add (hu.2 x hx _ (mul_mem hv.1 hy) a b) (hv.2 _ (mul_mem hx hu.1) y hy a b)⟩
      inv_mem' := fun {u} hu => ⟨inv_mem hu.1, fun x hx y hy a b => by
        have e : τ' x * (A * τ u⁻¹ - τ' u⁻¹ * A) * τ y = -(τ' (x * u⁻¹) * (A * τ u - τ' u * A) * τ (u⁻¹ * y)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← map_mul, mul_inv_cancel_left, neg_sub]
          simp only [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel_right]
        rw [e, Matrix.neg_apply, map_neg, norm_neg]
        exact hu.2 _ (mul_mem hx (inv_mem hu.1)) _ (mul_mem (inv_mem hu.1) hy) a b⟩ }
  refine ⟨W, ?_, fun g hg e => ⟨hg, fun x _ y _ a b => by simpa [e] using ε0.le⟩, fun u hu a b => by
    simpa using hu.2 1 (one_mem _) 1 (one_mem _) a b⟩
  have k : ∀ᶠ u in 𝓝 1, ∀ a b, ‖ι.symm ((A * τ u - τ' u * A) a b)‖ ≤ ε / (c' * c) := by
    simp only [Filter.eventually_all]
    intro a b
    have c' : Continuous fun u => ‖ι.symm ((A * τ u - τ' u * A) a b)‖ := by
      simp only [Matrix.sub_apply, map_sub, Matrix.mul_apply, map_sum, map_mul]
      exact ((continuous_finsetSum _ fun z _ => continuous_const.mul (hτ _ _)).sub
        (continuous_finsetSum _ fun z _ => (hτ' _ _).mul continuous_const)).norm
    exact c'.continuousAt.eventually_le_const (by simp; positivity)
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [k, oK.mem_nhds (one_mem K)] with u h1 h2
  refine ⟨h2, fun x hx y hy a b => (norm_matrix_mul_entry_le (by positivity) c0.le (norm_matrix_mul_entry_le c0'.le (by positivity) (hc' x hx) h1) (hc y hy) a b).trans_eq ?_⟩
  field_simp
theorem core (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q)
    {τ : G →* Matrix κ κ ℂ} {τ' : G →* Matrix κ' κ' ℂ} (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b))
    (hτ' : ∀ a b, Continuous fun g => ι.symm (τ' g a b)) {F} (hl : ∀ γ g, F (j γ * g) = τ (j γ) *ᵥ F g) (F0 : F ≠ 0)
    (W₀ : Subgroup G) (oW : IsOpen (W₀ : Set G)) (hW : ∀ u ∈ W₀, ∀ g, F (g * u) = F g)
    (K : Subgroup G) (cK : IsCompact (K : Set G)) (oK : IsOpen (K : Set G))
    (U₀ : Set G) (hU : ∀ g ∈ U₀, g ∈ W₀ ∧ g ∈ K)
    (hA : ∀ v : κ → ℂ, v ≠ 0 → ∃ A : Matrix κ' κ ℂ, A *ᵥ v ≠ 0 ∧ ∀ g ∈ U₀, A * τ g = τ' g * A) {I : Type} (JJ : I → Finset G)
    (hJ : ∀ i, ∀ g ∈ JJ i, τ g = 1 ∧ τ' g = 1) (t : I → ℂ) (ht : ∀ i, TT (JJ i) F = t i • F) {β : Type} (P : β → (I → ℂ) → Prop)
    (lev : ∀ W : Subgroup G, IsOpen (W : Set G) → U₀ ⊆ W → ∀ k₀, ∃ (U : Subgroup G) (k : ℕ) (χ : G → ZMod (l ^ k)), U ≤ W ∧
      k₀ ≤ k ∧ (∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod (l ^ k)) ℂ, ψ ≠ 1 → ∀ Φ : G → κ' → ℂ, (∀ γ g, Φ (j γ * g) = τ' (j γ) *ᵥ Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = ψ (χ u) • Φ g) → Φ ∈ Submodule.span ℂ {Ψ | IsEquivariantSmoothForm j (τ'.comp j) Ψ ∧ Ψ ≠ 0 ∧
          ∃ b s, P b s ∧ ∀ i, TT (JJ i) Ψ = s i • Ψ}) :
    ∃ α : I → Ol l, (∀ i, ι (α i) = t i) ∧ ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (y : J → β) (b : J → I → Ol l),
      (∀ x, P (y x) fun i => ι (b x i)) ∧
      ∀ Q, (∀ x, MvPolynomial.eval (b x) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q := by
  obtain ⟨r, r0, hr⟩ := tw_bd (ι := ι) hc hτ (F := F) ⟨hl, W₀, oW, hW⟩
  have TF : ∀ i, TT (JJ i) (tw τ F) = t i • tw τ F := fun i => by rw [tw_TT fun a h => (hJ i a h).1, ht, map_smul]
  let α : I → Ol l := fun i => ⟨ι.symm (t i), int_eig (ctr_one_TT _) hr (tw_ne F0) (TF i)⟩
  have hα : ∀ i, ι (α i) = t i := fun i => ι.apply_symm_apply _
  refine ⟨α, hα, fun m => ?_⟩
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 (tw_ne (τ := τ) F0)
  obtain ⟨A, A0, A1⟩ := hA _ hx
  obtain ⟨a, ha⟩ := Function.ne_iff.1 A0
  let f : G → κ' → ℂ := fun g => A *ᵥ tw τ F g
  let cA := ‖fun x : κ' × κ => ι.symm (A x.1 x.2)‖
  have hf : Bd ι f (cA * r) := fun g y => padicNorm_mulVec_le_of_nonneg (norm_nonneg _) r0.le
    (fun a b => norm_le_pi_norm (fun x : κ' × κ => ι.symm (A x.1 x.2)) (a, b)) (hr g) y
  generalize cA * r = r' at hf
  have p0 : 0 < ‖ι.symm (f x₀ a)‖ := norm_pos_iff.2 (by simpa using ha)
  have r0' : 0 < r' := p0.trans_le (hf _ _)
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have l1 : ‖(l : Ql l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']; exact Padic.norm_p_lt_one
  set η := ‖(l : Ql l) ^ m‖ * ‖ι.symm (f x₀ a)‖ with hη
  have η0 : 0 < η := mul_pos (norm_pos_iff.2 (pow_ne_zero _ l0)) p0
  have η1 : η ≤ r' := (mul_le_of_le_one_left p0.le (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l1.le)).trans (hf _ _)
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos η0 r0') l1
  obtain ⟨W₁, o1, w1, w2⟩ := exW hτ hτ' A K cK oK (div_pos η0 r0)
  obtain ⟨U, k, χ, UW, kk, fr, χm, up⟩ := lev (W₀ ⊓ W₁) (oW.inter o1) (fun g hg => ⟨(hU g hg).1, w1 g (hU g hg).2 (A1 g hg)⟩) k₀
  haveI : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨s, sU, hs⟩ := sec j U fr
  let H : G → κ' → ℂ := fun g => τ' (s g)⁻¹ *ᵥ f (g * (s g)⁻¹)
  let Φ : AddChar (ZMod (l ^ k)) ℂ → G → κ' → ℂ := fun ψ g => ψ (χ (s g)) • τ' (g * (s g)⁻¹) *ᵥ f (g * (s g)⁻¹)
  let Hz : ZMod (l ^ k) → G → κ' → ℂ := fun z g => if χ (s g) = z then H g else 0
  have fl : ∀ γ g, f (j γ * g) = f g := fun γ g => by simp only [f, tw_left hl]
  have e1 : ∀ ψ, tw τ' (Φ ψ) = ∑ z, ψ z • Hz z := fun ψ => funext fun g => by
    simp only [tw_apply, Φ, Hz, H, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul,
      inv_mul_cancel_left, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : ∑ z, Hz z = H := funext fun g => by simp [Hz, Finset.sum_apply]
  have b1 : Bd ι (f - H) η := fun g y => by
    have w := UW (sU g)
    have q1 : tw τ F g = τ (s g)⁻¹ *ᵥ tw τ F (g * (s g)⁻¹) := by
      conv_lhs => rw [← inv_mul_cancel_right g (s g), twist_apply_mul_right, hW _ w.1]
      rfl
    have q : (f - H) g = (A * τ (s g)⁻¹ - τ' (s g)⁻¹ * A) *ᵥ tw τ F (g * (s g)⁻¹) := by
      simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← q1, Pi.sub_apply, f, H]
    rw [q]
    exact (padicNorm_mulVec_le_of_nonneg (div_pos η0 r0).le r0.le (w2 _ (inv_mem w.2)) (hr _) y).trans_eq (div_mul_cancel₀ _ r0.ne')
  have b2 : Bd ι (Hz 0) r' := fun g y => by
    by_cases e : χ (s g) = 0
    · have := (hf.add ((b1.smul (-1)).mono (s := r') fun _ => by simpa using η1)) g y
      simpa [Hz, e] using this
    · simpa [Hz, e] using r0'.le
  have sp : ∀ ψ : {ψ : AddChar (ZMod (l ^ k)) ℂ // ψ ≠ 1}, _ := fun ψ => Submodule.mem_span_set'.1 (up ψ.1 ψ.2 (Φ ψ.1)
    (fun γ g => by
      have := hs γ g 1 (one_mem _)
      rw [mul_one, mul_one] at this
      simp only [Φ, this, mul_assoc, fl, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul])
    fun u hu g => by
      have := hs 1 g u hu
      rw [map_one, one_mul] at this
      simp only [Φ, this, χm _ (sU g) u hu, AddChar.map_add_eq_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left, smul_smul]
      congr 1; ring)
  choose n cf y hy using sp
  choose b s' Pb hb using fun ψ x => (y ψ x).2.2.2
  have hb' : ∀ ψ x i, TT (JJ i) (tw τ' (y ψ x).1) = s' ψ x i • tw τ' (y ψ x).1 := fun ψ x i => by
    rw [tw_TT fun a h => (hJ i a h).2, hb, map_smul]
  let c : (Σ ψ, Fin (n ψ)) → I → Ol l := fun x i => ⟨ι.symm (s' x.1 x.2 i),
    (tw_bd (ι := ι) hc hτ' (y x.1 x.2).2.1).elim fun _ h => int_eig (ctr_one_TT _) h.2 (tw_ne (y x.1 x.2).2.2.1) (hb' _ _ i)⟩
  refine ⟨Σ ψ, Fin (n ψ), inferInstance, fun x => b x.1 x.2, c, fun x => by simpa [c] using Pb x.1 x.2, fun Q hQ => ?_⟩
  obtain ⟨D, d1, d2⟩ := ex_D (ι := ι) (fun i => TT (κ := κ') (JJ i)) (fun i => ctr_one_TT _) Q
  have f1 : D H = ((l ^ k : ℕ) : ℂ) • D (Hz 0) := by
    rw [← e2, map_sum]
    refine four (fun z => D (Hz z)) fun ψ h1 => ?_
    simp only [← map_smul, ← map_sum, ← e1]
    rw [← hy ⟨ψ, h1⟩, map_sum, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_smul, map_smul, d2 _ (c ⟨⟨ψ, h1⟩, x⟩) fun i => by simpa [c] using hb' _ x i, hQ]
    simp
  have f2 : D f = ι (MvPolynomial.eval α Q : Ol l) • f := d2 f α fun i => funext fun g => by
    have : ∑ x ∈ JJ i, tw τ F (g * x) = t i • tw τ F g := congrFun (TF i) g
    show ∑ x ∈ JJ i, A *ᵥ tw τ F (g * x) = ι (α i) • A *ᵥ tw τ F g
    rw [← Matrix.mulVec_sum, this, hα, Matrix.mulVec_smul]
  have f3 : Bd ι (D f) η := by
    rw [← sub_add_cancel f H, map_add, f1]
    refine ((d1 _ _ b1).mono fun _ => by linarith).add (((d1 _ _ b2).smul _).mono fun _ => ?_)
    rw [map_natCast, Nat.cast_pow, norm_pow, one_mul]
    exact (le_div_iff₀ r0').1 ((pow_le_pow_of_le_one (norm_nonneg _) l1.le kk).trans hk₀.le)
  have := f3 x₀ a
  rw [f2, hη] at this
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, RingEquiv.symm_apply_apply] at this
  have h3 := le_of_mul_le_mul_right this p0
  refine ⟨⟨(MvPolynomial.eval α Q : Ol l) / (l : Ql l) ^ m, mem_Ol.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h3 (norm_nonneg _)
  · push_cast; field_simp
end Crystallinity.HeckeEigenvalueField₂
end
end
