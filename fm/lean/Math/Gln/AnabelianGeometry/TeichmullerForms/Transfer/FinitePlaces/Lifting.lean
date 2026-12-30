import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.TraceMaps
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.ApproximateSolutions
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.ColonCapturing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
open Filter

variable {W : Type} [Field W] [Algebra Qbar W] {d ℓ : ℕ} {v : AbsoluteValue Qbar ℝ}
  {Ω : Type} [Field Ω] [Algebra Qbar Ω]

open MvPolynomial (aeval)

theorem abs_sum_le (hv : IsAbove v ℓ) {ι : Type} [Fintype ι] {f : ι → Qbar} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, v (f i) ≤ ε) : v (∑ i, f i) ≤ ε :=
  Finset.sum_induction f (v · ≤ ε) (fun _ _ a b => (hv.isNonarchimedean _ _).trans (max_le a b))
    (by simpa using hε) fun i _ => h i

variable (v) in
structure Test (x : Fin d → Ω) where
  s : Ω
  q : ℕ
  m : ℕ
  pos : 0 < q
  mem : s ∈ integers v x
  degree : s ^ q ∈ degreeLE x m

def Test.Admits {x : Fin d → Ω} (τ : Test v x) (Q : MvPolynomial (Fin d) Qbar) : Prop :=
  (∀ α, v (Q.coeff α) ≤ 1) ∧ Q.totalDegree ≤ τ.m / τ.q

theorem exists_relations (hv : IsAbove v ℓ) (x : Fin d → Ω) {ι : Type} [Fintype ι] (s : ι → Ω) :
    ∃ (n : ℕ) (r : Fin n → ι → MvPolynomial (Fin d) Qbar), (∀ k i α, v ((r k i).coeff α) ≤ 1) ∧
      (∀ k, ∑ i, aeval x (r k i) * s i = 0) ∧ ∀ a : ι → MvPolynomial (Fin d) Qbar,
        (∀ k, ∑ i, r k i * a i = 0) → ∀ r' : ι → MvPolynomial (Fin d) Qbar,
          ∑ i, aeval x (r' i) * s i = 0 → ∑ i, r' i * a i = 0 := by
  let _ : Algebra (MvPolynomial (Fin d) Qbar) Ω := (aeval x).toRingHom.toAlgebra
  obtain ⟨n, r, hr⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian
    (LinearMap.ker (Fintype.linearCombination (MvPolynomial (Fin d) Qbar) s)))
  obtain ⟨ε, hε, h⟩ := exists_smul_coeff_le v fun k : Fin n × ι => r k.1 k.2
  obtain ⟨c, hc, hcε⟩ := hv.exists_btwn le_rfl hε
  refine ⟨n, fun k i => c • r k i, fun k i => h c hcε.le (k, i), fun k => ?_, fun a ha r' h' => ?_⟩
  · have : ∑ i, aeval x (r k i) * s i = 0 := hr.le (Submodule.subset_span ⟨k, rfl⟩)
    simp [← Finset.smul_sum, this]
  · refine (Submodule.span_le (p := LinearMap.ker (Fintype.linearCombination _ a))).2
      (Set.range_subset_iff.2 fun k => ?_) (hr.ge (x := r') h')
    change ∑ i, r k i * a i = 0
    simpa [← Finset.smul_sum, v.pos_iff.1 hc] using ha k

theorem exists_approximate [IsAlgClosed Ω] (hv : IsAbove v ℓ) (C : Coordinates Ω d) {ι κ : Type}
    [Fintype ι] [Fintype κ] (τ : ι → Test v C.x) (r : κ → ι → MvPolynomial (Fin d) Qbar)
    (hr₁ : ∀ k i α, v ((r k i).coeff α) ≤ 1) (hr : ∀ k, ∑ i, aeval C.x (r k i) * (τ i).s = 0) :
    ∃ g ∈ integers v C.x, g ≠ 0 ∧ ∀ (γ : Ω) (m : ℕ), 0 < m → γ ^ m = g → ∀ ε > 0,
      ∃ (n : ℕ) (u : Fin n → Ω) (a : Fin n → ι → MvPolynomial (Fin d) Qbar),
        (∀ j, u j ∈ integers v C.x) ∧ (∀ j i, (τ i).Admits (a j i)) ∧
        (∀ j k α, v ((∑ i, r k i * a j i).coeff α) ≤ ε) ∧
        ∀ i, γ * (τ i).s = ∑ j, aeval C.x (a j i) * u j := by
  let _ : Algebra hv.ring (integers v C.x) := ((algebraMap Qbar Ω).restrict hv.ring (integers v C.x)
    fun _ h => integer_of_polynomial (const_mem_polynomials h)).toAlgebra
  let x : Fin d → integers v C.x := fun i => ⟨_, integer_var C.x i⟩
  let j := MvPolynomial.map (σ := Fin d) (algebraMap hv.ring Qbar)
  have hj (Q) : (aeval x Q).1 = aeval C.x (j Q) := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp only [j, MvPolynomial.aeval_C, MvPolynomial.map_C]; rfl
    | add P Q hP hQ => simp only [map_add, Subring.coe_add, hP, hQ]
    | mul_X P i hP =>
      simp only [map_mul, Subring.coe_mul, hP, j, MvPolynomial.aeval_X, MvPolynomial.map_X]; rfl
  have hj₁ (Q α) : v ((j Q).coeff α) ≤ 1 := by rw [MvPolynomial.coeff_map]; exact (Q.coeff α).2
  have : ∀ k i, ∃ Q, j Q = r k i := fun k i =>
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c hc => by
      obtain ⟨α, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
      exact ⟨⟨_, hr₁ k i α⟩, rfl⟩
  choose r' hr' using this
  obtain ⟨q, hq, hdvd⟩ : ∃ q, 0 < q ∧ ∀ i, (τ i).q ∣ q := ⟨∏ i, (τ i).q,
    Finset.prod_pos fun i _ => (τ i).pos, fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  choose e he using hdvd
  obtain ⟨g, hg, H⟩ := colon_capturing (O := hv.ring) hv.prime hq x (fun i => ⟨_, (τ i).mem⟩)
    (fun i => (τ i).m * e i) (fun i => by
      obtain ⟨f, hf, h₀, hd⟩ := exists_equation C hv (τ i).mem (τ i).degree
      refine ⟨f, hf, (integers v C.x).subtype_injective ?_, fun k => ?_⟩
      · rw [Polynomial.hom_eval₂, map_zero, ← h₀]
        congr 1
        exact RingHom.ext fun Q => (hj Q).trans (MvPolynomial.aeval_map_algebraMap Qbar C.x Q)
      · rw [he i, mul_right_comm, mul_right_comm _ (e i)]
        exact Nat.mul_le_mul_right _ (hd k))
    r' (fun k => Subtype.ext (by simpa [hj, hr'] using hr k))
  refine ⟨_, (aeval x g).2, ?_, fun γ m hm hγ ε hε => ?_⟩
  · rw [hj]
    exact (map_ne_zero_iff _ (algebraicIndependent C)).2
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ Subtype.val_injective)).2 hg)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (show v ℓ < 1 by
    rw [hv.apply_eq]; exact inv_lt_one_of_one_lt₀ (mod_cast hv.prime.one_lt))
  obtain ⟨n, u, a', hu⟩ := Submodule.mem_span_set'.1
    (H ⟨γ, integer_of_pow hm (hγ ▸ (aeval x g).2)⟩ m N (dvd_of_eq (Subtype.ext hγ.symm)))
  choose a ha ha' using fun l => (a' l).2
  refine ⟨n, fun l => u l, fun l i => j (a l i), fun l => (u l).2, fun l i => ⟨hj₁ _, ?_⟩,
    fun l k α => ?_, fun i => ?_⟩
  · refine (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans
      ((Nat.le_div_iff_mul_le (x := (a l i).totalDegree) (τ i).pos).2 ?_)
    have := (ha l).1 i
    rw [he i] at hq this
    exact Nat.le_of_mul_le_mul_right (c := e i) (by linarith) (Nat.pos_of_mul_pos_left hq)
  · obtain ⟨Q, hQ⟩ := (ha l).2 k
    have : ∑ i, r k i * j (a l i) = MvPolynomial.C ((ℓ : Qbar) ^ N) * j Q := by
      simpa [hr'] using congrArg j hQ
    rw [this, MvPolynomial.coeff_C_mul, map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) (hj₁ _ _)).trans hN.le
  · simpa [← ha', hj, mul_comm] using congrArg (fun f => (f i).1) hu.symm

variable (v) in
def IsLimit (x : Fin d → Ω) (z : Point Ω) {κ : Type} (b : κ → Ω) (ψ : κ → Qbar) : Prop :=
  ∀ g ∈ integers v x, g ≠ 0 → ∀ ε > 0, ∃ (γ : Ω) (m : ℕ) (z' : Point Ω), 0 < m ∧ γ ^ m = g ∧
    InPolydisc v x 1 z' ∧ (∀ i, v (z' (x i) - z (x i)) ≤ ε) ∧
    ∀ (n : ℕ) (u : Fin n → Ω), (∀ j, u j ∈ integers v x) → ∃ φ : Ω →ₗ[Qbar] Ω,
      (∀ (Q : MvPolynomial (Fin d) Qbar) s, φ (aeval x Q * s) = aeval x Q * φ s) ∧
      (∀ j, φ (u j) ∈ integers v x) ∧ ∀ k, v (ψ k - z' (φ (γ * b k))) ≤ ε

theorem IsLimit.exists_solution [IsAlgClosed Ω] (hv : IsAbove v ℓ) {x : Fin d → Ω} (C : Coordinates Ω d)
    (hC : C.x = x) {z : Point Ω} (hz : InPolydisc v x 1 z) {ι κ : Type} [Fintype ι] (τ : ι → Test v x)
    (e : κ → ι) {c ψ : κ → Qbar} (h : IsLimit v x z (fun k => c k • (τ (e k)).s) ψ) :
    ∃ a : ι → MvPolynomial (Fin d) Qbar, (∀ i, (τ i).Admits (a i)) ∧
      (∀ r : ι → MvPolynomial (Fin d) Qbar, ∑ i, aeval x (r i) * (τ i).s = 0 → ∑ i, r i * a i = 0) ∧
      ∀ k, c k * z (aeval x (a (e k))) = ψ k := by
  subst hC
  obtain ⟨n, r, hr₁, hr, hgen⟩ := exists_relations hv C.x fun i => (τ i).s
  obtain ⟨g, hg, hg₀, H⟩ := exists_approximate hv C τ r hr₁ hr
  have key (ε : ℝ) (hε : 0 < ε) : ∃ a : ι → MvPolynomial (Fin d) Qbar, (∀ i, (τ i).Admits (a i)) ∧
      (∀ k α, v ((∑ i, r k i * a i).coeff α) ≤ ε) ∧
      ∀ k, v (ψ k - c k * z (aeval C.x (a (e k)))) ≤ ε + v (c k) * ε := by
    obtain ⟨γ, m, z', hm, hγ, hz', hnear, h⟩ := h g hg hg₀ ε hε
    obtain ⟨N, u, a, hu, ha, hra, hs⟩ := H γ m hm hγ ε hε
    obtain ⟨φ, hφ, hφu, hψ⟩ := h N u hu
    have hχ j := value_integer hv C hz' (hφu j)
    have hsum {Q : Fin N → MvPolynomial (Fin d) Qbar} {α η} (hη : 0 ≤ η)
        (h : ∀ j, v ((Q j).coeff α) ≤ η) : v ((∑ j, z' (φ (u j)) • Q j).coeff α) ≤ η := by
      rw [MvPolynomial.coeff_sum]
      refine abs_sum_le hv hη fun j => ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (hχ j).2).trans (h j)
    have hadm i : (τ i).Admits (∑ j, z' (φ (u j)) • a j i) :=
      ⟨fun α => hsum zero_le_one fun j => (ha j i).1 α, MvPolynomial.totalDegree_finsetSum_le
        fun j _ => (MvPolynomial.totalDegree_smul_le _ _).trans (ha j i).2⟩
    refine ⟨_, hadm, fun k α => ?_, fun k => ?_⟩
    · convert hsum hε.le fun j => hra j k α using 3
      simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
    have hQ := z'.aeval_mem fun i => (hz' i).1
    have : z' (φ (γ * c k • (τ (e k)).s)) = c k * z' (aeval C.x (∑ j, z' (φ (u j)) • a j (e k))) := by
      simp only [mul_smul_comm, map_smul, z'.value_smul, hs, map_sum, hφ]
      rw [z'.value_sum _ fun j _ => mul_mem (hQ _) (hχ j).1,
        z'.value_sum _ fun j _ => z'.smul_mem _ (hQ _)]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [z'.value_mul (hQ _) (hχ j).1, z'.value_smul, mul_comm]
    refine (v.sub_le _ (z' (φ (γ * c k • (τ (e k)).s))) _).trans (add_le_add (hψ k) ?_)
    rw [this, ← mul_sub, map_mul]
    exact mul_le_mul_of_nonneg_left (value_sub_le hv C hz hz' hε.le hnear
      ((mem_polynomials_iff hv).2 ⟨_, (hadm _).1, rfl⟩)) (v.nonneg _)
  choose a ha hra hψ using fun n : ℕ => key (1 / (n + 1)) (by positivity)
  let P := Submodule.pi .univ fun i => MvPolynomial.restrictTotalDegree (Fin d) Qbar ((τ i).m / (τ i).q)
  have hP {a} : a ∈ P ↔ ∀ i, (a i).totalDegree ≤ (τ i).m / (τ i).q := by
    simp [P, MvPolynomial.mem_restrictTotalDegree]
  have : FiniteDimensional Qbar P :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun i => Module.Finite.iff_fg.1 inferInstance)
  obtain ⟨f, hf₁, hf₂⟩ : ∃ f : Fin n × (Fin d →₀ ℕ) ⊕ κ → (ι → MvPolynomial (Fin d) Qbar) →ₗ[Qbar] Qbar,
      (∀ k α a, f (.inl (k, α)) a = (∑ i, r k i * a i).coeff α) ∧
      ∀ k a, f (.inr k) a = c k * z (aeval C.x (a (e k))) :=
    ⟨Sum.elim (fun k => MvPolynomial.lcoeff Qbar k.2 ∘ₗ ∑ i, LinearMap.mulLeft Qbar (r k.1 i) ∘ₗ .proj i)
      fun k => c k • (aeval fun i => z (C.x i)).toLinearMap ∘ₗ .proj (e k),
      fun k α a => by simp,
      fun k a => by rw [z.value_aeval fun i => (hz i).1]; rfl⟩
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨b, hb, hfb⟩ := exists_exact v {a : ι → MvPolynomial (Fin d) Qbar | ∀ i, (τ i).Admits (a i)}
    (fun a ha b hb i => ⟨fun α => (hv.isNonarchimedean _ _).trans (max_le ((ha i).1 α) ((hb i).1 α)),
      (MvPolynomial.totalDegree_add _ _).trans (max_le (ha i).2 (hb i).2)⟩) f (Sum.elim 0 ψ) P
    (fun e he => (exists_smul_coeff_le v e).imp fun r h =>
      ⟨h.1, fun c hc i => ⟨h.2 c hc i, hP.1 (P.smul_mem c he) i⟩⟩) a
    (fun n => P.sub_mem (hP.2 fun i => (ha n i).2) (hP.2 fun i => (ha 0 i).2)) (.of_forall ha) (by
      rintro (⟨k, α⟩ | k)
      · exact squeeze_zero (fun _ => v.nonneg _) (fun n => by simpa [hf₁] using hra n k α) lim
      · simp only [hf₂, Sum.elim_inr]
        exact squeeze_zero (fun _ => v.nonneg _) (fun n => hψ n k)
          (by simpa using lim.add (lim.const_mul (v (c k)))))
  exact ⟨b, hb, hgen b fun k => MvPolynomial.ext _ _ fun α => (hf₁ k α b).symm.trans (hfb _),
    fun k => (hf₂ k b).symm.trans (hfb _)⟩

variable [Algebra W Ω] [IsScalarTower Qbar W Ω] [Algebra.EssFiniteType Qbar W] (C : Coordinates W d)

theorem exists_of_relations {ι : Type} [Fintype ι] (s : ι → Ω) (a : ι → MvPolynomial (Fin d) Qbar)
    (h : ∀ r : ι → MvPolynomial (Fin d) Qbar, ∑ i, aeval (algebraMap W Ω ∘ C.x) (r i) * s i = 0 →
      ∑ i, r i * a i = 0) : ∃ ρ : Ω →ₗ[W] W, ∀ i, trace C.x (ρ (s i)) = aeval C.x (a i) := by
  classical
  let E := IntermediateField.adjoin Qbar (Set.range C.x)
  have frac (e : E) : ∃ P Q : MvPolynomial (Fin d) Qbar, aeval C.x Q ≠ 0 ∧
      aeval C.x P = aeval C.x Q * e := by
    obtain ⟨P, Q, h⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 e.2
    by_cases hQ : aeval C.x Q = 0
    · exact ⟨0, 1, by simp, by rw [h]; simp [hQ]⟩
    · exact ⟨P, Q, hQ, by rw [h, mul_div_cancel₀ _ hQ]⟩
  choose P Q hQ hP using frac
  obtain ⟨φ, hφ⟩ : Fintype.linearCombination E (fun i => (⟨_, aeval_rational C.x (a i)⟩ : E)) ∈
      LinearMap.range (Fintype.linearCombination E s).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro e (he : ∑ i, (e i).1 • s i = 0)
    obtain ⟨D, r, hD, hr⟩ : ∃ (D : W) (r : ι → MvPolynomial (Fin d) Qbar), D ≠ 0 ∧
        ∀ i, aeval C.x (r i) = D * e i :=
      ⟨∏ i, aeval C.x (Q (e i)), fun i => (∏ j ∈ Finset.univ.erase i, Q (e j)) * P (e i),
        Finset.prod_ne_zero_iff.2 fun i _ => hQ _, fun i => by
          rw [map_mul, map_prod, hP, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]⟩
    have := congrArg (aeval C.x) (h r (by
      simp only [MvPolynomial.aeval_algebraMap_apply, ← Algebra.smul_def, hr, mul_smul,
        ← Finset.smul_sum, he, smul_zero]))
    refine Subtype.ext ?_
    simpa [hr, mul_assoc, ← Finset.mul_sum, hD, Fintype.linearCombination_apply] using this
  obtain ⟨ρ, hρ⟩ := exists_trace_eq C φ
  exact ⟨ρ, fun i => (hρ _).trans (by simpa using congrArg (fun f => (f (Pi.single i 1)).1) hφ)⟩

variable [IsAlgClosure W Ω]

theorem IsLimit.frequently (hv : IsAbove v ℓ) {z : Point Ω}
    (hz : InPolydisc v (algebraMap W Ω ∘ C.x) 1 z) {κ : Type} [Finite κ] {b : κ → Ω} {ψ : κ → Qbar}
    (hb : ∀ k, b k ∈ regular (algebraMap W Ω ∘ C.x)) (h : IsLimit v (algebraMap W Ω ∘ C.x) z b ψ) :
    ∃ᶠ ρ in traces v C.x Ω 0, ∀ k, z (algebraMap W Ω (trace C.x (ρ (b k)))) = ψ k := by
  have := IsAlgClosure.isAlgClosed W (K := Ω)
  obtain ⟨C', hC, -⟩ := exists_coordinates_extend C Ω
  have hreg (s : Ω) := hC ▸ mem_regular_iff C' (b := s)
  have htest {s} (hs : s ∈ integers v (algebraMap W Ω ∘ C.x)) :
      ∃ τ : Test v (algebraMap W Ω ∘ C.x), τ.s = s :=
    have ⟨m, hm⟩ := (hreg s).1 (mem_regular_of_mem_integers hs)
    ⟨⟨s, 1, m, one_pos, hs, by rwa [pow_one]⟩, rfl⟩
  refine Frequently.filter_mono (f := ⨅ τ : Test v (algebraMap W Ω ∘ C.x),
    𝓟 {ρ : Ω →ₗ[W] W | ∃ Q, τ.Admits Q ∧ aeval C.x Q = trace C.x (ρ τ.s)}) ?_ (le_inf ?_ ?_)
  · refine (hasBasis_iInf_principal_finite _).frequently_iff.2 fun I hI => ?_
    have : ∀ k, ∃ (c : Qbar) (τ : Test v (algebraMap W Ω ∘ C.x)), b k = c • τ.s := fun k => by
      obtain ⟨c, hc, h⟩ := exists_smul_mem_integers hv (hb k)
      obtain ⟨τ, hτ⟩ := htest h
      exact ⟨c⁻¹, τ, by simp [hτ, hc]⟩
    choose c τ hτ using this
    obtain rfl := funext hτ
    have := hI.fintype
    have := Fintype.ofFinite κ
    obtain ⟨a, ha, hr, hψ⟩ := IsLimit.exists_solution hv C' hC hz (Sum.elim (fun i : I => i.1) τ) .inr h
    obtain ⟨ρ, hρ⟩ := exists_of_relations C _ a hr
    refine ⟨ρ, Set.mem_iInter₂.2 fun i hi => ⟨_, ha (.inl ⟨i, hi⟩), (hρ _).symm⟩, fun k => ?_⟩
    rw [← hψ, MvPolynomial.aeval_algebraMap_apply, ← hρ, ← z.value_smul, ρ.map_smul_of_tower, map_smul]
    exact congrArg _ (map_smul (IsScalarTower.toAlgHom Qbar W Ω) _ _)
  · refine le_iInf₂ fun s hs => ?_
    obtain ⟨τ, rfl⟩ := htest hs
    exact iInf_le_of_le τ (principal_mono.2 fun ρ ⟨Q, h, h'⟩ => (mem_polynomials_iff hv).2 ⟨Q, h.1, h'⟩)
  · refine le_iInf₂ fun s q => le_iInf₂ fun m hq => le_iInf fun hs => ?_
    obtain ⟨c, hc, h⟩ := exists_smul_mem_integers hv (regular_of_pow hq ((hreg _).2 ⟨m, hs⟩))
    exact iInf_le_of_le ⟨c • s, q, m, hq, h, smul_pow c s q ▸ Submodule.smul_mem _ _ hs⟩
      (principal_mono.2 fun ρ ⟨Q, h, h'⟩ =>
        ⟨c⁻¹ • Q, (MvPolynomial.totalDegree_smul_le _ _).trans h.2, by simp [h', hc]⟩)

omit [Algebra.EssFiniteType Qbar W] in
theorem exists_general_near (hv : IsAbove v ℓ) {z : Point Ω}
    (hz : InPolydisc v (algebraMap W Ω ∘ C.x) 1 z) {g : Ω} (hg : g ≠ 0) (B : Finset Ω)
    (hB : ∀ b ∈ B, b ∈ regular (algebraMap W Ω ∘ C.x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : Point Ω, InPolydisc v (algebraMap W Ω ∘ C.x) 1 z' ∧ z' g ≠ 0 ∧
      (∀ i, v (z' ((algebraMap W Ω ∘ C.x) i) - z ((algebraMap W Ω ∘ C.x) i)) ≤ ε) ∧
      ∀ b ∈ B, v (z' b - z b) ≤ ε := by
  classical
  obtain ⟨C', hC, -⟩ := exists_coordinates_extend C Ω
  rw [← hC] at hz hB ⊢
  obtain ⟨z', h₁, h₂, h⟩ := exists_near_ne_zero C' hv hz hg (B ∪ Finset.univ.image C'.x)
    (Finset.forall_mem_union.2 ⟨hB, Finset.forall_mem_image.2 fun i _ =>
      mem_regular_of_mem_integers (integer_var (v := v) _ i)⟩) hε
  exact ⟨z', h₁, h₂, fun i => h _ (by simp), fun b hb => h _ (by simp [hb])⟩

theorem lift_evaluation (hv : IsAbove v ℓ) {z : Point Ω}
    (hz : InPolydisc v (algebraMap W Ω ∘ C.x) 1 z) (B : Finset Ω)
    (hB : ∀ b ∈ B, b ∈ regular (algebraMap W Ω ∘ C.x)) {π : Qbar} (hπ : v π < 1) :
    ∃ᶠ ρ in traces v C.x Ω 0, ∀ b ∈ B, z (algebraMap W Ω (trace C.x (ρ b))) = π * z b := by
  have := IsAlgClosure.isAlgClosed W (K := Ω)
  refine (IsLimit.frequently C hv hz (b := fun b : B => b.1) (ψ := fun b => π * z b.1)
    (fun b => hB _ b.2) fun g hg hg₀ ε hε => ?_).mono fun ρ h b hb => h ⟨b, hb⟩
  obtain ⟨z', hz', hg', hx, hb⟩ := exists_general_near C hv hz hg₀ B hB hε
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop 0).and (eventually_lt_root hg' hπ)).exists
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq g hm
  obtain ⟨h₀, h₁⟩ := h γ hγ
  refine ⟨γ, m, z', hm, hγ, hz', hx, fun n u hu => ⟨(π / z' γ) • LinearMap.id, by simp, fun j => ?_,
    fun b => ?_⟩⟩ <;> rw [LinearMap.smul_apply, LinearMap.id_apply]
  · rw [Algebra.smul_def]
    exact mul_mem (integer_of_polynomial (const_mem_polynomials h₁.le)) (hu j)
  · rw [z'.value_smul, z'.value_mul (z'.mem_of_value_ne_zero h₀) (ring_of_regular hz' (hB _ b.2)),
      ← mul_assoc, div_mul_cancel₀ _ h₀, ← mul_sub, map_mul, v.map_sub]
    exact (mul_le_of_le_one_left (v.nonneg _) hπ.le).trans (hb _ b.2)

theorem lower_degree (hv : IsAbove v ℓ) {z : Point W} (hz : InPolydisc v C.x 1 z) {κ : Type} [Finite κ]
    {b : κ → Ω} {ψ : κ → Qbar} (hb : ∀ k, b k ∈ regular (algebraMap W Ω ∘ C.x))
    (h : ∀ g ∈ integers v (algebraMap W Ω ∘ C.x), g ≠ 0 → ∀ᶠ m in atTop, ∀ γ : Ω, γ ^ m = g →
      ∃ᶠ ρ in bounded v C.x Ω, ∀ k, z (trace C.x (ρ (γ * b k))) = ψ k) :
    ∃ᶠ ρ in traces v C.x Ω 0, ∀ k, z (trace C.x (ρ (b k))) = ψ k := by
  have := IsAlgClosure.isAlgClosed W (K := Ω)
  obtain ⟨z', hz', hzz⟩ := exists_point_above Ω hz
  simp only [← hzz]
  refine IsLimit.frequently C hv hz' hb fun g hg hg₀ ε hε => ?_
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop 0).and (h g hg hg₀)).exists
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq g hm
  refine ⟨γ, m, z', hm, hγ, hz', fun i => by simpa using hε.le, fun n u hu => ?_⟩
  obtain ⟨ρ, hψ, hρ⟩ :=
    ((h γ hγ).and_eventually (eventually_all.2 fun j => eventually_polynomial (hu j))).exists
  refine ⟨(IsScalarTower.toAlgHom Qbar W Ω).toLinearMap ∘ₗ trace C.x ∘ₗ ρ.restrictScalars Qbar,
    fun Q s => ?_, fun j => integer_algebraMap (integer_of_polynomial (hρ j)), fun k => ?_⟩
  · change algebraMap W Ω (trace C.x (ρ _)) = _ * algebraMap W Ω (trace C.x (ρ s))
    rw [MvPolynomial.aeval_algebraMap_apply, apply_mul, trace_rational_mul (aeval_rational C.x Q), map_mul]
  · simpa [hzz, hψ] using hε.le

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Lifting
