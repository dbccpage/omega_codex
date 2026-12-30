import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.FromTransfers

open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Least.SphericalNewform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂ GeneralLinearForms.Newforms
open GeneralLinearForms.WhittakerRays (InCuspidalClass act)
open GeneralLinearForms.GodementJacquet (ip)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0)
open GeneralLinearForms.Proofs₂.AdmissibilityTransfer (mul_infGroupEmbedding_comm)

variable {k : Type} [Field k] [NumberField k] {m n : ℕ} {F : CuspEigenformOfRank k m} {φ ψ θ : G k (m + 1) → ℂ} {𝔠 𝔫 : Pl k →₀ ℕ}

def actLinearMap₄ {H : Type} [Group H] (ν : H →₀ ℂ) : (H → ℂ) →ₗ[ℂ] H → ℂ where
  toFun := act ν
  map_add' _ _ := funext fun _ => by simp [act, mul_add]
  map_smul' c _ := funext fun _ => by simp [act, Finsupp.mul_sum, mul_left_comm c]

theorem gen_iff {φ ψ : G k n → ℂ} : ψ ∈ gen φ ↔ ∃ ν : G k n →₀ ℂ, (∀ y ∈ ν.support, glInfiniteComponent y = 1) ∧ act ν φ = ψ := by
  have : {ψ | ∃ y, glInfiniteComponent y = 1 ∧ ψ = fun g => φ (g * y)} = (fun y g => φ (g * y)) '' {y | glInfiniteComponent y = 1} := by ext; simp [eq_comm]
  rw [gen, this, Finsupp.mem_span_image_iff_linearCombination]
  refine exists_congr fun ν => and_congr .rfl (Eq.congr_left (funext fun g => ?_))
  simp [Finsupp.linearCombination_apply, act, Finsupp.sum]

theorem act_mul_infiniteEmbedding {ν : G k n →₀ ℂ} (h : ∀ y ∈ ν.support, glInfiniteComponent y = 1) (φ : G k n → ℂ) (x g) : act ν φ (g * jE x) = act ν (fun g => φ (g * jE x)) g :=
  Finsupp.sum_congr fun y hy => by simp only [mul_assoc, mul_infGroupEmbedding_comm (h y hy)]

theorem level_translate_infiniteEmbedding (h : Level 𝔫 φ) (x) : Level 𝔫 fun g => φ (g * jE x) := fun v ϖ u κ a b g => by
  beta_reduce; rw [mul_assoc, mul_infGroupEmbedding_comm ((adelicAnalysis_aux_three_holds k _).jF v κ).1, ← mul_assoc, h v ϖ u κ a b]

variable [AdeleTopologyProperties k]
theorem V_tr (h : F.V φ) (x) : F.V fun g => φ (g * x) := h.imp (by rintro rfl; rfl) (s_ClassAdmissibility_St_clX k F.f φ x)
theorem V_gen (h : F.V φ) (hψ : ψ ∈ gen φ) : F.V ψ :=
  (Submodule.span_le (p := Base.sp F)).2 (by rintro _ ⟨y, -, rfl⟩; exact V_tr h y) hψ
theorem gen_stable (h : F.V φ) (v) : F.Stable v (gen φ) := fun _ a => ⟨V_gen h a, fun x => GOne.tr a ((adelicAnalysis_aux_three_holds k _).jF v x).1⟩
def lev (F : CuspEigenformOfRank k m) (𝔫 : Pl k →₀ ℕ) := GLeast.part (Base.sp F) 𝔫 Set.univ
theorem mem_lev : φ ∈ lev F 𝔫 ↔ F.V φ ∧ Level 𝔫 φ := and_congr .rfl (by simp [Level])

theorem cuspidal_of_mem₂ (h : F.V φ) : IsCuspidalFunction₂ φ := h.elim (by rintro rfl; exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => by simp [avg]⟩) fun h => (adelicAnalysis_cusp_holds k _ φ).1 h.1
theorem co_inj {u : AdelicBoundedContinuous k (m + 1)} (c : IsCuspidalFunction₂ ⇑u) (h : F.V φ) (e : co 1 0 ⇑u = co 1 0 φ) : ⇑u = φ := by
  obtain ⟨b, rfl⟩ := Base.bc h
  obtain ⟨T, -, hT⟩ := (s_Rw_St_co1 k (m + 1) 1).clm 0
  have c' := cuspidal_of_mem₂ h
  refine congrArg _ (sub_eq_zero.1 (by_contra fun z => (s_Rw_St_co4 k _ 1 (u - b) one_ne_zero ⟨fun γ g x => congrArg₂ (· - ·) (c.1 γ g x) (c'.1 γ g x), fun i hi hn g => ?_⟩).2 z ?_))
  · have A := (adelicAnalysis_average_holds k (Blk (m + 1) i)).int
    have w := (ClassClosureUnderAction.uni_cont (k := k) (n := m + 1) i).mul (continuous_const (y := g))
    exact (integral_sub (A _ (u.continuous.comp w)) (A _ (b.continuous.comp w))).trans ((congrArg₂ (· - ·) (c.2 i hi hn g) (c'.2 i hi hn g)).trans (sub_zero _))
  · rw [← hT, map_sub, BoundedContinuousFunction.coe_sub, hT, hT, e, sub_self]
theorem co_inj' (h' : F.V ψ) (h : F.V φ) (e : co 1 0 ψ = co 1 0 φ) : ψ = φ := by
  obtain ⟨b, rfl⟩ := Base.bc h'
  exact co_inj (cuspidal_of_mem₂ h') h e
theorem co_lin (h' : F.V ψ) (h : F.V φ) (c : ℂ) : co 1 0 (c • ψ + φ) = c • co 1 0 ψ + co 1 0 φ := by
  obtain ⟨b, rfl⟩ := Base.bc h
  obtain ⟨b', rfl⟩ := Base.bc h'
  obtain ⟨T, -, hT⟩ := (s_Rw_St_co1 k (m + 1) 1).clm 0
  rw [show c • ⇑b' + ⇑b = ⇑(c • b' + b) from rfl, ← hT, ← hT, ← hT, map_add, map_smul]; rfl

theorem integrable_mul_conj_of_mem (h : F.V φ) (h' : F.V ψ) : Integrable (fun g => φ g * conj (ψ g)) (mu0 k (m + 1)) := by
  rcases h with rfl | h
  · simp
  rcases h' with rfl | h'
  · simp
  simpa using (s_ClassAdmissibility_St_ipT k F.f φ ψ h h').1 1
theorem formsInner_smul_left (c : ℂ) : ip (c • φ) ψ = c * ip φ ψ := by simp [ip, mul_assoc, integral_const_mul]
theorem formsInner_sub_smul_right (h : F.V φ) (h' : F.V ψ) (h'' : F.V θ) (c : ℂ) : ip φ (ψ - c • θ) = ip φ ψ - conj c * ip φ θ := by
  rw [ip, ip, ip, ← integral_const_mul, ← integral_sub (integrable_mul_conj_of_mem h h') ((integrable_mul_conj_of_mem h h'').const_mul _)]
  simp [mul_sub, mul_left_comm]
theorem formsInner_translate_of_fixed (h : F.V φ) (h' : F.V ψ) {y} (e : ∀ g, ψ (g * y) = ψ g) : ip (fun g => φ (g * y)) ψ = ip φ ψ := by
  rcases h with rfl | h
  · rfl
  rcases h' with rfl | h'
  · simp [ip]
  rw [(s_ClassAdmissibility_St_ipT k F.f φ ψ h h').2.1]
  exact congrArg _ (funext fun g => by rw [← e, inv_mul_cancel_right])

theorem mean {U} (hU : ∀ v, F.Stable v U) (h : F.V ψ) (l : Level 𝔫 ψ) (hφ : φ ∈ U) : ∃ θ ∈ U, Level 𝔫 θ ∧ ip θ ψ = ip φ ψ := by
  have key : ∀ S : Finset (Pl k), ∀ φ ∈ GLeast.part U 𝔫 Sᶜ, ∃ θ ∈ U, Level 𝔫 θ ∧ ip θ ψ = ip φ ψ := fun S => by
    refine S.induction_on (fun φ x => ⟨φ, x.1, fun v => x.2 v (by simp), rfl⟩) fun v S _ ih φ x => ?_
    obtain ⟨L⟩ := Base.loc F v
    have B := s_base k m F v L
    have O := s_ops s_base k m F v L
    have a := (hU v φ x.1).1
    obtain ⟨i, hi⟩ := (B.lev φ a).exists
    obtain ⟨ν, n1, n2, n3⟩ := O.mean (𝔫 v) _ (pow_ne_zero i L.ϖ.ne_zero)
    have y := B.spanLeOfStable _ (GLeast.part_stable (hU v) 𝔫 (by simp)) φ x ((B.mem φ _).2 ⟨ν, n3 φ hi⟩)
    obtain ⟨θ, t1, t2, t3⟩ := ih _ ⟨y.1, fun u hu => if e : u = v then e ▸ (O.proj _ φ).1 else y.2 u (by simpa [e] using hu)⟩
    refine ⟨θ, t1, t2, t3.trans ?_⟩
    rw [n3 φ hi, Base.heckeAct_eq_finsupp_sum, ← one_mul (ip φ ψ), ← n2, Finsupp.sum_mul, ip, Finsupp.sum]
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [integral_finsetSum _ fun κ _ => integrable_mul_conj_of_mem (φ := ν κ • R v κ φ) ((Base.sp F).smul_mem _ (V_tr a _)) h]
    exact Finset.sum_congr rfl fun κ hκ => (formsInner_smul_left _).trans (congrArg _ (formsInner_translate_of_fixed a h (l v _ L.unif κ (n1 κ hκ).1 (n1 κ hκ).2)))
  have := (numberFieldPlaces_residueCard_holds k).2.1
  exact key (eventually_cofinite.1 (GLeast.ae (hU (Classical.arbitrary _) φ hφ).1)).toFinset φ ⟨hφ, fun u hu =>
    (s_base k m F u (Base.loc F u).some).fix_mono 0 _ φ (Nat.zero_le _) (by simpa using hu)⟩

theorem line (d : Dimension F 𝔠) (h : InCuspidalClass F.f φ) (l : Level 𝔠 φ) (a : θ ∈ gen φ) (b : Level 𝔠 θ) : ∃ c : ℂ, c • φ = θ := by
  have := (d φ h l).2 0
  rw [add_zero, Set.finrank, count, Finsupp.prod_zero_index] at this
  exact ((finrank_eq_one_iff_of_nonzero' (by exact ⟨φ, Submodule.subset_span ⟨GOne.self, l⟩⟩) (by exact fun z => h.1.ne (congrArg Subtype.val z))).1 this ⟨θ, Submodule.subset_span ⟨a, b⟩⟩).imp fun _ => congrArg Subtype.val

theorem orth (d : Dimension F 𝔠) (h : InCuspidalClass F.f φ) (l : Level 𝔠 φ) (h' : InCuspidalClass F.f ψ) (l' : Level 𝔠 ψ) : ∃ x, ip (fun g => φ (g * jE x)) ψ ≠ 0 := by
  obtain ⟨x, hx⟩ := s_ClassAdmissibility_St_no k F.f φ ψ h h'
  have a := s_ClassAdmissibility_St_clX k F.f φ (jE (glInfiniteComponent x)) h
  obtain ⟨θ, t1, t2, t3⟩ := mean (gen_stable (.inr a)) (.inr h') l' (GOne.tr GOne.self (y := x * (jE (glInfiniteComponent x))⁻¹) (by simp [((adelicAnalysis_aux_three_holds k _).jE _).1]))
  obtain ⟨c, rfl⟩ := line d a (level_translate_infiniteEmbedding l _) t1 t2
  refine ⟨glInfiniteComponent x, fun z => hx ?_⟩
  rw [formsInner_smul_left, z, mul_zero] at t3
  simpa [mul_assoc] using t3.symm

theorem line_of {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M} {Φ} (h : Φ ∈ S) (h0 : Φ ≠ 0) (ℓ : M → ℂ) (n : ∀ Ψ ∈ S, ℓ Ψ = 0 → Ψ = 0)
    (e : ∀ Ψ ∈ S, ∀ c : ℂ, ℓ (Ψ - c • Φ) = ℓ Ψ - conj c * ℓ Φ) : ∀ Ψ ∈ S, ∃ c : ℂ, Ψ = c • Φ := fun Ψ a =>
  ⟨conj (ℓ Ψ / ℓ Φ), sub_eq_zero.1 (n _ (S.sub_mem a (S.smul_mem _ h)) (by rw [e Ψ a, Complex.conj_conj, div_mul_cancel₀ _ (mt (n Φ h) h0), sub_self]))⟩

end GeneralLinearForms.Least.SphericalNewform
