import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Action
noncomputable section
open Matrix Filter Topology
namespace ArtinSoluble.L.Op.Ker
set_option linter.unusedSectionVars false
open C.Rec Loc
open Z.K (cob herm Frac gauss push)
variable {p : ℕ} [hp : Fact p.Prime] {k J I : Type} [Field k] [NumberField k] [Fintype J] [DecidableEq J]
  {𝔈 : Curve p} {Q : Quad p k 𝔈} {ι : Type} {μ : Pole p ι → ℂ_[p]}

theorem witt_le : Witt p ≤ padicComplexIntegers₄ p := Subring.topologicalClosure_minimal _ (Subring.closure_le.2 fun x ⟨n, h, e⟩ =>
  (pow_le_one_iff_of_nonneg (n := n) (norm_nonneg x) (by rintro rfl; simp at h)).1 (by rw [← norm_pow, e, norm_one])) IsRingOfIntegersOfClosed.closed

theorem isUnit_witt {c : ℕ} (h : ¬ p ∣ c) : IsUnit (c : Witt p) := by
  let f : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom
  have hf (x) : f x ∈ Witt p := PadicInt.denseRange_natCast.induction_on (p := (f · ∈ Witt p)) x
    (isClosed_closure.preimage ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)) (by simp)
  have : IsUnit (c : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 h))
  simpa only [map_natCast] using this.map (f.codRestrict _ hf)

theorem hasSum_pair (h : ∀ a, μ a ∈ Witt p) (α : M p ι) : HasSum (fun a => μ a * α a) (M.pair μ α) :=
  ((Symb.summable μ (B := 1) (fun a => witt_le (h a)) α).congr fun _ => mul_comm _ _).hasSum

theorem exists_pair (h : ∀ a, μ a ∈ Witt p) : ∃ L : M p ι →L[ℂ_[p]] ℂ_[p], M.pair μ = L := by
  obtain ⟨L, e, -⟩ := M.exists_clm μ (B := 1) fun a => witt_le (h a)
  exact ⟨L, funext fun α => (hasSum_pair h α).unique (by simpa [e, mul_comm] using L.hasSum α.hasSum_single)⟩

theorem pair_prod {μ : J → Pole p Unit → ℂ_[p]} (h : ∀ i a, μ i a ∈ Witt p) {α : M p J} {β : J → M p Unit}
    (e : ∀ a, α a = ∏ i, β i (subPole (fun _ => i) a)) :
    M.pair (fun a => ∏ i, μ i (subPole (fun _ => i) a)) α = ∏ i, M.pair (μ i) (β i) := by
  classical
  let E : (J → Pole p Unit) ≃ Pole p J := ⟨fun b => ⟨fun i => (b i).e (), fun i => (b i).pos ()⟩, fun a i => subPole (fun _ => i) a,
    fun _ => rfl, fun _ => rfl⟩
  have T : Tendsto (fun s : Finset (Pole p Unit) => Fintype.piFinset fun _ : J => s) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h => Fintype.piFinset_subset _ _ fun _ => h) fun b => ⟨Finset.univ.image b, by simp⟩
  refine tendsto_nhds_unique (Tendsto.comp (E.hasSum_iff.2 (hasSum_pair (fun a => prod_mem fun i _ => h i _) α)) T)
    ((tendsto_finset_prod _ fun i _ => hasSum_pair (h i) (β i)).congr fun s => ?_)
  simp only [Finset.prod_univ_sum, Function.comp_apply, e, Finset.prod_mul_distrib]
  rfl

def Dual (_ : Quad p k 𝔈) (J : Type) : Type := Pole p J → Witt p

instance : AddCommGroup (Dual Q J) := Pi.addCommGroup

namespace Dual

def val : Dual Q J →+ Pole p J → ℂ_[p] := .mk' (fun L a => (L a).1) fun _ _ => rfl

def mk (μ : Pole p J → ℂ_[p]) (h : ∀ a, μ a ∈ Witt p) : Dual Q J := fun a => ⟨μ a, h a⟩

theorem mem (L : Dual Q J) (a) : val L a ∈ Witt p := (L a).2
theorem inj : Function.Injective (val (Q := Q) (J := J)) := Subtype.val_injective.comp_left

def ev (α : M p J) : Dual Q J →+ ℂ_[p] := .mk' (fun L => M.pair (val L) α) fun L L' =>
  (tsum_congr fun _ => add_mul _ _ _).trans ((hasSum_pair L.mem α).add (hasSum_pair L'.mem α)).tsum_eq

theorem exists_clm (L : Dual Q J) : ∃ F : M p J →L[ℂ_[p]] ℂ_[p], ∀ α, ev α L = F α := (exists_pair L.mem).imp fun _ => congrFun

theorem ext {L L' : Dual Q J} (h : ∀ α, ev α L = ev α L') : L = L' :=
  inj (funext fun a => by simpa [ev, M.pair, M.single_apply] using h (.single a))

theorem bijective (𝔠 : Cut p) : Function.Bijective fun L : Dual Q J => 𝔠.c • L :=
  Function.Bijective.comp_left (g := fun a : Witt p => 𝔠.c • a) <| by
    simp only [nsmul_eq_mul]
    exact (isUnit_witt fun h => 𝔠.coprime (h.trans 𝔠.dvd)).unit.mulLeft_bijective

end Dual

theorem W2_le_witt : W2 p ≤ Witt p := by
  have p0 : (p : Q2 p) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have N (x : Q2 p) : ‖unramifiedQuadraticInclusion x‖ = ‖x‖ := PadicComplex.norm_extends p x.1
  have np : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have T {t : ℂ_[p]} (h : t ^ p ^ 2 = t) : t ∈ Witt p := by
    obtain rfl | t0 := eq_or_ne t 0
    · exact zero_mem _
    obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ 2))
    refine Subring.le_topologicalClosure _ (Subring.subset_closure ⟨n, fun d => ?_, ?_⟩)
    · exact hp.out.not_dvd_one ((Nat.dvd_add_right d).1 (e ▸ dvd_pow_self p two_ne_zero))
    · rwa [e, pow_succ, mul_eq_right₀ t0] at h
  have H (n : ℕ) : ∀ x : Q2 p, ‖x‖ ≤ 1 → ∃ w ∈ Witt p, ‖unramifiedQuadraticInclusion x - w‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
    induction n with
    | zero => exact fun x h => ⟨0, zero_mem _, by rwa [sub_zero, N, pow_zero]⟩
    | succ n ih =>
      intro x h
      obtain ⟨t, ht, l⟩ := Q2.exists_digit h
      rw [← np, ← map_natCast (unramifiedQuadraticInclusion (p := p)), N] at l
      obtain ⟨w, hw, e⟩ := ih ((x - t) / p) (by rw [norm_div]; exact div_le_one_of_le₀ l (norm_nonneg _))
      refine ⟨unramifiedQuadraticInclusion t + w * p, add_mem (T (by rw [← map_pow, ht])) (mul_mem hw (natCast_mem _ _)),
        le_of_eq_of_le (congrArg norm ?_) (norm_mul_le_of_le e le_rfl)⟩
      rw [sub_mul, ← map_natCast (unramifiedQuadraticInclusion (p := p)), ← map_mul, div_mul_cancel₀ _ p0, map_sub, sub_sub]
  rintro _ ⟨x, h, rfl⟩
  refine (Metric.mem_of_closed' isClosed_closure).2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (Symb.norm_p (p := p))
  exact (H n ⟨x, h.1⟩ h.2).imp fun w e => ⟨e.1, (dist_eq_norm _ _).trans_lt (e.2.trans_lt hn)⟩

theorem isUnit_map {R : Type} [CommRing R] (f : k →+* R) (γ : GL J k) : IsUnit (γ.val.map f) := (γ.map f).isUnit

namespace Dual

instance : SMul (GL J k) (Dual Q J) := ⟨fun γ L => mk (fun a => ev (𝔈.pull (γ.val.map Q.e) (.single a)) L) fun a =>
  tsum_mem (s := Witt p) isClosed_closure fun b => mul_mem (L.mem b)
    (W2_le_witt ((𝔈.isAdic_lin (isUnit_map Q.e γ)).isOver (𝔈.isMor_lin _) a b))⟩

theorem ev_smul (γ : GL J k) (L : Dual Q J) (α) : ev α (γ • L) = ev (𝔈.pull (γ.val.map Q.e) α) L := by
  obtain ⟨F, e⟩ := L.exists_clm
  show ∑' a, ev (𝔈.pull (γ.val.map Q.e) (.single a)) L * α a = _
  simpa [e, mul_comm] using ((F ∘L 𝔈.pull (γ.val.map Q.e)).hasSum α.hasSum_single).tsum_eq

instance : DistribMulAction (GL J k) (Dual Q J) where
  one_smul L := ext fun α => by simp [ev_smul, 𝔈.pull_one]
  mul_smul γ δ L := ext fun α => by simp [ev_smul, 𝔈.pull_mul (isUnit_map Q.e γ) (isUnit_map Q.e δ)]
  smul_zero γ := ext fun α => by simp [ev_smul]
  smul_add γ L L' := ext fun α => by simp [ev_smul]

end Dual

end ArtinSoluble.L.Op.Ker
