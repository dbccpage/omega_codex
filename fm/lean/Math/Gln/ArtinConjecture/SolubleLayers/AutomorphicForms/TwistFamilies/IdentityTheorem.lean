import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.Connectedness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.WeightLogarithm
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.Separation
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Characters.CharacterBalls
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.WeightSpace.TranslateSeries
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.RungeCharacters
open Filter Topology ArtinSoluble.P ArtinGalois.PadicLogIdentityTheorem ArtinGalois.DualNumberPointsTangent
open PadicHodge (Qp Γ)
open scoped Nat
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
namespace Conn
variable {p : ℕ} [Fact p.Prime] {f : ℕ} {σ : Type} [Fintype σ]

def form : (σ → Qp p) →ₗ[Qp p] C(Multiplicative (σ → ℤ_[p]), Qp p) := Fintype.linearCombination _ fun i =>
  ⟨fun x => algebraMap ℚ_[p] _ (x.toAdd i), (continuous_algebraMap _ _).comp (continuous_subtype_val.comp (continuous_apply i))⟩
theorem form_apply (v : σ → Qp p) (x) : form v x = ∑ i, v i * algebraMap ℚ_[p] _ (x.toAdd i) := by simp [form, Fintype.linearCombination_apply]
def logs (χ : Chars p σ) (i : σ) : Qp p := padicLogarithm (coord χ i + 1)
theorem logs_mul (χ ψ : Chars p σ) : logs (χ * ψ) = logs χ + logs ψ := funext fun i => by
  simp only [logs, coord, sub_add_cancel, Pi.add_apply]
  exact (L.HasLog.of_compact p χ _).padicLog_mul (.of_compact p ψ _)

theorem exists_lie (Y : Layer p f σ) {J : Set (ZMod f)} {E : IntermediateField ℚ_[p] (Qp p)} (f0 : 0 < f) (hJ : J ≠ .univ)
    (hE : ∀ (w : Y.W) (x : Qp p), (∀ g ∈ Y.G w, g x = x) → ∀ s : Γ p, s x ∈ E) {χ₀ χ₁} (h : χ₁ ∈ Y.coset J χ₀) :
    ∃ V : Submodule (Qp p) (σ → Qp p), (∀ χ, χ₁ * χ ∈ Y.coset J χ₀ ↔ logs χ ∈ V) ∧ V ≤ .span _ {v ∈ V | ∀ i, v i ∈ E} ∧
      ∀ x y, (∀ v ∈ V, form v x = form v y) → x = y := by
  classical
  have hw (w v s) := (ArtinGaloisProofs.CharacterWeightGaloisCosets.isHom_lam Y w v).hasWt (Y.isExt w).1 s
  obtain ⟨b, hb⟩ : ∃ b : Y.W → Γ p → σ → E, ∀ w s v, wtHom (lamHom (Y.π w) v) s = ∑ i, v i * b w s i := by
    have gal (w i) (s : Γ p) : s (wtHom (lamHom (Y.π w) (Pi.single i 1)) 1) = wtHom (lamHom (Y.π w) (Pi.single i 1)) s :=
      (HasWt.wtHom_eq (by simpa [lamHom, Pi.single_apply] using ((hw w (Pi.single i 1) 1).gal s).congr (l' := lamHom (Y.π w) (Pi.single i 1)))).symm
    refine ⟨fun w s i => ⟨wtHom (lamHom (Y.π w) (Pi.single i 1)) s, ?_⟩, fun w s v =>
      ((HasWt.sum .univ fun i => (hw w (Pi.single i 1) s).const_mul (v i)).congr (l' := lamHom (Y.π w) v) (by simp [lamHom, Pi.single_apply])).wtHom_eq⟩
    rw [← gal]; refine hE w _ (fun g hg => ?_) s
    rw [gal, ← (ArtinGaloisProofs.CharacterWeightGaloisCosets.isHom_lam Y w _).wtHom_mul_right (s := 1) (Y.isExt w).1 hg, one_mul]
  obtain ⟨V, hV⟩ : ∃ V : Submodule (Qp p) (σ → Qp p), ∀ v, v ∈ V ↔ ∀ τ ∈ J, ∀ w s, Over f s τ → ∑ i, v i * b w s i = 0 :=
    ⟨⨅ (τ ∈ J) (w) (s) (_ : Over f s τ), LinearMap.ker (Fintype.linearCombination _ fun i => (b w s i : Qp p)), by simp [Fintype.linearCombination_apply]⟩
  have wl (w s χ) : wt (along (Y.π w) χ) s = ∑ i, logs χ i * b w s i :=
    (ArtinGalois.PadicHodgeTateDualityStatements.wtLogC_holds p σ _ _ χ s (Y.isExt w).1 (Y.isHom w)).trans (hb w s _)
  refine ⟨V, fun χ => .trans (forall₅_congr fun τ m w s o => ?_) (hV _).symm, fun v hv => ?_, fun x y k => ?_⟩
  · rw [← h τ m w s o]; simp [wl, logs_mul, add_mul, Finset.sum_add_distrib]
  · obtain ⟨ι, ⟨B⟩⟩ := Module.Basis.exists_basis E (Qp p)
    rw [show v = ∑ j ∈ Finset.univ.biUnion fun i => (B.repr (v i)).support, B j • fun i => (B.repr (v i) j : Qp p) from funext fun i => by
      conv_lhs => rw [← B.linearCombination_repr (v i), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (B.repr (v i)).support) (Finset.mem_univ i)) (fun j a => a • B j) fun _ _ => zero_smul _ _]
      rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _]
    refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(hV _).2 fun τ m w s o => ?_, fun _ => SetLike.coe_mem _⟩)
    have : ∑ i, b w s i • v i = 0 := (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans ((hV v).1 hv τ m w s o)
    simpa [mul_comm] using congrArg (fun x => (B.repr x j : Qp p)) this
  refine funext fun i => Subtype.ext (sub_eq_zero.1 (congrFun (ArtinGaloisProofs.CharacterWeightGaloisCosets.sep Y J f0 hJ (fun i => x.toAdd i - y.toAdd i) fun v hv => ?_) i))
  simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← form_apply]
  exact sub_eq_zero.2 (k v ((hV v).2 fun τ m w s o => (hb w s v).symm.trans (hv w s τ m o).wtHom_eq))

def fn : Chars p σ →* Multiplicative (σ → ℤ_[p]) → Qp p := ⟨⟨fun χ x => χ x, rfl⟩, fun _ _ => rfl⟩

theorem ev_of_lim {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] [CompleteSpace C] {a : MvPowerSeries σ C} {r : ℝ} (ha : ConvOn r a)
    {S : Submonoid (Chars p σ)} {χ₁ χ : Chars p σ} (b₁ : Bd r 1 (fn χ₁)) (b : Bd r 1 (fn χ)) (h : ∀ ψ ∈ S, Bd r 1 (fn ψ) ∧ ev a (χ₁ * ψ) = 0)
    (l : Lim r (Algebra.adjoin (Qp p) (S.map fn)) (fn χ)) : ev a (χ₁ * χ) = 0 := by
  classical
  have : IsUltrametricDist C := .of_normedAlgebra (Qp p)
  choose D val le using exists_coeff (K := Qp p) fun i : σ => Multiplicative.ofAdd (Pi.single i 1 : σ → ℤ_[p])
  have bd {B f} (b : Bd r B f) (m) : ‖D m (fn χ₁ * f) • a.coeff m‖ ≤ ‖a.coeff m‖ * r ^ m.degree * B := by
    grw [norm_smul, le m _ _ _ (b₁.mul b)]; exact le_of_eq (by ring)
  have sum {ψ} (b : Bd r 1 (fn ψ)) : HasSum (fun m => D m (fn χ₁ * fn ψ) • a.coeff m) (ev a (χ₁ * ψ)) := by
    refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun m => (bd b m).trans_eq (mul_one _)) ha)).hasSum_iff.2
      (tsum_congr fun m => ?_)
    rw [show D m (fn χ₁ * fn ψ) = m.prod fun i k => coord (χ₁ * ψ) i ^ k from val m (χ₁ * ψ), Algebra.smul_def, mul_comm]; simp
  obtain ⟨M, hM⟩ := Tendsto.bddAbove_range_of_cofinite ha
  refine norm_le_zero_iff.1 (le_of_forall_gt fun ε hε => ?_)
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt hε M
  obtain ⟨g, m, k⟩ := l δ δ0
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at m
  have z : HasSum (fun m => D m (fn χ₁ * g) • a.coeff m) 0 := by
    clear k
    induction m using Submodule.span_induction with
    | mem _ m => obtain ⟨ψ, m, rfl⟩ := m; exact (h ψ m).2 ▸ sum (h ψ m).1
    | zero => simp
    | add _ _ _ _ h k => simpa [mul_add, add_smul] using h.add k
    | smul c _ _ h => simpa [mul_smul] using h.const_smul c
  rw [← sub_zero (ev a _), ← ((sum b).sub z).tsum_eq]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le fun m => ?_).trans_lt lt
  rw [← sub_smul, ← map_sub, ← mul_sub]
  exact (bd k m).trans (mul_le_mul_of_nonneg_right (hM ⟨m, rfl⟩) δ0.le)
end Conn
open Conn

theorem identity_theorem_on_coset (p : ℕ) [Fact p.Prime] : @WeightSpaceBallConnected p _ := by
  classical
  intro f C _ _ _ σ _ Y J χ₀ E f0 hJ _ hE χ₁ h₁ e₁ r r0 r1 b₁
  obtain ⟨V, hV, rat, sep⟩ := exists_lie Y f0 hJ hE h₁
  have add (v : σ → Qp p) (x y) : form v (x * y) = form v x + form v y := by simp [form_apply, mul_add, Finset.sum_add_distrib]
  obtain ⟨s, run, rs, s1⟩ := (((runge p (Λ := form '' {v ∈ V | ∀ i, v i ∈ E}) (Set.forall_mem_image.2 fun v _ => add v) (fun x y ne => by
    contrapose! ne
    exact sep x y fun v m => Submodule.span_induction (p := fun v _ => form v x = form v y) (fun v h => ne _ ⟨v, h, rfl⟩) (by simp)
      (by simp +contextual) (by simp +contextual) (rat m)) (L.Chars.affinoid_ball (p := p) r1)).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT r1)).exists
  refine ⟨s, rs.le, s1, fun a ha ⟨ε, ε0, van⟩ => (mul_left_surjective χ₁).forall.2 fun χ ⟨m, b⟩ => ?_⟩
  have s0 := r0.trans rs
  have dist (ψ : Chars p σ) (i) : ‖coord (χ₁ * ψ) i - coord χ₁ i‖ = ‖coord ψ i‖ := by
    simp [coord, ← mul_sub_one, L.Chars.norm_eq_one χ₁]
  replace b : χ ∈ L.Chars.ball (Qp p) .univ r := L.Chars.mem_ball_of_basis r0.le r1 fun i => (dist χ i).ge.trans (L.Pow.sub_le (b i) (b₁ i) rfl)
  have bd {ψ : Chars p σ} (h : ψ ∈ L.Chars.ball (Qp p) .univ r) : Bd s 1 (fn ψ) := .char s0 (L.Chars.ball_mono rs.le h) s1
  obtain ⟨δ, δ0, l⟩ := exists_between (lt_min ε0 (lt_min r0 (L.Pow.inv_p_pos p)))
  simp only [lt_min_iff] at l
  let S : Submonoid (Chars p σ) := ⟨⟨{ψ | logs ψ ∈ V ∧ ∀ x, fn ψ x ∈ E ∧ ‖fn ψ x - 1‖ ≤ δ},
    fun {ψ ξ} a b => ⟨logs_mul ψ ξ ▸ add_mem a.1 b.1, fun x => ⟨E.mul_mem (a.2 x).1 (b.2 x).1, L.Pow.mul_sub_one_le (l.2.1.trans r1).le (a.2 x).2 (b.2 x).2⟩⟩⟩,
    (hV 1).1 (by rwa [mul_one]), by simp [δ0.le]⟩
  have bS {ψ} (h : ψ ∈ S) : Bd s 1 (fn ψ) := bd fun x _ => (h.2 x).2.trans l.2.1.le
  obtain ⟨A, hA, cl⟩ := exists_closure (G := Multiplicative (σ → ℤ_[p])) (K := Qp p) (A := Algebra.adjoin (Qp p) (S.map fn)) s0 (Algebra.adjoin_le (by rintro _ ⟨_, h, rfl⟩; exact ⟨_, bS h⟩))
  have lie : V ≤ (A.comap (ContinuousMap.coeFnAlgHom _)).toSubmodule.comap form := rat.trans <| Submodule.span_le.2 fun v hv => by
    obtain ⟨B, hB⟩ := additive_mem s0 (form v).2 (add v)
    refine (hA _).2 (lim_additive (p := p) s0 hB ?_)
    filter_upwards [((tendsto_norm_zero (E := ℚ_[p])).mul_const ‖form v‖).eventually_le_const (u := δ) (by simpa)] with t ht
    have le (x) : ‖algebraMap _ (Qp p) t * form v x‖ ≤ δ := (norm_mul_le_of_le (norm_algebraMap' _ t).le ((form v).norm_coe_le_norm x)).trans ht
    obtain ⟨ψ, hψ⟩ := L.Chars.exists_char_padicLog_eq_of_norm_lt p (l := fun x => algebraMap _ (Qp p) t * form v x) (by fun_prop) (by simp [add, mul_add])
      fun x => (le x).trans_lt l.2.2
    have sum (x) := L.HasLog.hasSum_exp_padicLog (((hψ x).1.trans_le (le x)).trans_lt l.2.2)
    simp only [(hψ _).2] at sum
    refine ⟨fn ψ, Algebra.subset_adjoin ⟨ψ, ⟨?_, fun x => ⟨?_, (hψ x).1.trans_le (le x)⟩⟩, rfl⟩, sum⟩
    · convert V.smul_mem (algebraMap _ _ t) hv.1 using 1
      ext i
      rw [logs, coord, sub_add_cancel, (hψ _).2, form_apply, Fintype.sum_eq_single i (by simp +contextual)]; simp
    have : FiniteDimensional ℚ_[p] E.toSubmodule := ‹_›
    exact E.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto (sum x).tendsto_sum_nat (.of_forall fun _ => E.sum_mem fun n _ =>
      div_mem (pow_mem (mul_mem (E.algebraMap_mem t) (form_apply v x ▸ sum_mem fun i _ => mul_mem (hv.2 i) (E.algebraMap_mem _))) n) (natCast_mem E _))
  refine ev_of_lim ha (S := S) (bd (L.Chars.mem_ball_of_basis r0.le r1 b₁)) (bd b)
    (fun ψ h => ⟨bS h, van _ ((hV ψ).2 h.1) (fun i => ?_) fun i => (dist ψ i).trans_lt ((h.2 _).2.trans_lt l.1)⟩)
    ((hA _).1 (run A cl (Set.forall_mem_image.2 fun _ h => lie h.1) χ b ?_))
  · exact sub_mem (E.mul_mem (x := fn χ₁ _) (by have := add_mem (e₁ i) E.one_mem; rw [coord, sub_add_cancel] at this; exact this) (h.2 _).1) E.one_mem
  convert (show ⇑(form (logs χ)) ∈ A from lie ((hV χ).1 m)) using 1
  ext x
  simpa [form_apply, logs, coord, mul_comm] using L.Chars.padicLog_char_pi χ x.toAdd

theorem connectednessOfWeightLog_holds : ConnectednessOfWeightLog := fun _ => identity_theorem_on_coset

theorem Conn.p92 (p : ℕ) [Fact p.Prime] : P9_2 p :=
  ArtinGaloisProofs.TranslateSeries.p92 (ArtinGaloisProofs.IdentityTheoremBalls.identity_theorem_of_connY (identity_theorem_on_coset p)) fun _ _ o h s => ⟨_, h.hasWt o s, fun _ k => (HasWt.wtHom_eq k).symm⟩
end ArtinSoluble.X.CohomologyInFamilies
