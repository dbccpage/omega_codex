import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Minors
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.VolumeProductFormula
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CentralCharacters
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.Main
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.Main
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.JacquetIntegrals
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.Kernels
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.AdditiveConductor
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.IdempotentCut
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverseKernels.IwasawaBounds
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelLocalCharacters
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup mat V Ov evO SemilocalCompletion LocalOddUnitary LocalEvenUnitary OddUnitaryIntegralPoints EvenUnitaryIntegralPoints SemilocalIntegralGL PrincipalCongruenceOddUnitary gw emb EvenUnitaryIndex OddUnitaryIndex)
section gen
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [IsUltrametricDist K]
theorem u_add {p q : K} {r : ℝ} (hp : ‖p‖ ≤ r) (hq : ‖q‖ ≤ r) : ‖p + q‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max p q).trans (max_le hp hq)
theorem norm_mul_sub_one_entry_le {x y : Matrix ι ι K} {r : ℝ} (h0 : 0 ≤ r) (hr : r ≤ 1) (hx : ∀ a b, ‖(x - 1) a b‖ ≤ r)
    (hy : ∀ a b, ‖(y - 1) a b‖ ≤ r) (a b : ι) : ‖(x * y - 1) a b‖ ≤ r := by
  have e : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  rw [e, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply]
  refine u_add (u_add ?_ (hx a b)) (hy a b)
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun c _ => by
    rw [norm_mul]
    exact (mul_le_mul (hx a c) (hy c b) (norm_nonneg _) h0).trans (mul_le_of_le_one_left h0 hr)
theorem norm_inv_sub_one_entry_le {x : GL ι K} (hI : ∀ a b, ‖(x⁻¹).val a b‖ ≤ 1) {r : ℝ} (h0 : 0 ≤ r)
    (hx : ∀ a b, ‖(x.val - 1) a b‖ ≤ r) (a b : ι) : ‖((x⁻¹).val - 1) a b‖ ≤ r := by
  have e : (x⁻¹).val - 1 = -((x⁻¹).val * (x.val - 1)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, neg_sub]
  rw [e, Matrix.neg_apply, norm_neg, Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 fun c _ => by
    rw [norm_mul]
    exact (mul_le_mul (hI a c) (hx c b) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
theorem norm_entry_le_one_of_norm_sub_one_le {x : Matrix ι ι K} (hx : ∀ a b, ‖(x - 1) a b‖ ≤ 1) (a b : ι) : ‖x a b‖ ≤ 1 := by
  have : x a b = (x - 1) a b + (1 : Matrix ι ι K) a b := by rw [Matrix.sub_apply, sub_add_cancel]
  rw [this]
  refine u_add (hx a b) ?_
  rw [Matrix.one_apply]; split_ifs <;> simp
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def NearIdentitySubgroup₂ (v : V E) (n : ℕ) (ρ : Ov v → ℝ) (h0 : ∀ w, 0 ≤ ρ w) (h1 : ∀ w, ρ w ≤ 1) : Subgroup (LocalOddUnitary n v) where
  carrier := {g | ∀ w a b, ‖((mat g).map (evO w) - 1) a b‖ ≤ ρ w ∧ ‖((mat g⁻¹).map (evO w) - 1) a b‖ ≤ ρ w}
  one_mem' := fun w a b => by
    have e : (mat (1 : LocalOddUnitary n v)).map (evO w) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
    simp only [inv_one, e, sub_self, Matrix.zero_apply, norm_zero]; exact ⟨h0 w, h0 w⟩
  mul_mem' := fun {g h} hg hh w a b => by
    refine ⟨?_, ?_⟩
    · rw [show mat (g * h) = mat g * mat h from rfl, Matrix.map_mul]
      exact norm_mul_sub_one_entry_le (h0 w) (h1 w) (fun a b => (hg w a b).1) (fun a b => (hh w a b).1) a b
    · rw [_root_.mul_inv_rev, show mat (h⁻¹ * g⁻¹) = mat h⁻¹ * mat g⁻¹ from rfl, Matrix.map_mul]
      exact norm_mul_sub_one_entry_le (h0 w) (h1 w) (fun a b => (hh w a b).2) (fun a b => (hg w a b).2) a b
  inv_mem' := fun {g} hg w a b => ⟨(hg w a b).2, by rw [inv_inv]; exact (hg w a b).1⟩
theorem ev_sub_one {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (SemilocalCompletion v)) (w : Ov v) (a b : ι) :
    evO w ((M - 1) a b) = (M.map (evO w) - 1) a b := by
  simp only [Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply]
  split_ifs <;> simp
theorem congruenceSubgroup_le_nearIdentitySubgroup (N : ℕ) : PrincipalCongruenceOddUnitary n v N ≤ NearIdentitySubgroup₂ v n (fun w => ‖(N : Fv E w.1)‖) (fun _ => norm_nonneg _)
    (fun _ => IsUltrametricDist.norm_natCast_le_one _ N) := by
  refine (Subgroup.closure_le _).2 fun g hg w => ?_
  obtain ⟨hK, hs⟩ := hg
  have hx : ∀ a b, ‖((mat g).map (evO w) - 1) a b‖ ≤ ‖(N : Fv E w.1)‖ := fun a b => by
    rw [← ev_sub_one]; exact hs a b w
  have hk : gw w g.1 ∈ SymplecticTransfer.IntegralGLSubgroup w.1 (OddUnitaryIndex n) := Subgroup.mem_iInf.1 (Subgroup.mem_subgroupOf.1 hK) w
  have hI := (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2
  intro a b
  exact ⟨hx a b, norm_inv_sub_one_entry_le (x := gw w g.1) hI (norm_nonneg _) hx a b⟩
theorem emb_small {ρ : Ov v → ℝ} {h0 : ∀ w, 0 ≤ ρ w} {h1 : ∀ w, ρ w ≤ 1} {h : LocalEvenUnitary n v}
    (he : UnitaryLift.emb h ∈ NearIdentitySubgroup₂ v n ρ h0 h1) (w : Ov v) (a b : EvenUnitaryIndex n) :
    ‖((mat h).map (evO w) - 1) a b‖ ≤ ρ w ∧ ‖((mat h⁻¹).map (evO w) - 1) a b‖ ≤ ρ w := by
  have := he w (.inl a) (.inl b)
  rw [← map_inv] at this
  have e : ∀ x : LocalEvenUnitary n v, ((mat (UnitaryLift.emb x)).map (evO w) - 1) (.inl a) (.inl b) = ((mat x).map (evO w) - 1) a b :=
    fun x => by
      rw [show mat (UnitaryLift.emb x) = fromBlocks (mat x) 0 0 1 from rfl]
      simp [Matrix.one_apply]
  rwa [e, e] at this
theorem mem_integralPoints_of_norm_sub_one_le {h : LocalEvenUnitary n v} (hs : ∀ w a b, ‖((mat h).map (evO w) - 1) a b‖ ≤ 1 ∧
    ‖((mat h⁻¹).map (evO w) - 1) a b‖ ≤ 1) : h ∈ EvenUnitaryIntegralPoints n v :=
  Subgroup.mem_subgroupOf.2 (Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 (SymplecticTransfer.mem_integralGLSubgroup.2
    ⟨norm_entry_le_one_of_norm_sub_one_le fun a b => (hs w a b).1, norm_entry_le_one_of_norm_sub_one_le fun a b => (hs w a b).2⟩))
theorem nhds_small {U : Set (LocalEvenUnitary n v)} (hU : IsOpen U) (h1 : (1 : LocalEvenUnitary n v) ∈ U) : ∃ δ > (0 : ℝ), ∀ h : LocalEvenUnitary n v,
    (∀ w a b, ‖((mat h).map (evO w) - 1) a b‖ < δ ∧ ‖((mat h⁻¹).map (evO w) - 1) a b‖ < δ) → h ∈ U := by
  let Φ : LocalEvenUnitary n v → (EvenUnitaryIndex n → EvenUnitaryIndex n → SemilocalCompletion v) × (EvenUnitaryIndex n → EvenUnitaryIndex n → SemilocalCompletion v) := fun h => (fun a b => mat h a b, fun a b => mat h⁻¹ a b)
  have hΦ : Topology.IsInducing Φ := by
    have i1 : Topology.IsInducing (fun h : LocalEvenUnitary n v => Units.embedProduct _ h.1) :=
      Units.isInducing_embedProduct.comp Topology.IsInducing.subtypeVal
    have i2 : Topology.IsInducing (fun p : Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (SemilocalCompletion v) × (Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (SemilocalCompletion v))ᵐᵒᵖ =>
        ((p.1 : EvenUnitaryIndex n → EvenUnitaryIndex n → SemilocalCompletion v), (MulOpposite.unop p.2 : EvenUnitaryIndex n → EvenUnitaryIndex n → SemilocalCompletion v))) :=
      ((Homeomorph.refl (Matrix (EvenUnitaryIndex n) (EvenUnitaryIndex n) (SemilocalCompletion v))).prodCongr MulOpposite.opHomeomorph.symm).isInducing
    exact i2.comp i1
  have hm : U ∈ 𝓝 (1 : LocalEvenUnitary n v) := hU.mem_nhds h1
  rw [hΦ.nhds_eq_comap] at hm
  obtain ⟨O, hO, hOU⟩ := Filter.mem_comap.1 hm
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hO
  have key : ∀ x : SemilocalCompletion v, (∀ w, ‖x w‖ < δ) → ‖x‖ < δ := fun x hx =>
    (pi_norm_lt_iff (x := (x : (w : Ov v) → Fv E w.1)) hδ).2 hx
  refine ⟨δ, hδ, fun h hh => hOU (hball ?_)⟩
  have e2 : ∀ (w : Ov v) (x y : SemilocalCompletion v), (x - y) w = evO w x - evO w y := fun w x y => map_sub (evO w) x y
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hδ).2 fun a => (dist_pi_lt_iff hδ).2 fun b => ?_,
    (dist_pi_lt_iff hδ).2 fun a => (dist_pi_lt_iff hδ).2 fun b => ?_⟩
  · rw [dist_eq_norm]
    refine key _ fun w => ?_
    have := (hh w a b).1
    show ‖(mat h a b - mat (1 : LocalEvenUnitary n v) a b) w‖ < δ
    rw [show mat (1 : LocalEvenUnitary n v) = 1 from rfl, e2, Matrix.one_apply]
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply] at this
    split_ifs at this ⊢ <;> simpa using this
  · rw [dist_eq_norm]
    refine key _ fun w => ?_
    have := (hh w a b).2
    show ‖(mat h⁻¹ a b - mat (1 : LocalEvenUnitary n v)⁻¹ a b) w‖ < δ
    rw [inv_one, show mat (1 : LocalEvenUnitary n v) = 1 from rfl, e2, Matrix.one_apply]
    rw [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply] at this
    split_ifs at this ⊢ <;> simpa using this
end KernelLocalCharacters
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelLocalCharacters
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (GG EvenUnitaryGroup mat V Ov evO SemilocalCompletion LocalOddUnitary LocalEvenUnitary OddUnitaryIntegralPoints EvenUnitaryIntegralPoints SemilocalIntegralGL PrincipalCongruenceOddUnitary gw EvenUnitaryIndex OddUnitaryIndex UnramifiedTraceCharacter LocalSectionFamilies₂ BorelRadicalQuotientMeasure Sigma0 LT LocalPack RealSubfieldPlacesOutside FnL)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem ex_pos {α : Type} (s : Finset α) (f : α → ℝ) (hf : ∀ a, 0 < f a) : ∃ ε > (0 : ℝ), ∀ a ∈ s, ε ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨min ε (f a), lt_min hε (hf a), fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h b hb)
theorem exists_iwasawa_levi_unipotent (hI : UnitaryLift.IwasawaPropertiesAll) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (ψ : UnramifiedTraceCharacter E) (v : V E) (x : LocalEvenUnitary n v) :
    ∃ a b, ∃ k ∈ EvenUnitaryIntegralPoints n v, x = UnitaryLift.mH a * UnitaryLift.nH b * k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 0, 1, one_mem _, Subsingleton.elim _ _⟩
  · exact (hI E n v (ψ.at v) hn (hO E ψ hU v)).2.1 x
theorem inv_sph (hI : UnitaryLift.IwasawaPropertiesAll) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (ψ : UnramifiedTraceCharacter E) {v : V E}
    {P : Submodule ℂ (FnL n v)} {s : ℂ} {f : LocalEvenUnitary n v → FnL n v} (hf : UnitaryLift.IsSec P s f) {W : FnL n v}
    (hW : ∀ k ∈ EvenUnitaryIntegralPoints n v, f k = W) {h : LocalEvenUnitary n v} (hh : h ∈ EvenUnitaryIntegralPoints n v) : SymplecticTransfer.rt h f = f := by
  funext x
  obtain ⟨a, b, k, hk, rfl⟩ := exists_iwasawa_levi_unipotent hI hO hU ψ v x
  show f (UnitaryLift.mH a * UnitaryLift.nH b * k * h) = f (UnitaryLift.mH a * UnitaryLift.nH b * k)
  rw [mul_assoc (UnitaryLift.mH a * UnitaryLift.nH b) k h, hf.2.1, hf.2.1, hW _ (mul_mem hk hh), hW _ hk]
theorem rightTranslate_one₉ {v : V E} {X : Type} (f : LocalEvenUnitary n v → X) : SymplecticTransfer.rt (1 : LocalEvenUnitary n v) f = f := funext fun x => by simp [SymplecticTransfer.rt]
section lev
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}
theorem small_at (v : RealSubfieldPlacesOutside σ0.S) {P A : Submodule ℂ (FnL n v.1)} {fA fB : ℂ → LocalEvenUnitary n v.1 → FnL n v.1}
    (hA : UnitaryLift.HolSec P b0 1 fA) (hB : UnitaryLift.HolSec A b0 (-1) fB) : ∃ δ > (0 : ℝ), ∀ h : LocalEvenUnitary n v.1,
    (∀ w a b, ‖((mat h).map (evO w) - 1) a b‖ < δ ∧ ‖((mat h⁻¹).map (evO w) - 1) a b‖ < δ) →
    (∀ s : ℂ, b0 + 1 < ((1 : ℤ) : ℝ) * s.re → SymplecticTransfer.rt h (fA s) = fA s) ∧
    (∀ s : ℂ, b0 + 1 < ((-1 : ℤ) : ℝ) * s.re → SymplecticTransfer.rt h (fB s) = fB s) := by
  obtain ⟨δ1, h1, H1⟩ := nhds_small hA.2.2.1 (fun s _ => rightTranslate_one₉ _)
  obtain ⟨δ2, h2, H2⟩ := nhds_small hB.2.2.1 (fun s _ => rightTranslate_one₉ _)
  refine ⟨min δ1 δ2, lt_min h1 h2, fun h hh => ⟨H1 h fun w a b => ⟨(hh w a b).1.trans_le (min_le_left _ _),
    (hh w a b).2.trans_le (min_le_left _ _)⟩, H2 h fun w a b => ⟨(hh w a b).1.trans_le (min_le_right _ _),
    (hh w a b).2.trans_le (min_le_right _ _)⟩⟩⟩
theorem exLev (hI : UnitaryLift.IwasawaPropertiesAll) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) (R : ℝ) :
    ∃ lev : ℕ, 2 ∣ lev ∧ lev ≠ 0 ∧
    ∀ N, lev ∣ N → N ≠ 0 → Lvl b0 1 d.fA N ∧ Lvl b0 (-1) d.fB N ∧
      ∀ w : Ov pk.v2.1, ‖(N : Fv E w.1)‖ * max 1 R < 1 := by
  classical
  choose δ hδpos hδ using fun v => small_at v (d.hol v).1 (d.hol v).2
  obtain ⟨ε0, hε0, hε0le⟩ := ex_pos d.T' δ hδpos
  have hM : (0 : ℝ) < max 1 R := lt_of_lt_of_le one_pos (le_max_left _ _)
  set ε : ℝ := min (min ε0 1) ((2 * max 1 R)⁻¹) with hεd
  have hε : 0 < ε := lt_min (lt_min hε0 one_pos) (by positivity)
  let Wp : Finset (Pl E) := d.T'.biUnion (fun v => v.1.1) ∪ pk.v2.1.1
  obtain ⟨C, -, hC⟩ := CellEstimates.exists_small_nat (F := E) Wp
  obtain ⟨mm, hm1, hmW, -⟩ := hC (max 1 (ε / 2)⁻¹) (le_max_left _ _)
  refine ⟨2 * mm, dvd_mul_right _ _, by omega, fun N hN hN0 => ?_⟩
  have hNw : ∀ w ∈ Wp, ‖(N : Fv E w)‖ < ε := fun w hw => by
    obtain ⟨j, rfl⟩ := hN
    have h1 : ‖(mm : Fv E w)‖ ≤ ε / 2 := by
      have := hmW w hw
      rw [← norm_toV_eq_absv, map_natCast] at this
      exact this.trans ((inv_le_comm₀ (by positivity) (by positivity)).2 (le_max_right _ _))
    calc ‖(((2 * mm * j : ℕ) : ℕ) : Fv E w)‖ = ‖(2 : Fv E w)‖ * ‖(mm : Fv E w)‖ * ‖(j : Fv E w)‖ := by
          push_cast; rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖(mm : Fv E w)‖ * 1 := by
          gcongr
          · exact_mod_cast IsUltrametricDist.norm_natCast_le_one _ 2
          · exact IsUltrametricDist.norm_natCast_le_one _ j
      _ ≤ ε / 2 := by simpa using h1
      _ < ε := half_lt_self hε
  have key : ∀ (v : RealSubfieldPlacesOutside σ0.S) (h : LocalEvenUnitary n v.1), UnitaryLift.emb h ∈ PrincipalCongruenceOddUnitary n v.1 N → h ∈ EvenUnitaryIntegralPoints n v.1 ∧
      (v ∈ d.T' → (∀ s : ℂ, b0 + 1 < ((1 : ℤ) : ℝ) * s.re → SymplecticTransfer.rt h (d.fA v s) = d.fA v s) ∧
        (∀ s : ℂ, b0 + 1 < ((-1 : ℤ) : ℝ) * s.re → SymplecticTransfer.rt h (d.fB v s) = d.fB v s)) := fun v h hK => by
    have hs := emb_small (congruenceSubgroup_le_nearIdentitySubgroup N hK)
    refine ⟨mem_integralPoints_of_norm_sub_one_le fun w a b => ⟨(hs w a b).1.trans (IsUltrametricDist.norm_natCast_le_one _ N),
      (hs w a b).2.trans (IsUltrametricDist.norm_natCast_le_one _ N)⟩, fun hv => hδ v h fun w a b => ?_⟩
    have hw : w.1 ∈ Wp := Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨v, hv, w.2⟩)
    have hle : ε ≤ δ v := (min_le_left _ _).trans ((min_le_left _ _).trans (hε0le v hv))
    exact ⟨(hs w a b).1.trans_lt ((hNw w.1 hw).trans_le hle), (hs w a b).2.trans_lt ((hNw w.1 hw).trans_le hle)⟩
  refine ⟨⟨hN0, fun v s hs h hK => ?_⟩, ⟨hN0, fun v s hs h hK => ?_⟩, fun w => ?_⟩
  · by_cases hv : v ∈ d.T'
    · exact ((key v h hK).2 hv).1 s hs
    · obtain ⟨-, -, ⟨W, -, -, -, hW⟩, -⟩ := d.sph v hv
      exact inv_sph hI hO hU ψ (((d.hol v).1).1 s hs) (hW s hs) (key v h hK).1
  · by_cases hv : v ∈ d.T'
    · exact ((key v h hK).2 hv).2 s hs
    · obtain ⟨-, -, -, ⟨W, -, -, -, hW⟩⟩ := d.sph v hv
      exact inv_sph hI hO hU ψ (((d.hol v).2).1 s hs) (hW s hs) (key v h hK).1
  · have hw : w.1 ∈ Wp := Finset.mem_union_right _ w.2
    calc ‖(N : Fv E w.1)‖ * max 1 R ≤ ε * max 1 R := by gcongr; exact (hNw w.1 hw).le
      _ ≤ (2 * max 1 R)⁻¹ * max 1 R := by gcongr; exact min_le_right _ _
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
end lev
end KernelLocalCharacters
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace SmallLevelKernelLemmas
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

theorem v_eq_of_mem (v v' : V E) (w : Pl E) (h : w ∈ v.1) (h' : w ∈ v'.1) : v = v' := by
  have key : ∀ v : V E, w ∈ v.1 → ∀ x, x ∈ v.1 ↔ x = w ∨ x = cP w := fun v h x => by
    obtain ⟨u, hu⟩ := v.2
    rw [hu] at h ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl
    · rfl
    · rw [show cP (AutomorphyLiftingStatement.conjPlace E u) = u from AutomorphyLiftingStatement.cPl_cPl u]; exact or_comm
  exact Subtype.ext (Finset.ext fun x => (key v h x).trans (key v' h' x).symm)

theorem finprod_prod_placesAbove {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) (f : SymplecticTransfer.Pf E S → ℂ)
    (hf : (Function.mulSupport f).Finite) : ∏ᶠ v : RealSubfieldPlacesOutside S, ∏ w : Ov v.1, f (v.pf w) = ∏ᶠ w, f w := by
  classical
  let p : (Σ v : RealSubfieldPlacesOutside S, Ov v.1) → SymplecticTransfer.Pf E S := fun x => x.1.pf x.2
  have mo : ∀ w : SymplecticTransfer.Pf E S, ∀ u ∈ (UnitaryLift.orb w.1).1, u ∉ S := fun w u hu => by
    simp only [UnitaryLift.orb, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact w.2
    · exact fun e => w.2 (AutomorphyLiftingStatement.cPl_cPl w.1 ▸ hS _ e)
  have hp : Function.Bijective p := by
    constructor
    · rintro ⟨v, w⟩ ⟨v', w'⟩ h
      have e : w.1 = w'.1 := congrArg Subtype.val h
      have e' : v = v' := Subtype.ext (v_eq_of_mem v.1 v'.1 w.1 w.2 (e ▸ w'.2))
      subst e'
      have : w = w' := Subtype.ext e
      subst this; rfl
    · intro w
      exact ⟨⟨⟨UnitaryLift.orb w.1, mo w⟩, (UnitaryLift.atO w.1)⟩, rfl⟩
  have hfin : (Function.mulSupport (f ∘ p)).Finite := hf.preimage hp.injective.injOn
  have e1 : ∏ᶠ w, f w = ∏ᶠ x, (f ∘ p) x := (finprod_eq_of_bijective p hp fun _ => rfl).symm
  rw [e1, finprod_eq_prod_of_mulSupport_subset (f ∘ p) (s := (hfin.toFinset.image Sigma.fst).sigma fun _ => Finset.univ)
    fun x hx => by
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Set.Finite.mem_toFinset, Finset.coe_univ, Set.mem_univ, and_true]
      exact ⟨x, hx, rfl⟩,
    Finset.prod_sigma]
  refine finprod_eq_prod_of_mulSupport_subset _ fun v hv => ?_
  by_contra hn
  refine hv (Finset.prod_eq_one fun w _ => ?_)
  by_contra h
  exact hn (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨v, w⟩, hfin.mem_toFinset.2 h, rfl⟩))

theorem semilocalChar_trivial_on_integers (ψ : UnramifiedTraceCharacter E) (S : Finset (Pl E)) : IsTrivialOnIntegralOutside S ψ.χ := by
  classical
  intro y _ hy
  let t : Finset (Pl E) → AutomorphicRepresentationsGL.FiniteAdeles₄ E := fun T => ∑ v ∈ T, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y)
  have et : ∀ T w, AutomorphicRepresentationsGL.ev w (t T) = if w ∈ T then AutomorphicRepresentationsGL.ev w y else 0 := fun T w => by
    simp only [t, map_sum]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem w h (fun b _ hb => by rw [AutomorphicRepresentationsGL.ev_update_ne hb.symm]; simp), AutomorphicRepresentationsGL.ev_update_self]
    · exact Finset.sum_eq_zero fun b hb => by rw [AutomorphicRepresentationsGL.ev_update_ne (ne_of_mem_of_not_mem hb h).symm]; simp
  have ht : Tendsto (fun T => y - t T) atTop (𝓝 0) :=
    AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun T v => by
      rw [map_sub, et]
      split_ifs
      · simp
      · simpa using hy v) fun z _ hz => AutomorphicRepresentationsGL.ext_ev fun v => by
      have a := hz.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont v).continuousAt
      have b : Tendsto (AutomorphicRepresentationsGL.ev v ∘ fun T => y - t T) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ({v} : Finset (Pl E))] with T hT
        rw [Function.comp, map_sub, et, if_pos (hT (Finset.mem_singleton_self v)), sub_self]
      rw [map_zero]
      exact eq_of_nhds_neBot (a.clusterPt.mono b)
  have c : Continuous fun x : AutomorphicRepresentationsGL.FiniteAdeles₄ E => ψ.χ ((0, x) : AdeleRingProduct E) := ψ.ps.cont.comp (by fun_prop)
  have h1 : Tendsto (fun T => ψ.χ ((0, t T) : AdeleRingProduct E)) atTop (𝓝 (ψ.χ ((0, y) : AdeleRingProduct E))) := by
    have : Tendsto t atTop (𝓝 y) := by simpa using ht.const_sub y
    exact (c.tendsto y).comp this
  have h2 : ∀ T, ψ.χ ((0, t T) : AdeleRingProduct E) = 1 := fun T => by
    induction T using Finset.induction_on with
    | empty => exact (congrArg ψ.χ (by simp [t])).trans (AddChar.map_zero_eq_one ψ.χ)
    | insert v T hv ih =>
      have e : t (insert v T) = AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y) + t T := Finset.sum_insert hv
      rw [e, show ((0, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y) + t T) : AdeleRingProduct E) = (0, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y)) + (0, t T) by simp,
        AddChar.map_add_eq_mul, ih, ψ.loc_eq, ψ.triv v _ (hy v)]
      simp
  exact tendsto_nhds_unique h1 (by simp only [h2]; exact tendsto_const_nhds)

theorem exists_unipotent_coset_reps : ∃ Rp : Set (RationalUnitaryGroup E n), IsRepsN Rp := by
  obtain ⟨Rp, h⟩ := SymplecticTransfer.exists_reps_left ((SymplecticTransfer.unitriangularSubgroup (Fin (2 * n + 1)) E).comap (RationalUnitaryGroup E n).subtype)
  exact ⟨Rp, h⟩

theorem exists_Reps : ∃ Rep : (Fin n → E) → Set (GL (Fin n) E), IsReps Rep := by
  obtain ⟨Rp, h⟩ := SymplecticTransfer.exists_reps_left (SymplecticTransfer.unitriangularSubgroup (Fin n) E)
  refine ⟨fun y => {a | a ∈ Rp ∧ SymplecticTransfer.eA n E ᵥ* a.val = y}, fun y => ⟨fun a ha => ha.2, fun a ha => ?_⟩⟩
  obtain ⟨r, ⟨hr, x, hx, e⟩, hu⟩ := h a
  refine ⟨r, ⟨⟨hr, ?_⟩, x, hx, e⟩, ?_⟩
  · rw [← ha, e, Units.val_mul, ← vecMul_vecMul, SymplecticTransfer.lastBasisVector_vecMul hx]
  · rintro r' ⟨⟨hr', -⟩, ν, hν, e'⟩
    exact hu r' ⟨hr', ν, hν, e'⟩

def LocalConstantFinprod {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) : ℝ := ∏ᶠ v, d.A v
theorem SDAt_pos_of_localPack {pk : LocalPack m σ0 φ} {ξ} (d : pk.AdmissibleSectionData ℒ ξ) : 0 < LocalConstantFinprod d := by
  rw [LocalConstantFinprod, finprod_eq_prod_of_mulSupport_subset (s := d.T') _ fun v hv => by
    by_contra h
    exact hv (d.sph v h).1]
  exact Finset.prod_pos fun v _ => d.pos v
end SmallLevelKernelLemmas
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace SmallLevelKernelLemmas
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter mG V Ov cP prA prf mat ixE evO cO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

def mAh : UnitaryConverseTheorem.GLAdeles E n →* GG n (AdeleRingProduct E) := UnitaryLift.emb.comp (UnitaryLift.mH.comp LocalHarmonicAnalysis.FlathNumberField.jG)
theorem mAh_eq (a : UnitaryConverseTheorem.GLAdeles E n) : mAh a = mG (LocalHarmonicAnalysis.FlathNumberField.jG a) := rfl

theorem mAh_cont : Continuous (mAh : UnitaryConverseTheorem.GLAdeles E n → GG n (AdeleRingProduct E)) := by
  have cj : Continuous (LocalHarmonicAnalysis.FlathNumberField.jG : UnitaryConverseTheorem.GLAdeles E n → GL (Fin n) (AdeleRingProduct E)) := LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous
  have hv : Continuous fun a : UnitaryConverseTheorem.GLAdeles E n => mat (mAh a) := by
    have : (fun a : UnitaryConverseTheorem.GLAdeles E n => mat (mAh a)) = fun a => fromBlocks (fromBlocks (LocalHarmonicAnalysis.FlathNumberField.jG a).val 0 0
        ((LocalHarmonicAnalysis.FlathNumberField.jG a)⁻¹).valᴴ) 0 0 1 := funext fun a => mat_leviElement _
    rw [this]
    exact (((Units.continuous_val.comp cj).matrix_fromBlocks continuous_const continuous_const
      (Units.continuous_coe_inv.comp cj).matrix_conjTranspose).matrix_fromBlocks continuous_const continuous_const
      continuous_const)
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨hv, ?_⟩)
  have : (fun x => (((Subtype.val ∘ (mAh : UnitaryConverseTheorem.GLAdeles E n → GG n (AdeleRingProduct E))) x)⁻¹).val) = fun a => mat (mAh a⁻¹) :=
    funext fun a => by simp [mat, map_inv]
  rw [this]
  exact hv.comp continuous_inv

theorem mAh_rat {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) (a : GL (Fin n) E) :
    mAh (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a) = (grU S hS n).ρ ((grU S hS n).mm a) := by
  rw [mAh_eq, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, adelicDatum_rho_levi]

section ent
variable {R : Type} [NormedRing R]
theorem ent_mul (f : AdeleRingProduct E →+* R) {g g₀ : GG n (AdeleRingProduct E)} {B B₀ : ℝ} (h0 : 0 ≤ B)
    (hB : ∀ a b, ‖f ((rG g).val a b)‖ ≤ B) (hB₀ : ∀ a b, ‖f ((rG g₀).val a b)‖ ≤ B₀) (a b) :
    ‖f ((rG (g * g₀)).val a b)‖ ≤ (2 * n + 1) * (B * B₀) := by
  rw [map_mul, Units.val_mul, mul_apply, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * B₀) fun k _ => ?_).trans_eq (by simp))
  rw [map_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul (hB _ _) (hB₀ _ _) (norm_nonneg _) h0)
theorem norm_leviEmbedding_entry_le (f : AdeleRingProduct E →+* R) (hf1 : ‖f 1‖ ≤ 1) (b : GL (Fin n) (AdeleRingProduct E)) {B : ℝ} (h1 : 1 ≤ B)
    (hb : ∀ i j, ‖f (b.val i j)‖ ≤ B) (hb' : ∀ i j, ‖f (star ((b⁻¹).val j i))‖ ≤ B) (x y) :
    ‖f ((rG (mG b : GG n (AdeleRingProduct E))).val x y)‖ ≤ B := by
  obtain ⟨x, rfl⟩ := (ixE n).surjective x
  obtain ⟨y, rfl⟩ := (ixE n).surjective y
  rw [reindexGL_val_index, mat_leviElement]
  have h0 : ‖f 0‖ ≤ B := by simp; linarith
  rcases x with (i | i) | i <;> rcases y with (j | j) | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, conjTranspose_apply,
      Matrix.zero_apply]
  · exact hb _ _
  · exact h0
  · exact h0
  · exact h0
  · exact hb' _ _
  · exact h0
  · exact h0
  · exact h0
  · obtain rfl : i = j := Subsingleton.elim _ _
    rw [one_apply_eq]; linarith
end ent

def fR : AdeleRingProduct E →+* ArchimedeanCompletionProduct E := RingHom.fst _ _
theorem fR_apply (x : AdeleRingProduct E) : fR x = x.1 := rfl
theorem norm_one_archimedean_le_one : ‖(1 : ArchimedeanCompletionProduct E)‖ ≤ 1 :=
  max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by simp)
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun w => by simp)
theorem norm_fst_star (x : AdeleRingProduct E) : ‖(star x).1‖ = ‖x.1‖ := norm_star _
theorem one_le_hI (a : UnitaryConverseTheorem.GLAdeles E n) : 1 ≤ hI a := by
  have h1 : 0 ≤ nI a := norm_nonneg _
  have h2 : 0 ≤ nI a⁻¹ := norm_nonneg _
  rw [hI]; linarith
theorem hI_inv (a : UnitaryConverseTheorem.GLAdeles E n) : hI a⁻¹ = hI a := by rw [hI, hI, inv_inv]; ring
theorem norm_entry_fst_le_archimedeanHeight (a : UnitaryConverseTheorem.GLAdeles E n) (i j) : ‖((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1‖ ≤ hI a := by
  have h1 : ‖((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1‖ ≤ nI a :=
    (norm_le_pi_norm (fun j => ((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1) j).trans
      (norm_le_pi_norm (fun i j => ((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j).1) i)
  have h2 : 0 ≤ nI a⁻¹ := norm_nonneg _
  rw [hI]; linarith
theorem ent_mAh_inf (a : UnitaryConverseTheorem.GLAdeles E n) (x y) : ‖fR ((rG (mAh a)).val x y)‖ ≤ hI a := by
  have h1 : ‖fR (1 : AdeleRingProduct E)‖ ≤ 1 := by rw [map_one]; exact norm_one_archimedean_le_one
  have h2 : ∀ i j, ‖fR ((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j)‖ ≤ hI a := fun i j => by rw [fR_apply]; exact norm_entry_fst_le_archimedeanHeight a i j
  have h3 : ∀ i j, ‖fR (star (((LocalHarmonicAnalysis.FlathNumberField.jG a)⁻¹).val j i))‖ ≤ hI a := fun i j => by
    rw [fR_apply, norm_fst_star, ← map_inv, ← hI_inv]
    exact norm_entry_fst_le_archimedeanHeight _ _ _
  exact norm_leviEmbedding_entry_le fR h1 (LocalHarmonicAnalysis.FlathNumberField.jG a) (one_le_hI a) h2 h3 x y

theorem groupNorm_eq_one_add_norm_add_norm_inv {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) (g : GG n (AdeleRingProduct E)) :
    (grU S hS n).nG g = 1 + ‖fun x y => fR ((rG g).val x y)‖ + ‖fun x y => fR ((rG g⁻¹).val x y)‖ := by
  unfold SemilocalUnitaryGroup.nG
  rfl
theorem mAh_inf {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) (g₀ : GG n (AdeleRingProduct E)) :
    ∃ C, ∀ a, (grU S hS n).nG (mAh a * g₀) ≤ C * hI a := by
  obtain ⟨B, p1, b1⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖fR ((rG g₀).val x y)‖ ≤ B :=
    ⟨_, norm_nonneg _, fun x y => (norm_le_pi_norm (fun y => fR ((rG g₀).val x y)) y).trans
      (norm_le_pi_norm (fun x y => fR ((rG g₀).val x y)) x)⟩
  obtain ⟨B', p2, b2⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, ‖fR ((rG g₀⁻¹).val x y)‖ ≤ B :=
    ⟨_, norm_nonneg _, fun x y => (norm_le_pi_norm (fun y => fR ((rG g₀⁻¹).val x y)) y).trans
      (norm_le_pi_norm (fun x y => fR ((rG g₀⁻¹).val x y)) x)⟩
  refine ⟨1 + (2 * n + 1) * B + (2 * n + 1) * B', fun a => ?_⟩
  have ha := one_le_hI a
  have ha0 : 0 ≤ hI a := by linarith
  have q1 : 0 ≤ (2 * (n : ℝ) + 1) * (hI a * B) := mul_nonneg (by positivity) (mul_nonneg ha0 p1)
  have q2 : 0 ≤ (2 * (n : ℝ) + 1) * (B' * hI a) := mul_nonneg (by positivity) (mul_nonneg p2 ha0)
  have c1 : ‖fun x y => fR ((rG (mAh a * g₀)).val x y)‖ ≤ (2 * n + 1) * (hI a * B) :=
    (pi_norm_le_iff_of_nonneg q1).2 fun x => (pi_norm_le_iff_of_nonneg q1).2 fun y =>
      ent_mul (R := ArchimedeanCompletionProduct E) fR (B := hI a) ha0 (ent_mAh_inf a) b1 x y
  have c2 : ‖fun x y => fR ((rG (mAh a * g₀)⁻¹).val x y)‖ ≤ (2 * n + 1) * (B' * hI a) := by
    rw [_root_.mul_inv_rev, ← map_inv]
    have b3 : ∀ x y, ‖fR ((rG (mAh a⁻¹)).val x y)‖ ≤ hI a := fun x y => by
      rw [← hI_inv]; exact ent_mAh_inf _ _ _
    exact (pi_norm_le_iff_of_nonneg q2).2 fun x => (pi_norm_le_iff_of_nonneg q2).2 fun y =>
      ent_mul (R := ArchimedeanCompletionProduct E) fR (B₀ := hI a) p2 b2 b3 x y
  refine (groupNorm_eq_one_add_norm_add_norm_inv hS (mAh a * g₀)).le.trans ?_
  nlinarith

theorem norm_eV_star (v : Pl E) (x : AdeleRingProduct E) : ‖eV v (star x)‖ = ‖eV (cP v) x‖ := by
  have := norm_evO_star (UnitaryLift.atO v) (prA (UnitaryLift.orb v) x)
  rw [← UnitaryLift.adeleProjection_star] at this
  exact this
theorem boundedAtPlaces_of_norm_entry_le {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) {C : ℝ} {g : GG n (AdeleRingProduct E)}
    (h : ∀ v ∈ S, ∀ a b, ‖eV v ((rG g).val a b)‖ ≤ C ∧ ‖eV v ((rG g⁻¹).val a b)‖ ≤ C) : (grU S hS n).IsBoundedAtPlaces C g := h
theorem exists_ent (S : Finset (Pl E)) (g : GG n (AdeleRingProduct E)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ S, ∀ x y, ‖eV v ((rG g).val x y)‖ ≤ D :=
  ⟨‖(fun v x y => eV v.1 ((rG g).val x y) : (v : S) → Fin (2 * n + 1) → Fin (2 * n + 1) → Fv E v.1)‖, norm_nonneg _,
    fun v hv x y => (norm_le_pi_norm (fun y => eV v ((rG g).val x y)) y).trans
      ((norm_le_pi_norm (fun x y => eV v ((rG g).val x y)) x).trans
        (norm_le_pi_norm (fun (v : S) x y => eV v.1 ((rG g).val x y) :
          (v : S) → Fin (2 * n + 1) → Fin (2 * n + 1) → Fv E v.1) ⟨v, hv⟩))⟩
theorem exists_bd (S : Finset (Pl E)) {Ω : Set (GLFiniteAdeles E n)} (hΩ : IsCompact Ω) : ∃ B : ℝ, 1 ≤ B ∧ ∀ a ∈ Ω, ∀ v ∈ S, ∀ i j,
    ‖AutomorphicRepresentationsGL.ev v (a.val i j)‖ ≤ B ∧ ‖AutomorphicRepresentationsGL.ev v ((a⁻¹).val i j)‖ ≤ B := by
  let F : GLFiniteAdeles E n → ((v : S) → Fin n → Fin n → Fv E v.1) := fun a v i j => AutomorphicRepresentationsGL.ev v.1 (a.val i j)
  let F' : GLFiniteAdeles E n → ((v : S) → Fin n → Fin n → Fv E v.1) := fun a v i j => AutomorphicRepresentationsGL.ev v.1 ((a⁻¹).val i j)
  have cF : Continuous F := continuous_pi fun v => continuous_pi fun i => continuous_pi fun j =>
    (AutomorphicRepresentationsGL.ev_cont v.1).comp (Units.continuous_val.matrix_elem i j)
  have cF' : Continuous F' := continuous_pi fun v => continuous_pi fun i => continuous_pi fun j =>
    (AutomorphicRepresentationsGL.ev_cont v.1).comp (Units.continuous_coe_inv.matrix_elem i j)
  obtain ⟨C, hC⟩ := hΩ.exists_bound_of_continuousOn cF.continuousOn
  obtain ⟨C', hC'⟩ := hΩ.exists_bound_of_continuousOn cF'.continuousOn
  refine ⟨1 + |C| + |C'|, by have := abs_nonneg C; have := abs_nonneg C'; linarith, fun a ha v hv i j => ⟨?_, ?_⟩⟩
  · have e : ‖AutomorphicRepresentationsGL.ev v (a.val i j)‖ ≤ ‖F a‖ := (norm_le_pi_norm (fun j => AutomorphicRepresentationsGL.ev v (a.val i j)) j).trans
      ((norm_le_pi_norm (fun i j => AutomorphicRepresentationsGL.ev v (a.val i j)) i).trans (norm_le_pi_norm (F a) ⟨v, hv⟩))
    have := hC a ha; have := le_abs_self C; have := abs_nonneg C'; linarith
  · have e : ‖AutomorphicRepresentationsGL.ev v ((a⁻¹).val i j)‖ ≤ ‖F' a‖ := (norm_le_pi_norm (fun j => AutomorphicRepresentationsGL.ev v ((a⁻¹).val i j)) j).trans
      ((norm_le_pi_norm (fun i j => AutomorphicRepresentationsGL.ev v ((a⁻¹).val i j)) i).trans (norm_le_pi_norm (F' a) ⟨v, hv⟩))
    have := hC' a ha; have := le_abs_self C'; have := abs_nonneg C; linarith
theorem eval_adelicMatrix_entry (v : Pl E) (a : UnitaryConverseTheorem.GLAdeles E n) (i j) : eV v ((LocalHarmonicAnalysis.FlathNumberField.jG a).val i j) = AutomorphicRepresentationsGL.ev v (a.2.val i j) := rfl
theorem eval_adelicMatrix_inv_entry (v : Pl E) (a : UnitaryConverseTheorem.GLAdeles E n) (i j) :
    eV v (((LocalHarmonicAnalysis.FlathNumberField.jG a)⁻¹).val i j) = AutomorphicRepresentationsGL.ev v ((a.2⁻¹).val i j) := by
  rw [← map_inv]; rfl
theorem ent_mAh_S {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) {B : ℝ} (h1 : 1 ≤ B) (a : UnitaryConverseTheorem.GLAdeles E n)
    (h : ∀ v ∈ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev v (a.2.val i j)‖ ≤ B ∧ ‖AutomorphicRepresentationsGL.ev v ((a.2⁻¹).val i j)‖ ≤ B) {v : Pl E} (hv : v ∈ S) (x y) :
    ‖eV v ((rG (mAh a)).val x y)‖ ≤ B :=
  norm_leviEmbedding_entry_le (eV v) (by rw [map_one, norm_one]) (LocalHarmonicAnalysis.FlathNumberField.jG a) h1 (fun i j => by rw [eval_adelicMatrix_entry]; exact (h v hv i j).1)
    (fun i j => by rw [norm_eV_star, eval_adelicMatrix_inv_entry]; exact (h _ (hS v hv) j i).2) x y

theorem mAh_S {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) (g₀ : GG n (AdeleRingProduct E)) :
    ∀ Ω : Set (GLFiniteAdeles E n), IsCompact Ω → ∃ C, ∀ a : UnitaryConverseTheorem.GLAdeles E n, a.2 ∈ Ω → (grU S hS n).IsBoundedAtPlaces C (mAh a * g₀) := by
  intro Ω hΩ
  obtain ⟨B, h1, hB⟩ := exists_bd S hΩ
  obtain ⟨D, d0, hD⟩ := exists_ent S g₀
  obtain ⟨D', d0', hD'⟩ := exists_ent S g₀⁻¹
  have b0 : 0 ≤ B := by linarith
  have q1 : 0 ≤ (2 * (n : ℝ) + 1) * (B * D) := mul_nonneg (by positivity) (mul_nonneg b0 d0)
  have q2 : 0 ≤ (2 * (n : ℝ) + 1) * (D' * B) := mul_nonneg (by positivity) (mul_nonneg d0' b0)
  refine ⟨(2 * n + 1) * (B * D) + (2 * n + 1) * (D' * B), fun a ha => boundedAtPlaces_of_norm_entry_le hS (g := mAh a * g₀) fun v hv x y => ⟨?_, ?_⟩⟩
  · exact (ent_mul (eV v) b0 (ent_mAh_S hS h1 a (hB _ ha) hv) (hD v hv) x y).trans (by linarith)
  · rw [_root_.mul_inv_rev, ← map_inv]
    refine (ent_mul (eV v) d0' (hD' v hv) (ent_mAh_S hS h1 a⁻¹ (fun v hv i j => ?_) hv) x y).trans (by linarith)
    have := hB _ ha v hv i j
    rw [Prod.snd_inv, inv_inv]
    exact this.symm
end SmallLevelKernelLemmas
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelWhittakerFamily
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open AutomorphicRepresentationsGL.Loc (cp)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

theorem locFam (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) (ψ : UnramifiedTraceCharacter E) {S : Finset (Pl E)} (φ : UnitaryLift.Datum S n b0) :
    LocFam (φ.P ψ) := by
  have hc : ∀ w : Pl E, Continuous (ψ.loc w) := fun w => (hO E ψ hU (UnitaryLift.orb w)).cont (UnitaryLift.atO w)
  have h1 : ∀ w : Pl E, ψ.loc w ≠ 1 := fun w => (hO E ψ hU (UnitaryLift.orb w)).ne (UnitaryLift.atO w)
  have wh := LocalHarmonicAnalysis.GelfandKazhdan.inWhAll E n LocalHarmonicAnalysis.inIrrAdm LocalHarmonicAnalysis.casselmanCriterionGL_holds
  refine ⟨fun v => SymplecticTransfer.Fam.rInv_whittakerModel _ _, fun v W h => SymplecticTransfer.Fam.fSmooth_of_mem_whittakerModel h,
    fun v => WhittakerFunctionals.exists_mem_whittakerModel_one_ne_zero (WhittakerFunctionals.inJac (hc _) (h1 _) (wh v.1 _ _ (hc _) (h1 _))) _, ?_⟩
  have hu : ∀ᶠ v : SymplecticTransfer.Pf E S in cofinite, SymplecticTransfer.Unram v.1 (ψ.loc v.1) :=
    Subtype.val_injective.tendsto_cofinite.eventually ψ.unram
  filter_upwards [φ.unr, hu] with v a b
  obtain ⟨W, h, n0, k, e, u, sp⟩ := LocalHarmonicAnalysis.Sph.e7Sph E n v.1 (ψ.loc v.1) (φ.fam v) (φ.z v) (hc _) (h1 _) a (φ.lang v)
  exact ⟨W, ⟨h, n0, k, u, sp⟩, e b⟩

theorem cp_rat_scalar_eq_smul_one (v : Pl E) (t : Eˣ) :
    (cp v (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (GeneralLinearGroup.scalar (Fin n) t)).2).val = toV v t.val • (1 : Matrix (Fin n) (Fin n) _) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [AutomorphicRepresentationsGL.Loc.cp, AutomorphicRepresentationsGL.rationalToAdelicGL₄, GeneralLinearGroup.scalar, AutomorphicRepresentationsGL.ev_alg]
  · simp [AutomorphicRepresentationsGL.Loc.cp, AutomorphicRepresentationsGL.rationalToAdelicGL₄, GeneralLinearGroup.scalar, h]

theorem b0_nonneg {S : Finset (Pl E)} (φ : UnitaryLift.Datum S n b0) : 0 ≤ (n : ℝ) * b0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Infinite (SymplecticTransfer.Pf E S) := (S.finite_toSet.infinite_compl).to_subtype
  obtain ⟨v⟩ : Nonempty (SymplecticTransfer.Pf E S) := inferInstance
  exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (φ.bd v ((φ.fam v).β.blk ⟨0, hn⟩)))

theorem cen_nat {S : Finset (Pl E)} (φ : UnitaryLift.Datum S n b0) (ψ : UnramifiedTraceCharacter E) {ξ : LocalFunctionFamily₃ S n} (hp : Pure (φ.P ψ) ξ) (T : ℕ) :
    ∃ c : ℂ, ∀ t : Eˣ, t.val = T → c ≠ 0 ∧ ‖c‖ ≤ (T : ℝ) ^ (Module.finrank ℚ E * n * b0) ∧
      ∀ a, productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (GeneralLinearGroup.scalar (Fin n) t * a)).2 = c * productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 := by
  by_cases hT : T = 0
  · refine ⟨1, fun t ht => absurd ?_ t.ne_zero⟩
    rw [ht, hT]; simp
  have T0 : (T : E) ≠ 0 := Nat.cast_ne_zero.2 hT
  have T0' : ∀ v : SymplecticTransfer.Pf E S, toV v.1 (T : E) ≠ 0 := fun v => (map_ne_zero _).2 T0
  choose ω h0 h1 h2 h3 using fun v : SymplecticTransfer.Pf E S => SymplecticTransfer.HeightsAndSections.cen_loc (WhittakerFunctionals.inSchur E) (ψ.loc v.1) (φ.fam v) (φ.z v) (φ.bd v)
    (toV v.1 (T : E)) (T0' v) (KernelLocalCharacters.nat_le T v.1)
  have evn : ∀ᶠ v : SymplecticTransfer.Pf E S in cofinite, ‖toV v.1 (T : E)‖ = 1 := fin_sub S (hasFiniteMulSupport_norm_toCompletion T0)
  have ev : ∀ᶠ v in cofinite, ω v = 1 := by
    filter_upwards [hp.2, evn] with v hW hv
    let t : GL (Fin n) (Fv E v.1) := SymplecticTransfer.dg fun _ => Units.mk0 _ (T0' v)
    have := h3 v (ξ v) (hp.1 v) t (by ext i j; simp [t, SymplecticTransfer.diagonalGL_val, diagonal, one_apply]) 1
    have h2 := congrFun (hW.2 t (SymplecticTransfer.diagonal_mem_integralGL_iff.2 fun _ => hv)) 1
    rw [SymplecticTransfer.rightTranslate_apply₂, one_mul] at h2
    rw [mul_one, h2, hW.1, mul_one] at this
    exact this.symm
  refine ⟨∏ᶠ v, ω v, fun t ht => ⟨finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) h0, ?_, fun a => ?_⟩⟩
  · have hb := b0_nonneg φ
    have evi : ∀ᶠ v : SymplecticTransfer.Pf E S in cofinite, ‖toV v.1 (T : E)‖⁻¹ = 1 := evn.mono fun v h => by rw [h, inv_one]
    have evr : ∀ᶠ v : SymplecticTransfer.Pf E S in cofinite, ‖toV v.1 (T : E)‖⁻¹ ^ (n * b0) = 1 :=
      evi.mono fun v h => by rw [h, Real.one_rpow]
    have Tp : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
    calc ‖∏ᶠ v, ω v‖ = ∏ᶠ v, ‖ω v‖ := SymplecticTransfer.HeightsAndSections.fp_norm ev
      _ ≤ ∏ᶠ v : SymplecticTransfer.Pf E S, ‖toV v.1 (T : E)‖⁻¹ ^ (n * b0) :=
        finprod_le_finprod₀ (SymplecticTransfer.HeightsAndSections.hfs (ev.mono fun v h => by simp [h])) (fun _ => norm_nonneg _) (SymplecticTransfer.HeightsAndSections.hfs evr) h1
      _ = (∏ᶠ v : SymplecticTransfer.Pf E S, ‖toV v.1 (T : E)‖⁻¹) ^ (n * b0) := SymplecticTransfer.HeightsAndSections.fp_rpow evi (fun _ => by positivity) _
      _ = (∏ᶠ v : SymplecticTransfer.Pf E S, ‖toV v.1 (T : E)‖)⁻¹ ^ (n * b0) := by rw [finprod_inv_distrib]
      _ ≤ ((T : ℝ) ^ Module.finrank ℚ E) ^ (n * b0) := by
        refine Real.rpow_le_rpow (inv_nonneg.2 (KernelLocalCharacters.fp_nat_pos S hT).le) ?_ hb
        rw [inv_le_comm₀ (KernelLocalCharacters.fp_nat_pos S hT) (by positivity)]
        exact KernelLocalCharacters.fp_nat_ge S hT
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul Tp.le, mul_assoc]
  · rw [productOutside_def, productOutside_def, ← finprod_mul_distrib (SymplecticTransfer.HeightsAndSections.hfs ev) (finite_mulSupport_local_factors hp.2 _)]
    refine finprod_congr fun v => ?_
    rw [map_mul, Prod.snd_mul, map_mul]
    exact h3 v (ξ v) (hp.1 v) _ (by rw [cp_rat_scalar_eq_smul_one, ht]) _

theorem whittakerProduct_scalar_mul_eq {pk : LocalPack m σ0 φ} {ξ} (hp : Pure (φ.P ψ) ξ) (d : pk.AdmissibleSectionData ℒ ξ) : ∃ ω : ℕ → ℂ,
    ∀ (T : ℕ) (t : Eˣ), t.val = T → ω T ≠ 0 ∧ ‖ω T‖ ≤ (T : ℝ) ^ (Module.finrank ℚ E * n * b0) ∧
      ∀ a, productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (GeneralLinearGroup.scalar (Fin n) t * a)).2 = ω T * productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2 := by
  choose ω h using cen_nat φ ψ hp
  exact ⟨ω, h⟩
end KernelWhittakerFamily
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KernelWhittakerFamily
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV jG)
open AutomorphicRepresentationsGL.Loc (cp)
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces mat evO)
open KD (mAh)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {b0 : ℝ} {ψ : UnramifiedTraceCharacter E}

section gen
variable {A : Type} [CommRing A] [StarRing A]
theorem continuous_leviEmbedding₃ [TopologicalSpace A] [IsTopologicalRing A] [ContinuousStar A] :
    Continuous (mG : GL (Fin n) A → GG n A) := by
  have h : Continuous fun a : GL (Fin n) A => mat (mG a) := by
    simp only [mat_leviElement]
    exact (Continuous.matrix_fromBlocks (Continuous.matrix_fromBlocks Units.continuous_val continuous_const
      continuous_const (Units.continuous_coe_inv.matrix_conjTranspose)) continuous_const continuous_const continuous_const)
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨h, ?_⟩) _
  have e : (fun a : GL (Fin n) A => (((mG a : GG n A).1⁻¹ : GL _ A)).val) = fun a => mat (mG a⁻¹) :=
    funext fun a => by
      have e0 : mG a⁻¹ = (mG a)⁻¹ := (UnitaryLift.emb.comp UnitaryLift.mH).map_inv a
      rw [e0]; rfl
  rw [e]
  exact h.comp continuous_inv

theorem leviEmbedding_mem_unipotent {a : GL (Fin n) A} (h : SymplecticTransfer.UniT a) : mG a ∈ OddUnitaryBorelRadical n A := by
  have hi := h.inv
  refine mem_NG_iff_unitriangular_reindex.2 fun p q hpq => ?_
  obtain ⟨p, rfl⟩ := (UnitaryLift.ixE n).surjective p
  obtain ⟨q, rfl⟩ := (UnitaryLift.ixE n).surjective q
  rw [reindexGL_val_index, mat_leviElement]
  rw [Fin.le_def] at hpq
  simp only [one_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases p with (i | i) | i <;> rcases q with (j | j) | j
  · have := h i j (Fin.le_def.2 (by simpa using hpq))
    simpa [one_apply] using this
  · have := i.2; have := j.2; simp at hpq; omega
  · have := i.2; simp at hpq; omega
  · simp
  · have := hi j i (Fin.le_def.2 (by have := i.2; have := j.2; simp at hpq; omega))
    show star ((a⁻¹).val j i) = _
    rw [this]
    by_cases e : i = j
    · subst e; simp
    · simp [one_apply, e, Ne.symm e]
  · simp
  · simp
  · have := j.2; simp at hpq; omega
  · simp

theorem unipotentArg_leviEmbedding (a : GL (Fin n) A) : UnitaryLift.whittakerArgument (mG a) = SymplecticTransfer.supA a.val := by
  simp [UnitaryLift.whittakerArgument, mat_leviElement]
end gen

theorem continuous_jG_adelic : Continuous (jG : UnitaryConverseTheorem.GLAdeles E n → _) :=
  Units.continuous_iff.2 ⟨LocalHarmonicAnalysis.FlathNumberField.continuous_vG, LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_inv⟩
theorem mAh_cont' : Continuous (mAh : UnitaryConverseTheorem.GLAdeles E n → GG n (AdeleRingProduct E)) := continuous_leviEmbedding₃.comp continuous_jG_adelic

theorem pC_mAh_eq_mG_map (x : AutomorphicRepresentationsGL.CP E) (a : UnitaryConverseTheorem.GLAdeles E n) : archimedeanProjection x (mAh a) = mG (GeneralLinearGroup.map (eC x) (jG a)) :=
  mapG_leviElement _ _ _
theorem pV_mAh_eq_mG_map (v : V E) (a : UnitaryConverseTheorem.GLAdeles E n) : pV v (mAh a) = mG (GeneralLinearGroup.map (prA v) (jG a)) :=
  mapG_leviElement _ _ _

theorem map_localProj_eq_one (v : V E) (g : UnitaryConverseTheorem.GLAdeles E n) (h : ∀ w : Ov v, cA w.1 g = 1) :
    GeneralLinearGroup.map (prA v) (jG g) = 1 := by
  refine Units.ext (Matrix.ext fun a b => funext fun w => ?_)
  have e : (cA w.1 g).val a b = (1 : Matrix (Fin n) (Fin n) (Fv E w.1)) a b := by rw [h w]; rfl
  refine Eq.trans e ?_
  by_cases hab : a = b
  · subst hab; simp; rfl
  · simp [hab]; rfl

theorem map_complexEval_finite_eq_one (x : AutomorphicRepresentationsGL.CP E) (h : GLFiniteAdeles E n) :
    GeneralLinearGroup.map (eC x) (jG ((1, h) : UnitaryConverseTheorem.GLAdeles E n)) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  rfl

theorem pC_mAh_finite_eq_one (x : AutomorphicRepresentationsGL.CP E) (h : GLFiniteAdeles E n) : archimedeanProjection x (mAh ((1, h) : UnitaryConverseTheorem.GLAdeles E n)) = 1 := by
  rw [pC_mAh_eq_mG_map, map_complexEval_finite_eq_one]; exact (UnitaryLift.emb.comp UnitaryLift.mH).map_one
theorem pV_mAh_eq_one_of_cA_eq_one (v : V E) (g : UnitaryConverseTheorem.GLAdeles E n) (h : ∀ w : Ov v, cA w.1 g = 1) : pV v (mAh g) = 1 := by
  rw [pV_mAh_eq_mG_map, map_localProj_eq_one v g h]; exact (UnitaryLift.emb.comp UnitaryLift.mH).map_one

theorem whittaker_leviTranslate (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (hU : UnitaryLift.Unr E) {S : Finset (Pl E)} (hS : ∀ w ∈ S, cP w ∈ S) (φ : UnitaryLift.Datum S n b0) {κ' : ℝ}
    {w : UnitaryLift.AdelicOddUnitary E n → ℂ} (hw : SemilocalFunctionConditions ψ S κ' w) (g₀ : GG n (AdeleRingProduct E)) : SemilocalWhittakerData (φ.P ψ) ψ.χ fun a => w (mAh a * g₀) := by
  refine ⟨ψ.ps, fun v W hW u hu a => ?_, hw.cont.comp (mAh_cont'.mul continuous_const), fun h hh a => ?_, fun u hu hu' a => ?_⟩
  · rw [ψ.loc_eq]; exact SymplecticTransfer.Fam.isWhittakerFunctionGL_of_mem_WM hW u hu a
  · have h1 := LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh
    refine hw.dep _ _ (fun x => ?_) fun x hx => ?_
    · rw [map_mul, map_mul, map_mul, map_mul, pC_mAh_finite_eq_one, mul_one]
    · have : ∀ u : Ov (UnitaryLift.orb x), cA u.1 ((1, h) : UnitaryConverseTheorem.GLAdeles E n) = 1 := fun u => by
        have hm : u.1 ∈ S := by
          have e : u.1 = x ∨ u.1 = cP x := by simpa [UnitaryLift.orb] using u.2
          rcases e with e | e <;> rw [e]
          · exact hx
          · exact hS _ hx
        exact h1 _ hm
      rw [map_mul, map_mul, map_mul, map_mul, pV_mAh_eq_one_of_cA_eq_one _ _ this, mul_one]
  · have h1 := LocalHarmonicAnalysis.NumberFieldFlath.mem_supportedAtSubgroup.1 hu
    have hN : mAh u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := leviEmbedding_mem_unipotent hu'
    have hV : ∀ v : RealSubfieldPlacesOutside S, pV v.1 (mAh u) = 1 := fun v => pV_mAh_eq_one_of_cA_eq_one _ _ fun t => h1 _ (v.2 _ t.2)
    have := hw.eqv _ hN hV (mAh a * g₀)
    rw [map_mul, mul_assoc, this]
    show ψ.χ (UnitaryLift.whittakerArgument (mG (jG u))) * _ = _
    rw [unipotentArg_leviEmbedding]
end KernelWhittakerFamily
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
namespace KD
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open UnitaryLift (GG EvenUnitaryGroup OddUnitaryBorelRadical RealSubfieldPlacesOutside UnramifiedTraceCharacter LocalSectionFamilies₂ PrincipalCongruenceOddUnitary pV archimedeanProjection rationalPointsToAdelic₂ sectionWhittakerIntegral sectionExtendByZero mG anisotropicDiagonalElement Sigma0 BorelRadicalQuotientMeasure LT InT LocalPack V Ov cP prA prf tensorOverPlaces)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} {φ : UnitaryLift.Datum σ0.S n b0}

theorem cosetReps_image_of_unipotent_coset_reps {Rp : Set (RationalUnitaryGroup E n)} (h : IsRepsN Rp) : IsUnipotentCosetTransversal (eQ '' Rp) := by
  intro γ
  obtain ⟨r, ⟨hr, ν, hν, e⟩, hu⟩ := h (eQ.symm γ)
  refine ⟨eQ r, ⟨⟨r, hr, rfl⟩, eQ ν, eQ_mem_NG_iff_unitriangular.2 hν, ?_⟩, ?_⟩
  · rw [← map_mul, ← e, MulEquiv.apply_symm_apply]
  · rintro _ ⟨⟨r', hr', rfl⟩, ν', hν', e'⟩
    have hν'' : SymplecticTransfer.UniT (eQ.symm ν').1 := eQ_mem_NG_iff_unitriangular.1 (by rwa [MulEquiv.apply_symm_apply])
    have := hu r' ⟨hr', eQ.symm ν', hν'', by rw [e', map_mul, MulEquiv.symm_apply_apply]⟩
    rw [this]
theorem tsum_eQ (Rp : Set (RationalUnitaryGroup E n)) (F : GG n E → ℂ) :
    ∑' y : (eQ '' Rp : Set (GG n E)), F y.1 = ∑' γ : Rp, F (eQ γ) :=
  (Equiv.tsum_eq (Equiv.Set.image eQ Rp eQ.injective) fun y => F y.1).symm
theorem stPk' (hI : UnitaryLift.IwasawaPropertiesAll) (hL : LocalSectionProperties) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ)
    (κ κ' b0 ς s0 : ℝ) (j : ℕ) (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n)
    (φ : UnitaryLift.Datum σ0.S n b0) (pk : LocalPack m σ0 φ) (g : ℂ → ℂ) (k : Pl E → ℤ) (hp : ∀ ξ ∈ pk.𝔛, Pure (φ.P ψ) ξ)
    (hn : 1 ≤ n) (hU : UnitaryLift.Unr E) (hb : 0 ≤ b0) (hς : b0 + 2 ≤ ς) (hκ' : 0 ≤ κ') (hs0 : |s0| ≤ 1 / 2)
    (hAB : SectionSeriesIdentity pk ℒ g k κ' ς) (hOrd : ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, Ord d g k s0 j) :
    LocFam (φ.P ψ) ∧ CjS σ0.S ∧ ∃ 𝒢 : SemilocalUnitaryGroup σ0.S n,
      Nonempty (KernelIdentityFamily (φ.P ψ) 𝒢 b0 (b0 + n ^ 2) ς κ'
        (CellEstimates.ExpPolynomialsAndLatticeHeights.inverseMellinIntegral ς fun s => h0 s0 j s * (∏ v ∈ pk.T, pk.p v s) * ∏' v, pk.ℓA v s)) := by
  classical
  have hS := conjPlace_mem_placeSet σ0
  obtain ⟨wA, wB, γB, hwA, hwB, hne, hγc, hγb, hAB⟩ := hAB
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, wA g₀ ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨Rp, hRp⟩ := SmallLevelKernelLemmas.exists_unipotent_coset_reps (E := E) (n := n)
  obtain ⟨Rep, hRep⟩ := SmallLevelKernelLemmas.exists_Reps (E := E) (n := n)
  refine ⟨KernelWhittakerFamily.locFam hO hU ψ φ, conjStable_of_conjPlace_mem hS, grU σ0.S hS n, ⟨{
    χ := ψ.χ, w := wA, g₀ := g₀, w_ne := hg₀, mA := mAh, continuousLeviMap := SmallLevelKernelLemmas.mAh_cont, leviMapRational := SmallLevelKernelLemmas.mAh_rat hS,
    leviMapNormLe := SmallLevelKernelLemmas.mAh_inf hS g₀, compact_semilocal_bound := SmallLevelKernelLemmas.mAh_S hS g₀, whittakerDataTranslate := KernelWhittakerFamily.whittaker_leviTranslate hO hU hS φ hwA g₀, Rep := Rep, hRep := hRep,
    𝔛 := productOutside '' pk.𝔛, span := pk.span, dat := ?_ }⟩⟩
  rintro _ ⟨ξ, hξ, rfl⟩
  obtain ⟨d, hd⟩ := hOrd ξ hξ
  obtain ⟨R, hR⟩ := d.supp
  obtain ⟨lev, hl2, hl0, hlev⟩ := KernelLocalCharacters.exLev hI hO hU d R
  obtain ⟨ω, hω⟩ := KernelWhittakerFamily.whittakerProduct_scalar_mul_eq (hp ξ hξ) d
  refine ⟨{
      χ := ψ.χ, ps := ψ.ps, triv := SmallLevelKernelLemmas.semilocalChar_trivial_on_integers ψ σ0.S, cond := KernelLocalCharacters.exists_conductor_mul_mem_sIntegers ψ σ0.S, wA := wA, wB := wB,
      hA := KernelLocalCharacters.whittakerClass_of_semilocalFunctionConditions hS hwA, hB := KernelLocalCharacters.whittakerClass_of_semilocalFunctionConditions hS hwB, lev := lev, lev_ne := hl0,
      KA := gate lev (KAd d ς s0 j), KB := gate lev (KBd d γB ς s0 j),
      fA := fin1_levelCutoff (fin1A hI hL hO hU hn d j hb hς hs0 lev fun N h1 h2 => ⟨(hlev N h1 h2).1, dvd_trans hl2 h1⟩),
      fB := fin1_levelCutoff (fin1B hI hL hO hU hn d j hb hς hs0 lev hγc hγb fun N h1 h2 => ⟨(hlev N h1 h2).2.1, dvd_trans hl2 h1⟩),
      kernel_unipotent_mul := fun N ν hν γ u => by
        by_cases h : lev ∣ N ∧ N ≠ 0
        · rw [levelCutoff_of_dvd h.1 h.2]
          exact kernel_unipotent_mul hI hL hO hU hn d j N hb hς ⟨(hlev N h.1 h.2).1, dvd_trans hl2 h.1, h.2⟩ ν hν γ u
        · rw [levelCutoff_eq_zero h]; simp,
      k := fun x => localPackMellinKernel pk ς s0 j (LocalConstantProduct d * x), W := fun a => productOutside ξ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ a).2,
      V := LevelVolumeFactor σ0.S n, hV := fun N _ hN => KernelLocalCharacters.hVN σ0.S n N hN,
      cell := fun N h1 h2 a u hu => by
        rw [levelCutoff_of_dvd h1 h2]
        exact kernel_eq_ite_on_cell hI hL hO hU hn (hp ξ hξ) d j hb hς N h2 ⟨(hlev N h1 h2).1, dvd_trans hl2 h1⟩ a u hu,
      ω := ω, hω := hω,
      trans := fun N h1 h2 γ u hu h => by
        rw [levelCutoff_of_dvd h1 h2] at h
        exact transB hI hL hO hU hn d j hb hς γB R hR N
          ⟨(hlev N h1 h2).2.1, dvd_trans hl2 h1, (hlev N h1 h2).2.2⟩ γ u h,
      Rp := Rp, hRp := hRp, AB := ?_, Rep := Rep, hRep := hRep },
    LocalConstantProduct d, zero_lt_SDAt d, rfl, rfl, rfl, rfl, rfl, LocalIwasawaBounds.w1 (hp ξ hξ) d⟩
  intro N h1 h2 x u hu
  change GG n (AdeleRingProduct E) at x
  rw [levelCutoff_of_dvd h1 h2, levelCutoff_of_dvd h1 h2]
  have := hAB ξ d s0 j hs0 hd N (dvd_trans hl2 h1) (hlev N h1 h2).1 (hlev N h1 h2).2.1 (eQ '' Rp) (cosetReps_image_of_unipotent_coset_reps hRp) x u hu
  exact (tsum_eQ Rp (fun y => wA (rationalPointsToAdelic₂ y * x) * KX ψ d.fA 1 ς _ N y u)).symm.trans
    (this.trans (tsum_eQ Rp (fun y => wB (rationalPointsToAdelic₂ y * x) * KX ψ d.fB (-1) ς _ N y u)))

theorem localImpliesAveragingData_of_local_inputs (hI : UnitaryLift.IwasawaPropertiesAll) (hO : UnitaryLift.UnramifiedAdditiveDatumAll) : LocalImpliesAveragingData := fun hL E _ _ _ n κ κ' b0 ς s0 j ψ m σ0 ℒ φ pk g k =>
  stPk' hI hL hO E n κ κ' b0 ς s0 j ψ m σ0 ℒ φ pk g k pk.pure
end KD
end UnitaryConverseTheorem
end
end
