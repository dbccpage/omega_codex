import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
import Gln.Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.IrreducibilityStatements
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.Main
import Gln.Functoriality.Statements.Adeles.ParabolicSubgroups.PlaceRestriction
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.StableMain
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.Irreducible
import Gln.Functoriality.Statements.AutomorphicForms.InducedModules.SmoothFiniteFunctions
import Gln.Functoriality.Statements.AutomorphicForms.FiniteVectors.TestFunctions
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.DeterminantTwistGrowth
import Gln.Functoriality.Statements.AutomorphicRepresentations.KFiniteVectors
section
open scoped Classical
open Filter Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SphericalLine₃
open SymplecticTransfer LocalHarmonicAnalysis
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
set_option synthInstance.maxHeartbeats 400000 in
theorem sph_line {w : Pl F} (ρ : Rp (GLv (Fin n) w)) (g : ρ.Good) (y y' : ρ.Y) (h0 : y ≠ 0)
    (h : ∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y = y) (h' : ∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y' = y') : ∃ a : ℂ, y' = a • y := by
  obtain ⟨𝒱, i, T, sj, e⟩ := LocalHarmonicAnalysis.Ja.exists_fn (n := n) (v := w) g.1 g.2
  have T0 : T ≠ 0 := fun z => i.2.1 ((Submodule.eq_bot_iff _).2 fun f hf => by
    obtain ⟨x, hx⟩ := sj ⟨f, hf⟩
    rw [z] at hx
    exact (congrArg Subtype.val hx).symm)
  have inj := e.inj g.2 T0
  have fx : ∀ y, (∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y = y) → ∀ u ∈ IntegralGLSubgroup w (Fin n), rt u (T y).1 = (T y).1 :=
    fun y h u hu => (congrArg Subtype.val (e u y trivial)).symm.trans (by rw [h u hu])
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sph_line' integralGLSubgroup_open LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset i (T y).2 (T y').2
    (fun z => h0 (inj ((Subtype.ext z).trans (map_zero T).symm))) (fx y h) (fx y' h')
  exact ⟨c, inj (by rw [map_smul]; exact Subtype.ext hc)⟩
theorem sph_gen {w : Pl F} (ρ : Rp (GLv (Fin n) w)) (g : ρ.Good) :
    ∃ y : ρ.Y, ∀ y', (∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y' = y') → ∃ a : ℂ, y' = a • y := by
  by_cases h : ρ.Sph
  · obtain ⟨y, h0, h⟩ := h
    exact ⟨y, fun y' h' => sph_line ρ g y y' h0 h h'⟩
  · exact ⟨0, fun y' h' => ⟨0, by
      by_contra c
      exact h ⟨y', by simpa using c, h'⟩⟩⟩
end loc
section abs
variable {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] (C : Subgroup G) [CompactSpace C] {ρ : Representation ℂ G Y} (R : G → X →ₗ[ℂ] X)
theorem avg_fam (hs : Smooth ρ) {m : ℕ} (y : Fin m → Y) : ∃ (l : ℕ) (t : Fin (l + 1) → C),
    ∀ i, ∀ k ∈ C, ρ k (∑ a, ρ (t a).1 (y i)) = ∑ a, ρ (t a).1 (y i) := by
  have hf : FSmooth (fun (g : G) (i : Fin m) => ρ g (y i)) := by
    have : {h : G | rt h (fun (g : G) (i : Fin m) => ρ g (y i)) = fun g i => ρ g (y i)} = ⋂ i, {h | ρ h (y i) = y i} := by
      ext h
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      refine ⟨fun e i => by simpa [rt] using congrFun (congrFun e 1) i, fun e => ?_⟩
      funext g i
      simp [rt, e i]
    unfold FSmooth
    rw [this]
    exact isOpen_iInter_of_finite fun i => hs (y i)
  obtain ⟨l, t, ht⟩ := SymplecticTransfer.LF.avg C hf
  refine ⟨l, t, fun i k hk => ?_⟩
  have := congrFun (congrFun (ht k hk) 1) i
  simpa [rt, Finset.sum_apply] using this
theorem fix_span (hs : Smooth ρ) {y0 : Y} (h0 : ∀ y', (∀ u ∈ C, ρ u y' = y') → ∃ a : ℂ, y' = a • y0)
    (𝒥 : Set (Y →ₗ[ℂ] X)) (hJ : ∀ j ∈ 𝒥, ∀ g y, j (ρ g y) = R g (j y)) {φ : X}
    (hφ : φ ∈ Submodule.span ℂ {x | ∃ j ∈ 𝒥, ∃ y, x = j y}) (hf : ∀ k ∈ C, R k φ = φ) :
    φ ∈ Submodule.span ℂ {x | ∃ j ∈ 𝒥, x = j y0} := by
  obtain ⟨m, c, x, e⟩ := Submodule.mem_span_set'.1 hφ
  choose j hj y hy using fun i => (x i).2
  obtain ⟨l, t, ht⟩ := avg_fam C hs y
  choose b hb using fun i => h0 _ (ht i)
  have e1 : ((l + 1 : ℕ) : ℂ) • φ = ∑ i, c i • b i • j i y0 := by
    calc ((l + 1 : ℕ) : ℂ) • φ = ∑ a : Fin (l + 1), R (t a).1 φ := by
          simp only [hf _ (t _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      _ = ∑ a : Fin (l + 1), ∑ i, c i • j i (ρ (t a).1 (y i)) := Finset.sum_congr rfl fun a _ => by
          rw [← e, map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hy i, hJ _ (hj i)]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => by rw [← Finset.smul_sum, ← map_sum, hb i, map_smul]
  rw [← Submodule.smul_mem_iff _ (s := ((l + 1 : ℕ) : ℂ)) (by exact_mod_cast l.succ_ne_zero), e1]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (Submodule.subset_span ⟨j i, hj i, rfl⟩))
theorem fix_gen (hs : Smooth ρ) {y0 : Y} (h0 : ∀ y', (∀ u ∈ C, ρ u y' = y') → ∃ a : ℂ, y' = a • y0)
    {s : Set X} {W : Submodule ℂ X} (hW : ∀ ψ ∈ s, ψ ∈ W ∧ (∀ k ∈ C, R k ψ = ψ) ∧
      ψ ∈ Submodule.span ℂ {x | ∃ j ∈ {j : Y →ₗ[ℂ] X | ∀ g y, j (ρ g y) = R g (j y)}, ∃ y, x = j y})
    {φ : X} (hφ : φ ∈ Submodule.span ℂ {x | ∃ g, ∃ ψ ∈ s, x = R g ψ}) (hf : ∀ k ∈ C, R k φ = φ) : φ ∈ W := by
  have A : ∀ ψ ∈ s, ∃ j : Y →ₗ[ℂ] X, (∀ g y, j (ρ g y) = R g (j y)) ∧ ψ = j y0 := fun ψ hψ => by
    have := fix_span C R hs h0 _ (fun j hj => hj) (hW ψ hψ).2.2 (hW ψ hψ).2.1
    clear hψ
    induction this using Submodule.span_induction with
    | mem x hx => exact hx
    | zero => exact ⟨0, by simp, rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨j, p, rfl⟩ := ha
      obtain ⟨j', p', rfl⟩ := hb
      exact ⟨j + j', fun g y => by simp [p, p'], rfl⟩
    | smul c a _ ha =>
      obtain ⟨j, p, rfl⟩ := ha
      exact ⟨c • j, fun g y => by simp [p], rfl⟩
  have := fix_span C R hs h0 {j | (∀ g y, j (ρ g y) = R g (j y)) ∧ j y0 ∈ W} (fun j hj => hj.1)
    (Submodule.span_mono (by
      rintro _ ⟨g, ψ, hψ, rfl⟩
      obtain ⟨j, p, e⟩ := A ψ hψ
      exact ⟨j, ⟨p, e ▸ (hW ψ hψ).1⟩, ρ g y0, by rw [p, ← e]⟩) hφ) hf
  exact (Submodule.span_le.2 (by rintro _ ⟨j, p, rfl⟩; exact p.2)) this
end abs
end InducedModule.SphericalLine₃
end
end
section
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SphericalLine₃
open SymplecticTransfer (rt rtL IntegralGLSubgroup)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule Fin' fin)
open RamanujanSelberg (GK Pl)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ eventually_localComponent_mem_integral₂)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
theorem rt_rt_eq_rt_mul (x y : GK K n) (f : Fa K n) : rt x (rt y f) = rt (x * y) f := by
  ext g; simp [rt, mul_assoc]
theorem mem_compactSubgroupAwayFrom_iff {k : GK K n} : k ∈ CompactSubgroupAwayFrom K n S ↔ k ∈ StandardMaximalCompactAdelic K n ∧ k.1 = 1 ∧ ∀ v ∈ S, finitePlaceProjection v k = 1 := by
  simp [CompactSubgroupAwayFrom, Subgroup.mem_iInf, Subgroup.mem_prod, and_assoc]
theorem mem_fixedAwayFrom_iff {V : Submodule ℂ (Fa K n)} {φ} : φ ∈ fixedAwayFrom V S ↔ φ ∈ V ∧ ∀ k ∈ CompactSubgroupAwayFrom K n S, rt k φ = φ := by
  simp only [fixedAwayFrom, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  rfl
theorem p_j (v : Pl K) (g) : finitePlaceProjection (n := n) v (finitePlaceEmbeddingGL v g) = g := cp_jF_snd v g
theorem p_j' {v w : Pl K} (h : w ≠ v) (g) : finitePlaceProjection (n := n) w (finitePlaceEmbeddingGL v g) = 1 := localComponent_finiteEmbedding_of_ne₂ h g
theorem finite_place_commute_of_proj_eq_one (v : Pl K) (g) {x : GK K n} (h : finitePlaceProjection v x = 1) : finitePlaceEmbeddingGL v g * x = x * finitePlaceEmbeddingGL v g := ((placeStructure_holds K).2 v).commuteOfEqOne₂ n g x h
theorem dec (v : Pl K) (x : GK K n) (h : x.1 = 1) :
    ∃ x', x = finitePlaceEmbeddingGL v (finitePlaceProjection v x) * x' ∧ x'.1 = 1 ∧ finitePlaceProjection v x' = 1 ∧ ∀ w, w ≠ v → finitePlaceProjection w x' = finitePlaceProjection w x :=
  ⟨(finitePlaceEmbeddingGL v (finitePlaceProjection v x))⁻¹ * x, by simp, by simp [h, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst], by simp [p_j], fun w e => by simp [p_j' e]⟩
theorem gen (P : GK K n → Prop) (hm : ∀ a b, P a → P b → P (a * b)) (hj : ∀ v ∈ S, ∀ g, P (finitePlaceEmbeddingGL v g))
    (hk : ∀ k ∈ CompactSubgroupAwayFrom K n S, P k) (x : GK K n) (h1 : x.1 = 1) (h2 : ∀ v ∉ S, finitePlaceProjection v x ∈ IntegralGLSubgroup v (Fin n)) : P x := by
  have key : ∀ T : Finset (Pl K), ∀ x : GK K n, x.1 = 1 → (∀ v ∉ S, finitePlaceProjection v x ∈ IntegralGLSubgroup v (Fin n)) →
      (∀ v ∈ S, v ∉ T → finitePlaceProjection v x = 1) → P x := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine fun x a b c => hk x (mem_compactSubgroupAwayFrom_iff.2 ⟨mem_KA'.2 ⟨a ▸ one_mem _, mem_Kf.2 fun v => ?_⟩, a, fun v hv => c v hv (by simp)⟩)
      by_cases hv : v ∈ S
      · exact (show cp v x.2 = 1 from c v hv (by simp)) ▸ one_mem _
      · exact b v hv
    | insert v T hv ih =>
      intro x a b c
      by_cases hS : v ∈ S
      · obtain ⟨x', e, a', b', c'⟩ := dec v x a
        rw [e]
        refine hm _ _ (hj v hS _) (ih x' a' (fun w hw => ?_) fun w hw hT => ?_)
        · rw [c' w fun e => hw (e ▸ hS)]; exact b w hw
        · by_cases e : w = v
          · exact e ▸ b'
          · rw [c' w e]; exact c w hw (by simp [e, hT])
      · exact ih x a b fun w hw hT => c w hw (by simp [hT, show w ≠ v from fun e => hS (e ▸ hw)])
  exact key S x h1 h2 fun v a b => absurd a b
theorem rt_mem_of_stb_of_fst_eq_one {V : Submodule ℂ (Fa K n)} (h : IsAdelicLieCompactSubmodule V) {x : GK K n} (h1 : x.1 = 1) {φ} (hφ : φ ∈ V) : rt x φ ∈ V := by
  rw [show x = (1, x.2) from Prod.ext h1 rfl]; exact (h φ hφ).2.2 _
theorem commute_of_fst_eq_one_of_snd_eq_one {x y : GK K n} (h : x.1 = 1) (h' : y.2 = 1) : y * x = x * y := Prod.ext (by simp [h]) (by simp [h'])
theorem rt_mem_fixedAwayFrom_of_commute {V : Submodule ℂ (Fa K n)} {x : GK K n} (hc : ∀ k ∈ CompactSubgroupAwayFrom K n S, x * k = k * x) {φ} (hφ : φ ∈ fixedAwayFrom V S)
    (h : rt x φ ∈ V) : rt x φ ∈ fixedAwayFrom V S :=
  mem_fixedAwayFrom_iff.2 ⟨h, fun k hk => by rw [rt_rt_eq_rt_mul, ← hc k hk, ← rt_rt_eq_rt_mul, (mem_fixedAwayFrom_iff.1 hφ).2 k hk]⟩
theorem fix_lie {𝕜 : Type} [RCLike 𝕜] {V : Submodule ℂ (Fa K n)} (j : GL (Fin n) 𝕜 →* GK K n) (hj : ∀ a, (j a).2 = 1) (X) {φ}
    (hφ : φ ∈ fixedAwayFrom V S) (h : lieDerivativeAlong j X φ ∈ V) : lieDerivativeAlong j X φ ∈ fixedAwayFrom V S :=
  mem_fixedAwayFrom_iff.2 ⟨h, fun k hk => by
    rw [← TypeSpaceFiniteDim.lieDeriv_translate_of_commute j X fun a => commute_of_fst_eq_one_of_snd_eq_one (mem_compactSubgroupAwayFrom_iff.1 hk).2.1 (hj a), (mem_fixedAwayFrom_iff.1 hφ).2 k hk]⟩
theorem ops_keep {V : Submodule ℂ (Fa K n)} (h : IsAdelicLieCompactSubmodule V) : ∀ a ∈ operatorsAtInfinityAndS V S, ∀ x ∈ fixedAwayFrom V S, a x ∈ fixedAwayFrom V S := by
  rintro a (⟨v, hv, g, e⟩ | ⟨k, hk, e⟩ | ⟨w, X, e⟩ | ⟨w, X, e⟩) x hx
  · rw [e]; exact rt_mem_fixedAwayFrom_of_commute (fun k hk => finite_place_commute_of_proj_eq_one v g ((mem_compactSubgroupAwayFrom_iff.1 hk).2.2 v hv)) hx (rt_mem_of_stb_of_fst_eq_one h rfl hx.1)
  · rw [e]; exact rt_mem_fixedAwayFrom_of_commute (fun k hk => commute_of_fst_eq_one_of_snd_eq_one (mem_compactSubgroupAwayFrom_iff.1 hk).2.1 rfl) hx ((h x hx.1).2.1 k hk)
  · rw [e x hx.1]; exact fix_lie _ (fun _ => rfl) X hx ((h x hx.1).1.1 w X)
  · rw [e x hx.1]; exact fix_lie _ (fun _ => rfl) X hx (((h x hx.1).1.2 w).1 X)
def IntegralTranslatesOutside (U : Submodule ℂ (Fa K n)) (S T : Finset (Pl K)) : Submodule ℂ (Fa K n) := Submodule.span ℂ
  {φ | ∃ x : GK K n, x.1 = 1 ∧ (∀ v ∉ S, v ∉ T → finitePlaceProjection v x ∈ IntegralGLSubgroup v (Fin n)) ∧ ∃ u ∈ U, φ = rt x u}
theorem monotone_UT (U : Submodule ℂ (Fa K n)) : Monotone (IntegralTranslatesOutside U S) := fun T T' l => Submodule.span_mono (by
  rintro _ ⟨x, a, b, c⟩; exact ⟨x, a, fun v p q => b v p fun r => q (l r), c⟩)
theorem desc (hn : 0 < n) (π : Cusp K (Fin n)) {U : Submodule ℂ (Fa K n)} (hU : U ≤ fixedAwayFrom (fin π) S)
    (hj : ∀ v ∈ S, ∀ g, ∀ u ∈ U, rt (finitePlaceEmbeddingGL v g) u ∈ U) {φ} (hφ : φ ∈ fixedAwayFrom (fin π) S) (T : Finset (Pl K)) :
    φ ∈ IntegralTranslatesOutside U S T → φ ∈ U := by
  obtain ⟨e, st, -⟩ := AutomorphicRepComparison.u1 K n hn π
  have jk : ∀ v ∉ S, ∀ k ∈ IntegralGLSubgroup v (Fin n), finitePlaceEmbeddingGL v k ∈ CompactSubgroupAwayFrom K n S := fun v hv k hk =>
    mem_compactSubgroupAwayFrom_iff.2 ⟨((placeStructure_holds K).2 v).kJ n k hk, rfl, fun w hw => p_j' (fun e : w = v => hv (e ▸ hw)) k⟩
  induction T using Finset.induction_on with
  | empty =>
    refine fun h => (Submodule.span_le.2 ?_ : _ ≤ U) h
    rintro _ ⟨x, a, b, u, hu, rfl⟩
    exact gen (fun x => ∀ u ∈ U, rt x u ∈ U) (fun a b p q u hu => rt_rt_eq_rt_mul a b u ▸ p _ (q u hu)) hj
      (fun k hk u hu => ((mem_fixedAwayFrom_iff.1 (hU hu)).2 k hk).symm ▸ hu) x a (fun v hv => b v hv (by simp)) u hu
  | insert v T hv ih =>
    refine fun h => ih ?_
    by_cases hS : v ∈ S
    · refine Submodule.span_mono ?_ h
      rintro _ ⟨x, a, b, c⟩
      exact ⟨x, a, fun w p q => b w p (by simp [q, show w ≠ v from fun e => p (e ▸ hS)]), c⟩
    obtain ⟨ρ, hg, -, hs⟩ := (LocalHarmonicAnalysis.flathAll K n π).fin v
    obtain ⟨y0, h0⟩ := sph_gen ρ hg
    refine fix_gen (IntegralGLSubgroup v (Fin n)) (fun g => rtL (finitePlaceEmbeddingGL v g)) hg.1 h0
      (s := {φ | ∃ x : GK K n, x.1 = 1 ∧ finitePlaceProjection v x = 1 ∧ (∀ v ∉ S, v ∉ T → finitePlaceProjection v x ∈ IntegralGLSubgroup v (Fin n)) ∧ ∃ u ∈ U, φ = rt x u})
      ?_ (Submodule.span_mono ?_ h) fun k hk => (mem_fixedAwayFrom_iff.1 hφ).2 _ (jk v hS k hk)
    · rintro _ ⟨x, a, b, c, u, hu, rfl⟩
      refine ⟨Submodule.subset_span ⟨x, a, c, u, hu, rfl⟩, fun k hk => ?_, ?_⟩
      · show rt (finitePlaceEmbeddingGL v k) (rt x u) = _
        rw [rt_rt_eq_rt_mul, finite_place_commute_of_proj_eq_one v k b, ← rt_rt_eq_rt_mul, (mem_fixedAwayFrom_iff.1 (hU hu)).2 _ (jk v hS k hk)]
      · have : rt x u ∈ π.fin := e ▸ rt_mem_of_stb_of_fst_eq_one st a (hU hu).1
        refine Submodule.span_mono ?_ (hs this)
        rintro _ ⟨j, -, p, y, rfl⟩
        exact ⟨j, p, y, rfl⟩
    · rintro _ ⟨x, a, b, u, hu, rfl⟩
      obtain ⟨x', e, a', b', c'⟩ := dec v x a
      refine ⟨finitePlaceProjection v x, rt x' u, ⟨x', a', b', fun w p q => ?_, u, hu, rfl⟩, ?_⟩
      · by_cases e : w = v
        · subst e; rw [b']; exact one_mem _
        · rw [c' w e]; exact b w p (by simp [e, q])
      · show _ = rt _ (rt x' u)
        rw [rt_rt_eq_rt_mul, ← e]
end InducedModule.SphericalLine₃
end
end
section
open NumberField Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.SphericalLine₃
open SymplecticTransfer (rt rtL IntegralGLSubgroup)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule Fin' fin)
open RamanujanSelberg (GK Pl)
open AutomorphicRepresentationsGL.Loc (Kf mem_Kf cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ eventually_localComponent_mem_integral₂)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL mem_KA')
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
theorem lin {𝕜 : Type} [RCLike 𝕜] {j : GL (Fin n) 𝕜 →* GK K n} {V : Submodule ℂ (Fa K n)}
    (h : ∀ φ ∈ V, ∀ X, Fin' (lieDerivativeAlong j X φ) ∧ ∀ g, HasDerivAt (fun t : ℝ => φ (g * j (matrixExpGL X t))) (lieDerivativeAlong j X φ g) 0) (X) :
    ∃ D : Fa K n →ₗ[ℂ] Fa K n, ∀ φ ∈ V, D φ = lieDerivativeAlong j X φ := TypeSpaceFiniteDim.exists_linearMap_eq_lieDeriv j X V fun φ hφ => (h φ hφ X).2
theorem exists_linearMap_eq_lieD_real_complex (hn : 0 < n) (π : Cusp K (Fin n)) :
    (∀ w X, ∃ D : Fa K n →ₗ[ℂ] Fa K n, ∀ φ ∈ fin π, D φ = lieDerivativeAlong (jR w) X φ) ∧
    ∀ w X, ∃ D : Fa K n →ₗ[ℂ] Fa K n, ∀ φ ∈ fin π, D φ = lieDerivativeAlong (jC w) X φ := by
  have f : ∀ φ ∈ fin π, Fin' φ := fun φ hφ =>
    ((AutomorphicRepComparison.u5 AutomorphicRepComparison.u1 AutomorphicRepComparison.u2 AutomorphicRepComparison.u4 AutomorphicRepComparison.twP K n hn π).1.2 φ hφ).1.toFin'
  have g := fun φ hφ => ((finC K n).2.2.1 φ (f φ hφ)).2.2.2.2.2
  exact ⟨fun w => lin fun φ hφ => (g φ hφ).1 w, fun w => lin fun φ hφ => ((g φ hφ).2 w).1⟩
theorem simple (hn : 0 < n) (π : Cusp K (Fin n)) (U : Submodule ℂ (Fa K n)) (hU : U ≤ fixedAwayFrom (fin π) S)
    (ho : ∀ a ∈ operatorsAtInfinityAndS (fin π) S, ∀ x ∈ U, a x ∈ U) : U = ⊥ ∨ U = fixedAwayFrom (fin π) S := by
  obtain ⟨e, st, -⟩ := AutomorphicRepComparison.u1 K n hn π
  refine or_iff_not_imp_left.2 fun h0 => le_antisymm hU fun φ hφ => ?_
  let Q : Submodule ℂ (Fa K n) := Submodule.span ℂ {φ | ∃ x : GK K n, x.1 = 1 ∧ ∃ u ∈ U, φ = rt x u}
  have le : Q ≤ fin π := Submodule.span_le.2 (by rintro _ ⟨x, a, u, hu, rfl⟩; exact rt_mem_of_stb_of_fst_eq_one st a (hU hu).1)
  have ul : U ≤ Q := fun u hu => Submodule.subset_span ⟨1, rfl, u, hu, by ext; simp [rt]⟩
  have ind : ∀ D : Fa K n →ₗ[ℂ] Fa K n, (∀ x : GK K n, x.1 = 1 → ∀ u ∈ U, D (rt x u) ∈ Q) → ∀ φ ∈ Q, D φ ∈ Q :=
    fun D h => (Submodule.span_le (p := Q.comap D)).2 (by rintro _ ⟨x, a, u, hu, rfl⟩; exact h x a u hu)
  have lie : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* GK K n) X (D : Fa K n →ₗ[ℂ] Fa K n), (∀ a, (j a).2 = 1) →
      (∀ φ ∈ fin π, D φ = lieDerivativeAlong j X φ) → D ∈ operatorsAtInfinityAndS (fin π) S → ∀ φ ∈ Q, lieDerivativeAlong j X φ ∈ Q := fun j X D hj hD o φ hφ => by
    rw [← hD φ (le hφ)]
    refine ind D (fun x a u hu => ?_) φ hφ
    rw [hD _ (rt_mem_of_stb_of_fst_eq_one st a (hU hu).1), TypeSpaceFiniteDim.lieDeriv_translate_of_commute j X fun b => commute_of_fst_eq_one_of_snd_eq_one a (hj b), ← hD u (hU hu).1]
    exact Submodule.subset_span ⟨x, a, _, ho D o u hu, rfl⟩
  have hQ : φ ∈ Q := AutomorphicRepComparison.FiniteVectorDecomposition.core π Q (fun φ h => e ▸ le h) (fun z => h0 (eq_bot_iff.2 (z ▸ ul)))
    (fun φ h w X => let ⟨D, hD⟩ := (exists_linearMap_eq_lieD_real_complex hn π).1 w X
      lie _ X D (fun _ => rfl) hD (.inr (.inr (.inl ⟨w, X, hD⟩))) φ h)
    (fun φ h w X => let ⟨D, hD⟩ := (exists_linearMap_eq_lieD_real_complex hn π).2 w X
      lie _ X D (fun _ => rfl) hD (.inr (.inr (.inr ⟨w, X, hD⟩))) φ h)
    (fun φ h k hk => ind (rtL ((k, 1) : GK K n)) (fun x a u hu => Submodule.subset_span
      ⟨x, a, _, ho (rtL ((k, 1) : GK K n)) (.inr (.inl ⟨k, hk, fun _ => rfl⟩)) u hu, by
        show rt _ (rt x u) = rt x (rt _ u)
        rw [rt_rt_eq_rt_mul, rt_rt_eq_rt_mul, commute_of_fst_eq_one_of_snd_eq_one a rfl]⟩) φ h)
    (fun φ h g => ind (rtL ((1, g) : GK K n)) (fun x a u hu => Submodule.subset_span
      ⟨(1, g) * x, by simp [a], u, hu, rt_rt_eq_rt_mul _ _ _⟩) φ h) (e ▸ hφ.1)
  have : Q ≤ ⨆ T, IntegralTranslatesOutside U S T := Submodule.span_le.2 (by
    rintro _ ⟨x, a, u, hu, rfl⟩
    have f := Filter.eventually_cofinite.1 (eventually_localComponent_mem_integral₂ x.2)
    exact Submodule.mem_iSup_of_mem f.toFinset (Submodule.subset_span
      ⟨x, a, fun v _ q => not_not.1 fun c => q (f.mem_toFinset.2 c), u, hu, rfl⟩))
  obtain ⟨T, hT⟩ := (Submodule.mem_iSup_of_directed _ (monotone_UT U).directed_le).1 (this hQ)
  exact desc hn π hU (fun v hv g => ho (rtL (finitePlaceEmbeddingGL v g)) (.inl ⟨v, hv, g, fun _ => rfl⟩)) hφ T hT
theorem fin_exp {φ : Fa K n} (h : IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (GK K n)) φ) : ∃ (s : Finset (Fa K n)) (t : s → StandardMaximalCompactAdelic K n)
    (c : s → StandardMaximalCompactAdelic K n → ℂ), ∀ k : StandardMaximalCompactAdelic K n, rt k.1 φ = ∑ i, c i k • rt (t i).1 φ := by
  obtain ⟨s, hs, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 ((Submodule.fg_iff_finiteDimensional _).2 h)
  choose t ht et using fun i : s => hs i.2
  have : ∀ k : StandardMaximalCompactAdelic K n, ∃ c : s → ℂ, ∑ i, c i • i.1 = rt k.1 φ := fun k =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (by
      rw [Subtype.range_coe_subtype]
      exact e.le (Submodule.subset_span ⟨k.1, k.2, rfl⟩))
  choose c hc using this
  exact ⟨s, fun i => ⟨t i, ht i⟩, fun i k => c k i, fun k => by
    rw [← hc k]; exact Finset.sum_congr rfl fun i _ => congrArg _ (et i).symm⟩
theorem schur (hn : 0 < n) (π : Cusp K (Fin n)) (h0 : fixedAwayFrom (fin π) S ≠ ⊥) (T : Fa K n →ₗ[ℂ] Fa K n)
    (hT : ∀ x ∈ fixedAwayFrom (fin π) S, T x ∈ fixedAwayFrom (fin π) S ∧ ∀ a ∈ operatorsAtInfinityAndS (fin π) S, T (a x) = a (T x)) :
    ∃ c : ℂ, ∀ x ∈ fixedAwayFrom (fin π) S, T x = c • x := by
  obtain ⟨e, st, -⟩ := AutomorphicRepComparison.u1 K n hn π
  have mf : ∀ φ ∈ fixedAwayFrom (fin π) S, φ ∈ π.fin := fun φ h => e ▸ h.1
  have cm : ∀ k ∈ StandardMaximalCompactAdelic K n, ∀ ψ ∈ fixedAwayFrom (fin π) S, rt k ψ ∈ fixedAwayFrom (fin π) S ∧ T (rt k ψ) = rt k (T ψ) := fun k hk => by
    let P := fun k : GK K n => ∀ ψ ∈ fixedAwayFrom (fin π) S, rt k ψ ∈ fixedAwayFrom (fin π) S ∧ T (rt k ψ) = rt k (T ψ)
    have hm : ∀ a b, P a → P b → P (a * b) := fun a b p q ψ h => by
      rw [← rt_rt_eq_rt_mul, ← rt_rt_eq_rt_mul, ← (q ψ h).2]; exact p _ (q ψ h).1
    have op : ∀ x, rtL x ∈ operatorsAtInfinityAndS (fin π) S → P x := fun x o ψ h => ⟨ops_keep st _ o ψ h, (hT ψ h).2 _ o⟩
    rw [show k = (k.1, 1) * (1, k.2) by simp]
    exact hm _ _ (op _ (.inr (.inl ⟨k.1, (mem_KA'.1 hk).1, fun _ => rfl⟩)))
      (gen P hm (fun v hv g => op _ (.inl ⟨v, hv, g, fun _ => rfl⟩)) (fun k hk ψ h => by
        rw [(mem_fixedAwayFrom_iff.1 h).2 k hk, (mem_fixedAwayFrom_iff.1 (hT ψ h).1).2 k hk]; exact ⟨h, rfl⟩) _ rfl
        fun v _ => mem_Kf.1 (mem_KA'.1 hk).2 v)
  obtain ⟨φ, hφ, φ0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨s, t, c, hc⟩ := fin_exp (mf φ hφ).2
  let F : Submodule ℂ (Fa K n) := fixedAwayFrom (fin π) S ⊓ ⨅ k : StandardMaximalCompactAdelic K n, LinearMap.eqLocus (rtL k.1) (∑ i, c i k • rtL (t i).1)
  have hF : ∀ ψ, ψ ∈ F ↔ ψ ∈ fixedAwayFrom (fin π) S ∧ ∀ k : StandardMaximalCompactAdelic K n, rt k.1 ψ = ∑ i, c i k • rt (t i).1 ψ := fun ψ => by
    simp only [F, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_eqLocus, LinearMap.sum_apply,
      LinearMap.smul_apply, SymplecticTransfer.rightTranslateLinear_apply]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
  obtain ⟨W, fW, hW⟩ := UnitaryWhittaker.CuspidalAdmissibility.cuspidal_representation_admissible π (Submodule.span ℂ (Set.range c))
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le (S₂ := W) fun ψ h => hW ψ
    ⟨(mf ψ ((hF ψ).1 h).1).1, fun a => by
      have : (fun κ : StandardMaximalCompactAdelic K n => ψ (a * κ.1)) = ∑ i, ψ (a * (t i).1) • c i := funext fun κ => by
        simpa [rt, Finset.sum_apply, mul_comm] using congrFun (((hF ψ).1 h).2 κ) a
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have TF : ∀ ψ ∈ F, T ψ ∈ F := fun ψ h => by
    obtain ⟨a, b⟩ := (hF ψ).1 h
    refine (hF _).2 ⟨(hT ψ a).1, fun k => ?_⟩
    rw [← (cm _ k.2 ψ a).2, b k, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, (cm _ (t i).2 ψ a).2]
  have : Nontrivial F := ⟨⟨φ, (hF φ).2 ⟨hφ, hc⟩⟩, 0, fun z => φ0 (congrArg Subtype.val z)⟩
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (T.restrict TF)
  obtain ⟨y, y1, y0⟩ := hz.exists_hasEigenvector
  have y2 : T y.1 = z • y.1 := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 y1)
  have := (simple hn π (fixedAwayFrom (fin π) S ⊓ Module.End.eigenspace T z) inf_le_left fun a ha x hx =>
    ⟨ops_keep st a ha x hx.1, Module.End.mem_eigenspace_iff.2 (by
      rw [(hT x hx.1).2 a ha, Module.End.mem_eigenspace_iff.1 hx.2, map_smul])⟩).resolve_left fun q =>
    y0 (Subtype.ext ((Submodule.eq_bot_iff _).1 q y.1 ⟨((hF _).1 y.2).1, Module.End.mem_eigenspace_iff.2 y2⟩))
  exact ⟨z, fun x hx => Module.End.mem_eigenspace_iff.1 (this.ge hx).2⟩
end InducedModule.SphericalLine₃
theorem InducedModule.sphericalOutsideVectors_holds : InducedModule.SphericalOutsideVectors := fun K _ _ n hn π S _ h0 =>
  ⟨h0, InducedModule.SphericalLine₃.ops_keep (AutomorphicRepComparison.u1 K n hn π).2.1, InducedModule.SphericalLine₃.simple hn π, InducedModule.SphericalLine₃.schur hn π h0⟩
end
end
