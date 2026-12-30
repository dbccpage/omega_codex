import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.EigenformOfLevel
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.CuspidalClass
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.SatakeRelations
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.CuspFormComparison

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0 cv IsBoundedCuspidalOfLevel)
open GeneralLinearForms.NoTransfers (Splits Eta)
open GeneralLinearForms.GodementJacquet (ip)
open RamanujanBound.Statement (HasSatake)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

open GeneralLinearForms.Proofs₂.ConvolutionEigenfunction GeneralLinearForms.Proofs₂.MaassNonvanishing

theorem near_zero_of_arch_eq_one {M ε} {κ : G k m} (h : Near Set.univ ε M κ) (e : glInfiniteComponent κ = 1) : Near Set.univ 0 M κ := ⟨by simp [e], h.2⟩

theorem inClass_of {φ : G k m → ℂ} {α : Pl k → Fin m → ℂ} (h : IsCuspForm φ) (l : ∃ U ∈ 𝓝 (1 : G k m), ∀ κ ∈ U, glInfiniteComponent κ = 1 → ∀ g, φ (g * κ) = φ g)
    (s : ∀ᶠ v in cofinite, Sat v φ (Finset.univ.val.map (α v))) : Arcs.InClass α φ := by
  obtain ⟨U, hU, l⟩ := l
  obtain ⟨N, hN, e⟩ := (s_cls k).near m U hU
  exact ⟨⟨(eventually_cofinite.1 s).toFinset, isCusp h.cont h.bdd ((adelicAnalysis_cusp_holds k m φ).1 h), fun v hv => Main.SatakeParameterComparison.hasSatake (by simpa using hv)⟩,
    N, hN, fun κ hκ => l κ (e κ hκ).1 (e κ hκ).2⟩

theorem lev_nhd {φ : G k m → ℂ} {M} (l : Lev Set.univ M φ) : ∃ U ∈ 𝓝 (1 : G k m), ∀ κ ∈ U, glInfiniteComponent κ = 1 → ∀ g, φ (g * κ) = φ g :=
  ⟨_, (adelicAnalysis_aux_three_holds k m).opn 1 M one_pos, fun κ hκ e g => l κ g (near_zero_of_arch_eq_one hκ e)⟩

theorem jFin_comm {v : Pl k} (y : GL (Fin m) (v.adicCompletion k)) {x : G k m} (hx : gv v x = 1) : Commute x (finitePlaceEmbedding v y) := by
  have C := adelicAnalysis_aux_three_holds k m
  refine C.ext _ _ (by simp [(C.jF v y).1]) fun u => ?_
  by_cases e : u = v
  · subst e; simp [hx]
  · simp [(C.jF v y).2.2 u e]

theorem near_zero_of_mem_integralGL {M : (Ad k)ˣ} (v) (hv : ‖pv v M.val‖ = 1) (κ) (hκ : κ ∈ KO v m) : Near Set.univ 0 M (finitePlaceEmbedding v κ : G k m) := by
  have C := adelicAnalysis_aux_three_holds k m
  refine ⟨by rw [(C.jF v κ).1]; simp, fun u hu => absurd (Set.mem_univ u) hu, fun u => ?_⟩
  by_cases e : u = v
  · subst e
    rw [(C.jF u κ).2.1, hv]
    refine ⟨hκ, fun a b => ?_⟩
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.norm_add_le_of_le_adicCompletion (adelic_analysis_basis_statement k) _ _ ((C.ko u κ).1 hκ a b).1 ?_
    rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
  · rw [(C.jF v κ).2.2 u e]; exact ⟨one_mem _, fun a b => by simp⟩

theorem unit_ae (M : (Ad k)ˣ) : ∀ᶠ v in cofinite, ‖pv v M.val‖ = 1 := by
  filter_upwards [(adelic_analysis_basis_statement k).ae M.val, (adelic_analysis_basis_statement k).ae (M⁻¹).val] with v h h'
  have : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [norm_nonneg (pv v M.val)]

def likes (S : Set (Pl k)) (w : G k m → ℂ) : Submodule ℂ (G k m → ℂ) where
  carrier := {φ | ∀ v ∈ S, Like (finitePlaceEmbedding v) w (finitePlaceEmbedding v) φ}
  zero_mem' _ _ _ _ _ := by simp
  add_mem' h h' v hv B hB g := by simpa [mul_add] using congrArg₂ (· + ·) (h v hv B hB g) (h' v hv B hB g)
  smul_mem' c _ h v hv B hB g := by simpa [Finsupp.mul_sum, mul_left_comm, -mul_eq_zero] using congrArg (c * ·) (h v hv B hB g)

theorem likes_right {S : Set (Pl k)} {w φ : G k m → ℂ} (h : φ ∈ likes S w) {x} (hx : ∀ v ∈ S, ∀ y, Commute x (finitePlaceEmbedding v y)) : (fun g => φ (g * x)) ∈ likes S w :=
  fun v hv B hB g => by simpa only [mul_assoc, (hx v hv _).eq] using h v hv B hB (g * x)

theorem s_eig (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] : St_eig k := by
  rintro m hm w S ⟨wc, ⟨Cw, wb⟩, -, wz, M₀, -, wl⟩ wu w0 hS
  have C := adelicAnalysis_aux_three_holds k m
  have R := smooth_vectors_aux_one k m
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 w0
  obtain ⟨U, hU, nz⟩ := s_KernelsHeckeCharacters_St_nz k m w g₀ wc hg₀
  obtain ⟨U', hU', l'⟩ := lev_nhd wl
  have hU'' : ∀ᶠ y in 𝓝 (1 : G k m), ∀ v ∈ {v | ¬(v ∈ S → ∃ a, HasSatake v w a)}, (gv v y).val ⟨0, hm⟩ ⟨0, hm⟩ ≠ -1 :=
    (eventually_all_finite (eventually_cofinite.1 hS)).2 fun v _ => ((Units.continuous_val.comp (C.cont.2.2 v)).matrix_elem _ _).continuousAt.eventually_ne (by
      have : CharZero (v.adicCompletion k) := algebraRat.charZero _
      norm_num)
  obtain ⟨M, α, hM, hK, hs⟩ := s_KernelsHeckeCharacters_St_ker k m _ (inter_mem hU (inter_mem hU' hU''))
  have sup : ∀ κ, Near Set.univ 0 M κ → _ := fun κ hκ => hs (show α κ ≠ 0 by simpa [← hK.lev κ 1 hκ] using hK.pos.1.ne')
  have i1 : ∀ {κ : G k m}, Near Set.univ 0 M κ → glInfiniteComponent κ = 1 := fun h => Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
  obtain ⟨V0, clV0, hV0⟩ := s_ClassicalMaassForms_St_Evm k m M
  obtain ⟨E, hE, hk⟩ := classicalMaassForms_spc_holds k m M ⊤ hM fun _ _ => ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  obtain rfl : E = V0 := Submodule.ext fun φ => by simp [hE, hV0]
  have cl : IsClosed {φ : AdelicBoundedContinuous k m | ⇑φ ∈ likes S w} := by
    change IsClosed {φ : AdelicBoundedContinuous k m | ∀ v ∈ S, ∀ B, Kills (finitePlaceEmbedding v) B w → ∀ g, ∑ y ∈ B.support, B y * φ (g * finitePlaceEmbedding v y) = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun v _ => isClosed_iInter fun B => isClosed_iInter fun _ => isClosed_iInter fun g =>
      isClosed_eq (continuous_finsetSum _ fun y _ => by fun_prop) continuous_const
  refine (eig_in hm hM hK (E ⊓ (likes S w).comap cL) (clV0.inter cl) (fun φ h => (hV0 φ).1 h.1) (fun φ h ψ e => ?_) near_zero_of_mem_integralGL
    (fun φ h => ⟨fun z => ⟨(hk φ h.1).1 z, likes_right h.2 fun v _ y => scalarMatrix_mul_comm₈ _ _⟩, fun v ϖ hv hϖ i hi => ?_⟩)
    (w := .ofNormedAddCommGroup w wc Cw wb) ⟨(hV0 _).2 ⟨wu, wz, fun κ g hκ => l' κ (sup κ hκ).2.1 (i1 hκ) g⟩, fun v _ B hB => hB⟩
    fun e => nz M α hK (hs.trans Set.inter_subset_left) (by rw [show cv α (cv α w) = 0 from e]; simp [cv])).elim fun φ ⟨⟨h1, h2⟩, h3, h4, h5⟩ => ?_
  rotate_right
  · obtain ⟨c1, c2, c3⟩ := (hV0 φ).1 h1
    have : ∀ v, ∃ a : Fin m → ℂ, ‖pv v M.val‖ = 1 → Sat v (⇑φ) (Finset.univ.val.map a) := fun v => by
      by_cases hv : ‖pv v M.val‖ = 1
      · obtain ⟨⟨b⟩, hb⟩ := h4 v hv
        obtain rfl : b.length = m := hb.1
        exact ⟨b.get, fun _ => by simpa using hb⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose a ha using this
    exact ⟨φ, a, inClass_of h3 (lev_nhd c3) ((unit_ae M).mono ha), ⟨h3.cont, h3.bdd, c1.1, c2, M, hM, c3⟩, h5, h2⟩
  · obtain ⟨c1, c2, c3⟩ := (hV0 φ).1 h.1
    obtain ⟨-, d2, d3, d4, -⟩ := s_KernelsHeckeCharacters_St_cv1 k m M α φ hK φ.continuous
    refine ⟨(hV0 ψ).2 (by unfold IsBoundedCuspidalOfLevel; rw [e]; exact ⟨d3 c1, d4 c2, d2⟩), fun v hv B hB g => ?_⟩
    change B.sum (fun y c => c * ψ _) = 0
    simp only [e, cv, Finsupp.sum, ← integral_const_mul]
    rw [← integral_finsetSum _ fun y _ => (integrable_kernel_mul_translate hK φ.continuous _).const_mul _]
    refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
    by_cases ht : α t = 0
    · simp [ht]
    have := congrArg (α t * · : ℂ → ℂ) (likes_right h.2 (x := jE (glInfiniteComponent t)) (fun u _ y => jFin_comm y ((C.jE _).2 u)) v hv B hB g)
    simp only [Finsupp.sum, Finset.mul_sum, mul_zero] at this
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) this
    rw [mul_left_comm]
    congr 2
    simpa using! c3 _ (g * finitePlaceEmbedding v y * jE (glInfiniteComponent t)) (hK.fin t ht)
  · obtain ⟨ψ, hψ, e⟩ := (hk φ h.1).2 v ϖ hv hϖ i hi
    refine ⟨ψ, ⟨hψ, show ⇑ψ ∈ likes S w from e ▸ ?_⟩, e⟩
    by_cases hv' : v ∈ S
    · obtain ⟨a, ha⟩ : ∃ a, HasSatake v w a := by
        by_contra hn
        exact (sup _ (near_zero_of_mem_integralGL v hv (-1) ((C.ko v _).2 fun a b => by simpa using (C.ko v 1).1 (one_mem _) a b))).2.2 v (fun h => hn (h hv')) (by simp [(C.jF v _).2.1])
      rw [funext ((Arcs.LocalZetaIntegralTheory.sat_of (s_like k m v w φ a ha (h.2 v hv'))).2.2 ϖ hϖ i hi)]
      exact (likes S w).smul_mem _ h.2
    · have f := s_EigenvectorFromZeros_doubleCosetFiniteUnion k v m (blockScalarDiagonal i ϖ)
      rw [show hecke v (blockScalarDiagonal i ϖ) φ = ∑ x ∈ f.toFinset, fun g => φ (g * finitePlaceEmbedding v x.out) from funext fun g => by
        rw [hecke, finsum_mem_eq_finite_toFinset_sum _ f, Finset.sum_apply]]
      exact sum_mem fun x _ => likes_right h.2 fun u hu y => jFin_comm y ((C.jF v _).2.2 u fun e => hv' (e ▸ hu))

end GeneralLinearForms.TwistedTrace
