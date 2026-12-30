import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.BaseFieldSide
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.LocalLemmas
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.SphericalLine
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison

section gxs
open AutomorphicTensorProduct CharactersWithLocalConditions
theorem gx : UnitaryWhittaker.R.SphericalPropertiesOfSpectralInputs := fun hG hE k _ n π v hn u hs => by
  obtain ⟨⟨α, hα, hsat⟩, -⟩ := (hG k n π v hn).2.2.2.2.2.2.2.2.2.1 hs
  obtain ⟨b, c⟩ := (hE k n π v hn u).1 hs
  have mem : ∀ i, α i ∈ sat (π.loc v) := fun i => by rw [hsat]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  refine ⟨α, hα, fun i => b _ (mem i), ?_, ?_⟩
  · rw [hsat] at c
    simpa only [TotallyRealFunctoriality.IsConjInvSymmetric, Multiset.map_map, Function.comp_def] using c
  · obtain ⟨y, y0, hy⟩ := hs
    have g := (hG k n π v hn).1
    refine finrank_eq_one (⟨y, (Representation.mem_invariants _ _).2 fun a => hy a.1 a.2⟩ : Representation.invariants _)
      (fun e => y0 (congrArg Subtype.val e)) fun x => ?_
    obtain ⟨a, ha⟩ := UnitaryBaseChange.UQ.sph_line _ g y x.1 y0 hy fun z hz => (Representation.mem_invariants _ _).1 x.2 ⟨z, hz⟩
    exact ⟨a, Subtype.ext ha.symm⟩
end gxs
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {c : ℝ}
def IsQuadraticExponentMultiset {u : Pl F} (ρ : Rp (GLv (Fin n) u)) (M : Multiset (Fin n → ℂ)) : Prop := (∀ α ∈ M, ∀ k, α k ≠ 0) ∧
  (∀ a : Fin n → ℤ, StrictAnti a → trR (mv n u) ρ (doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw u n) (SymplecticTransfer.tμ n u a)) = (mv n u).real (AutomorphicRepresentationsGL.Iw u n) *
    (SymplecticTransfer.qv u : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB n i * a i) * chS M a) ∧
  (∀ α, HeckeM ρ α → IsUnlinkedParameter (SymplecticTransfer.qv u) α → M = TotallyRealFunctoriality.permutationOrbit α) ∧ ∀ α ∈ M, IsUnlinkedParameter (SymplecticTransfer.qv u) α → HeckeM ρ α
def MM {u : Pl F} (ρ : Rp (GLv (Fin n) u)) : Multiset (Fin n → ℂ) := if h : ∃ M, IsQuadraticExponentMultiset ρ M then h.choose else 0
theorem quadratic_exponentMultiset_spec (hn : 0 < n) {u : Pl F} {ρ : Rp (GLv (Fin n) u)} (g : ρ.Good) : IsQuadraticExponentMultiset ρ (MM ρ) := by
  have : ∃ M, IsQuadraticExponentMultiset ρ M := by
    obtain ⟨M, a, b, c, d, e⟩ := iwahoriDoubleCosetTrace_of_smoothOperatorCalculus operatorDatum F u n (mv n u) hn ρ g
    refine ⟨M, fun α h k => ?_, c, d, e⟩
    obtain ⟨z, hz, -⟩ := a α h
    rw [hz]; simp [(SymplecticTransfer.residueCard_pos₃ u).ne']
  rw [MM, dif_pos this]; exact this.choose_spec
theorem tr_K {u : Pl F} {ρ : Rp (GLv (Fin n) u)} (g : ρ.Good)
    (h : Module.finrank ℂ (Representation.invariants (ρ.π.comp (SymplecticTransfer.IntegralGLSubgroup u (Fin n)).subtype)) = 1) :
    trR (mv n u) ρ (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup u (Fin n)) 1) = (kv n u : ℝ) := by
  rw [(((operatorDatum _ (mv n u) lGrp_GLv).2 ρ g.1).2.2.2.2.2 (adm_gl g)).2.2 _ (coK u).1 (coK u).2, h]; simp [kv]
theorem integralSubgroupVolume_pos (u : Pl F) : 0 < kv n u :=
  ENNReal.toReal_pos ((coK u).1.measure_pos _ ⟨1, Subgroup.one_mem _⟩).ne' (coK u).2.measure_lt_top.ne
theorem l_norm (s : L2Setting F n c) (hn : 0 < n) (hc : 0 < c) {τ : Cusp F (Fin n)} (h : Triv c τ) (u) {g : GLv (Fin n) u} {l : ℂ}
    {y : (τ.loc u).Y} (y0 : y ≠ 0) (e : (τ.loc u).π g y = l • y) : ‖l‖ = 1 := by
  obtain ⟨-, φ, φ0, -, φe⟩ := (cuspidalSpectrumComparison_of_adelicGroupProperties soft (smoothedCuspFormsBounded_of_adelicGroupProperties soft) F n c s.μ s.D s.hD hn hc).2.2.2.2.2.2.1 τ h u
  have ker : LinearMap.ker φ = ⊥ := ((good s hn hc h u).2.2 (LinearMap.ker φ) fun a ξ hξ => by
    rw [LinearMap.mem_ker] at hξ ⊢
    rw [φe, hξ, map_zero]).resolve_right fun t => φ0 (LinearMap.ker_eq_top.1 t)
  have z : φ y ≠ 0 := fun e => y0 (LinearMap.ker_eq_bot'.1 ker y e)
  have := φe g y
  rw [e, map_smul] at this
  have n1 := congrArg norm this
  rw [norm_smul, LinearIsometryEquiv.norm_map] at n1
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 z) (n1.trans (one_mul _).symm)
end
section orb
variable {n : ℕ}
open TotallyRealFunctoriality
theorem orb_self (x : Fin n → ℂ) : x ∈ permutationOrbit x := Multiset.mem_map.2 ⟨1, by simp, rfl⟩
theorem orb_perm (y : Fin n → ℂ) (w : Equiv.Perm (Fin n)) : permutationOrbit (y ∘ w) = permutationOrbit y := by
  have := Multiset.map_univ_val_equiv (Equiv.mulLeft w)
  calc permutationOrbit (y ∘ w) = ((Finset.univ.val : Multiset (Equiv.Perm (Fin n))).map (Equiv.mulLeft w)).map (fun z : Equiv.Perm (Fin n) => y ∘ z) := by
        rw [Multiset.map_map]; rfl
    _ = permutationOrbit y := by rw [this]; rfl
theorem orb_eq {x y : Fin n → ℂ} (h : permutationOrbit x = permutationOrbit y) : ∃ w : Equiv.Perm (Fin n), x = y ∘ w := by
  obtain ⟨w, -, e⟩ := Multiset.mem_map.1 (h ▸ orb_self x)
  exact ⟨w, e.symm⟩
theorem orb_mem {x y : Fin n → ℂ} (h : permutationOrbit x = permutationOrbit y) : y ∈ permutationOrbit x := h ▸ orb_self y
theorem orb_pow (x : Fin n → ℂ) (d : ℕ) : (permutationOrbit x).map (fun α i => α i ^ d) = permutationOrbit fun i => x i ^ d := by
  rw [permutationOrbit, permutationOrbit, Multiset.map_map]; rfl
theorem multiset_eq_of_permOrbit_eq {x y : Fin n → ℂ} (h : permutationOrbit x = permutationOrbit y) : AutomorphicRepresentationsGL.ms x = AutomorphicRepresentationsGL.ms y := by
  obtain ⟨w, rfl⟩ := orb_eq h
  calc AutomorphicRepresentationsGL.ms (y ∘ w) = ((Finset.univ.val : Multiset (Fin n)).map w).map y := by rw [Multiset.map_map]
    _ = AutomorphicRepresentationsGL.ms y := by rw [Multiset.map_univ_val_equiv]
theorem sym_pow {x : Fin n → ℂ} (h : IsConjInvSymmetric x) (d : ℕ) : IsConjInvSymmetric fun i => x i ^ d := by
  have := congrArg (Multiset.map fun a : ℂ => a ^ d) h
  simpa only [IsConjInvSymmetric, Multiset.map_map, Function.comp_def, map_pow, inv_pow] using this
theorem norm_lt_mul_norm_of_sq_lt {q : ℝ} {α : Fin n → ℂ} (h : ∀ i, ‖α i‖ ^ 2 < q ∧ ‖(α i)⁻¹‖ ^ 2 < q) (h0 : ∀ i, α i ≠ 0) (hq : 0 < q) (i j) :
    ‖α i‖ < q * ‖α j‖ := by
  have b1 := (h i).1
  have b2 := (h j).2
  rw [norm_inv] at b2
  have p : 0 < ‖α j‖ := norm_pos_iff.2 (h0 j)
  have b3 : 1 < q * ‖α j‖ ^ 2 := by
    have : (‖α j‖⁻¹) ^ 2 * ‖α j‖ ^ 2 = 1 := by field_simp
    nlinarith [sq_nonneg ‖α j‖, pow_pos p 2]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  have : ‖α i‖ ^ 2 < q * (q * ‖α j‖ ^ 2) := by nlinarith
  calc _ < _ := this
    _ = _ := by ring
theorem le_of_sq {a q : ℝ} (h : a ^ 2 < q) (h0 : 0 ≤ a) (h1 : 1 ≤ q) : a ≤ q := by
  by_contra x
  nlinarith [not_le.1 x]
end orb
section tg
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem quadratic_doubleCosetFun_one {G : Type} [Group G] (U : Subgroup G) (x : G) : doubleCosetIndicator₄ U 1 x = if x ∈ U then 1 else 0 := by
  refine if_congr ⟨fun ⟨a, ha, b, hb, e⟩ => ?_, fun h => ⟨x, h, 1, U.one_mem, by simp⟩⟩ rfl rfl
  rw [e]; simpa using U.mul_mem ha hb
def QuadraticTensorTestFunction (S : Finset (Pl K)) (A : ArchimedeanGL₄ K n → ℂ) (g : ∀ x : Pl K, GLv (Fin n) x → ℂ) (y : GA K (Fin n)) : ℂ :=
  A y.1 * ((∏ x ∈ S, g x (cp x y.2)) * if ∀ x ∉ S, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0)
theorem tensorFunction_eq_quadraticTensorTestFunction {ι : Type} [Fintype ι] (w : ι → Pl K) (hw : Function.Injective w) (A : ArchimedeanGL₄ K n → ℂ)
    (f : ∀ i, GLv (Fin n) (w i) → ℂ) (S : Finset (Pl K)) (g : ∀ x : Pl K, GLv (Fin n) x → ℂ)
    (hS : ∀ x ∈ S, x ∈ Set.range w) (hf : ∀ i, f i = g (w i)) (hK : ∀ x ∉ S, g x = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1) :
    ProductTestFunction₃ w A f = QuadraticTensorTestFunction S A g := by
  funext y
  rw [ProductTestFunction₃, QuadraticTensorTestFunction]
  congr 1
  have sub : S ⊆ Finset.univ.image w := fun x hx => by
    obtain ⟨i, rfl⟩ := hS x hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have e1 : ∏ i, f i (cp (w i) y.2) = ∏ x ∈ Finset.univ.image w, g x (cp x y.2) := by
    rw [Finset.prod_image fun a _ b _ e => hw e]
    exact Finset.prod_congr rfl fun i _ => by rw [hf]
  rw [e1, ← Finset.prod_sdiff sub, mul_comm (∏ x ∈ _ \ S, _), mul_assoc]
  congr 1
  have e2 : ∏ x ∈ Finset.univ.image w \ S, g x (cp x y.2) =
      if ∀ x ∈ Finset.univ.image w \ S, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) then 1 else 0 := by
    rw [← Finset.prod_const_one (s := Finset.univ.image w \ S), ← Finset.prod_ite_zero]
    exact Finset.prod_congr rfl fun x hx => by rw [hK x (Finset.mem_sdiff.1 hx).2, quadratic_doubleCosetFun_one]
  rw [e2]
  by_cases h : ∀ x ∉ S, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n)
  · rw [if_pos h, if_pos fun x hx => h x (Finset.mem_sdiff.1 hx).2, if_pos fun x hx => h x fun y' => hx (hS x y'), one_mul]
  · rw [if_neg h]
    obtain ⟨x, hx, hx'⟩ := not_forall₂.1 h
    by_cases hr : x ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hr
      rw [if_neg fun z => hx' (z _ (Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hx⟩)), zero_mul]
    · have : ¬ ∀ x ∉ Set.range w, cp x y.2 ∈ SymplecticTransfer.IntegralGLSubgroup x (Fin n) := fun z => hx' (z x hr)
      rw [if_neg this, mul_zero]
end tg
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {m n : ℕ} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
theorem lev (d : BaseChangeDescentAtOne) (lt : LocalFieldTransport₂) (hn : 0 < n) (σ : L ≃ₐ[F] L)
    (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (l2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (l3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι')
    (l6 : ∀ T N : Finset (Pl F), (∀ u ∈ T, Splits L u) → (∀ u ∈ N, ¬ Splits L u) → Nonempty (QuadraticBaseChangeDatum₂ σ m n T N wI))
    (ρ : ∀ u : Pl F, Rp (GLv (Fin n) u)) (g : ∀ u, (ρ u).Good) {v : Pl F} (t : SimpleSupercuspidalType v n) {l} (hl : t.In (ρ v) l)
    (S : Finset (Pl F)) (hv : v ∈ S) (hS : ∀ u ∉ S, (ρ u).Sph) : ∃ J Φ V, Lev σ m ρ t S J Φ V := by
  choose U U1 U2 U3 U4 using exists_compactOpen_fixes ρ g t hl S hv hS
  have h1 : ∀ u, ∃ (J : Subgroup (GLv (Fin n) u)) (Φ : ∀ x : Pl L, GLv (Fin n) x → ℂ), IsCompactOpenSubgroup₄ J ∧ J ≤ U u ∧
      (u ∉ S → J = U u) ∧ ∀ x, IsLocallyConstantCompactSupport₂ (Φ x) ∧ (u ∈ S → ¬ Splits L u → MatchesIndicator σ m J (Φ x)) := fun u => by
    by_cases h : u ∈ S ∧ ¬ Splits L u
    · obtain ⟨b⟩ := l6 ∅ {u} (by simp) (by simpa using h.2)
      obtain ⟨J, Φ, a, a', a''⟩ := exists_compactOpen_matchesIndicator (m := m) d hn σ u (U u) (U1 u) (fun x x' ι ι' e e' =>
        (b.w_uniq ⟨u, by simp⟩ x ι e).trans (b.w_uniq ⟨u, by simp⟩ x' ι' e').symm) (fun x => l3 x u)
      exact ⟨J, Φ, a, a', fun x => (x h.1).elim, fun x => ⟨(a'' x).1, fun _ _ => (a'' x).2⟩⟩
    · exact ⟨U u, 0, U1 u, le_rfl, fun _ => rfl, fun x => ⟨locallyConstantCompactSupport_zero₄, fun a b => (h ⟨a, b⟩).elim⟩⟩
  choose J Φ J1 J2 J3 J4 using h1
  have JK : ∀ u ∉ S, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin n) := fun u h => (J3 u h).trans (U2 u h)
  have h2 : ∀ x : Pl L, ∃ V : Subgroup (GLv (Fin n) x), IsCompactOpenSubgroup₄ V ∧
      (∀ u ∉ S, ∀ (ι : Fv F u →+* Fv L x), IsExt ι → V = SymplecticTransfer.IntegralGLSubgroup x (Fin n)) ∧
      (∀ u (ι : Fv F u ≃+* Fv L x), IsExt ι.toRingHom → (∀ a, ‖ι a‖ = ‖a‖) →
        V = (J u).map (GeneralLinearGroup.map ι.toRingHom)) ∧
      ∀ u ∈ S, ¬ Splits L u → ∀ (ι : Fv F u →+* Fv L x), IsExt ι → BiInv V (Φ u x) := fun x => by
    obtain ⟨u, ι, e⟩ := l1 x
    by_cases h : ∃ ι : Fv F u ≃+* Fv L x, IsExt ι.toRingHom ∧ ∀ a, ‖ι a‖ = ‖a‖
    · obtain ⟨ι, e, e'⟩ := h
      have := lt F L n u x ι e'
      refine ⟨_, this.2.1 (J u) (J1 u), fun u' h ι' a => ?_, fun u' ι' a _ => ?_, fun u' _ h ι' a => ?_⟩ <;>
        obtain rfl := l2 x _ _ _ _ e a
      · rw [JK u h]; exact this.2.2.1
      · rw [l3 _ _ _ _ e a]
      · exact (h ⟨x, _, e, ι.surjective⟩).elim
    by_cases hu : u ∈ S
    · obtain ⟨V, o, k, b⟩ := (operatorDatum _ (mv n x) lGrp_GLv).1 _ (J4 u x).1
      refine ⟨V, ⟨o, k⟩, fun u' h ι' a => ?_, fun u' ι' a a' => ?_, fun u' _ h ι' a => ?_⟩ <;>
        obtain rfl := l2 x _ _ _ _ e a
      exacts [(h hu).elim, (h ⟨ι', a, a'⟩).elim, b]
    · refine ⟨_, coK x, fun u' h ι' a => rfl, fun u' ι' a a' => ?_, fun u' h' h ι' a => ?_⟩ <;>
        obtain rfl := l2 x _ _ _ _ e a
      exacts [(h ⟨ι', a, a'⟩).elim, (hu h').elim]
  choose V V1 V2 V3 V4 using h2
  refine ⟨J, Φ, V, J1, JK, fun u => fix_le (J2 u) (U3 u), fun ρ' l' h => fix_le (J2 v) (U4 v rfl ρ' l' h),
    fun u x => (J4 u x).1, fun u a b x => (J4 u x).2 a b, V1, ?_, fun u h x => V2 x u h, fun u x => V3 x u,
    fun u a b x => V4 x u a b⟩
  obtain ⟨b⟩ := l6 (S.filter (Splits L)) (S.filter fun u => ¬ Splits L u) (by simp) (by simp)
  filter_upwards [b.SL.eventually_cofinite_notMem] with x hx
  obtain ⟨u, ι, e⟩ := l1 x
  refine V2 x u (fun h => hx ((b.SL_iff u x ι e).2 ?_)) ι e
  by_cases Splits L u <;> simp [*]
end
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ} (s : L2Setting K n c)
theorem tr0 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {c : ℂ}
    (h : HasTr (0 : E →L[ℂ] E) c) : c = 0 :=
  (traceCalculus_holds E).1 _ _ _ h (by simpa using tr_smul h 0)
theorem p_zero {P : Cusp K (Fin n)} (I : s.π.E →L[ℂ] s.π.E) {R : s.π.E →L[ℂ] s.π.E} (h : ∀ y ∈ s.Z P, R y = 0) :
    s.p P * (I * R) * s.p P = 0 := by
  ext x
  have : s.p P x ∈ s.Z P := by
    have : CompleteSpace (s.Z P) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    exact (s.Z P).starProjection_apply_mem x
  simp [h _ this]
theorem tr_if {Y : s.π.E →L[ℂ] s.π.E} {t val : Cusp K (Fin n) → ℂ} (rel H : Cusp K (Fin n) → Prop)
    (hr : ∀ P, rel P → Triv c P) (h1 : ∀ P, Triv c P → HasTr (s.p P * Y * s.p P) (t P))
    (h2 : ∀ P, rel P → HasTr (s.p P * Y * s.p P) (val P)) (h3 : ∀ P, Triv c P → ¬ rel P → s.p P * Y * s.p P = 0) (P) :
    (if Triv c P ∧ H P then t P else 0) = if rel P ∧ H P then val P else 0 := by
  by_cases a : rel P
  · have b := hr P a
    by_cases h : H P
    · rw [if_pos ⟨b, h⟩, if_pos ⟨a, h⟩]; exact (traceCalculus_holds _).1 _ _ _ (h1 P b) (h2 P a)
    · rw [if_neg fun x => h x.2, if_neg fun x => h x.2]
  · rw [if_neg (c := rel P ∧ H P) fun x => a x.1]
    by_cases b : Triv c P ∧ H P
    · have := h1 P b.1
      rw [h3 P b.1 a] at this
      rw [if_pos b]; exact tr0 this
    · rw [if_neg b]
theorem term (hS : UnitaryWhittaker.R.SmoothSpectralSide) (hAd : UnitaryWhittaker.R.SmoothTestFunctionsAdmissible) (hn : 0 < n) (hc : 0 < c) {ι N 𝒦 : Type} [Fintype ι] [Fintype N] (w : ι ⊕ N → Pl K)
    (hw : Function.Injective w) {A} (hA : SmI A) (E : Finset N)
    (F : 𝒦 → (∀ u : N, GLv (Fin n) (w (.inr u)) → ℂ) → ∀ i, GLv (Fin n) (w i) → ℂ) (F1 : ∀ κ φ u, F κ φ (.inr u) = φ u)
    (F2 : ∀ κ φ φ' i, F κ φ (.inl i) = F κ φ' (.inl i)) (φ₀) (F3 : ∀ κ i, IsLocallyConstantCompactSupport₂ (F κ φ₀ (.inl i))) (κ₀ : 𝒦)
    (F4 : ∃ i, CuspLoc (F κ₀ φ₀ (.inl i))) (I : s.π.E →L[ℂ] s.π.E)
    (hI : ∀ u ∈ E, ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (AutomorphicRepresentationsGL.Iw _ n) h → Commute I (s.Ov (w (.inr u)) h))
    {τ : Cusp K (Fin n)} (hτ : Triv c τ) (sc : 𝒦 → ι → ℂ) (hsc : ∀ κ i, opR (mv n _) (τ.loc _) (F κ φ₀ (.inl i)) =
      sc κ i • opR (mv n _) (τ.loc _) (F κ₀ φ₀ (.inl i))) :
    ∃ a : ℂ, ∀ κ φ, (∀ u, IsLocallyConstantCompactSupport₂ (φ u)) → (∀ u ∉ E, φ u = φ₀ u) → (∀ u ∈ E, BiInv (AutomorphicRepresentationsGL.Iw _ n) (φ u)) →
      HasTr (s.p τ * (I * s.R (ProductTestFunction₃ w A (F κ φ))) * s.p τ)
        ((∏ i, sc κ i) * (a * ∏ u ∈ E, trR (mv n _) (τ.loc (w (.inr u))) (φ u))) := by
  have S1 := (hAd K n c s hn hc).2 _ w A hw hA
  obtain ⟨-, S3, S4⟩ := hS K n c s hn hc _ w A hw hA τ hτ
  have nm : ∀ i, Sum.inl i ∉ E.map (Function.Embedding.inr (α := ι)) := fun i => by simp
  obtain ⟨a, ha⟩ := S4 (E.map Function.Embedding.inr) (fun i => AutomorphicRepresentationsGL.Iw _ n) I (F κ₀ φ₀) (fun i hi => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hi
      have := iwahoriBruhat K (w (.inr u)) n (SymplecticTransfer.unif _) (SymplecticTransfer.norm_unif _)
      exact ⟨⟨this.1, this.2.1⟩, hI u hu⟩) fun f l e =>
    trc s hn hc (S1 f l (F4.elim fun i x => ⟨.inl i, by rwa [e _ (nm i)]⟩)) I
  refine ⟨a, fun κ φ l e b => ?_⟩
  have L : ∀ κ i, IsLocallyConstantCompactSupport₂ (F κ φ i) := by
    rintro κ (i | u)
    · rw [F2 κ φ φ₀]; exact F3 κ i
    · rw [F1]; exact l u
  have h1 := ha (F κ₀ φ) (L κ₀) (by
    rintro (i | u) hi
    · exact F2 _ _ _ i
    · rw [F1, F1, e u fun x => hi (Finset.mem_map_of_mem _ x)]) fun i hi => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hi
      show BiInv _ (F κ₀ φ (.inr u))
      rw [F1]; exact b u hu
  have h2 := S3 (F κ φ) (F κ₀ φ) (Sum.elim (sc κ) 1) (by
    rintro (i | u) <;> refine ⟨L _ _, L _ _, ?_⟩
    · rw [F2 κ φ φ₀, F2 κ₀ φ φ₀]; exact hsc κ i
    · rw [F1, F1]; exact (one_smul _ _).symm)
  have h3 := tr_smul h1 (∏ i, sc κ i)
  rw [Finset.prod_map] at h3
  rw [Fintype.prod_sum_type] at h2
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Finset.prod_const_one, mul_one] at h2
  convert h3 using 1
  · simp only [mul_assoc, h2, mul_smul_comm]
  · congr 2
    exact Finset.prod_congr rfl fun u _ => congrArg _ (F1 κ₀ φ u).symm
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {m n : ℕ} {σ : L ≃ₐ[F] L} {c : ℝ}
  {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} {T N : Finset (Pl F)} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : T} {t : SimpleSupercuspidalType v.1 n}
theorem hasTrace_base_tensorFunction (hS : UnitaryWhittaker.R.SmoothSpectralSide) (hAd : UnitaryWhittaker.R.SmoothTestFunctionsAdmissible) (s : L2Setting F n c) (hn : 0 < n) (hc : 0 < c) (S : Finset (Pl F)) (dj : Disjoint T N)
    (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) {A : ArchimedeanGL₄ F n → ℂ} (hA : SmI A) :
    ∃ (l a : Cusp F (Fin n) → ℂ), ∀ τ', Triv c τ' → (∃ l, t.In (τ'.loc v) l) → t.In (τ'.loc v) (l τ') ∧
      ∀ z f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f →
        HasTr (s.p τ' * (1 * s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f))) * s.p τ')
          (l τ' ^ z * (a τ' * ∏ u ∈ PlacesOutside N S, trR (mv n _) (τ'.loc u.1) (f u))) := by
  have hw : Function.Injective (wF T N) := Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    fun a b e => Finset.disjoint_left.1 dj a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  have key : ∀ τ', ∃ l a : ℂ, Triv c τ' → (∃ l, t.In (τ'.loc v) l) → t.In (τ'.loc v) l ∧
      ∀ z f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f →
        HasTr (s.p τ' * (1 * s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f))) * s.p τ')
          (l ^ z * (a * ∏ u ∈ PlacesOutside N S, trR (mv n _) (τ'.loc u.1) (f u))) := fun τ' => by
    by_cases x : Triv c τ' ∧ ∃ l, t.In (τ'.loc v) l
    swap
    · exact ⟨0, 0, fun a b => (x ⟨a, b⟩).elim⟩
    obtain ⟨x, l, hl⟩ := x
    obtain ⟨a, ha⟩ := term s hS hAd hn hc (wF T N) hw hA (PlacesOutside N S) (fF J v t) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun u => doubleCosetIndicator₄ (J u.1) 1) (fun z u => lcc_fT hn co z u) 0 ⟨v, cuspLoc_fT hn 0⟩ 1 (fun _ _ _ _ _ => Commute.one_left _) x
      (fun z u => if u = v then l ^ z else 1) fun z u => opR_fT_eq_smul_opR_fT_zero hn (fun u => τ'.loc u.1) (good s hn hc x _) hl z u
    refine ⟨l, a, fun _ _ => ⟨hl, fun z f hf => ?_⟩⟩
    have := ha z f hf.1 hf.2.1 hf.2.2
    rwa [Finset.prod_ite_eq', if_pos (Finset.mem_univ _)] at this
  choose l a k using key
  exact ⟨l, a, fun τ' x y => ⟨(k τ' x y).1, (k τ' x y).2⟩⟩
theorem base_tensorFunction_acts_zero (hS : UnitaryWhittaker.R.SmoothSpectralSide) (s : L2Setting F n c) (hn : 0 < n) (hc : 0 < c) (dj : Disjoint T N)
    (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) {A : ArchimedeanGL₄ F n → ℂ} (hA : SmI A) {τ' : Cusp F (Fin n)} (h : Triv c τ') (x3 : ¬ ∃ l, t.In (τ'.loc v) l) (z f)
    (hf : ∀ u : N, IsLocallyConstantCompactSupport₂ (f u)) : ∀ y ∈ s.Z τ', s.R (ProductTestFunction₃ (wF T N) A (fF J v t z f)) y = 0 := by
  have hw : Function.Injective (wF T N) := Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    fun a b e => Finset.disjoint_left.1 dj a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  refine ((hS F n c s hn hc _ _ A hw hA τ' h).1 _ ?_ (.inl ⟨.inl v, opR_fT_eq_zero_of_not_exists hn (good s hn hc h _) x3 z⟩))
  rintro (u | u)
  exacts [lcc_fT hn co z u, hf u]
theorem hasTrace_ext_tensorFunction (hS : UnitaryWhittaker.R.SmoothSpectralSide) (hAd : UnitaryWhittaker.R.SmoothTestFunctionsAdmissible) (lt : LocalFieldTransport₂) (s : L2Setting L n c) (hn : 0 < n) (hc : 0 < c) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (S : Finset (Pl F))
    (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) (φ₀ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (l0 : ∀ u, IsLocallyConstantCompactSupport₂ (φ₀ u))
    (hw : Function.Injective (quadraticPlacesAbove b)) (I : s.π.E →L[ℂ] s.π.E)
    (hI : ∀ u ∈ PlacesOutside N S, ∀ h, IsLocallyConstantCompactSupport₂ h → BiInv (AutomorphicRepresentationsGL.Iw (b.w u) n) h → Commute I (s.Ov (b.w u) h))
    {A : ArchimedeanGL₄ L n → ℂ} (hA : SmI A) :
    ∃ (l : Cusp L (Fin n) → Fin (m + 1) → ℂ) (a : Cusp L (Fin n) → ℂ), ∀ P, Triv c P →
      (∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l) → (∀ k, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) (l P k)) ∧
      ∀ κ f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) φ₀ f →
        HasTr (s.p P * (I * s.R (ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b J v t κ f))) * s.p P)
          ((∏ k, l P k ^ κ k) * (a P * ∏ u ∈ PlacesOutside N S, trR (mv n _) (P.loc (b.w u)) (f u))) := by
  have LT := fun u k => lt F L n _ _ (b.ιT u k) (b.ιT_ext u k).2.1
  have lc : ∀ z u k, IsLocallyConstantCompactSupport₂ (pf (b.ιT u k) (fT J v t z u)) := fun z u k => ((LT u k).1 _).1 (lcc_fT hn co z u)
  have key : ∀ P, ∃ (l : Fin (m + 1) → ℂ) (a : ℂ), Triv c P → (∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l) →
      (∀ k, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) (l k)) ∧
      ∀ κ f, IsAdmissibleLocalChoice (PlacesOutside N S) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) φ₀ f →
          HasTr (s.p P * (I * s.R (ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b J v t κ f))) * s.p P)
            ((∏ k, l k ^ κ k) * (a * ∏ u ∈ PlacesOutside N S, trR (mv n _) (P.loc (b.w u)) (f u))) := fun P => by
    by_cases x : Triv c P ∧ ∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l
    swap
    · exact ⟨0, 0, fun a b => (x ⟨a, b⟩).elim⟩
    obtain ⟨x, y⟩ := x
    choose l hl using y
    obtain ⟨a, ha⟩ := term s hS hAd hn hc (quadraticPlacesAbove b) hw hA (PlacesOutside N S) (fL b J v t) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      φ₀ (fun κ p => lc _ _ _) 0
      ⟨(0, v), ((LT v 0).1 _).2 (lcc_fT hn co 0 v) (cuspLoc_fT hn 0)⟩ I hI x
      (fun κ p => if p.2 = v then l p.1 ^ κ p.1 else 1) fun κ p => by
        obtain ⟨-, r, hr⟩ := (LT p.2 p.1).2.2.2 _ (good s hn hc x _)
        refine (hr _ (lcc_fT hn co _ _)).trans ?_
        rw [opR_fT_eq_smul_opR_fT_zero hn (fun u => pb (P.loc (b.wT u p.1)) (b.ιT u p.1)) ((LT v p.1).2.2.2 _ (good s hn hc x _)).1 (hl p.1),
          smul_comm, ← hr _ (lcc_fT hn co _ _)]
        rfl
    refine ⟨l, a, fun _ _ => ⟨hl, fun κ f hf => ?_⟩⟩
    have := ha κ f hf.1 hf.2.1 hf.2.2
    rw [Fintype.prod_prod_type] at this
    simp only [Finset.prod_ite_eq', if_pos (Finset.mem_univ _)] at this
    exact this
  choose l a ky using key
  exact ⟨l, a, fun P x y => ⟨(ky P x y).1, (ky P x y).2⟩⟩
theorem ext_tensorFunction_acts_zero (hS : UnitaryWhittaker.R.SmoothSpectralSide) (lt : LocalFieldTransport₂) (s : L2Setting L n c) (hn : 0 < n) (hc : 0 < c) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (co : ∀ u, IsCompactOpenSubgroup₄ (J u))
    (hw : Function.Injective (quadraticPlacesAbove b)) {A : ArchimedeanGL₄ L n → ℂ} (hA : SmI A) {P : Cusp L (Fin n)} (tr : Triv c P)
    (x3 : ¬ ∀ k, ∃ l, t.In (pb (P.loc (b.wT v k)) (b.ιT v k)) l) (κ f) (hf : ∀ u : N, IsLocallyConstantCompactSupport₂ (f u)) :
    ∀ y ∈ s.Z P, s.R (ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b J v t κ f)) y = 0 := by
  have LT := fun u k => lt F L n _ _ (b.ιT u k) (b.ιT_ext u k).2.1
  have g := good s hn hc tr
  refine ((hS L n c s hn hc _ _ A hw hA P tr).1 _ ?_ ?_)
  · rintro (p | u)
    exacts [((LT _ _).1 _).1 (lcc_fT hn co _ _), hf u]
  obtain ⟨k, hk⟩ := not_forall.1 x3
  obtain ⟨g', r, hr⟩ := (LT v k).2.2.2 _ (g _)
  exact .inl ⟨.inl (k, v), (hr _ (lcc_fT hn co _ _)).trans (by rw [opR_fT_eq_zero_of_not_exists hn g' hk, smul_zero]; rfl)⟩
end
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison

section
theorem hs_sum {A B : Type} {f : A ⊕ B → ℂ} {a b : ℂ} (h1 : HasSum (fun x => f (.inl x)) a)
    (h2 : HasSum (fun x => f (.inr x)) b) : HasSum f (a + b) := HasSum.sum h1 h2
theorem summable_sum_type_of_inl_inr {A B : Type} {f : A ⊕ B → ℝ} (h1 : Summable fun x => f (.inl x)) (h2 : Summable fun x => f (.inr x)) :
    Summable f := (HasSum.sum h1.hasSum h2.hasSum).summable
theorem comb (hA : TotallyRealFunctoriality.Atom) {E PL PF : Type} [Fintype E] {n : ℕ} (q : E → ℝ) (R : ℝ) (R0 : 0 < R)
    (cL : PL → ℂ) (cF : PF → ℂ) (ML : PL → E → Multiset (Fin n → ℂ)) (MF : PF → E → Multiset (Fin n → ℂ))
    (gL : PL → Prop) (gF : PF → Prop) (xL : PL → E → Fin n → ℂ) (xF : PF → E → Fin n → ℂ)
    (sL : Summable fun j => if gL j then ‖cL j‖ else 0) (sF : Summable fun j => if gF j then ‖cF j‖ else 0)
    (nL : ∀ j u, ∀ α ∈ ML j u, ∀ i, α i ≠ 0) (nF : ∀ j u, ∀ α ∈ MF j u, ∀ i, α i ≠ 0)
    (dL : ∀ j, gL j → ∀ u, ML j u = TotallyRealFunctoriality.permutationOrbit (xL j u) ∧ TotallyRealFunctoriality.IsConjInvSymmetric (xL j u) ∧ ∀ i, R⁻¹ ≤ ‖xL j u i‖ ∧ ‖xL j u i‖ ≤ R)
    (dF : ∀ j, gF j → ∀ u, MF j u = TotallyRealFunctoriality.permutationOrbit (xF j u) ∧ TotallyRealFunctoriality.IsConjInvSymmetric (xF j u) ∧ ∀ i, R⁻¹ ≤ ‖xF j u i‖ ∧ ‖xF j u i‖ ≤ R)
    (eL : ∀ j, ¬ gL j → ∃ u, ∀ α ∈ ML j u, ¬ IsUnlinkedParameter (q u) α) (eF : ∀ j, ¬ gF j → ∃ u, ∀ α ∈ MF j u, ¬ IsUnlinkedParameter (q u) α)
    (id : ∀ a : E → Fin n → ℤ, (∀ u, StrictAnti (a u)) → ∃ s,
      HasSum (fun j => cL j * ∏ u, chS (ML j u) (a u)) s ∧ HasSum (fun j => cF j * ∏ u, chS (MF j u) (a u)) (-s))
    (y : E → Fin n → ℂ) (hy : ∀ u, IsUnlinkedParameter (q u) (y u)) :
    ∃ s, HasSum (fun j => if gL j ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xL j u) = TotallyRealFunctoriality.permutationOrbit (y u) then cL j else 0) s ∧
      HasSum (fun j => if gF j ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xF j u) = TotallyRealFunctoriality.permutationOrbit (y u) then cF j else 0) (-s) := by
  have h := hA E n (PL ⊕ PF) (Sum.elim cL cF) (Sum.elim ML MF) q (Sum.elim gL gF) (Sum.elim xL xF) R R0 ?_ ?_ ?_ ?_ ?_ y hy
  · have hs := h.summable
    have h1 := (hs.comp_injective Sum.inl_injective).hasSum
    have h2 := (hs.comp_injective Sum.inr_injective).hasSum
    have := (HasSum.sum h1 h2).unique h
    rw [eq_neg_of_add_eq_zero_right this] at h2
    exact ⟨_, h1, h2⟩
  · exact summable_sum_type_of_inl_inr sL sF
  · rintro (j | j) u
    exacts [nL j u, nF j u]
  · rintro (j | j) hj u
    exacts [dL j hj u, dF j hj u]
  · rintro (j | j) hj
    exacts [eL j hj, eF j hj]
  · intro a ha
    obtain ⟨s, h1, h2⟩ := id a ha
    have := hs_sum (f := fun j : PL ⊕ PF => Sum.elim cL cF j * ∏ u, ((Sum.elim ML MF j u).map fun α => ∏ i, α i ^ a u i).sum) h1 h2
    rwa [add_neg_cancel] at this
end
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {m n : ℕ}
def BaseChangeTraceIdentity (σ : L ≃ₐ[F] L) (m n : ℕ) (wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) {c : ℝ} (sF : L2Setting F n ((m + 1) * c)) (sL : L2Setting L n c)
    (I : sL.π.E ≃ₗᵢ[ℂ] sL.π.E) (C : ℂ) : Prop := ∀ (T N : Finset (Pl F))
  (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (v : T) (t : SimpleSupercuspidalType v.1 n) (U : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ),
  Ok L T N → (∀ u, IsCompactOpenSubgroup₄ (U u)) → SmI A → SmI B → OrbitalIntegralsMatch (wI) (θM σ n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleArchimedean 1 A B →
  ∀ (κ : Fin (m + 1) → ℤ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (f : ∀ u : N, GLv (Fin n) u.1 → ℂ) (a : N → ℂ),
    IsCoprime (∑ k, κ k) n →
    (∀ u, IsLocallyConstantCompactSupport₂ (φ u) ∧ IsLocallyConstantCompactSupport₂ (f u) ∧ OrbitalIntegralsMatch ((b.le u).j n) ((b.le u).θ n) (m + 1) (mv n _) (mv n _) Sep (a u) (φ u) (f u)) →
    ∀ g : QuadraticLocalGLProduct n T, g v = 1 → ∃ x, HasTr (sL.π.L (quadraticSplitFactorEmbedding b 0 g) * (cl I * sL.R (ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b U v t κ φ))))
        (C * (∏ u : T, ((mv n u.1).real (if u.1 = v.1 then (Function.update U v.1 t.J u.1 : Set _) else U u.1) / kv n u.1 : ℝ) ^ m) *
          (∏ u : N, (kv n u.1 / kv n (b.w u) : ℝ)) * (∏ u, a u) * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R (ProductTestFunction₃ (wF T N) B (fF U v t (∑ k, κ k) f))) x
def gf (J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : Pl F) (t : SimpleSupercuspidalType v n) : ∀ u : Pl F, GLv (Fin n) u → ℂ :=
  Function.update (fun u => doubleCosetIndicator₄ (J u) 1) v (t.f 0)
theorem baseLocalFunction_of_ne {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} {v : Pl F} {t : SimpleSupercuspidalType v n} {u} (h : u ≠ v) : gf J v t u = doubleCosetIndicator₄ (J u) 1 :=
  by unfold gf; exact Function.update_of_ne h _ _
theorem localTestFunction_zero_eq_baseLocalFunction {T : Finset (Pl F)} {v : Pl F} (hv : v ∈ T) (t : SimpleSupercuspidalType v n) (J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (u : T) :
    fT J ⟨v, hv⟩ t 0 u = gf J v t u.1 := by
  by_cases h : u = ⟨v, hv⟩
  · subst h
    rw [fT_apply_self]
    show t.f 0 = gf J v t v
    rw [gf, Function.update_self]
  · rw [fT_apply_of_ne 0 h, baseLocalFunction_of_ne fun e => h (Subtype.ext e)]
theorem gl_ι {u : Pl F} {w : Pl L} (ι : Fv F u ≃+* Fv L w) (g : GLv (Fin n) w) :
    GeneralLinearGroup.map ι.toRingHom (GeneralLinearGroup.map ι.symm.toRingHom g) = g :=
  Units.ext (Matrix.ext fun i j => by simp)
theorem gl_ι' {u : Pl F} {w : Pl L} (ι : Fv F u ≃+* Fv L w) (g : GLv (Fin n) u) :
    GeneralLinearGroup.map ι.symm.toRingHom (GeneralLinearGroup.map ι.toRingHom g) = g :=
  Units.ext (Matrix.ext fun i j => by simp)
theorem pushforward_indicator_maximalCompact {u : Pl F} {w : Pl L} (ι : Fv F u ≃+* Fv L w) (hι : ∀ a, ‖ι a‖ = ‖a‖) :
    pf ι (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup u (Fin n)) 1) = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) 1 := by
  funext g
  simp only [pf, quadratic_doubleCosetFun_one]
  refine if_congr ?_ rfl rfl
  rw [← (loct_holds₂ F L n u w ι hι).2.2.1]
  constructor
  · exact fun h => ⟨_, h, gl_ι ι g⟩
  · rintro ⟨k, hk, rfl⟩
    rw [gl_ι']; exact hk
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
  {v : Pl F} {t : SimpleSupercuspidalType v n} {S₀ T N : Finset (Pl F)} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)}
  {gl : ∀ x : Pl L, GLv (Fin n) x → ℂ} {X₀ : Finset (Pl L)} {A : ArchimedeanGL₄ L n → ℂ} {B : ArchimedeanGL₄ F n → ℂ}
theorem baseLocalFunction_eq_integral_of_level (h0 : v ∈ S₀) (hK : ∀ u ∉ S₀, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin n)) {u : Pl F} (h : u ∉ S₀) :
    gf J v t u = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup u (Fin n)) 1 := by
  rw [baseLocalFunction_of_ne fun e : u = v => h (e ▸ h0), hK u h]
theorem base_tensorFunction_zero_eq (h0 : v ∈ S₀) (hK : ∀ u ∉ S₀, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin n)) (hv : v ∈ T) (sub : S₀ ⊆ T ∪ N) (dj : Disjoint T N) :
    ProductTestFunction₃ (wF T N) B (fF J ⟨v, hv⟩ t 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1) = QuadraticTensorTestFunction S₀ B (gf J v t) := by
  have hw : Function.Injective (wF T N) := Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    fun a b e => Finset.disjoint_left.1 dj a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  refine tensorFunction_eq_quadraticTensorTestFunction _ hw _ _ _ _ (fun y hy => ?_) ?_ fun y hy => baseLocalFunction_eq_integral_of_level h0 hK hy
  · rcases Finset.mem_union.1 (sub hy) with h | h
    exacts [⟨.inl ⟨y, h⟩, rfl⟩, ⟨.inr ⟨y, h⟩, rfl⟩]
  · rintro (u | u)
    · exact localTestFunction_zero_eq_baseLocalFunction hv t J u
    · exact (baseLocalFunction_of_ne fun e : u.1 = v => Finset.disjoint_left.1 dj hv (e ▸ u.2)).symm
theorem ext_tensorFunction_zero_eq (h0 : v ∈ S₀) (hK : ∀ u ∉ S₀, J u = SymplecticTransfer.IntegralGLSubgroup u (Fin n)) (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (g1 : ∀ u x (ι : Fv F u ≃+* Fv L x), IsExt ι.toRingHom → u ∈ S₀ → Splits L u → gl x = pf ι (gf J v t u))
    (g3 : ∀ u x (ι : Fv F u →+* Fv L x), IsExt ι → u ∉ S₀ → gl x = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1)
    (x0 : ∀ u x (ι : Fv F u →+* Fv L x), IsExt ι → (x ∈ X₀ ↔ u ∈ S₀))
    (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (sub : S₀ ⊆ T ∪ N) (sp : ∀ u ∈ T, Splits L u)
    (hw : Function.Injective (quadraticPlacesAbove b)) (rg : ∀ y, y ∈ Set.range (quadraticPlacesAbove b) ↔ y ∈ b.SL) :
    ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b J ⟨v, hv⟩ t 0 fun u => gl (b.w u)) = QuadraticTensorTestFunction X₀ A gl := by
  refine tensorFunction_eq_quadraticTensorTestFunction _ hw _ _ _ _ (fun y hy => ?_) ?_ fun y hy => ?_
  · obtain ⟨u, ι, e⟩ := l1 y
    exact (rg y).2 ((b.SL_iff u y ι e).2 (sub ((x0 u y ι e).1 hy)))
  · rintro (p | u)
    · change pf (b.ιT p.2 p.1) (fT J ⟨v, hv⟩ t 0 p.2) = gl (b.wT p.2 p.1)
      rw [localTestFunction_zero_eq_baseLocalFunction]
      by_cases h : p.2.1 ∈ S₀
      · exact (g1 p.2.1 _ (b.ιT p.2 p.1) (b.ιT_ext _ _).1 h (sp _ p.2.2)).symm
      · rw [g3 _ _ _ (b.ιT_ext p.2 p.1).1 h, baseLocalFunction_eq_integral_of_level h0 hK h]
        exact pushforward_indicator_maximalCompact _ (b.ιT_ext _ _).2.1
    · rfl
  · obtain ⟨u, ι, e⟩ := l1 y
    exact g3 u y ι e fun h => hy ((x0 u y ι e).2 h)
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsTotallyComplex L] [Algebra F L]
  [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
structure Cx (σ : L ≃ₐ[F] L) (m n : ℕ) (wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n) (c : ℝ) (sF : L2Setting F n ((m + 1) * c)) (sL : L2Setting L n c)
    (I : sL.π.E ≃ₗᵢ[ℂ] sL.π.E) (τ : Cusp F (Fin n)) (v : Pl F) (t : SimpleSupercuspidalType v n) (S₀ : Finset (Pl F)) (α : Pl F → Fin n → ℂ)
    (J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (Φ : Pl F → ∀ x : Pl L, GLv (Fin n) x → ℂ)
    (V : ∀ x : Pl L, Subgroup (GLv (Fin n) x)) (A : ArchimedeanGL₄ L n → ℂ) (B : ArchimedeanGL₄ F n → ℂ) (gl : ∀ x : Pl L, GLv (Fin n) x → ℂ)
    (X₀ : Finset (Pl L)) (wv : Pl F → Pl L) (tF : Cusp F (Fin n) → ℂ) (tL : Cusp L (Fin n) → ℂ) (C₁ : ℂ) : Prop where
  pr : m = 1
  fr : Module.finrank F L = m + 1
  ord : orderOf σ = m + 1
  hW : IsArchimedeanInclusion wI
  hI : sL.IsGaloisIntertwiner₂ σ.toRingEquiv I
  hn : 0 < n
  hc : 0 < c
  hS : UnitaryWhittaker.R.SmoothSpectralSide
  hAd : UnitaryWhittaker.R.SmoothTestFunctionsAdmissible
  hE : UnitaryWhittaker.R.TraceCuspidalExpansion
  hD : QuadraticPlaceDictionary
  hX : QuadraticSeparationExpansion
  at' : TotallyRealFunctoriality.Atom
  gxF : UnitaryWhittaker.R.SphericalComponentProperties F
  gxL : UnitaryWhittaker.R.SphericalComponentProperties L
  l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι
  l5 : ∀ (x : Pl L) (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι → Unram L u →
    SymplecticTransfer.qv x = if Splits L u then SymplecticTransfer.qv u else SymplecticTransfer.qv u ^ (m + 1)
  hτ : Triv ((m + 1) * c) τ
  hl : ∃ l, t.In (τ.loc v) l
  hv : v ∈ S₀
  hα : ∀ u ∉ S₀, Unram L u ∧ HeckeM (τ.loc u) (α u) ∧ ∀ i j, ‖α u i‖ < SymplecticTransfer.qv u * ‖α u j‖
  lv : Lev σ m τ.loc t S₀ J Φ V
  hA : SmI A
  hB : SmI B
  om : OrbitalIntegralsMatch (wI) (θM σ n) (m + 1) (mI F n) (mI L n) IsRegularSemisimpleArchimedean 1 A B
  g1 : ∀ u x (ι : Fv F u ≃+* Fv L x), IsExt ι.toRingHom → u ∈ S₀ → Splits L u → gl x = pf ι (gf J v t u)
  g2 : ∀ u x (ι : Fv F u →+* Fv L x), IsExt ι → u ∈ S₀ → ¬ Splits L u → gl x = Φ u x
  g3 : ∀ u x (ι : Fv F u →+* Fv L x), IsExt ι → u ∉ S₀ → gl x = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1
  x0 : ∀ u x (ι : Fv F u →+* Fv L x), IsExt ι → (x ∈ X₀ ↔ u ∈ S₀)
  w0 : ∀ u x (ι : Fv F u →+* Fv L x), ¬ Splits L u → IsExt ι → x = wv u
  hF : ∀ τ', Triv ((m + 1) * c) τ' → HasTr (sF.p τ' * (1 * sF.R (QuadraticTensorTestFunction S₀ B (gf J v t))) * sF.p τ') (tF τ')
  hL : ∀ P, Triv c P → HasTr (sL.p P * (cl I * sL.R (QuadraticTensorTestFunction X₀ A gl)) * sL.p P) (tL P)
  smF : Summable fun τ' => ‖tF τ'‖
  smL : Summable fun P => ‖tL P‖
  im : ∀ τ', (tF τ').im = 0
  tri : BaseChangeTraceIdentity σ m n wI sF sL I C₁
variable {c : ℝ} {sF : L2Setting F n ((m + 1) * c)} {sL : L2Setting L n c} {I : sL.π.E ≃ₗᵢ[ℂ] sL.π.E} {τ : Cusp F (Fin n)} {v : Pl F}
  {t : SimpleSupercuspidalType v n} {S₀ : Finset (Pl F)} {α : Pl F → Fin n → ℂ} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)}
  {Φ : Pl F → ∀ x : Pl L, GLv (Fin n) x → ℂ} {V : ∀ x : Pl L, Subgroup (GLv (Fin n) x)} {A : ArchimedeanGL₄ L n → ℂ} {B : ArchimedeanGL₄ F n → ℂ}
  {gl : ∀ x : Pl L, GLv (Fin n) x → ℂ} {X₀ : Finset (Pl L)} {wv : Pl F → Pl L} {tF : Cusp F (Fin n) → ℂ}
  {tL : Cusp L (Fin n) → ℂ} {C₁ : ℂ} {T N : Finset (Pl F)} (x : Cx σ m n wI c sF sL I τ v t S₀ α J Φ V A B gl X₀ wv tF tL C₁)
include x
theorem Cx.baseLocalFunction_of_notMem {u : Pl F} (h : u ∉ S₀) : gf J v t u = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup u (Fin n)) 1 := by
  rw [baseLocalFunction_of_ne fun e : u = v => h (e ▸ x.hv), x.lv.K u h]
theorem Cx.eqF (hv : v ∈ T) (sub : S₀ ⊆ T ∪ N) (dj : Disjoint T N) :
    ProductTestFunction₃ (wF T N) B (fF J ⟨v, hv⟩ t 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1) = QuadraticTensorTestFunction S₀ B (gf J v t) :=
  base_tensorFunction_zero_eq x.hv x.lv.K hv sub dj
theorem Cx.eqL (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (sub : S₀ ⊆ T ∪ N) (sp : ∀ u ∈ T, Splits L u)
    (hw : Function.Injective (quadraticPlacesAbove b)) (rg : ∀ y, y ∈ Set.range (quadraticPlacesAbove b) ↔ y ∈ b.SL) :
    ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b J ⟨v, hv⟩ t 0 fun u => gl (b.w u)) = QuadraticTensorTestFunction X₀ A gl :=
  ext_tensorFunction_zero_eq x.hv x.lv.K x.l1 x.g1 x.g3 x.x0 hv b sub sp hw rg
end
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsTotallyComplex L] [Algebra F L]
  [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
variable {c : ℝ} {sF : L2Setting F n ((m + 1) * c)} {sL : L2Setting L n c} {I : sL.π.E ≃ₗᵢ[ℂ] sL.π.E} {τ : Cusp F (Fin n)} {v : Pl F}
  {t : SimpleSupercuspidalType v n} {S₀ : Finset (Pl F)} {α : Pl F → Fin n → ℂ} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)}
  {Φ : Pl F → ∀ x : Pl L, GLv (Fin n) x → ℂ} {V : ∀ x : Pl L, Subgroup (GLv (Fin n) x)} {A : ArchimedeanGL₄ L n → ℂ} {B : ArchimedeanGL₄ F n → ℂ}
  {gl : ∀ x : Pl L, GLv (Fin n) x → ℂ} {X₀ : Finset (Pl L)} {wv : Pl F → Pl L} {tF : Cusp F (Fin n) → ℂ}
  {tL : Cusp L (Fin n) → ℂ} {C₁ : ℂ} {T N : Finset (Pl F)}

theorem ite_eq' {p q : Prop} {dp : Decidable p} {dq : Decidable q} (h : p ↔ q) (a b : ℂ) : (if p then a else b) = if q then a else b := by
  by_cases x : p
  · rw [if_pos x, if_pos (h.1 x)]
  · rw [if_neg x, if_neg fun y => x (h.2 y)]
theorem hs_of {ι : Type} {f g : ι → ℂ} {a b : ℂ} (h : HasSum f a) (e : ∀ i, g i = f i) (e' : b = a) : HasSum g b := by
  rw [funext e, e']; exact h
structure QuadraticPlaceChoice (x : Cx σ m n wI c sF sL I τ v t S₀ α J Φ V A B gl X₀ wv tF tL C₁) (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI)
    (HF : Cusp F (Fin n) → Prop) (HL : Cusp L (Fin n) → Prop) (lF aF : Cusp F (Fin n) → ℂ)
    (lL : Cusp L (Fin n) → Fin (m + 1) → ℂ) (aL : Cusp L (Fin n) → ℂ) : Prop where
  sub : S₀ ⊆ T ∪ N
  sp : ∀ u ∈ T, Splits L u
  ns : ∀ u ∈ N, ¬ Splits L u
  hw : Function.Injective (quadraticPlacesAbove b)
  rg : ∀ y, y ∈ Set.range (quadraticPlacesAbove b) ↔ y ∈ b.SL
  hθ : ∀ (u : N) (g : GLv (Fin n) (b.w u)), (b.le u).θ n g = cp (b.w u) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL (b.w u) g)).2
  H0 : HF τ
  H1 : ∀ τ', Triv ((m + 1) * c) τ' → HF τ' → ∀ u : T, u ≠ ⟨v, hv⟩ → IsIsomorphicRep (τ.loc u.1) (τ'.loc u.1)
  H2 : ∀ P, Triv c P → HL P → ∀ k (u : T), u ≠ ⟨v, hv⟩ → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))
  H3 : ∀ (φ : GA L (Fin n) → ℂ) (f : GA F (Fin n) → ℂ) (C : ℂ) (xF : Cusp F (Fin n) → ℂ) (xL : Cusp L (Fin n) → ℂ),
    (∀ g : QuadraticLocalGLProduct n T, g ⟨v, hv⟩ = 1 → ∃ x, HasTr (sL.π.L (quadraticSplitFactorEmbedding b 0 g) * (cl I * sL.R φ)) (C * x) ∧
      HasTr (sF.π.L (j0 b g) * sF.R f) x) →
    (∀ τ', Triv ((m + 1) * c) τ' → HasTr (sF.p τ' * sF.R f * sF.p τ') (xF τ')) →
    (∀ P, Triv c P → HasTr (sL.p P * (cl I * sL.R φ) * sL.p P) (xL P)) →
    ∃ y, HasSum (fun P => if Triv c P ∧ HL P then xL P else 0) (C * y) ∧
      HasSum (fun τ' => if Triv ((m + 1) * c) τ' ∧ HF τ' then xF τ' else 0) y
  f3 : ∀ τ', Triv ((m + 1) * c) τ' → (∃ l, t.In (τ'.loc v) l) → t.In (τ'.loc v) (lF τ') ∧
      ∀ z f, IsAdmissibleLocalChoice (PlacesOutside N S₀) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f →
        HasTr (sF.p τ' * (1 * sF.R (ProductTestFunction₃ (wF T N) B (fF J ⟨v, hv⟩ t z f))) * sF.p τ')
          (lF τ' ^ z * (aF τ' * ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (τ'.loc u.1) (f u)))
  g3 : ∀ P, Triv c P → (∀ k, ∃ l, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) l) →
      (∀ k, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) (lL P k)) ∧
      ∀ κ f, IsAdmissibleLocalChoice (PlacesOutside N S₀) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) (fun u => gl (b.w u)) f →
        HasTr (sL.p P * (cl I * sL.R (ProductTestFunction₃ (quadraticPlacesAbove b) A (fL b J ⟨v, hv⟩ t κ f))) * sL.p P)
          ((∏ k, lL P k ^ κ k) * (aL P * ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (P.loc (b.w u)) (f u)))
def rF (c' : ℝ) (t : SimpleSupercuspidalType v n) (HF : Cusp F (Fin n) → Prop) (τ' : Cusp F (Fin n)) : Prop :=
  (Triv c' τ' ∧ ∃ l, t.In (τ'.loc v) l) ∧ HF τ'
def rL (c : ℝ) (t : SimpleSupercuspidalType v n) (hv : v ∈ T) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (HL : Cusp L (Fin n) → Prop) (P : Cusp L (Fin n)) : Prop :=
  (Triv c P ∧ ∀ k, ∃ l, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) l) ∧ HL P
def MLf (r : Cusp L (Fin n) → Prop) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (P : Cusp L (Fin n)) (u : N) : Multiset (Fin n → ℂ) :=
  if r P then MM (P.loc (b.w u)) else 0
def MFf (r : Cusp F (Fin n) → Prop) (m : ℕ) (P : Cusp F (Fin n)) (u : N) : Multiset (Fin n → ℂ) :=
  if r P then (MM (P.loc u.1)).map fun α i => α i ^ (m + 1) else 0
variable (x : Cx σ m n wI c sF sL I τ v t S₀ α J Φ V A B gl X₀ wv tF tL C₁) {hv : v ∈ T} {b : QuadraticBaseChangeDatum₂ σ m n T N wI}
  {HF : Cusp F (Fin n) → Prop} {HL : Cusp L (Fin n) → Prop} {lF aF : Cusp F (Fin n) → ℂ}
  {lL : Cusp L (Fin n) → Fin (m + 1) → ℂ} {aL : Cusp L (Fin n) → ℂ}
include x
theorem Cx.dj (ns : ∀ u ∈ N, ¬ Splits L u) (sp : ∀ u ∈ T, Splits L u) : Disjoint T N :=
  Finset.disjoint_left.2 fun u a b => ns u b (sp u a)
theorem Cx.qq (ns : ∀ u ∈ N, ¬ Splits L u) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) {u : N} (h : u ∈ PlacesOutside N S₀) :
    SymplecticTransfer.qv (b.w u) = SymplecticTransfer.qv u.1 ^ (m + 1) := by
  rw [x.l5 _ _ _ (b.le_ext u) (x.hα _ (mem_placesOutside.1 h)).1, if_neg (ns _ u.2)]
theorem Cx.extLocalFunction_locallyConstant_compactSupport (ns : ∀ u ∈ N, ¬ Splits L u) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (u : N) : IsLocallyConstantCompactSupport₂ (gl (b.w u)) := by
  by_cases h : u.1 ∈ S₀
  · rw [x.g2 _ _ _ (b.le_ext u) h (ns _ u.2)]; exact x.lv.lcc _ _
  · rw [x.g3 _ _ _ (b.le_ext u) h]; exact doubleCoset_locConstCompact (coK _) _
theorem Cx.ident (y : QuadraticPlaceChoice x hv b HF HL lF aF lL aL) (κ : Fin (m + 1) → ℤ) (cop : IsCoprime (∑ k, κ k) n) (a : N → Fin n → ℤ)
    (ha : ∀ u ∈ PlacesOutside N S₀, StrictAnti (a u)) : ∃ s,
    HasSum (fun P => (if rL c t hv b HL P then (∏ k, lL P k ^ κ k) * aL P else 0) *
      ∏ u ∈ PlacesOutside N S₀, chS (MLf (rL c t hv b HL) b P u) (a u))
      (C₁ * (∏ u : T, ((mv n u.1).real (if u.1 = v then (Function.update J v t.J u.1 : Set _) else J u.1) / kv n u.1 : ℝ) ^ m) *
          (∏ u : N, (kv n u.1 / kv n (b.w u) : ℝ)) * s) ∧
    HasSum (fun τ' => (if rF ((m + 1) * c) t HF τ' then lF τ' ^ (∑ k, κ k) * aF τ' else 0) *
      ∏ u ∈ PlacesOutside N S₀, chS (MFf (rF ((m + 1) * c) t HF) m τ' u) (a u)) s := by
  have hc := x.hc
  have hn := x.hn
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  have ns := y.ns
  have dj := x.dj ns y.sp
  have ok : Ok L T N := ⟨y.sp, ns, fun u h => (x.hα u fun z => h (y.sub z)).1⟩
  have hwF : Function.Injective (wF T N) := Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
    fun a b e => Finset.disjoint_left.1 dj a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  let φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ := fun u =>
    if u ∈ PlacesOutside N S₀ then doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw _ n) (SymplecticTransfer.tμ n _ (a u)) else gl (b.w u)
  let f : ∀ u : N, GLv (Fin n) u.1 → ℂ := fun u =>
    if u ∈ PlacesOutside N S₀ then doubleCosetIndicator₄ (AutomorphicRepresentationsGL.Iw _ n) (SymplecticTransfer.tμ n _ fun i => (m + 1 : ℕ) * a u i) else doubleCosetIndicator₄ (J u.1) 1
  let r : N → ℂ := fun u => if u ∈ PlacesOutside N S₀ then
    ((mv n (b.w u)).real (AutomorphicRepresentationsGL.Iw (b.w u) n) / (mv n u.1).real (AutomorphicRepresentationsGL.Iw u.1 n) : ℝ) else 1
  have cφ : IsAdmissibleLocalChoice (PlacesOutside N S₀) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) (fun u => gl (b.w u)) φ :=
    ⟨fun u => by by_cases z : u ∈ PlacesOutside N S₀ <;> simp only [φ, z, if_true, if_false]; exacts [doubleCoset_locConstCompact (coI _) _, x.extLocalFunction_locallyConstant_compactSupport ns b u],
      fun u z => if_neg z, fun u z => by simp only [φ, z, if_true]; exact doubleCosetIndicator_biInvariant _⟩
  have cf : IsAdmissibleLocalChoice (PlacesOutside N S₀) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) f :=
    ⟨fun u => by
      by_cases z : u ∈ PlacesOutside N S₀ <;> simp only [f, z, if_true, if_false]; exacts [doubleCoset_locConstCompact (coI _) _, doubleCoset_locConstCompact (x.lv.co _) _],
      fun u z => if_neg z, fun u z => by simp only [f, z, if_true]; exact doubleCosetIndicator_biInvariant _⟩
  have tri := x.tri T N b ⟨v, hv⟩ t J A B ok x.lv.co x.hA x.hB x.om κ φ f r cop fun u => ⟨cφ.1 u, cf.1 u, by
    by_cases z : u ∈ PlacesOutside N S₀ <;> simp only [φ, f, r, z, if_true, if_false]
    · exact (Elem_holds F L _ _ _ (b.le u) n _ _ hn m.succ_pos inferInstance inferInstance (x.qq ns b z)).2 _ (ha u z)
    · have z' := not_not.1 fun w => z (mem_placesOutside.2 w)
      rw [x.g2 _ _ _ (b.le_ext u) z' (ns _ u.2)]
      exact x.lv.mt _ z' (ns _ u.2) _ _ (b.le_ext u) (y.hθ u)⟩
  have LT := loct_holds₂ F L n _ _ (b.ιT ⟨v, hv⟩ 0) (b.ιT_ext ⟨v, hv⟩ 0).2.1
  have lL' : ∀ p : (Fin (m + 1) × T) ⊕ N, IsLocallyConstantCompactSupport₂ (fL b J ⟨v, hv⟩ t κ φ p) := by
    rintro (p | u)
    · exact ((loct_holds₂ F L n _ _ (b.ιT p.2 p.1) (b.ιT_ext p.2 p.1).2.1).1 _).1 (lcc_fT hn x.lv.co _ _)
    · exact cφ.1 u
  have adL := (x.hAd L n c sL hn hc).2 _ (quadraticPlacesAbove b) A y.hw x.hA _ lL'
    ⟨.inl (0, ⟨v, hv⟩), (LT.1 _).2 (lcc_fT hn x.lv.co _ _) (cuspLoc_fT hn _)⟩
  have adF := (x.hAd F n _ sF hn hc').2 _ (wF T N) B hwF x.hB (fF J ⟨v, hv⟩ t (∑ k, κ k) f) (by
    rintro (u | u)
    exacts [lcc_fT hn x.lv.co _ u, cf.1 u]) ⟨.inl ⟨v, hv⟩, cuspLoc_fT hn _⟩
  obtain ⟨x₁, h₁⟩ := trc sL hn hc adL (cl I)
  obtain ⟨x₂, h₂⟩ := trc sF hn hc' adF 1
  rw [one_mul] at h₂
  obtain ⟨t₁, e₁, -⟩ := x.hE L n c sL hn hc _ _ h₁
  obtain ⟨t₂, e₂, -⟩ := x.hE F n _ sF hn hc' _ _ h₂
  obtain ⟨s, s1, s2⟩ := y.H3 _ _ _ _ _ tri e₂ e₁
  let vL : Cusp L (Fin n) → ℂ := fun P => (∏ k, lL P k ^ κ k) * (aL P * ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (P.loc (b.w u)) (φ u))
  let vF : Cusp F (Fin n) → ℂ := fun P => lF P ^ (∑ k, κ k) * (aF P * ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (P.loc u.1) (f u))
  have tL1 := tr_if sL (t := t₁) (val := vL)
    (fun P => Triv c P ∧ ∀ k, ∃ l, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) l) HL (fun P z => z.1) e₁
    (fun P z => (y.g3 P z.1 z.2).2 κ φ cφ) fun P tr z =>
      p_zero sL _ (ext_tensorFunction_acts_zero x.hS loct_holds₂ sL hn hc b x.lv.co y.hw x.hA tr (fun w => z ⟨tr, w⟩) κ φ cφ.1)
  have tF1 := tr_if sF (t := t₂) (val := vF)
    (fun P => Triv _ P ∧ ∃ l, t.In (P.loc v) l) HF (fun P z => z.1) e₂
    (fun P z => by simpa only [one_mul] using (y.f3 P z.1 z.2).2 _ f cf) fun P tr z => by
      simpa only [one_mul] using p_zero sF 1 (base_tensorFunction_acts_zero x.hS sF hn hc' dj x.lv.co x.hB tr (fun w => z ⟨tr, w⟩) _ f cf.1)
  have tL2 : (fun P => if Triv c P ∧ HL P then t₁ P else 0) = fun P => if rL c t hv b HL P then vL P else 0 :=
    funext fun P => (tL1 P).trans (ite_eq' Iff.rfl _ _)
  have tF2 : (fun P => if Triv ((m + 1) * c) P ∧ HF P then t₂ P else 0) = fun P => if rF ((m + 1) * c) t HF P then vF P else 0 :=
    funext fun P => (tF1 P).trans (ite_eq' Iff.rfl _ _)
  rw [tL2] at s1
  rw [tF2] at s2
  let ω : N → ℂ := fun u => (mv n (b.w u)).real (AutomorphicRepresentationsGL.Iw (b.w u) n) * (SymplecticTransfer.qv (b.w u) : ℂ) ^ (∑ i, AutomorphicRepresentationsGL.rhoB n i * a u i)
  have ω0 : ∏ u ∈ PlacesOutside N S₀, ω u ≠ 0 := Finset.prod_ne_zero_iff.2 fun u _ =>
    mul_ne_zero (by exact_mod_cast (vol_pos _).ne') (by simp [(SymplecticTransfer.residueCard_pos₃ _).ne'])
  have rr : ∏ u, r u = ∏ u ∈ PlacesOutside N S₀, r u :=
    (Finset.prod_subset (Finset.subset_univ _) fun u _ z => if_neg z).symm
  have cL : ∀ P, rL c t hv b HL P → ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (P.loc (b.w u)) (φ u) =
      (∏ u ∈ PlacesOutside N S₀, ω u) * ∏ u ∈ PlacesOutside N S₀, chS (MLf (rL c t hv b HL) b P u) (a u) := fun P h => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u z => ?_
    simp only [φ, z, if_true, MLf, if_pos h]
    exact (quadratic_exponentMultiset_spec hn (good sL hn hc h.1.1 _)).2.1 _ (ha u z)
  have cF : ∀ P, rF ((m + 1) * c) t HF P → (∏ u ∈ PlacesOutside N S₀, r u) * ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (P.loc u.1) (f u) =
      (∏ u ∈ PlacesOutside N S₀, ω u) * ∏ u ∈ PlacesOutside N S₀, chS (MFf (rF ((m + 1) * c) t HF) m P u) (a u) := fun P h => by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u z => ?_
    simp only [f, r, z, if_true, ω, MFf, if_pos h]
    rw [(quadratic_exponentMultiset_spec hn (good sF hn hc' h.1.1 _)).2.1 _ (fun i j w => mul_lt_mul_of_pos_left (ha u z w) (by positivity)), characterSum_mul_eq_map_pow,
      q_pow (x.qq ns b z)]
    have : ((mv n u.1).real (AutomorphicRepresentationsGL.Iw u.1 n) : ℂ) ≠ 0 := by exact_mod_cast (vol_pos _).ne'
    push_cast; field_simp
  refine ⟨(∏ u ∈ PlacesOutside N S₀, ω u)⁻¹ * ((∏ u ∈ PlacesOutside N S₀, r u) * s), ?_, ?_⟩
  · refine hs_of (s1.mul_left (∏ u ∈ PlacesOutside N S₀, ω u)⁻¹) (fun P => ?_) ?_
    · by_cases h : rL c t hv b HL P
      · simp only [if_pos h, vL, cL P h]
        field_simp
      · simp only [if_neg h, zero_mul, mul_zero]
    · rw [rr]; ring
  · refine hs_of ((s2.mul_left (∏ u ∈ PlacesOutside N S₀, r u)).mul_left (∏ u ∈ PlacesOutside N S₀, ω u)⁻¹) (fun P => ?_) rfl
    · by_cases h : rF ((m + 1) * c) t HF P
      · have := cF P h
        simp only [if_pos h, vF]
        rw [show (∏ u ∈ PlacesOutside N S₀, r u) * (lF P ^ (∑ k, κ k) * (aF P * ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (P.loc u.1) (f u))) =
          lF P ^ (∑ k, κ k) * aF P * ((∏ u ∈ PlacesOutside N S₀, r u) * ∏ u ∈ PlacesOutside N S₀, trR (mv n _) (P.loc u.1) (f u)) by ring, this]
        field_simp
      · simp only [if_neg h, zero_mul, mul_zero]
end
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
theorem iwahori_biInvariant_integralIndicator {w : Pl K} : BiInv (AutomorphicRepresentationsGL.Iw w n) (doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup w (Fin n)) 1) := fun k hk => doubleCosetIndicator_biInvariant 1 k (iwahoriSubgroup_le_integralGL w hk)
theorem gd1 (s : L2Setting K n c) (hn : 0 < n) (hc : 0 < c) {P : Cusp K (Fin n)} (h : Triv c P) (w : Pl K) {z : Fin n → ℂ}
    (hz : HeckeM (P.loc w) z) (hb : ∀ i, ‖z i‖ ^ 2 < SymplecticTransfer.qv w ∧ ‖(z i)⁻¹‖ ^ 2 < SymplecticTransfer.qv w) :
    MM (P.loc w) = TotallyRealFunctoriality.permutationOrbit z ∧ (∀ i, z i ≠ 0) ∧ ∀ i, ‖z i‖ ≤ SymplecticTransfer.qv w ∧ ‖(z i)⁻¹‖ ≤ SymplecticTransfer.qv w := by
  have z0 : ∀ i, z i ≠ 0 := fun i => by
    obtain ⟨-, y, -, hy⟩ := hz
    rw [hy]; exact BaseChangeLocalConclusion.cpow_ne (SymplecticTransfer.residueCard_pos₃ w) _
  have q1 := (SymplecticTransfer.one_lt_residueCard₇ w).le
  exact ⟨(quadratic_exponentMultiset_spec hn (good s hn hc h w)).2.2.1 z hz (BaseChangeLocalConclusion.isUnlinkedParameter_of_norm_lt (SymplecticTransfer.residueCard_pos₃ w) (norm_lt_mul_norm_of_sq_lt hb z0 (SymplecticTransfer.residueCard_pos₃ w))), z0,
    fun i => ⟨le_of_sq (hb i).1 (norm_nonneg _) q1, le_of_sq (hb i).2 (norm_nonneg _) q1⟩⟩
theorem ng1 (s : L2Setting K n c) (hn : 0 < n) (hc : 0 < c) {P : Cusp K (Fin n)} (h : Triv c P) (w : Pl K) (hs : ¬ (P.loc w).Sph) :
    ∀ α ∈ MM (P.loc w), ¬ IsUnlinkedParameter (SymplecticTransfer.qv w) α := fun α m u =>
  hs ((quadratic_exponentMultiset_spec hn (good s hn hc h w)).2.2.2 α m u).1
theorem bd1 {x : ℂ} {Q R : ℝ} (h1 : ‖x‖ ≤ Q) (h2 : ‖x⁻¹‖ ≤ Q) (h0 : x ≠ 0) (hQ : Q ≤ R) (R0 : 0 < R) : R⁻¹ ≤ ‖x‖ ∧ ‖x‖ ≤ R := by
  refine ⟨?_, h1.trans hQ⟩
  have p : 0 < ‖x‖ := norm_pos_iff.2 h0
  rw [norm_inv] at h2
  exact (inv_le_comm₀ p R0).1 (h2.trans hQ)
theorem unlinked_of_unlinked_pow {q : ℝ} {α : Fin n → ℂ} {d : ℕ} (h : IsUnlinkedParameter (q ^ d) fun i => α i ^ d) : IsUnlinkedParameter q α := fun i j e =>
  h i j (by beta_reduce; rw [e, mul_pow]; push_cast; rfl)
theorem co_pos {u : Pl K} {U : Subgroup (GLv (Fin n) u)} (h : IsCompactOpenSubgroup₄ U) : 0 < (mv n u).real U :=
  ENNReal.toReal_pos (h.1.measure_pos _ ⟨1, Subgroup.one_mem _⟩).ne' h.2.measure_lt_top.ne
end
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsTotallyComplex L] [Algebra F L]
  [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
variable {c : ℝ} {sF : L2Setting F n ((m + 1) * c)} {sL : L2Setting L n c} {I : sL.π.E ≃ₗᵢ[ℂ] sL.π.E} {τ : Cusp F (Fin n)} {v : Pl F}
  {t : SimpleSupercuspidalType v n} {S₀ : Finset (Pl F)} {α : Pl F → Fin n → ℂ} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)}
  {Φ : Pl F → ∀ x : Pl L, GLv (Fin n) x → ℂ} {V : ∀ x : Pl L, Subgroup (GLv (Fin n) x)} {A : ArchimedeanGL₄ L n → ℂ} {B : ArchimedeanGL₄ F n → ℂ}
  {gl : ∀ x : Pl L, GLv (Fin n) x → ℂ} {X₀ : Finset (Pl L)} {wv : Pl F → Pl L} {tF : Cusp F (Fin n) → ℂ}
  {tL : Cusp L (Fin n) → ℂ} {C₁ : ℂ} {T N : Finset (Pl F)}

variable (x : Cx σ m n wI c sF sL I τ v t S₀ α J Φ V A B gl X₀ wv tF tL C₁) {hv : v ∈ T} {b : QuadraticBaseChangeDatum₂ σ m n T N wI}
  {HF : Cusp F (Fin n) → Prop} {HL : Cusp L (Fin n) → Prop} {lF aF : Cusp F (Fin n) → ℂ}
  {lL : Cusp L (Fin n) → Fin (m + 1) → ℂ} {aL : Cusp L (Fin n) → ℂ}
include x
theorem Cx.norm_baseEigenvalue_eq_one (y : QuadraticPlaceChoice x hv b HF HL lF aF lL aL) {P} (h : rF ((m + 1) * c) t HF P) : ‖lF P‖ = 1 := by
  have hc' : 0 < ((m : ℝ) + 1) * c := by have := x.hc; positivity
  obtain ⟨z, z0, -, e⟩ := (y.f3 P h.1.1 h.1.2).1
  exact l_norm sF x.hn hc' h.1.1 _ z0 e
theorem Cx.norm_extEigenvalue_eq_one (y : QuadraticPlaceChoice x hv b HF HL lF aF lL aL) {P} (h : rL c t hv b HL P) (k) : ‖lL P k‖ = 1 := by
  obtain ⟨z, z0, -, e⟩ := (y.g3 P h.1.1 h.1.2).1 k
  exact l_norm sL x.hn x.hc h.1.1 _ z0 e
theorem Cx.base_trace_eq_mul_prod_volume (y : QuadraticPlaceChoice x hv b HF HL lF aF lL aL) {P} (h : rF ((m + 1) * c) t HF P)
    (sph : ∀ u ∈ PlacesOutside N S₀, (P.loc u.1).Sph) : tF P = aF P * ∏ u ∈ PlacesOutside N S₀, ((kv n u.1 : ℝ) : ℂ) := by
  have hc' : 0 < ((m : ℝ) + 1) * c := by have := x.hc; positivity
  have cf : IsAdmissibleLocalChoice (PlacesOutside N S₀) (fun u => AutomorphicRepresentationsGL.Iw u.1 n) (fun u => doubleCosetIndicator₄ (J u.1) 1) (fun u => doubleCosetIndicator₄ (J u.1) 1) :=
    ⟨fun u => doubleCoset_locConstCompact (x.lv.co _) _, fun u _ => rfl, fun u hu => by
      beta_reduce; rw [x.lv.K _ (mem_placesOutside.1 hu)]; exact iwahori_biInvariant_integralIndicator⟩
  have h1 := (y.f3 P h.1.1 h.1.2).2 0 _ cf
  rw [x.eqF hv y.sub (x.dj y.ns y.sp)] at h1
  rw [(traceCalculus_holds _).1 _ _ _ (x.hF P h.1.1) h1, zpow_zero, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  obtain ⟨z, -, -, -, fr⟩ := x.gxF n P u.1 x.hn (BaseChangeLocalConclusion.unit_of_triv hc'.ne' h.1.1) (sph u hu)
  rw [x.lv.K _ (mem_placesOutside.1 hu)]
  exact tr_K (good sF x.hn hc' h.1.1 _) fr
theorem Cx.ext_trace_eq_mul_prod_volume (y : QuadraticPlaceChoice x hv b HF HL lF aF lL aL) {P} (h : rL c t hv b HL P)
    (sph : ∀ u ∈ PlacesOutside N S₀, (P.loc (b.w u)).Sph) : tL P = aL P * ∏ u ∈ PlacesOutside N S₀, ((kv n (b.w u) : ℝ) : ℂ) := by
  have E : ∀ u ∈ PlacesOutside N S₀, gl (b.w u) = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup (b.w u) (Fin n)) 1 := fun u hu =>
    x.g3 _ _ _ (b.le_ext u) (mem_placesOutside.1 hu)
  have cf : IsAdmissibleLocalChoice (PlacesOutside N S₀) (fun u => AutomorphicRepresentationsGL.Iw (b.w u) n) (fun u => gl (b.w u)) (fun u => gl (b.w u)) :=
    ⟨x.extLocalFunction_locallyConstant_compactSupport y.ns b, fun u _ => rfl, fun u hu => by beta_reduce; rw [E u hu]; exact iwahori_biInvariant_integralIndicator⟩
  have h1 := (y.g3 P h.1.1 h.1.2).2 0 _ cf
  rw [x.eqL hv b y.sub y.sp y.hw y.rg] at h1
  rw [(traceCalculus_holds _).1 _ _ _ (x.hL P h.1.1) h1]
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun u hu => ?_
  obtain ⟨z, -, -, -, fr⟩ := x.gxL n P (b.w u) x.hn (BaseChangeLocalConclusion.unit_of_triv x.hc.ne' h.1.1) (sph u hu)
  rw [E u hu]
  exact tr_K (good sL x.hn x.hc h.1.1 _) fr
omit x
def vv (J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (v : Pl F) (t : SimpleSupercuspidalType v n) (m : ℕ) (u : Pl F) : ℝ :=
  ((mv n u).real (if u = v then (Function.update J v t.J u : Set _) else J u) / kv n u) ^ m
def C₂ (C₁ : ℂ) (S₀ : Finset (Pl F)) (J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)) (t : SimpleSupercuspidalType v n) (m : ℕ) (wv : Pl F → Pl L) : ℂ :=
  C₁ * ((∏ u ∈ S₀.filter (Splits L), vv J v t m u : ℝ) : ℂ) *
    ((∏ u ∈ S₀.filter (fun u => ¬ Splits L u), kv n u / kv n (wv u) : ℝ) : ℂ)
include x
theorem Cx.cT (sub : S₀ ⊆ T ∪ N) (sp : ∀ u ∈ T, Splits L u) (ns : ∀ u ∈ N, ¬ Splits L u) :
    (∏ u : T, ((mv n u.1).real (if u.1 = v then (Function.update J v t.J u.1 : Set _) else J u.1) / kv n u.1 : ℝ) ^ m) =
      ∏ u ∈ S₀.filter (Splits L), vv J v t m u := by
  refine (Finset.prod_coe_sort T (vv J v t m)).trans (Finset.prod_subset (fun u hu => ?_) fun u hu hu' => ?_).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    exact (Finset.mem_union.1 (sub h1)).resolve_right fun z => ns u z h2
  · have : u ∉ S₀ := fun z => hu' (Finset.mem_filter.2 ⟨z, sp u hu⟩)
    have e : u ≠ v := fun e => this (e ▸ x.hv)
    rw [vv, if_neg e, x.lv.K u this]
    exact (by rw [show (mv n u).real (SymplecticTransfer.IntegralGLSubgroup u (Fin n) : Set _) = kv n u from rfl, div_self (integralSubgroupVolume_pos u).ne', one_pow])
theorem Cx.cN (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (sub : S₀ ⊆ T ∪ N) (sp : ∀ u ∈ T, Splits L u) (ns : ∀ u ∈ N, ¬ Splits L u) :
    (∏ u : N, (kv n u.1 / kv n (b.w u) : ℝ)) = (∏ u ∈ S₀.filter (fun u => ¬ Splits L u), kv n u / kv n (wv u)) *
      ∏ u ∈ PlacesOutside N S₀, kv n u.1 / kv n (b.w u) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : N => u.1 ∈ S₀)]
  congr 1
  refine Finset.prod_bij (fun u _ => u.1) (fun u hu => ?_) (fun a _ b _ e => Subtype.ext e) (fun u hu => ?_) fun u hu => ?_
  · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).2, ns _ u.2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    have : u ∈ N := (Finset.mem_union.1 (sub h1)).resolve_left fun z => h2 (sp u z)
    exact ⟨⟨u, this⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
  · rw [x.w0 _ _ _ (ns _ u.2) (b.le_ext u)]
end
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison

theorem orb_pow' {n : ℕ} {a b : Fin n → ℂ} (h : TotallyRealFunctoriality.permutationOrbit a = TotallyRealFunctoriality.permutationOrbit b) (d : ℕ) :
    TotallyRealFunctoriality.permutationOrbit (fun i => a i ^ d) = TotallyRealFunctoriality.permutationOrbit fun i => b i ^ d := by
  rw [← orb_pow, ← orb_pow, h]
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [IsTotallyComplex L] [Algebra F L]
  [IsGalois F L] {σ : L ≃ₐ[F] L} {m n : ℕ} {wI : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n}
variable {c : ℝ} {sF : L2Setting F n ((m + 1) * c)} {sL : L2Setting L n c} {I : sL.π.E ≃ₗᵢ[ℂ] sL.π.E} {τ : Cusp F (Fin n)} {v : Pl F}
  {t : SimpleSupercuspidalType v n} {S₀ : Finset (Pl F)} {α : Pl F → Fin n → ℂ} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)}
  {Φ : Pl F → ∀ x : Pl L, GLv (Fin n) x → ℂ} {V : ∀ x : Pl L, Subgroup (GLv (Fin n) x)} {A : ArchimedeanGL₄ L n → ℂ} {B : ArchimedeanGL₄ F n → ℂ}
  {gl : ∀ x : Pl L, GLv (Fin n) x → ℂ} {X₀ : Finset (Pl L)} {wv : Pl F → Pl L} {tF : Cusp F (Fin n) → ℂ}
  {tL : Cusp L (Fin n) → ℂ} {C₁ : ℂ} {T N : Finset (Pl F)}

def isSphericalOutsideTop (S₀ : Finset (Pl F)) (r : Cusp L (Fin n) → Prop) (b : QuadraticBaseChangeDatum₂ σ m n T N wI) (P : Cusp L (Fin n)) : Prop :=
  ∀ u : PlacesOutside N S₀, r P ∧ (P.loc (b.w u.1)).Sph
def isSphericalOutsideBase (S₀ N : Finset (Pl F)) (r : Cusp F (Fin n) → Prop) (P : Cusp F (Fin n)) : Prop :=
  ∀ u : PlacesOutside N S₀, r P ∧ (P.loc u.1.1).Sph
variable (x : Cx σ m n wI c sF sL I τ v t S₀ α J Φ V A B gl X₀ wv tF tL C₁) {hv : v ∈ T} {b : QuadraticBaseChangeDatum₂ σ m n T N wI}
  {HF : Cusp F (Fin n) → Prop} {HL : Cusp L (Fin n) → Prop} {lF aF : Cusp F (Fin n) → ℂ}
  {lL : Cusp L (Fin n) → Fin (m + 1) → ℂ} {aL : Cusp L (Fin n) → ℂ}
include x
theorem Cx.fin (y : QuadraticPlaceChoice x hv b HF HL lF aF lL aL) (C0 : C₂ C₁ S₀ J t m wv ≠ 0) :
    ∃ (gF : Set (Cusp F (Fin n))) (gL : Set (Cusp L (Fin n))), τ ∈ gF ∧
    (∀ τ' ∈ gF, Triv ((m + 1) * c) τ' ∧ t.In (τ'.loc v) (lF τ') ∧ ‖lF τ'‖ = 1 ∧ (∀ u ∈ T, u ≠ v → IsIsomorphicRep (τ.loc u) (τ'.loc u)) ∧
      ∀ u ∈ N, u ∉ S₀ → ∃ β, HeckeM (τ'.loc u) β ∧ AutomorphicRepresentationsGL.ms (fun i => β i ^ (m + 1)) = AutomorphicRepresentationsGL.ms fun i => α u i ^ (m + 1)) ∧
    (∀ P ∈ gL, Triv c P ∧ (∀ k, t.In (pb (P.loc (b.wT ⟨v, hv⟩ k)) (b.ιT ⟨v, hv⟩ k)) (lL P k) ∧ ‖lL P k‖ = 1) ∧
      (∀ (u : T) k, u.1 ≠ v → IsIsomorphicRep (τ.loc u.1) (pb (P.loc (b.wT u k)) (b.ιT u k))) ∧
      ∀ u : N, u.1 ∉ S₀ → HeckeM (P.loc (b.w u)) fun i => α u.1 i ^ (m + 1)) ∧
    ∀ κ : Fin (m + 1) → ℤ, IsCoprime (∑ k, κ k) n → ∃ z,
      HasSum (fun P => if P ∈ gL then tL P * ∏ k, lL P k ^ κ k else 0) (C₂ C₁ S₀ J t m wv * z) ∧
      HasSum (fun τ' => if τ' ∈ gF then ((tF τ').re : ℂ) * lF τ' ^ ∑ k, κ k else 0) z := by
  have hc := x.hc
  have hn := x.hn
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  have ns := y.ns
  have sp := y.sp
  have hxL : ∀ (P : Cusp L (Fin n)) (u : N), ∃ z : Fin n → ℂ, Triv c P → (P.loc (b.w u)).Sph →
      HeckeM (P.loc (b.w u)) z ∧ (∀ i, ‖z i‖ ^ 2 < SymplecticTransfer.qv (b.w u) ∧ ‖(z i)⁻¹‖ ^ 2 < SymplecticTransfer.qv (b.w u)) ∧ TotallyRealFunctoriality.IsConjInvSymmetric z := fun P u => by
    by_cases h : Triv c P ∧ (P.loc (b.w u)).Sph
    · obtain ⟨z, z1, z2, z3, -⟩ := x.gxL n P (b.w u) hn (BaseChangeLocalConclusion.unit_of_triv hc.ne' h.1) h.2
      exact ⟨z, fun _ _ => ⟨z1, z2, z3⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  have hxF : ∀ (P : Cusp F (Fin n)) (u : N), ∃ z : Fin n → ℂ, Triv ((m + 1) * c) P → (P.loc u.1).Sph →
      HeckeM (P.loc u.1) z ∧ (∀ i, ‖z i‖ ^ 2 < SymplecticTransfer.qv u.1 ∧ ‖(z i)⁻¹‖ ^ 2 < SymplecticTransfer.qv u.1) ∧ TotallyRealFunctoriality.IsConjInvSymmetric z := fun P u => by
    by_cases h : Triv ((m + 1) * c) P ∧ (P.loc u.1).Sph
    · obtain ⟨z, z1, z2, z3, -⟩ := x.gxF n P u.1 hn (BaseChangeLocalConclusion.unit_of_triv hc'.ne' h.1) h.2
      exact ⟨z, fun _ _ => ⟨z1, z2, z3⟩⟩
    · exact ⟨0, fun a b => (h ⟨a, b⟩).elim⟩
  choose xL hxL using hxL
  choose xF hxF using hxF
  let gdL : Cusp L (Fin n) → Prop := isSphericalOutsideTop S₀ (rL c t hv b HL) b
  let gdF : Cusp F (Fin n) → Prop := isSphericalOutsideBase S₀ N (rF ((m + 1) * c) t HF)
  let q : PlacesOutside N S₀ → ℝ := fun u => SymplecticTransfer.qv (b.w u.1)
  let R : ℝ := 1 + ∑ u : PlacesOutside N S₀, q u
  have q0 : ∀ u, 0 ≤ q u := fun u => (SymplecticTransfer.residueCard_pos₃ _).le
  have hq : ∀ u, q u ≤ R := fun u => by
    have := Finset.single_le_sum (f := q) (fun i _ => q0 i) (Finset.mem_univ u)
    simp only [R]; linarith
  have R0 : 0 < R := by
    have := Finset.sum_nonneg (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => q0 i
    simp only [R]; linarith
  let xL' : Cusp L (Fin n) → PlacesOutside N S₀ → Fin n → ℂ := fun P u => xL P u.1
  let xF' : Cusp F (Fin n) → PlacesOutside N S₀ → Fin n → ℂ := fun P u i => xF P u.1 i ^ (m + 1)
  let Y : PlacesOutside N S₀ → Fin n → ℂ := fun u i => α u.1.1 i ^ (m + 1)
  have hqq : ∀ u : PlacesOutside N S₀, q u = SymplecticTransfer.qv u.1.1 ^ (m + 1) := fun u => x.qq ns b u.2
  have hY : ∀ u, IsUnlinkedParameter (q u) (Y u) := fun u => by
    rw [hqq]; exact isUnlinkedParameter_pow (SymplecticTransfer.residueCard_pos₃ _) (x.hα _ (mem_placesOutside.1 u.2)).2.2 m
  have dL : ∀ j, gdL j → ∀ u, MLf (rL c t hv b HL) b j u.1 = TotallyRealFunctoriality.permutationOrbit (xL' j u) ∧ TotallyRealFunctoriality.IsConjInvSymmetric (xL' j u) ∧
      ∀ i, R⁻¹ ≤ ‖xL' j u i‖ ∧ ‖xL' j u i‖ ≤ R := fun j g u => by
    obtain ⟨h, s⟩ := g u
    obtain ⟨h1, h2, h3⟩ := hxL j u.1 h.1.1 s
    obtain ⟨m1, m2, m3⟩ := gd1 sL hn hc h.1.1 _ h1 h2
    exact ⟨(if_pos h).trans m1, h3, fun i => bd1 (m3 i).1 (m3 i).2 (m2 i) (hq u) R0⟩
  have dF : ∀ j, gdF j → ∀ u, MFf (rF ((m + 1) * c) t HF) m j u.1 = TotallyRealFunctoriality.permutationOrbit (xF' j u) ∧ TotallyRealFunctoriality.IsConjInvSymmetric (xF' j u) ∧
      ∀ i, R⁻¹ ≤ ‖xF' j u i‖ ∧ ‖xF' j u i‖ ≤ R := fun j g u => by
    obtain ⟨h, s⟩ := g u
    obtain ⟨h1, h2, h3⟩ := hxF j u.1 h.1.1 s
    obtain ⟨m1, m2, m3⟩ := gd1 sF hn hc' h.1.1 _ h1 h2
    refine ⟨(if_pos h).trans (by rw [m1, orb_pow]), sym_pow h3 _, fun i => ?_⟩
    refine bd1 (Q := SymplecticTransfer.qv u.1.1 ^ (m + 1)) ?_ ?_ (pow_ne_zero _ (m2 i)) (hqq u ▸ hq u) R0
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (m3 i).1 _
    · rw [← inv_pow, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (m3 i).2 _
  have eL : ∀ j, ¬ gdL j → ∃ u : PlacesOutside N S₀, ∀ β ∈ MLf (rL c t hv b HL) b j u.1, ¬ IsUnlinkedParameter (q u) β := fun j g => by
    obtain ⟨u, hu⟩ := not_forall.1 g
    refine ⟨u, fun β hm => ?_⟩
    by_cases r : rL c t hv b HL j
    · rw [MLf, if_pos r] at hm
      exact ng1 sL hn hc r.1.1 _ (fun s => hu ⟨r, s⟩) β hm
    · rw [MLf, if_neg r] at hm
      exact (Multiset.notMem_zero _ hm).elim
  have eF : ∀ j, ¬ gdF j → ∃ u : PlacesOutside N S₀, ∀ β ∈ MFf (rF ((m + 1) * c) t HF) m j u.1, ¬ IsUnlinkedParameter (q u) β := fun j g => by
    obtain ⟨u, hu⟩ := not_forall.1 g
    refine ⟨u, fun β hm un => ?_⟩
    by_cases r : rF ((m + 1) * c) t HF j
    · rw [MFf, if_pos r] at hm
      obtain ⟨δ, z, rfl⟩ := Multiset.mem_map.1 hm
      exact ng1 sF hn hc' r.1.1 _ (fun s => hu ⟨r, s⟩) δ z (unlinked_of_unlinked_pow (d := m + 1) (by rw [← hqq u]; exact un))
    · rw [MFf, if_neg r] at hm
      exact (Multiset.notMem_zero _ hm).elim
  have nL : ∀ j (u : PlacesOutside N S₀), ∀ β ∈ MLf (rL c t hv b HL) b j u.1, ∀ i, β i ≠ 0 := fun j u β hm i => by
    by_cases r : rL c t hv b HL j
    · rw [MLf, if_pos r] at hm
      exact (quadratic_exponentMultiset_spec hn (good sL hn hc r.1.1 _)).1 β hm i
    · rw [MLf, if_neg r] at hm
      exact (Multiset.notMem_zero _ hm).elim
  have nF : ∀ j (u : PlacesOutside N S₀), ∀ β ∈ MFf (rF ((m + 1) * c) t HF) m j u.1, ∀ i, β i ≠ 0 := fun j u β hm i => by
    by_cases r : rF ((m + 1) * c) t HF j
    · rw [MFf, if_pos r] at hm
      obtain ⟨δ, z, rfl⟩ := Multiset.mem_map.1 hm
      exact pow_ne_zero _ ((quadratic_exponentMultiset_spec hn (good sF hn hc' r.1.1 _)).1 δ z i)
    · rw [MFf, if_neg r] at hm
      exact (Multiset.notMem_zero _ hm).elim
  let gL : Set (Cusp L (Fin n)) := {P | rL c t hv b HL P ∧ gdL P ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xL' P u) = TotallyRealFunctoriality.permutationOrbit (Y u)}
  let gF : Set (Cusp F (Fin n)) := {P | rF ((m + 1) * c) t HF P ∧ gdF P ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xF' P u) = TotallyRealFunctoriality.permutationOrbit (Y u)}
  refine ⟨gF, gL, ?_, ?_, ?_, fun κ cop => ?_⟩
  · have r : rF ((m + 1) * c) t HF τ := ⟨⟨x.hτ, x.hl⟩, y.H0⟩
    have g : gdF τ := fun u => ⟨r, (x.hα _ (mem_placesOutside.1 u.2)).2.1.1⟩
    refine ⟨r, g, fun u => ?_⟩
    obtain ⟨h1, h2, -⟩ := hxF τ u.1 x.hτ (g u).2
    have a1 := (gd1 sF hn hc' x.hτ _ h1 h2).1
    have a2 := (quadratic_exponentMultiset_spec hn (good sF hn hc' x.hτ u.1.1)).2.2.1 _ (x.hα _ (mem_placesOutside.1 u.2)).2.1
      (BaseChangeLocalConclusion.isUnlinkedParameter_of_norm_lt (SymplecticTransfer.residueCard_pos₃ _) (x.hα _ (mem_placesOutside.1 u.2)).2.2)
    exact orb_pow' (a1.symm.trans a2) _
  · intro P ⟨r, g, o⟩
    refine ⟨r.1.1, (y.f3 P r.1.1 r.1.2).1, x.norm_baseEigenvalue_eq_one y r, fun u hu ne => y.H1 P r.1.1 r.2 ⟨u, hu⟩ fun e => ne (congrArg Subtype.val e),
      fun u hu hs => ?_⟩
    have e : (⟨u, hu⟩ : N) ∈ PlacesOutside N S₀ := mem_placesOutside.2 hs
    exact ⟨xF P ⟨u, hu⟩, (hxF P ⟨u, hu⟩ r.1.1 (g ⟨_, e⟩).2).1, multiset_eq_of_permOrbit_eq (o ⟨_, e⟩)⟩
  · intro P ⟨r, g, o⟩
    refine ⟨r.1.1, fun k => ⟨(y.g3 P r.1.1 r.1.2).1 k, x.norm_extEigenvalue_eq_one y r k⟩, fun u k ne => y.H2 P r.1.1 r.2 k u fun e => ne (congrArg Subtype.val e),
      fun u hs => ?_⟩
    have e : u ∈ PlacesOutside N S₀ := mem_placesOutside.2 hs
    have a1 := (dL P g ⟨u, e⟩).1
    have mem : Y ⟨u, e⟩ ∈ MM (P.loc (b.w u)) := by
      have := orb_mem (o ⟨u, e⟩)
      rw [← a1, MLf, if_pos r] at this
      exact this
    exact (quadratic_exponentMultiset_spec hn (good sL hn hc r.1.1 _)).2.2.2 _ mem (hY ⟨u, e⟩)
  · obtain ⟨Cn, hC0⟩ : ∃ Cn : ℂ, Cn = C₁ * (∏ u : T, ((mv n u.1).real (if u.1 = v then (Function.update J v t.J u.1 : Set _) else J u.1) / kv n u.1 : ℝ) ^ m) *
      (∏ u : N, (kv n u.1 / kv n (b.w u) : ℝ)) := ⟨_, rfl⟩
    let cL : Cusp L (Fin n) → ℂ := fun P => if rL c t hv b HL P then (∏ k, lL P k ^ κ k) * aL P else 0
    let cF : Cusp F (Fin n) → ℂ := fun P => -Cn * if rF ((m + 1) * c) t HF P then lF P ^ (∑ k, κ k) * aF P else 0
    let Dr : ℝ := ∏ u ∈ PlacesOutside N S₀, kv n (b.w u)
    let DF : ℝ := ∏ u ∈ PlacesOutside N S₀, kv n u.1
    have Dr0 : 0 < Dr := Finset.prod_pos fun _ _ => integralSubgroupVolume_pos _
    have DF0 : 0 < DF := Finset.prod_pos fun _ _ => integralSubgroupVolume_pos _
    have Dc : (Dr : ℂ) ≠ 0 := by exact_mod_cast Dr0.ne'
    have Fc : (DF : ℂ) ≠ 0 := by exact_mod_cast DF0.ne'
    have vL : ∀ P, rL c t hv b HL P → gdL P → tL P = aL P * Dr := fun P r g => by
      rw [x.ext_trace_eq_mul_prod_volume y r fun u hu => (g ⟨u, hu⟩).2]
      simp only [Dr]; push_cast; rfl
    have vF : ∀ P, rF ((m + 1) * c) t HF P → gdF P → tF P = aF P * DF := fun P r g => by
      rw [x.base_trace_eq_mul_prod_volume y r fun u hu => (g ⟨u, hu⟩).2]
      simp only [DF]; push_cast; rfl
    have hCn : Cn = C₂ C₁ S₀ J t m wv * ((DF : ℂ) / Dr) := by
      simp only [hC0, C₂, DF, Dr]
      have e : ∏ u ∈ PlacesOutside N S₀, kv n u.1 / kv n (b.w u) = (∏ u ∈ PlacesOutside N S₀, kv n u.1) / ∏ u ∈ PlacesOutside N S₀, kv n (b.w u) :=
        Finset.prod_div_distrib _ _
      rw [x.cT y.sub sp ns, x.cN b y.sub sp ns, e, Complex.ofReal_mul, Complex.ofReal_div]
      ring
    have id : ∀ a : PlacesOutside N S₀ → Fin n → ℤ, (∀ u, StrictAnti (a u)) → ∃ s,
        HasSum (fun j => cL j * ∏ u : PlacesOutside N S₀, chS (MLf (rL c t hv b HL) b j u.1) (a u)) s ∧
        HasSum (fun j => cF j * ∏ u : PlacesOutside N S₀, chS (MFf (rF ((m + 1) * c) t HF) m j u.1) (a u)) (-s) := fun a ha => by
      let a' : N → Fin n → ℤ := fun u => if h : u ∈ PlacesOutside N S₀ then a ⟨u, h⟩ else 0
      obtain ⟨s, h1, h2⟩ := x.ident y κ cop a' fun u h => by simp only [a', dif_pos h]; exact ha _
      rw [← hC0] at h1
      have e : ∀ M : N → Multiset (Fin n → ℂ), ∏ u : PlacesOutside N S₀, chS (M u.1) (a u) = ∏ u ∈ PlacesOutside N S₀, chS (M u) (a' u) := fun M => by
        rw [← Finset.prod_coe_sort (PlacesOutside N S₀)]
        refine Finset.prod_congr rfl fun u _ => ?_
        simp only [a', dif_pos u.2, Subtype.coe_eta]
      refine ⟨Cn * s, hs_of h1 (fun j => by rw [e]) rfl, hs_of (h2.mul_left (-Cn)) (fun j => ?_) (by ring)⟩
      rw [e]; simp only [cF]; ring
    have sL' : Summable fun j => if gdL j then ‖cL j‖ else 0 := by
      refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> simp) (fun j => ?_) (x.smL.mul_left Dr⁻¹)
      have p : 0 ≤ Dr⁻¹ * ‖tL j‖ := mul_nonneg (inv_nonneg.2 Dr0.le) (norm_nonneg _)
      by_cases g : gdL j
      · rw [if_pos g]
        by_cases r : rL c t hv b HL j
        · have e : ‖∏ k, lL j k ^ κ k‖ = 1 := by
            rw [norm_prod]
            exact Finset.prod_eq_one fun k _ => by rw [norm_zpow, x.norm_extEigenvalue_eq_one y r k, _root_.one_zpow]
          simp only [cL, if_pos r]
          rw [vL j r g, norm_mul, e, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Dr0.le]
          have : Dr⁻¹ * (‖aL j‖ * Dr) = ‖aL j‖ := by field_simp
          exact this.ge
        · simpa only [cL, if_neg r, norm_zero] using p
      · rw [if_neg g]; exact p
    have sF' : Summable fun j => if gdF j then ‖cF j‖ else 0 := by
      refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> simp) (fun j => ?_) (x.smF.mul_left (‖Cn‖ * DF⁻¹))
      have p : 0 ≤ ‖Cn‖ * DF⁻¹ * ‖tF j‖ := mul_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.2 DF0.le)) (norm_nonneg _)
      by_cases g : gdF j
      · rw [if_pos g]
        by_cases r : rF ((m + 1) * c) t HF j
        · simp only [cF, if_pos r]
          rw [vF j r g, norm_mul, norm_neg, norm_mul, norm_zpow, x.norm_baseEigenvalue_eq_one y r, _root_.one_zpow, one_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg DF0.le]
          have : ‖Cn‖ * DF⁻¹ * (‖aF j‖ * DF) = ‖Cn‖ * ‖aF j‖ := by field_simp
          exact this.ge
        · simpa only [cF, if_neg r, mul_zero, norm_zero] using p
      · rw [if_neg g]; exact p
    obtain ⟨s₀, h1, h2⟩ := comb x.at' q R R0 cL cF (fun j u => MLf (rL c t hv b HL) b j u.1)
      (fun j u => MFf (rF ((m + 1) * c) t HF) m j u.1) gdL gdF xL' xF' sL' sF' nL nF dL dF eL eF id Y hY
    have e1 : ∀ P, (if gdL P ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xL' P u) = TotallyRealFunctoriality.permutationOrbit (Y u) then cL P else 0) =
        (Dr : ℂ)⁻¹ * if P ∈ gL then tL P * ∏ k, lL P k ^ κ k else 0 := fun P => by
      by_cases hP : P ∈ gL
      · rw [if_pos (⟨hP.2.1, hP.2.2⟩ : gdL P ∧ _), if_pos hP]
        simp only [cL, if_pos hP.1]
        rw [vL P hP.1 hP.2.1]
        field_simp
      · rw [if_neg hP, mul_zero]
        by_cases g : gdL P ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xL' P u) = TotallyRealFunctoriality.permutationOrbit (Y u)
        · have r : ¬ rL c t hv b HL P := fun r => hP ⟨r, g.1, g.2⟩
          rw [if_pos g]; simp only [cL, if_neg r]
        · rw [if_neg g]
    have e2 : ∀ P, (if gdF P ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xF' P u) = TotallyRealFunctoriality.permutationOrbit (Y u) then cF P else 0) =
        -(C₂ C₁ S₀ J t m wv * (Dr : ℂ)⁻¹) * if P ∈ gF then ((tF P).re : ℂ) * lF P ^ ∑ k, κ k else 0 := fun P => by
      by_cases hP : P ∈ gF
      · rw [if_pos (⟨hP.2.1, hP.2.2⟩ : gdF P ∧ _), if_pos hP]
        simp only [cF, if_pos hP.1]
        have : ((tF P).re : ℂ) = tF P := Complex.ext rfl (by simpa using (x.im P).symm)
        rw [this, vF P hP.1 hP.2.1, hCn]
        field_simp
      · rw [if_neg hP, mul_zero]
        by_cases g : gdF P ∧ ∀ u, TotallyRealFunctoriality.permutationOrbit (xF' P u) = TotallyRealFunctoriality.permutationOrbit (Y u)
        · have r : ¬ rF ((m + 1) * c) t HF P := fun r => hP ⟨r, g.1, g.2⟩
          rw [if_pos g]; simp only [cF, if_neg r, mul_zero]
        · rw [if_neg g]
    refine ⟨(Dr : ℂ) * s₀ / C₂ C₁ S₀ J t m wv, ?_, ?_⟩
    · refine hs_of (h1.mul_left (Dr : ℂ)) (fun P => ?_) ?_
      · rw [e1 P]; field_simp
      · field_simp
    · refine hs_of (h2.mul_left (-((Dr : ℂ) / C₂ C₁ S₀ J t m wv))) (fun P => ?_) ?_
      · rw [e2 P]; field_simp
      · field_simp
end
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticInductionStep
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {m n : ℕ}
theorem ex_gl (S₀ : Finset (Pl F)) (f : ∀ u : Pl F, GLv (Fin n) u → ℂ) (Φ : Pl F → ∀ x : Pl L, GLv (Fin n) x → ℂ)
    (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
    (l2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
    (l3 : ∀ (x : Pl L) (u : Pl F) (ι ι' : Fv F u →+* Fv L x), IsExt ι → IsExt ι' → ι = ι') (x : Pl L) :
    ∃ g : GLv (Fin n) x → ℂ, (∀ u (ι : Fv F u ≃+* Fv L x), IsExt ι.toRingHom → u ∈ S₀ → Splits L u → g = pf ι (f u)) ∧
      (∀ u (ι : Fv F u →+* Fv L x), IsExt ι → u ∈ S₀ → ¬ Splits L u → g = Φ u x) ∧
      ∀ u (ι : Fv F u →+* Fv L x), IsExt ι → u ∉ S₀ → g = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1 := by
  obtain ⟨u, ι, e⟩ := l1 x
  suffices h : ∃ g : GLv (Fin n) x → ℂ, (∀ ι' : Fv F u ≃+* Fv L x, IsExt ι'.toRingHom → u ∈ S₀ → Splits L u → g = pf ι' (f u)) ∧
      (u ∈ S₀ → ¬ Splits L u → g = Φ u x) ∧ (u ∉ S₀ → g = doubleCosetIndicator₄ (SymplecticTransfer.IntegralGLSubgroup x (Fin n)) 1) by
    obtain ⟨g, h1, h2, h3⟩ := h
    refine ⟨g, fun u' ι' a => ?_, fun u' ι' a => ?_, fun u' ι' a => ?_⟩ <;> obtain rfl := l2 x _ _ _ _ e a
    exacts [h1 ι' a, h2, h3]
  by_cases h0 : u ∈ S₀
  · by_cases h1 : Splits L u
    · by_cases h2 : ∃ ι' : Fv F u ≃+* Fv L x, IsExt ι'.toRingHom
      · obtain ⟨ι', e'⟩ := h2
        refine ⟨pf ι' (f u), fun ι'' a _ _ => ?_, fun _ b => (b h1).elim, fun b => (b h0).elim⟩
        have : ι'' = ι' := RingEquiv.ext fun z => DFunLike.congr_fun (l3 x u _ _ a e') z
        rw [this]
      · exact ⟨0, fun ι' a => (h2 ⟨ι', a⟩).elim, fun _ b => (b h1).elim, fun b => (b h0).elim⟩
    · exact ⟨Φ u x, fun _ _ _ b => (h1 b).elim, fun _ _ => rfl, fun b => (b h0).elim⟩
  · exact ⟨doubleCosetIndicator₄ _ 1, fun _ _ b => (h0 b).elim, fun b => (h0 b).elim, fun _ => rfl⟩
theorem c2_ne {v : Pl F} {t : SimpleSupercuspidalType v n} {J : ∀ u : Pl F, Subgroup (GLv (Fin n) u)} (co : ∀ u, IsCompactOpenSubgroup₄ (J u)) {C₁ : ℂ} (C0 : C₁ ≠ 0)
    (S₀ : Finset (Pl F)) (wv : Pl F → Pl L) : C₂ C₁ S₀ J t m wv ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero C0 (Complex.ofReal_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => ?_)))
    (Complex.ofReal_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun u _ => (div_pos (integralSubgroupVolume_pos u) (integralSubgroupVolume_pos _)).ne'))
  refine (pow_pos (div_pos ?_ (integralSubgroupVolume_pos u)) m).ne'
  by_cases h : u = v
  · subst h
    rw [if_pos rfl, Function.update_self]
    exact co_pos ⟨t.op, t.cpt⟩
  · rw [if_neg h]; exact co_pos (co u)
end
theorem step : TStepG := by
  intro hAt lf hDs hAd hS hP hE hD hT hX F L _ _ _ _ _ _ _ σ m n wI pr fr ord hn hW gxF gxL c τ v t l S₀ α hc hτ hl hv hα
  by_cases sv : ¬ Splits L v
  · exact ⟨fun τ' => if τ' = τ then 1 else 0, 0, 1, one_ne_zero, (hasSum_ite_eq τ 1).summable, by simp [summable_zero],
      fun τ' => by show (0 : ℝ) ≤ if τ' = τ then 1 else 0; split_ifs <;> simp, by simp, fun T N hv' b sub sp ns => (sv (sp v hv')).elim⟩
  have sv := not_not.1 sv
  have hc' : 0 < ((m : ℝ) + 1) * c := by positivity
  obtain ⟨sF⟩ := ex_sd F hn hc'
  obtain ⟨sL⟩ := ex_sd L hn hc
  obtain ⟨I, hI, -⟩ := twistedKernelTraceFormula_of_traceCalculus traceCalculus_holds _ _ sL.μ sL.D (SimpleTraceFormula.AdelicUnipotentRadicals L n) sL.hD (((soft L n).fd hn c hc sL.μ inferInstance).2 _ sL.hD)
    ((soft L n).disc hn c hc) _ ((soft L n).aut hn c hc sL.μ inferInstance σ.toRingEquiv)
  obtain ⟨l1, l2, l3, -, l5, l6⟩ := lf F L σ m n wI pr fr ord hn hW
  obtain ⟨-, W, hW', de⟩ := hDs F L σ m n wI pr fr ord hn hW
  obtain ⟨B, sB, tB, pos⟩ := hP F n _ sF hn hc' τ hτ W hW'
  obtain ⟨A, sA, om⟩ := de B sB tB
  obtain ⟨J, Φ, V, lv⟩ := lev desc1 loct_holds₂ hn σ l1 l2 l3 l6 τ.loc (good sF hn hc' hτ) t hl S₀ hv fun u x => (hα u x).2.1.1
  obtain ⟨C₁, C0, tri⟩ := hT F L σ m n wI pr fr ord hn hW c sF sL I hc hI
  have T₀s : ∀ u ∈ S₀.filter (Splits L), Splits L u := fun u h => (Finset.mem_filter.1 h).2
  have N₀s : ∀ u ∈ S₀.filter (fun u => ¬ Splits L u), ¬ Splits L u := fun u h => (Finset.mem_filter.1 h).2
  obtain ⟨b₀⟩ := l6 _ _ T₀s N₀s
  have mem₀ : ∀ u, u ∈ S₀.filter (Splits L) ∪ S₀.filter (fun u => ¬ Splits L u) ↔ u ∈ S₀ := fun u => by
    simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have sub₀ : S₀ ⊆ S₀.filter (Splits L) ∪ S₀.filter (fun u => ¬ Splits L u) := fun u h => (mem₀ u).2 h
  have hv₀ : v ∈ S₀.filter (Splits L) := Finset.mem_filter.2 ⟨hv, sv⟩
  have dj₀ : Disjoint (S₀.filter (Splits L)) (S₀.filter fun u => ¬ Splits L u) :=
    Finset.disjoint_left.2 fun u a b => N₀s u b (T₀s u a)
  have ok₀ : Ok L (S₀.filter (Splits L)) (S₀.filter fun u => ¬ Splits L u) :=
    ⟨T₀s, N₀s, fun u h => (hα u fun z => h (sub₀ z)).1⟩
  choose gl G1 G2 G3 using ex_gl S₀ (gf J v t) Φ l1 l2 l3
  have x0 : ∀ u x (ι : Fv F u →+* Fv L x), IsExt ι → (x ∈ b₀.SL ↔ u ∈ S₀) := fun u x ι e =>
    (b₀.SL_iff u x ι e).trans (mem₀ u)
  have hwv : ∀ u : Pl F, ∃ y : Pl L, ∀ x (ι : Fv F u →+* Fv L x), ¬ Splits L u → IsExt ι → x = y := fun u => by
    by_cases h : Splits L u
    · exact ⟨b₀.wT ⟨v, hv₀⟩ 0, fun _ _ a => (a h).elim⟩
    · obtain ⟨b⟩ := l6 ∅ {u} (by simp) (by simpa using h)
      exact ⟨b.w ⟨u, by simp⟩, fun x ι _ e => b.w_uniq ⟨u, by simp⟩ x ι e⟩
  choose wv w0 using hwv
  obtain ⟨hw₀, rg₀, -, -⟩ := hD F L σ m n wI pr fr ord hn hW c sF sL I hc hI _ _ b₀ ok₀
  have hwF₀ : Function.Injective (wF (S₀.filter (Splits L)) (S₀.filter fun u => ¬ Splits L u)) :=
    Function.Injective.sumElim Subtype.val_injective Subtype.val_injective
      fun a b e => Finset.disjoint_left.1 dj₀ a.2 (by have : a.1 = b.1 := e; rw [this]; exact b.2)
  have eF := base_tensorFunction_zero_eq (B := B) (t := t) hv lv.K hv₀ sub₀ dj₀
  have eL := ext_tensorFunction_zero_eq (A := A) hv lv.K l1 (fun u x ι e h h' => G1 x u ι e h h') (fun u x ι e h => G3 x u ι e h) x0 hv₀ b₀ sub₀ T₀s hw₀ rg₀
  have adF : Adm (SimpleTraceFormula.AdelicUnipotentRadicals F n) sF.hD (QuadraticTensorTestFunction S₀ B (gf J v t)) := by
    rw [← eF]
    refine (hAd F n _ sF hn hc').2 _ _ B hwF₀ sB _ ?_ ⟨.inl ⟨v, hv₀⟩, cuspLoc_fT hn _⟩
    rintro (u | u)
    exacts [lcc_fT hn lv.co _ u, doubleCoset_locConstCompact (lv.co _) _]
  have glc : ∀ u : S₀.filter (fun u => ¬ Splits L u), IsLocallyConstantCompactSupport₂ (gl (b₀.w u)) := fun u => by
    rw [G2 _ _ _ (b₀.le_ext u) (Finset.mem_filter.1 u.2).1 (N₀s _ u.2)]; exact lv.lcc _ _
  have adL : Adm (SimpleTraceFormula.AdelicUnipotentRadicals L n) sL.hD (QuadraticTensorTestFunction b₀.SL A gl) := by
    rw [← eL]
    refine (hAd L n c sL hn hc).2 _ _ A hw₀ sA _ ?_
      ⟨.inl (0, ⟨v, hv₀⟩), ((loct_holds₂ F L n _ _ (b₀.ιT ⟨v, hv₀⟩ 0) (b₀.ιT_ext _ _).2.1).1 _).2 (lcc_fT hn lv.co _ _) (cuspLoc_fT hn _)⟩
    rintro (p | u)
    · exact ((loct_holds₂ F L n _ _ (b₀.ιT p.2 p.1) (b₀.ιT_ext p.2 p.1).2.1).1 _).1 (lcc_fT hn lv.co _ _)
    · exact glc u
  obtain ⟨x₂, h₂⟩ := trc sF hn hc' adF 1
  obtain ⟨x₁, h₁⟩ := trc sL hn hc adL (cl I)
  obtain ⟨tF, e₂, z₂, s₂, -⟩ := hE F n _ sF hn hc' _ _ h₂
  obtain ⟨tL, e₁, -, s₁, -⟩ := hE L n c sL hn hc _ _ h₁
  have ps : ∀ τ', Triv ((m + 1) * c) τ' → _ := fun τ' tr => pos _ _ ⟨v, hv₀⟩ t J J dj₀ (fun u => ⟨lv.co u, lv.co u⟩) τ' (tF τ') tr (by
    have := e₂ τ' tr
    rwa [one_mul, ← eF] at this)
  have im : ∀ τ', (tF τ').im = 0 := fun τ' => by
    by_cases h : Triv ((m + 1) * c) τ'
    · exact (ps τ' h).2.1
    · rw [z₂ τ' h]; rfl
  have re : ∀ τ', 0 ≤ (tF τ').re := fun τ' => by
    by_cases h : Triv ((m + 1) * c) τ'
    · exact (ps τ' h).1
    · rw [z₂ τ' h]; simp
  have n0 : tF τ ≠ 0 := (ps τ hτ).2.2 rfl ⟨_, hl⟩ (fun u _ _ => lv.fix u) (fun u _ => lv.fix u)
    fun u h => (hα u fun z => h (sub₀ z)).2.1.1
  have p0 : 0 < (tF τ).re := (re τ).lt_of_ne fun e => n0 (Complex.ext e.symm (im τ))
  have x : Cx σ m n wI c sF sL I τ v t S₀ α J Φ V A B gl b₀.SL wv tF tL C₁ :=
    ⟨pr, fr, ord, hW, hI, hn, hc, hS, hAd, hE, hD, hX, hAt, gxF, gxL, l1, l5, hτ, ⟨_, hl⟩, hv, hα, lv, sA, sB, om, fun u x ι e h h' => G1 x u ι e h h',
      fun u x ι e h h' => G2 x u ι e h h', fun u x ι e h => G3 x u ι e h, x0, w0, e₂, e₁, s₂, s₁, im, tri⟩
  refine ⟨fun τ' => (tF τ').re, tL, C₂ C₁ S₀ J t m wv, c2_ne lv.co C0 S₀ wv,
    Summable.of_norm_bounded s₂ fun τ' => Complex.abs_re_le_norm _, s₁, re, p0, fun T N hv' b sub sp ns => ?_⟩
  have ok : Ok L T N := ⟨sp, ns, fun u h => (hα u fun z => h (sub z)).1⟩
  have dj : Disjoint T N := Finset.disjoint_left.2 fun u a b => ns u b (sp u a)
  obtain ⟨hw, rg, hθ, cm⟩ := hD F L σ m n wI pr fr ord hn hW c sF sL I hc hI T N b ok
  obtain ⟨HF, HL, H0, H1, H2, H3⟩ := hX F L σ m n wI pr fr ord hn hW c sF sL I hc hI T N b ⟨v, hv'⟩ τ ok hτ
  obtain ⟨lF, aF, f3⟩ := hasTrace_base_tensorFunction (v := ⟨v, hv'⟩) (t := t) hS hAd sF hn hc' S₀ dj lv.co sB
  obtain ⟨lL, aL, g3⟩ := hasTrace_ext_tensorFunction (v := ⟨v, hv'⟩) (t := t) hS hAd loct_holds₂ sL hn hc b S₀ lv.co (fun u => gl (b.w u)) (x.extLocalFunction_locallyConstant_compactSupport ns b) hw (cl I)
    (fun u z => cm u (hα _ (mem_placesOutside.1 z)).1) sA
  obtain ⟨gF, gL, a1, a2, a3, a4⟩ := x.fin (⟨sub, sp, ns, hw, rg, hθ, H0, H1, H2, H3, f3, g3⟩ : QuadraticPlaceChoice x hv' b HF HL lF aF lL aL) (c2_ne lv.co C0 S₀ wv)
  exact ⟨gF, gL, lF, lL, a1, a2, a3, a4⟩
end UnitaryWhittaker.M.QuadraticInductionStep
end
end
