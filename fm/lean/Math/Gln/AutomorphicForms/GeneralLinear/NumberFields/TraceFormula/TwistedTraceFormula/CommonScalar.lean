import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Eigenform
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.CentralCharacter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Composition
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiIntegral.CharacterNearOne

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

open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Proofs₂.MaassNonvanishing

theorem twist_cls {K : Type} [Field K] [NumberField K] [Algebra k K] (hm : 0 < m) {u : Pl k} (η : Eta K u) {α β} {φ w : G k m → ℂ} (hφ : Arcs.InClass α φ) (h0 : φ ≠ 0)
    (hw : Arcs.InClass β w) (w0 : w ≠ 0) (e : ∀ v, Splits K v → β v = α v) :
    ∃ θ : G k m → ℂ, (∀ x, θ x ≠ 0 ∧ ∀ y, θ (x * finitePlaceEmbedding u y) = θ x) ∧ Arcs.InClass α fun x => w x * θ x := by
  obtain ⟨η, c, hu, hη⟩ := η
  obtain ⟨ε, hε⟩ := hη.choice
  have ci : ∀ i : ℕ, IsChar (η ^ i) := fun i => ⟨c.cont.pow i, fun z => by simp [c.abs], fun x => by rw [MonoidHom.pow_apply, c.triv, one_pow]⟩
  have F := fun (ψ : G k m → ℂ) i => s_IwahoriForms_St_twF k m ψ _ (ci i)
  have key : ∀ {γ} {ψ : G k m → ℂ}, Arcs.InClass γ ψ → ψ ≠ 0 → ∀ i : ℕ, ∀ᶠ v in cofinite, Sat v (fun x => ψ x * (η ^ i) (GeneralLinearGroup.det x)) (tw (NoTransfers.sysOf γ) (ε ^ i) v) ∧
      ∀ z ∈ tw (NoTransfers.sysOf γ) (ε ^ i) v, ‖z‖ = 1 := fun {γ ψ} h n i => by
    filter_upwards [Arcs.LocalZetaIntegralTheory.sat_ae h, (s_cls k).ram m γ ψ h n, hε] with v h1 h2 h3
    obtain ⟨ϖ, hϖ⟩ := (s_Ve_uniformiserAndDetCompatibility k 1 v).1
    have : ‖ε v‖ = 1 := by rw [← zpow_one (ε v), ← h3.1 ϖ 1 hϖ, c.abs]
    refine ⟨(F ψ i).2 v _ _ h1 fun t j hj => ?_, by simp [tw, NoTransfers.sysOf, h2, this]⟩
    rw [MonoidHom.pow_apply, h3.1 t j hj, Pi.pow_apply, ← zpow_natCast, ← zpow_natCast, zpow_comm]
  have cφ := Arcs.LocalZetaIntegralTheory.cusp_of hφ h0
  have cw := Arcs.LocalZetaIntegralTheory.cusp_of hw w0
  have Dφ := fun i => params_eventuallyEq_or_traces_orthogonal (f := ⟨m, hm, _, (F φ i).1 cφ⟩) (g := ⟨m, hm, _, (F φ 0).1 cφ⟩) (key hφ h0 i) (key hφ h0 0)
  have Dw := fun i => params_eventuallyEq_or_traces_orthogonal (f := ⟨m, hm, _, (F w i).1 cw⟩) (g := ⟨m, hm, _, (F φ 0).1 cφ⟩) (key hw w0 i) (key hφ h0 0)
  obtain ⟨i, hi⟩ : ∃ i, tw (NoTransfers.sysOf β) (ε ^ i) =ᶠ[cofinite] tw (NoTransfers.sysOf α) (ε ^ 0) := by
    by_contra hn
    have M := Descent.auxiliary_assembly_step_holds k
    have : ∀ i, ∃ n : ℕ, (i = 0 → n = 1) ∧ HasMeanInnerProduct (tr (tw (NoTransfers.sysOf α) (ε ^ i))) (tr (tw (NoTransfers.sysOf α) (ε ^ 0))) n := fun i => by
      by_cases h : i = 0
      · exact ⟨1, fun _ => rfl, by simpa using (Dφ i).2.1 (by rw [h])⟩
      · exact (Dφ i).2.2.elim (fun a => ⟨1, fun _ => rfl, by simpa using a.2⟩) fun a => ⟨0, fun a => absurd a h, by simpa using a⟩
    choose n n0 hn' using this
    have s1 := M.sum _ (Finset.range (Module.finrank k K)) _ _ fun i _ => ⟨(Dφ i).1, hn' i⟩
    have s2 := M.sum _ (Finset.range (Module.finrank k K)) _ _ fun i _ => ⟨(Dw i).1, (Dw i).2.2.resolve_left fun a => hn ⟨i, a.1⟩⟩
    have := tendsto_nhds_unique s1 (M.ae _ _ _ (Finset.sum_induction _ _ (fun _ _ => bounded_add_of_bounded) ⟨0, by simp⟩ fun i _ => (Dw i).1) (hε.mono fun v hv => ?_) s2)
    · rw [Finset.sum_const_zero, ← Nat.cast_sum, Nat.cast_eq_zero, Finset.sum_eq_zero_iff] at this
      exact absurd ((n0 0 rfl).symm.trans (this 0 (Finset.mem_range.2 Module.finrank_pos))) one_ne_zero
    simp only [Finset.sum_apply, tr, tw, Multiset.sum_map_mul_right, ← Finset.sum_mul, ← Finset.mul_sum, Pi.pow_apply, hv.2, NoTransfers.sysOf]
    split_ifs with s
    · rw [e v s]
    · simp
  refine ⟨fun x => (η ^ i) (GeneralLinearGroup.det x), fun x => ⟨norm_ne_zero_iff.1 (by rw [(ci i).abs]; simp), fun y => ?_⟩, inClass_of ((F w i).1 cw) ?_ ?_⟩
  · have := hu (GeneralLinearGroup.det y) (-WithZero.log (Valued.v (GeneralLinearGroup.det y).val)) (by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 (Units.ne_zero _))])
    simp only [map_mul, MonoidHom.pow_apply]
    rw [Proofs₂.AsaiIntegralRepresentation.det_jFin, this]; simp
  · obtain ⟨M, -, l⟩ := (s_IwahoriForms_St_chU k _ (ci i)).2 m
    obtain ⟨M', -, l'⟩ := (Arcs.LocalZetaIntegralTheory.cl_of hm hw cw hw w0).2.2
    obtain ⟨U, hU, a⟩ := lev_nhd l
    obtain ⟨U', hU', a'⟩ := lev_nhd l'
    exact ⟨_, inter_mem hU hU', fun κ hκ o g => congrArg₂ (· * ·) (a' κ hκ.2 o g) (a κ hκ.1 o g)⟩
  · filter_upwards [hi, key hw w0 i] with v h1 h2
    rw [h1] at h2
    simpa [tw, NoTransfers.sysOf, -MonoidHom.pow_apply] using! h2.1

theorem s_twist (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [AdeleTopologyProperties k] [AdeleTopologyProperties K] : St_twist k K := by
  rintro m hm u δ ϖ J χ g α φ ζ η hδ hϖ Y hφ h0 hζ w ⟨wc, ⟨Cw, wb⟩, wi, wz, M, -, wl⟩ we hs
  have m0 : 0 < m := by omega
  have C := adelicAnalysis_aux_three_holds k m
  set P : G k m := finitePlaceEmbedding u g with hP
  let d : G k m → ℂ := (fun x => w (x * P)) - ζ • w
  have d0 : ∀ x, d x = w (x * P) - ζ * w x := fun x => rfl
  by_contra hn
  have nor : ∀ (i : ℕ), ∀ x ∈ J, g ^ i * x * (g ^ i)⁻¹ ∈ J ∧ χ (g ^ i * x * (g ^ i)⁻¹) = χ x := fun i x hx => by
    induction i with
    | zero => simpa
    | succ i ih => simpa only [pow_succ', _root_.mul_inv_rev, mul_assoc, ← ih.2] using Y.nor _ ih.1
  have de : Eqv u δ ϖ d := fun a x y hx => by
    obtain ⟨h1, h2⟩ := nor (m - 1) x ((Y.mem x).2 ⟨a, hx⟩)
    obtain ⟨b, hb⟩ := (Y.mem _).1 h1
    have : x * g = g * (g ^ (m - 1) * x * (g ^ (m - 1))⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', eq_mul_inv_iff_mul_eq, mul_assoc, ← pow_succ', Nat.sub_add_cancel m0, Y.uniformiserRootSpec.2.1, scalarMatrix_mul_comm₈]
    rw [d0, d0, we a x y hx, mul_assoc y, ← map_mul, this, map_mul, ← mul_assoc, we b _ _ hb, ← Y.val b _ hb, h2, Y.val a x hx]
    ring
  have dc : Continuous d := by fun_prop
  have di : IsInvariantRationalUnipotentFromRow m d := fun γ x h => by rw [d0, d0, mul_assoc, wi γ _ h, wi γ _ h]
  have dv : IsBoundedInvariantOfLevel d := by
    obtain ⟨U, hU, l⟩ := lev_nhd wl
    obtain ⟨ε, M', hε, hM', h⟩ := C.nhd' _ (inter_mem hU ((show Continuous fun κ => P⁻¹ * κ * P by fun_prop).continuousAt.preimage_mem_nhds (by simpa using hU)))
    refine ⟨dc, ⟨Cw + ‖ζ‖ * Cw, fun x => (norm_sub_le _ _).trans (add_le_add (wb _) ?_)⟩, di, fun t x => by rw [d0, d0, mul_assoc, wz, wz], M', hM', fun κ x hκ => ?_⟩
    · rw [Pi.smul_apply, norm_smul]; gcongr; exact wb x
    have o : glInfiniteComponent κ = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hκ.1))
    have := h κ ⟨hκ.1.trans hε.le, hκ.2⟩
    rw [d0, d0, l κ this.1 o, ← l _ this.2 (by simp [o]) (x * P)]
    simp [mul_assoc]
  have ds : ∀ᶠ v in cofinite, v ≠ u ∧ (Splits K v → HasSatake v d (α v)) := by
    filter_upwards [hs, eventually_cofinite_ne u] with v hv n
    have : w ∈ likes {v} w := fun _ _ _ h => h
    refine ⟨n, fun s => s_like k m v w d _ (hv s) (sub_mem (likes_right this ?_) (Submodule.smul_mem _ ζ this) v rfl)⟩
    rintro _ rfl y
    exact jFin_comm y ((C.jF u g).2.2 _ n)
  obtain ⟨w', β, ⟨⟨T, cu, sat⟩, lev⟩, ⟨c', ⟨C', b'⟩, i', z', -⟩, nz, l⟩ := s_eig k m m0 d (insert u {v | Splits K v}) dv (converseParameterLists_cu_holds k m u δ ϖ d hδ hϖ dc di de)
    (fun e => hn fun x => sub_eq_zero.1 (congrFun e x)) (ds.mono fun v hv h => ⟨_, hv.2 (h.resolve_left hv.1)⟩)
  have w0 : w' ≠ 0 := fun h => nz (by simp [h, ip])
  have cl : Arcs.InClass (fun v => if Splits K v then α v else β v) w' := by
    refine ⟨⟨T ∪ (eventually_cofinite.1 ds).toFinset, cu, fun v hv => ?_⟩, lev⟩
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred, not_not] at hv
    split_ifs with s
    exacts [s_like k m v d w' _ (hv.2.2 s) (l v (.inr s)), sat v hv.1]
  obtain ⟨θ, hθ, cθ⟩ := twist_cls m0 η hφ h0 cl w0 fun v s => ite_eq_left s
  have e' : ∀ x, w' (x * P) = ζ * w' x := fun x => by
    have := hζ _ cθ (fun a y z hy => by
      beta_reduce
      rw [(hθ z).2, like_eig (l u (.inl rfl)) y _ (fun z => de a y z hy), mul_assoc]) x
    beta_reduce at this
    rw [(hθ x).2, ← mul_assoc] at this
    exact mul_right_cancel₀ (hθ x).1 this
  have fin := (slice_measure_integration k m m0).1
  let W : AdelicBoundedContinuous k m := .ofNormedAddCommGroup w wc Cw wb
  let W' : AdelicBoundedContinuous k m := .ofNormedAddCommGroup w' c' C' b'
  have sa := fun (F : AdelicBoundedContinuous k m) hi hz => s_KernelsHeckeCharacters_St_sa2 k m F (star W') m0 F.continuous hi hz (F.integrable _)
    (fun γ x h => congrArg conj (i' γ x h)) fun t x => congrArg conj (z' t x)
  have a1 : ∫ x, w (x * P) * conj (w' (x * P)) ∂mu0 k m = ip w w' := (sa W wi wz).1 P
  have a2 : ∫ x, w' (x * P) * conj (w' (x * P)) ∂mu0 k m = ip w' w' := (sa W' i' z').1 P
  have a3 : ip w' w' ≠ 0 := fun h => w0 (funext fun x => by
    have := (sa W wi wz).2.1 (by
      simp only [ip, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal, Complex.ofReal_eq_zero] at h
      simpa [W'] using h)
    simpa [W'] using DFunLike.congr_fun this x)
  simp only [e', map_mul, mul_left_comm _ (conj ζ), mul_assoc ζ, integral_const_mul] at a1 a2
  refine nz ?_
  simp only [ip, d0, sub_mul, mul_assoc] at a1 a2 a3 ⊢
  rw [integral_sub (by exact int_mul (RightTranslationOperator₂ P W) W') (by exact (int_mul W W').const_mul ζ), integral_const_mul, ← a1, ← mul_assoc,
    show ζ * conj ζ = 1 from mul_right_cancel₀ a3 (by linear_combination a2), one_mul, sub_self]

end GeneralLinearForms.TwistedTrace
