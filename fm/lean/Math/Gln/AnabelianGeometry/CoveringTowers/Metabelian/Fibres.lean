import Gln.AnabelianGeometry.CoveringTowers.Crowell.Fibre
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Metabelian.Irreducible

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence

open Matrix Crowell

variable {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p (n + 1) G} {T : Type}
  [CommGroup T] [TopologicalSpace T]

theorem rank_sub_two (F : TraceFamily ρ T) (K : Crowell p T) : K.rank - 2 = 2 * n := by
  rw [K.rank_eq_card (IsBasis.of_equiv F.equiv), Fintype.card_sum, Fintype.card_fin]
  omega

theorem isUnit_rank (F : TraceFamily ρ T) (K : Crowell p T) : IsUnit ((K.rank - 2 : ℕ) : ℤ_[p]) := by
  simpa [rank_sub_two F, two_mul] using F.isUnit_card

variable [IsTopologicalGroup T] {F : TraceFamily ρ T} {K : Crowell p T}
  {r : kernel ρ →* Module.End (Iwasawa p T) K.module} (hr : ∀ ν, K.trace (r ν) = F.trace ν)
include hr

omit [IsTopologicalGroup T] in
theorem exists_member {χ : T →* PadicAlgCl p} {hχ : IsOpen (χ.ker : Set T)} (hne : χ ≠ 1)
    (Φ : K.Fibre (Iwasawa.eval p χ hχ).toRingHom) :
    Submodule.span (PadicAlgCl p) (Set.range fun ν => Φ.matrix (r ν)) = ⊤ ∧
    ∃ s : F.stabilizer χ →* Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) (PadicAlgCl p),
      (∀ ν, s (Subgroup.inclusion (F.kernel_le_stabilizer χ) ν) = Φ.matrix (r ν)) ∧
      ∀ γ, (s γ).trace = Iwasawa.eval p χ hχ (F.trace γ) ∧
        (s γ).det = algebraMap ℤ_[p] _ (ρ.multiplier γ) ^ n := by
  obtain ⟨s, hs⟩ := F.member χ hχ (F.stabilizer χ) hne fun _ h => h
  let e : Index n ≃ Fin (K.rank - 2) := Fintype.equivFinOfCardEq (by simp [rank_sub_two F, two_mul])
  let E := reindexAlgEquiv (PadicAlgCl p) (PadicAlgCl p) e
  let i := Subgroup.inclusion (F.kernel_le_stabilizer χ)
  let s' := E.toMulEquiv.toMonoidHom.comp s.toMonoidHom
  have ht (γ) : (s' γ).trace = Iwasawa.eval p χ hχ (F.trace γ) :=
    (e.symm.sum_comp fun k => s γ k k).trans (hs γ).1
  have span : Submodule.span (PadicAlgCl p) (Set.range (s'.comp i)) = ⊤ :=
    (Burnside.span_linearEquiv_eq_top_iff E.toLinearEquiv _).2
      (F.isIrreducible χ hχ hne (s.toMonoidHom.comp i) fun ν => (hs (i ν)).1)
  have same (ν) : (Φ.matrix.toMonoidHom.comp r ν).trace = (s'.comp i ν).trace :=
    (Φ.trace_matrix (r ν)).trans (hr ν ▸ (ht (i ν)).symm)
  obtain ⟨u, hu⟩ := Burnside.exists_conj_of_trace_eq _ _ span same
  have span' := Burnside.span_eq_top_of_trace_eq (s'.comp i) (Φ.matrix.toMonoidHom.comp r) span same
  exact ⟨span',
    (MulDistribMulAction.toMonoidHom _ (ConjAct.toConjAct u)).comp s', fun ν => (hu ν).symm, fun γ =>
    ⟨(trace_units_conj u _).trans (ht γ),
      (det_units_conj u _).trans ((det_reindex_self e _).trans (hs γ).2)⟩⟩

theorem det_eq_one (ν : kernel ρ) : K.det (r ν) = 1 := by
  have := F.isFree
  have := F.nontrivial
  refine Iwasawa.ext_eval_ne_one fun χ hχ hne => ?_
  obtain ⟨Φ⟩ := K.nonempty_fibre_eval hχ hne
  obtain ⟨-, s, hs, h⟩ := exists_member hr hne Φ
  refine (Φ.det_matrix _).symm.trans ?_
  rw [← hs, (h _).2]
  simp [multiplier_kernel]

theorem exists_genericFibre [IsFree p T] :
    ∃ Φ : K.Fibre (algebraMap (Iwasawa p T) (FractionRing (Iwasawa p T))),
      Submodule.span (FractionRing (Iwasawa p T)) (Set.range fun ν => Φ.matrix (r ν)) = ⊤ := by
  have inj := IsFractionRing.injective (Iwasawa p T) (FractionRing (Iwasawa p T))
  have := F.nontrivial
  obtain ⟨Φ⟩ := K.nonempty_fibre_of_injective inj
  obtain ⟨x, hx⟩ := exists_ne (1 : T)
  obtain ⟨χ, hχ, h⟩ := Iwasawa.exists_generic_character p {x} (by simpa using hx.symm)
  have hne : χ ≠ 1 := by rintro rfl; simp at h
  obtain ⟨Ψ⟩ := K.nonempty_fibre_eval hχ hne
  obtain ⟨c, hc⟩ := (Burnside.span_eq_top_iff_discriminant_ne_zero _).1 (exists_member hr hne Ψ).1
  have key {L : Type} [Field L] {φ : Iwasawa p T →+* L} (Φ : K.Fibre φ) :
      Burnside.discriminant (fun i => Φ.matrix (r (c i))) =
        φ (Matrix.of fun i j => K.trace (r (c i) * r (c j))).det := by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact (congrArg _ (map_mul Φ.matrix _ _).symm).trans (Φ.trace_matrix _)
  refine ⟨Φ, (Burnside.span_eq_top_iff_discriminant_ne_zero _).2 ⟨c, fun h => hc ?_⟩⟩
  rw [key, map_eq_zero_iff _ inj] at h
  rw [key, h, map_zero]

theorem exists_eq_smul_one {f : Module.End (Iwasawa p T) K.module} (h : ∀ ν, r ν * f = f * r ν) :
    ∃ a : Iwasawa p T, f = a • 1 := by
  have := F.isFree
  obtain ⟨Φ, hΦ⟩ := exists_genericFibre hr
  obtain ⟨c, hc⟩ := Burnside.exists_eq_smul_one hΦ (a := Φ.matrix f) <| by
    rintro _ ⟨ν, rfl⟩
    simp only [← map_mul, h]
  obtain ⟨u, hu⟩ := ((isUnit_rank F K).map (algebraMap _ (Iwasawa p T))).exists_right_inv
  have : algebraMap _ _ (K.trace f * u) = c := by
    rw [map_natCast] at hu
    rw [map_mul, ← Φ.trace_matrix, hc, trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      mul_assoc, ← map_natCast (algebraMap (Iwasawa p T) _), ← map_mul, hu, map_one, mul_one]
  refine ⟨K.trace f * u, LinearMap.ext fun v => Φ.injective (IsFractionRing.injective _ _) ?_⟩
  rw [Φ.map_apply, Φ.map_apply, Φ.matrix_smul, this, hc, map_one]

theorem continuous_rep (v : K.module) : Continuous fun ν => r ν v := by
  have := F.isFree
  obtain ⟨Φ, hΦ⟩ := exists_genericFibre hr
  let φ := algebraMap (Iwasawa p T) (FractionRing (Iwasawa p T))
  have key (B) : ∃ s ≠ 0, ∃ t : kernel ρ → Iwasawa p T, Continuous t ∧
      ∀ ν, φ s * (Φ.matrix (r ν) * B).trace = φ (t ν) := by
    induction hΦ.ge (Submodule.mem_top (x := B)) using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨μ, rfl⟩ := h
      refine ⟨1, one_ne_zero, _, F.continuous_trace_kernel.comp (continuous_mul_const μ), fun ν => ?_⟩
      rw [map_one, one_mul, ← map_mul, ← map_mul, Φ.trace_matrix, hr]
      rfl
    | zero => exact ⟨1, one_ne_zero, 0, continuous_const, by simp⟩
    | add _ _ _ _ h h' =>
      obtain ⟨⟨s, hs, t, ht, e⟩, s', hs', t', ht', e'⟩ := h, h'
      refine ⟨s * s', mul_ne_zero hs hs', fun ν => s' * t ν + s * t' ν, by fun_prop, fun ν => ?_⟩
      simp only [mul_add, trace_add, map_add, map_mul, ← e, ← e']
      ring
    | smul c _ _ h =>
      obtain ⟨s, hs, t, ht, e⟩ := h
      obtain ⟨⟨a, b⟩, hab : c * φ b = φ a⟩ := IsLocalization.surj (nonZeroDivisors (Iwasawa p T)) c
      refine ⟨s * b, mul_ne_zero hs (nonZeroDivisors.coe_ne_zero b), fun ν => a * t ν, by fun_prop,
        fun ν => ?_⟩
      simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, map_mul, ← e, ← hab]
      ring
  refine continuous_of_dual one_ne_zero fun l => ?_
  obtain ⟨s, hs, t, ht, e⟩ := key (Φ.matrix (l.smulRight v))
  refine ((continuous_const_mul s).isClosedEmbedding (mul_right_injective₀ hs)).continuous_iff.2
    (ht.congr fun ν => IsFractionRing.injective _ (FractionRing (Iwasawa p T)) ?_)
  have : r ν * l.smulRight v = l.smulRight (r ν v) := by ext; simp
  rw [← e, ← map_mul, this, Φ.trace_matrix, trace_smulRight]
  simp [φ]

end MainClauses.AnabelianReciprocity.Tower.Metabelian.Existence
