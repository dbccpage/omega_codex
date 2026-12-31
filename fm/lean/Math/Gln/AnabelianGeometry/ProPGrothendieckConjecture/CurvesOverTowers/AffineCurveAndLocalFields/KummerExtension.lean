import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.PrincipalIdeals

namespace ProPGrothendieck.CurvesOverTowers
open ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem algebraMap_padic_mem_of_isClosed_subfield {E : Subfield ℂ_[p]} (c : IsClosed (E : Set ℂ_[p])) (q : ℚ_[p]) : algebraMap ℚ_[p] ℂ_[p] q ∈ E :=
  (Padic.denseRange_ratCast p).induction_on q (c.preimage (continuous_algebraMap _ _)) fun r => by rw [map_ratCast]; exact SubfieldClass.ratCast_mem E r
theorem coe_mem_algebraicClosure_of_isClosed_subfield {E : Subfield ℂ_[p]} (c : IsClosed (E : Set ℂ_[p])) (a : Qb p) : (a : ℂ_[p]) ∈ algebraicClosure E ℂ_[p] := by
  let i := (algebraMap ℚ_[p] ℂ_[p]).codRestrict E (algebraMap_padic_mem_of_isClosed_subfield c)
  obtain ⟨f, f0, hf⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) a
  refine mem_algebraicClosure_iff.2 ⟨f.map i, (Polynomial.map_ne_zero_iff i.injective).2 f0, ?_⟩
  rw [aeval_def, eval₂_map, show (algebraMap E ℂ_[p]).comp i = algebraMap ℚ_[p] ℂ_[p] from rfl, ← aeval_def, PadicComplex.coe_eq, aeval_algebraMap_apply, hf, map_zero]
theorem exists_galois_smul_eq_of_norm_algebraMap_eq {E : Subfield ℂ_[p]} (c : IsClosed (E : Set ℂ_[p])) (J : algebraicClosure E ℂ_[p] →+* ℂ_[p]) (h : ∀ e : E, ‖J (algebraMap E _ e)‖ = ‖e‖) : ∃ τ : padicAbsGaloisGroup p, ∀ z, τ • z.1 = J z := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  let _ : NontriviallyNormedField E := ⟨⟨(p : E)⁻¹, by rw [norm_inv]; show 1 < ‖(p : ℂ_[p])‖⁻¹; rwa [padicComplex_norm_prime₄, inv_inv]⟩⟩
  have : CompleteSpace E := c.completeSpace_coe
  have : IsUltrametricDist E := ⟨fun a b c => IsUltrametricDist.dist_triangle_max a.1 b.1 c.1⟩
  have un (J : algebraicClosure E ℂ_[p] →+* ℂ_[p]) (h : ∀ e : E, ‖J (algebraMap E _ e)‖ = ‖e‖) z : ‖J z‖ = spectralNorm E _ z :=
    spectralNorm_unique_field_norm_ext (f := (NormedField.toAbsoluteValue ℂ_[p]).comp J.injective) h z
  have iso z : ‖J z‖ = ‖z.1‖ := (un J h z).trans (un (algebraicClosure E ℂ_[p]).val.toRingHom (fun _ => rfl) z).symm
  let k : Qb p →+* ℂ_[p] := J.comp ((algebraMap (Qb p) ℂ_[p]).codRestrict _ (coe_mem_algebraicClosure_of_isClosed_subfield c))
  have kn a : ‖k a‖ = ‖a‖ := (iso _).trans (norm_algebraMap' ℂ_[p] a)
  have kq (q : ℚ_[p]) : k (algebraMap _ _ q) = algebraMap _ _ q := (Padic.denseRange_ratCast p).induction_on q
    (isClosed_eq ((AddMonoidHomClass.isometry_of_norm k kn).continuous.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)) fun r => by simp only [map_ratCast]
  let k' : Qb p →ₐ[ℚ_[p]] ℂ_[p] := ⟨k, kq⟩
  let τ := k'.restrictNormal' (Qb p)
  have kt a : ((τ a : Qb p) : ℂ_[p]) = k a := k'.restrictNormal_commutes (Qb p) a
  refine ⟨τ, fun z => eq_of_forall_dist_le fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt z.1 hε
  refine (IsUltrametricDist.dist_triangle_max _ (τ • (a : ℂ_[p])) _).trans (max_le (by rw [dist_padicAbsGalois_smul]; exact ha.le) ?_)
  rw [padicAbsGalois_smul_coe, kt, dist_comm, dist_eq_norm]
  exact ((congrArg _ (map_sub J z ⟨a, coe_mem_algebraicClosure_of_isClosed_subfield c a⟩).symm).trans (iso _)).trans_le ((dist_eq_norm _ _).symm.trans_le ha.le)
theorem kummerClosedFieldProperty_holds : KummerClosedFieldProperty := by
  intro p _ _ I x
  refine ⟨fun x' => ?_, fun u hu => ?_⟩
  · rw [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_eq (continuous_padicAbsGalois_orbit _) continuous_const
  have c : IsClosed (ClosedSubfieldGeneratedBy x : Set ℂ_[p]) := Subfield.isClosed_topologicalClosure _
  have := IsAlgClosure.isGalois (ClosedSubfieldGeneratedBy x) (algebraicClosure (ClosedSubfieldGeneratedBy x) ℂ_[p])
  obtain ⟨e, he⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ClosedSubfieldGeneratedBy x) (⟨u, coe_mem_algebraicClosure_of_isClosed_subfield c u⟩ : algebraicClosure (ClosedSubfieldGeneratedBy x) ℂ_[p])).2 fun g => by
    obtain ⟨τ, h⟩ := exists_galois_smul_eq_of_norm_algebraMap_eq c ((algebraicClosure (ClosedSubfieldGeneratedBy x) ℂ_[p]).val.toRingHom.comp g) fun e => congrArg (fun z : algebraicClosure (ClosedSubfieldGeneratedBy x) ℂ_[p] => ‖z.1‖) (g.commutes e)
    refine Subtype.ext ((h _).symm.trans ((padicAbsGalois_smul_coe τ u).trans (congrArg _ (hu τ fun i => ?_))))
    let y : ClosedSubfieldGeneratedBy x := ⟨x i, Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨i, rfl⟩)⟩
    exact (h (algebraMap _ _ y)).trans (congrArg Subtype.val (g.commutes y))
  exact Set.mem_of_eq_of_mem (congrArg Subtype.val he).symm e.2
end ProPGrothendieck.CurvesOverTowers
