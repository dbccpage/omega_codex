import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.CompleteExtension
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ScalarEmbedding
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.L MC
variable {p : ℕ} [hp : Fact p.Prime] {E K : PField p} [FiniteDimensional ℚ_[p] E] {W : Type} [CommRing W] [IsScal p W] [I : Ints p W]

theorem exists_ringHom_periodRing (hw : ∀ w : Z.K.Witt p, ∃ x, I.e x = (w : ℂ_[p])) (hj : ∀ a : An.NormalClosureIntegers E, ∃ x, I.e x = algebraMap (PadicAlgCl p) ℂ_[p] a) (le : K ≤ E) :
    ∃ j : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p K →+* W, ∀ a, I.e (j a) = a.1 := by
  suffices h : ∀ a : ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p K, ∃ x, I.e x = a.1 by
    choose j h using h
    exact ⟨⟨⟨⟨j, I.inj (by simp [h])⟩, fun _ _ => I.inj (by simp [h])⟩, I.inj (by simp [h]), fun _ _ => I.inj (by simp [h])⟩, h⟩
  refine fun a => mem_range I.inj I.point (fun _ => Ints.norm_lt_iff) a.2.2 (closure_mono ((Subring.closure_le (t := (Subfield.closure _).toSubring)).2 ?_) a.2.1)
  rintro y (⟨τ, b, rfl⟩ | ⟨n, pos, k⟩)
  · let N := IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p)
    let i : K →ₐ[ℚ_[p]] N := IntermediateField.inclusion (le.trans E.le_normalClosure)
    let c : N →ₐ[ℚ_[p]] ℂ_[p] := (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) _).comp N.val
    obtain ⟨z, e⟩ := (Normal.splits (F := ℚ_[p]) inferInstance (i b)).mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero_of_finite _ _))
      (i := c.toRingHom) (x := τ b) (by
        rw [Polynomial.map_map, minpoly.algHom_eq i i.injective, AlgHom.toRingHom_eq_coe, c.comp_algebraMap, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
        exact minpoly.aeval_algHom _ τ b)
    obtain ⟨n, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt (p := p))).mul_const ‖τ b‖).eventually_le_const
      (by simp : _ < (1 : ℝ))).exists
    have eq : c.toRingHom (p ^ n * z) = p ^ n * τ b := by rw [map_mul, map_pow, map_natCast, e]
    obtain ⟨x, hx⟩ := hj ⟨_, (p ^ n * z : N).2, show ‖c.toRingHom (p ^ n * z)‖ ≤ 1 by rwa [eq, norm_mul, norm_pow]⟩
    rw [← mul_div_cancel_left₀ (τ b) (NeZero.ne ((p : ℂ_[p]) ^ n))]
    exact Subfield.div_mem _ (Subfield.subset_closure ⟨x, hx.trans eq⟩) (pow_mem (natCast_mem _ _) _)
  obtain rfl | ne := eq_or_ne y 0; · exact zero_mem _
  obtain ⟨m, s⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ n))
  rw [s, pow_succ, mul_eq_right₀ ne] at k
  exact Subfield.subset_closure (hw ⟨y, Subring.le_topologicalClosure _ (Subring.subset_closure
    ⟨m, fun d => hp.out.not_dvd_one ((Nat.dvd_add_right d).1 (s ▸ dvd_pow_self p pos.ne')), k⟩)⟩)

end ArtinAllFields.EF.ParallelLoci
