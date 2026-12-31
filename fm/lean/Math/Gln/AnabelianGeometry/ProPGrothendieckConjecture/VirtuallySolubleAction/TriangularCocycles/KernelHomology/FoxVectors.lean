import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Subquotient.Sum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Finsupp
open scoped Classical MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology
theorem h4_b {C Γ X : Type} [Field C] [IsAlgClosed C] [Group Γ] [AddCommGroup X] [Module C X] {P : Γ → End C X} (an : rAn P) {D Z B Y : Submodule C X} [FiniteDimensional C Y] (sD : isGroupInvariantSubmodule P D) (sZ : isGroupInvariantSubmodule P Z) (sB : isGroupInvariantSubmodule P B) (sY : isGroupInvariantSubmodule P Y) (l : B ≤ Y) :
    ∃ u, annihilatesSubquotient P D Z (single 1 1 - u) ∧ ∀ T' T, isSimpleSubquotient P T' T → (∀ b, annihilatesSubquotient P B Y b → annihilatesSubquotient P T' T b) → (∀ b, annihilatesSubquotient P D Z b → annihilatesSubquotient P T' T b) ∨ annihilatesSubquotient P T' T u := by
  by_contra no
  obtain ⟨R', R, -, r, s, j⟩ := exists_isSimpleSubquotient_of_invariant (P := P) (fun B Y => ¬ ∃ u, annihilatesSubquotient P D Z (single 1 1 - u) ∧ ∀ T' T, isSimpleSubquotient P T' T → (∀ b, annihilatesSubquotient P B Y b → annihilatesSubquotient P T' T b) → (∀ b, annihilatesSubquotient P D Z b → annihilatesSubquotient P T' T b) ∨ annihilatesSubquotient P T' T u)
    (fun _ _ _ _ m _ _ _ k => not_and_or.1 fun ⟨⟨u, u1, u2⟩, v, v1, v2⟩ => k ⟨finsuppConvolution u v, fun c m => by simpa [linearCombination_convolution_of_antiMul an.2, an.1] using add_mem (v1 c m) (sD.kl v _ (u1 c m)), fun T' T t o => (r_spl an t an m o).elim
      (fun o => (u2 _ _ t o).imp_right fun o => r_k2 an o (t.1.kl _)) fun o => (v2 _ _ t o).imp_right (r_k2 an (t.2.1.kl _))⟩)
    (fun S k => k ⟨single 1 1, fun c _ => by simp, fun T' T t o => absurd (o _ fun c m => by simpa [an.1]) (r_one an t)⟩) _ B Y ‹_› rfl sB sY l no
  have : FiniteDimensional C R := finiteDimensional_of_le r
  obtain ⟨_, α, _, f, a1, -, -, a4⟩ := exists_matrices_of_subquotient an s
  have kl : ∀ e, linearCombination C α e = 0 → annihilatesSubquotient P R' R e := fun e z u m => (a4 _ (s.2.1.kl e u m)).1.2 fun j => by
    simp only [r_ap, Finsupp.sum, map_sum, map_smul, (a4 u m).2.2, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (Finset.sum_eq_zero fun i _ => ?_)
    have := congrArg (f i u * ·) ((linearCombination_matrix_apply _ _ i j).symm.trans (congrFun (congrFun z _) _))
    simp only [Finsupp.sum, Finset.mul_sum, Matrix.zero_apply, mul_zero] at this
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  by_cases h : ∀ b, annihilatesSubquotient P D Z b → linearCombination C α b = 0
  · exact j ⟨single 1 1, fun c _ => by simp, fun T' T _ o => .inl fun b k => o b (kl b (h b k))⟩
  · push Not at h
    obtain ⟨a, k, n⟩ := h
    obtain ⟨b, b1, b2⟩ := r_id an sD sZ α.map_mul a1 k n
    exact j ⟨single 1 1 - b, by rwa [sub_sub_cancel], fun T' T _ o => .inr (o _ (kl _ (by simp [b2])))⟩
variable {p : ℕ} [Fact p.Prime] {U Γ : Type} [Group U] [TopologicalSpace U] [Group Γ] {ψ χ : Pt p U}
theorem h4_g {r : Γ →* MulAut U} {N} (e : N = Set.range fun k => ⇑(r k)) {Y} [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ψ)] [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles χ)] (b : IsStableCocycleSubmodule N ψ (TwistedCoboundaries ψ)) (b' : IsStableCocycleSubmodule N χ (TwistedCoboundaries χ)) (z' : IsStableCocycleSubmodule N χ (ContinuousTwistedCocycles χ)) (f : ∀ k y, χ (r k y) = χ y)
    (s : IsStableCocycleSubmodule N ψ Y) (y : yk N ψ Y = Y) (d : OnlyTrivialCommonConstituent N ψ χ) : ∃ b, annihilatesSubquotient (ruP p r) ⊥ (ContinuousTwistedCocycles χ) b ∧ ∀ W (n : ℕ), IsStableCocycleSubmodule N ψ W → W ≤ Y → (∀ c ∈ Y, (linearCombination ℂ_[p] (ruP p r) b ^ n) c ∈ W) → W = Y := by
  have := finiteDimensional_of_le s.2.1
  have an := rAn_ruP (p := p) r
  rw [stable_iff_isGroupInvariantSubmodule e] at b b' z' s
  obtain ⟨u, u1, u2⟩ := h4_b an (D := ⊥) (fun _ c m => by simp [show c = 0 from m]) z'.2.2 b.2.2 s.2.2 s.1
  refine ⟨_, u1, fun W n w l h => by_contra fun o => ?_⟩
  rw [stable_iff_isGroupInvariantSubmodule e] at w
  obtain ⟨T, t1, t⟩ := r_top w.2.2 s.2.2 (l.lt_of_ne o)
  have bt := w.1.trans t1
  refine t.2.2.1.not_ge ((u2 T Y t fun _ k c m => bt (k c m)).elim (fun k => y.ge.trans ((r_spl an t an b'.2.2 k).elim (fun k => sup_le bt (span_le.2 ?_)) fun k => ?_)) fun k c m => ?_)
  · rintro _ ⟨_, o, c, m, rfl⟩
    obtain ⟨g, rfl⟩ := e.le o
    show ruP p r g c - c ∈ T
    have := k (single g 1 - single 1 1) (fun c m => by
      obtain ⟨a, rfl⟩ := mem_span_singleton.1 m
      rw [map_smul]
      exact smul_mem _ _ (funext fun x => by simp [ruP, LinearMap.funLeft_apply, f])) c m
    rwa [map_sub, linearCombination_single, linearCombination_single, one_smul, one_smul, an.1] at this
  · obtain ⟨R', R, r1, r2, sR, j⟩ := jordanHolder_exists_simple_annihilates_iff an t b'.2.2 z'.2.2 z'.1 k
    exact d _ _ _ _ ((Cn_iff_simpleSubquotient_between e).2 ⟨bt, s.2.1, t⟩) ((Cn_iff_simpleSubquotient_between e).2 ⟨r1, r2, sR⟩) (((annihilator_subset_iff_annihilatesSubquotient e).2 fun b => (j b).2).antisymm ((annihilator_subset_iff_annihilatesSubquotient e).2 fun b => (j b).1))
  · have : ∀ n : ℕ, (linearCombination ℂ_[p] (ruP p r) (single 1 1 - u) ^ n) c - c ∈ T := fun n => by
      induction n with
      | zero => simp
      | succ n i => rw [pow_succ', End.mul_apply]; convert sub_mem (t.1.kl (single 1 1 - u) _ i) (k c m) using 1; rw [map_sub _ _ c, sub_sub]; simp [an.1]
    simpa using sub_mem (t1 (h c m)) (this n)
theorem mem_coboundaries_of_vanish_on_ker (n : χ ≠ 1) {c} (m : c ∈ ContinuousTwistedCocycles χ) (k : ψ.ker ≤ χ.ker) (h : ∀ y ∈ ψ.ker, c y = 0) : c ∈ TwistedCoboundaries χ := by
  obtain ⟨v, o⟩ := DFunLike.ne_iff.1 n
  replace o : χ v - 1 ≠ 0 := sub_ne_zero.2 o
  refine mem_span_singleton.2 ⟨c v / (χ v - 1), funext fun u => ?_⟩
  have w : u * v * (v * u)⁻¹ ∈ ψ.ker := by rw [MonoidHom.mem_ker, map_mul, map_mul, mul_comm (ψ u), ← map_mul, ← map_mul]; simp
  have := (mem_Zc_iff_continuous_cocycle.1 m).2 (u * v * (v * u)⁻¹) (v * u)
  rw [inv_mul_cancel_right, h _ w, show χ _ = 1 from k w, (mem_Zc_iff_continuous_cocycle.1 m).2, (mem_Zc_iff_continuous_cocycle.1 m).2] at this
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this
theorem h4_fin [IsTopologicalGroup U] (v : HasFreeFiniteRankHomology p U) (m : ℕ) : {ζ : Pt p U | Continuous ζ ∧ ζ ^ (m + 1) = 1}.Finite := by
  obtain ⟨a1, a2, a3, n, x, ω, a4⟩ := v
  refine .of_finite_image (f := (· ∘ x)) ((Set.Finite.pi' fun _ => (Polynomial.nthRootsFinset (m + 1) (1 : ℂ_[p])).finite_toSet).subset ?_) fun a s b t e =>
    MonoidHom.ext (mem_closed_subgroup_of_generators_mem₄ (show IsUniversalCharacterBasis x ω from ⟨a1, a2, a3, a4⟩) (a.eqLocus b) (isClosed_eq s.1 t.1) (congrFun e))
  rintro _ ⟨ζ, s, rfl⟩ i
  exact (Polynomial.mem_nthRootsFinset m.succ_pos _).2 (DFunLike.congr_fun s.2 (x i))
theorem X_pow_dvd_sub_sum_foxVector {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {h} {x : Fin h ⊕ Fin h → O} {ω : O →* SurfacePowerSeriesRing p h} {y α} (f : IsSurfaceFoxVector x ω y α) {e : SurfacePowerSeriesRing p h →+* PowerSeries ℂ_[p]} (c : ∀ n, Continuous fun f => PowerSeries.coeff n (e f))
    {k : ℕ} {β : O → PowerSeries ℂ_[p]} (d : ∀ n, Continuous fun y => PowerSeries.coeff n (β y)) (z : ∀ s t, PowerSeries.X ^ k ∣ β (s * t) - β s - e (ω s) * β t) : PowerSeries.X ^ k ∣ β y - ∑ i, e (α i) * β (x i) := by
  let I : Ideal (PowerSeries ℂ_[p]) := Ideal.span {PowerSeries.X ^ k}
  have cl : IsClosed (I.toAddSubgroup : Set (PowerSeries ℂ_[p])) := by
    rw [show (I.toAddSubgroup : Set (PowerSeries ℂ_[p])) = ⋂ m, ⋂ _ : m < k, {f | PowerSeries.coeff m f = 0} from Set.ext fun f => by simp [I, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]]
    exact isClosed_iInter fun m => isClosed_iInter fun _ => isClosed_eq (PowerSeries.WithPiTopology.continuous_coeff _ m) continuous_const
  have : T2Space (PowerSeries ℂ_[p] ⧸ I) := inferInstanceAs (T2Space (PowerSeries ℂ_[p] ⧸ I.toAddSubgroup))
  have q : Continuous (Ideal.Quotient.mk I) := continuous_quot_mk
  have ct : ∀ {T : Type} [TopologicalSpace T] {g : T → PowerSeries ℂ_[p]}, (∀ n, Continuous fun t => PowerSeries.coeff n (g t)) → Continuous g := fun a =>
    continuous_iff_continuousAt.2 fun t => (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun n => (a n).tendsto t
  have := f _ ((Ideal.Quotient.mk I).comp e) (q.comp (ct c)) (Ideal.Quotient.mk I ∘ β) (mem_Zc_iff_continuous_cocycle.2 ⟨q.comp (ct d), fun s t => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (by rw [← sub_sub]; exact z s t))⟩)
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (this.trans (by simp only [map_sum, map_mul]; rfl)))
end ProPGrothendieck.VirtuallySolubleAction
