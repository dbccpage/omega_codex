import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ZariskiDensity.TangentVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Main

noncomputable section
namespace ProPGrothendieck.IR
open ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceGroupOuterActions
open scoped Classical

theorem im_inf (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω}
    (j : Q →* E) (π : E →* (Ω ≃ₐ[F] Ω)) {g : ℕ} (a b : Fin g → Q) (hi : Function.Injective j) (κ : E →* MulAut Q) (hκ : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    (con : ∀ e, Continuous (κ e)) (i : Fin g) (l : Q →* Multiplicative ℤ_[p]) (hl : Continuous l) (h1 : (l (a i)).toAdd = 1) (s : SurfaceActionLimitTower.HasOpenSymplecticImage₃ p j π a b) :
    (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0 := by
  by_contra z
  obtain ⟨N, s⟩ := s
  obtain ⟨e, c, e1, e2, e3⟩ := s a (fun k => b k * a k ^ p ^ N)
    (fun l m _ _ => Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, nsmul_eq_mul]; ring)
    fun l _ k => ⟨by simp, (l (a k)).toAdd, by simp⟩
  obtain rfl : c = κ e := funext fun x => hi ((e2 x).trans (hκ e x).symm)
  obtain ⟨n, n0, -, hn, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero z (a := e) e1
  let T : Subgroup E :=
    { carrier := {u | ∀ q, l (κ u q) = l q}
      one_mem' := fun q => by simp
      mul_mem' := fun {u v} hu hv q => by rw [map_mul, MulAut.mul_apply, hu, hv]
      inv_mem' := fun {u} hu q => by rw [← hu, ← MulAut.mul_apply, ← map_mul]; simp }
  have hT : j.range ⊔ Subgroup.centralizer (j.range : Set E) ≤ T := sup_le
    (by rintro _ ⟨y, rfl⟩ q; rw [show κ (j y) q = y * q * y⁻¹ from hi (by simp [hκ])]; simp)
    fun u hu q => by rw [show κ u q = q from hi (by rw [hκ, ← hu _ ⟨q, rfl⟩]; simp)]
  have key : ∀ m : ℕ, (l (κ (e ^ m) (a i))).toAdd = 1 ∧ (l (κ (e ^ m) (b i))).toAdd = (l (b i)).toAdd + m * (p : ℤ_[p]) ^ N := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      obtain ⟨x, y⟩ := e3 (l.comp (κ (e ^ m)).toMonoidHom) (hl.comp (con _)) i
      rw [pow_succ, map_mul, MulAut.mul_apply, MulAut.mul_apply]
      refine ⟨(congrArg _ x).trans ih.1, (congrArg _ y).trans ?_⟩
      rw [map_mul, map_pow _ (a i), toAdd_mul, toAdd_pow]
      erw [ih.1, ih.2]
      simp only [nsmul_eq_mul]; push_cast; ring
  have := (key n).2
  rw [hT hn] at this
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp [hp, n0.ne'] at this

theorem im_of (hI : IrreducibleLayersCriterion) : IrreducibleLayersExample := by
  intro p _ r d hp hr hd H
  obtain ⟨hK, X⟩ := OpenSubgroupCriterionFirstCase.cyclotomicSecondHomologyMembers_holds p r d hp hr hd
  refine X ?_
  intro Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g a b j π h1 h2 hs hpro hj hi h7 h8 hk h0 e1 e2 _ h s
  refine H Ω Q E F A R j π h1 h2 hj hi h7 h8 hk h0 g a b hs hpro h e1 e2 ((hI p _ hp hK Ω Q E F A R j π h1 h2 hj hi h7 h8 hk h0 g a b hs hpro h).2
    ⟨OpenSubgroupCriterionFirstCase.oneFibre_or_openImage_with_members.1 p _ hp hK Ω Q E F A R g a b j π h1 h2 hs hpro hj hi h7 h8 hk h0 (.inr ⟨h, s⟩), ?_⟩)
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨l, p1, p2, -⟩ := exists_dual_basis_additive_characters Y
  let i : Fin g := ⟨0, zero_lt_two.trans_le hs.1⟩
  exact im_inf p j π a b hi κ hκ (fun e => (hj.isClosedEmbedding hi).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hκ]; fun_prop)) i
    (surfaceCharacterOfAdditive (Y := Y) _ (p1 (.inl i))).1 (surfaceCharacterOfAdditive (Y := Y) _ (p1 (.inl i))).2 ((p2 (.inl i) (.inl i)).trans (Matrix.one_apply_eq _)) s
end ProPGrothendieck.IR
