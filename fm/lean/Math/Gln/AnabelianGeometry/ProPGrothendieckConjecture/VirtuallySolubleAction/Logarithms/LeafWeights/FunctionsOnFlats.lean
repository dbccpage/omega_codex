import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.InvariantForm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.Translation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Filter Topology PowerSeries Multiplicative
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem padicInt_smul_mem_of_isClosed {M : Type} [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M] [ContinuousSMul ℤ_[p] M] (D : AddSubgroup M) (c : IsClosed (D : Set M)) (a : ℤ_[p]) {m} (h : m ∈ D) : a • m ∈ D :=
  PadicInt.denseRange_intCast.induction_on (p := fun a : ℤ_[p] => a • m ∈ D) a (c.preimage (by fun_prop)) fun n => by rw [Int.cast_smul_eq_zsmul]; exact D.zsmul_mem h n
theorem sum_smul_map_eq_zero_of_coeff_relation {I J : Type} [Fintype J] (g : J → MvPowerSeries I ℤ_[p]) (c : J → ℂ_[p]) (h : ∀ d, ∑ j, c j * zC p (MvPowerSeries.coeff d (g j)) = 0) {e : MvPowerSeries I ℤ_[p] →+* ℂ_[p]⟦X⟧} (k : Continuous e) : ∑ j, c j • e (g j) = 0 := by
  refine (hasSum_sum fun j _ => ((MvPowerSeries.WithPiTopology.hasSum_of_monomials_self (g j)).map e k).mul_left (C (c j))).unique (by
    convert hasSum_zero with d
    have : ∀ a, e (MvPowerSeries.monomial d a) = C (zC p a) * e (MvPowerSeries.monomial d 1) := fun a => by
      rw [show C (zC p a) = e (MvPowerSeries.C a) from (mvPowerSeries_hom_C_of_continuous k a).symm, ← map_mul, ← MvPowerSeries.smul_eq_C_mul, ← map_smul, smul_eq_mul, mul_one]
    simp only [Function.comp, this (MvPowerSeries.coeff d _), ← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, h, map_zero, zero_mul]) |> (by simpa only [smul_eq_C_mul] using ·)
variable {V : Type} [Group V] [TopologicalSpace V] {B : Set V} {ζ : V →* ℂ_[p]} {R R' : (V →* ℂ_[p]) → Prop}
theorem holdsOffFinitelyManyWalls_imp (h : HoldsOffFinitelyManyWalls B ζ R) (k : ∀ t ∈ FiniteOrderCharacters₂ p V, (∀ b ∈ B, t b = ζ b) → R t → R' t) : HoldsOffFinitelyManyWalls B ζ R' := h.imp fun _ o => ⟨o.1, fun t a b c => k t a b (o.2 t a b c)⟩
theorem Gw_forall_of_fintype {I : Type} [Fintype I] {R : I → (V →* ℂ_[p]) → Prop} (h : ∀ i, HoldsOffFinitelyManyWalls B ζ (R i)) : HoldsOffFinitelyManyWalls B ζ fun t => ∀ i, R i t := by
  choose S h k using h
  exact ⟨Finset.univ.biUnion S, fun y m => (Finset.mem_biUnion.1 m).elim fun i o => h i y o.2, fun t a b c i => k i t a b fun y m => c y (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, m⟩)⟩
theorem holdsOffFinitelyManyWalls_and (h : HoldsOffFinitelyManyWalls B ζ R) (k : HoldsOffFinitelyManyWalls B ζ R') : HoldsOffFinitelyManyWalls B ζ fun t => R t ∧ R' t :=
  holdsOffFinitelyManyWalls_imp (Gw_forall_of_fintype (R := fun b : Bool => cond b R R') (by rintro (_ | _) <;> assumption)) fun _ _ _ o => ⟨o true, o false⟩
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem dim_on_leaf_eq_dim_at_general_point (gg : GG) (ng : ¬ HoldsOffFinitelyManyWalls B ζ fun _ => False) {T Γ : Type} [Group Γ] {r : ℕ} (τ : T → V →* ℂ_[p]) (hT : HoldsOffFinitelyManyWalls B ζ fun t => ∃ a, τ a = t) (R₀ : Subalgebra ℂ_[p] (T → ℂ_[p]⟦X⟧))
    (di : ∀ F ∈ R₀, F = 0 ∨ HoldsOffFinitelyManyWalls B ζ fun t => ∀ a, τ a = t → constantCoeff (F a) ≠ 0) {n} (hn : n ∈ R₀) (n0 : ∀ a, n a ≠ 0) (ρ : T → Γ →* Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧) (hρ : ∀ g i j, n ^ 2 * (fun a => ρ a g i j) ∈ R₀)
    (un : ∀ a, ∀ g ∈ commutator Γ, IsNilpotent ((ρ a g).map constantCoeff - 1)) : (∀ a, ∀ g ∈ commutator Γ, IsNilpotent (ρ a g - 1)) ∧
      HoldsOffFinitelyManyWalls B ζ fun t => ∀ a, τ a = t → ∀ (Ω : Type) [Field Ω] (ι : ℂ_[p]⟦X⟧ →+* Ω), Function.Injective ι → dm (fun g => (ρ a g).map ι) = dm fun g => (ρ a g).map constantCoeff := by
  let S : Subalgebra ℂ_[p] (T → ℂ_[p]⟦X⟧) :=
    { carrier := {F | ∃ k, n ^ k * F ∈ R₀}
      mul_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by convert mul_mem a b using 1; ring⟩
      add_mem' := fun ⟨k, a⟩ ⟨l, b⟩ => ⟨k + l, by convert add_mem (mul_mem (pow_mem hn l) a) (mul_mem (pow_mem hn k) b) using 1; ring⟩
      algebraMap_mem' := fun a => ⟨0, by simp⟩ }
  let e a : S →+* ℂ_[p]⟦X⟧ := (Pi.evalRingHom _ a).comp S.val.toRingHom
  have d : ∀ F : S, F ≠ 0 → HoldsOffFinitelyManyWalls B ζ fun t => ∀ a, τ a = t → constantCoeff (e a F) ≠ 0 := fun ⟨F, k, m⟩ o => (di _ m).elim
    (fun q => (o (Subtype.ext (funext fun a => (mul_eq_zero.1 (congrFun q a)).resolve_left (pow_ne_zero _ (n0 a))))).elim) fun q => holdsOffFinitelyManyWalls_imp q fun t _ _ q a b => right_ne_zero_of_mul ((map_mul constantCoeff ((n ^ k) a) (F a)).symm.trans_ne (q a b))
  have z : ∀ F : S, (∀ a, constantCoeff (e a F) = 0) → F = 0 := fun F h => by_contra fun o => ng (holdsOffFinitelyManyWalls_imp (holdsOffFinitelyManyWalls_and hT (d F o)) fun t _ _ ⟨⟨a, q⟩, k⟩ => k a q (h a))
  have : NoZeroDivisors S := ⟨fun {F F'} h => by_contra fun o => ng (holdsOffFinitelyManyWalls_imp (holdsOffFinitelyManyWalls_and hT (holdsOffFinitelyManyWalls_and (d F (not_or.1 o).1) (d F' (not_or.1 o).2))) fun t _ _ ⟨⟨a, q⟩, k, k'⟩ =>
    mul_ne_zero (k a q) (k' a q) (by rw [← map_mul, ← map_mul, h]; simp))⟩
  have : Nontrivial S := ⟨1, 0, fun h => ng (holdsOffFinitelyManyWalls_imp hT fun t _ _ ⟨a, _⟩ => by simpa using congrArg (e a) h)⟩
  have : IsDomain S := NoZeroDivisors.to_isDomain S
  let σ : Γ →* Matrix (Fin r) (Fin r) S := ⟨⟨fun g => Matrix.of fun i j => ⟨fun a => ρ a g i j, 2, hρ g i j⟩, by
    ext1 i j; ext1; ext1 a; change ρ a 1 i j = e a _; simp [Matrix.one_apply, apply_ite (e a)]⟩, fun g g' => by
    ext1 i j; ext1; ext1 a; change ρ a _ i j = e a _; simp only [Matrix.mul_apply, map_mul, map_sum]; rfl⟩
  have s : ∀ a g, (e a).mapMatrix (σ g) = ρ a g := fun _ _ => rfl
  have u : ∀ g ∈ commutator Γ, IsNilpotent (σ g - 1) := fun g m => ⟨r, Matrix.ext fun i j => z _ fun a => by
    have h1 := Matrix.aeval_self_charpoly ((ρ a g).map constantCoeff - 1)
    rw [sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent (un a g m)).eq_zero, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h1
    have := map_pow (constantCoeff.comp (e a)).mapMatrix (σ g - 1) r
    rw [map_sub, map_one] at this
    exact congrFun₂ (this.trans h1) i j⟩
  let : Algebra ℚ S := ((algebraMap ℂ_[p] S).comp (algebraMap ℚ ℂ_[p])).toAlgebra
  obtain ⟨δ, d0, m, h⟩ := gg S Γ r σ u
  refine ⟨fun a g m => by simpa only [map_sub, map_one, s] using (u g m).map (e a).mapMatrix, holdsOffFinitelyManyWalls_imp (d δ d0) fun t _ _ k a q Ω _ ι i => ?_⟩
  exact (h Ω (ι.comp (e a)) fun o => k a q (by rw [i (o.trans ι.map_zero.symm), map_zero])).trans (h _ (constantCoeff.comp (e a)) (k a q)).symm
variable [IsTopologicalGroup V] {I : Type} [Fintype I] {z : I → V} {χ : V →* MvPowerSeries I ℤ_[p]} (u : IsUniversalCharacterBasis z χ) (sa : IsCutOutByPadicHoms p B)
include u sa
omit [IsTopologicalGroup V] in
theorem exists_surjective_padic_hom_ker_eq : ∃ (J : Type) (_ : Fintype J) (l : V →* Multiplicative (J → ℤ_[p])), Continuous l ∧ Function.Surjective l ∧ ∀ y, l y = 1 ↔ y ∈ B := by
  have := u.1
  let Λ := {l : V →* Multiplicative ℤ_[p] // Continuous l ∧ ∀ b ∈ B, l b = 1}
  let l : V →* Multiplicative (Λ → ℤ_[p]) := .mk' (fun y => ofAdd fun m => (m.1 y).toAdd) fun a b => by simp only [map_mul]; rfl
  have c : Continuous l := continuous_pi fun m : Λ => m.2.1
  let L := Fintype.linearCombination ℤ_[p] fun i => (l (z i)).toAdd
  have m : ∀ y, (l y).toAdd ∈ L.range := mem_closed_subgroup_of_generators_mem₄ u (L.range.toAddSubgroup.toSubgroup.comap l) ((isCompact_range L.continuous_on_pi).isClosed.preimage c) fun i => ⟨Pi.single i 1, by simp [L]⟩
  let b := (Module.finBasis ℤ_[p] L.range).equivFun
  have cb : Continuous b := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := b.symm.toEquiv) b.symm.toLinearMap.continuous_on_pi
  refine ⟨_, inferInstance, .mk' (fun y => ofAdd (b ⟨_, m y⟩)) fun y y' => congrArg ofAdd ((congrArg b (Subtype.ext (congrArg toAdd (map_mul l y y')))).trans (map_add b _ _)), cb.comp (c.subtype_mk _), fun t => ?_, fun y => ?_⟩
  · obtain ⟨⟨_, a, rfl⟩, h⟩ := b.surjective t.toAdd
    obtain ⟨y, e⟩ : L a ∈ l.range.toAddSubgroup' := by
      rw [Fintype.linearCombination_apply]
      exact sum_mem fun i _ => padicInt_smul_mem_of_isClosed _ (isCompact_range c).isClosed _ ⟨z i, rfl⟩
    exact ⟨y, congrArg ofAdd ((congrArg b (Subtype.ext (congrArg toAdd e))).trans h)⟩
  · refine (b.map_eq_zero_iff.trans Subtype.ext_iff).trans ⟨fun h => by_contra fun n => ?_, fun h => funext fun m => m.2.2 y h⟩
    obtain ⟨m, a, q, k⟩ := sa y n
    exact q (congrFun h ⟨m, a, k⟩)
theorem eq_zero_or_ne_zero_at_general_points (mk : FiniteOrderZerosOnWalls) (hζ : ζ ∈ FiniteOrderCharacters₂ p V) {N : ℕ} (hN : ζ ^ (N + 1) = 1) {x : V → ℂ_[p]} (xB : ∀ b ∈ B, x b = 0) (ev : (V →* ℂ_[p]) → MvPowerSeries I ℤ_[p] →+* ℂ_[p]⟦X⟧)
    (hev : ∀ t ∈ FiniteOrderCharacters₂ p V, Continuous (ev t) ∧ ∀ y, ev t (χ y) = t y • rescale (x y) (exp ℂ_[p])) {T : Type} (τ : T → V →* ℂ_[p]) (hτ : ∀ a, τ a ∈ FiniteOrderCharacters₂ p V ∧ ∀ b ∈ B, τ a b = ζ b) :
    ∀ F ∈ Algebra.adjoin ℂ_[p] (Set.range (Pi.ringHom fun a => ev (τ a))), F = 0 ∨ HoldsOffFinitelyManyWalls B ζ fun t => ∀ a, τ a = t → constantCoeff (F a) ≠ 0 := by
  have := u.1
  obtain ⟨J, _, l, cl, sl, kl⟩ := exists_surjective_padic_hom_ker_eq u sa
  obtain ⟨ω, cω, hω⟩ := exists_character_single_eq_one_add_X (p := p) (I := J)
  choose y hy using sl
  have c1 : ∀ t, MvPowerSeries.constantCoeff (χ t) = 1 := mem_closed_subgroup_of_generators_mem₄ u ((MvPowerSeries.constantCoeff.toMonoidHom.comp χ).eqLocus 1)
    (isClosed_eq ((MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp u.2.2.2.1) continuous_const) fun i => show MvPowerSeries.constantCoeff (χ _) = 1 by simp [u.2.2.2.2.1]
  obtain ⟨σ, cσ, hσ⟩ := exists_continuous_eval_mvPowerSeries (fun a : J => χ (y (ofAdd (Pi.single a 1))) - 1) fun a => by simp [c1]
  have z1 : ∀ t, ζ t * ζ t ^ N = 1 := fun t => by rw [← pow_succ']; exact DFunLike.congr_fun hN t
  have ch : ∀ a, τ a * ζ ^ N ∈ FiniteOrderCharacters₂ p V := fun a => IsLocallyConstant.mul (hτ a).1 (hζ.comp (· ^ N))
  have qm := cl.isClosedMap.isQuotientMap cl fun t => ⟨_, hy t⟩
  have ds : ∀ (M : Type) [Monoid M] (f : V →* M), (∀ b ∈ B, f b = 1) → ∃ g : _ →* M, ∀ t, g (l t) = f t := fun M _ f h =>
    ⟨(Units.coeHom M).comp (l.liftOfRightInverse y hy ⟨f.toHomUnits, fun b m => Units.ext (h b ((kl b).1 m))⟩), fun t => by simp⟩
  let E := Pi.ringHom fun a => (ev (τ a * ζ ^ N)).comp σ
  have cE : ∀ a, Continuous ((ev (τ a * ζ ^ N)).comp σ) := fun a => (hev _ (ch a)).1.comp cσ
  have hE : ∀ t a, ev (τ a) (χ t) = ζ t • E (ω (l t)) a := fun t a => by
    obtain ⟨g, hg⟩ := ds _ ((ev (τ a * ζ ^ N)).toMonoidHom.comp χ) fun b m => ((hev _ (ch a)).2 b).trans (by simp [xB b m, (hτ a).2 b m, z1])
    have : ((ev (τ a * ζ ^ N)).comp σ).toMonoidHom.comp ω = g := padicInt_pi_monoidHom_ext_of_continuous ((cE a).comp cω) (qm.continuous_iff.2 (((hev _ (ch a)).1.comp u.2.2.2.1).congr fun t => (hg t).symm)) fun i => by
      rw [← hy (ofAdd _), hg, hy]; simp [hω, hσ]
    rw [show E (ω (l t)) a = _ from (DFunLike.congr_fun this _).trans ((hg t).trans ((hev _ (ch a)).2 t)), (hev _ (hτ a).1).2, smul_smul, MonoidHom.mul_apply, mul_left_comm, MonoidHom.pow_apply, z1, mul_one]
  have : CompactSpace (MvPowerSeries J ℤ_[p]) := Pi.compactSpace
  have f := (IsLocallyConstant.range_finite hζ).fintype
  let L : (Set.range ζ → MvPowerSeries J ℤ_[p]) →+ T → ℂ_[p]⟦X⟧ := .mk' (fun g => ∑ t, t.1 • E (g t)) fun _ _ => by simp [Finset.sum_add_distrib]
  have cL : Continuous L := continuous_finsetSum _ fun t _ => continuous_pi fun a => (((cE a).comp (continuous_apply t)).const_mul (C t.1)).congr fun g => (smul_eq_C_mul ..).symm
  intro F m
  replace m : F ∈ Algebra.adjoin ℂ_[p] (Set.range E) := Algebra.adjoin_le (Set.range_subset_iff.2 fun g => by
    obtain ⟨g, b⟩ : _ ∈ L.range := DenseRange.induction_on (p := fun g => (Pi.ringHom fun a => ev (τ a)) g ∈ L.range) (denseRange_linearCombination_character u) g
      ((isCompact_range cL).isClosed.preimage (continuous_pi fun a => (hev _ (hτ a).1).1)) fun a => by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
      refine sum_mem fun t _ => ?_
      rw [map_zsmul]
      refine L.range.zsmul_mem ⟨Pi.single ⟨_, t, rfl⟩ (ω (l t)), .trans ?_ (funext (hE t)).symm⟩ _
      simp [L, Pi.single_apply, apply_ite E]; rfl
    rw [← b]
    exact Subalgebra.sum_mem _ fun t _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _) m
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, show Set.range E = MonoidHom.mrange E from rfl, Submonoid.closure_eq] at m
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 m
  choose g' hg using fun j => (g j).2
  have hF : ∀ a, (∑ j, c j • (g j).1) a = ∑ j, c j • (ev (τ a * ζ ^ N)).comp σ (g' j) := fun a => by
    rw [Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ => congrArg (c j • ·) (congrFun (hg j).symm a)
  by_cases o : ∀ d, ∑ j, c j * zC p (MvPowerSeries.coeff d (g' j)) = 0
  · exact .inl (funext fun a => (hF a).trans (sum_smul_map_eq_zero_of_coeff_relation g' c o (cE a)))
  obtain ⟨k, o⟩ := not_forall.1 o
  obtain ⟨S, s1, s2⟩ := mk p _ _ g' c k o
  refine .inr ⟨S.image (y · ^ (N + 1)), fun t m q => ?_, fun t _ _ q a e => ?_⟩
  · obtain ⟨t, m', rfl⟩ := Finset.mem_image.1 m
    rw [← kl, map_pow, hy] at q
    exact s1 t m' ((pow_eq_one_iff_left N.succ_ne_zero).1 q)
  obtain ⟨ψ, hψ⟩ := ds _ (τ a * ζ ^ N) fun b m => by simp [(hτ a).2 b m, z1]
  have := s2 ψ (fun s => qm.isOpen_preimage.1 (by rw [← Set.preimage_comp, show ψ ∘ l = _ from funext hψ]; exact ch a s)) (by simp) (fun s m k => q _ (Finset.mem_image_of_mem _ m) (by
    rw [← hy s, hψ, e] at k
    rw [map_pow, show t (y s) = ζ (y s) by rw [← mul_one (ζ _), ← k, MonoidHom.mul_apply, mul_left_comm, MonoidHom.pow_apply, z1, mul_one]]; exact DFunLike.congr_fun hN _))
    (constantCoeff.comp ((ev (τ a * ζ ^ N)).comp σ)) ((MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp (cE a)) fun i => by
      rw [← hy (ofAdd _), hψ]; simp only [RingHom.comp_apply, hσ, map_sub, map_one, add_sub_cancel]; exact (congrArg _ ((hev _ (ch a)).2 _)).trans (by rw [← coeff_zero_eq_constantCoeff_apply, map_smul, coeff_rescale]; simp)
  rw [hF, map_sum]
  simpa only [smul_eq_C_mul, map_mul, constantCoeff_C, RingHom.comp_apply] using this
end ProPGrothendieck.VirtuallySolubleAction
