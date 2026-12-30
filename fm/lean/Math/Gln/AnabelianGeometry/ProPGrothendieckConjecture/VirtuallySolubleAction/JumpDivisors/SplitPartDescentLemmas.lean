import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.RegularPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FibreGenericPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.CosetAverage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Matrix
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime]
theorem splitPartDescent_f {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) : fibreFunctionsProperty p V := by
  rintro ψ _ c rfl a m
  refine ⟨fibreFunction_eq_zero_of_finiteOrderCharacters c f f m, fun b n o => by_contra fun k => ?_⟩
  simp only [not_or, not_forall, exists_prop] at k
  obtain ⟨χ, d, e⟩ := exists_common_point_ne_zero_on_fibre c f f (cond · a b) (Bool.rec n m) (Bool.rec k.2 k.1)
  exact mul_ne_zero (e true) (e false) (o χ d)
theorem mul_finiteOrderCharacter_translation_inverse {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (f : HasFreeFiniteRankHomology p V) {ζ : Pt p V} (z : ζ ∈ FiniteOrderCharacters₂ p V) : jM (· * ζ) ∧ jM (· * inverseValuedCharacter ζ) ∧ (∀ ψ, ψ * ζ * inverseValuedCharacter ζ = ψ) ∧ ∀ ψ, ψ * inverseValuedCharacter ζ * ζ = ψ :=
  have := f.1
  ⟨jM_of_twisted_pullback f id z continuous_id fun _ _ => rfl, jM_of_twisted_pullback f id (ζ := inverseValuedCharacter ζ) (IsLocallyConstant.comp z (·⁻¹)) continuous_id fun _ _ => rfl, fun ψ => by rw [mul_assoc, mul_eq_one_iff_eq_jI.2 rfl, mul_one],
    fun ψ => by rw [mul_right_comm, mul_assoc, mul_eq_one_iff_eq_jI.2 rfl, mul_one]⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O U : Subgroup Q} (h : IsOpenAbelianQuotient O U) {ψ ω ζ : Pt p U} {R : Fa p U}
theorem mem_ch_of_comp_jj_eq_one (e : ζ.comp (jj h) = 1) : ζ ∈ FiniteOrderCharacters₂ p U := mem_finiteOrderCharacters_of_isOpen_le_ker (U := O.subgroupOf U) (h.1.preimage continuous_subtype_val) fun y m => (DFunLike.congr_fun e (⟨y, m⟩ : O) :)
omit [IsTopologicalGroup Q] in
theorem mul_comp_inclusion_eq_of_comp_eq_one (e : ζ.comp (jj h) = 1) : (ψ * ζ).comp (jj h) = ψ.comp (jj h) := by rw [MonoidHom.mul_comp, e, mul_one]
omit [IsTopologicalGroup Q] in
theorem map_restriction_le_inducedFamily : (R ψ).map (restrictionToLayer h) ≤ up h.2.1 R ψ := le_iSup₂_of_le 1 rfl (by rw [mul_one])
theorem exists_eq_conj_and_continuous_of_mem {θ : Pt p O} {k} (m : k ∈ rs (U.map MulAut.conj) O) : ∃ u, k = jk h u ∧ Continuous k := by
  obtain ⟨_, ⟨u, a, rfl⟩, e⟩ := m
  exact ⟨⟨u, a⟩⁻¹, funext fun y => Subtype.ext (by simp [jk, e]), continuous_induced_rng.2 ((by fun_prop : Continuous fun y : O => u * y * u⁻¹).congr fun y => (e y).symm)⟩
theorem st_rs_conj_cocycles (c : Continuous ψ) : IsStableCocycleSubmodule (rs (U.map MulAut.conj) O) (ψ.comp (jj h)) (ContinuousTwistedCocycles (ψ.comp (jj h))) := ⟨coboundaries_le_cocycles_of_continuous (c.comp (continuous_jj₃ h)), le_rfl, fun k m v o => by
  obtain ⟨u, rfl, d⟩ := exists_eq_conj_and_continuous_of_mem h (θ := ψ.comp (jj h)) m
  exact comp_mem_cocycles_of_invariant _ d (character_comp_conj_eq h ψ u) o⟩
theorem splitPartDescent_of_jP [CompactSpace Q] {J : Type} [Fintype J] {x : J → U} (kp : jP (p := p) x) (cψ : Continuous ψ) (cω : Continuous ω) (e : ω * ψ = 1) (n : ω.comp (jj h) ≠ 1) (z : ∀ θ, R θ ≤ ContinuousTwistedCocycles θ)
    (r : ∀ ζ θ : Pt p U, ζ.comp (jj h) = 1 → ψ * ζ * θ = 1 → R (ψ * ζ) ⊓ pq (ψ * ζ) (R θ) = TwistedCoboundaries (ψ * ζ)) (β : (O → ℂ_[p]) →ₗ[ℂ_[p]] (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hβ : ∀ v ∈ ContinuousTwistedCocycles (ω.comp (jj h)), ∀ c ∈ ContinuousTwistedCocycles (ψ.comp (jj h)), (∃ b, IsCupProductPrimitive₂ (ω.comp (jj h)) (ψ.comp (jj h)) v c b) ↔ β v c = 0) (pf : pq (ψ.comp (jj h)) (ContinuousTwistedCocycles (ω.comp (jj h))) = TwistedCoboundaries (ψ.comp (jj h)))
    {c} (m : c ∈ up h.2.1 R ψ) (o : ∀ v ∈ up h.2.1 R ω, β v c = 0) : c ∈ TwistedCoboundaries (ψ.comp (jj h)) := by
  obtain ⟨κ, -, kp⟩ := kp
  replace kp := fun {ζ ξ : Pt p U} (a : ζ.comp (jj h) = 1) (b : ξ.comp (jj h) = 1) => kp (ω * ξ) (ψ * ζ) (cω.mul (mem_ch_of_comp_jj_eq_one h b).continuous) (cψ.mul (mem_ch_of_comp_jj_eq_one h a).continuous)
  simp only [mul_mul_mul_comm ω, e, one_mul] at kp
  have rβ {ζ ξ : Pt p U} (a : ζ.comp (jj h) = 1) (b : ξ.comp (jj h) = 1) {v d} (i : v ∈ ContinuousTwistedCocycles (ω * ξ)) (j : d ∈ ContinuousTwistedCocycles (ψ * ζ)) (k : ∃ b, IsCupProductPrimitive₂ (ω * ξ) (ψ * ζ) v d b) : β (restrictionToLayer h v) (restrictionToLayer h d) = 0 := by
    rw [← mul_comp_inclusion_eq_of_comp_eq_one h (ψ := ψ) a, ← mul_comp_inclusion_eq_of_comp_eq_one h (ψ := ω) b] at hβ
    exact (hβ _ (restrict_mem_cocycles h i) _ (restrict_mem_cocycles h j)).1 (k.elim fun b k => ⟨restrictionToLayer h b, k.1.comp (continuous_jj₃ h), fun y z => k.2 (jj h y) (jj h z)⟩)
  obtain ⟨f, f1, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 m
  replace f1 (ζ) : f ζ = 0 ∨ ζ.comp (jj h) = 1 ∧ ∃ d ∈ R (ψ * ζ), restrictionToLayer h d = f ζ := by
    have := f1 ζ
    by_cases a : ζ.comp (jj h) = 1
    · rw [iSup_pos a] at this; exact .inr ⟨a, this⟩
    · rw [iSup_neg a] at this; exact .inl this
  refine sum_mem fun ζ s => ?_
  obtain i | ⟨a, d, d1, d2⟩ := f1 ζ
  · change f ζ ∈ _
    rw [i]
    exact zero_mem _
  have b : (inverseValuedCharacter ζ).comp (jj h) = 1 := MonoidHom.ext fun y => inv_eq_one.2 (DFunLike.congr_fun a y)
  have e1 : inverseValuedCharacter ζ * ζ = 1 := (mul_comm _ _).trans (mul_eq_one_iff_eq_jI.2 rfl)
  obtain ⟨-, -, k⟩ := (kp a b).2 e1
  have e2 : ψ * ζ * (ω * inverseValuedCharacter ζ) = 1 := by rw [mul_comm, mul_mul_mul_comm, e, e1, mul_one]
  change f ζ ∈ _
  rw [← d2]
  by_cases t : d ∈ pq (ψ * ζ) (R (ω * inverseValuedCharacter ζ))
  · obtain ⟨s, rfl⟩ := mem_bc_iff_smul.1 ((r ζ _ a e2).le ⟨d1, t⟩)
    rw [← mul_comp_inclusion_eq_of_comp_eq_one h a]
    exact mem_bc_iff_smul.2 ⟨s, rfl⟩
  rw [mem_pq_iff_of_mul_eq_one (χ := ω * inverseValuedCharacter ζ) fun y => (DFunLike.congr_fun ((mul_comm _ _).trans e2) y :), and_iff_right (z _ d1)] at t
  simp only [not_forall] at t
  obtain ⟨v, v1, v2⟩ := t
  rw [k v (z _ v1) d (z _ d1)] at v2
  have v3 := o _ ((le_iSup₂_of_le (inverseValuedCharacter ζ) b le_rfl : (R (ω * inverseValuedCharacter ζ)).map (restrictionToLayer h) ≤ up h.2.1 R ω) (Submodule.mem_map_of_mem v1))
  have v4 (ξ) (l : ξ ≠ ζ) : β (restrictionToLayer h v) (f ξ) = 0 := by
    obtain i | ⟨a', d', i, j⟩ := f1 ξ
    · rw [i, map_zero]
    · rw [← j]
      exact rβ a' b (z _ v1) (z _ i) ((kp a' b).1 (fun u => l ((mul_eq_one_iff_eq_jI.1 u).trans (mul_eq_one_iff_eq_jI.1 e1).symm)) _ (z _ v1) _ (z _ i))
  replace v3 : β (restrictionToLayer h v) (restrictionToLayer h d) = 0 := by rwa [Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem ζ s fun ξ _ => v4 ξ, ← d2] at v3
  have d3 := restrict_mem_cocycles h (z _ d1)
  rw [mul_comp_inclusion_eq_of_comp_eq_one h a] at d3
  refine pf.le ((mem_pq_iff_of_mul_eq_one (χ := ω.comp (jj h)) fun y => (DFunLike.congr_fun e (jj h y) :)).2 ⟨d3, fun w w1 => (hβ w w1 _ d3).2 ?_⟩)
  have u0 := (finrank_induced_eq_mul_relIndex_add_one h cω n).1 _ (st_rs_conj_cocycles h cω) w1
  rw [up] at u0
  rw [← β.flip_apply, ← LinearMap.mem_ker]
  revert u0
  refine fun u0 => SetLike.le_def.1 (iSup_le fun ξ => iSup_le fun b' => ?_) u0
  clear u0 w1 w
  rintro _ ⟨w, ⟨w1, -⟩, rfl⟩
  change β (restrictionToLayer h w) (restrictionToLayer h d) = 0
  by_cases u : ξ * ζ = 1
  · obtain rfl := mul_eq_one_iff_eq_jI.1 ((mul_comm _ _).trans u)
    generalize bilinearFormOfMatrix (fun i j => κ i j ((ω * inverseValuedCharacter ζ).coprod (ψ * ζ))) = B at k v2
    have i := sub_mem w1 (Submodule.smul_mem _ (B (w ∘ x) (d ∘ x) / B (v ∘ x) (d ∘ x)) (z _ v1))
    have := rβ a b i (z _ d1) ((k _ i _ (z _ d1)).2 (by
      change B (w ∘ x - (_ : ℂ_[p]) • v ∘ x) _ = 0
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ v2, sub_self]))
    rwa [map_sub, map_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, v3, smul_zero, sub_zero] at this
  · exact rβ a b' w1 (z _ d1) ((kp a b').1 u _ w1 _ (z _ d1))
variable {J : Type} [Fintype J] {x : J → O} {K : Subgroup (MulAut Q)} {Y : Fa p O} {φ I} (C : splittingsReadOnRegularForms x (rs K O) Y φ I)
include C
theorem splitting_comp_inclusion_of_ne_zero (c₀ : Continuous (ψ.comp (jj h))) (k2 : MulAut.conj.range ≤ Subgroup.normalizer (K : Set (MulAut Q))) (na : ∀ u, ∀ ω : Pt p O, Continuous ω → ∀ c ∈ Y ω, c ∘ jk h u ∈ Y (ω.comp (jk h u))) {A₀}
    (q2 : IsStableCocycleSubmodule (rs K O) (ψ.comp (jj h)) A₀) (q3 : ∀ χ : Pt p O, Continuous χ → φ ((ψ.comp (jj h)).coprod χ) ≠ 0 → HasInvariantPrimitives (rs K O) (ψ.comp (jj h)) χ A₀ (Y χ) (Y χ) ⊤) :
    ∃ W, A₀ ≤ W ∧ IsStableCocycleSubmodule (rs K O) (ψ.comp (jj h)) W ∧ IsStableCocycleSubmodule (rs (U.map MulAut.conj) O) (ψ.comp (jj h)) W ∧ ∀ ω : Pt p U, Continuous ω → φ ((ψ.comp (jj h)).coprod (ω.comp (jj h))) ≠ 0 →
      HasInvariantPrimitives (rs K O) (ψ.comp (jj h)) (ω.comp (jj h)) W (Y (ω.comp (jj h))) (Y (ω.comp (jj h))) ⊤ := by
  let 𝒜 := {W | IsStableCocycleSubmodule (rs K O) (ψ.comp (jj h)) W ∧ ∀ ω : Pt p U, Continuous ω → φ ((ψ.comp (jj h)).coprod (ω.comp (jj h))) ≠ 0 → HasInvariantPrimitives (rs K O) (ψ.comp (jj h)) (ω.comp (jj h)) W (Y (ω.comp (jj h))) (Y (ω.comp (jj h))) ⊤}
  have u1 : A₀ ≤ sSup 𝒜 := le_sSup ⟨q2, fun ω c => q3 _ (c.comp (continuous_jj₃ h))⟩
  have u2 {N} (o : ∀ k ∈ N, ∀ A ∈ 𝒜, ∀ v ∈ A, v ∘ k ∈ sSup 𝒜) : IsStableCocycleSubmodule N (ψ.comp (jj h)) (sSup 𝒜) :=
    ⟨q2.1.trans u1, sSup_le fun A m => m.1.2.1, fun k m => (sSup_le (o k m) : sSup 𝒜 ≤ (sSup 𝒜).comap (LinearMap.funLeft _ _ k))⟩
  have u3 := u2 fun k m A o v i => le_sSup o (o.1.2.2 k m v i)
  refine ⟨_, u1, u3, u2 fun k m A o v i => ?_, fun ω c o => ?_⟩
  · obtain ⟨u, rfl, d⟩ := exists_eq_conj_and_continuous_of_mem h (θ := ψ.comp (jj h)) m
    have l (u : U) (y) : jk h u⁻¹ (jk h u y) = y := Subtype.ext (by simp [jk, mul_assoc])
    have l' (y) : jk h u (jk h u⁻¹ y) = y := by simpa using l u⁻¹ y
    have j := fun (χ : Pt p O) C => sq_comap_funLeft (χ := χ) (C := C) (A := A) (N := rs K O) _ _ d (l u) l' (character_comp_conj_eq h ψ u) (by
      rintro g ⟨k, s, t⟩
      exact      ⟨_, (Subgroup.mem_set_normalizer_iff.1 (k2 ⟨u⁻¹, rfl⟩) k).1 s, fun y => by simp [jk, t]⟩)
    refine SetLike.le_def.1 (le_sSup (s := 𝒜) (a := A.comap (LinearMap.funLeft _ _ (jk h u⁻¹))) ⟨(j 1 ⊤).1 o.1, fun ω c t => (j _ _).2 (character_comp_conj_eq h ω u) (fun d s => ?_) (o.2 ω c t)⟩)
      (show (v ∘ jk h u) ∘ jk h u⁻¹ ∈ A by rwa [show (v ∘ jk h u) ∘ jk h u⁻¹ = v from funext fun y => congrArg v (l' y)])
    have := na u⁻¹ _ (c.comp (continuous_jj₃ h)) d s
    rwa [show (ω.comp (jj h)).comp _ = _ from MonoidHom.ext (character_comp_conj_eq h ω u⁻¹)] at this
  · have i := (C.2.2 _ _ c₀ (c.comp (continuous_jj₃ h)) o).2
    exact (i _ u3).2 fun Φ m => (sSup_le fun A s => (i A s.1).1 (s.2 ω c o) Φ m : sSup 𝒜 ≤ LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] _ ∘ₗ LinearMap.funLeft ℂ_[p] _ x))
theorem jrS_cocycles_inf_comap (fU : HasFreeFiniteRankHomology p U) (fU2 : HasFreeFiniteRankHomology p (U × U)) (fO : HasFreeFiniteRankHomology p O) {η χ : Pt p U} {Z : Fa p U} {W} {y : O} {r : K →* MulAut O} (c : Continuous η) (gχ : IsGenericPointOf Set.univ χ) (n1 : χ (jj h y) - 1 ≠ 0)
    (f2 : φ ((η.comp (jj h)).coprod (χ.comp (jj h))) ≠ 0) (r1 : rs K O = Set.range fun k => ⇑(r k)) (r2 : ∀ k y, (r k y).1 = k.1 y) (i3 : ∀ ω : Pt p O, Continuous ω → IsStableCocycleSubmodule (rs K O) ω (TwistedCoboundaries ω)) (i4 : IsStableCocycleSubmodule (rs K U) η (ContinuousTwistedCocycles η))
    (eU : ∀ ω : Pt p U, Continuous ω → IsStableCocycleSubmodule (rs K U) ω (Z ω)) (pe : HoldsOffThinSet fun ψ => TwistedCoboundaries (ψ.comp (jj h)) ⊔ up h.2.1 Z ψ = Y (ψ.comp (jj h))) (w2 : IsStableCocycleSubmodule (rs K O) (η.comp (jj h)) W)
    (w4 : ∀ ω : Pt p U, Continuous ω → φ ((η.comp (jj h)).coprod (ω.comp (jj h))) ≠ 0 → HasInvariantPrimitives (rs K O) (η.comp (jj h)) (ω.comp (jj h)) W (Y (ω.comp (jj h))) (Y (ω.comp (jj h))) ⊤)
    (sa : ∀ (χ : Pt p U) A C D, Continuous χ → χ.comp (jj h) ≠ 1 → (η * χ).comp (jj h) ≠ 1 → IsStableCocycleSubmodule (rs K U) η A → IsStableCocycleSubmodule (rs K U) χ C → IsStableCocycleSubmodule (rs K O ∪ rs (U.map MulAut.conj) O) ((η * χ).comp (jj h)) D →
      HasInvariantPrimitives (rs K O) (η.comp (jj h)) (χ.comp (jj h)) (A.map (restrictionToLayer h)) (TwistedCoboundaries (χ.comp (jj h))) (C.map (restrictionToLayer h)) D → HasInvariantPrimitives (rs K U) η χ A (TwistedCoboundaries χ) C (ContinuousTwistedCocycles (η * χ) ⊓ D.comap (restrictionToLayer h))) :
    jrS (rs K U) Z η (ContinuousTwistedCocycles η ⊓ W.comap (restrictionToLayer h)) := by
  have := fU.1
  have := fO.1
  have cχ := gχ.2.1
  have m2 := jM_comp_of_continuous fU2 (.inr U U) (by fun_prop : Continuous fun y : U => ((1 : U), y))
  have n1' {χ : Pt p U} (o : χ (jj h y) - 1 ≠ 0) : χ.comp (jj h) ≠ 1 := fun e => o (sub_eq_zero.2 (DFunLike.congr_fun e y))
  have c' : Continuous (η.comp (jj h)) := c.comp (continuous_jj₃ h)
  have s : IsStableCocycleSubmodule (rs K U) η (ContinuousTwistedCocycles η ⊓ W.comap (restrictionToLayer h)) := ⟨le_inf (coboundaries_le_cocycles_of_continuous c) ((Submodule.span_singleton_le_iff_mem _ _).2 (w2.1 (sub_one_mem_coboundaries₂ (η.comp (jj h))))), inf_le_left, fun k o v i => ⟨i4.2.2 k o v i.1, by
    obtain ⟨g, u, t⟩ := o
    have := w2.2.2 (r ⟨g, u⟩) (r1.ge ⟨_, rfl⟩) _ i.2
    rwa [show restrictionToLayer h v ∘ r ⟨g, u⟩ = restrictionToLayer h (v ∘ k) from funext fun y => congrArg v (Subtype.ext ((r2 _ y).trans (t (jj h y)).symm))] at this⟩⟩
  obtain ⟨f, b1, ⟨_, -, b2, b3⟩, b4⟩ := pe
  have ec (ω : Pt p U) : (η.coprod ω).comp ((jj h).prodMap (jj h)) = (η.comp (jj h)).coprod (ω.comp (jj h)) := MonoidHom.ext fun _ => rfl
  refine ⟨s, fun Ξ => φ (Ξ.comp ((jj h).prodMap (jj h))) * (f (Ξ.comp (.inr U U)) * (Ξ.comp (.inr U U) (jj h y) - 1)), mul_mem_boundedFunctions ((jM_comp_of_continuous fU2 ((jj h).prodMap (jj h)) ((continuous_jj₃ h).prodMap (continuous_jj₃ h))).1 φ C.1)
    (m2.1 _ (mul_mem_boundedFunctions b1 (eval_sub_one_mem_bf (jj h y)))), ⟨η.coprod χ, MonoidHom.coprod_comp_inl _ _, continuous_coprod_character c cχ, ?_⟩, ?_⟩
  · simp only [ec, MonoidHom.coprod_comp_inr]
    exact mul_ne_zero f2 (mul_ne_zero (ne_zero_of_gp gχ b1 trivial b2 b3) n1)
  rintro Ξ (u : _ = _) d o ω t
  have cω : Continuous ω := by rw [t]; exact m2.2 _ d
  obtain rfl : η.coprod ω = Ξ := by rw [← u, t, MonoidHom.coprod_unique]
  simp only [ec, MonoidHom.coprod_comp_inr, mul_ne_zero_iff] at o
  have cω' : Continuous (ω.comp (jj h)) := cω.comp (continuous_jj₃ h)
  have n3 := (C.2.2 _ _ c' cω' o.1).1
  rw [← MonoidHom.mul_comp] at n3
  have c2 : Continuous (η * ω) := c.mul cω
  have s1 : IsStableCocycleSubmodule (rs K O ∪ rs (U.map MulAut.conj) O) ((η * ω).comp (jj h)) (TwistedCoboundaries ((η * ω).comp (jj h))) := by
    refine ⟨le_rfl, (st_rs_conj_cocycles h c2).1, fun k i v j => i.elim (fun i => (i3 ((η * ω).comp (jj h)) (c2.comp (continuous_jj₃ h))).2.2 k i v j) fun i => ?_⟩
    obtain ⟨u, rfl, -⟩ := exists_eq_conj_and_continuous_of_mem h (θ := η.comp (jj h)) i
    rwa [comp_eq_self_of_mem_bc (character_comp_conj_eq h _ u) j]
  have s2 := sq_mono_of_subset_of_le (A' := (ContinuousTwistedCocycles η ⊓ W.comap (restrictionToLayer h)).map (restrictionToLayer h)) (C' := (Z ω).map (restrictionToLayer h)) (sq_top_iff_sq_coboundaries.1 (w4 ω cω o.1)) subset_rfl (Submodule.map_le_iff_le_comap.2 (inf_le_right (a := ContinuousTwistedCocycles η))) (((map_restriction_le_inducedFamily h).trans le_sup_right).trans (b4 ω trivial cω o.2.1).le)
  rw [← MonoidHom.mul_comp] at s2
  have := sa ω _ _ _ cω (n1' o.2.2) n3 s (eU ω cω) s1 s2
  rwa [show ContinuousTwistedCocycles (η * ω) ⊓ (TwistedCoboundaries ((η * ω).comp (jj h))).comap (restrictionToLayer h) = TwistedCoboundaries (η * ω) from le_antisymm (fun v i => mem_coboundaries_of_restriction_mem h c2 n3 i.1 i.2) (le_inf (coboundaries_le_cocycles_of_continuous c2) ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_one_mem_coboundaries₂ ((η * ω).comp (jj h))))), ← sq_top_iff_sq_coboundaries] at this
end
end ProPGrothendieck.VirtuallySolubleAction
