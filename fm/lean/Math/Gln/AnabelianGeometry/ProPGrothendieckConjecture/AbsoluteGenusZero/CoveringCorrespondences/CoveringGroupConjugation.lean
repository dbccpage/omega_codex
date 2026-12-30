import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConjugationByMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
theorem coveringGroup_apply_coordinate (γ : GaloisGroupOverLine k u) : γ u = u := γ.commutes ⟨u, mem_adjoin_simple_self k u⟩
theorem coveringGroup_apply_algebraMap (γ : GaloisGroupOverLine k u) (c : k) : γ (algebraMap (Qb p) F c) = algebraMap (Qb p) F c := γ.commutes (algebraMap k k⟮u⟯ c)
variable (h : IsCyclicCoveringOfLine y π d m)
include h
theorem IsCyclicCoveringOfLine.alg : Algebra.IsAlgebraic k⟮u⟯ F := by
  have := h.2.2.1.2.2.2.1
  let N := (algebraicClosure k⟮u⟯ F).toSubfield.toIntermediateField (K := Qb p) fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algHom (IsScalarTower.toAlgHom k (Qb p) F)).tower_top k⟮u⟯)
  have l : (Qb p)⟮u, y⟯ ≤ N := adjoin_le_iff.2 (Set.pair_subset ((algebraicClosure k⟮u⟯ F).algebraMap_mem ⟨u, mem_adjoin_simple_self k u⟩)
    (mem_algebraicClosure_iff.2 (.of_pow (pow_pos (Fact.out : p.Prime).pos _) (isAlgebraic_algebraMap (⟨_, h.2.2.2.2.2.2.1⟩ : k⟮u⟯)))))
  have : Algebra.IsAlgebraic (algebraicClosure k⟮u⟯ F) F := ⟨fun z => (this.1 z).tower_top_of_subalgebra_le (A := (Qb p)⟮u, y⟯.toSubalgebra) (B := N.toSubalgebra) l⟩
  exact .trans _ (algebraicClosure k⟮u⟯ F) _
theorem IsCyclicCoveringOfLine.tr : Transcendental (Qb p) u := fun a => by
  have := h.alg
  have : FiniteDimensional k k⟮u⟯ := adjoin.finiteDimensional (a.restrictScalars k).isIntegral
  have := Algebra.IsAlgebraic.trans k k⟮u⟯ F
  have : Algebra.IsAlgebraic (Qb p) F := .tower_top (K := k) _
  have t := h.2.2.1.2.1
  rw [trdeg_eq_zero] at t
  exact zero_ne_one t
theorem IsCyclicCoveringOfLine.cont : Continuous π := have := h.alg
  continuous_to_galoisGroup_of_eventually_eq _ fun t z => (eventually_algEquiv_apply_eq₂ t (algebraMap (Qb p) F z)).mono fun s e => (algebraMap (Qb p) F).injective (by rw [← h.2.2.2.1, ← h.2.2.2.1, e])
theorem IsCyclicCoveringOfLine.fix (γ : GaloisGroupOverLine k u) {c : Qb p} (o : c ∈ k) : π γ c = c := (algebraMap (Qb p) F).injective ((h.2.2.2.1 γ c).symm.trans (coveringGroup_apply_algebraMap γ ⟨c, o⟩))
theorem IsCyclicCoveringOfLine.pw (γ : GaloisGroupOverLine k u) : ∃ a : ℕ, γ y = (d ^ a) y ∧ ∃ c : k, γ y = algebraMap (Qb p) F c * y := by
  obtain ⟨-, -, -, -, -, y0, ym, ζ, z, e⟩ := h
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨a, -, o⟩ := (z.map_of_injective (algebraMap k F).injective).eq_pow_of_pow_eq_one (ξ := γ y / y) (by
    rw [div_pow, ← map_pow, show γ (y ^ p ^ (m + 1)) = y ^ p ^ (m + 1) from γ.commutes ⟨_, ym⟩]; exact div_self (pow_ne_zero _ y0))
  have q : ∀ a : ℕ, (d ^ a) y = algebraMap k F ζ ^ a * y := fun a => by
    induction a with
    | zero => simp
    | succ a i => rw [pow_succ, AlgEquiv.mul_apply, e, map_mul, i, show (d ^ a) (algebraMap k F ζ) = _ from coveringGroup_apply_algebraMap _ ζ, pow_succ', mul_assoc]; rfl
  exact ⟨a, by rw [q, o, div_mul_cancel₀ _ y0], ζ ^ a, by rw [← div_eq_iff y0, ← o, ← map_pow]; rfl⟩
theorem IsCyclicCoveringOfLine.keep (γ : GaloisGroupOverLine k u) {z : F} (o : z ∈ (Qb p)⟮u, y⟯) : γ z ∈ (Qb p)⟮u, y⟯ := by
  obtain ⟨-, -, c, e⟩ := h.pw γ
  refine (adjoin_le_iff (T := ((Qb p)⟮u, y⟯.toSubfield.comap γ.toRingEquiv.toRingHom).toIntermediateField fun c => show γ _ ∈ (Qb p)⟮u, y⟯ from (h.2.2.2.1 γ c).symm ▸ IntermediateField.algebraMap_mem _ _)).2
    (Set.pair_subset (show γ u ∈ (Qb p)⟮u, y⟯ from (coveringGroup_apply_coordinate γ).symm ▸ subset_adjoin _ _ (.inl rfl)) (show γ y ∈ (Qb p)⟮u, y⟯ from e ▸ mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ (.inr rfl)))) o
variable [IsAlgClosed F]
theorem IsCyclicCoveringOfLine.gal : IsGalois k⟮u⟯ F := have := h.alg; have : CharZero k := algebraRat.charZero k; isGalois_of_isAlgClosed_of_charZero _
theorem IsCyclicCoveringOfLine.cj (γ : GaloisGroupOverLine k u) : ∃ r : Ge (Qb p)⟮u, y⟯ →* Ge (Qb p)⟮u, y⟯, Continuous r ∧ Function.Surjective r ∧ (∀ s z, γ ((r s).1 z) = s.1 (γ z)) ∧ (∀ s ∈ MaxProPUnramifiedKernel (Qb p)⟮u, y⟯ ∅ p, r s ∈ MaxProPUnramifiedKernel (Qb p)⟮u, y⟯ ∅ p) ∧
    ∀ (R : Type) (l l' : Ge (Qb p)⟮u, y⟯ → R), CarriesFunctionTo γ l l' ↔ l' = l ∘ r := by
  obtain ⟨r, a, b, c, -⟩ := homsConstantFieldExtension_of completeCurveMapsFreeValues_holds p (Qb p) F F (π γ).toRingEquiv.toRingHom γ.toRingEquiv.toRingHom _ _ (h.2.2.2.1 γ) h.2.2.1 h.2.2.1
    (le_antisymm (fun z o => subset_adjoin _ (_ '' _) ⟨γ⁻¹ z, h.keep _ o, γ.apply_symm_apply z⟩) (adjoin_le_iff.2 fun _ ⟨_, o, e⟩ => e ▸ h.keep γ o))
  refine ⟨r, a, b, c, map_mem_maxProPUnramifiedKernel (π γ).toRingEquiv.toRingHom _ p (h.2.2.2.1 γ) _ _ r a b c, fun R l l' => ⟨fun o => funext fun v => o _ v fun z => (c v z).symm, ?_⟩⟩
  rintro rfl s v e
  exact congrArg l (Subtype.ext (AlgEquiv.ext fun z => γ.injective ((c v z).trans (e z))))
theorem IsCyclicCoveringOfLine.opn (v : ∀ σ : padicAbsGaloisGroup p, (∀ c ∈ k, σ c = c) → ∃ γ, π γ = σ) {N : Set (GaloisGroupOverLine k u)} (n : N ∈ nhds 1) : ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∃ γ ∈ N, π γ = σ := by
  have := h.gal
  have := h.2.1
  obtain ⟨N', s, o, i⟩ := mem_nhds_iff.1 n
  obtain ⟨O, t⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o i
  have r : k.fixingSubgroup ≤ π.range := fun σ o => v σ fun c e => o ⟨c, e⟩
  have : (O.toSubgroup.map π).FiniteIndex := ⟨by
    have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen'
    have := k.fixingSubgroup.quotient_finite_of_isOpen k.fixingSubgroup_isOpen
    rw [Subgroup.index_map]
    exact mul_ne_zero (ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (Subgroup.index_dvd_of_le le_sup_left)) (ne_zero_of_dvd_ne_zero Subgroup.index_ne_zero_of_finite (Subgroup.index_dvd_of_le r))⟩
  exact ⟨_, (O.toSubgroup.map π).isOpen_of_isClosed_of_finiteIndex (h.cont.isClosedMap _ (O.toSubgroup.isClosed_of_isOpen O.isOpen')), fun σ ⟨γ, a, e⟩ => ⟨γ, s (t a), e⟩⟩
end ProPGrothendieck.AbsoluteGenusZero.N
