import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.CountAtEveryPlace
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKernel.Stability
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.Lifting
import Gln.AnabelianGeometry.Foundations.FieldTheory.FrobeniusElements.ResiduePowers
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.ConstantsUnramified
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FrobeniusExponent
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.RootOfUniformiser
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.InertiaSubgroup
import Gln.AnabelianGeometry.Foundations.Valuations.PointCount.CardinalityTransfer
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.ExtensionAlongEmbedding

noncomputable section

namespace PadicSections
namespace G
namespace CompositumFixedPlaces

open B HR AffineCurveCorrespondences ConstantCompositumTower CompositumOrbitFinite TowerPreservesConstants TowerAutomorphismLift Polynomial

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

theorem valuation_lt_one_iff_mem_and_inv_notMem₈ {E : Type} [Field E] (A : ValuationSubring E) (x : E) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x = 0 ∨ x⁻¹ ∉ A) := by
  by_cases h0 : x = 0
  · simp [h0]
  · have hpos : 0 < A.valuation x := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h0
    rw [← A.valuation_le_one_iff x, ← A.valuation_le_one_iff x⁻¹, map_inv₀, inv_le_one₀ hpos]
    constructor
    · intro h
      exact ⟨h.le, Or.inr (not_le.2 h)⟩
    · rintro ⟨-, h2 | h2⟩
      · exact absurd h2 h0
      · exact not_le.1 h2

theorem comap_valuation_lt_one_iff₁₀ {E F' : Type} [Field E] [Field F'] (f : E →+* F') (w : ValuationSubring F') (x : E) :
    (w.comap f).valuation x < 1 ↔ w.valuation (f x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₈, valuation_lt_one_iff_mem_and_inv_notMem₈, ValuationSubring.mem_comap, ValuationSubring.mem_comap, map_inv₀,
    map_eq_zero]


theorem exists_constant_residue_compositum (X : Cv K) (w : ValuationSubring (HE.Cl K))
    (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1) (m : ℕ) (hm : 1 ≤ m)
    (hcard : Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap X.F (HE.Cl K)))) = p ^ m)
    (c : HE.Cl K) (hcm : c ^ p ^ m = c) :
    ∃ x : X.F, (x : HE.Cl K) ∈ w ∧ w.valuation ((x : HE.Cl K) - c) < 1 := by
  classical
  have := charCl (K := K) (p := p)
  set v := w.comap (algebraMap X.F (HE.Cl K)) with hv
  have hp1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.out.one_lt
  have : Finite (IsLocalRing.ResidueField v) := Nat.finite_of_card_ne_zero (by rw [hcard]; omega)
  have : Fintype (IsLocalRing.ResidueField v) := Fintype.ofFinite _
  choose xr hxr using (IsLocalRing.residue_surjective : Function.Surjective (IsLocalRing.residue v))
  have hxw : ∀ r, (((xr r : v) : X.F) : HE.Cl K) ∈ w := fun r => (xr r).2
  choose cr hcrk hcr using fun r => hres _ (hxw r)
  have hmax : ∀ y : v, IsLocalRing.residue v y = 0 → w.valuation (((y : X.F) : HE.Cl K)) < 1 := by
    intro y hy
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at hy
    exact (comap_valuation_lt_one_iff₁₀ _ w _).1 hy
  have hmax' : ∀ y : v, w.valuation (((y : X.F) : HE.Cl K)) < 1 → IsLocalRing.residue v y = 0 := by
    intro y hy
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact (comap_valuation_lt_one_iff₁₀ _ w _).2 hy
  have hpowR : ∀ r : IsLocalRing.ResidueField v, r ^ p ^ m = r := fun r => by
    have := FiniteField.pow_card r
    rwa [← Nat.card_eq_fintype_card, hcard] at this
  have himg : ∀ r, cr r ^ p ^ m = cr r := by
    intro r
    have h1 := hmax (xr r ^ p ^ m - xr r) (by rw [map_sub, map_pow, hxr, hpowR, sub_self])
    have e1 : (((xr r ^ p ^ m - xr r : v) : X.F) : HE.Cl K) =
        (((xr r : v) : X.F) : HE.Cl K) ^ p ^ m - (((xr r : v) : X.F) : HE.Cl K) := rfl
    rw [e1] at h1
    have h2 := PointFiberCount.pow_close w (hxw r) (mem_valuationSubring_of_mem_constants w (hcrk r)) (hcr r) (p ^ m) (by omega)
    apply ConstantExtensionLift.eq_of_close p w (pow_mem_constants (hcrk r) m) (hcrk r)
    have e : cr r ^ p ^ m - cr r = -((((xr r : v) : X.F) : HE.Cl K) ^ p ^ m - cr r ^ p ^ m) +
        ((((xr r : v) : X.F) : HE.Cl K) ^ p ^ m - (((xr r : v) : X.F) : HE.Cl K)) +
        ((((xr r : v) : X.F) : HE.Cl K) - cr r) := by ring
    rw [e]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) h1) (hcr r)
  have hinj : Function.Injective cr := by
    intro r r' h
    rw [← hxr r, ← hxr r', ← sub_eq_zero, ← map_sub]
    apply hmax'
    have e : (((xr r - xr r' : v) : X.F) : HE.Cl K) =
        ((((xr r : v) : X.F) : HE.Cl K) - cr r) + -((((xr r' : v) : X.F) : HE.Cl K) - cr r') := by
      rw [h]; push_cast; ring
    rw [e]
    exact Valuation.map_add_lt _ (hcr r) (by rw [Valuation.map_neg]; exact hcr r')
  have hne := FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl K) hp1
  have hZsub : {c : HE.Cl K | c ^ p ^ m = c} ⊆ ((Polynomial.X ^ p ^ m - Polynomial.X : (HE.Cl K)[X]).roots.toFinset : Set _) := by
    intro c hc
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X,
      sub_eq_zero]
    exact hc
  have hZle : {c : HE.Cl K | c ^ p ^ m = c}.ncard ≤ p ^ m := by
    refine (Set.ncard_le_ncard hZsub (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
      (FiniteField.X_pow_card_sub_X_natDegree_eq _ hp1).le)
  have hrange : Set.range cr ⊆ {c : HE.Cl K | c ^ p ^ m = c} := by
    rintro _ ⟨r, rfl⟩; exact himg r
  have hrc : (Set.range cr).ncard = p ^ m := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, hcard]
  have heq : Set.range cr = {c : HE.Cl K | c ^ p ^ m = c} :=
    Set.eq_of_subset_of_ncard_le hrange (by rw [hrc]; exact hZle) ((Finset.finite_toSet _).subset hZsub)
  obtain ⟨r, hr⟩ : c ∈ Set.range cr := by rw [heq]; exact hcm
  exact ⟨xr r, hxw r, by rw [← hr]; exact hcr r⟩


theorem places_conj_over_compositum (X : Cv K) (a : ℕ)
    (hc : ∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a = c) (ζ : HE.Cl K) (hζ : ζ ∈ HE.kSet (K := K) p) :
    ∃ g : X.G, g.1 ζ = ζ ^ p ^ a := by
  have hAlg : Algebra.IsAlgebraic X.F (HE.Cl K) :=
    ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).tower_top X.F⟩
  have : IsAlgClosure X.F (HE.Cl K) := ⟨inferInstance, hAlg⟩
  have hint : IsIntegral X.F ζ := (Algebra.IsIntegral.isIntegral (R := K) ζ).tower_top
  have hfix : ∀ i, (algebraMap X.F (HE.Cl K) ((minpoly X.F ζ).coeff i)) ^ p ^ a =
      algebraMap X.F (HE.Cl K) ((minpoly X.F ζ).coeff i) := fun i =>
    (hc _ (coeff_kSet X ζ hζ i)).1 (by rw [IntermediateField.algebraMap_apply]; exact SetLike.coe_mem _)
  have hev : aeval (ζ ^ p ^ a) (minpoly X.F ζ) = 0 := by
    have e : aeval (ζ ^ p ^ a) (minpoly X.F ζ) = frobeniusPowHom (K := K) (p := p) a (aeval ζ (minpoly X.F ζ)) := by
      rw [aeval_eq_sum_range, aeval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, frobeniusPowHom_apply, frobeniusPowHom_apply, hfix i, ← pow_mul, ← pow_mul,
        Nat.mul_comm]
    rw [e, minpoly.aeval, map_zero]
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hint.isAlgebraic hev
  refine ⟨⟨σ.restrictScalars K, ?_⟩, hσ⟩
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact σ.commutes ⟨x, hx⟩

theorem compositumPlace_lift (X : Cv K) (a : ℕ) (hX : FiniteDimensional K X.F)
    (hc : ∀ c ∈ HE.kSet (K := K) p, c ∈ X.F ↔ c ^ p ^ a = c) :
    ∃ g : X.G, ∀ c ∈ HE.kSet (K := K) p, g.1 c = c ^ p ^ a := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : FiniteDimensional K X.F := hX
  have := charCl (K := K) (p := p)
  have hp1 := (Fact.out : p.Prime).one_lt
  have hcpt : IsCompact (X.G : Set (HE.GK K)) := X.F.fixingSubgroup_isClosed.isCompact
  obtain ⟨g, hgX, hg⟩ := hcpt.inter_iInter_nonempty
    (fun c : HE.kSet (K := K) p => {g : HE.GK K | g c = (c : HE.Cl K) ^ p ^ a}) (fun c => closed_t _ _) (fun u => by
      choose m hm1 hm using (fun c : HE.kSet (K := K) p => c.2)
      set N := ∏ c ∈ u, m c with hNdef
      have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun c _ => by have := hm1 c; omega)
      have hcN : ∀ c ∈ u, (c : HE.Cl K) ^ p ^ N = c := fun c hc => by
        obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m hc
        rw [hNdef, hk]; exact pow_iter (hm c) k
      have hpN : 1 < p ^ N := Nat.one_lt_pow (by omega) hp1
      have hnd : ¬ p ∣ p ^ N - 1 := by
        intro hd
        have h1 : p ∣ p ^ N := dvd_pow_self p (by omega)
        have h2 := Nat.dvd_sub h1 hd
        rw [Nat.sub_sub_self (by omega)] at h2
        exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 h2)
      have : NeZero (((p ^ N - 1 : ℕ)) : HE.Cl K) := ⟨fun h0 => hnd ((CharP.cast_eq_zero_iff (HE.Cl K) p _).1 h0)⟩
      have : NeZero (p ^ N - 1) := ⟨by omega⟩
      obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (HE.Cl K) (p ^ N - 1)
      have hζk : ζ ∈ HE.kSet (K := K) p := ⟨N, hN, by
        have e : p ^ N = (p ^ N - 1) + 1 := by omega
        rw [e, pow_succ, hζ.pow_eq_one, one_mul]⟩
      obtain ⟨g, hg⟩ := places_conj_over_compositum X a hc ζ hζk
      refine ⟨g.1, g.2, Set.mem_iInter₂.2 fun c hc => ?_⟩
      change g.1 c = (c : HE.Cl K) ^ p ^ a
      by_cases h0 : (c : HE.Cl K) = 0
      · rw [h0, map_zero, zero_pow (pow_ne_zero _ (by omega))]
      · have h1 : (c : HE.Cl K) ^ (p ^ N - 1) = 1 := by
          have e : (c : HE.Cl K) ^ (p ^ N - 1) * c = 1 * c := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega), hcN c hc, one_mul]
          exact mul_right_cancel₀ h0 e
        obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
        rw [← hi, map_pow, hg, ← pow_mul, ← pow_mul, Nat.mul_comm])
  exact ⟨⟨g, hgX⟩, fun c hc => Set.mem_iInter.1 hg ⟨c, hc⟩⟩

theorem valuation_map_lt_one_iff_of_preserves {w : ValuationSubring (HE.Cl K)} (f : HE.Cl K →+* HE.Cl K)
    (hf : ∀ b, f b ∈ w ↔ b ∈ w) (y : HE.Cl K) : w.valuation (f y) < 1 ↔ w.valuation y < 1 := by
  rw [valuation_lt_one_iff_mem_and_inv_notMem₈, valuation_lt_one_iff_mem_and_inv_notMem₈, hf, ← map_inv₀, hf, map_eq_zero]

theorem compositumPlace_fixC (X : Cv K) (w : ValuationSubring (HE.Cl K))
    (hconj : ∀ (M : IntermediateField K (HE.Cl K)) w', (∀ z ∈ M, z ∈ w ↔ z ∈ w') →
      ∃ τ ∈ M.fixingSubgroup, HE.act τ w' = w)
    (hres : ∀ x ∈ w, ∃ c ∈ HE.kSet (K := K) p, w.valuation (x - c) < 1) (m : ℕ) (hm : 1 ≤ m)
    (hcard : Nat.card (IsLocalRing.ResidueField (w.comap (algebraMap X.F (HE.Cl K)))) = p ^ m)
    (σ : HE.GK K) (hσX : σ ∈ X.G) (hσ : ∀ z ∈ CompositumWithConstants₂ p X.F, σ z ∈ w ↔ z ∈ w) :
    ∀ c : HE.Cl K, c ^ p ^ m = c → σ c = c := by
  have := charCl (K := K) (p := p)
  intro c hcm
  have hck : c ∈ HE.kSet (K := K) p := ⟨m, hm, hcm⟩
  obtain ⟨τ, hτ, hact⟩ := hconj ((CompositumWithConstants₂ p X.F).toIntermediateField
    (fun k => Subfield.subset_closure (Or.inl (X.F.algebraMap_mem k)))) (w.comap (σ : HE.Cl K →+* HE.Cl K))
    (fun z hz => (hσ z hz).symm)
  have hρ : ∀ b, σ (τ.symm b) ∈ w ↔ b ∈ w := by
    intro b
    have e : b ∈ HE.act τ (w.comap (σ : HE.Cl K →+* HE.Cl K)) ↔ σ (τ.symm b) ∈ w := Iff.rfl
    rw [hact] at e; exact e.symm
  have hτL : ∀ z ∈ CompositumWithConstants₂ p X.F, τ.symm z = z := fun z hz => by
    rw [AlgEquiv.symm_apply_eq]
    exact ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ z hz).symm
  obtain ⟨x, hxw, hxc⟩ := exists_constant_residue_compositum X w hres m hm hcard c hcm
  have hxL : (x : HE.Cl K) ∈ CompositumWithConstants₂ p X.F := Subfield.subset_closure (Or.inl x.2)
  have hσx : σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσX x x.2
  let f : HE.Cl K →+* HE.Cl K := (σ : HE.Cl K →+* HE.Cl K).comp (τ.symm : HE.Cl K →+* HE.Cl K)
  have hf : ∀ b, f b = σ (τ.symm b) := fun b => rfl
  have hfp : ∀ b, f b ∈ w ↔ b ∈ w := fun b => by rw [hf]; exact hρ b
  have hfx : f x = x := by rw [hf, hτL _ hxL, hσx]
  have hfc : f c = σ c := by rw [hf, hτL _ (Subfield.subset_closure (Or.inr hck))]
  have h1 : w.valuation (f (c - x)) < 1 :=
    (valuation_map_lt_one_iff_of_preserves f hfp _).2 (by rw [Valuation.map_sub_swap]; exact hxc)
  rw [map_sub, hfx, hfc] at h1
  have h2 : w.valuation (σ c - c) < 1 := by
    have e : σ c - c = (σ c - x) + (x - c) := by ring
    rw [e]; exact Valuation.map_add_lt _ h1 hxc
  exact ConstantExtensionLift.eq_of_close p w (apply_mem_constants σ hck) hck h2

theorem apply_mem_iff_of_mem_compositum (X : Cv K) (w : ValuationSubring (HE.Cl K)) (m : ℕ) (hm : 1 ≤ m) (g₀ : HE.GK K)
    (hg₀X : g₀ ∈ X.G) (hg₀ : HE.Fr p g₀ w m) (σ : HE.GK K) (hσX : σ ∈ X.G)
    (hσ : ∀ c : HE.Cl K, c ^ p ^ m = c → σ c = c) : ∀ z ∈ CompositumWithConstants₂ p X.F, σ z ∈ w ↔ z ∈ w := by
  have := charCl (K := K) (p := p)
  obtain ⟨ρ, hρg, hρσ⟩ := powLimit_lim g₀ σ m hm (fun x hx => frobenius_apply_constant hg₀ hx) hσ
  have hρw : ∀ b, ρ b ∈ w ↔ b ∈ w := fun b => by
    obtain ⟨i, hi⟩ := hρg b
    rw [hi]; exact pow_apply_mem_iff hg₀.2.1 i b
  have hρF : ∀ x ∈ X.F, ρ x = x := fun x hx => by
    obtain ⟨i, hi⟩ := hρg x
    rw [hi]; exact pow_apply_eq_self_of_fixed ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg₀X x hx) i
  have hle : CompositumWithConstants₂ p X.F ≤ (σ : HE.Cl K →+* HE.Cl K).eqLocusField (ρ : HE.Cl K →+* HE.Cl K) := by
    rw [CompositumWithConstants₂, Subfield.closure_le]
    rintro y (hy | hy)
    · show σ y = ρ y
      rw [hρF y hy]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσX y hy
    · show σ y = ρ y
      exact (hρσ y hy).symm
  intro z hz
  have e : σ z = ρ z := hle hz
  rw [e]; exact hρw z

end CompositumFixedPlaces
end G
end PadicSections
