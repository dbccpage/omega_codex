import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.QuotientRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.Twists

namespace AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] {m n : ℕ}

abbrev crI (a : Fin n → PS m CC) : Fin n → LeafSeriesFractionField m CC := fun k => ik (a k)
abbrev crC (a : Fin n → PS m CC) : Fin n → CC := fun k => constantCoeff (a k)
@[simp] theorem toFractionVector_apply (a : Fin n → PS m CC) (k : Fin n) : crI a k = ik (a k) := rfl
@[simp] theorem constantCoeffVector_apply (a : Fin n → PS m CC) (k : Fin n) : crC a k = constantCoeff (a k) := rfl
def crP (wt : Fin n → ℤ) (b : ℤ) : (Fin n → CC) →ₗ[CC] (Fin n → CC) where
  toFun v k := if wt k = b then v k else 0
  map_add' v v' := by funext k; by_cases h : wt k = b <;> simp [h]
  map_smul' c v := by funext k; by_cases h : wt k = b <;> simp [h]
def constantTermFibre (W : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) : Submodule CC (Fin n → CC) where
  carrier := {v | ∃ a : Fin n → PS m CC, crI a ∈ W ∧ crC a = v}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨a', ha', rfl⟩
    refine ⟨a + a', ?_, by funext k; simp⟩
    convert W.add_mem ha ha' using 1
    funext k; simp
  zero_mem' := ⟨0, by convert W.zero_mem using 1; funext k; simp, by funext k; simp⟩
  smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩
    refine ⟨fun k => C c * a k, ?_, by funext k; simp⟩
    convert W.smul_mem (ik (C c)) ha using 1
    funext k; simp

theorem nu_eq_finrank_map_constantTermFibre (wt : Fin n → ℤ) (b : ℤ) (W : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) :
    nu wt b W = Module.finrank CC ((constantTermFibre W).map (crP wt b)) := by
  unfold nu
  have : {v : Fin n → CC | ∃ a : Fin n → PS m CC, (fun k => (ik (a k) : LeafSeriesFractionField m CC)) ∈ W ∧
      v = fun k => if wt k = b then constantCoeff (a k) else 0} = ((constantTermFibre W).map (crP wt b) : Set (Fin n → CC)) := by
    ext v
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, rfl⟩
  rw [this, Submodule.span_eq]

theorem constantCoeff_euler_eq_zero₃ (w : Fin (m + 1) → ℤ) (f : PS m CC) : constantCoeff (WeightedEulerOperator w f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesEuler]; simp

theorem thK_toFractionVector (w : Fin (m + 1) → ℤ) (wt : Fin n → ℤ) (a : Fin n → PS m CC) :
    ThK w wt (crI a) = crI fun k => WeightedEulerOperator w (a k) + (wt k : PS m CC) * a k := by
  funext k; simp [ThK, fractionEuler_toFraction]

theorem map_constantTermFibre_le_of_stable [CharZero CC] (w : Fin (m + 1) → ℤ) (wt : Fin n → ℤ) (b : ℤ)
    {W : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)} (hW : ∀ g ∈ W, ThK w wt g ∈ W) : (constantTermFibre W).map (crP wt b) ≤ constantTermFibre W := by
  classical
  rintro _ ⟨v, hv, rfl⟩
  have hD : ∀ v ∈ constantTermFibre W, (fun k => (wt k : CC) * v k) ∈ constantTermFibre W := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, thK_toFractionVector w wt a ▸ hW _ ha, by funext k; simp [constantCoeff_euler_eq_zero₃]⟩
  have h1 : ∀ T : Finset ℤ, (fun k => (∏ c ∈ T, (((wt k : CC) - c) / ((b : CC) - c))) * v k) ∈ constantTermFibre W := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hv
    | insert c T hc ih =>
      convert (constantTermFibre W).smul_mem ((b : CC) - c)⁻¹ ((constantTermFibre W).sub_mem (hD _ ih) ((constantTermFibre W).smul_mem (c : CC) ih)) using 1
      funext k
      simp only [Finset.prod_insert hc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  convert h1 ((Finset.univ.image wt).erase b) using 1
  funext k
  change (if wt k = b then v k else 0) = _
  split_ifs with h
  · rw [Finset.prod_eq_one, one_mul]
    intro c hc
    rw [h]
    exact div_self (sub_ne_zero.mpr (by exact_mod_cast (Finset.ne_of_mem_erase hc).symm))
  · rw [Finset.prod_eq_zero (i := wt k) (by simp [h]) (by simp), zero_mul]

theorem crI_eq_sum_ik_smul_single (a : Fin n → PS m CC) : crI a = ∑ l, (ik (a l) : LeafSeriesFractionField m CC) • (Pi.single l 1 : Fin n → LeafSeriesFractionField m CC) := by
  funext k; simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def]

theorem int_pi_single_one (l : Fin n) : Int (Pi.single l 1 : Fin n → LeafSeriesFractionField m CC) := fun k =>
  ⟨if k = l then 1 else 0, by by_cases h : k = l <;> simp [h]⟩

theorem disjoint_constantTermFibre_of_spl {W W' : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)} (hd : Disjoint W W') (hs : Spl W W') :
    Disjoint (constantTermFibre W) (constantTermFibre W') := by
  choose g hg hi hg' using fun l => hs _ (int_pi_single_one l)
  choose ε hε using hi
  have h1 : ∀ a : Fin n → PS m CC, crI (fun k => ∑ l, a l * ε l k) = ∑ l, (ik (a l) : LeafSeriesFractionField m CC) • g l := by
    intro a; funext k; simp [Finset.sum_apply, hε, Algebra.smul_def]
  have h2 : ∀ a : Fin n → PS m CC, crI a - ∑ l, (ik (a l) : LeafSeriesFractionField m CC) • g l ∈ W' := by
    intro a
    rw [crI_eq_sum_ik_smul_single a, ← Finset.sum_sub_distrib]
    exact W'.sum_mem fun l _ => by rw [← smul_sub]; exact W'.smul_mem _ (hg' l)
  have h3 : ∀ a : Fin n → PS m CC, ∑ l, (ik (a l) : LeafSeriesFractionField m CC) • g l ∈ W :=
    fun a => W.sum_mem fun l _ => W.smul_mem _ (hg l)
  rw [Submodule.disjoint_def] at hd ⊢
  rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', h⟩
  have h4 := hd _ (W.sub_mem ha (h3 a)) (h2 a)
  have h5 := hd _ (h3 a') (by simpa using W'.sub_mem ha' (h2 a'))
  rw [sub_eq_zero, ← h1] at h4
  rw [← h1] at h5
  funext k
  have h6 : a k = ∑ l, a l * ε l k := toFraction_injective₂ (congrFun h4 k)
  have h7 : ∑ l, a' l * ε l k = 0 := toFraction_injective₂ (by simpa using congrFun h5 k)
  have h8 := congrArg constantCoeff h7
  change constantCoeff (a k) = 0
  rw [h6]
  simp only [map_sum, map_mul, map_zero] at h8 ⊢
  rw [← h8]
  exact Finset.sum_congr rfl fun l _ => by rw [show constantCoeff (a' l) = constantCoeff (a l) from congrFun h l]

theorem nu_sup_eq_add_of_isCompl [CharZero CC] (w : Fin (m + 1) → ℤ) (wt : Fin n → ℤ) (b : ℤ)
    (W1 W2 W3 : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC)) (h1 : ∀ g ∈ W1, ThK w wt g ∈ W1)
    (h2 : ∀ g ∈ W2, ThK w wt g ∈ W2) (c1 : IsCompl W1 (W2 ⊔ W3)) (s1 : Spl W1 (W2 ⊔ W3)) :
    nu wt b (W1 ⊔ W2) = nu wt b W1 + nu wt b W2 := by
  have mono : ∀ A B : Submodule (LeafSeriesFractionField m CC) (Fin n → LeafSeriesFractionField m CC), A ≤ B → constantTermFibre A ≤ constantTermFibre B :=
    fun A B h v ⟨a, ha, hv⟩ => ⟨a, h ha, hv⟩
  have hsup : constantTermFibre (W1 ⊔ W2) = constantTermFibre W1 ⊔ constantTermFibre W2 := by
    refine le_antisymm ?_ (sup_le (mono _ _ le_sup_left) (mono _ _ le_sup_right))
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g1, hg1, hi, hg⟩ := s1 (crI a) fun k => ⟨a k, rfl⟩
    choose a1 ha1 using hi
    obtain rfl : g1 = crI a1 := funext ha1
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp ha
    have h3 : x - crI a1 = 0 := Submodule.disjoint_def.mp c1.disjoint _ (W1.sub_mem hx hg1) (by
      convert (W2 ⊔ W3).sub_mem hg (Submodule.mem_sup_left hy) using 1
      rw [← hxy]; abel)
    have h4 : crI (a - a1) ∈ W2 := by
      convert hy using 1
      rw [sub_eq_zero] at h3
      rw [eq_sub_of_add_eq' hxy, h3]
      funext k; simp
    refine Submodule.mem_sup.mpr ⟨_, ⟨a1, hg1, rfl⟩, _, ⟨_, h4, rfl⟩, ?_⟩
    funext k; simp
  have hd : Disjoint ((constantTermFibre W1).map (crP wt b)) ((constantTermFibre W2).map (crP wt b)) :=
    (disjoint_constantTermFibre_of_spl c1.disjoint s1).mono (map_constantTermFibre_le_of_stable w wt b h1) ((map_constantTermFibre_le_of_stable w wt b h2).trans (mono _ _ le_sup_left))
  rw [nu_eq_finrank_map_constantTermFibre, nu_eq_finrank_map_constantTermFibre, nu_eq_finrank_map_constantTermFibre, hsup, Submodule.map_sup, ← Submodule.finrank_sup_add_finrank_inf_eq, hd.eq_bot,
    finrank_bot, add_zero]

end
end AbsoluteGrothendieck.HolonomyTower.EigenbasisCoordinates
