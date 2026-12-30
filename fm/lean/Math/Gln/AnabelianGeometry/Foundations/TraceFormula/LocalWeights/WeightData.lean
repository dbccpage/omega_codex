import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part01
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.LevelCharacter
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {π : Kˣ}

def IsLocalWeightData (x : P ka K) (N : ℤ) (c i J : NonUnitalMatrixSubalgebra ka K k) (W : GL (Fin k) K → Om) : Prop := IsNilpotentLevelSubalgebra x N i ∧ Nil x J ∧
  J.toSubmodule = c.toSubmodule ⊔ i.toSubmodule ∧ (∀ a ∈ c, ∀ b ∈ c, Commute a b) ∧ (∀ a ∈ J, ∀ b ∈ i, a * b ∈ i ∧ b * a ∈ i) ∧
  ∃ L : List (Om × (GL (Fin k) K → Om)), (∀ y ∈ L, y.1 ∈ Subring.closure {a : Om | IsOfFinOrder a} ∧ Chr x N i J y.2) ∧ ∀ g ∈ OnePlusExtendedSubalgebra (one ka K) J, W g = (L.map fun y => y.1 * y.2 g).sum
def IsGenericCharacterWeightData (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (π : Kˣ) (m : ℕ) (x : P ka K) (g₀ : GL (Fin (k + 1)) K) (N : ℤ) (c i J : NonUnitalMatrixSubalgebra ka K (k + 1)) (W : GL (Fin (k + 1)) K → Om) : Prop :=
  N = 2 * m ∧ (∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) i ↔ Cong x m h) ∧ (∀ y ∈ c, Commute y (lw (k + 1) K)) ∧ g₀ ∈ OnePlusExtendedSubalgebra (one ka K) c ∧
  ∀ h : GL (Fin (k + 1)) K, W (g₀ * h) = if Cong x m h then ((OnePlusExtendedSubalgebra (one ka K) i).relIndex (OnePlusExtendedSubalgebra (one ka K) J) : Om) *
    ψ (-om (Pi.single x ((∑ i : Fin k, h.val i.castSucc i.succ) / (π : K) ^ (2 * m)))) else 0

theorem exists_weightData_of_forall_mem {T : Finset (P ka K)} {z} (hz : z ∈ T) (un : B.IsUnif z (π : K)) {M} (hM : 1 ≤ M) (R : P ka K → ℤ → NonUnitalMatrixSubalgebra ka K k → NonUnitalMatrixSubalgebra ka K k → NonUnitalMatrixSubalgebra ka K k → (GL (Fin k) K → Om) → Prop)
    (h : ∀ x ∈ T, ∃ N c i J W, IsLocalWeightData x N c i J W ∧ R x N c i J W) :
    ∃ D : WeightData ka K Om k, D.IsValidWeightData ∧ D.T = T ∧ D.M = M ∧ D.z = z ∧ ∀ x ∈ T, R x (D.N x) (D.c x) (D.i x) (D.J x) (D.W x) := by
  choose! N c i J W h using h
  refine ⟨⟨T, Finsupp.indicator T fun x _ => N x, c, i, J, W, z, π, M⟩, ⟨hz, un, hM, fun x e => Finsupp.indicator_of_notMem (s := T) e fun x _ => N x, fun x e => ?_⟩, rfl, rfl, rfl, fun x e => ?_⟩
  · simp only [Finsupp.indicator_of_mem e]; exact (h x e).1
  · simp only [Finsupp.indicator_of_mem e]; exact (h x e).2

theorem exists_list_weight_eq_sum_characters {I : Type} [Fintype I] {N} {i J : NonUnitalMatrixSubalgebra ka K k} {W : GL (Fin k) K → Om} (a : I → Om) (Θ : I → GL (Fin k) K → Om)
    (h : ∀ j, a j ∈ Subring.closure {a : Om | IsOfFinOrder a} ∧ Chr x N i J (Θ j)) (e : ∀ g ∈ OnePlusExtendedSubalgebra (one ka K) J, W g = ∑ j, a j * Θ j g) :
    ∃ L : List (Om × (GL (Fin k) K → Om)), (∀ y ∈ L, y.1 ∈ Subring.closure {a : Om | IsOfFinOrder a} ∧ Chr x N i J y.2) ∧ ∀ g ∈ OnePlusExtendedSubalgebra (one ka K) J, W g = (L.map fun y => y.1 * y.2 g).sum := by
  refine ⟨Finset.univ.toList.map fun j => (a j, Θ j), fun y hy => ?_, fun g hg => ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact h j
  · rw [e g hg, List.map_map, Finset.sum_map_toList]; rfl

theorem exists_genericCharacter_localWeightData (br : ClosureApproximationDescent) (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hK : K0 x = 0) (un : B.IsUnif x (π : K)) (hm : 1 ≤ m) {g₀ : GL (Fin (k + 1)) K}
    (h1 : g₀.val - 1 ∈ IwahoriRadical x Fin.rev) (h2 : Commute (g₀.val - 1) (lw (k + 1) K)) : ∃ N c i J W, IsLocalWeightData x N c i J W ∧ IsGenericCharacterWeightData om ψ π m x g₀ N c i J W := by
  have := fr.2.2.1
  have := fr.2.2.2.1
  have hm' : (1 : ℤ) ≤ m := by omega
  have id : ∀ a ∈ IwahoriRadical x Fin.rev, ∀ b ∈ BoundedValuationMatrices (k + 1) x (x.1.valuation (π : K) ^ (m : ℤ)), a * b ∈ BoundedValuationMatrices (k + 1) x (x.1.valuation (π : K) ^ (m : ℤ)) ∧
      b * a ∈ BoundedValuationMatrices (k + 1) x (x.1.valuation (π : K) ^ (m : ℤ)) := fun a ha b hb =>
    have i : a ∈ BoundedValuationMatrices (k + 1) x 1 := fun p q => (x.1.valuation_le_one_iff _).2 (ha p q).1
    ⟨by simpa only [one_mul] using mul_mem_boundedValuationMatrices i hb, by simpa only [mul_one] using mul_mem_boundedValuationMatrices hb i⟩
  let i : NonUnitalMatrixSubalgebra ka K (k + 1) := (BoundedValuationMatrices (k + 1) x (x.1.valuation (π : K) ^ (m : ℤ))).toNonUnitalSubalgebra fun a b p q => (id a (mem_iwahoriRadical_of_mem_boundedValuationMatrices _ un hm' p) b q).1
  let c : NonUnitalMatrixSubalgebra ka K (k + 1) := NonUnitalAlgebra.adjoin ka {g₀.val - 1}
  have c0 : g₀.val - 1 ∈ c := NonUnitalAlgebra.subset_adjoin _ rfl
  have c1 : c ≤ IwahoriRadical x Fin.rev := NonUnitalAlgebra.adjoin_le (Set.singleton_subset_iff.2 h1)
  have c2 : ∀ y, Commute y (g₀.val - 1) → ∀ a ∈ c, Commute y a := fun y hy a ha => NonUnitalAlgebra.commute_of_mem_adjoin_singleton_of_commute ha hy
  have i1 : i ≤ IwahoriRadical x Fin.rev := fun _ p => mem_iwahoriRadical_of_mem_boundedValuationMatrices _ un hm' p
  have s1 : c.toSubmodule ⊔ i.toSubmodule ≤ (IwahoriRadical x Fin.rev).toSubmodule := sup_le c1 i1
  let J : NonUnitalMatrixSubalgebra ka K (k + 1) := (c.toSubmodule ⊔ i.toSubmodule).toNonUnitalSubalgebra fun a b p q => by
    obtain ⟨b, hb, b', hb', rfl⟩ := Submodule.mem_sup.1 q
    have := (id a (s1 p) b' hb').1
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 p
    rw [mul_add, add_mul a, add_assoc]
    exact Submodule.add_mem_sup (mul_mem (s := c) ha hb) (add_mem (id b (c1 hb) a' ha').2 this)
  have le : ∀ {h : GL (Fin (k + 1)) K}, Cong x (2 * m) h → Cong x m h := fun h => (cong_iff_sub_one_mem_boundedValuationMatrices un _ _).2 ⟨h.1, fun a b => (h.2 _ un a b).trans
    (zpow_le_zpow_right_of_le_one₀ (valuation_units_pos _ _) un.1.le (by omega))⟩
  have ni : IsNilpotentLevelSubalgebra x (2 * m) i := ⟨by omega, nil_of_le_iwahoriRadical _ i1, fun h hh => (le hh).2 _ un⟩
  have nJ : IsNilpotentLevelSubalgebra x (2 * m) J := ⟨by omega, nil_of_le_iwahoriRadical _ s1, fun h hh => Submodule.mem_sup_right (ni.2.2 h hh)⟩
  have ji : ∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) i ↔ Cong x m h := fun h =>
    ⟨fun p => (cong_iff_sub_one_mem_boundedValuationMatrices un _ _).2 ⟨mem_Kx_of_mem_JJ_one fr un ni p, (mem_JJ_one_iff_sub_one_mem fr un ni).1 p⟩, fun p => mem_onePlusExtendedSubalgebra_one_of_sub_one_mem (p.2 _ un)⟩
  have cc : ∀ a ∈ c, ∀ b ∈ c, Commute a b := fun a p => c2 a (c2 _ rfl a p).symm
  have cl : ∀ y ∈ c, Commute y (lw (k + 1) K) := fun y p => (c2 _ h2.symm y p).symm
  have cJ : OnePlusExtendedSubalgebra (one ka K) c ≤ OnePlusExtendedSubalgebra (one ka K) J := onePlusExtendedSubalgebra_mono fun _ p => Submodule.mem_sup_left p
  obtain ⟨I, _, Θ, t1, t2⟩ := exists_characters_sum_eq_relIndex_mul_indicator (OnePlusExtendedSubalgebra (one ka K) J) (OnePlusExtendedSubalgebra (one ka K) c) (OnePlusExtendedSubalgebra (one ka K) i) (Kb (one ka K) x (2 * m)) (fun h => (SuperdiagonalLevelCharacter om ψ π m x h)⁻¹)
    (onePlusExtendedSubalgebra_mono fun _ p => Submodule.mem_sup_right p) cJ (fun a p b q => commute_of_mem_onePlusExtendedSubalgebra cc p q)
    (fun g hg => exists_mul_eq_of_mem_onePlusExtendedSubalgebra (local_hyp_one_of_isUnif fr un) nJ rfl (fun a p => id a (s1 p)) hg)
    (fun y p => have p := (mem_Kb_one_iff_cong br fr un (by omega)).1 p; ⟨(ji y).2 (le p), by rw [superdiagonalLevelCharacter_eq_one_of_cong fr hK un p, inv_one]⟩) (relIndex_Kb_onePlusExtendedSubalgebra_ne_zero br fr un nJ)
    (fun a p b q => by rw [superdiagonalLevelCharacter_mul fr hK un ((ji a).1 p) ((ji b).1 q), mul_inv])
    fun a p b q => ⟨(ji _).2 (cong_conj_of_mem_Kx (mem_Kx_of_mem_JJ_one fr un nJ (cJ p)) ((ji b).1 q)), by rw [superdiagonalLevelCharacter_conj cl p]⟩
  have g1 := inv_mem (cJ (mem_onePlusExtendedSubalgebra_one_of_sub_one_mem c0))
  refine ⟨2 * m, c, i, J, fun g => if g₀⁻¹ * g ∈ OnePlusExtendedSubalgebra (one ka K) i then ((OnePlusExtendedSubalgebra (one ka K) i).relIndex (OnePlusExtendedSubalgebra (one ka K) J) : Om) * (SuperdiagonalLevelCharacter om ψ π m x (g₀⁻¹ * g))⁻¹ else 0,
    ⟨ni, nJ.2.1, rfl, cc, fun a p => id a (s1 p), exists_list_weight_eq_sum_characters (fun j => Θ j g₀⁻¹) Θ (fun j => ⟨Subring.subset_closure ((t1 j).2.2 _ g1), fun h p => ?_, (t1 j).1, fun g p h q u e => ?_⟩)
    fun g hg => ?_⟩, rfl, ji, cl, mem_onePlusExtendedSubalgebra_one_of_sub_one_mem c0, fun h => ?_⟩
  · rw [(t1 j).2.1 h ((ji h).2 (le p)), superdiagonalLevelCharacter_eq_one_of_cong fr hK un p, inv_one]
  · have : u.val - 1 = (g.val - 1) + (h.val - 1) := by rw [eq_sub_of_add_eq e]; abel
    rw [(t1 j).2.1 g p, (t1 j).2.1 h q, (t1 j).2.1 u (mem_onePlusExtendedSubalgebra_one_of_sub_one_mem (this ▸ add_mem ((mem_JJ_one_iff_sub_one_mem fr un ni).1 p) ((mem_JJ_one_iff_sub_one_mem fr un ni).1 q))), superdiagonalLevelCharacter_eq_mul_of_add e, mul_inv]
  · exact (t2 _ (mul_mem g1 hg)).symm.trans (Finset.sum_congr rfl fun j _ => (t1 j).1 _ g1 _ hg)
  · simp only [inv_mul_cancel_left, ji, AddChar.map_neg_eq_inv, SuperdiagonalLevelCharacter]

theorem iwahoriRadical_localWeightData (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hK : K0 x = 0) (un : B.IsUnif x (π : K)) {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K x) Om} (hω : ω ≠ 1) :
    IsLocalWeightData x 2 ⊥ (IwahoriRadical x id) (IwahoriRadical x id) fun h : GL (Fin (k + 1)) K => (Nat.card ka : Om) ^ (x.deg * (k + 1)) * ω (ResidueClassAtPlace x (∏ i, AffineSimpleCoord π h i)) := by
  have := finite_residueField_place₂ (local_hyp_one_of_isUnif fr un).ok x
  have := Fintype.ofFinite (FunctionFieldLFunctionRoots.PlaceResidueField ka K x)
  have := fr.1
  obtain ⟨Ψ, ne, -⟩ := exists_residue_addChar_ne_one fr hK un
  have ni : IsNilpotentLevelSubalgebra x 2 (IwahoriRadical (k := k + 1) x id) := ⟨by omega, nil_of_le_iwahoriRadical _ le_rfl, fun h hh => mem_iwahoriRadical_of_mem_boundedValuationMatrices _ un (by omega) (hh.2 _ un)⟩
  have iv : ∀ {h}, h ∈ OnePlusExtendedSubalgebra (one ka K) (IwahoriRadical (k := k + 1) x id) → MemProUnipotentIwahori x π h := fun p a b => by
    have := (mem_JJ_one_iff_sub_one_mem fr un ni).1 p a b
    split_ifs with e
    exacts [un.2 _ (this.2 e), (x.1.valuation_le_one_iff _).2 this.1]
  have mc : ∀ (ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K x) Om) a, ω a ∈ Subring.closure {a : Om | IsOfFinOrder a} := fun ω a => by
    by_cases ha : a = 0
    · rw [ha, MulChar.map_zero]; exact zero_mem _
    · exact Subring.subset_closure ((ω.toMonoidHom.comp (Units.coeHom _)).isOfFinOrder (isOfFinOrder_of_finite (Units.mk0 a ha)))
  refine ⟨ni, ni.2.1, (sup_eq_right.2 fun _ h => bot_le (a := IwahoriRadical x id) h).symm, fun a p b _ => by rw [NonUnitalAlgebra.mem_bot.1 p]; exact Commute.zero_left _, fun a p b q => ⟨mul_mem p q, mul_mem q p⟩,
    exists_list_weight_eq_sum_characters (fun l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K x)ˣ => gaussSum ω Ψ ^ (k + 1) * ω⁻¹ (∏ i, l i : (FunctionFieldLFunctionRoots.PlaceResidueField ka K x)ˣ)) (fun l h => (Ψ (∑ i, l i * ResidueClassAtPlace x (AffineSimpleCoord π h i)))⁻¹)
    (fun l => ⟨mul_mem (pow_mem (sum_mem fun a _ => mul_mem (mc _ _) (Subring.subset_closure (Ψ.toMonoidHom.isOfFinOrder (isOfFinOrder_of_finite (Multiplicative.ofAdd a))))) _) (mc _ _),
      fun h p => by simp [residueClass_affineSimpleCoord_eq_zero un p], fun g p h q => ?_, fun g p h q u e => ?_⟩) fun g p => ?_⟩
  · simp only [residueClass_affineSimpleCoord_mul un (iv p) (iv q), mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul, mul_inv]
  · have : u.val - 1 = (g.val - 1) + (h.val - 1) := by rw [eq_sub_of_add_eq e]; abel
    have : ∀ i, AffineSimpleCoord π u i = AffineSimpleCoord π g i + AffineSimpleCoord π h i := fun i => by simp only [AffineSimpleCoord, this, Matrix.add_apply, add_div]
    simp only [this, residueClass_add (affineSimpleCoord_mem (iv p) _) (affineSimpleCoord_mem (iv q) _), mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul, mul_inv]
  · rw [(residueClass_sum_and_prod (affineSimpleCoord_mem (iv p))).2, pow_mul, ← Nat.cast_pow, ← ((FunctionFieldLFunctionRoots.base_holds ka K fr.2.1).2.2.2.2.2.2.1 x).2, Nat.card_eq_fintype_card, card_pow_mul_char_prod_eq_sum_gaussSum hω ne]

theorem exists_weightData_of_premises : G1 → ConstantExtensionBaseChange.E0 → ConstantExtensionBaseChange.ClosureApproximationDescent → ConstantExtensionBaseChange.WeightDataExistence := by
  intro _ _ br ka K Om _ _ _ _ gen K0 om ψ k fr pi T un hK z hz M m hM hm
  have p1 := fun x (e : x ∈ T) => exists_genericCharacter_localWeightData (k := k) (m := m) (g₀ := 1) br fr (hK x e) (un x) (by omega) (by simp) (by simp)
  refine ⟨?_, fun ω hω => ?_⟩
  · have i : (1 + (pi z : K)) • (1 + lw (k + 1) K) - 1 ∈ IwahoriRadical z Fin.rev := fun a b => by
      have p : (pi z : K) ∈ z.1 := (z.1.valuation_le_one_iff _).1 (un z).1.le
      by_cases e : a = b
      · subst e; simpa [lw, p] using (un z).1
      · by_cases e' : (a : ℕ) = b + 1
        · exact ⟨by simpa [lw, e, e'] using add_mem (one_mem _) p, fun q => by rw [Fin.rev_le_rev] at q; omega⟩
        · simp [lw, e, e']
    obtain ⟨g, hg⟩ := exists_unit_eq_one_add_of_nil (nil_of_le_iwahoriRadical _ le_rfl) i
    rw [add_sub_cancel] at hg
    obtain ⟨D, a, b, c, rfl, d⟩ := exists_weightData_of_forall_mem hz (un z) hM (fun x => IsGenericCharacterWeightData om ψ (pi x) m x (if x = z then g else 1)) fun x e => by
      split_ifs with q
      · subst q
        exact exists_genericCharacter_localWeightData br fr (hK x e) (un x) (by omega) (hg ▸ i) (hg ▸ (((Commute.one_left _).add_left rfl).smul_left _).sub_left (Commute.one_left _))
      · exact p1 x e
    exact ⟨D, a, b, c, hm, ⟨g, hg, by have := d _ hz; rwa [if_pos rfl] at this⟩, fun x e q => by have := d x (b ▸ e); rwa [if_neg q] at this⟩
  · obtain ⟨D, a, b, c, -, d⟩ := exists_weightData_of_forall_mem hz (un z) hM (fun x N c i J W => (x = z → N = 2 ∧ c = ⊥ ∧ i = IwahoriRadical z id ∧
        W = fun h : GL (Fin (k + 1)) K => (Nat.card ka : Om) ^ (z.deg * (k + 1)) * ω (ResidueClassAtPlace z (∏ i, AffineSimpleCoord (pi z) h i))) ∧ (x ≠ z → IsGenericCharacterWeightData om ψ (pi x) m x 1 N c i J W)) fun x e => by
      by_cases q : x = z
      · subst q
        exact ⟨_, _, _, _, _, iwahoriRadical_localWeightData fr (hK x e) (un x) hω, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun q => (q rfl).elim⟩
      · obtain ⟨_, _, _, _, _, s, t⟩ := p1 x e
        exact ⟨_, _, _, _, _, s, fun r => (q r).elim, fun _ => t⟩
    obtain ⟨d1, d2, d3, d4⟩ := (d z hz).1 rfl
    refine ⟨D, a, b, c, b ▸ hz, hω, by omega, d1, d2, fun y => by rw [d3]; rfl, fun h _ s e => ?_, fun x e => (d x (b ▸ e)).2⟩
    simp only [d4, Fin.prod_univ_castSucc, affineSimpleCoord_castSucc, affineSimpleCoord_last, ← e, residueClass_coe]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
