import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.KummerCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CuspValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.Heis

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.TransportRankOne.Cof

section
variable {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}

theorem nu_char (hP : PreAll α β x) {m : ℕ} [NeZero m] (a : Fin n → ZMod m) (ha : ∑ c : Fin n, a c = 0) :
    ∃ t : F →* Multiplicative (ZMod m), IsLocallyConstant t ∧ ∀ c : Fin n, t (x c) = Multiplicative.ofAdd (a c) := by
  obtain ⟨t, ⟨t1, -, -, t2⟩, -⟩ := hP.2 (Multiplicative (ZMod m)) (fun _ => 1) (fun _ => 1)
    (fun c => Multiplicative.ofAdd (a c)) (by
      rw [rel, List.prod_ofFn, List.prod_ofFn, ← ofAdd_sum, ha]
      simp)
  exact ⟨t, t1, t2⟩

def nu_z (m : ℕ) : Multiplicative (ZMod m) →* cf_H m where
  toFun a := ⟨0, 0, a.toAdd⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp

theorem nu_ord (h1 : 1 ≤ n) (h3 : 3 ≤ 2 * g + n) (hP : PreAll α β x) (m : ℕ) [NeZero m] (c : Fin n) :
    ∃ (P : Type) (_ : Group P) (_ : Finite P) (t : F →* P), IsLocallyConstant t ∧ orderOf (t (x c)) = m := by
  classical
  have ho : orderOf (Multiplicative.ofAdd (1 : ZMod m)) = m := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  by_cases h2 : 2 ≤ n
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 h2
    obtain ⟨c', hc'⟩ := exists_ne c
    obtain ⟨t, t1, t2⟩ := nu_char hP (m := m) (Pi.single c 1 - Pi.single c' 1) (by simp [Finset.sum_sub_distrib])
    exact ⟨_, inferInstance, inferInstance, t, t1, by rw [t2]; simpa [hc'.symm] using ho⟩
  · obtain rfl : n = 1 := by omega
    have : Finite (cf_H m) := Finite.of_equiv _ cofinalityDef1.symm
    let i0 : Fin g := ⟨0, by omega⟩
    let s : Fin g → ZMod m := Pi.single i0 (-1)
    obtain ⟨t, ⟨t1, -, -, t2⟩, -⟩ := hP.2 (cf_H m) (fun i => ⟨s i, 0, 0⟩) (fun _ => ⟨0, 1, 0⟩)
      (fun _ => nu_z m (Multiplicative.ofAdd 1)) (by
        have e1 : (fun i : Fin g => (⟨s i, 0, 0⟩ : cf_H m) * ⟨0, 1, 0⟩ * (⟨s i, 0, 0⟩ : cf_H m)⁻¹ * (⟨0, 1, 0⟩ : cf_H m)⁻¹) =
            nu_z m ∘ fun i : Fin g => Multiplicative.ofAdd (s i) := funext fun i => by
          rw [cofinality_lemma2]
          ext <;> simp [nu_z]
        rw [rel, e1, ← List.map_ofFn, ← map_list_prod, List.prod_ofFn, ← ofAdd_sum]
        simp only [s, Finset.sum_pi_single', Finset.mem_univ, if_true, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
          List.prod_nil, mul_one]
        rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one])
    refine ⟨_, inferInstance, this, t, t1, ?_⟩
    rw [t2, orderOf_injective (nu_z m) (fun a b h => Multiplicative.toAdd.injective (congrArg cf_H.z h)), ho]
end

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]

theorem nu_act {V : Place k M} {O : ValuationSubring Ω} {γ : Ω ≃ₐ[M] Ω} (hγ : Ine V O γ) {m : ℕ} (hm : 0 < m)
    {t : M} (ht : IsUnif V t) {s : Ω} (hs : s ^ m = algebraMap M Ω t) {ζ : k} (h : γ s = algebraMap k Ω ζ * s)
    {f : M} (hf : f ≠ 0) {r : Ω} (hr : r ^ m = algebraMap M Ω f) : γ r = algebraMap k Ω (ζ ^ ord V f) * r := by
  obtain ⟨w, hw1, ⟨u, hu⟩, hrw⟩ := exists_root_eq_uniformiserRoot_pow_mul_unit hγ.1 ht hm hs hf hr
  have hγw : γ w = w := stabiliser_fixes_root_of_unit hγ.1 hm hw1 hγ.2 (by rw [hu, AlgEquiv.commutes])
  rw [hrw, map_mul, map_zpow₀, h, hγw, mul_zpow, mul_assoc, map_zpow₀]

theorem nu_ne {m : ℕ} (hm : 0 < m) {f : M} (hf : f ≠ 0) {r : Ω} (hr : r ^ m = algebraMap M Ω f) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow hm.ne'] at hr
  exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 hf hr.symm

def nu_A (V : Place k M) (γ : Ω ≃ₐ[M] Ω) (m : ℕ) (ζ : k) : Prop := IsPrimitiveRoot ζ m ∧
  ∀ (f : M) (r : Ω), f ≠ 0 → r ^ m = algebraMap M Ω f → γ r = algebraMap k Ω (ζ ^ ord V f) * r

theorem nu_some {V : Place k M} {O : ValuationSubring Ω} (hO : O.comap (algebraMap M Ω) = V.1) {m : ℕ} (hm : 0 < m) :
    ∃ (ν : Ω ≃ₐ[M] Ω) (ζ : k), Ine V O ν ∧ nu_A V ν m ζ := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hm
  obtain ⟨ν, ζ, h1, h2, h3, -⟩ := stabiliser_cyclic_mod_open_subgroup hO ht ⊤ isOpen_univ hm hs
  exact ⟨ν, ζ, ⟨hO, h1⟩, h2, fun f r hf hr => nu_act ⟨hO, h1⟩ hm ht hs h3 hf hr⟩

theorem nu_prim {V : Place k M} {O : ValuationSubring Ω} {γ : Ω ≃ₐ[M] Ω} (hγ : Ine V O γ) {m : ℕ} (hm : 0 < m)
    {P : Type} [Group P] (φ : (Ω ≃ₐ[M] Ω) →* P) (hφ : IsLocallyConstant φ) (ho : orderOf (φ γ) = m)
    (hg : ∀ δ : Ω ≃ₐ[M] Ω, Ine V O δ → φ δ ∈ Subgroup.zpowers (φ γ)) : ∃ ζ : k, nu_A V γ m ζ := by
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hm
  obtain ⟨ν, ζ, h1, h2, -, h4⟩ := stabiliser_cyclic_mod_open_subgroup hγ.1 ht φ.ker (hφ.isOpen_fiber 1) hm hs
  obtain ⟨i, i1, i2⟩ := h4 γ hγ.2
  have hfin : IsOfFinOrder (φ γ) := orderOf_pos_iff.1 (ho ▸ hm)
  obtain ⟨j, hj⟩ := (hfin.mem_powers_iff_mem_zpowers).2 (hg ν ⟨hγ.1, h1⟩)
  have e1 : φ γ ^ (j * i) = φ γ ^ 1 := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, map_pow] at i1
    rw [pow_mul, show φ γ ^ j = φ ν from hj, pow_one, ← i1]
  have e2 := hfin.pow_eq_pow_iff_modEq.1 e1
  rw [ho] at e2
  have e3 : i.Coprime m := Nat.coprime_of_mul_modEq_one j (by rwa [mul_comm] at e2)
  exact ⟨ζ ^ i, h2.pow_of_coprime i e3, fun f r hf hr => nu_act hγ hm ht hs i2 hf hr⟩

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps
