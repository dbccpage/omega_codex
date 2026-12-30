import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.IntrinsicPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.LeadingTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.Part01

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable (F : Type) [Group F] [TopologicalSpace F] [Pf F] (j : ℕ) (R : Type) [CommRing R]
theorem continuous_conj_action_tuple : Continuous fun z : F × (Fin j → F) => (MulAut.conj z.1 ∘ z.2 : Fin j → F) :=
  continuous_pi fun i => by
    change Continuous fun z : F × (Fin j → F) => z.1 * z.2 i * z.1⁻¹
    fun_prop
def testFunctionConjRep : F →* Module.End R (LocallyConstant (Fin j → F) R) where
  toFun x :=
    { toFun := fun φ => φ.comap ⟨fun t => MulAut.conj x⁻¹ ∘ t, (continuous_conj_action_tuple F j).comp (Continuous.prodMk_right x⁻¹)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ t; exact congrArg φ (funext fun i => by simp)
  map_mul' x y := by ext φ t; exact congrArg φ (funext fun i => by simp [mul_assoc])
variable {F j R}
theorem conjRep_apply₂ (x : F) (φ : LocallyConstant (Fin j → F) R) (t) : testFunctionConjRep F j R x φ t = φ (MulAut.conj x⁻¹ ∘ t) := rfl
theorem conjRep_inv_apply (x : F) (φ : LocallyConstant (Fin j → F) R) (t) : testFunctionConjRep F j R x⁻¹ φ t = φ (MulAut.conj x ∘ t) := by rw [conjRep_apply₂, inv_inv]
theorem isLocallyConstant_curry₂ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] (Z : Y → LocallyConstant X R)
    (hZ : IsLocallyConstant fun z : Y × X => Z z.1 z.2) : IsLocallyConstant Z := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro ψ
  have h : IsLocallyConstant fun z : Y × X => Z z.1 z.2 - ψ z.2 := hZ.sub (ψ.isLocallyConstant.comp_continuous continuous_snd)
  have h2 := isClosedMap_fst_of_compactSpace _ (h.isOpen_fiber 0).isClosed_compl
  convert h2.isOpen_compl using 1
  ext x
  simp [LocallyConstant.ext_iff, sub_eq_zero]
theorem isLocallyConstant_conjRep (φ : LocallyConstant (Fin j → F) R) : IsLocallyConstant fun x => testFunctionConjRep F j R x φ :=
  isLocallyConstant_curry₂ _ (φ.isLocallyConstant.comp_continuous ((continuous_conj_action_tuple F j).comp (continuous_fst.inv.prodMk continuous_snd)))
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} (S : ProPSurfaceGroup p g n F)
def surfaceDualElement : (Fin g ⊕ Fin g) ⊕ Fin n → F := DualGenerators S.a S.b fun i => S.c i (ofAdd 1)
def isChainDualToCocycle (z : F × (Fin j → F) → R) (ψ : (Fin g ⊕ Fin g) ⊕ Fin n → LocallyConstant (Fin j → F) R) : Prop :=
  ∃ Z : F → LocallyConstant (Fin j → F) R, (∀ x t, Z x t = z (x⁻¹, t)) ∧ isDualChain (testFunctionConjRep F j R) S.a S.b (fun i => S.c i (ofAdd 1)) Z ψ
def cocycleMeasurePairing (k : ℕ) (z : F × (Fin j → F) → ZMod (p ^ k)) (o : F → TestFunctionFunctional p (Fin j → F)) : ZMod (p ^ k) :=
  ∑ s, o (surfaceDualElement S s)⁻¹ k (Classical.epsilon (isChainDualToCocycle S z) s)
variable {S}
theorem conjRep_cocycle_of_Zp {z : F × (Fin j → F) → R} (hz : IsParabolicFunctionCocycle S z) {Z : F → LocallyConstant (Fin j → F) R} (h : ∀ x t, Z x t = z (x⁻¹, t)) :
    IsLocallyConstant Z ∧ ∀ x y, Z (x * y) = Z x + testFunctionConjRep F j R x (Z y) := by
  refine ⟨isLocallyConstant_curry₂ _ ?_, fun x y => ?_⟩
  · simp only [h]
    exact hz.1.comp_continuous (continuous_fst.inv.prodMk continuous_snd)
  · ext t
    rw [LocallyConstant.add_apply, conjRep_apply₂, h, h, h, mul_inv_rev, hz.2.1, add_comm]
theorem cocycle_inv_eq_of_eq_sub {V : Type} [AddCommGroup V] [Module R V] {G : Type} [Group G] {ρ : G →* Module.End R V} {Z : G → V} (hZ : ∀ x y, Z (x * y) = Z x + ρ x (Z y))
    {x : G} {y : V} (h : Z x = ρ x y - y) : Z x⁻¹ = ρ x⁻¹ y - y := by
  have Z1 : Z 1 = 0 := by simpa using hZ 1 1
  have := hZ x⁻¹ x
  rw [inv_mul_cancel, Z1, h, map_sub, rep_inv_apply_rep_apply] at this
  rw [eq_neg_of_add_eq_zero_left this.symm, neg_sub]
theorem isChainDualToCocycle_epsilon {z : F × (Fin j → F) → R} (hz : IsParabolicFunctionCocycle S z) : isChainDualToCocycle S z (Classical.epsilon (isChainDualToCocycle S z)) := by
  refine Classical.epsilon_spec (p := isChainDualToCocycle S z) ?_
  let Z : F → LocallyConstant (Fin j → F) R := fun x => ⟨fun t => z (x⁻¹, t), hz.1.comp_continuous (Continuous.prodMk_right x⁻¹)⟩
  obtain ⟨ψ, h⟩ := exists_isDualChain (ρ := testFunctionConjRep F j R) (a := S.a) (b := S.b) (c := fun i => S.c i (ofAdd 1)) (Z := Z) fun i => by
    obtain ⟨ξ, h1, h2⟩ := hz.2.2 i
    refine ⟨⟨ξ, h1⟩, ?_⟩
    rw [← inv_inv (S.c i _)]
    refine cocycle_inv_eq_of_eq_sub (conjRep_cocycle_of_Zp hz fun _ _ => rfl).2 ?_
    ext t
    rw [LocallyConstant.sub_apply, conjRep_inv_apply]
    exact (congrArg (fun x => z (x, t)) (inv_inv _)).trans (h2 t)
  exact ⟨ψ, Z, fun _ _ => rfl, h⟩
def functionalFamilyLinearForm {k : ℕ} (o : F → TestFunctionFunctional p (Fin j → F)) (h : ∀ x φ ψ, o x k (φ + ψ) = o x k φ + o x k ψ) (x : F) :
    LocallyConstant (Fin j → F) (ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] ZMod (p ^ k) := (AddMonoidHom.mk' (o x⁻¹ k) (h _)).toZModLinearMap (p ^ k)
theorem Tv_one_conj_iff_conjRep {k : ℕ} (x : F) (φ ψ : LocallyConstant (Fin j → F) (ZMod (p ^ k))) :
    IsScaledPullback 1 (MulAut.conj x ∘ ·) φ ψ ↔ ψ = testFunctionConjRep F j _ x⁻¹ φ := by
  simp only [IsScaledPullback, LocallyConstant.ext_iff, conjRep_inv_apply, map_one, one_mul]
variable {o : F → TestFunctionFunctional p (Fin j → F)} (ho : IsParabolicMeasureCocycle S o) (k : ℕ)
theorem pairing_cocycle_mul (x y v) : functionalFamilyLinearForm o (fun x => (ho.1.1 x).1 k) (x * y) v = functionalFamilyLinearForm o (fun x => (ho.1.1 x).1 k) y v + functionalFamilyLinearForm o (fun x => (ho.1.1 x).1 k) x (testFunctionConjRep F j _ y v) := by
  change o (x * y)⁻¹ k v = o y⁻¹ k v + o x⁻¹ k _
  rw [mul_inv_rev]
  exact ho.1.2.2 _ _ k _ _ ((Tv_one_conj_iff_conjRep _ _ _).2 (by rw [inv_inv]))
theorem pairing_cocycle_cusp_inv_eq_zero (i v) (h : testFunctionConjRep F j _ (S.c i (ofAdd 1))⁻¹ v = v) : functionalFamilyLinearForm o (fun x => (ho.1.1 x).1 k) (S.c i (ofAdd 1))⁻¹ v = 0 := by
  change o (S.c i (ofAdd 1))⁻¹⁻¹ k v = 0
  rw [inv_inv]
  exact ho.2 i k v fun t => by rw [← conjRep_inv_apply, h]
include ho in
theorem pairing_nu_eq_sum {z : F × (Fin j → F) → ZMod (p ^ k)} {ψ} (h : isChainDualToCocycle S z ψ) : cocycleMeasurePairing S k z o = ∑ s, o (surfaceDualElement S s)⁻¹ k (ψ s) := by
  obtain ⟨Z, h1, h2⟩ := Classical.epsilon_spec (p := isChainDualToCocycle S z) ⟨ψ, h⟩
  obtain ⟨Z', h3, h4⟩ := h
  obtain rfl : Z = Z' := by funext x; ext t; rw [h1, h3]
  exact sum_isDualChain_eq_sum_isDualChain (pairing_cocycle_mul ho k) S.one (pairing_cocycle_cusp_inv_eq_zero ho k) h2 h4
include ho in
theorem exists_Bd_of_pairing_nu_eq_zero (h : ∀ k z, IsParabolicFunctionCocycle S z → cocycleMeasurePairing S k z o = 0) : ∃ m, IsPadicMeasure₂ m ∧ ∀ x, Bd 1 (MulAut.conj x ∘ ·) (o x) m := by
  let c : Fin n → F := fun i => S.c i (ofAdd 1)
  obtain ⟨m, hm, hb⟩ := cuspidal_extension_lemma_two p (Fin j → F) _ (fun _ _ => False) (fun s t => MulAut.conj (surfaceDualElement S s)⁻¹ ∘ t) (fun s => o (surfaceDualElement S s)⁻¹)
    (fun s => (continuous_conj_action_tuple F j).comp (Continuous.prodMk_right _)) (fun s => ho.1.1 _) (by
      intro k ψ _ hψ
      let ρ := testFunctionConjRep F j (ZMod (p ^ k))
      have cyc : ∑ s, (ρ (DualGenerators S.a S.b c s) (ψ s) - ψ s) = 0 := by
        ext t
        exact (map_sum (LocallyConstant.evalRingHom t) _ _).trans (hψ t)
      obtain ⟨Z, zl, zc, za, zb, zw⟩ := zx_holds₂ p g n F S k _ ρ (fun i => ρ (HandlePrefixWord S.a S.b i)⁻¹ (-ψ (.inl (.inl i))))
        (fun i => ρ (HandlePrefixWord S.a S.b i * S.a i)⁻¹ (-ψ (.inl (.inr i))))
        (fun i => ρ (CuspPrefixWord S.a S.b c i)⁻¹ (ρ (DualGenerators S.a S.b c (.inr i)) (ψ (.inr i)) - ψ (.inr i))) (fun v => (isLocallyConstant_conjRep v).isOpen_fiber v) (by
          intro D _ π e a b d he ha hb hd
          have e1 : e 1 = 0 := by simpa using he 1 1
          rw [fox_cocycle_apply_surface_word (fun x => (ρ x).toAddMonoidHom) (rep_mul_apply ρ) π e he e1 a b d S.a S.b c (fun i => (ha i).1) (fun i => (hb i).1) (fun i => (hd i).1), ← cyc,
            Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [LinearMap.toAddMonoidHom_coe, fun i => (ha i).2, fun i => (hb i).2, fun i => (hd i).2, rep_apply_inv_apply, map_neg, neg_sub_neg])
      have ch : isDualChain ρ S.a S.b c Z ψ := ⟨fun i => by rw [za, rep_apply_inv_apply], fun i => by rw [zb, rep_apply_inv_apply], fun i => by rw [zw, rep_apply_inv_apply]⟩
      rw [← pairing_nu_eq_sum ho k (z := fun y => Z y.1⁻¹ y.2) ⟨Z, fun x t => by simp only [inv_inv], ch⟩]
      refine h k _ ⟨isLocallyConstant_eval_diagonal (fun y : F × (Fin j → F) => Z y.1⁻¹) (zl.comp_continuous continuous_fst.inv) (fun y v => v y.2)
        fun v => v.isLocallyConstant.comp_continuous continuous_snd, fun x y t => ?_, fun i => ⟨_, (ρ (CuspPrefixWord S.a S.b c i)⁻¹ (ψ (.inr i))).isLocallyConstant, fun t => ?_⟩⟩
      · simp only [mul_inv_rev, zc, LocallyConstant.add_apply, ρ, conjRep_inv_apply, add_comm]
      · dsimp only
        rw [cocycle_inv_eq_of_eq_sub zc (cocycle_cusp_eq_of_dualChain ch i), LocallyConstant.sub_apply, conjRep_inv_apply]
        rfl)
  let O := fun k => functionalFamilyLinearForm o (fun x => (ho.1.1 x).1 k)
  have hO : ∀ k x y v, O k (x * y) v = O k y v + O k x (testFunctionConjRep F j _ y v) := pairing_cocycle_mul ho
  let H : Subgroup F :=
    { carrier := {x | ∀ k v, O k x v = m k (testFunctionConjRep F j _ x v) - m k v}
      one_mem' := fun k v => by rw [cocycleForm_one_apply (hO k), rep_one_apply, sub_self]
      mul_mem' := fun {x y} hx hy k v => by rw [hO, hx, hy, rep_mul_apply]; abel
      inv_mem' := fun {x} hx k v => by
        have := hO k x x⁻¹ v
        rw [mul_inv_cancel, cocycleForm_one_apply (hO k), hx, rep_apply_inv_apply] at this
        linear_combination -this }
  have Hc : IsClosed (H : Set F) := by
    change IsClosed {x | ∀ k v, O k x v = m k (testFunctionConjRep F j _ x v) - m k v}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun k => isClosed_iInter fun v => ?_
    have h : IsLocallyConstant fun x => O k x v - (m k (testFunctionConjRep F j _ x v) - m k v) :=
      ((ho.1.2.1 k v).comp_continuous continuous_inv).sub ((isLocallyConstant_conjRep v).comp fun w => m k w - m k v)
    simpa only [sub_eq_zero] using h.isClosed_fiber 0
  obtain ⟨ga, gb, gc⟩ := generators_mem_of_modified_mem H S.a S.b c fun s k v => hb s k v _ (fun _ _ h => h.elim) fun t => rfl
  refine ⟨m, hm, fun x k φ ψ h => ?_⟩
  rw [(Tv_one_conj_iff_conjRep _ _ _).1 h]
  refine Eq.trans ?_ (mem_closed_subgroup_of_generators_mem₅ S H Hc ga gb gc x⁻¹ k φ)
  change _ = o x⁻¹⁻¹ k φ
  rw [inv_inv]
end
theorem cocyclePairingFunctionsMeasures_of : MarkedAutomorphismsLift → HyperbolicSurfaceCuspLemma → CocyclePairingFunctionsMeasures := by
  intro hN hU p _ g n F _ _ _ S j hy
  refine ⟨cocycleMeasurePairing S, fun k z hz => ?_, fun o ho => exists_Bd_of_pairing_nu_eq_zero ho⟩
  obtain ⟨Z, e, ch⟩ := isChainDualToCocycle_epsilon hz
  obtain ⟨zl, zc⟩ := conjRep_cocycle_of_Zp hz e
  have nu : ∀ o, cocycleMeasurePairing S k z o = ∑ s, o (surfaceDualElement S s)⁻¹ k (Classical.epsilon (isChainDualToCocycle S z) s) := fun _ => rfl
  generalize Classical.epsilon (isChainDualToCocycle S z) = ψ at ch nu
  refine ⟨?_, fun o ho => ⟨fun z' hz' => ?_, fun k' θ => ?_, fun ξ h1 h2 => ?_, fun h1 h2 => ?_, fun f o' h1 h2 h3 => ?_, fun σ u o' h1 h2 h3 => ?_⟩⟩
  · let E := (Fintype.equivFin ((Fin g ⊕ Fin g) ⊕ Fin n)).symm
    refine ⟨_, fun i => (surfaceDualElement S (E i))⁻¹, fun i => ψ (E i), fun t => ?_, fun o => (nu o).trans (E.sum_comp fun s => o (surfaceDualElement S s)⁻¹ k (ψ s)).symm⟩
    refine (E.sum_comp fun s => ψ s (MulAut.conj (surfaceDualElement S s)⁻¹ ∘ t) - ψ s t).trans ?_
    have := congrArg (LocallyConstant.evalRingHom t) (isDualChain_sum_sub_eq_zero zc S.one ch)
    rw [map_sum] at this
    exact this
  · obtain ⟨Z', e', ch'⟩ := isChainDualToCocycle_epsilon hz'
    rw [pairing_nu_eq_sum ho k (z := z + z') ⟨Z + Z', fun x t => by simp [e, e'], isDualChain_add ch ch'⟩, nu, cocycleMeasurePairing, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => (ho.1.1 _).1 k _ _
  · let T : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) →+ LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k')) :=
      AddMonoidHom.mk' (LocallyConstant.map θ) fun _ _ => LocallyConstant.ext fun _ => map_add θ _ _
    rw [pairing_nu_eq_sum ho k' (z := θ ∘ z) ⟨_, fun x t => congrArg θ (e x t), isDualChain_map ch (testFunctionConjRep F _ _) T fun _ _ => rfl⟩, nu, map_sum]
    exact Finset.sum_congr rfl fun s _ => (ho.1.1 _).2 k k' θ _ _ fun _ => rfl
  · obtain rfl : Z = fun x => testFunctionConjRep F _ _ x ⟨ξ, h1⟩ - ⟨ξ, h1⟩ := by
      funext x; ext t; rw [e, h2]; rfl
    exact (nu o).trans (sum_isDualChain_coboundary_eq_zero (pairing_cocycle_mul ho k) S.one (pairing_cocycle_cusp_inv_eq_zero ho k) _ ch)
  · have c1 : ∀ x : F, (MulAut.conj x ∘ (1 : Fin (j + 1) → F)) = 1 := fun x => funext fun i => map_one _
    rw [pairing_nu_eq_sum ho k (ψ := fun s => LocallyConstant.const _ (ψ s 1)) ⟨Z, e, ?_⟩]
    · exact Finset.sum_eq_zero fun s _ => (h2 _).2 k _
    · have := isDualChain_map ch (testFunctionConjRep F (j + 1) _) (AddMonoidHom.mk' (fun v => LocallyConstant.const _ (v 1)) fun _ _ => rfl) fun x v => by
        ext t
        exact (congrArg v (c1 _)).symm
      convert this using 1
      · funext x; ext t
        exact (e x t).trans ((h1 _ _).trans (e x 1).symm)
      · rfl
  · rw [pairing_nu_eq_sum ho k (z := fun y => f y.2 * z y) ⟨_, fun x t => congrArg (f t * ·) (e x t),
      isDualChain_map ch (testFunctionConjRep F _ _) (AddMonoidHom.mulLeft ⟨f, h1⟩) fun x v => LocallyConstant.ext fun t => congrArg (· * _) (h2 _ t)⟩, nu]
    exact Finset.sum_congr rfl fun s _ => h3 _ _ _ fun _ => rfl
  · obtain ⟨P, _, _, _, A, ha, hb, hc⟩ := exists_surface_added_cusp S hy
    obtain ⟨β, hβ⟩ := hN p g n P F A S σ u h1 h2 fun i => by rw [hc]
    let T : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) →ₗ[ZMod (p ^ k)] LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
      { toFun := fun φ => φ.comap ⟨fun t => σ ∘ t, continuous_pi fun i => h1.comp (continuous_apply i)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hT : ∀ x v, T (testFunctionConjRep F _ _ (σ x) v) = testFunctionConjRep F _ _ x (T v) := fun x v => LocallyConstant.ext fun t => congrArg v (funext fun i => by simp)
    let O := functionalFamilyLinearForm (k := k) o fun x => (ho.1.1 x).1 k
    have hO : ∀ x y v, O (x * y) v = O y v + O x (testFunctionConjRep F _ _ y v) := pairing_cocycle_mul ho k
    have si : Continuous σ.symm := (Continuous.homeoOfEquivCompactToT2 (f := σ.toEquiv) h1).symm.continuous
    obtain ⟨χ, c1, c2⟩ := pairing_value_intrinsic A S ha hb hc (fun i => ((hU p g n F S hy).2.2 i).1) β σ u hβ (testFunctionConjRep F _ _) isLocallyConstant_conjRep O (fun x => (O (σ.symm x)).comp T) hO
      (fun x y v => by simp only [LinearMap.comp_apply, map_mul, hO, ← hT, MulEquiv.apply_symm_apply])
      (fun v => (ho.1.2.1 k (T v)).comp_continuous si.inv) T.toAddMonoidHom hT (fun x v => by simp) Z zl zc ψ ch
    rw [pairing_nu_eq_sum ho k (z := fun y => z (σ y.1, σ ∘ y.2)) ⟨fun x => T (Z (σ x)), fun x t => (e (σ x) (σ ∘ t)).trans (by simp only [map_inv]), c1⟩, nu]
    refine Eq.trans ?_ (congrArg _ c2)
    rw [← mul_assoc, ← map_mul, ← pow_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := h3 (σ.symm (surfaceDualElement S s))⁻¹ k (ψ s) (PadicInt.toZModPow k ((u : ℤ_[p]) ^ (j + 1)) • T (ψ s)) fun _ => rfl
    rw [map_inv, MulEquiv.apply_symm_apply] at this
    exact this.trans (map_smul (O (σ.symm (surfaceDualElement S s))) _ _)
end ProPGrothendieck.CuspidalExtension
