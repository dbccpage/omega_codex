import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.AsaiFactor
import Gln.Functoriality.SmallRank.LFunctions.NonVanishing.SortedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.IrreducibleSupportProducts
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct UnitaryConverseTheorem.N UnitaryConverseTheorem.TwistChoiceAlgebra
open BaseChangeAndInduction.UnitarityOfLifts (sa sa_spec)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ residueCardAbove invAsaiLValueAtOne yV zc RealSubfieldPlacesOutside ZZ ofIsobaricDatum)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)} {Y : Multiset (CF k × ℝ)}
def tF (ρ : CF k) (χ : Hecke k) : CF k := cf (ρ.f.tw χ) ρ.2
def cF (ρ : CF k) : CF k := cf (ρ.f.cj (IsCMField.complexConj k).toRingEquiv) ρ.2
omit [IsCMField k] in
theorem twist_spherical_and_satake_eq (I : In) (ρ : CF k) (u : ρ.f.Unitary) {χ : Hecke k} {w : AutomorphicTensorProduct.Pl k} (h : χ.Unr w) (s : (ρ.f.loc w).Sph) :
    ((tF ρ χ).f.loc w).Sph ∧ sat ((tF ρ χ).f.loc w) = (sat (ρ.f.loc w)).map (· * un χ w) := by
  obtain ⟨t, ht⟩ := BaseChangeAndInduction.Ai.unr_nu (v := w) (χ := lch χ w) h
  have s' := (CMBaseChange.sph_tw I ρ u χ ht s).1
  exact ⟨s', SupportCharacterSeparation.sat_tw I.glob ρ.f ρ.2 χ s s'⟩
theorem spherical_cF_and_sat_eq (I : In) (ρ : CF k) (u : ρ.f.Unitary) {w : AutomorphicTensorProduct.Pl k} (s : (ρ.f.loc (cv w)).Sph) :
    ((cF ρ).f.loc w).Sph ∧ sat ((cF ρ).f.loc w) = sat (ρ.f.loc (cv w)) := by
  have : ((cF ρ).f.loc (cv (cv w))).Sph ∧ sat ((cF ρ).f.loc (cv (cv w))) = sat (ρ.f.loc (cv w)) :=
    BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp ρ.f ρ.2 u (IsCMField.complexConj k).toRingEquiv (cv w) s
  rwa [conjPlace_conjPlace₂] at this
theorem eulerFactor_pair (I : In) (h : IsUnitarySphericalShiftedFamily Y S) {χ χ' : Hecke k} (u : UH χ) (u' : UH χ') (S' : Finset (AutomorphicTensorProduct.Pl k))
    (hS : ∀ w ∉ S', w ∉ S ∧ cv w ∉ S ∧ χ.Unr w ∧ χ'.Unr (cv w)) :
    HasBoundedEulerProduct fun (w : {w // w ∉ S'}) s => ev2 ((sN Y w.1).map (· * (un χ w.1 * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s))))
      ((sN Y (cv w.1)).map (· * (un χ' (cv w.1) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))) (SymplecticTransfer.qv w.1 : ℂ)⁻¹ := by
  have ut : ∀ p ∈ Y, ∀ {η}, UH η → (tF p.1 η).f.Unitary := fun p m η e => BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary p.1.f η e (h p m).1
  have a : ∀ p ∈ Y, ∀ w ∉ S', _ := fun p m w hw => twist_spherical_and_satake_eq I p.1 (h p m).1 (hS w hw).2.2.1 ((h p m).2.2.2 w (hS w hw).1)
  have b : ∀ p ∈ Y, ∀ w ∉ S', _ := fun p m w hw =>
    twist_spherical_and_satake_eq I p.1 (h p m).1 (hS w hw).2.2.2 ((h p m).2.2.2 (cv w) (hS w hw).2.1)
  have c : ∀ p ∈ Y, ∀ w ∉ S', _ := fun p m w hw => spherical_cF_and_sat_eq I (tF p.1 χ') (ut p m u') (b p m w hw).1
  have H := eulerFactor_mprod Y _ fun p m => eulerFactor_mprod Y _ fun p' m' =>
    PE_rankinSelberg_euler_factors I (tF p.1 χ).f (cF (tF p'.1 χ')).f p.1.2 p'.1.2 (ut p m u) (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (ut p' m' u') _) S'
      (α := sa I.glob (tF p.1 χ)) (β := sa I.glob (cF (tF p'.1 χ')))
      (fun w hw => (sa_spec I.glob _ w (a p m w hw).1).1) (fun w hw => (sa_spec I.glob _ w (c p' m' w hw).1).1)
      (p.2 + p'.2) (add_nonneg (h p m).2.1 (h p' m').2.1)
  convert H using 3 with w s
  rw [pairEulerFactor_map_mul, sN, sN, pairEulerFactor_bind]
  refine congrArg _ (Multiset.map_congr rfl fun p m => congrArg _ (Multiset.map_congr rfl fun p' m' => ?_))
  rw [← pairEulerFactor_eq_rankinSelberg_euler, ← (sa_spec I.glob _ w.1 (a p m w.1 w.2).1).2, ← (sa_spec I.glob _ w.1 (c p' m' w.1 w.2).1).2,
    (c p' m' w.1 w.2).2, (a p m w.1 w.2).2, (b p' m' w.1 w.2).2, pairEulerFactor_map_mul, pairEulerFactor_map_mul]
  congr 1
  have q : SymplecticTransfer.qv (cv w.1) = SymplecticTransfer.qv w.1 := by rw [(UnitaryLift.tUnrE k).2]; exact UnitaryConverseTheorem.qv_conjPlace₂ _
  have q0 := UnitaryConverseTheorem.N.B.q_ne w.1
  rw [q, ← Complex.cpow_neg_one, show -(1 + 2 * s + ((p.2 + p'.2 : ℝ) : ℂ)) = -(p.2 : ℂ) + (-(p'.2 : ℂ) + (-s + (-s + -1))) by
    push_cast; ring]
  simp only [Complex.cpow_add _ _ q0]
  ring
def mu (χ ξ : Hecke k) (b : Bool) : Hecke k := _root_.cond b (χ.mul ξ) χ
omit [IsCMField k] in
theorem unramifiedValue_mul (χ ξ : Hecke k) (w : AutomorphicTensorProduct.Pl k) : un (χ.mul ξ) w = un χ w * un ξ w := by
  rw [un, localCharacter_mul, MonoidHom.mul_apply, Units.val_mul]; rfl
theorem mem_iff (w : AutomorphicTensorProduct.Pl k) (v : V k) : w ∈ v.1 ↔ UnitaryLift.orb w = v :=
  ⟨fun h => Subtype.ext (UnitaryConverseTheorem.UnitaryConverseAssembly.mem_orb (v := v) ⟨w, h⟩).symm, fun h => by subst h; exact Finset.mem_insert_self _ _⟩
theorem asai_product_of_characterDatum (I : In) (h : IsUnitarySphericalShiftedFamily Y S) (cs : ∀ w ∉ S, cv w ∉ S) (L : SortedCharacterDatum Y S n) {χ ξ : Hecke k} (hu : ∀ b, UH (mu χ ξ b))
    (hξ : ∀ w, ξ.Unr w → ξ.Unr (cv w) → (cv w = w → un ξ w = -1) ∧ (cv w ≠ w → un ξ w * un ξ (cv w) = 1)) :
    CyclicBaseChange.AsX (ofIsobaricDatum (dat L (mu χ ξ) hu)) := by
  intro T x Lf hx hL
  have cp := (UnitaryLift.tUnrE k).2
  set S' : Finset (AutomorphicTensorProduct.Pl k) := S ∪ T.biUnion fun v => v.1.1 with hS'
  have og : ∀ w ∉ S, ∀ u ∈ (UnitaryLift.orb w).1, u ∉ S := fun w hw u hu => by
    rcases Finset.mem_insert.1 hu with e | e
    · rwa [e]
    · rw [Finset.mem_singleton.1 e, ← cp]; exact cs w hw
  have nS : ∀ w ∉ S', w ∉ S := fun w hw c => hw (Finset.mem_union_left _ c)
  let pr : {w // w ∉ S'} → {v : RealSubfieldPlacesOutside S // v ∉ T} := fun w => ⟨⟨UnitaryLift.orb w.1, og w.1 (nS _ w.2)⟩, fun c =>
    w.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, c, (mem_iff _ _).2 rfl⟩))⟩
  have ov : ∀ (v : {v : RealSubfieldPlacesOutside S // v ∉ T}) (w : Ov v.1.1), w.1 ∉ S' := fun v w c => by
    rcases Finset.mem_union.1 c with c | c
    · exact v.1.2 _ w.2 c
    · obtain ⟨t, ht, e⟩ := Finset.mem_biUnion.1 c
      have : t = v.1 := Subtype.ext (((mem_iff _ _).1 e).symm.trans ((mem_iff _ _).1 w.2))
      exact v.2 (this ▸ ht)
  have un1 : ∀ w ∉ S', ∀ b, (mu χ ξ b).Unr w := fun w hw b =>
    unr_dat L (mu χ ξ) hu (w := (pr ⟨w, hw⟩).1.pf ⟨w, (mem_iff _ _).2 rfl⟩) ((hx _ (pr ⟨w, hw⟩).2).1 _) b
  have cS : ∀ w ∉ S', cv w ∉ S' := fun w hw => by
    rw [cp]; exact ov (pr ⟨w, hw⟩) (cO ⟨w, (mem_iff _ _).2 rfl⟩)
  have uξ : ∀ w ∉ S', ξ.Unr w := fun w hw u d => by
    have a : lch χ w u = 1 := un1 w hw false u d
    have b : lch (χ.mul ξ) w u = 1 := un1 w hw true u d
    rwa [localCharacter_mul, MonoidHom.mul_apply, a, one_mul] at b
  obtain ⟨M, ⟨q1, q2, q3, c, c0, q4⟩, hM⟩ := hasBoundedEulerProduct_mul
    (eulerFactor_pair I h (hu false) (hu false) S' fun w hw => ⟨nS w hw, nS _ (cS w hw), un1 w hw _, un1 _ (cS w hw) _⟩)
    (eulerFactor_pair I h (hu false) (hu true) S' fun w hw => ⟨nS w hw, nS _ (cS w hw), un1 w hw _, un1 _ (cS w hw) _⟩)
  have key : ∀ s : ℂ, 0 < s.re → Lf s = M s := fun s hs => by
    have g := BaseChangeAndInduction.Ai.hasProd_group pr (fun v => v.1.1.1.subtype (· ∉ S')) (fun w v => by
      rw [Finset.mem_subtype, mem_iff]
      exact ⟨fun e => Subtype.ext (Subtype.ext e), fun e => congrArg (·.1.1) e⟩) (hM s hs)
    rw [hL]
    refine HasProd.tprod_eq ?_
    convert g using 2 with v
    let N : Ov v.1.1 → Multiset ℂ := fun w => (sN Y w.1).map (· * (un χ w.1 * (residueCardAbove v.1.1 : ℂ) ^ (-s)))
    rw [invAsaiLValueAtOne_eq_prod _ N (fun w => un ξ w.1) (fun w => ?_) (fun hv => ?_) (fun hv => ?_), ← Finset.prod_inv_distrib]
    · refine Finset.prod_bij (fun w _ => ⟨w.1, ov v w⟩) (fun w _ => Finset.mem_subtype.2 w.2)
        (fun a _ b _ e => Subtype.ext (congrArg (·.1) e)) (fun b hb => ⟨⟨b.1, Finset.mem_subtype.1 hb⟩, Finset.mem_univ _, rfl⟩)
        fun w _ => ?_
      have e : cv w.1 = (cO w).1 := cp _
      simp only [N, e, UnitaryConverseTheorem.UnitaryConverseAssembly.qv_eq_qE_of_over w, mu, cond_true, cond_false, unramifiedValue_mul, Multiset.map_map, Function.comp_def]
      congr 4
      funext a
      ring
    · have e := funext (y_eq L (mu χ ξ) hu (hx v.1 v.2).2 s w)
      have e2 := congrArg (Multiset.map fun a : ℂ × Bool =>
        (SymplecticTransfer.qv w.1 : ℂ) ^ (-a.1) * (un (mu χ ξ a.2) w.1 * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s))) (L.he (v.1.pf w))
      rw [Multiset.map_map] at e2
      refine (congrArg ms e).trans (e2.trans ?_)
      have e3 : sN Y w.1 = _ := L.sa (v.1.pf w)
      simp only [N, e3, Multiset.map_add, Multiset.map_map, Function.comp_def, mu, cond_true, cond_false, unramifiedValue_mul, UnitaryConverseTheorem.UnitaryConverseAssembly.qv_eq_qE_of_over w]
      congr 2
      funext a
      ring
    · have f : cv (chosenPlaceAbove₂ v.1.1).1 = (chosenPlaceAbove₂ v.1.1).1 := (cp _).trans (UnitaryConverseTheorem.UnitaryConverseAssembly.conj_chosenPlaceAbove_of_not_split hv)
      exact (hξ _ (uξ _ (ov v _)) (uξ _ (cS _ (ov v _)))).1 f
    · have := (hξ _ (uξ _ (ov v (chosenPlaceAbove₂ _))) (uξ _ (cS _ (ov v _)))).2 (by rw [cp]; exact hv _)
      rwa [cp] at this
  refine ⟨q1.congr fun s hs => key s hs, fun s hs => key s hs ▸ q2 s hs, fun a a0 => ?_, fun δ d0 => ?_⟩
  · obtain ⟨C, hC⟩ := q3 a a0
    exact ⟨C, fun s hs => key s (by linarith) ▸ hC s hs⟩
  · refine Eventually.frequently ?_
    filter_upwards [q4, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (mul_pos d0 c0))] with y h1 (h2 : 0 < y) h3
    rw [key y (by simpa using h2)]
    exact le_trans h3 (mul_le_mul_of_nonneg_left h1 d0.le)
end CyclicBaseChange.IrreducibleSupportProducts
