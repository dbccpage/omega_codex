import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.GaloisConjugates
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace InducedTypeExistence
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem pow_fix (C : CycExt k k' d s σ η) (j : ℕ) : (σ ^ j).toRingHom.comp (incl C.le) = incl C.le := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine RingHom.ext fun a => ?_
    have h := RingHom.congr_fun ih a
    show (σ ^ (j + 1)) (incl C.le a) = _
    rw [pow_succ]
    show (σ ^ j) (σ (incl C.le a)) = _
    rw [cyc_fix C a]
    exact h
theorem below_pow (C : CycExt k k' d s σ η) {v : Pl k} {w : Pl k'} (hv : ov C.le v = {w}) (j : ℕ) :
    below (σ ^ j).toRingHom w = w := by
  have e : und C.le (below (σ ^ j).toRingHom w) = und C.le w := by
    show below (incl C.le) (below _ w) = below (incl C.le) w
    rw [← below_comp, pow_fix C j]
  have m : below (σ ^ j).toRingHom w ∈ ov C.le v :=
    mem_placesOver₅.2 (e.trans (mem_placesOver₅.1 (hv ▸ Finset.mem_singleton_self w : w ∈ ov C.le v)))
  rwa [hv, Finset.mem_singleton] at m
theorem ex_e (τ : k' ≃+* k') {w : Pl k'} (h : below τ.toRingHom w = w) :
    ∃ e : (ptV k' w).K ≃+* (ptV k' w).K, IsSplitCompletionIso τ.toRingHom w w e := by
  obtain ⟨e, he⟩ := (CuspFormLocalComponents₂.localComponent_galoisConj (Hecke.one k').cusp τ w).1
  generalize below τ.toRingHom w = w' at e he h
  subst h
  exact ⟨e, he⟩
theorem localComponentClass_cj_eq_ch_comp (χ : Hecke k') (τ : k' ≃+* k') {w : Pl k'} {e} (he : IsSplitCompletionIso τ.toRingHom w w e) :
    localComponentClass (χ.cusp.cj τ) w = ch ((lch χ w).comp (Units.map e.toRingHom.toMonoidHom)) := by
  rw [(CuspFormLocalComponents₂.localComponent_galoisConj χ.cusp τ w).2 w e he, localComponentClass_hecke, pull_character]
theorem cont_e (χ : Hecke k') {τ : k' ≃+* k'} {w : Pl k'} {e} (he : IsSplitCompletionIso τ.toRingHom w w e) :
    Continuous ((lch χ w).comp (Units.map e.toRingHom.toMonoidHom)) :=
  (continuous_heckeChar_localChar χ w).comp (Continuous.units_map _ he.1)
theorem allUnitaryChars_support_orbit (C : CycExt k k' d s σ η) {v : Pl k} {w : Pl k'} (hv : ov C.le v = {w}) (χ : Hecke k') (u : UH χ) (n : ℕ) :
    AllUnitaryChars (isobaricSupport (orb σ n {cf χ.cusp one_pos}) w) := by
  intro c hc
  obtain ⟨π, hπ, hc⟩ := Multiset.mem_bind.1 hc
  obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hπ
  have e : π = cf (χ.cusp.cj (σ ^ j)) one_pos := by simpa [BaseChangeAndInduction.cjI] using hj
  subst e
  obtain ⟨e, he⟩ := ex_e (σ ^ j) (below_pow C hv j)
  have ct := cont_e χ he
  have hc' : c ∈ supp (localComponentClass (χ.cusp.cj (σ ^ j)) w) := hc
  rw [localComponentClass_cj_eq_ch_comp χ _ he, (cuspidal_charClass ct).supp] at hc'
  exact ⟨_, ct, fun a => norm_localCharacter_eq_one u w _, Multiset.mem_singleton.1 hc'⟩
theorem ex_move (C : CycExt k k' d s σ η) (hd : d.Prime) : ∃ a : k', σ a ≠ a := by
  by_contra hall
  push Not at hall
  obtain ⟨ξ, h1, h2⟩ := C.hom
  have m : s ∈ Gal k' := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => by
    have := C.res ⟨x, hx⟩
    rw [hall] at this
    exact this.symm
  have e := (h1 ⟨s, C.mem⟩).2 m
  rw [h2] at e
  have : Fact d.Prime := ⟨hd⟩
  exact one_ne_zero (ofAdd_eq_one.1 e)
theorem ex_chi (C : CycExt k k' d s σ η) (hd : d.Prime) {w : Pl k'} {e} (he : IsSplitCompletionIso σ.toRingHom w w e) :
    ∃ χ : Hecke k', Fin0 χ ∧ (lch χ w).comp (Units.map e.toRingHom.toMonoidHom) ≠ lch χ w := by
  obtain ⟨a, ha⟩ := ex_move C hd
  have a0 : a ≠ 0 := by rintro rfl; exact ha (map_zero σ)
  have inj := (algebraMap k' (w.adicCompletion k')).injective
  let t : (ptV k' w).Kˣ := Units.mk0 (algebraMap k' (w.adicCompletion k') a) (fun h => a0 (inj (h.trans (map_zero _).symm)))
  let y : (ptV k' w).Kˣ := Units.map e.toRingHom.toMonoidHom t * t⁻¹
  have hy : y ≠ 1 := fun h => ha (inj (by
    have h' : Units.map e.toRingHom.toMonoidHom t = t := mul_inv_eq_one.1 h
    have := congrArg Units.val h'
    exact (he.2 a).symm.trans this))
  obtain ⟨θ, cθ, ⟨n, n0, hn⟩, hθ⟩ := InducedTypeExistence.ex_sep hy
  obtain ⟨χ, f0, lχ, -⟩ := SupportCharacterSeparation.exists_heckeChar_loc_eq_of_finiteOrder {w} (Finset.mem_singleton_self w) cθ n0 hn
  refine ⟨χ, f0, fun h => hθ ?_⟩
  have l2 : lch χ w = θ := lχ
  rw [l2] at h
  have := DFunLike.congr_fun h t
  rw [MonoidHom.comp_apply] at this
  simp only [y, map_mul, map_inv, this, mul_inv_cancel]
end InducedTypeExistence
theorem exists_type_of_induced_type (I : In) (F : Fl) : TypeEx := by
  intro k _ _ hk u N hN hu
  obtain ⟨z, z1, z2, z3⟩ := InducedTypeExistence.ex_nu (ptV k u) hN.one_lt
  have zc : Continuous (nu (ptV k u) z) := E.continuous_normQuasicharacter z
  obtain ⟨M, _, _, s, σ, ξ, C, ok, -, hl⟩ := F.a21 k N k {u} (fun v => nu (ptV k v) z) hk hN inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ (by
      intro v hv
      obtain rfl := Finset.mem_singleton.1 hv
      exact ⟨zc, z2, fun _ => ⟨hu, fun h => hu (Finset.mem_singleton.1 h)⟩⟩)
  have hlu : lch ξ u = nu (ptV k u) z := hl u (Finset.mem_singleton_self u)
  obtain ⟨w, hw⟩ := (not_splitIn_iff_placesOver_eq_singleton F.places C hN u).1 fun h => z1 (hlu ▸ (splitIn_iff F.places C hN u).1 h)
  obtain ⟨e, he⟩ := InducedTypeExistence.ex_e σ (below_eq_self_of_placesOver_eq_singleton C hw)
  obtain ⟨χ, f0, hχ⟩ := InducedTypeExistence.ex_chi C hN he
  have uh : UH χ := SupportCharacterSeparation.isUnitaryHeckeCharacter_of_finiteOrder f0
  let b : CF M := cf χ.cusp one_pos
  have ub : Unit {b} := by
    intro π hπ
    obtain rfl := Multiset.mem_singleton.1 hπ
    exact Hecke.unitary_of _ (uh _)
  have ct := InducedTypeExistence.cont_e χ he
  have s1 : isobaricSupport {b} w = {ch (lch χ w)} := by
    have : supp (localComponentClass χ.cusp w) = {ch (lch χ w)} := by rw [InducedTypeExistence.localComponentClass_hecke]; exact (cuspidal_charClass (continuous_heckeChar_localChar χ w)).supp
    simpa [isobaricSupport, b] using this
  have s2 : isobaricSupport (cjI σ {b}) w = {ch ((lch χ w).comp (Units.map e.toRingHom.toMonoidHom))} := by
    have : supp (localComponentClass (χ.cusp.cj σ) w) = {ch ((lch χ w).comp (Units.map e.toRingHom.toMonoidHom))} := by rw [InducedTypeExistence.localComponentClass_cj_eq_ch_comp χ σ he]; exact (cuspidal_charClass ct).supp
    simpa [isobaricSupport, BaseChangeAndInduction.cjI, b] using this
  have n2 : isobaricSupport (cjI σ {b}) w ≠ {ch (lch χ w)} := fun h => hχ (charClass_injective (Multiset.singleton_inj.1 (s2.symm.trans h)))
  have n1 : cjI σ {b} ≠ {b} := fun h => n2 (by rw [h, s1])
  obtain ⟨A, uA, wA, -⟩ := I.ai k M N s σ ξ C hN hk ok.1 {b} ub
  obtain ⟨π₀, rfl⟩ := Multiset.card_eq_one.1 (((I.desc k M N s σ ξ C hN hk ok.1).2.1 b A ub uA wA).1 n1)
  obtain ⟨a, ha, ta⟩ := (I.locN k M N s σ ξ C hN u w hw).2 {b} {π₀} ub uA wA |>.2.2.2 _ s1 n2
  obtain ⟨wb, -⟩ := ((I.p1 k M N s σ ξ C hN {π₀} {π₀} {b} {b} uA uA ub ub).2.1).1 wA
  have rk := ((I.wops k M C.le {π₀} {π₀} {b} {b}).1 wA).2.1
  rw [relfinrank_cyc C hN] at rk
  have rb : rank ({b} : Isob M) = 1 := by
    simp only [rank, Multiset.map_singleton, Multiset.sum_singleton]; rfl
  rw [rb, one_mul] at rk
  have rk' : π₀.rk = N := by simpa [rank] using rk
  have hsa : supp (localComponentClass π₀.f u) = {a} := by simpa [isobaricSupport] using ha
  obtain ⟨-, -, G, d, gp, -⟩ := I.glob k _ π₀.f u π₀.2
  have p : 0 < dm (localComponentClass π₀.f u) := d.symm ▸ π₀.2
  have ca : Cu a := allCuspidal_support p a (by simp [hsa])
  have da : dm a = N := by
    have := rk_supp p
    rw [hsa] at this
    simpa [rk, d, rk'] using this
  have ea : localComponentClass π₀.f u = a := (segment_first_statement_holds (ptV k u) _ a G ca.pos (ca.gp G)).2.2.2 _ p gp (by rw [hsa, ca.supp])
  refine ⟨a, ⟨ca, da, M, _, _, s, σ, ξ, C, w, π₀, _, ok, hw, ?_, uA _ (by simp), ea, TwistActionPoleCount.unit_orb σ N ub, wb,
    InducedTypeExistence.allUnitaryChars_support_orbit C hw χ uh N⟩, _, zc, z1, hlu ▸ ta⟩
  intro x hx
  have e0 := RankinSelbergTheory.val_of_norm x 0 (by simpa using hx)
  show lch ξ u x = 1
  rw [hlu]
  exact z3 x (neg_eq_zero.2 e0)
end AutomorphicTensorProduct
