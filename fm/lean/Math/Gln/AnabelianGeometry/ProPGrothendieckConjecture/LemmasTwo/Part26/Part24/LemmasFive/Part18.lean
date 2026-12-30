import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFive.Part23
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open AbsoluteGrothendieck.L0 (Qb)
theorem v4_of (_km : Z.TowerLayersStatement) (_ly : LayerLevelsStatement) (_tl : LayersOverTameLayer) (tg : InertiaProPTameLayersGood) (om : ClassesAndPairing) (ml : FormsModP) (_st : B.ST) (lg : StableComplementExists) (iz : IZ) (rl : RestrictionOfForms) : V4 := by
  intro p _ X ζ V hζ iV K N₁ U h Λ₀ T kk la0 up op
  have cW : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.toOpenSubgroup.isClosed.isCompact
  have := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
  have fW : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have nV : V.toSubgroup.Normal := inferInstance
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨a, b, sf⟩ := X.sq.2 V.toOpenSubgroup p Fact.out
  obtain ⟨uq, omV'⟩ := om p V.toSubgroup _ a b X.odd sf
  have omV : ∀ E ∈ HomClassModule (P := V.toSubgroup) p, ∀ E' ∈ HomClassModule p, CupProductVanishes E E' ↔ generatorSystemBilinForm a b E E' = 0 := omV'
  obtain ⟨⟨k, _, ρ, rc⟩, -⟩ := CurvesPositiveChar.rc_holds p
  have ML' := ml p X ζ V hζ iV k ρ rc V.toSubgroup le_rfl
  have onD : ∀ y, ∃ d ∈ X.DecompositionSet₂ X.v, y * d⁻¹ ∈ V := ((tg p X).2 V iV).2
  have IZ' := iz p X ζ V hζ iV
  have RL' := rl p X ζ V hζ iV K N₁ U h Λ₀ la0
  obtain ⟨R, hR⟩ : ∃ R, R = Λ₀.map (LinearMap.funLeft ℤ_[p] ℤ_[p] (Subgroup.inclusion h)) := ⟨_, rfl⟩
  rw [← hR] at RL'
  obtain ⟨N0, md0⟩ := kk.2.2.2
  let Z₀ : Submodule ℤ_[p] (V.toSubgroup → ℤ_[p]) :=
    { carrier := {E | E ∈ T ∧ ∀ d, d.1 ∈ X.TowerInertiaSet X.v → E d = 0}
      add_mem' := fun {x y} hx hy => ⟨T.add_mem hx.1 hy.1, fun d hd => by rw [Pi.add_apply, hx.2 d hd, hy.2 d hd, add_zero]⟩
      zero_mem' := ⟨T.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun c x hx => ⟨T.smul_mem c hx.1, fun d hd => by rw [Pi.smul_apply, hx.2 d hd, smul_zero]⟩ }
  obtain ⟨rk, opE⟩ := op Z₀ fun E => Iff.rfl
  have hT := up.1
  have sat : ∀ E, (p : ℤ_[p]) • E ∈ T → E ∈ T := fun E => (up.2 E).1
  have := (v4_fin uq T hT).1
  have cκ : ∀ g : X.P, Continuous (MulAut.conjNormal g : MulAut V.toSubgroup).toMonoidHom := fun g =>
    Continuous.subtype_mk (show Continuous fun y : V.toSubgroup => g * y * g⁻¹ by fun_prop) _
  have cT : ∀ g : X.P, ∀ E ∈ T, E ∘ MulAut.conjNormal g ∈ T := fun g E hE => (opE E hE).1 g _ fun d d' e => congrArg E (Subtype.ext e.symm)
  have lift : ∀ g : X.P, ∃ g' ∈ X.DecompositionSet₂ X.v, g' ∈ B.ProPQuotientKernel p (⊤ : Subgroup X.P) ∧ g * g'⁻¹ ∈ V.toSubgroup := fun g => by
    obtain ⟨d, dD, hd⟩ := onD g
    obtain ⟨d', d'D, kn, hd'⟩ := v4_lift X.towerDecompositionSubgroup (isClosed_decompositionSubgroup₄ X) V iV (d := d) dD
    refine ⟨d', d'D, kn, ?_⟩
    have h2 : d * d'⁻¹ ∈ V.toSubgroup := by
      have := V.toSubgroup.inv_mem (nV.mem_comm hd')
      simpa using this
    have := V.toSubgroup.mul_mem hd h2
    simpa [mul_assoc] using this
  have cZ : ∀ g : X.P, ∀ E ∈ Z₀, E ∘ MulAut.conjNormal g ∈ Z₀ := fun g E hE => ⟨cT g E hE.1, fun d hd => by
    obtain ⟨g', g'D, -, hg⟩ := lift g
    show E (MulAut.conjNormal g d) = 0
    rw [homClass_conjNormal_eq_of_mul_inv_mem (hT hE.1) hg d]
    exact hE.2 _ (conj_mem_inertia_of_mem_decomposition₂ X g'D hd)⟩
  have inv : ∀ g : X.P, ∀ E ∈ T, ∀ E' ∈ T, generatorSystemBilinForm a b (E ∘ MulAut.conjNormal g) (E' ∘ MulAut.conjNormal g) = generatorSystemBilinForm a b E E' := by
    obtain ⟨a0, b0, s0⟩ := X.sq.2 ⊤ p Fact.out
    have sP := isProPSurfaceGroup_val_of_eq_top rfl s0
    obtain ⟨uP, omP⟩ := om p X.P _ _ _ X.odd sP
    obtain ⟨i0, -⟩ : ∃ i0 : Fin ((⊤ : OpenSubgroup X.P).toSubgroup.index * (X.g - 1) + 1), True := ⟨⟨0, Nat.succ_pos _⟩, trivial⟩
    obtain ⟨x, ⟨hx, xa, xb⟩, -⟩ := uP (Pi.single i0 1) 0
    obtain ⟨y, ⟨hy, ya, yb⟩, -⟩ := uP 0 (Pi.single i0 1)
    have ne : ¬ CupProductVanishes x y := fun q => by
      have s := (omP x hx y hy).1 q
      rw [Finset.sum_eq_single i0 (fun j _ hj => by
        have e1 : x (a0 j).1 = 0 := (congrFun xa j).trans (Pi.single_eq_of_ne hj _)
        have e2 : x (b0 j).1 = 0 := congrFun xb j
        rw [e1, e2, zero_mul, zero_mul, sub_zero]) (fun hh => absurd (Finset.mem_univ _) hh)] at s
      have e1 : x (a0 i0).1 = 1 := (congrFun xa i0).trans (Pi.single_eq_same _ _)
      have e2 : x (b0 i0).1 = 0 := congrFun xb i0
      have e3 : y (b0 i0).1 = 1 := (congrFun yb i0).trans (Pi.single_eq_same _ _)
      rw [e1, e2, e3, zero_mul, sub_zero, mul_one] at s
      exact one_ne_zero s
    intro g E hE E' hE'
    exact v4_inv omV (MulAut.conjNormal g : MulAut V.toSubgroup).toMonoidHom (cκ g) (x₀ := fun d => x d) (y₀ := fun d => y d) (v4_hc V.toSubgroup.subtype continuous_subtype_val hx)
      (v4_hc V.toSubgroup.subtype continuous_subtype_val hy) (funext fun d => Hm_inner_invariant hx g d) (funext fun d => Hm_inner_invariant hy g d) (fun q => ne (nf_tr V.toSubgroup V.isOpen iV hx hy q)) (hT hE) (hT hE')
  obtain ⟨L, LT, dec, dis, cL, isoL⟩ := v4_L lg V.toSubgroup iV X.odd uq T Z₀ hT sat (fun E hE => hE.1)
    (fun E hE hh => ⟨hE, fun d hd => (mul_eq_zero.1 (hh.2 d hd)).resolve_left p0⟩) cT cZ inv (fun E hE hh => ((up.2 E).2 hE).2.2 _ a b sf hh)
    (fun E hE E' hE' => (omV _ (hT hE.1) _ (hT hE'.1)).1 ((IZ' E (hT hE.1) hE.2).2 N0 md0 E' (hT hE'.1) hE'.2)) rk
  have rU : ∀ r ∈ R, ∀ g ∈ U.toSubgroup, ∀ d, r (MulAut.conjNormal g d) = r d := fun r hr g hg d => by
    rw [hR] at hr
    obtain ⟨E0, hE0, rfl⟩ := Submodule.mem_map.1 hr
    show E0 (Subgroup.inclusion h (MulAut.conjNormal g d)) = E0 (Subgroup.inclusion h d)
    rw [← Hm_inner_invariant (la0.1.1 hE0) ⟨g, hg⟩ (Subgroup.inclusion h d)]
    exact congrArg E0 (Subtype.ext rfl)
  have satL : ∀ x, (p : ℤ_[p]) • x ∈ L → x ∈ L := fun x hx => by
    obtain ⟨z, hz, l, hl, e⟩ := dec x (sat x (LT hx))
    have e2 : (p : ℤ_[p]) • z = (p : ℤ_[p]) • x - (p : ℤ_[p]) • l := by rw [e, smul_add, add_sub_cancel_right]
    have z0 := dis _ (Z₀.smul_mem _ hz) (e2 ▸ L.sub_mem hx (L.smul_mem _ hl))
    have : z = 0 := funext fun d => (mul_eq_zero.1 (congrFun z0 d)).resolve_left p0
    rw [e, this, zero_add]
    exact hl
  have C0 : ∀ x ∈ L, ∀ ξ, IsFormOfClassModP X ζ V.toSubgroup x ξ → X.v ξ < 1 → ∀ d, (p : ℤ_[p]) ∣ x d := fun x hx ξ hξ sm => by
    obtain ⟨z, hz, dz⟩ := (opE x (LT hx)).2.2 ξ hξ sm
    choose t ht using dz
    have et : (p : ℤ_[p]) • t = x - z := funext fun d => (ht d).symm
    obtain ⟨z', hz', l', hl', e⟩ := dec t (sat t (et ▸ T.sub_mem (LT hx) hz.1))
    have e2 : z + (p : ℤ_[p]) • z' = x - (p : ℤ_[p]) • l' := by
      rw [e, smul_add] at et
      rw [eq_sub_iff_add_eq, add_assoc, et, add_sub_cancel]
    have zero := dis _ (Z₀.add_mem hz (Z₀.smul_mem _ hz')) (e2 ▸ L.sub_mem hx (L.smul_mem _ hl'))
    intro d
    exact ⟨l' d, sub_eq_zero.1 (congrFun (e2.symm.trans zero) d)⟩
  have C2 : ∀ x ∈ L, (∀ g ∈ U.toSubgroup, ∃ g', g * g'⁻¹ ∈ V.toSubgroup ∧ ∃ ξ, IsFormOfClassModP X ζ V.toSubgroup (x ∘ MulAut.conjNormal g' - x) ξ ∧ X.v ξ < 1) → ∀ d, (p : ℤ_[p]) ∣ x d := fun x hx hh =>
    ((up.2 x).2 (LT hx)).2.1 fun g hg d d' e => by
      obtain ⟨g', hg', ξ, hξ, sm⟩ := hh g hg
      have := C0 _ (L.sub_mem (cL g' x hx) hx) ξ hξ sm d
      rw [show d' = MulAut.conjNormal g d from Subtype.ext e, homClass_conjNormal_eq_of_mul_inv_mem (hT (LT hx)) hg' d]
      exact this
  have gU : ∀ g ∈ U.toSubgroup, ∀ g', g * g'⁻¹ ∈ V.toSubgroup → g' ∈ U.toSubgroup := fun g hg g' hh => by
    have := U.toSubgroup.mul_mem (U.toSubgroup.inv_mem (h hh)) hg
    simpa using this
  have pl : ∀ l ∈ L, ∀ r ∈ R, generatorSystemBilinForm a b l r = 0 := fun l hl r hr => (omV _ (hT (LT hl)) _ (RL'.1.1 hr)).1
    (((up.2 l).2 (LT hl)).1 r (RL'.1.1 hr) fun g hg d d' ed => (rU r hr g hg d).symm.trans (congrArg r (Subtype.ext ed.symm)))
  refine ⟨R ⊔ L, ⟨⟨sup_le RL'.1.1 (LT.trans hT), fun E => ⟨fun hpE => ?_, fun hE E' hE' => ?_⟩⟩, fun E hE => ?_⟩, fun E hE => Submodule.mem_sup_left (hR ▸ Submodule.mem_map.2 ⟨E, hE, rfl⟩), fun E hE => ?_⟩
  · obtain ⟨r, hr, l, hl, e⟩ := Submodule.mem_sup.1 hpE
    have dl : ∀ d, (p : ℤ_[p]) ∣ l d := ((up.2 l).2 (LT hl)).2.1 fun g hg d d' ed => by
      have e1 := congrFun e d'
      have e2 := congrFun e d
      have e3 := rU r hr g hg d
      rw [show MulAut.conjNormal g d = d' from Subtype.ext ed.symm] at e3
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
      exact ⟨E d' - E d, by linear_combination e1 - e2 - e3⟩
    choose l1 hl1 using dl
    have el : (p : ℤ_[p]) • l1 = l := funext fun d => (hl1 d).symm
    have l1L := satL l1 (el ▸ hl)
    have rr : (p : ℤ_[p]) • (E - l1) = r := by rw [smul_sub, el, ← e, add_sub_cancel_right]
    have r1 := (RL'.1.2 (E - l1)).1 (rr ▸ hr)
    rw [← sub_add_cancel E l1]
    exact add_mem (Submodule.mem_sup_left r1) (Submodule.mem_sup_right l1L)
  · obtain ⟨r, hr, l, hl, rfl⟩ := Submodule.mem_sup.1 hE
    obtain ⟨r', hr', l', hl', rfl⟩ := Submodule.mem_sup.1 hE'
    refine (omV _ (add_mem (RL'.1.1 hr) (hT (LT hl))) _ (add_mem (RL'.1.1 hr') (hT (LT hl')))).2 ?_
    have i1 : generatorSystemBilinForm a b r r' = 0 := (omV _ (RL'.1.1 hr) _ (RL'.1.1 hr')).1 ((RL'.1.2 r).2 hr r' hr')
    simp only [map_add, LinearMap.add_apply]
    rw [i1, pl l hl r' hr', generatorSystemBilinForm_swap a b r l', pl l' hl' r hr, isoL l hl l' hl']
    simp
  · obtain ⟨r, hr, l, hl, rfl⟩ := Submodule.mem_sup.1 hE
    have hmE : r + l ∈ HomClassModule p := add_mem (RL'.1.1 hr) (hT (LT hl))
    refine ⟨fun g E' hE' => ?_, fun θ c ti d d' ed => ?_, fun alt => ?_⟩
    · have : E' = r ∘ MulAut.conjNormal g + l ∘ MulAut.conjNormal g := funext fun d => hE' d (MulAut.conjNormal g d) rfl
      rw [this]
      exact add_mem (Submodule.mem_sup_left ((RL'.2 r hr).1 g _ fun d d' ed => congrArg r (Subtype.ext ed.symm))) (Submodule.mem_sup_right (cL g l hl))
    · rw [Pi.add_apply, Pi.add_apply, (RL'.2 r hr).2.1 θ c ti d d' ed,
        tame_inertia_trivial_on_ordinary_part X ζ V.toSubgroup V.isOpen T Z₀ hT sat (fun E => Iff.rfl) (fun E hE => ⟨(ML' E hE).1, fun ξ hξ => ⟨((ML' E hE).2 ξ hξ).2.2.2.1, ((ML' E hE).2 ξ hξ).2.2.2.2.2.1⟩⟩)
          (fun E hE => (opE E hE).2) (fun E hE un => (IZ' E hE un).1) ti (LT hl) d d' ed]
    · rcases alt with alt | ⟨ξ, hξ, sm⟩
      · have dl : ∀ d, (p : ℤ_[p]) ∣ l d := C2 l hl fun g hg => by
          obtain ⟨g', g'D, kn, hg'⟩ := lift g
          have hx : l ∘ MulAut.conjNormal g' - l ∈ L := L.sub_mem (cL g' l hl) hl
          obtain ⟨ξ, hξ⟩ := (ML' _ (hT (LT hx))).1
          refine ⟨g', hg', ξ, hξ, ((ML' _ (hT (LT hx))).2 ξ hξ).2.2.1 fun d hd => ?_⟩
          have hw1 : ((MulAut.conjNormal g' d * d⁻¹ : V.toSubgroup) : X.P) ∈ X.TowerInertiaSet X.v := X.towerInertiaSubgroup.mul_mem (conj_mem_inertia_of_mem_decomposition₂ X g'D hd) (X.towerInertiaSubgroup.inv_mem hd)
          have hw2 : ((MulAut.conjNormal g' d * d⁻¹ : V.toSubgroup) : X.P) ∈ K := by
            have k1 : g' ∈ K := kk.2.2.1 kn
            have := K.mul_mem k1 (kk.1.conj_mem _ (K.inv_mem k1) d.1)
            simpa [mul_assoc] using this
          have := alt _ hw1 hw2
          rw [Pi.add_apply, (mem_homClassModule_iff.1 (RL'.1.1 hr)).2, v4_neg (RL'.1.1 hr), rU r hr g' (gU g hg g' hg') d, add_neg_cancel, zero_add, (mem_homClassModule_iff.1 (hT (LT hl))).2, v4_neg (hT (LT hl)), ← sub_eq_add_neg] at this
          exact this
        exact fun d => dvd_add ((RL'.2 r hr).2.2 (Or.inl fun d h1 h2 => by
          have := dvd_sub (alt d h1 h2) (dl d)
          rwa [Pi.add_apply, add_sub_cancel_right] at this) d) (dl d)
      · have dl : ∀ d, (p : ℤ_[p]) ∣ l d := C2 l hl fun g hg => by
          obtain ⟨g', g'D, -, hg'⟩ := lift g
          have hx : l ∘ MulAut.conjNormal g' - l ∈ L := L.sub_mem (cL g' l hl) hl
          obtain ⟨ξ'', hξ''⟩ := (ML' _ (hT (LT hx))).1
          have e1 : (r + l) ∘ MulAut.conjNormal g' - (r + l) = l ∘ MulAut.conjNormal g' - l := funext fun d => by
            simp only [Pi.sub_apply, Function.comp_apply, Pi.add_apply, rU r hr g' (gU g hg g' hg') d]
            ring
          have hm1 : (r + l) ∘ MulAut.conjNormal g' ∈ HomClassModule p := v4_hc (MulAut.conjNormal g' : MulAut V.toSubgroup).toMonoidHom (cκ g') hmE
          have f1 : IsFormOfClassModP X ζ V.toSubgroup ((r + l) ∘ MulAut.conjNormal g') (X.T.af g'⁻¹ ξ) := ((ML' _ hmE).2 ξ hξ).2.2.2.2.1 g'⁻¹ _ (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _)
            fun d d' ed => congrArg (r + l) (Subtype.ext (by rw [ed, inv_inv, MulAut.conjNormal_apply]))
          have s1 := ((ML' _ hm1).2 _ f1).2.2.2.1 (r + l) ξ ξ'' hξ (e1 ▸ hξ'')
          have v1 : X.v (X.T.af g'⁻¹ ξ) < 1 := by rw [X.towerDecompositionSubgroup.inv_mem g'D ξ]; exact sm
          have := towerValuation_sub_le_max X (X.T.af g'⁻¹ ξ - ξ) (X.T.af g'⁻¹ ξ - ξ - ξ'')
          rw [sub_sub_cancel] at this
          exact ⟨g', hg', ξ'', hξ'', this.trans_lt (max_lt ((towerValuation_sub_le_max X _ _).trans_lt (max_lt v1 sm)) s1)⟩
        obtain ⟨ξl, hξl⟩ := (ML' _ (hT (LT hl))).1
        have sl := ((ML' _ (hT (LT hl))).2 ξl hξl).2.2.1 fun d _ => dl d
        obtain ⟨ξr, hξr⟩ := (ML' _ (RL'.1.1 hr)).1
        have s2 := ((ML' _ hmE).2 ξ hξ).2.2.2.1 l ξl ξr hξl (by rw [add_sub_cancel_right]; exact hξr)
        have sr : X.v ξr < 1 := by
          have := towerValuation_sub_le_max X (ξ - ξl) (ξ - ξl - ξr)
          rw [sub_sub_cancel] at this
          exact this.trans_lt (max_lt ((towerValuation_sub_le_max X _ _).trans_lt (max_lt sm sl)) s2)
        exact fun d => dvd_add ((RL'.2 r hr).2.2 (Or.inr ⟨ξr, hξr, sr⟩) d) (dl d)
  · obtain ⟨z, hz, l, hl, e⟩ := dec E hE
    exact ⟨l, Submodule.mem_sup_right hl, fun d hd => by rw [e, Pi.add_apply, hz.2 d hd, zero_add]⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
