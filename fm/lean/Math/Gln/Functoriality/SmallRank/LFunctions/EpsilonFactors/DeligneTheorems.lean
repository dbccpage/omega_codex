import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneGlobalArgument
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
set_option autoImplicit false
open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Finset Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ClassFieldsTheory.D
lemma same_D (hc : CFT) {y z : Pt} (e : y.P = z.P) (e' : y.D = z.D) : ∃ c : ℂ, c ≠ 0 ∧
    ∀ (χ : y.Kˣ →* ℂˣ) (η : z.Kˣ →* ℂˣ), Continuous χ → Continuous η →
    (∀ (w : y.W) (w' : z.W), (w : G) = w' → χ (weilReciprocityMap y w) = η (weilReciprocityMap z w')) →
    ∀ s, ep z (η * E.om z s) = c * ep y (χ * E.om y s) := by
  let u := ptP (y.k ⊔ z.k) (fd_sup y.fd z.fd) y.P y.max
  have l1 : y.IsLocalExtension u := ⟨le_sup_left, rfl⟩
  have l2 : z.IsLocalExtension u := ⟨le_sup_right, e.symm⟩
  have d : u.D = y.D := le_antisymm (loc_mono le_sup_left) fun g hg => ⟨hg.1, mem_Gal_sup.2 ⟨hg.2, (e'.le hg).2⟩⟩
  obtain ⟨F, -, a1, a2, a3⟩ := deg1 hc l1 d
  obtain ⟨F', -, b1, b2, b3⟩ := deg1 hc l2 (d.trans e')
  obtain ⟨c, c0, h⟩ := a1.ep
  obtain ⟨c', c0', h'⟩ := b1.ep
  refine ⟨c / c', div_ne_zero c0 c0', fun χ η x1 x2 H s => ?_⟩
  let ξ : u.Kˣ →* ℂˣ := χ.comp (un F.symm.toRingHom)
  have k1 : ∀ a, ξ (un F.toRingHom a) = χ a := fun a => congrArg χ (Units.ext (F.symm_apply_apply _))
  have k2 : ∀ a, ξ (un F'.toRingHom a) = η a := fun a => by
    obtain ⟨w, rfl⟩ := rec_surj hc z a
    have hw := b2.ge w.2
    rw [← b3 w ⟨w, hw⟩ rfl, a3 ⟨w, a2.le hw⟩ _ rfl, k1, H _ w rfl]
  have := (h' _ (ξ * E.om u s) (x2.mul (E.continuous_normQuasicharacter s)) fun a => by
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, k2, b1.om]).symm.trans
    (h _ _ (x1.mul (E.continuous_normQuasicharacter s)) fun a => by rw [MonoidHom.mul_apply, MonoidHom.mul_apply, k1, a1.om])
  field_simp
  linear_combination this
end ClassFieldsTheory.D
namespace ClassFieldsTheory
open D
theorem delFin (hc : CFT) (hCh : Cheb) (hF : T.HeckeFunctionalEquation₃) (hL : T.LogEulerTermsSummable) (hS : T.Stab) (hN : T.TateNe) (hA : T.WeakApproximation₃)
    (hO : T.OpenSub) : T.DelFin := by
  intro x N₀ fd
  obtain ⟨N, _, _, n1, n2, tc⟩ := glob x N₀ fd
  obtain ⟨k, _, ek⟩ := fld_of_sub (x.D ⊔ Gal N) (N := N) inferInstance le_sup_right
  have := nf k
  have := tc k ek
  obtain ⟨Λ, Λ0, H⟩ := D.dg (k := k) hc (chevalley' hCh) hO hF hL hS hN (globVer hc hA hO) N (ptP k inferInstance x.P x.max).v
  have K : ∀ y : Pt, ∃ lam : ℂ, lam ≠ 0 ∧ (x.IsLocalExtension y → x.D ⊓ Gal N₀ ≤ y.D → ∀ χ : y.Kˣ →* ℂˣ,
      (∀ w : y.W, (w : G) ∈ Gal N₀ → χ (weilReciprocityMap y w) = 1) → ∃ d : Dat k N,
      (∀ g ∈ x.W, induceCharacter x.W y.W (chQ y χ) g = induceCharacter (Gal k) (Gal d.L) (th d.χ) g) ∧ ∀ s,
      lam * ep y (χ * E.om y s) = Λ d.L d.le * ∏ w ∈ placesOver₅ d.le (ptP k inferInstance x.P x.max).v,
        ep (ptV d.L w) (lc _ d.χ * E.om _ s)) := fun y => by
    by_cases h : x.IsLocalExtension y ∧ x.D ⊓ Gal N₀ ≤ y.D
    swap
    · exact ⟨1, one_ne_zero, fun a b => (h ⟨a, b⟩).elim⟩
    obtain ⟨l, h⟩ := h
    obtain ⟨L, fL, eL⟩ := fld_of_sub (y.D ⊔ Gal N) (N := N) inferInstance le_sup_right
    have := nf L
    have d2 : Dec y.P ⊓ Gal N ≤ y.D := fun g hg => h ⟨⟨l.2 ▸ hg.1, n2 hg.2⟩, n1 hg.2⟩
    have hk : k ≤ L := le_of_Gal (by rw [ek, eL]; exact sup_le_sup_right ((ab_D l).le.trans inf_le_left) _)
    have nL : Gal N ≤ Gal L := eL ▸ le_sup_right
    let y' := ptP L inferInstance x.P x.max
    obtain ⟨c, c0, h1⟩ := same_D hc (y := y) (z := y') l.2.symm (by have := D_sup eL d2; rw [← l.2] at this; exact this.symm)
    have e0 : IsLocalFieldIsometry y' (ptV L y'.v) (RingEquiv.refl _) :=
      ⟨fun _ => rfl, (weil.phi _).2.2.2.trans (weil.phi y').2.2.2.symm, fun _ => rfl⟩
    obtain ⟨c', c0', h2⟩ := e0.ep
    refine ⟨Λ L hk * c' * c, mul_ne_zero (mul_ne_zero (Λ0 _ _) c0') c0, fun _ _ χ hχ => ?_⟩
    have lW : y.W ≤ Gal L := fun g hg => eL.ge (le_sup_left (b := Gal N) ((weil.le y).2 hg))
    obtain ⟨η, e1, e2⟩ := ext_char lW (dense_sup eL) (χ.comp (weilReciprocityMap y)) fun w hw => hχ w (n1 hw)
    have fη : HasFiniteLevel₄ η := ⟨N, inferInstance, e1⟩
    refine ⟨⟨L, hk, nL, fL, η, e1⟩, fun g hg => ind_glob l ek eL d2 (fun w _ => e2 w) hg, fun s => ?_⟩
    refine Eq.trans ?_ (congrArg _ ((prod_congr (over_one hk ek nL) fun _ _ => rfl).trans (prod_singleton _ _))).symm
    refine Eq.trans ?_ (congrArg _ (h2 (lc y' η * E.om y' s) (lc (ptV L y'.v) η * E.om _ s)
      ((lc_cont hc y' fη).mul (E.continuous_normQuasicharacter s)) fun a => congrArg (lc y' η a * ·) (e0.om s a))).symm
    rw [h1 χ (lc y' η) (cont_of_lev hc hχ) (lc_cont hc y' fη) (fun w w' e => by
      rw [lc_rec hc y' fη]; exact (e2 w).symm.trans (congrArg η (Subtype.ext e)))]
    simp only [mul_assoc]
  choose lam l0 K using K
  refine ⟨lam, l0, fun I _ m y χ h e s => ?_⟩
  choose d d1 d2 using fun i => K (y i) (h i).1 (h i).2.1 (χ i) (h i).2.2
  rw [← H I m d (fun g hg => ?_) s]
  · exact prod_congr rfl fun i _ => congrArg (· ^ m i) (d2 i s)
  obtain ⟨w, hw, b⟩ := dense_sup ek g hg
  have := congrFun e w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, fun i => d1 i w hw] at this
  refine (sum_congr rfl fun i _ => congrArg _ ?_).trans this
  obtain ⟨T, _, r, R⟩ := exists_reps (Gal k) (Gal (d i).L) inferInstance
  rw [ind_th _ R hg, ind_th _ R (ek.ge (le_sup_left (b := Gal N) ((weil.le x).2 hw)))]
  refine sum_congr rfl fun t _ => ?_
  have n : (r t)⁻¹ * (w⁻¹ * g) * r t ∈ Gal N := Subgroup.Normal.conj_mem' inferInstance _ b _
  rw [show (r t)⁻¹ * g * r t = (r t)⁻¹ * w * r t * ((r t)⁻¹ * (w⁻¹ * g) * r t) by group]
  generalize (r t)⁻¹ * w * r t = z
  generalize (r t)⁻¹ * (w⁻¹ * g) * r t = u at n
  by_cases hz : z ∈ Gal (d i).L
  · rw [th_mem _ hz, th_mem _ (mul_mem hz ((d i).n n)),
      show (⟨z * u, _⟩ : Gal (d i).L) = ⟨z, hz⟩ * ⟨u, (d i).n n⟩ from rfl, map_mul, (d i).triv ⟨u, _⟩ n, mul_one]
  · rw [th_not _ hz, th_not _ fun a => hz ((Subgroup.mul_mem_cancel_right _ ((d i).n n)).1 a)]
theorem locVer' (hc : CFT) (hA : T.WeakApproximation₃) (hO : T.OpenSub) : T.LocalTransferRelation := locVer hc (globVer hc hA hO)
end ClassFieldsTheory
end
end
section
namespace ClassFieldsTheory
theorem deligne41 : WeilDeligneTheory.DeligneEpsilonExistsUnique₂ :=
  deligneEpsilonExistence_of_finite_level classFieldTheory_of_reciprocity (delFin classFieldTheory_of_reciprocity chebotarev_holds₂ heckeFunctionalEquation_holds₃ sumL stab tateNe wa openSub) (locVer' classFieldTheory_of_reciprocity wa openSub) brauer0
theorem deligne511 : WeilDeligneTheory.Del511 := del511 classFieldTheory_of_reciprocity deligne41 heckeFunctionalEquation_holds₃ sumL brauer0
end ClassFieldsTheory
end
