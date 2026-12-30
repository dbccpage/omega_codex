import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.MackeyEulerFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Composition
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
namespace x2
variable {F K L M : Fld} [NumberField F] [NumberField K] [NumberField L] [NumberField M]

theorem conjRestrict_sum {ι : Type} (H : Subgroup G) (s : G) (T : Finset ι) (f : ι → G → ℂ) :
    restrictConjCharacter H s (∑ i ∈ T, f i) = ∑ i ∈ T, restrictConjCharacter H s (f i) := funext fun g => by
  by_cases hg : g ∈ H
  · simp only [restrictConjCharacter_of_mem hg, Finset.sum_apply]
  · simp only [restrictConjCharacter_of_not_mem hg, Finset.sum_apply, Finset.sum_const_zero]
theorem conjRestrict_conjRestrict {H H' : Subgroup G} {s s' : G} (h : ∀ g ∈ H, s⁻¹ * g * s ∈ H') (f : G → ℂ) :
    restrictConjCharacter H s (restrictConjCharacter H' s' f) = restrictConjCharacter H (s * s') f := funext fun g => by
  by_cases hg : g ∈ H
  · rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem (h g hg)]
    congr 1
  · rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem hg]

theorem d_of_split {h : F ≤ L} {v : AutomorphicTensorProduct.Pl F} (hs : SplitIn h v) (x y : Pt) (hx : x.k = F) (hy : y.k = L) (e : x.P = y.P)
    (ho : x.P.under (𝓞 F) = v.asIdeal) : x.D = y.D := by
  obtain ⟨k, fd, u, P, m, ov⟩ := x
  obtain ⟨k', fd', u', P', m', ov'⟩ := y
  simp only at hx hy e
  subst hx hy e
  have := (BaseChangeAndInduction.Q.splitIn_iff h v).1 hs P m ho
  exact le_antisymm (fun g hg => ⟨hg.1, this hg⟩) fun g hg => ⟨hg.1, Gal_anti h hg.2⟩
end x2
end TotallyRealFunctoriality
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
namespace x2
variable {F K L M : Fld} [NumberField F] [NumberField K] [NumberField L] [NumberField M]
variable (h : F ≤ K) (hL : F ≤ L) (hK : K ≤ M) (hM : L ≤ M)

theorem res_core (eT : LocalLanglandsCorrespondence.ExT) {A : Isob F} {A' : Isob K} {A₁ : Isob L} {A₁' : Isob M} (P : Ideal Zb) (hP : P.IsMaximal)
    (e₁ : IsExactAtSplitPlaces hL A A₁) (e₂ : IsExactAtSplitPlaces hK A' A₁') (sv : SplitIn hL (PolarisedDeformation.pt F P hP).v) (sw : SplitIn hK (PolarisedDeformation.pt K P hP).v)
    (R : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt M P hP) A₁' = restrictConjCharacter (PolarisedDeformation.pt M P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt L P hP) A₁)) :
    LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) A' = restrictConjCharacter (PolarisedDeformation.pt K P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F P hP) A) := by
  have d1 := d_of_split sv (PolarisedDeformation.pt F P hP) (PolarisedDeformation.pt L P hP) rfl rfl rfl rfl
  have d2 := d_of_split sw (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt M P hP) rfl rfl rfl rfl
  have w1 : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt L P hP) A₁ = LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt F P hP) A := eT (PolarisedDeformation.pt F P hP) (PolarisedDeformation.pt L P hP) ⟨hL, rfl⟩ A A₁ d1 e₁
  have w2 : LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt M P hP) A₁' = LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) A' := eT (PolarisedDeformation.pt K P hP) (PolarisedDeformation.pt M P hP) ⟨hK, rfl⟩ A' A₁' d2 e₂
  have hW : (PolarisedDeformation.pt K P hP).W = (PolarisedDeformation.pt M P hP).W := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.w_eq (x := PolarisedDeformation.pt K P hP) (y := PolarisedDeformation.pt M P hP) ⟨hK, rfl⟩ d2
  rw [← w2, R, w1, hW]

variable {hL hK hM}
theorem term (h : F ≤ K) (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (eT : LocalLanglandsCorrespondence.ExT) {A' : Isob K} {A₁' : Isob M} (e₂ : IsExactAtSplitPlaces hK A' A₁') {v : AutomorphicTensorProduct.Pl F}
    (sv : SplitIn hL v) {xL : AutomorphicTensorProduct.Pl L} (hx : und hL xL = v) (hP₀ : (ptV F v).P.IsMaximal)
    (oxL : (ptV F v).P.under (𝓞 L) = xL.asIdeal) {t : G} (ht : t ∈ Gal L) (he : (ptV F v).P = t • (ptV L xL).P)
    {y : AutomorphicTensorProduct.Pl M} (hy : und hM y = xL) (sw : SplitIn hK (und hK y)) :
    restrictConjCharacter (WW L (ptV F v).P) t (restrictConjCharacter (ptV L xL).W (WeilDeligneTheory.mv (ptV L xL) (ptV M y))⁻¹
        (induceCharacter (WW L (ptV M y).P) (ptV M y).W (LocalLanglandsCorrespondence.wI (ptV M y) A₁'))) =
      restrictConjCharacter (ptV F v).W (WeilDeligneTheory.mv (ptV F v) (ptV K (und hK y)))⁻¹
        (induceCharacter (WW F (ptV K (und hK y)).P) (ptV K (und hK y)).W (LocalLanglandsCorrespondence.wI (ptV K (und hK y)) A')) := by
  set w := und hK y with hw
  set x₀ := ptV F v with hx₀
  set x₁ := ptV L xL with hx₁
  have ov₀ : x₀.P.under (𝓞 F) = v.asIdeal := x₀.ov
  have oy : (ptV M y).P.under (𝓞 M) = y.asIdeal := (ptV M y).ov
  have oyK : (ptV M y).P.under (𝓞 K) = w.asIdeal := under_eq_placeUnder_of_under oy
  have oyL : (ptV M y).P.under (𝓞 L) = xL.asIdeal := by rw [← hy]; exact under_eq_placeUnder_of_under oy
  have oyF : (ptV M y).P.under (𝓞 F) = v.asIdeal := by rw [← hx]; exact under_eq_placeUnder_of_under oyL
  have ow : (ptV K w).P.under (𝓞 K) = w.asIdeal := (ptV K w).ov
  have owF : (ptV K w).P.under (𝓞 F) = (und h w).asIdeal := under_eq_placeUnder_of_under ow
  have hwv : und h w = v := under_eq_place oyF oyK
  rw [hwv] at owF
  set Py := (ptV M y).P with hPy
  have hPym : Py.IsMaximal := (ptV M y).max
  let yk : Pt := pp K w Py hPym oyK
  let y₀ : Pt := pp F v Py hPym oyF
  let y₁ : Pt := pp L xL Py hPym oyL
  let z : Pt := pp L xL x₀.P hP₀ oxL
  have hDK : yk.D = (ptV M y).D := d_of_split sw yk (ptV M y) rfl rfl rfl oyK
  have hθ : LocalLanglandsCorrespondence.wI (ptV M y) A₁' = LocalLanglandsCorrespondence.wI yk A' := eT yk (ptV M y) ⟨hK, rfl⟩ A' A₁' hDK e₂
  have hWK : yk.W = (ptV M y).W := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.w_eq (x := yk) (y := ptV M y) ⟨hK, rfl⟩ hDK
  have hWL : WW F Py = WW L Py := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.w_eq (x := y₀) (y := y₁) ⟨hL, rfl⟩ (d_of_split sv y₀ y₁ rfl rfl rfl oyF)
  have hW₀ : x₀.W = WW L x₀.P := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.w_eq (x := x₀) (y := z) ⟨hL, rfl⟩ (d_of_split sv x₀ z rfl rfl rfl ov₀)
  obtain ⟨m1, m2⟩ := WeilDeligneTheory.weil.mv x₁ (ptV M y) hM oyL
  set m := WeilDeligneTheory.mv x₁ (ptV M y) with hm
  have mL : m ∈ Gal L := m1
  have o₀ : WeilDeligneTheory.Ov x₀ yk (m * t⁻¹) := ⟨h, Gal_anti hL (mul_mem mL (inv_mem ht)), by
    show Py = (m * t⁻¹) • x₀.P
    rw [mul_smul, he, inv_smul_smul]; exact m2⟩
  obtain ⟨n1, n2⟩ := WeilDeligneTheory.weil.mv x₀ (ptV K w) h owF
  have o₂ : WeilDeligneTheory.Ov x₀ (ptV K w) (WeilDeligneTheory.mv x₀ (ptV K w)) := ⟨h, n1, n2⟩
  obtain ⟨c1, c2⟩ := WeilDeligneTheory.weil.mv yk (ptV K w) le_rfl ow
  set c := WeilDeligneTheory.mv yk (ptV K w) with hc
  have cK : c ∈ Gal K := c1
  have hφ : LocalLanglandsCorrespondence.wI (ptV K w) A' = restrictConjCharacter (ptV K w).W c (LocalLanglandsCorrespondence.wI yk A') :=
    LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_smul_prime S T yk c2 (ptV K w).max ow cK A'
  have key := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced_conj o₀ o₂ c2 (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tr_self cK) (Gal_anti h cK) (LocalLanglandsCorrespondence.parI yk A') (LocalLanglandsCorrespondence.parI (ptV K w) A') hφ
  have o₁ : WeilDeligneTheory.Ov x₁ z t := ⟨le_rfl, ht, he⟩
  have e1 := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced o₀ (LocalLanglandsCorrespondence.parI yk A')
  have e2 := LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.paramChar_induced o₂ (LocalLanglandsCorrespondence.parI (ptV K w) A')
  rw [key, e1] at e2
  refine Eq.trans ?_ e2
  refine (conjRestrict_conjRestrict (H := WW L x₀.P) (H' := x₁.W) (fun g hg => (o₁.memW WeilDeligneTheory.weil).1 hg) _).trans ?_
  show restrictConjCharacter (WW L x₀.P) (t * m⁻¹) (induceCharacter (WW L Py) (ptV M y).W (LocalLanglandsCorrespondence.wI (ptV M y) A₁')) =
    restrictConjCharacter x₀.W (m * t⁻¹)⁻¹ (induceCharacter (WW F Py) yk.W (LocalLanglandsCorrespondence.wI yk A'))
  rw [hθ, hWK, hWL, hW₀, mul_inv_rev, inv_inv]

variable (hL hK hM) in
theorem ind_core (h : F ≤ K) (dM : Gal M = Gal K ⊓ Gal L) (dis : ∀ s ∈ Gal F, ∃ r ∈ Gal K, ∃ l ∈ Gal L, r = l * s)
    (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (eT : LocalLanglandsCorrespondence.ExT) {A : Isob F} {A' : Isob K} {A₁ : Isob L} {A₁' : Isob M}
    (e₁ : IsExactAtSplitPlaces hL A A₁) (e₂ : IsExactAtSplitPlaces hK A' A₁') (v : AutomorphicTensorProduct.Pl F) (sv : SplitIn hL v) (sw : ∀ w, und h w = v → SplitIn hK w)
    (R : IsWeilInduction hM A₁' A₁) : LocalLanglandsCorrespondence.wI (ptV F v) A = ∑ w ∈ ov h v, restrictConjCharacter (ptV F v).W (WeilDeligneTheory.mv (ptV F v) (ptV K w))⁻¹
      (induceCharacter (WW F (ptV K w).P) (ptV K w).W (LocalLanglandsCorrespondence.wI (ptV K w) A')) := by
  have hP₀ : (ptV F v).P.IsMaximal := (ptV F v).max
  have ov₀ : (ptV F v).P.under (𝓞 F) = v.asIdeal := (ptV F v).ov
  let xL : AutomorphicTensorProduct.Pl L := plM L (ptV F v).P hP₀
  have oxL : (ptV F v).P.under (𝓞 L) = xL.asIdeal := rfl
  have hx : und hL xL = v := under_eq_place ov₀ oxL
  let z : Pt := pp L xL (ptV F v).P hP₀ oxL
  have hD : (ptV F v).D = z.D := d_of_split sv (ptV F v) z rfl rfl rfl ov₀
  have hE : LocalLanglandsCorrespondence.wI z A₁ = LocalLanglandsCorrespondence.wI (ptV F v) A := eT (ptV F v) z ⟨hL, rfl⟩ A A₁ hD e₁
  obtain ⟨t1, t2⟩ := WeilDeligneTheory.weil.mv (ptV L xL) z le_rfl oxL
  have ht : WeilDeligneTheory.mv (ptV L xL) z ∈ Gal L := t1
  have he : (ptV F v).P = WeilDeligneTheory.mv (ptV L xL) z • (ptV L xL).P := t2
  have hR : LocalLanglandsCorrespondence.wI z A₁ = restrictConjCharacter (WW L (ptV F v).P) (WeilDeligneTheory.mv (ptV L xL) z) (LocalLanglandsCorrespondence.wI (ptV L xL) A₁) :=
    LocalLanglandsCorrespondence.ParameterRestrictionInduction₂.isobaricChar_smul_prime S T (ptV L xL) he hP₀ oxL ht A₁
  have unds : ∀ y, und hM y = xL → und h (und hK y) = v := fun y hy => by
    rw [← BaseChangeAndInduction.placeUnder_trans₂ h hK y, show und (h.trans hK) y = und (hL.trans hM) y from rfl, BaseChangeAndInduction.placeUnder_trans₂ hL hM y, hy, hx]
  rw [← hE, hR, R xL, conjRestrict_sum]
  refine Finset.sum_nbij (und hK) (fun y hy => BaseChangeAndInduction.mem_placesOver₆.2 (unds y (BaseChangeAndInduction.mem_placesOver₆.1 hy))) ?_ ?_ fun y hy => ?_
  · intro y hy y' hy' e
    have hy1 := BaseChangeAndInduction.mem_placesOver₆.1 (Finset.mem_coe.1 hy)
    have hy2 := BaseChangeAndInduction.mem_placesOver₆.1 (Finset.mem_coe.1 hy')
    have oy : (ptV M y).P.under (𝓞 M) = y.asIdeal := (ptV M y).ov
    have oy' : (ptV M y').P.under (𝓞 M) = y'.asIdeal := (ptV M y').ov
    have oL : (ptV M y).P.under (𝓞 L) = xL.asIdeal := by rw [← hy1]; exact under_eq_placeUnder_of_under oy
    have oL' : (ptV M y').P.under (𝓞 L) = xL.asIdeal := by rw [← hy2]; exact under_eq_placeUnder_of_under oy'
    have oK : (ptV M y).P.under (𝓞 K) = (und hK y).asIdeal := under_eq_placeUnder_of_under oy
    have oK' : (ptV M y').P.under (𝓞 K) = (und hK y).asIdeal := by rw [e]; exact under_eq_placeUnder_of_under oy'
    have oF : (ptV M y).P.under (𝓞 F) = v.asIdeal := by rw [← hx]; exact under_eq_placeUnder_of_under oL
    obtain ⟨a1, a2⟩ := WeilDeligneTheory.weil.mv (pp L xL (ptV M y).P (ptV M y).max oL) (ptV M y') hM oL'
    obtain ⟨b1, b2⟩ := WeilDeligneTheory.weil.mv (pp K (und hK y) (ptV M y).P (ptV M y).max oK) (ptV M y') hK oK'
    set a := WeilDeligneTheory.mv (pp L xL (ptV M y).P (ptV M y).max oL) (ptV M y')
    set r := WeilDeligneTheory.mv (pp K (und hK y) (ptV M y).P (ptV M y).max oK) (ptV M y')
    have a1' : a ∈ Gal L := a1
    have b1' : r ∈ Gal K := b1
    have a2' : (ptV M y').P = a • (ptV M y).P := a2
    have b2' : (ptV M y').P = r • (ptV M y).P := b2
    have dD : r⁻¹ * a ∈ Dec (ptV M y).P ⊓ Gal F :=
      Subgroup.mem_inf.2 ⟨mem_Dec.2 (by rw [mul_smul, ← a2', b2', inv_smul_smul]), mul_mem (inv_mem (Gal_anti h b1')) (Gal_anti hL a1')⟩
    have dL : r⁻¹ * a ∈ Gal L := (BaseChangeAndInduction.Q.splitIn_iff hL v).1 sv _ (ptV M y).max oF dD
    have rL : r ∈ Gal L := by
      have : r = a * (r⁻¹ * a)⁻¹ := by simp
      rw [this]; exact mul_mem a1' (inv_mem dL)
    have rM : r ∈ Gal M := dM ▸ Subgroup.mem_inf.2 ⟨b1', rL⟩
    refine IsDedekindDomain.HeightOneSpectrum.ext ?_
    rw [← oy, ← oy']
    exact Same.under (k := M) ⟨r, rM, b2'⟩
  · intro w hw
    have hw' := BaseChangeAndInduction.mem_placesOver₆.1 (Finset.mem_coe.1 hw)
    have ow : (ptV K w).P.under (𝓞 K) = w.asIdeal := (ptV K w).ov
    have owF : (ptV K w).P.under (𝓞 F) = v.asIdeal := by rw [← hw']; exact under_eq_placeUnder_of_under ow
    obtain ⟨s1, s2⟩ := WeilDeligneTheory.weil.mv (ptV F v) (ptV K w) h owF
    obtain ⟨r, hr, l, hl, e⟩ := dis _ (inv_mem s1)
    have e' : r • (ptV K w).P = l • (ptV F v).P := by
      rw [e, mul_smul]
      congr 1
      rw [s2, inv_smul_smul]
    have hm : (l • (ptV F v).P).IsMaximal := WeilDeligneTheory.max_smul l hP₀
    have uK : (l • (ptV F v).P).under (𝓞 K) = w.asIdeal := by
      rw [← e']; exact (Same.under (k := K) ⟨r, hr, rfl⟩).symm.trans ow
    have uL : (l • (ptV F v).P).under (𝓞 L) = xL.asIdeal := (Same.under (k := L) ⟨l, hl, rfl⟩).symm.trans oxL
    have uM : (l • (ptV F v).P).under (𝓞 M) = (plM M _ hm).asIdeal := rfl
    exact ⟨plM M _ hm, Finset.mem_coe.2 (BaseChangeAndInduction.mem_placesOver₆.2 (under_eq_place uL uM)), under_eq_place uK uM⟩
  · have hy' := BaseChangeAndInduction.mem_placesOver₆.1 hy
    exact term h S T eT e₂ sv hx hP₀ oxL ht he hy' (sw _ (unds y hy'))
end x2
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
namespace x2
variable {F K L M : Fld} [NumberField F] [NumberField K] [NumberField L] [NumberField M]

theorem eventually_cofinite_under₂ {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') {Q : AutomorphicTensorProduct.Pl k → Prop} (e : ∀ᶠ v in cofinite, Q v) :
    ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, Q (und h w) :=
  (eventually_iff_forall_placesOver (h := h)).2 (e.mono fun v hv w hw => by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hv)

theorem weakBaseChange_of_square (h : F ≤ K) (hL : F ≤ L) (hK : K ≤ M) (hM : L ≤ M) {A : Isob F} {A' : Isob K} {A₁ : Isob L} {A₁' : Isob M}
    (W : WBC h A A') (W₁ : WBC hL A A₁) (W₂ : WBC hK A' A₁') : WBC hM A₁ A₁' := by
  filter_upwards [W₂, eventually_cofinite_under₂ hK W, eventually_cofinite_under₂ hM W₁] with y a b c
  have e : ∀ (t : Multiset ℂ) (m n : ℕ), (t.map (· ^ m)).map (· ^ n) = t.map (· ^ (m * n)) := fun t m n => by
    simp [Multiset.map_map, Function.comp_def, pow_mul]
  rw [a, b, c, e, e, ← BaseChangeAndInduction.fd_trans h hK y, ← BaseChangeAndInduction.fd_trans hL hM y, ← BaseChangeAndInduction.placeUnder_trans₂ h hK y, ← BaseChangeAndInduction.placeUnder_trans₂ hL hM y]

theorem isWeakInduction_of_WBC (I : In) (h : F ≤ K) (hL : F ≤ L) (hK : K ≤ M) (hM : L ≤ M) (eM : M = K ⊔ L)
    (hr : L.relfinrank M = F.relfinrank K) {A : Isob F} {A' : Isob K} {A₁ : Isob L} {A₁' : Isob M}
    (W : IsWeakAutomorphicInduction h A' A) (W₁ : WBC hL A A₁) (W₂ : WBC hK A' A₁') : IsWeakAutomorphicInduction hM A₁' A₁ := by
  rw [isWeakInduction_iff_eulerPoly] at *
  filter_upwards [mackey h hL hK hM eM hr, eventually_cofinite_under₂ hL W, W₁, (eventually_iff_forall_placesOver (h := hM)).1 W₂, eventually_cofinite_under₂ hL (sat_nz I A),
    eventually_cofinite_under₂ hL ((eventually_iff_forall_placesOver (h := h)).1 (sat_nz I A'))] with x mk a b c d e
  rw [b, mk _ _ d e a]
  exact Finset.prod_congr rfl fun y hy => by rw [c y hy]

theorem sph_fin (I : In) {k : Fld} [NumberField k] (A : Isob k) : ∃ T : Finset (AutomorphicTensorProduct.Pl k), ∀ v ∉ T, SphI A v := by
  have := Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev I A)
  exact ⟨this.toFinset, fun v hv => by simpa using hv⟩

theorem exists_sq (I : In) (B : BCN) (V : V4) (U : SqUp) {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K)
    (hF : IsTotallyRealOrCM₂ F) (hK : IsTotallyRealOrCM₂ K) (A : Isob F) (A' : Isob K) (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (T : Finset (AutomorphicTensorProduct.Pl F)) :
    ∃ (Q : QuadraticTowerSquare F) (Q' : QuadraticTowerSquare K) (A₁ : Isob Q.k) (A₁' : Isob Q'.k), Q'.k = K ⊔ Q.k ∧ Q.k.relfinrank Q'.k = F.relfinrank K ∧
      (∀ v ∈ T, SplitIn Q.le v) ∧ (∀ w, und h w ∈ T → SplitIn Q'.le w) ∧ WBC Q.le A A₁ ∧ IsExactAtSplitPlaces Q.le A A₁ ∧ AutomorphicTensorProduct.Unit A₁ ∧
      WBC Q'.le A' A₁' ∧ IsExactAtSplitPlaces Q'.le A' A₁' ∧ AutomorphicTensorProduct.Unit A₁' := by
  obtain ⟨B₀, hB₀⟩ := U F K h hF hK
  obtain ⟨TA, hTA⟩ := sph_fin I A
  obtain ⟨TK, hTK⟩ := sph_fin I A'
  set R : Finset (AutomorphicTensorProduct.Pl F) := B₀ ∪ T ∪ TA ∪ TK.image (und h) with hR
  obtain ⟨Q, sp, pr⟩ := V F R hF
  obtain ⟨Q', e1, e2, hw⟩ := hB₀ R Q (fun v hv => by simp [hR, hv]) sp pr
  have sp' := (hw (ovF h R) fun w hw => mem_placesOver_finset_iff.1 hw).1
  obtain ⟨A₁, a1, a2, a3, -⟩ := B F Q R A hF sp fun v hv => hTA v fun m => hv (by simp [hR, m])
  obtain ⟨A₁', b1, b2, b3, -⟩ := B K Q' (ovF h R) A' hK sp' fun w hw => hTK w fun m =>
    hw (mem_placesOver_finset_iff.2 (by simp only [hR, Finset.mem_union, Finset.mem_image]; exact .inr ⟨w, m, rfl⟩))
  have splt : ∀ {F : Fld} [NumberField F] (Q : QuadraticTowerSquare F) (R : Finset (AutomorphicTensorProduct.Pl F)), Q.Spl R → ∀ v ∈ R, SplitIn Q.le v :=
    fun Q R s v hv => AutomorphicTensorProduct.splitIn_trans Q.C₁.le Q.C₂.le v (s v hv).1 (s v hv).2.1
  exact ⟨Q, Q', A₁, A₁', e1, e2, fun v hv => splt Q R sp v (by simp [hR, hv]),
    fun w hw' => splt Q' _ sp' w (mem_placesOver_finset_iff.2 (by simp [hR, hw'])), a1, a2, a3 uA, b1, b2, b3 uA'⟩
end x2

open x2 in
theorem x2 (I : In) (X : CMExtensionIsobaricStatement) (B : BCN) (V : V4) (U : SqUp) (eT : LocalLanglandsCorrespondence.ExT) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (S : SupercuspidalCorrespondenceExists) : X2 := by
  intro F K _ _ h hF hK A A' uA uA'
  constructor
  · intro W P hP
    obtain ⟨Q, Q', A₁, A₁', e1, e2, s1, s2, a1, a2, a3, b1, b2, b3⟩ := exists_sq I B V U h hF hK A A' uA uA' {(PolarisedDeformation.pt F P hP).v}
    have hM : Q.k ≤ Q'.k := e1 ▸ le_sup_right
    have R := (X Q.k Q.base Q'.k hM A₁ A₁' Q'.base a3 b3).1 (weakBaseChange_of_square h Q.le Q'.le hM W a1 b1)
    exact res_core Q.le Q'.le eT P hP a2 b2 (s1 _ (Finset.mem_singleton_self _))
      (s2 _ (Finset.mem_singleton.2 (under_eq_place (h := h) rfl rfl))) (R P hP)
  · intro W v
    obtain ⟨Q, Q', A₁, A₁', e1, e2, s1, s2, a1, a2, a3, b1, b2, b3⟩ := exists_sq I B V U h hF hK A A' uA uA' {v}
    have hM : Q.k ≤ Q'.k := e1 ▸ le_sup_right
    have R := (X Q.k Q.base Q'.k hM A₁ A₁' Q'.base a3 b3).2 (isWeakInduction_of_WBC I h Q.le Q'.le hM e1 e2 W a1 b1)
    have dM : Gal Q'.k = Gal K ⊓ Gal Q.k := by rw [e1]; exact Gal_sup K Q.k
    exact ind_core Q.le Q'.le hM h dM (exists_gal_mul_of_relfinrank_eq h Q.le hM dM e2) S T eT a2 b2 v (s1 v (Finset.mem_singleton_self _))
      (fun w hw => s2 w (Finset.mem_singleton.2 hw)) R
end TotallyRealFunctoriality
end
end
