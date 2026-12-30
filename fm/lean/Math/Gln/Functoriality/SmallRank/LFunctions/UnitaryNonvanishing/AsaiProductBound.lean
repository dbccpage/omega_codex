import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.TwistAlgebra
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.CharacterDatum
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.TwistChoiceAlgebra
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open UnitaryConverseTheorem.N
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc RealSubfieldPlacesOutside ZZ ofIsobaricDatum)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)}
  {ζ : SymplecticTransfer.Pf k S → Fin n → ℂ} {ξ : Hecke k} {z : V k → ℂ} {B : Finset (V k)} {r : ℕ}
def IsUnramifiedWithValuesOutside (ξ : Hecke k) (z : V k → ℂ) (B : Finset (V k)) : Prop := ∀ v ∉ B,
  (∀ (w : Ov v) (x : (AdelicSymplecticBasics.Fv k w.1)ˣ), ‖x.val‖ = 1 → lch ξ w.1 x = 1) ∧
    ∏ w : Ov v, (lch ξ w.1 (SymplecticTransfer.unif w.1) : ℂ) = z v ^ 2
def eN (n : ℕ) : Fin (n ^ 2) ≃ Fin n × Fin n := (finCongr (pow_two n)).trans finProdFinEquiv.symm
def yI (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ) (v : V k) (i : Fin (n ^ 2)) : ℂ := yy ζ v (eN n i)
theorem good_of {v : V k} (hv : v ∉ S.image UnitaryLift.orb) (w : AutomorphicTensorProduct.Pl k) (hw : w ∈ v.1) : w ∉ S := fun h =>
  hv (Finset.mem_image.2 ⟨w, h, Subtype.ext (UnitaryConverseTheorem.UnitaryConverseAssembly.mem_orb (v := v) ⟨w, hw⟩).symm⟩)
theorem twistedChar_pow_eq_one_of_norm_eq_one (hB : IsUnramifiedWithValuesOutside ξ z B) {v : RealSubfieldPlacesOutside S} (hv : v.1 ∉ B) (w : Ov v.1) (a : Fin n) (x : (AdelicSymplecticBasics.Fv k w.1)ˣ)
    (d : ‖x.val‖ = 1) : cz (ξ.pow r) ζ (v.pf w) a x = 1 := by
  have e1 := normChar_eq_one_of_norm_eq_one (x := ptV k w.1) (u := x) d (ζ (v.pf w) a)
  have e2 := (hB v.1 hv).1 w x d
  have e3 : lch (ξ.pow r) w.1 x = 1 := by rw [localCharacter_npow, MonoidHom.pow_apply, e2, one_pow]
  exact (MonoidHom.mul_apply _ _ _).trans (by rw [e1, e3, one_mul])
theorem twistedChar_pow_apply_uniformizer (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ) (ξ : Hecke k) (r : ℕ) (v : RealSubfieldPlacesOutside S) (w : Ov v.1) (i : Fin n) :
    (cz (ξ.pow r) ζ (v.pf w) i (SymplecticTransfer.unif w.1) : ℂ) = al ζ w.1 i * (lch ξ w.1 (SymplecticTransfer.unif w.1) : ℂ) ^ r :=
  cz_pow_unif ζ ξ r (v.pf w) i
theorem mul_conj_parameter_ne_one {v : V k} (hs : Split v) (L : Ov v → ℂ) (zz : ℂ) (hz : ∏ w, L w = zz ^ 2)
    (hne : ∀ p, zz ^ (2 * r) * yy ζ v p ≠ 1) (w : Ov v) (i j : Fin n) :
    al ζ w.1 i * L w ^ r * (al ζ (cO w).1 j * L (cO w) ^ r) ≠ 1 := by
  rw [prod_placesAbove_of_split hs] at hz
  have hZ : zz ^ (2 * r) = L (chosenPlaceAbove₂ v) ^ r * L (cO (chosenPlaceAbove₂ v)) ^ r := by rw [pow_mul, ← hz, mul_pow]
  have h : w.1 ∈ ({(chosenPlaceAbove₂ v).1, cP (chosenPlaceAbove₂ v).1} : Finset _) := UnitaryConverseTheorem.UnitaryConverseAssembly.mem_orb (chosenPlaceAbove₂ v) ▸ w.2
  rcases Finset.mem_insert.1 h with h | h
  · obtain rfl : w = chosenPlaceAbove₂ v := Subtype.ext h
    have := hne (i, j)
    simp only [yy, if_pos hs, hZ] at this
    intro e
    exact this (by rw [← e]; ring)
  · obtain rfl : w = cO (chosenPlaceAbove₂ v) := Subtype.ext (Finset.mem_singleton.1 h)
    have e0 : cO (cO (chosenPlaceAbove₂ v)) = chosenPlaceAbove₂ v := Subtype.ext (AutomorphyLiftingStatement.cPl_cPl _)
    rw [e0]
    have := hne (j, i)
    simp only [yy, if_pos hs, hZ] at this
    intro e
    exact this (by rw [← e]; ring)
theorem inf_good (hB : IsUnramifiedWithValuesOutside ξ z B) (ψ : UnitaryLift.UnramifiedTraceCharacter k) {φ : AutomorphicTensorProduct.Datum S n 0} (hφ : IsUnitaryCharacterDatum φ (cz (ξ.pow r) ζ))
    (hI : {v : V k | UnitaryLift.Split v ∧ ∀ i : Fin (n ^ 2), z v ^ (2 * r) * yI ζ v i ≠ 1}.Infinite) : UnitaryLift.InfGood ψ (ofIsobaricDatum φ) := by
  have hI' := hI.sdiff (B.finite_toSet.union (S.image UnitaryLift.orb).finite_toSet)
  refine Set.Infinite.of_image (fun v : RealSubfieldPlacesOutside S => v.1) (hI'.mono ?_)
  rintro v ⟨⟨hs, hne⟩, hx⟩
  have hb : v ∉ B := fun h => hx (.inl h)
  have hS : v ∉ S.image UnitaryLift.orb := fun h => hx (.inr h)
  let u : RealSubfieldPlacesOutside S := ⟨v, fun w hw => good_of hS w hw⟩
  have hne' : ∀ p, z v ^ (2 * r) * yy ζ v p ≠ 1 := fun p => by
    have := hne ((eN n).symm p)
    rwa [yI, Equiv.apply_symm_apply] at this
  refine ⟨u, ⟨hs, unramified_ofIsobaricDatum hφ u fun w a x d => twistedChar_pow_eq_one_of_norm_eq_one hB hb w a x d, satakeVectorAt φ _ u, isSatake_satakeVectorAt hφ u, fun w i j => ?_⟩, rfl⟩
  rw [yV_eq_character_unif hφ (isSatake_satakeVectorAt hφ u), yV_eq_character_unif hφ (isSatake_satakeVectorAt hφ u), twistedChar_pow_apply_uniformizer, twistedChar_pow_apply_uniformizer]
  exact mul_conj_parameter_ne_one hs (fun w => (lch ξ w.1 (SymplecticTransfer.unif w.1) : ℂ)) (z v) (hB v hb).2 hne' w i j
end UnitaryConverseTheorem.TwistChoiceAlgebra
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.TwistChoiceAlgebra
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open UnitaryConverseTheorem.N
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc RealSubfieldPlacesOutside ZZ ofIsobaricDatum)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)}
  {ζ : SymplecticTransfer.Pf k S → Fin n → ℂ} {ξ : Hecke k} {z : V k → ℂ} {B : Finset (V k)} {r : ℕ}
theorem as_fac (hU : UnitaryLift.Unr k) {φ : AutomorphicTensorProduct.Datum S n 0} {c : ∀ v : SymplecticTransfer.Pf k S, Fin n → Chr (ptV k v.1)} (hφ : IsUnitaryCharacterDatum φ c)
    (hu : ∀ v i x, ‖(c v i x : ℂ)‖ = 1) {v : RealSubfieldPlacesOutside S} {x : ZZ ((ofIsobaricDatum φ).F v)} (hx : UnitaryLift.IsSat ((ofIsobaricDatum φ).F v) x)
    {s : ℝ} (hs : 0 < s) :
    ((2 : ℝ) ^ (n * n + n))⁻¹ ≤ ‖(invAsaiLValueAtOne (yV ((ofIsobaricDatum φ).F v) x fun j => (ofIsobaricDatum φ).Z v j + (s : ℂ)))⁻¹‖ := by
  have hχ := sat_norm hφ hu hx
  have hy := fun w i => UnitaryConverseTheorem.UnitaryConverseAssembly.norm_twistedParameter_eq_rpow_neg_re (φ := ofIsobaricDatum φ) hχ (s : ℂ) w i
  simp only [Complex.ofReal_re] at hy
  have ne := (UnitaryConverseTheorem.UnitaryConverseAssembly.iAs_near hU hs.le (y := yV ((ofIsobaricDatum φ).F v) x fun j => (ofIsobaricDatum φ).Z v j + (s : ℂ))
    (fun w i => (hy w i).le)).1
  have bd := iAs_bd (y := yV ((ofIsobaricDatum φ).F v) x fun j => (ofIsobaricDatum φ).Z v j + (s : ℂ)) (fun w i => by
    rw [hy]; exact Real.rpow_le_one_of_one_le_of_nonpos (UnitaryConverseTheorem.UnitaryConverseAssembly.one_le_residueCardAbove _) (by linarith))
  rw [norm_inv]
  exact inv_anti₀ (norm_pos_iff.2 ne) bd
theorem tend_half : Tendsto (fun s' : ℝ => (s' - 1) / 2) (𝓝[>] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s' hs' => ?_⟩
  · have : Tendsto (fun s' : ℝ => (s' - 1) / 2) (𝓝 1) (𝓝 ((1 - 1) / 2)) :=
      ((continuous_id.sub continuous_const).div_const 2).tendsto 1
    simpa using this.mono_left nhdsWithin_le_nhds
  · have h : (1 : ℝ) < s' := hs'
    show (0 : ℝ) < (s' - 1) / 2
    linarith
theorem as_lb (hU : UnitaryLift.Unr k) (hB : IsUnramifiedWithValuesOutside ξ z B) (hq : ∀ v : V k, 2 ≤ qF v) (hzn : ∀ v, ‖z v‖ = 1)
    (hζ : ∀ v i, (ζ v i).re = 0) (hsum : ∀ s : ℝ, 1 < s → Summable fun v : V k => qF v ^ (-s)) (h0 : Fin0 (ξ.pow r))
    (hA : ∀ T : Finset (V k), ∀ δ > (0 : ℝ), ∃ᶠ s : ℝ in 𝓝[>] 1, s - 1 ≤ δ *
      ‖∏' v : {v // v ∉ T}, (∏ i, (1 - z v.1 ^ (2 * r) * yI ζ v.1 i * (qF v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖)
    (ψ : UnitaryLift.UnramifiedTraceCharacter k) {φ : AutomorphicTensorProduct.Datum S n 0} (hφ : IsUnitaryCharacterDatum φ (cz (ξ.pow r) ζ)) : UnitaryLift.AsaiLFunctionLowerBound ψ (ofIsobaricDatum φ) := by
  intro T x hx δ hδ
  have hu := (twistedChar_continuous_and_norm_eq_one h0 hζ).2
  set T' : Finset (V k) := T.image Subtype.val ∪ B ∪ S.image UnitaryLift.orb with hT'
  let g : ℝ → V k → ℂ := fun s' v => (∏ i, (1 - z v ^ (2 * r) * yI ζ v i * (qF v : ℂ) ^ (-(s' : ℂ))))⁻¹
  let f : ℝ → RealSubfieldPlacesOutside S → ℂ := fun s v => (invAsaiLValueAtOne (yV ((ofIsobaricDatum φ).F v) (x v) fun j => (ofIsobaricDatum φ).Z v j + (s : ℂ)))⁻¹
  have hinj : Function.Injective (Subtype.val : RealSubfieldPlacesOutside S → V k) := Subtype.val_injective
  set F := T'.preimage (fun a : {a // a ∉ T} => Subtype.val a.1) (fun _ _ _ _ h => Subtype.ext (hinj h)) with hF
  set K : ℝ := (2 : ℝ) ^ (n * n + n) with hK
  have K0 : 0 < K := by positivity
  have c0 : 0 < (K⁻¹) ^ F.card := by positivity
  have fr := hA T' (2 * δ * (K⁻¹) ^ F.card) (by positivity)
  refine tend_half.frequently (fr.mp (eventually_mem_nhdsWithin.mono fun s' hs' h => ?_))
  have hs1 : 1 < s' := hs'
  obtain ⟨s, rfl⟩ : ∃ s, s' = 1 + 2 * s := ⟨(s' - 1) / 2, by ring⟩
  have hs0 : 0 < s := by linarith
  have es : (1 + 2 * s - 1) / 2 = s := by ring
  rw [es]
  have hsurj : ∀ v ∉ T', ∃ a, a ∉ T ∧ Subtype.val a = v := fun v hv => by
    have hS : v ∉ S.image UnitaryLift.orb := fun h => hv (Finset.mem_union_right _ h)
    exact ⟨⟨v, fun w hw => good_of hS w hw⟩, fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ h))), rfl⟩
  have he : ∀ a, a ∉ T → Subtype.val a ∉ T' → f s a = g (1 + 2 * s) (Subtype.val a) := fun a ha hT => by
    have hb : a.1 ∉ B := fun h => hT (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hy : yV ((ofIsobaricDatum φ).F a) (x a) (fun j => (ofIsobaricDatum φ).Z a j + (s : ℂ)) = fun w i =>
        (cz (ξ.pow r) ζ (a.pf w) i (SymplecticTransfer.unif w.1) : ℂ) * (residueCardAbove a.1 : ℂ) ^ (-(s : ℂ)) :=
      funext fun w => funext fun i => yV_shift_eq_character_mul_cpow hφ (hx a ha).2 _ w i
    show (invAsaiLValueAtOne (yV ((ofIsobaricDatum φ).F a) (x a) fun j => (ofIsobaricDatum φ).Z a j + (s : ℂ)))⁻¹ = _
    rw [hy]
    exact congrArg _ ((iAs_eq ζ _ (fun w => (lch ξ w.1 (SymplecticTransfer.unif w.1) : ℂ)) r (z a.1) (fun w i => twistedChar_pow_apply_uniformizer ζ ξ r a w i)
      (hB a.1 hb).2 s).trans (Equiv.prod_comp (eN n) _).symm)
  have hm : Multipliable fun v : {v // v ∉ T'} => g (1 + 2 * s) v.1 :=
    multipliable_inv_prod_one_sub (fun v : {v // v ∉ T'} => qF v.1)
      (fun v i => z v.1 ^ (2 * r) * yI ζ v.1 i * (qF v.1 : ℂ) ^ (-((1 + 2 * s : ℝ) : ℂ))) hs1 (fun v => hq v.1)
      (fun v i => by
        have q0 : 0 < qF v.1 := by linarith [hq v.1]
        rw [norm_mul, norm_mul, norm_pow, hzn, one_pow, one_mul, yI, norm_yy_eq_one hζ, one_mul,
          Complex.norm_cpow_eq_rpow_re_of_pos q0]
        simp)
      ((hsum _ hs1).comp_injective Subtype.val_injective)
  have key := tprod_tr Subtype.val hinj T T' (f s) (g (1 + 2 * s)) hsurj he hm
  have lb : (K⁻¹) ^ F.card ≤ ∏ a ∈ F, ‖f s a.1‖ := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun a _ => as_fac hU hφ hu (hx a.1 a.2).2 hs0
  have h2 : 1 + 2 * s - 1 ≤ 2 * δ * (K⁻¹) ^ F.card * ‖∏' v : {v // v ∉ T'}, g (1 + 2 * s) v.1‖ := h
  show s ≤ δ * ‖∏' a : {a // a ∉ T}, f s a.1‖
  rw [key, norm_mul, norm_prod]
  have hP := norm_nonneg (∏' v : {v // v ∉ T'}, g (1 + 2 * s) v.1)
  have h3 := mul_le_mul_of_nonneg_left lb (mul_nonneg hδ.le hP)
  nlinarith
end UnitaryConverseTheorem.TwistChoiceAlgebra
namespace UnitaryConverseTheorem.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
theorem tNA : NonvanishingPartA := fun hU hAv hCh k _ _ hk n S ζ hn hS hζ => by
  obtain ⟨c, hc, hL⟩ := hCh k hk
  obtain ⟨L0, hL0⟩ := hAv (n ^ 2) c hc
  obtain ⟨l, ξ, z, B, lp, lL, h0, h1, hB, hi, hs, hb1, hb2⟩ := hL L0
  obtain ⟨r, hr1, hr2⟩ := hL0 (UnitaryLift.V k) UnitaryLift.Split l qF (UnitaryConverseTheorem.TwistChoiceAlgebra.yI ζ) z lp lL (fun v => (h1 v).1)
    (fun v i => UnitaryConverseTheorem.TwistChoiceAlgebra.norm_yy_eq_one hζ v _) (fun v => (h1 v).2) hi hs hb1 hb2
  refine ⟨ξ.pow r, h0 r, fun φ hφ ψ => ⟨UnitaryConverseTheorem.TwistChoiceAlgebra.inf_good hB ψ hφ hr1, UnitaryConverseTheorem.TwistChoiceAlgebra.as_lb ((hU k).1 hk) hB (fun v => (h1 v).1)
    (fun v => Complex.norm_eq_one_of_pow_eq_one (h1 v).2 lp.ne_zero) hζ hs (h0 r) hr2 ψ hφ⟩⟩
end UnitaryConverseTheorem.N
end
end
