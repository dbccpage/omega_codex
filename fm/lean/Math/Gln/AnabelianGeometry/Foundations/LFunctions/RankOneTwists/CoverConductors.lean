import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.DifferentAndSwanConductor
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.TwistingFormula
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CoverConductors
open HE HR LocalFrobenius BrauerInductionTensorProduct ComapCoprimePartFixed FieldOfCover IntegralDerivations FinitelyManyRamifiedPlaces RankOneTwistsPart01 FunctionFieldLFunctionRoots FunctionFieldLFunctionRoots₂
variable {l p : ℕ} [Fact l.Prime] {K ka' K' : Type} [Field K] [Field ka'] [Field K'] [Algebra ka' K'] {H : Subgroup (GK K)} {s : ClosureValuationSubring K} {χ : GK K → PadicAlgClosureIntegers₅ l}
def ph (j : Cl K' ≃+* Cl K) : K' →+* Cl K := j.toRingHom.comp (algebraMap K' _)
structure CoverFieldWithUniformizers (l p : ℕ) (H : Subgroup (GK K)) (j : Cl K' ≃+* Cl K) (i : GK K' ≃ₜ* H) (r : ℕ) (b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤})
    (pi : B.HPlace ka' K' → K'ˣ) : Prop where
  op : IsOpenGaloisSubgroup₂ H
  ek : LocalFrobeniusFacts p K
  bs : IsFunctionFieldCharPrimeToEll l p ka' K'
  ba : FunctionFieldBasicProperties ka' K'
  un : ∀ V, B.IsUnif V (pi V : K')
  ji : ∀ g x, j (g x) = (i g).1 (j x)
  fx : ∀ y, ProductFormulaTraceTheory.IsSeparableFixedBy H y ↔ ∃ x, y = ph j x
  comapEqPlace₂ : ∀ x, (b x).1.out.comap (ph j) = x.1
  dg : ∀ x, dg p H (b x).1.out = r * x.deg
  fr : ∀ x g, (i g).1 = fr p H (b x).1.out → IsFrobeniusOverPlace x g
  fn : ∀ n, {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ ProductFormulaTraceTheory.dg p H o.out = n}.Finite
theorem ex (h1 : E1) (hD : FieldOfCoverExists) {ka : Type} [Field ka] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : IsOpenGaloisSubgroup₂ H) :
    ∃ (ka' K' : Type) (_ : Field ka') (_ : Field K') (_ : Algebra ka' K') (j : Cl K' ≃+* Cl K) (i : GK K' ≃ₜ* H) (r : ℕ)
      (b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}) (pi : B.HPlace ka' K' → K'ˣ), CoverFieldWithUniformizers l p H j i r b pi := by
  obtain ⟨ka', K', _, _, _, j, i, r, b, a, -, c, d, e⟩ := hD l p ka K hB H h
  have := a.2.2.1
  have ba := base_holds ka' K' a.2.2.2.2
  choose t ht using ba.1
  exact ⟨ka', K', _, _, _, j, i, r, b, fun V => Units.mk0 (t V) (BoundedPoleProjection.ne0 (ht V)), h, fun H h => (h1 l p ka K hB H h).2, a, ba, ht, c, d,
    fun x => (e x).1, fun x => (e x).2.1, fun x => (e x).2.2, (h1 l p ka K hB H h).1⟩
variable {j : Cl K' ≃+* Cl K} {i : GK K' ≃ₜ* H} {r : ℕ} {b : B.HPlace ka' K' ≃ {o : PlaceOrbitQuotient H // o.out ≠ ⊤}} {pi : B.HPlace ka' K' → K'ˣ}
  {v : B.HPlace ka' K'} {M : Finset (B.HPlace ka' K')} {ch : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ} {F : GK K → PadicAlgClosure₃ l} {f : B.HDiv ka' K'} {Z : ValuationSubringSet K} {n : ℕ}
theorem he {w : B.HPlace ka' K'} : w.1 = v.1 ↔ w = v := Subtype.ext_iff.symm
variable (p b pi) in
def MatchesFrobeniusOffPlaces (M : Finset (B.HPlace ka' K')) (ch : Ide ka' K' →* (PadicAlgClosure₃ l)ˣ) (F : GK K → PadicAlgClosure₃ l) : Prop :=
  ∀ x ∉ M, (ch (piE pi (Finsupp.single x 1)) : PadicAlgClosure₃ l) = F (ProductFormulaTraceTheory.fr p H (b x).1.out)⁻¹
variable (b) in
theorem fpr {A : Type} [CommMonoid A] (G : PlaceOrbitQuotient H → A) (h : ∀ o : PlaceOrbitQuotient H, o.out = ⊤ → G o = 1) : ∏ᶠ o, G o = ∏ᶠ x, G (b x).1 := by
  rw [finprod_comp_equiv b (f := fun y => G y.1), finprod_subtype_eq_finprod_cond]
  exact finprod_congr fun o => by by_cases e : o.out = ⊤ <;> simp [e, h]
variable (D : CoverFieldWithUniformizers l p H j i r b pi)
include D
theorem pl (hs : s ≠ ⊤) : s.comap (ph j) = (b.symm ⟨mk H s, out_ne hs⟩).1 := by
  rw [← D.comapEqPlace₂, b.apply_symm_apply, out_cm _ fun x => (D.fx _).2 ⟨x, rfl⟩]
theorem rel (hs : s ≠ ⊤) : s.comap (ph j) = v.1 ↔ ∃ g ∈ H, act g (b v).1.out = s := by
  rw [← mk_eq', pl D hs, he, b.symm_apply_eq, Subtype.ext_iff]
theorem bel (hs : s ≠ ⊤) (h : s.comap (ph j) = v.1) : below s = below (b v).1.out := by
  obtain ⟨g, -, e⟩ := (rel D hs).1 h
  rw [← e, below_act]
theorem fs (hZ : Z.Finite) : ∃ T : Finset (B.HPlace ka' K'), ∀ x, x ∈ T ↔ below (b x).1.out ∈ Z :=
  ⟨((fin_r D.ek D.op hZ).preimage (f := fun x => (b x).1) (Subtype.val_injective.comp b.injective).injOn).toFinset, fun x => by
    simp [(b x).2]⟩
theorem fm (x) : ProductFormulaTraceTheory.fr p H (b x).1.out ∈ H := (D.ek H D.op _ (b x).2).1
theorem gal {et : GK K' →* (PadicAlgClosure₃ l)ˣ} (h : GalOf pi M ch et) (e : ∀ g, (et g : PadicAlgClosure₃ l) = F (i g).1⁻¹) : MatchesFrobeniusOffPlaces p b pi M ch F := fun x hx => by
  rw [← h.2.2 x hx (i.symm ⟨_, fm D x⟩) (D.fr x _ (by simp)), e]; simp
omit D in
theorem ex_et {J} (h : IsOpenKernelRepresentation H J (o1 χ)) : ∃ et : GK K' →* (PadicAlgClosure₃ l)ˣ, IsOpen (et.ker : Set (GK K')) ∧ ∀ g, (et g : PadicAlgClosure₃ l) = up _ χ (i g).1⁻¹ := by
  have m := isMultiplicativeOn_rankOne_iff.1 h.1
  let e : GK K' →* PadicAlgClosure₃ l := ⟨⟨fun g => up _ χ (i g⁻¹).1, by simp [up, m.1]⟩, fun x y => by
    simp only [up, mul_inv_rev, map_mul, Subgroup.coe_mul, m.2 _ (i _).2 _ (i _).2, mul_comm]⟩
  refine ⟨e.toHomUnits, ?_, fun g => by simp [e]⟩
  convert h.2.1.preimage (f := fun g => (i g⁻¹).1) (by fun_prop) using 1
  ext g
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, Set.mem_preimage, Set.mem_setOf_eq, (i _).2, true_and, o1_one]
  exact (Subtype.ext_iff (a1 := χ _) (a2 := 1)).symm
theorem rc (hR : Rec) (h : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ)) (hM : ∀ x, x ∈ M ↔ below (b x).1.out ∈ Z) : ∃ f ch, PrD f ch ∧ f.support ⊆ M ∧ MatchesFrobeniusOffPlaces p b pi f.support ch (up (PadicAlgClosure₃ l) χ) := by
  obtain ⟨et, a, e⟩ := ex_et (i := i) h
  have X := hR l p ka' K' D.bs pi M et D.un a fun w hw hw' g hg => ?_
  · obtain ⟨f, ch, u, v, w⟩ := X
    exact ⟨f, ch, u, v, gal D w e⟩
  have q : ∀ x, j.symm ((i g).1 x) = g (j.symm x) := fun x => by rw [j.symm_apply_eq, D.ji]; simp
  have hs : w.comap j.symm.toRingHom ≠ ⊤ := fun z => hw (eq_top_iff.2 fun x _ => by
    have : j x ∈ w.comap j.symm.toRingHom := z ▸ trivial
    simpa using this)
  have z : χ (i g).1 = 1 := o1_one.1 (h.2.2 _ (i g).2 ⟨_, ⟨hs, fun z => hw' _ ((hM _).2 (bel D hs (pl D hs) ▸ z)) (by
    rw [← pl D hs]; ext x; simp [below, ph])⟩, fun x => by simpa [q] using hg.1 _, fun x hx => by
      rw [vlt]; simpa [q] using hg.2 _ hx⟩)
  have := e g⁻¹
  simp only [map_inv, Subgroup.coe_inv, inv_inv, up, z, map_one, Units.val_eq_one, inv_eq_one] at this
  simpa using this
theorem finprod_frobenius_zpow_eq_character_divisor (hF : IsMultiplicativeOn₄ H (o1 F)) (h : MatchesFrobeniusOffPlaces p b pi M ch F) {E : B.HDiv ka' K'} (hE : ∀ x ∈ M, E x = 0) {c : ClosureValuationSubring K → ℤ} (c0 : c ⊤ = 0) (hc : ∀ x, c (b x).1.out = E x) :
    ∏ᶠ o : PlaceOrbitQuotient H, F (ProductFormulaTraceTheory.fr p H o.out ^ (-c o.out)) = ch (piE pi E) := by
  obtain ⟨φ, hφ⟩ := DivisorPushforward₃.hom hF
  simp only [o1, Matrix.det_fin_one_of] at hφ
  have m := (isMultiplicativeOn_rankOne_iff.1 hF).1
  rw [fpr b _ fun o e => by simp [e, c0, m], character_piE_eq_finsupp_prod, finprod_eq_prod_of_mulSupport_subset (s := E.support) _ fun x hx => by
    by_contra e; exact hx (by simp [hc, Finsupp.notMem_support_iff.1 e, m])]
  simp only [Finsupp.prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun x hx => ?_
  have := h x fun e => Finsupp.mem_support_iff.1 hx (hE x e)
  rw [Units.ext (this.trans (hφ ⟨_, fm D x⟩⁻¹).symm), ← map_zpow, hφ, hc]; simp
theorem divisorCondition (hχ : IsMultiplicativeOn₄ H (o1 χ)) (h : MatchesFrobeniusOffPlaces p b pi M ch (up _ χ)) {E : B.HDiv ka' K'} (hE : ∀ x ∈ M, E x = 0) {c : ClosureValuationSubring K → ℤ} (c0 : c ⊤ = 0) (hc : ∀ x, c (b x).1.out = E x) :
    dv p H (o1 χ) c = 1 ↔ ch (piE pi E) = 1 := by
  have m := isMultiplicativeOn_rankOne_iff.1 hχ
  rw [Units.ext_iff, ← finprod_frobenius_zpow_eq_character_divisor D (isMultiplicativeOn_rankOne_iff.2 ⟨by simp [up, m.1], fun x a y b => by simp [up, m.2 x a y b]⟩) h hE c0 hc, Subtype.ext_iff]
  simp only [dv, o1, Matrix.det_fin_one_of]
  rw [show ((∏ᶠ o : PlaceOrbitQuotient H, _ : PadicAlgClosureIntegers₅ l) : PadicAlgClosure₃ l) = _ from (algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l)).toMonoidHom.map_finprod_of_injective Subtype.val_injective _]
  rfl
theorem conductor_le_of_conductorBound (hf : PrD f ch) (h : MatchesFrobeniusOffPlaces p b pi M ch (up _ χ)) (hc : HasConductorAtMost p H χ (b v).1.out n) : f v ≤ n := by
  obtain ⟨n1, Z, N, hZ, -, hχ, hc⟩ := hc
  obtain ⟨T, hT⟩ := fs D hZ
  refine cond D.ba D.un hf (M ∪ T) v n (N + 1) n1 fun a E a0 hE o z => ?_
  rw [← divisorCondition D hχ.1 h (fun x hx => z x (by simp [hx])) (c := fun s => if hs : s ≠ ⊤ then E (b.symm ⟨mk H s, out_ne hs⟩) else 0) (by simp)
    fun x => by rw [dif_pos (b x).2]; exact congrArg E (Subtype.ext ((pl D (b x).2).symm.trans (D.comapEqPlace₂ x)))]
  refine hc (ph j a) _ ((D.fx _).2 ⟨a, rfl⟩) (by simp) fun s t hs ht => ?_
  rw [dif_pos hs]
  have e := pl D hs
  generalize b.symm ⟨mk H s, out_ne hs⟩ = w at e
  obtain ⟨t, rfl⟩ := (D.fx t).1 ht.1
  have u := (uf_map_iff_isUnif _ D.fx w e t).1 ht
  refine ⟨(comap_valuation_eq_zpow_iff _ _ _ _ _).1 (e ▸ hE w t u), fun y => ?_⟩
  have := o w (Finset.mem_union_right _ ((hT w).2 (bel D hs e ▸ y))) t u
  rw [← e, comap_valuation_le_zpow_iff, map_sub, map_one] at this
  simp only [← rel D hs, e, he]
  split_ifs at this ⊢ <;> rwa [zpow_natCast] at this
theorem cd_of_le (hf : IsHeckeCharacterModDivisor f ch) (h : MatchesFrobeniusOffPlaces p b pi f.support ch (up _ χ)) (hZ : Z.Finite) (hχ : IsOpenKernelRepresentation H (InertiaOff₂ Z) (o1 χ)) (hM : ∀ x ∈ f.support, below (b x).1.out ∈ Z)
    (hv : below (b v).1.out ∈ Z) (n1 : 1 ≤ n) (hn : f v ≤ n) : HasConductorAtMost p H χ (b v).1.out n := by
  obtain ⟨N, hN⟩ := f.finite_range.bddAbove
  refine ⟨n1, Z, N.toNat, hZ, hv, hχ, fun y c hy c0 hc => ?_⟩
  obtain ⟨a, rfl⟩ := (D.fx y).1 hy
  have hc' := fun w t (ht : B.IsUnif w t) => hc _ _ (b w).2 ((uf_map_iff_isUnif _ D.fx w (D.comapEqPlace₂ w) t).2 ht)
  have a0 : a ≠ 0 := fun e => absurd (hc' v _ (D.un v)).1.symm (by rw [e, map_zero, map_zero]; exact zpow_ne_zero _ (by simp))
  obtain ⟨E, hE⟩ := D.ba.2.2.2.2.1 a a0
  have o : ∀ w ∈ f.support, Og w (a - 1) (f w) := fun w hw => by
    refine BoundedPoleProjection.mono (m := (if w = v then n else N.toNat + 1 : ℕ)) (fun t ht => ?_) ?_
    · have := (hc' w t ht).2 (hM w hw)
      simp only [← rel D (b w).2, D.comapEqPlace₂, he] at this
      rw [← D.comapEqPlace₂, comap_valuation_le_zpow_iff, map_sub, map_one, zpow_natCast]; convert this
    · have : f w ≤ N := hN ⟨w, rfl⟩
      split_ifs with e
      · exact e ▸ hn
      · omega
  rw [divisorCondition D hχ.1 h (E := E) (fun w hw => d0 (D.un w) ((v1 (D.ba.1 w) (sup hf.1 hw) (map_one _) (o w hw)).symm.trans (hE w _ (D.un w)))) c0 fun w => ?_]
  · simpa using heckeCharacter_principal_divisor_mul_eq_one D.ba D.un hf a0 hE (x := 1) (fun w => by simp) o
  · have := (comap_valuation_eq_zpow_iff _ _ _ _ _).2 (hc' w _ (D.un w)).1
    rw [D.comapEqPlace₂, hE w _ (D.un w)] at this
    exact (zpow_right_injective₀ (zero_lt_iff.2 (B.Voc_unif_ne_zero w (D.un w))) (D.un w).1.ne this).symm
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CoverConductors
