import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSeries.Splitting

open IntermediateField
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

theorem oFin_alg {p : ℕ} [Fact p.Prime] (E : IntermediateField ℚ ℂ_[p]) (x g : ℂ_[p]) (hE : Algebra.trdeg ℚ E = 1)
    (hx : x ∈ E) (hg : g ∈ E) (ht : Transcendental ℚ x) : IsAlgebraic ℚ⟮x⟯ g := by
  obtain ⟨P, h0, h1⟩ := MumfordTateTateForms.LU.S.algebraicProperty_holds ℂ_[p] E x g hE hx hg ht
  let f : MvPolynomial Unit ℤ →+* ℚ⟮x⟯ :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => ⟨x, mem_adjoin_simple_self ℚ x⟩
  have key : ∀ φ : MvPolynomial Unit ℤ →+* ℂ_[p], φ (MvPolynomial.X ()) = x →
      ∀ Q : Polynomial (MvPolynomial Unit ℤ), Polynomial.aeval g (Q.map f) = Q.eval₂ φ g := by
    intro φ hX Q
    have hc : (algebraMap ℚ⟮x⟯ ℂ_[p]).comp f = φ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        exact RingHom.congr_fun (RingHom.ext_int (((algebraMap ℚ⟮x⟯ ℂ_[p]).comp f).comp MvPolynomial.C)
          (φ.comp MvPolynomial.C)) r
      · rintro ⟨⟩; simp [f, hX]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  refine ⟨P.map f, fun h => h1 ?_, (key _ (by simp) P).trans h0⟩
  refine (key _ (by simp) _).symm.trans ?_
  rw [← Polynomial.derivative_map, h]
  simp only [Polynomial.derivative_zero, map_zero]

theorem oFin : SheetAuxiliaryProperty := by
  unfold SheetAuxiliaryProperty AllF
  intro K₀ n g l _ Φ K hF hK hfin he p _ φ₀
  set E := adjoin ℚ (Set.range φ₀) with hE
  intro x L hx htr htd hL
  haveI : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := hfin }
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := NumberField.RingOfIntegers K)
  have hOb : ∀ z : NumberField.RingOfIntegers K, ((z : K) : ℂ) ∈ IntegersAwayFrom₂ K 1 := fun z =>
    mem_localizedIntegers_one_iff.2 ⟨(z : K).2, (NumberField.RingOfIntegers.isIntegral_coe z).map K.val.toRingHom.toIntAlgHom⟩
  let ψ : NumberField.RingOfIntegers K →+* ℂ_[p] := φ₀.comp (((cst Φ).comp
    (K.val.toRingHom.comp (algebraMap (NumberField.RingOfIntegers K) K))).codRestrict (RegK Φ K)
    fun z => pol_le (cst_pol (hOb z)))
  have hEx : ∀ f : RegK Φ K, φ₀ f ∈ E := fun f => subset_adjoin ℚ _ ⟨f, rfl⟩
  have hEL : ∀ y ∈ E, y ∈ L := fun y hy => L.algebraMap_mem ⟨y, hy⟩
  have hxE : x ∈ E := by obtain ⟨f, rfl⟩ := hx; exact hEx f
  have hFE : ∀ y ∈ ℚ⟮x⟯, y ∈ E := fun y hy => (adjoin_simple_le_iff.2 hxE) hy
  let G : Set ℂ_[p] := (Set.range fun i => φ₀ ⟨yy Φ i, pol_le (coordinate_mem_polynomialSubring i)⟩) ∪
    ({φ₀ ⟨_, a_mem⟩, φ₀ ⟨_, inv_mem_regularFunctions⟩, φ₀ ⟨_, bi_mem⟩} ∪ ψ '' s)
  have hGf : G.Finite := (Set.finite_range _).union ((Set.toFinite _).union (s.finite_toSet.image _))
  have hGE : G ⊆ E := by
    rintro _ (⟨i, rfl⟩ | (rfl | rfl | rfl) | ⟨z, -, rfl⟩) <;> exact hEx _
  haveI : Finite G := hGf.to_subtype
  set M₀ := adjoin ℚ⟮x⟯ G with hM₀def
  haveI hM₀ : FiniteDimensional ℚ⟮x⟯ M₀ :=
    finiteDimensional_adjoin fun y hy => (oFin_alg E x y htd hxE (hGE hy) htr).isIntegral
  have hGM : ∀ y ∈ G, y ∈ M₀ := fun y hy => subset_adjoin _ _ hy
  let A : Subring (BaseFunction Φ) := (M₀.toSubfield.toSubring.comap φ₀).map (RegK Φ K).subtype
  have hA : ∀ f (hf : f ∈ RegK Φ K), φ₀ ⟨f, hf⟩ ∈ M₀ → f ∈ A := fun f hf h => Subring.mem_map.2 ⟨⟨f, hf⟩, h, rfl⟩
  have hψ : ∀ z, ψ z ∈ M₀ := by
    have : Submodule.span ℤ (s : Set (NumberField.RingOfIntegers K)) ≤
        (M₀.toSubfield.toSubring.comap ψ).toAddSubgroup.toIntSubmodule :=
      Submodule.span_le.2 fun z hz => hGM _ (Or.inr (Or.inr ⟨z, hz, rfl⟩))
    exact fun z => this (hs ▸ Submodule.mem_top)
  have hreg : RegK Φ K ≤ A := by
    refine reg_le (pol_ind (fun c hc => ?_) (fun i => hA _ _ (hGM _ (Or.inl ⟨i, rfl⟩))))
      (hA _ a_mem (hGM _ (Or.inr (Or.inl (Or.inl rfl)))))
      (hA _ inv_mem_regularFunctions (hGM _ (Or.inr (Or.inl (Or.inr (Or.inl rfl))))))
      (hA _ bi_mem (hGM _ (Or.inr (Or.inl (Or.inr (Or.inr rfl))))))
    obtain ⟨hcK, hci⟩ := mem_localizedIntegers_one_iff.1 hc
    have hi : IsIntegral ℤ (⟨c, hcK⟩ : K) :=
      (isIntegral_algHom_iff K.val.toRingHom.toIntAlgHom fun a b h => Subtype.ext h).1 hci
    let z : NumberField.RingOfIntegers K := (⟨⟨c, hcK⟩, hi⟩ : integralClosure ℤ K)
    exact hA (cst Φ c) (pol_le (cst_pol hc)) (hψ z)
  have hEM : ∀ y ∈ E, y ∈ M₀ := by
    have : E ≤ M₀.restrictScalars ℚ := adjoin_le_iff.2 (by
      rintro _ ⟨f, rfl⟩
      obtain ⟨f', hf', e⟩ := Subring.mem_map.1 (hreg f.2)
      rw [show f = f' from Subtype.ext e.symm]; exact hf')
    exact fun y hy => this hy
  haveI : Module.Free E L := Module.Free.of_divisionRing E L
  haveI : Module.Finite E L := hL
  let bL := Module.finBasis E L
  let B : Set ℂ_[p] := Set.range fun i => ((bL i : L) : ℂ_[p])
  haveI : Finite (G ∪ B : Set ℂ_[p]) := (hGf.union (Set.finite_range _)).to_subtype
  have hBL : ∀ y ∈ B, y ∈ L := by rintro _ ⟨i, rfl⟩; exact (bL i).2
  let ι : E →+* M₀ := E.val.toRingHom.codRestrict M₀ fun y => hEM y y.2
  have hι : (algebraMap M₀ ℂ_[p]).comp ι = algebraMap E ℂ_[p] := RingHom.ext fun _ => rfl
  haveI : Algebra.IsIntegral ℚ⟮x⟯ M₀ := Algebra.IsIntegral.of_finite _ _
  have hBint : ∀ y ∈ B, IsIntegral ℚ⟮x⟯ y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, hPm, hP⟩ := (IsIntegral.of_finite E (bL i)).map L.val
    have h2 : IsIntegral M₀ ((bL i : L) : ℂ_[p]) := ⟨P.map ι, hPm.map ι, by rw [Polynomial.eval₂_map, hι]; exact hP⟩
    exact isIntegral_trans _ h2
  refine ⟨adjoin ℚ⟮x⟯ (G ∪ B), finiteDimensional_adjoin ?_, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · rintro y (hy | hy)
    · exact (oFin_alg E x y htd hxE (hGE hy) htr).isIntegral
    · exact hBint y hy
  · have h : y ∈ (adjoin ℚ⟮x⟯ (G ∪ B)).toSubfield := hy
    rw [adjoin_toSubfield] at h
    refine (Subfield.closure_le (t := L.toSubfield)).2 ?_ h
    rintro _ (⟨r, rfl⟩ | hz | hz)
    · exact hEL _ (hFE _ r.2)
    · exact hEL _ (hGE hz)
    · exact hBL _ hz
  · have hEL' : ∀ e ∈ E, e ∈ adjoin ℚ⟮x⟯ (G ∪ B) := fun e he =>
      adjoin_le_iff.2 (Set.subset_union_left.trans (subset_adjoin _ _)) (hEM e he)
    have hBL' : ∀ i, ((bL i : L) : ℂ_[p]) ∈ adjoin ℚ⟮x⟯ (G ∪ B) := fun i => subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    have hsm : ∀ (r : E) (w : L), ((r • w : L) : ℂ_[p]) = (r : ℂ_[p]) * w := fun r w => Algebra.smul_def r (w : ℂ_[p])
    have e := congrArg (fun w : L => (w : ℂ_[p])) (bL.sum_repr ⟨y, hy⟩)
    simp only at e
    rw [← e, AddSubmonoidClass.coe_finset_sum]
    exact sum_mem fun i _ => by rw [hsm]; exact mul_mem (hEL' _ (bL.repr ⟨y, hy⟩ i).2) (hBL' i)

end MumfordTateTateForms.LU
