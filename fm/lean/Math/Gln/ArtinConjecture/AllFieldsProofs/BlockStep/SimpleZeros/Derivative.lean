import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.SimpleZeros.IwasawaDerivations
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble ArtinAllFields ArtinAllFields.EF.BlockStep₂ Iwasawa IsLocalRing
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [CA.IsCNL O] [PComplete p O] {ρ : MatRep F.G (Fin n) O} {χ : F.G →* Oˣ}

theorem smooth_add_of_galVec (large : S.Large) (deep : S.IsDeep) (pairS : IsPair S ρ χ) (good : IsGood S T ρ χ)
    {χ' : F.G →* Oˣ} (pair : IsPair T ρ χ') (zero : der χ' (xi T ρ) 1 = 0)
    {ι₀ ι₁ : Type} [Fintype ι₀] [DecidableEq ι₀] [Fintype ι₁] [DecidableEq ι₁] {ρ₀ : MatRep F.G ι₀ O}
    {ρ₁ : MatRep F.G ι₁ O} (h₀ : ρ₀.IsRep O T.set) (h₁ : ρ₁.IsRep O T.set)
    (prod : ∀ h, (ρ h).charpoly = (ρ₀ h).charpoly * (ρ₁ h).charpoly)
    {q : Marked p} (hq : q.IsDeep F.G) (hw : q.w ∉ T) (good' : IsGood S (T.add q.w) ρ χ)
    (hφ : ∃ η : ClassGroupModTorsion T →* Multiplicative (ZMod p), η (toG T (Lines.inK F.G q.φ)) ≠ 1)
    (hτ : ∃ η : ClassGroupModTorsion (T.add q.w) →* Multiplicative (ZMod p), η (toG (T.add q.w) (Lines.inK F.G q.τ)) ≠ 1)
    (e₁ : ¬ (ρ₁ (Lines.inK F.G q.φ)).charpoly.IsRoot (χ' (Lines.inK F.G q.φ) : O)) (d₁ : der χ' (xi T ρ₁) 1 ≠ 0)
    {ℓ : ι₀ → FractionRing O} (lined : MatRep.Lined O (twFrac ρ₀ χ') E T.set (T.set \ E.P) (fun _ : Fin 1 => q) (fun _ => ℓ))
    (ne : MatRep.galVec O (twFrac ρ₀ χ') T.set (T.set \ E.P) (fun _ : Fin 1 => q) (fun _ => ℓ) (Charts.sel Finset.univ) ≠ 0) :
    Smooth χ' (xi (T.add q.w) ρ) := by
  classical
  have hp0 : (p : O) = 0 := pair.char
  have hle : T ≤ T.add q.w := fun _ h => Or.inl h
  obtain ⟨π, hπ⟩ := exists_lower hle
  have lev : ∀ g : F.G, toG (T.add q.w) g = 1 → χ' g = 1 := fun g h => pair.level g (by rw [← hπ, h, map_one])
  have hout : ∀ x : ClassGroupModTorsion (T.add q.w), toG (T.add q.w) (ClassGroupModTorsion.out x) = x := fun x => Function.surjInv_eq _ x
  have key : ∀ g h : F.G, toG (T.add q.w) g = toG (T.add q.w) h → χ' g = χ' h := fun g h e => by
    have := lev (g * h⁻¹) (by rw [map_mul, map_inv, e, mul_inv_cancel])
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  let c : ClassGroupModTorsion (T.add q.w) →* Oˣ := MonoidHom.mk' (fun x => χ'⁻¹ (ClassGroupModTorsion.out x)) fun x y => by
    simp only [MonoidHom.inv_apply, ← mul_inv, ← map_mul]
    rw [key (ClassGroupModTorsion.out (x * y)) (ClassGroupModTorsion.out x * ClassGroupModTorsion.out y) (by rw [map_mul, hout, hout, hout])]
  have hcG : ∀ g : F.G, c (toG (T.add q.w) g) = χ'⁻¹ g := fun g => by
    show χ'⁻¹ (ClassGroupModTorsion.out _) = χ'⁻¹ g
    simp only [MonoidHom.inv_apply, key _ g (hout _)]
  have hcout : ∀ x, c x = χ'⁻¹ (ClassGroupModTorsion.out x) := fun _ => rfl
  have hc : ∀ x, (c x : O) - 1 ∈ maximalIdeal O := fun x => by
    rw [hcout, MonoidHom.inv_apply]
    have h1 : (χ' (ClassGroupModTorsion.out x) : O) - 1 ∈ maximalIdeal O := (mem_maximalIdeal _).2 (pair.small _)
    have e : ((χ' (ClassGroupModTorsion.out x))⁻¹ : Oˣ) - (1 : O) = -(((χ' (ClassGroupModTorsion.out x))⁻¹ : Oˣ) : O) * ((χ' (ClassGroupModTorsion.out x) : O) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
    rw [e]
    exact Ideal.mul_mem_left _ _ h1
  obtain ⟨r1, -, c1, -⟩ := exists_coords (T.add q.w)
  obtain ⟨r2, -, c2, -⟩ := exists_coords T
  obtain ⟨η₁, hη₁⟩ := hτ
  obtain ⟨η₂, hη₂⟩ := hφ
  obtain ⟨π₁, hπ₁⟩ := DerivAlg.exists_lift_char c1 η₁
  obtain ⟨π₂, hπ₂⟩ := DerivAlg.exists_lift_char c2 η₂
  have unit_of : ∀ z : ℤ_[p], PadicInt.toZMod z ≠ 0 → IsUnit z := fun z hz => by
    by_contra h
    apply hz
    have : z ∈ maximalIdeal ℤ_[p] := (mem_maximalIdeal _).2 h
    rw [← PadicInt.ker_toZMod] at this
    exact this
  have hu : IsUnit (π₁ (toG (T.add q.w) (Lines.inK F.G q.τ))).toAdd :=
    unit_of _ (by rw [hπ₁]; exact fun h => hη₁ (toAdd_eq_zero.1 h))
  have hv : IsUnit (π₂ (toG T (Lines.inK F.G q.φ))).toAdd :=
    unit_of _ (by rw [hπ₂]; exact fun h => hη₂ (toAdd_eq_zero.1 h))
  have τT : toG T (Lines.inK F.G q.τ) = 1 := by
    rw [toG_eq_one_iff]
    have : T.toCl (Lines.inK F.G q.τ) = 1 := by
      rw [Lines.inK_of_mem hq.isTau.1.2, ← cl_of_mem]
      exact System.cl_tau hq hw
    rw [this]
    exact orderOf_pos_iff.1 (by rw [orderOf_one]; exact one_pos)
  set τb := toG (T.add q.w) (Lines.inK F.G q.τ) with hτb
  set φb := toG (T.add q.w) (Lines.inK F.G q.φ) with hφb
  let A : ClassGroupModTorsion (T.add q.w) → ℤ_[p] := fun x => ↑hu.unit⁻¹ * (π₁ x).toAdd
  let B : ClassGroupModTorsion (T.add q.w) → ℤ_[p] := fun x => ↑hv.unit⁻¹ * (π₂ (π x)).toAdd
  let A' : ClassGroupModTorsion (T.add q.w) → ℤ_[p] := fun x => A x - A φb * B x
  have Amul : ∀ x y, A (x * y) = A x + A y := fun x y => by simp only [A, map_mul, toAdd_mul, mul_add]
  have Bmul : ∀ x y, B (x * y) = B x + B y := fun x y => by simp only [B, map_mul, toAdd_mul, mul_add]
  have A'mul : ∀ x y, A' (x * y) = A' x + A' y := fun x y => by simp only [A', Amul, Bmul]; ring
  have Aτ : A τb = 1 := hu.val_inv_mul
  have Bτ : B τb = 0 := by simp only [B, hτb, hπ, τT, map_one, toAdd_one, mul_zero]
  have Bφ : B φb = 1 := by simp only [B, hφb, hπ]; exact hv.val_inv_mul
  have A'τ : A' τb = 1 := by simp only [A', Aτ, Bτ, mul_zero, sub_zero]
  have A'φ : A' φb = 0 := by simp only [A', Bφ, mul_one, sub_self]
  let γ0 : ClassGroupModTorsion (T.add q.w) →* Multiplicative (Fin 1 ⊕ Fin 1 → ℤ_[p]) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (Sum.elim (fun _ => A' x) (fun _ => B x))) fun x y => by
      rw [← ofAdd_add]
      congr 1
      funext k
      rcases k with k | k <;> simp [A'mul, Bmul]
  let γ : ClassGroupModTorsion (T.add q.w) →ₜ* Multiplicative (Fin 1 ⊕ Fin 1 → ℤ_[p]) := ⟨γ0, IsFiniteZpModule.continuous (p := p) γ0⟩
  have γapp : ∀ x, (γ x).toAdd (Sum.inl 0) = A' x := fun x => rfl
  have γτ : γ τb = Multiplicative.ofAdd (Pi.single (Sum.inl 0) 1) := by
    show Multiplicative.ofAdd _ = _
    congr 1
    funext k
    rcases k with k | k <;> fin_cases k <;> simp [A'τ, Bτ]
  have γφ : γ φb = Multiplicative.ofAdd (Pi.single (Sum.inr 0) 1) := by
    show Multiplicative.ofAdd _ = _
    congr 1
    funext k
    rcases k with k | k <;> fin_cases k <;> simp [A'φ, Bφ]
  have hcAdic : AdicCont (maximalIdeal O) c := AdicCont.of_sub_one_mem (p := p) (DerivAlg.p_mem hp0) hc
  let ηX : ClassGroupModTorsion (T.add q.w) →* Multiplicative (ZMod p) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (PadicInt.toZMod (A' x))) fun x y => by
      rw [A'mul, map_add, ofAdd_add]
  obtain ⟨e, he1, he2, he3⟩ := pair.exists_eval hle
  obtain ⟨D, hD1, hD2⟩ := he3 ηX
  have hej : ∀ μ, e μ = DerivAlg.ev hp0 c hc μ := by
    have : (e : Iwasawa O (ClassGroupModTorsion (T.add q.w)) →+* O) = DerivAlg.ev hp0 c hc := by
      refine ringHom_ext (p := p) (maximalIdeal O) ?_ (fun a => ?_) (fun x => ?_)
      · refine AdicCont.of_sub_one_mem (p := p) (DerivAlg.p_mem hp0) fun x => ?_
        change e (of O x) - 1 ∈ _
        rw [← hout x, he1]
        exact hc _
      · rw [DerivAlg.ev_algebraMap]; exact e.commutes a
      · rw [DerivAlg.ev_of, ← hout x]
        show e (of O (toG _ (ClassGroupModTorsion.out x))) = _
        rw [he1, hcG]
    intro μ
    exact congrArg (fun f : Iwasawa O (ClassGroupModTorsion (T.add q.w)) →+* O => f μ) this
  have hz : ∀ z : ℤ_[p], padicIntHom p O z = ((PadicInt.toZMod z).val : O) := fun z => by
    have : CharP O p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
    rw [← padicIntHom_unique (p := p) ((ZMod.castHom (dvd_refl p) O).comp PadicInt.toZMod)]
    simp [ZMod.cast_eq_val]
  have hDof : ∀ x, D (of O x) = (c x : O) * ((PadicInt.toZMod ((γ x).toAdd (Sum.inl 0))).val : O) := by
    intro x
    rw [← hD1]
    let l₀ : ClassGroupModTorsion (T.add q.w) → O := fun g => (((ηX (toG (T.add q.w) (ClassGroupModTorsion.out g))).toAdd).val : O) * ((χ'⁻¹ (ClassGroupModTorsion.out g) : Oˣ) : O)
    have hl₀ : l₀ = (⇑(padicIntHom p O) ∘ fun g => (γ g).toAdd (Sum.inl 0)) * fun g => ((c g : Oˣ) : O) := by
      funext g
      simp only [l₀, Pi.mul_apply, Function.comp_apply, hout, hz]
      rfl
    have hL : CyclicPatchedModules.IsLetter l₀ := by
      rw [hl₀]
      exact (CyclicPatchedModules.isLetter_padicIntHom_comp (p := p) ((continuous_apply _).comp (continuous_toAdd.comp γ.continuous))).mul
        (CyclicPatchedModules.LetterLinearForms.of_adicCont hcAdic)
    calc der χ' (of O x) (fun g => (ηX (toG (T.add q.w) g)).toAdd) = CyclicPatchedModules.integ (of O x) l₀ := rfl
      _ = l₀ x := CyclicPatchedModules.IsLetter.integ_of hL x
      _ = _ := by rw [hl₀]; simp only [Pi.mul_apply, Function.comp_apply, hz]; ring
  have hDc : ∀ μ, D μ = MvPowerSeries.coeff (Finsupp.single (Sum.inl 0) 1) (DerivAlg.chart hp0 c hc γ μ) :=
    DerivAlg.derivation_eq_coeff hp0 c hc γ D (fun x y => by rw [hD2, hej, hej]) hDof
  have hsub : ∀ {U V : F.Lev}, U ≤ V → U.set ⊆ V.set := fun h _ hx => h hx
  have hSle : S ≤ T.add q.w := good.le.trans hle
  have bal := Selmer.balanced_xi (K := F.K) F.le (T.add q.w).isLevel
  have hcont :=
    (isCont_char_iff (A := Iwasawa O (ClassGroupModTorsion (T.add q.w)))
      (χ := (univChar O (ClassGroupModTorsion (T.add q.w))).comp (ClassGroupModTorsion.mk (T.add q.w)).toMonoidHom)).2 fun m => by
      obtain ⟨U, hU⟩ := ((adicCont_univChar (p := p) (ClassGroupModTorsion (T.add q.w)) (maximalIdeal O) (DerivAlg.p_mem hp0)).comp
        (ClassGroupModTorsion.mk (T.add q.w))) m
      rw [maximalIdeal_eq (p := p)]
      exact Filter.mem_of_superset U.mem_nhds_one fun g hg => hU g hg
  have rep : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (σ : MatRep F.G ι O), σ.IsRep O (T.add q.w).set →
      (σ.twistBy (toG (T.add q.w))).IsRep (Iwasawa O (ClassGroupModTorsion (T.add q.w))) (T.add q.w).set :=
    fun σ h => by
      have h2 := (h.localHom (algebraMap O (Iwasawa O (ClassGroupModTorsion (T.add q.w))))).twist_cl hcont
      have e : σ.twistBy (toG (T.add q.w)) = (σ.map (algebraMap O (Iwasawa O (ClassGroupModTorsion (T.add q.w))))).twist
          (((univChar O (ClassGroupModTorsion (T.add q.w))).comp (ClassGroupModTorsion.mk (T.add q.w)).toMonoidHom).comp
            (toCl F.G (T.add q.w).set).toMonoidHom) := by
        refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
        rw [MatRep.twistBy_apply]
        rfl
      rw [e]
      exact h2
  have hrev : ∀ g, (ρ g).charpolyRev = (ρ₀ g).charpolyRev * (ρ₁ g).charpolyRev := fun g => by
    rw [← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, ← Matrix.reverse_charpoly, prod,
      Polynomial.reverse_mul_of_domain]
  have r0 := rep ρ (pairS.rep.mono (hsub hSle))
  have r1 := rep ρ₀ (h₀.mono (hsub hle))
  have r2 := rep ρ₁ (h₁.mono (hsub hle))
  have hmul := DerivAlg.selIdeal_mulRev (K := F.K) bal r0 r1 r2 fun g => by
    rw [DerivAlg.charpolyRev_twistBy, DerivAlg.charpolyRev_twistBy, DerivAlg.charpolyRev_twistBy, hrev,
      Polynomial.map_mul, Polynomial.mul_comp]
  have hX : Associated (xi (T.add q.w) ρ) (xi (T.add q.w) ρ₀ * xi (T.add q.w) ρ₁) := by
    apply Fitting.associated_of_span_eq
    rw [← Ideal.span_singleton_mul_span_singleton]
    simp only [xi, MatRep.SelmerDeterminant]
    rw [Selmer.span_selDet F.odd bal r0, Selmer.span_selDet F.odd bal r1, Selmer.span_selDet F.odd bal r2, hmul]
  have := DerivAlg.isLocalHom_ev hp0 c hc
  let Fm : Iwasawa O (ClassGroupModTorsion (T.add q.w)) →+* MvPowerSeries (Fin 1 ⊕ Fin 1) (FractionRing O) :=
    (MvPowerSeries.map (algebraMap O (FractionRing O))).comp (DerivAlg.chart hp0 c hc γ)
  have hFm : ∀ μ, Fm μ = MvPowerSeries.map (algebraMap O (FractionRing O)) (DerivAlg.chart hp0 c hc γ μ) := fun _ => rfl
  have hP : Lines.primes F.G (fun _ : Fin 1 => q) = q.w.prime F.G := Set.iUnion_const _
  have eS : T.set ∪ Lines.primes F.G (fun _ : Fin 1 => q) = (T.add q.w).set := by rw [hP]; rfl
  have dj : Disjoint (q.w.prime F.G) E.P :=
    ((System.disjoint_prime T.isLevel.stable hw).mono_left (E.P_subset.trans T.isLevel.pPlaces_subset)).symm
  have eZ : T.set \ E.P ∪ Lines.primes F.G (fun _ : Fin 1 => q) = (T.add q.w).set \ E.P := by
    rw [hP, show (T.add q.w).set = T.set ∪ q.w.prime F.G from rfl, Set.union_sdiff_distrib, dj.sdiff_eq_left]
  have hV : (ρ₀.twistBy (toG (T.add q.w))).IsRep (Iwasawa O (ClassGroupModTorsion (T.add q.w)))
      (T.set ∪ Lines.primes F.G (fun _ : Fin 1 => q)) := by rw [eS]; exact r1
  have hF : ∀ r, MvPowerSeries.constantCoeff (Fm r) = algebraMap O (FractionRing O) (DerivAlg.ev hp0 c hc r) := by
    intro r; rw [hFm, MvPowerSeries.constantCoeff_map, DerivAlg.constantCoeff_chart]
  have hentry : ∀ (g : F.G) (i j : ι₀), Fm (ρ₀.twistBy (toG (T.add q.w)) g i j) =
      Fm (of O (toG (T.add q.w) g)) * MvPowerSeries.C (algebraMap O (FractionRing O) (ρ₀ g i j)) := by
    intro g i j
    rw [MatRep.twistBy_apply, map_mul, hFm (algebraMap O _ _), DerivAlg.chart_algebraMap, MvPowerSeries.map_C]
  have hW : ((ρ₀.twistBy (toG (T.add q.w))).map Fm).map MvPowerSeries.constantCoeff = twFrac ρ₀ χ' := by
    refine MonoidHom.ext fun g => Matrix.ext fun i j => ?_
    change MvPowerSeries.constantCoeff (Fm (ρ₀.twistBy (toG (T.add q.w)) g i j)) = _
    rw [hF, MatRep.twistBy_apply, map_mul, DerivAlg.ev_of, DerivAlg.ev_algebraMap, hcG]
    simp [twFrac, MatRep.twist, MatRep.map, mul_comm]
  have hτ' : ∀ i : Fin 1, ((ρ₀.twistBy (toG (T.add q.w))).map Fm) (Lines.inK F.G ((fun _ : Fin 1 => q) i).τ) =
      (1 + MvPowerSeries.X (Sum.inl i) : MvPowerSeries (Fin 1 ⊕ Fin 1) (FractionRing O)) • ((twFrac ρ₀ χ') (Lines.inK F.G ((fun _ : Fin 1 => q) i).τ)).map MvPowerSeries.C := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Matrix.ext fun a b => ?_
    change Fm (ρ₀.twistBy (toG (T.add q.w)) _ a b) = _
    rw [hentry, hFm, DerivAlg.chart_of_basis hp0 c hc γ _ _ γτ, hcG]
    simp [twFrac, MatRep.twist, MatRep.map]
    ring
  have hφ' : ∀ i : Fin 1, ((ρ₀.twistBy (toG (T.add q.w))).map Fm) (Lines.inK F.G ((fun _ : Fin 1 => q) i).φ) =
      (1 - MvPowerSeries.X (Sum.inr i) : MvPowerSeries (Fin 1 ⊕ Fin 1) (FractionRing O)) • ((twFrac ρ₀ χ') (Lines.inK F.G ((fun _ : Fin 1 => q) i).φ)).map MvPowerSeries.C := by
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine Matrix.ext fun a b => ?_
    change Fm (ρ₀.twistBy (toG (T.add q.w)) _ a b) = _
    rw [hentry, hFm, DerivAlg.chart_of_basis hp0 c hc γ _ _ γφ, hcG]
    simp [twFrac, MatRep.twist, MatRep.map]
    ring
  have hr : Associated (Fm (xi (T.add q.w) ρ₀)) (Fm ((ρ₀.twistBy (toG (T.add q.w))).selmerDetGenerator (Iwasawa O (ClassGroupModTorsion (T.add q.w)))
      (T.set ∪ Lines.primes F.G (fun _ : Fin 1 => q)) (T.set \ E.P ∪ Lines.primes F.G (fun _ : Fin 1 => q)))) := by
    rw [eS, eZ]
    exact Associated.refl _
  obtain ⟨u, hu⟩ := System.hasExpansion_selDet (K := F.K) lined hV Fm (DerivAlg.ev hp0 c hc) hF hW hτ' hφ' hr
  obtain ⟨h0, h1⟩ := DerivAlg.coeff_of_hasExpansion hu
  have ev0 : DerivAlg.ev hp0 c hc (xi (T.add q.w) ρ₀) = 0 := by
    rw [hF] at h0
    exact IsFractionRing.injective O (FractionRing O) (by rw [h0, map_zero])
  have D0 : D (xi (T.add q.w) ρ₀) ≠ 0 := by
    rw [hDc]
    intro h
    rw [hFm, MvPowerSeries.coeff_map, h, map_zero] at h1
    exact ne ((Units.mul_right_eq_zero u).1 h1.symm)
  obtain ⟨eT, heT1, heT2, -⟩ := pair.exists_eval (le_refl T)
  have hpush : ∀ μ, eT (push O π μ) = DerivAlg.ev hp0 c hc μ := by
    have : (eT : Iwasawa O (ClassGroupModTorsion T) →+* O).comp (push O π).toRingHom = DerivAlg.ev hp0 c hc := by
      refine ringHom_ext (p := p) (maximalIdeal O) ?_ (fun a => ?_) (fun x => ?_)
      · refine AdicCont.of_sub_one_mem (p := p) (DerivAlg.p_mem hp0) fun x => ?_
        change eT (push O π (of O x)) - 1 ∈ _
        rw [push_of, ← hout x, hπ, heT1]
        exact hc _
      · change eT (push O π (algebraMap O _ a)) = DerivAlg.ev hp0 c hc (algebraMap O _ a)
        rw [AlgHom.commutes, DerivAlg.ev_algebraMap, eT.commutes]
        rfl
      · rw [DerivAlg.ev_of, ← hout x]
        change eT (push O π (of O _)) = _
        rw [push_of, hπ, heT1, hcG]
    intro μ
    exact congrArg (fun f : Iwasawa O (ClassGroupModTorsion (T.add q.w)) →+* O => f μ) this
  have hfr : q.w.IsFrob F.G ((Lines.inK F.G q.φ : F.G) : 𝔾 p) := by
    rw [Lines.inK_of_mem hq.isFrob.1]; exact hq.isFrob
  obtain ⟨v, hv⟩ := ArtinAllFieldsProofs.MeasuresModuloTorsion.xi_add h₁ hw hfr hπ
  have eul : eT (1 - ρ₁.twistBy (toG T) (Lines.inK F.G q.φ)).det ≠ 0 := by
    rw [← AlgHom.coe_toRingHom, RingHom.map_det]
    have : (eT : Iwasawa O (ClassGroupModTorsion T) →+* O).mapMatrix (1 - ρ₁.twistBy (toG T) (Lines.inK F.G q.φ)) =
        1 - ((χ'⁻¹ (Lines.inK F.G q.φ) : Oˣ) : O) • ρ₁ (Lines.inK F.G q.φ) := by
      refine Matrix.ext fun i j => ?_
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, MatRep.twistBy_apply]
      split_ifs <;> simp [heT1]
    rw [this]
    intro h0
    apply e₁
    set φ := Lines.inK F.G q.φ
    have hu : IsUnit (χ' φ : O) := (χ' φ).isUnit
    let _ : Invertible (χ' φ : O) := hu.invertible
    have h2 := Polynomial.eval₂_reverse_mul_pow (RingHom.id O) (χ' φ : O) (ρ₁ φ).charpoly
    rw [Matrix.reverse_charpoly, System.eval₂_charpolyRev] at h2
    simp only [RingHom.coe_id, Matrix.map_id] at h2
    have e3 : (⅟(χ' φ : O)) = ((χ'⁻¹ φ : Oˣ) : O) := by
      rw [MonoidHom.inv_apply]; exact invOf_eq_right_inv (Units.mul_inv _)
    rw [e3, h0, zero_mul] at h2
    rw [Polynomial.IsRoot, ← Polynomial.eval₂_id, ← h2]
  have e1 : DerivAlg.ev hp0 c hc (xi (T.add q.w) ρ₁) ≠ 0 := by
    rw [← hpush]
    intro h
    have := congrArg eT hv
    rw [map_mul, map_mul, h, zero_mul, ← heT2 (xi T ρ₁)] at this
    exact (mul_ne_zero eul d₁) this.symm
  refine ⟨ηX, ?_⟩
  rw [hD1]
  obtain ⟨w0, hw0⟩ := hX
  have hw0u : IsUnit (DerivAlg.ev hp0 c hc (w0 : Iwasawa O (ClassGroupModTorsion (T.add q.w)))) := w0.isUnit.map _
  have evX : DerivAlg.ev hp0 c hc (xi (T.add q.w) ρ) = 0 := by
    have := congrArg (DerivAlg.ev hp0 c hc) hw0
    rw [map_mul, map_mul, ev0, zero_mul] at this
    exact hw0u.mul_left_eq_zero.1 this
  have := congrArg D hw0
  rw [hD2, hD2, hej, hej, hej, hej, evX, ev0, zero_mul, add_zero, zero_mul, add_zero] at this
  intro hD
  rw [hD, zero_mul] at this
  exact mul_ne_zero D0 e1 this.symm

end ArtinAllFieldsProofs.CharacterZeros
