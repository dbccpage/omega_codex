import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.TaylorWilesAugmentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}

theorem aug_one (i) : aug E q N (gn E q N i) = 1 := by simp [aug, gn]

theorem sub_aug (K : Ideal (DiamondGroupRing E q N)) (hK : ∀ i, gn E q N i - 1 ∈ K) (a) :
    a - algebraMap (OE E) _ (aug E q N a) ∈ K := by
  have e : Ideal.Quotient.mkₐ (OE E) K = ((Ideal.Quotient.mkₐ (OE E) K).comp
      (Algebra.ofId (OE E) (DiamondGroupRing E q N))).comp (aug E q N) := gr_ext (B := DiamondGroupRing E q N ⧸ K) fun i => by
    rw [AlgHom.comp_apply, aug_one, map_one]
    exact Ideal.Quotient.eq.2 (hK i)
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun e a)

theorem aug_quo (r : ℕ) : ∃ e : (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
      maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) ≃+* (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r),
    ∀ a, e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (aug E q N a) := by
  set K := Ideal.span (Set.range fun i => gn E q N i - 1) ⊔ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r with hK
  have hk : K = RingHom.ker ((Ideal.Quotient.mk (maximalIdealExtension₂ E (OE E) ^ r)).comp (aug E q N : DiamondGroupRing E q N →+* OE E)) := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    refine le_antisymm (sup_le (Ideal.span_le.2 ?_) ?_) fun a ha => ?_
    · rintro _ ⟨i, rfl⟩
      simp [aug_one]
    · refine (Ideal.pow_right_mono (Ideal.span_le.2 ?_) r).trans (Ideal.le_comap_pow _ r)
      rintro _ ⟨o, ho, rfl⟩
      exact Ideal.mem_comap.2 (Ideal.subset_span ⟨o, ho, (aug E q N).commutes o⟩)
    · have h1 := sub_aug (E := E) (q := q) (N := N) (Ideal.span (Set.range fun i => gn E q N i - 1))
        (fun i => Ideal.subset_span (Set.mem_range_self i)) a
      have h2 : (maximalIdealExtension₂ E (OE E) ^ r).map (algebraMap (OE E) (DiamondGroupRing E q N)) ≤ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r := by
        rw [Ideal.map_pow]
        refine Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)) r
        rintro x ⟨o, ho, e⟩
        exact Ideal.subset_span ⟨o, ho, by rw [e]; rfl⟩
      have h3 := h2 (Ideal.mem_map_of_mem (algebraMap (OE E) (DiamondGroupRing E q N)) (Ideal.mem_comap.1 ha))
      simpa using K.add_mem (Ideal.mem_sup_left h1 : _ ∈ K) (Ideal.mem_sup_right h3 : _ ∈ K)
  exact ⟨(Ideal.quotEquivOfEq hk).trans (RingHom.quotientKerEquivOfSurjective
    (Ideal.Quotient.mk_surjective.comp fun o => ⟨algebraMap _ _ o, (aug E q N).commutes o⟩)), fun _ => rfl⟩

theorem fin_lam (fd : FiniteDimensional ℚ_[l] E) (r : ℕ) : Finite (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) := by
  have h : maximalIdeal (OE E) ^ r ≤ maximalIdealExtension₂ E (OE E) ^ r :=
    Ideal.pow_right_mono (show maximalIdeal (OE E) ≤ maximalIdealExtension₂ E (OE E) from
      fun o ho => Ideal.subset_span ⟨o, mem_lam.1 ho, rfl⟩) r
  have : Finite (OE E ⧸ maximalIdeal (OE E) ^ r) := ca2.fin_pow fd (integersCompleteLocal E fd) r
  exact .of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

theorem tr_det {k : Type} [Field k] (M : Matrix (Fin 2) (Fin 2) k) (a b : k)
    (h : M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)) :
    M.trace = a + b ∧ M.det = a * b := by
  have e : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
    simp only [map_add, map_mul]; ring
  rw [e, Matrix.charpoly_fin_two] at h
  have h1 := congrArg (fun p => Polynomial.coeff p 1) h
  have h0 := congrArg (fun p => Polynomial.coeff p 0) h
  simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1
  exact ⟨by linear_combination -h1, h0⟩

theorem lam_of_mod {n m r : ℕ} (hr : r ≤ n) (h : m ≡ 1 [MOD l ^ n]) : (m : OE E) - 1 ∈ maximalIdealExtension₂ E (OE E) ^ r := by
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd.1 h)
  have h1 := congrArg (Int.cast : ℤ → OE E) ht
  push_cast at h1
  have hl : (l : OE E) ∈ maximalIdealExtension₂ E (OE E) := Ideal.subset_span ⟨l, norm_natCast_coefficientRing_lt_one, rfl⟩
  have : (m : OE E) - 1 = -((l : OE E) ^ n * t) := by rw [← h1]; ring
  rw [this]
  exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right hr (Ideal.pow_mem_pow hl n)))

theorem place (hC : G.DiscreteLogarithmsExist) {F : Fld} [NumberField F] {ρb : Rep 2 (kl l)} {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb}
    {α β a₀ : OE E} {r : ℕ} (hr : r ≤ N + 1) (hw : TameTaylorWilesSystems.Ov w P) (hl : (l : Zb) ∉ P)
    (hc : loc F P ≤ Gal (cyc (l ^ (N + 2)))) (hg : Rgl F ρb P α β) (ht : Trc ρb w a₀)
    (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) :
    (Ideal.absNorm w.asIdeal : OE E) - 1 ∈ maximalIdealExtension₂ E (OE E) ^ r ∧ rs E α ≠ rs E β ∧ rs E (α * β) = 1 ∧
      rs E a₀ = rs E (α + β) := by
  have := hw.1
  obtain ⟨φ, hφ⟩ := exists_frob F P
  have hin : φ⁻¹ ∈ loc F P := inv_mem (show φ ∈ loc F P from ⟨frob_Dec hφ, hφ.1⟩)
  have hcyc : φ⁻¹ ∈ Gal (cyc l) := mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 (hc hin) z (by
    rw [pow_succ' l (N + 1), pow_mul, hz, one_pow])
  have e1 : rs E (integralCyclotomicChar E φ⁻¹) = 1 := by rw [df4.rs_epsO_eq_modCyclotomicCharacter, modCyclotomicCharacter_one hcyc]; simp
  obtain ⟨t, d⟩ := tr_det _ _ _ (hg.2 φ hφ)
  have h1 := hd φ⁻¹ (inv_mem hφ.1)
  rw [e1, one_mul, d] at h1
  exact ⟨lam_of_mod (by omega) (hC l F w P (N + 2) hw hl hc).1, hg.1, by rw [map_mul]; exact h1,
    by rw [ht P φ hw hφ, t, map_add]⟩

theorem loc_conj {F : Fld} (hcm : CM (kp F) F) {s : G} (hs : ModularityOverCMFields.InducesComplexConjugation F s) {P : Ideal Zb} {n : ℕ}
    (h : loc F P ≤ Gal (cyc n)) : loc F (s • P) ≤ Gal (cyc n) := by
  rintro g ⟨hd, hg⟩
  have hk : Gal F ≤ Gal (kp F) := Gal_anti hcm.le
  have m1 : s⁻¹ * g * s ∈ Gal F := hcm.two _ (mul_mem (inv_mem hs.1) (hk hg)) _ hs.1
    (fun e => hs.2 (by simpa using inv_mem (mul_mem e (inv_mem hg)))) hs.2
  have m2 : s⁻¹ * g * s ∈ Dec P := by
    have h' : g • s • P = s • P := hd
    show (s⁻¹ * g * s) • P = P
    rw [mul_smul, mul_smul, h', inv_smul_smul]
  refine mem_Gal_cyc.2 fun z hz => ?_
  have h3 := mem_Gal_cyc.1 (h ⟨m2, m1⟩) (s⁻¹ z) (by rw [← map_pow, hz, map_one])
  have h4 := congrArg s h3
  simpa [AlgEquiv.mul_apply] using h4

theorem exists_conjugation_of_base {F : Fld} (hb : ModularityOverCMFields.IsAdmissibleCMField F) : ∃ s, ModularityOverCMFields.InducesComplexConjugation F s := by
  obtain ⟨c, hc⟩ := mh1.exists_conj
  refine ⟨c, mem_Gal.2 fun x hx => ?_, hb.1.1.cx c hc⟩
  exact (IntermediateField.mem_fixedField_iff _ _).1 hx.2 c (Subgroup.subset_closure hc)
end DerivedPatching.TaylorWilesAugmentation
end
end
section

open scoped Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching.TaylorWilesAugmentation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ}

theorem residualSystemMaximalIdeal_eq_comap_augmentation {I : Type} (a : I → OE E) : residualSystemMaximalIdeal (aug E q N).toRingHom a =
    (residualSystemMaximalIdeal (RingHom.id (OE E)) a).comap (map (aug E q N).toRingHom) := by
  unfold residualSystemMaximalIdeal
  rw [RingHom.comap_ker]
  congr 1
  refine MvPolynomial.ringHom_ext (fun o => by simp) fun w => by simp

theorem augmentation_compatibility {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)} {I : Set (TameTaylorWilesSystems.Pl F)} {ρb : Rep 2 (kl l)}
    {Q : TaylorWilesData F E q} {c a} (ch : Q.Ch N D I ρb 1 c a) (w) (hw : w ∈ Q.lev D) (y : TameTaylorWilesSystems.Fv w) :
    (aug E q N).toRingHom (c w y) = (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E) w y := by
  simp only [TaylorWilesData.lev, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hw
  rcases hw with (hw | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · rw [ch.atU w hw y]; exact (aug E q N).commutes _
  · obtain ⟨n, hn⟩ := ch.atQ i y
    simp [hn, aug]
  · rw [ch.atC i y]; simp
theorem aug_add (r : ℕ) : ∃ u : (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
      maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) ≃+ (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r),
    ∀ (s : DiamondGroupRing E q N) x, u (s • x) = (aug E q N).toRingHom s • u x := by
  obtain ⟨u, hu⟩ := aug_quo (E := E) (q := q) (N := N) r
  refine ⟨u.toAddEquiv, fun s x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : s • Ideal.Quotient.mk (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
    maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r) b = Ideal.Quotient.mk _ (s * b) := rfl
  rw [h1]
  show u _ = _ • u _
  rw [hu, hu, map_mul]; rfl
theorem primaryPart_equiv_augmentation (hB : B.BCh) {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)} {I : Set (TameTaylorWilesSystems.Pl F)} {ρb : Rep 2 (kl l)}
    {Q : TaylorWilesData F E q} {c a ϖ} (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) c I ϖ) (Y₁ : PGL2IwahoriSystem (OE E) (Q.lev D) 1 I ϖ) (j r : ℕ)
    (tm : Tm (Q.lev D) c ϖ) (ch : Q.Ch N D I ρb 1 c a) :
    ∃ e : PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
      maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y₁.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
      ∀ (f : MvPolynomial I (DiamondGroupRing E q N)) x, e (f • x) = map (aug E q N).toRingHom f • e x := by
  obtain ⟨u, hu'⟩ := aug_add (E := E) (q := q) (N := N) r
  have hs : Function.Surjective (aug E q N).toRingHom := fun o => ⟨algebraMap _ _ o, (aug E q N).commutes o⟩
  exact exists_primary_addEquiv_of_comap hB (aug E q N).toRingHom hs Y Y₁ u j tm (tame_one_of_uniformizer _ tm.2)
    (fun w hw y _ => augmentation_compatibility ch w hw y) hu' (residualSystemMaximalIdeal_eq_comap_augmentation a)
theorem comp_eq {A B C R R' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [SMul R A] [SMul R' B]
    [SMul R' C] (e₁ : A ≃+ B) (e₂ : B ≃+ C) (g : R' → R) (ψ : R → R') {p : R' → Prop}
    (k₁ : ∀ f x, e₁ (f • x) = ψ f • e₁ x) (k₂ : ∀ f, p f → ∀ x, e₂ (f • x) = f • e₂ x)
    (h : ∀ f, ψ (g f) = f) (f : R') (hf : p f) (x : A) : (e₁.trans e₂) (g f • x) = f • (e₁.trans e₂) x := by
  simp only [AddEquiv.trans_apply, k₁, h, k₂ f hf]

theorem map_aug {I : Type} (f : MvPolynomial I (OE E)) :
    map (aug E q N).toRingHom (map (algebraMap (OE E) (DiamondGroupRing E q N)) f) = f := by
  rw [map_map]
  convert map_id f
  exact RingHom.ext (aug E q N).commutes

theorem primaryPart_equiv_level_lowering (hl : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) (hC : G.DiscreteLogarithmsExist) {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}
    {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} {r : ℕ} {Q : TaylorWilesData F E q} {ρb : Rep 2 (kl l)} {c} {a₀ a : I → OE E}
    (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y₁ : PGL2IwahoriSystem (OE E) (Q.lev D) 1 I ϖ) (j : ℕ) (fd : FiniteDimensional ℚ_[l] E)
    (hb : ModularityOverCMFields.IsAdmissibleCMField F) (hL : Lrg 5 l F) (hr : r ≤ N + 1) (hI : ∀ w ∈ I, w ∉ D ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P)
    (ok : Q.Ok I ρb N) (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w)) (ch : Q.Ch N D I ρb 1 c a)
    (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) (ht : ∀ w : I, Trc ρb w.1 (a₀ w)) :
    ∃ e : PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a) (Y₁.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j) ≃+
        PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
      ∀ f ∈ supported (OE E) {w : I | w.1 ∈ Q.off I}, ∀ x, e (f • x) = f • e x := by
  obtain ⟨s, hs⟩ := exists_conjugation_of_base hb
  let V : Finset I := Finset.univ.image (fun i => (⟨Q.w i, (ok.mem i).1⟩ : I)) ∪
    Finset.univ.image (fun i => (⟨Q.w' i, (ok.mem i).2⟩ : I))
  have dV : Q.lev D = D ∪ V.image Subtype.val := by
    simp only [TaylorWilesData.lev, V, Finset.image_union, Finset.image_image, Finset.union_assoc]
    rfl
  have hV : ∀ w : I, w ∉ V → w.1 ∈ Q.off I := fun w hw => ⟨w.2, fun i =>
    ⟨fun e => hw (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext e.symm⟩)),
     fun e => hw (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext e.symm⟩))⟩⟩
  have hV' : ∀ w : I, w.1 ∈ Q.off I → w ∉ V := fun w hw hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact (hw.2 i).1 rfl
    · exact (hw.2 i).2 rfl
  obtain ⟨e₂, k₂⟩ := chain hl hS hB (maximalIdealExtension₂ E (OE E) ^ r) j fd hb hL hu (fin_lam fd r) V _ dV a₀ a Y₀ Y₁
    (fun v hv => by
      rcases Finset.mem_union.1 hv with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      · obtain ⟨x1, x2, x3, x4⟩ := place hC hr (ok.ov i) ((hI _ (ok.mem i).1).2 _ (ok.ov i)) (ok.cyc i)
          (ok.reg i) (ht ⟨Q.w i, (ok.mem i).1⟩) hd
        rw [(ch.eig _ i).1 rfl]
        exact ⟨(hI _ (ok.mem i).1).1, x1, Q.β i, x2, x3, x4⟩
      · obtain ⟨x1, x2, x3, x4⟩ := place hC hr (ok.ov' i s hs) ((hI _ (ok.mem i).2).2 _ (ok.ov' i s hs))
          (loc_conj hb.1.1 hs (ok.cyc i)) (ok.reg' i s hs) (ht ⟨Q.w' i, (ok.mem i).2⟩) hd
        rw [(ch.eig _ i).2 rfl]
        exact ⟨(hI _ (ok.mem i).2).1, x1, Q.β' i, x2, x3, x4⟩)
    (fun w hw => by
      obtain ⟨P, hP⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
      have := hP.1
      obtain ⟨φ, hφ⟩ := exists_frob F P
      rw [ht w P φ hP hφ, ch.tr w (hV w hw) P φ hP hφ])
  exact ⟨e₂, fun f hf x => k₂ f (supported_mono (R := OE E) (s := {w : I | w.1 ∈ Q.off I}) (t := (V : Set I)ᶜ)
    (fun w hw => hV' w hw) hf) x⟩
set_option maxHeartbeats 1600000 in
theorem primaryPart_equiv_groupRing_base_level (hl : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) (hC : G.DiscreteLogarithmsExist) {F : Fld} [NumberField F] {D : Finset (TameTaylorWilesSystems.Pl F)}
    {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} {r : ℕ} {Q : TaylorWilesData F E q} {ρb : Rep 2 (kl l)} {c} {a₀ a : I → OE E}
    (Y₀ : PGL2IwahoriSystem (OE E) D 1 I ϖ) (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) c I ϖ) (j : ℕ) (fd : FiniteDimensional ℚ_[l] E)
    (hb : ModularityOverCMFields.IsAdmissibleCMField F) (hL : Lrg 5 l F) (hr : r ≤ N + 1) (hI : ∀ w ∈ I, w ∉ D ∧ ∀ P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P)
    (ok : Q.Ok I ρb N) (tm : Tm (Q.lev D) c ϖ) (ch : Q.Ch N D I ρb 1 c a)
    (hd : ∀ g ∈ Gal F, rs E (integralCyclotomicChar E g) * (ρb g).val.det = 1) (ht : ∀ w : I, Trc ρb w.1 (a₀ w)) :
    ∃ e : PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ (Ideal.span (Set.range fun i => gn E q N i - 1) ⊔
        maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r)) j) ≃+ PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j),
      ∀ f ∈ supported (OE E) {w : I | w.1 ∈ Q.off I}, ∀ x, e (map (algebraMap (OE E) (DiamondGroupRing E q N)) f • x) = f • e x := by
  obtain ⟨Y₁⟩ := hS F (OE E) (Q.lev D) 1 I ϖ (tame_one_of_uniformizer _ tm.2)
  obtain ⟨e₁, k₁⟩ := primaryPart_equiv_augmentation hB Y Y₁ j r tm ch
  obtain ⟨e₂, k₂⟩ := primaryPart_equiv_level_lowering hl hS hB hC Y₀ Y₁ j fd hb hL hr hI ok tm.2 ch hd ht
  exact ⟨e₁.trans e₂, fun f hf x => comp_eq e₁ e₂ _ _ k₁ k₂ map_aug f hf x⟩
end DerivedPatching.TaylorWilesAugmentation

open DerivedPatching DerivedPatching.TaylorWilesAugmentation in
theorem DerivedPatching.B.level_lowering_holds (hl : A1l) (hS : PGLTwoSystemExists) (hB : B.BCh) (hC : G.DiscreteLogarithmsExist) : B.Low :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y₀ Y j fd hb hL hr hI ok tm ch hd ht =>
    primaryPart_equiv_groupRing_base_level hl hS hB hC Y₀ Y j fd hb hL hr hI ok tm ch hd ht

end
end
