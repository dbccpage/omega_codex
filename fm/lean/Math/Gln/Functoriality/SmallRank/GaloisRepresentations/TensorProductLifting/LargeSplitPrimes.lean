import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.UnipotentTensorKernel
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1

theorem exists_large_prime_split_completely (K : Fld) (fK : FiniteDimensional ℚ K) (C : ℕ) :
    ∃ l : ℕ, l.Prime ∧ C < l ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K := by
  obtain ⟨N, hNf, hKN, hN⟩ := CharactersWithLocalConditions.exists_normal K
  have := hNf
  obtain ⟨P, hP, hB, hD⟩ := TameTaylorWilesSystems.UnitaryFormTowers.split_place N ((Finset.range (C + 1)).filter Nat.Prime) (by simp)
  have := hP
  obtain ⟨l, hl, hlP⟩ := CharactersWithLocalConditions.exists_prime_under P
  refine ⟨l, hl, ?_, fun Q hQ hlQ x hx => ?_⟩
  · by_contra c
    exact hB l (by simp [hl]; omega) hlP
  · obtain ⟨g, rfl⟩ := same_bot hl hP hQ hlP hlQ
    have h1 : g⁻¹ * x * g ∈ Gal N := hD (mem_Dec_smul.1 hx)
    have h2 := hN g (g⁻¹ * x * g) h1
    exact Gal_anti hKN (by simpa [mul_assoc] using h2)

lemma off_prime {B : Finset ℕ} {P : Ideal Zb} (h : ¬ Off B P) : ∃ p ∈ B, p.Prime ∧ (p : Zb) ∈ P := by
  simpa [Off] using h

lemma not_mem_of_big {B : Finset ℕ} {P : Ideal Zb} (hP : P.IsMaximal) (h : ¬ Off B P) {l : ℕ} (hl : l.Prime)
    (big : B.sup id < l) : (l : Zb) ∉ P := fun a => by
  obtain ⟨p, pB, pp, pP⟩ := off_prime h
  obtain rfl : p = l := prime_unique hP.ne_top pp hl pP a
  have : p ≤ B.sup id := Finset.le_sup (f := id) pB
  omega

lemma nat_mem_under (K : Fld) [NumberField K] (P : Ideal Zb) (p : ℕ) (h : (p : Zb) ∈ P) :
    (p : 𝓞 K) ∈ P.under (𝓞 K) := by
  rw [Ideal.under_def, Ideal.mem_comap]
  simpa using h

theorem exists_placeNorm_bound (K : Fld) [NumberField K] (B : Finset ℕ) :
    ∃ Q : ℕ, ∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → GaloisComparison.qq K P ≤ Q := by
  refine ⟨∑ p ∈ B, Ideal.absNorm (Ideal.span {(p : 𝓞 K)}), fun P hP h => ?_⟩
  obtain ⟨p, pB, pp, pP⟩ := off_prime h
  have le : Ideal.span {(p : 𝓞 K)} ≤ P.under (𝓞 K) :=
    (Ideal.span_singleton_le_iff_mem _).2 (nat_mem_under K P p pP)
  have d := Ideal.absNorm_dvd_absNorm_of_le le
  have n0 : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact_mod_cast pp.ne_zero
  have e : GaloisComparison.qq K P = Ideal.absNorm (P.under (𝓞 K)) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  rw [e]
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) d).trans
    (Finset.single_le_sum (f := fun p : ℕ => Ideal.absNorm (Ideal.span {(p : 𝓞 K)})) (fun _ _ => Nat.zero_le _) pB)

theorem le_placeNorm_of_mem (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) {l : ℕ} [hl : Fact l.Prime]
    (h : (l : Zb) ∈ P) : l ≤ GaloisComparison.qq K P := by
  have q2 : 2 ≤ GaloisComparison.qq K P := TensorProductLifting.ST.two_le_residueCard_of_isMaximal inferInstance hP
  have fin : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Nat.finite_of_card_ne_zero (by
    change GaloisComparison.qq K P ≠ 0; omega)
  have : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  let _ := Ideal.Quotient.field (P.under (𝓞 K))
  have z : ((l : ℕ) : 𝓞 K ⧸ P.under (𝓞 K)) = 0 := by
    have := Ideal.Quotient.eq_zero_iff_mem.2 (nat_mem_under K P l h)
    simpa using this
  have c : CharP (𝓞 K ⧸ P.under (𝓞 K)) l := (CharP.charP_iff_prime_eq_zero hl.out).2 z
  have i : Function.Injective (ZMod.castHom (dvd_refl l) (𝓞 K ⧸ P.under (𝓞 K))) := RingHom.injective _
  have := Nat.card_le_card_of_injective _ i
  rwa [Nat.card_zmod] at this

variable {K K' K'' : Fld} {n u l : ℕ} {P : Ideal Zb} {D U : Set (Ideal Zb)}

lemma keep_tr (h : K ≤ K') (a : loc K P ≤ Gal K') (b : loc K' P ≤ Gal K'') : loc K P ≤ Gal K'' :=
  fun x hx => b ⟨hx.1, a hx⟩

lemma keep_of_le (h : K ≤ K') (a : loc K' P ≤ Gal K'') : loc K P ≤ Gal K' → loc K P ≤ Gal K'' :=
  fun s => keep_tr h s a

section up
variable [NumberField K] [NumberField K'] {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} {e : ℕ} {ϑ : G → ℂˣ}

theorem isDepthZeroSupercuspidalType_baseChange (hUp : PolarisedDeformation.K.Up) (hK : Fd K) (t : FieldTower₃ K K') (u₁ : π.Unitary) (u₂ : π'.Unitary) (b : IsWeakBaseChangeOf π π')
    (hP : P.IsMaximal) (s : loc K P ≤ Gal K') (h : IsDepthZeroSupercuspidalType π P e ϑ) : IsDepthZeroSupercuspidalType π' P e ϑ := by
  have le := mh1.le_of_fieldTower₃ t
  have e1 := mh1.inertia_inf_gal_eq_of_decomposition_le le s
  have e2 := mh1.residueCard_eq_of_split₂ le hP s
  have c := (hUp n K K' π π' hK t u₁ u₂ b).2.2.2.2.2.2 P
  have tm : Tm K' P e ϑ := by
    have := h.1
    unfold Tm at this ⊢
    rwa [e1]
  exact (c.2.2.2.2.2.2.2.1 e ϑ h).1 tm (by rw [e2]; exact h.2.2.1)

theorem ty1_up (hUp : PolarisedDeformation.K.Up) (hK : Fd K) (t : FieldTower₃ K K') (u₁ : π.Unitary) (u₂ : π'.Unitary) (b : IsWeakBaseChangeOf π π')
    (hP : P.IsMaximal) (s : loc K P ≤ Gal K') (h : HasLargePrimeOrderType π l P) : HasLargePrimeOrderType π' l P := by
  obtain ⟨e, ϑ, a, b', c, d⟩ := h
  exact ⟨e, ϑ, a, b', c, isDepthZeroSupercuspidalType_baseChange hUp hK t u₁ u₂ b hP s d⟩

theorem sph_up (hUp : PolarisedDeformation.K.Up) (hK : Fd K) (t : FieldTower₃ K K') (u₁ : π.Unitary) (u₂ : π'.Unitary) (b : IsWeakBaseChangeOf π π')
    (h : Sph π P) : Sph π' P := ((hUp n K K' π π' hK t u₁ u₂ b).2.2.2.2.2.2 P).2.1 h

theorem isTypedIwahoriForm_baseChange (hUp : PolarisedDeformation.K.Up) (hK : Fd K) (t : FieldTower₃ K K') (u₁ : π.Unitary) (u₂ : π'.Unitary) (b : IsWeakBaseChangeOf π π')
    (dm : ∀ P ∈ D, P.IsMaximal) (s : ∀ P ∈ D, loc K P ≤ Gal K') (h : IsTypedIwahoriForm π u l D U) : IsTypedIwahoriForm π' u l D U := by
  have c := hUp n K K' π π' hK t u₁ u₂ b
  refine ⟨c.2.2.2.2.1 h.rg, (c.2.2.2.2.2.1 u).1 h.ap, fun P hP => ty1_up hUp hK t u₁ u₂ b (dm P hP) (s P hP) (h.ty P hP),
    fun P hP a b' => sph_up hUp hK t u₁ u₂ b (h.sph P hP a b'), fun P hP => (c.2.2.2.2.2.2 P).2.2.1 (h.iwa P hP)⟩

theorem degreeSet_up {m : ℕ} (hK : Fd K) (hK' : Fd K') (le : K ≤ K') (s : ∀ P ∈ D, loc K P ≤ Gal K') (d : IsDivisionPlaceSet l m K D) :
    IsDivisionPlaceSet l m K' D := by
  refine ⟨⟨d.1.max, fun P hP => mh1.spl_mono hK.1 hK'.1 le (d.1.spl P hP), d.1.ne, d.1.fin,
    fun P hP g hg => d.1.inv P hP g (Gal_anti (mh1.maximalReal_mono le) hg)⟩, d.2.1, fun P hP => ?_⟩
  rw [mh1.residueCard_eq_of_split₂ le (d.1.max P hP) (s P hP)]
  exact d.2.2 P hP

end up

lemma ty1_ne {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {N : ℕ} (h : HasLargePrimeOrderType π 1 P) (d : n ∣ N)
    (c : ¬ GaloisComparison.qq K P ^ N ≡ 1 [MOD l]) : HasLargePrimeOrderType π l P := by
  obtain ⟨e, ϑ, a, b, -, t⟩ := h
  refine ⟨e, ϑ, a, b, ?_, t⟩
  rintro rfl
  have o : ((GaloisComparison.qq K P : ZMod e)) ^ N = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, t.2.2.1]; exact d
  exact c ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by push_cast; exact o))

theorem typedForm_l {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {N : ℕ} (h : IsTypedIwahoriForm π u 1 D U) (d : n ∣ N)
    (c : ∀ P ∈ D, ¬ GaloisComparison.qq K P ^ N ≡ 1 [MOD l]) : IsTypedIwahoriForm π u l D U :=
  ⟨h.rg, h.ap, fun P hP => ty1_ne (h.ty P hP) d (c P hP), h.sph, h.iwa⟩

theorem baseChange_trans_of_attached {K K' K'' : Fld} [NumberField K] [NumberField K'] [NumberField K''] (hAt : PolarisedDeformation.K.At) [Fact l.Prime] {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol l)} {π : Cusp K (Fin n)} {π₁ : Cusp K' (Fin n)} {π₂ : Cusp K'' (Fin n)} (n0 : 0 < n)
    (u : π.Unitary) (u₁ : π₁.Unitary) (att : IsAttachedIntegerExponent π ι e R) (h : K ≤ K') (h' : K' ≤ K'') (a : IsWeakBaseChangeOf π π₁) (b : IsWeakBaseChangeOf π₁ π₂) :
    IsWeakBaseChangeOf π π₂ := by
  have a1 := ((hAt l n K ι π e R n0 u att).1 K' π₁ h).1 a
  have a2 := ((hAt l n K' ι π₁ e R n0 u₁ a1).1 K'' π₂ h').1 b
  exact ((hAt l n K ι π e R n0 u att).1 K'' π₂ (h.trans h')).2 a2

end mm1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1

structure Hy : Prop where
  transferHypothesis₂ : M.Trn
  hs : M.HarrisStepTensorProduct
  htw : M.Htw
  auxLiftingHypothesis : M.Pde
  core : M.Core
  p92 : H.ResidualImageDichotomy
  irrT : H.IrreducibleOverCyclotomic
  imUp : H.ImUp
  fl : PolarisedDeformation.K.Fl
  att : PolarisedDeformation.K.At
  baseChangeSupercuspidal₂ : PolarisedDeformation.K.BaseChangeSupercuspidalSplit
  up : PolarisedDeformation.K.Up
  lo : PolarisedDeformation.K.Lo
  gt : PolarisedDeformation.K.InertialTypeCompatibility
  kill : PolarisedDeformation.K.Kill
  lg : PolarisedDeformation.K.WeakTensorLocalConsequences
  cong1 : IwahoriTamePrincipalCongruence
  w2 : W2
  gal : GaloisRepresentationAtSplitPlace

theorem enlarge2 (hFl : PolarisedDeformation.K.Fl) {K X N : Fld} (hK : Fd K) (fX : FiniteDimensional ℚ X) (gX : GalOver (kp K) X)
    (fN : FiniteDimensional ℚ N) (gN : GalOver ⊥ N) {S Z : Set (Ideal Zb)} {B : Finset ℕ}
    (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P) (hZ : ∀ P ∈ Z, P.IsMaximal ∧ ¬ Off B P)
    (inv : ∀ P ∈ S, ∀ g ∈ Gal (kp K), g • P ∈ S) :
    ∃ K₁, FieldTower₃ K K₁ ∧ Fd K₁ ∧ LinearlyDisjointFromGalois (kp K) (kp K₁) X ∧ LinearlyDisjointFromGalois K K₁ X ∧
      (∀ P ∈ S, Spl K₁ P ∧ loc K₁ P = loc K P) ∧ ∀ P ∈ Z, P ∉ S → loc K₁ P ≤ Gal N := by
  obtain ⟨T, r, t, c⟩ := mh1.reps_of hFl hK.1.tr.1 (S := S ∪ Z) (B := B) (fun P hP => hP.elim (hS P) (hZ P))
  obtain ⟨K₁, h1, h2, h3, h4, h5⟩ := hFl.1 K X T (fun P => if P ∈ S then ⊥ else N) hK fX gX r
    (fun P _ => by
      by_cases hP : P ∈ S
      · rw [if_pos hP]; exact ⟨inferInstance, fun g _ h _ => Gal_bot _⟩
      · rw [if_neg hP]; exact ⟨fN, fun g _ h hh => gN.2 g (Gal_bot g) h hh.2⟩)
  refine ⟨K₁, h1, h2, h3, h4, fun P hP => ?_, fun P hP nS => ?_⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c P (Or.inl hP))
    have QS : Q ∈ S := by simpa using inv _ hP g⁻¹ (inv_mem hg)
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    simp only [QS, if_true] at b
    refine ⟨a, Subgroup.ext fun x => ?_⟩
    rw [mh1.loc_smul hK.1 hg]
    have := b (g⁻¹ * x * g)
    simp only [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
    exact this.trans ⟨fun h => h.1, fun h => ⟨h, Gal_bot _⟩⟩
  · obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out (c P (Or.inr hP))
    have QS : Q ∉ S := fun h => nS (inv Q h g hg)
    obtain ⟨a, b⟩ := h5 Q hQ g hg
    simp only [QS, if_false] at b
    intro x hx
    have h1 := (b (g⁻¹ * x * g)).1 (by simpa [mul_assoc] using hx)
    have h2 := gN.2 g (Gal_bot g) _ h1.2
    simpa [mul_assoc] using h2

lemma galOver_sup {N N' : Fld} (h : GalOver ⊥ N) (h' : GalOver ⊥ N') : GalOver ⊥ (N ⊔ N') :=
  ⟨bot_le, fun g hg x hx => mem_Gal_sup.2 ⟨h.2 g hg x (mem_Gal_sup.1 hx).1, h'.2 g hg x (mem_Gal_sup.1 hx).2⟩⟩

lemma galOver_cyc (n : ℕ) : GalOver ⊥ (cyc n) :=
  ⟨bot_le, fun g _ x hx => mem_Gal_cyc.2 fun z hz => by
    have e := mem_Gal_cyc.1 hx (g.symm z) (by rw [← map_pow, hz, map_one])
    show g (x (g.symm z)) = z
    rw [e, AlgEquiv.apply_symm_apply]⟩

section iso
variable {m n : ℕ} {H H' : Subgroup G}

lemma iso_symm {A : Type} [CommRing A] {r r' : Rep n A} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

lemma iso_trans {A : Type} [CommRing A] {r r' r'' : Rep n A} (h : Iso H r r') (h' : Iso H r' r'') : Iso H r r'' := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [hY g hg, hX g hg]; group⟩

lemma iso_mono {A : Type} [CommRing A] {r r' : Rep n A} (le : H' ≤ H) (h : Iso H r r') : Iso H' r r' := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => hX g (le hg)⟩

lemma irr_mono {A : Type} [Field A] {r : Rep n A} (le : H' ≤ H) (h : Irr H' r) : Irr H r :=
  fun V hV => h V fun g hg => hV g (le hg)

theorem irr_iso {A : Type} [Field A] {r r' : Rep n A} (h : Iso H r r') (i : Irr H r) : Irr H r' := by
  obtain ⟨X, hX⟩ := h
  intro V hV
  have key : ∀ v, X.val *ᵥ ((X⁻¹ : GL (Fin n) A).val *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  let W := V.comap (Matrix.mulVecLin X.val)
  have hW : ∀ g ∈ H, ∀ v ∈ W, (r g).val *ᵥ v ∈ W := fun g hg v hv => by
    have := hV g hg _ hv
    rw [hX g hg] at this
    have e : (X * r g * X⁻¹).val *ᵥ (Matrix.mulVecLin X.val v) = X.val *ᵥ ((r g).val *ᵥ v) := by
      simp only [Matrix.mulVecLin_apply, Units.val_mul, Matrix.mulVec_mulVec, mul_assoc, Units.inv_mul, mul_one]
    rw [e] at this
    exact Submodule.mem_comap.2 (by rw [Matrix.mulVecLin_apply]; exact this)
  rcases i W hW with e | e
  · left
    rw [eq_bot_iff]
    intro v hv
    have h1 : (X⁻¹ : GL (Fin n) A).val *ᵥ v ∈ W := Submodule.mem_comap.2 (by rw [Matrix.mulVecLin_apply, key]; exact hv)
    rw [e, Submodule.mem_bot] at h1
    rw [Submodule.mem_bot, ← key v, h1, Matrix.mulVec_zero]
  · right
    rw [eq_top_iff]
    intro v _
    have h1 : (X⁻¹ : GL (Fin n) A).val *ᵥ v ∈ W := by rw [e]; trivial
    have h2 := Submodule.mem_comap.1 h1
    rwa [Matrix.mulVecLin_apply, key] at h2

variable {l : ℕ} [Fact l.Prime]

lemma iso_red {R R' : Rep n (Ol l)} {X : GL (Fin n) (Ol l)} (h : ∀ g ∈ H, R' g = cj X R g) :
    Iso H (red R) (red R') :=
  ⟨Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol l)) X, fun g hg => by
    simp only [red, h g hg, cj, map_mul, map_inv]⟩

lemma image_iso {ρ ρ' : Rep n (kl l)} {X : GL (Fin n) (kl l)} {S : Set G} (h : ∀ g ∈ S, ρ' g = X * ρ g * X⁻¹) :
    ρ' '' S = (fun x => X * x * X⁻¹) '' (ρ '' S) := by
  rw [Set.image_image]; exact Set.image_congr h

theorem bigS_image_conj {S : Set (GL (Fin n) (kl l))} (Y : GL (Fin n) (kl l)) (b : TameTaylorWilesSystems.IsBigSimpleModCentre S) :
    TameTaylorWilesSystems.IsBigSimpleModCentre ((fun x => Y * x * Y⁻¹) '' S) := by
  obtain ⟨f, F', N₀, H, H₁, X, a, b, c, d, e, fH, g, hh, i, j, k⟩ := b
  refine ⟨f, F', N₀, H.map (MulAut.conj Y).toMonoidHom, H₁, X * Y⁻¹, a, b, c, ?_, ?_, ?_, g, hh, i, j, k⟩
  · rw [Subgroup.coe_map, d]; rfl
  · rw [e, Subgroup.map_map]; congr 1; ext x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group
  · exact Finite.of_equiv _ (Subgroup.equivMapOfInjective H _ (MulAut.conj Y).injective).toEquiv

theorem imageBigOrPrimeToEll_of_iso₂ {K : Fld} {ρ ρ' : Rep n (kl l)} (h : Iso (Gal K) ρ ρ') (i : ImageBigOrPrimeToEll K ρ) : ImageBigOrPrimeToEll K ρ' := by
  obtain ⟨X, hX⟩ := h
  rcases i with b | ⟨U, fU, dU, mU⟩
  · left; rw [image_iso (fun g hg => hX g hg.1)]; exact bigS_image_conj X b
  · right
    refine ⟨U.map (MulAut.conj X).toMonoidHom, ?_, ?_, fun g hg => ?_⟩
    · exact Finite.of_equiv _ (Subgroup.equivMapOfInjective U _ (MulAut.conj X).injective).toEquiv
    · rwa [← Nat.card_congr (Subgroup.equivMapOfInjective U _ (MulAut.conj X).injective).toEquiv]
    · rw [hX g hg]; exact ⟨ρ g, mU g hg, rfl⟩

theorem ims_of_iso_red {K : Fld} {c m' : ℕ} {r s : Rep m (Ol l)} {r' s' : Rep m' (Ol l)} (a : Iso (Gal K) (red r) (red s))
    (b : Iso (Gal K) (red r') (red s')) (h : Ims c K r r') : Ims c K s s' := by
  obtain ⟨i1, i2, i3, i4⟩ := h
  have t : Iso (Gal K) (red (tn r r')) (red (tn s s')) := by
    rw [show red (tn r r') = tn (red r) (red r') from funext (mt1.red_tensor r r'),
      show red (tn s s') = tn (red s) (red s') from funext (mt1.red_tensor s s')]
    exact kf.iso_tensorRep a b
  refine ⟨imageBigOrPrimeToEll_of_iso₂ a i1, imageBigOrPrimeToEll_of_iso₂ b i2, irr_iso (iso_mono inf_le_left t) i3, fun hc => ?_⟩
  obtain ⟨X, hX⟩ := a
  obtain ⟨Y, hY⟩ := b
  refine ⟨?_, ?_⟩
  · rw [image_iso (fun g hg => hX g hg.1)]; exact bigS_image_conj X (i4 hc).1
  · rw [image_iso (fun g hg => hY g hg.1)]; exact bigS_image_conj Y (i4 hc).2
end iso

end mm1
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace mm1
variable {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {n u m : ℕ} {D U : Set (Ideal Zb)} {P : Ideal Zb}

lemma lo_sc (hLo : PolarisedDeformation.K.Lo) {l' : ℕ} {π : Cusp K (Fin n)} (rg : Rg π) (h : HasLargePrimeOrderType π l' P) : IsSupercuspidalAt₂ π P := by
  obtain ⟨e, ϑ, -, -, -, t⟩ := h
  exact (hLo n K π P (by have := rg.one; omega) rg.fd rg.conjSelfDual₂.1).2.2.2.2.2.2.2.2.1 e ϑ t

theorem rep_of (hy : Hy) (ι : Ql l ≃+* ℂ) {π : Cusp K (Fin n)} (fm : IsTypedIwahoriForm π u l D U) (dg : IsDivisionPlaceSet l m K D)
    (sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P) :
    ∃ R : Rep n (Ol l), IsAttachedIntegerExponent π ι (hf n) R ∧ AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) := by
  obtain ⟨P, hP, -, -, -, -, -⟩ := dg.2.1
  obtain ⟨R, a, b, -⟩ := hy.gal l n K ι π P fm.rg (Or.inr sp) (dg.1.spl P hP) (lo_sc hy.lo fm.rg (fm.ty P hP))
    (dg.1.ne P hP)
  exact ⟨R, a, b⟩

theorem exists_galois_type_large_split (hy : Hy) {ι : Ql l ≃+* ℂ} {π : Cusp K (Fin n)} {R : Rep n (Ol l)} (fm : IsTypedIwahoriForm π u l D U) (dg : IsDivisionPlaceSet l m K D)
    (att : IsAttachedIntegerExponent π ι (hf n) R) (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R)) (hP : P ∈ D) : ∃ e, TyG ι K P R e := by
  obtain ⟨e, ϑ, pe, J, el, t⟩ := fm.ty P hP
  have mx := dg.1.max P hP
  obtain ⟨P', hP', -, f⟩ := mh1.two_far dg.2.1 mx
  have g := (hy.gt l n K ι π R P P' fm.rg att (dg.1.spl P' hP') (lo_sc hy.lo fm.rg (fm.ty P' hP')) (dg.1.ne P' hP') f ss
    mx (dg.1.ne P hP)).1 _ t.2.2.2
  exact ⟨e, pe, J, el, mx, dg.1.ne P hP, ϑ, t.1, t.2.1, t.2.2.1, g.1⟩

theorem ims (hy : Hy) {m' k c : ℕ} {ι : Ql l ≃+* ℂ} {πa : Cusp K (Fin m)} {πb : Cusp K (Fin m')} {ra : Rep m (Ol l)}
    {rb : Rep m' (Ol l)} (pm : PrimeRankParameters m m' k) (dg : IsDivisionPlaceSet l m K D) (hk : ∀ P ∈ D, (k : Zb) ∉ P)
    (fa : IsTypedIwahoriForm πa (m * k) l D ∅) (fb : IsTypedIwahoriForm πb (m ^ 2 * k) l D ∅)
    (aa : IsAttachedIntegerExponent πa ι (hf m) ra) (ab : IsAttachedIntegerExponent πb ι (hf m') rb) (sa : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen ra))
    (sb : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen rb)) (lr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K)
    (b1 : m.factorial * (m * (m ^ 1 * k) + 1) + 1 < l) (b2 : m'.factorial * (m' * (m ^ 2 * k) + 1) + 1 < l)
    (l2 : ¬ l ∣ m ^ 2 * k) (lc : ¬ l ∣ c) : Ims c K ra rb := by
  have m2' : m' ≠ 2 := fun h => by have := pm.pm.two_le; have := pm.lt; omega
  have ok : Odd k := pm.pk.odd_of_ne_two pm.k2
  have fa' : IsTypedIwahoriForm πa (m ^ 1 * k) l D ∅ := by rw [pow_one]; exact fa
  have ha := hy.htw l m m k 1 K ι πa ra D pm.pm pm.pm pm.m2 le_rfl (Or.inr pm.pk) ok pm.km pm.km (by norm_num)
    (by norm_num) (fun _ => rfl) dg hk fa' aa sa
  have hb := hy.htw l m' m k 2 K ι πb rb D pm.pm' pm.pm pm.m2 pm.lt.le (Or.inr pm.pk) ok pm.km pm.km' le_rfl
    (fun _ => pm.lt.ne') (fun h => absurd h l2) dg hk fb ab sb
  have un : UnramIn l K := fun P hP h => (Ine_le_Dec P).trans (lr P hP h)
  obtain ⟨P, hP, -⟩ := dg.2.1
  obtain ⟨e, te⟩ := exists_galois_type_large_split hy fa dg aa sa hP
  obtain ⟨e', te'⟩ := exists_galois_type_large_split hy fb dg ab sb hP
  have fd : FiniteDimensional ℚ K := inferInstance
  have ia := (hy.p92 l m (m * (m ^ 1 * k)) K ι ra P e pm.pm pm.m2 fd aa.1 te).1 b1 un
    (fun P' hP' h => (ha P' hP' h).1)
  have ib := (hy.p92 l m' (m' * (m ^ 2 * k)) K ι rb P e' pm.pm' m2' fd ab.1 te').1 b2 un
    (fun P' hP' h => (hb P' hP' h).1)
  have A := hy.irrT l m K ι ra P e pm.pm pm.m2 fd aa.1 te ia
  have B := hy.irrT l m' K ι rb P e' pm.pm' m2' fd ab.1 te' ib
  exact ⟨A.1, B.1, A.2.2 m' e' rb pm.pm' m2' pm.lt.ne ab.1 te' ib, fun h => absurd h lc⟩

theorem cong_iso (hy : Hy) {E₀ E : Fld} [NumberField E₀] [NumberField E] {ι : Ql l ≃+* ℂ}
    {π π₁ : Cusp E₀ (Fin n)} {σ σ₁ : Cusp E (Fin n)} {Ra Rb r r₁ : Rep n (Ol l)}
    (n0 : 0 < n) (fd : Fd E₀) (le : E₀ ≤ E) (u : π.Unitary) (u₁ : π₁.Unitary) (v : σ.Unitary) (v₁ : σ₁.Unitary)
    (aRa : IsAttachedIntegerExponent π ι (hf n) Ra) (aRb : IsAttachedIntegerExponent π₁ ι (hf n) Rb) (cg : HasCongruentHeckePolynomials ι π π₁) (b : IsWeakBaseChangeOf π σ) (b₁ : IsWeakBaseChangeOf π₁ σ₁)
    (ar : IsAttachedIntegerExponent σ ι (hf n) r) (ar₁ : IsAttachedIntegerExponent σ₁ ι (hf n) r₁) (ir : Irr (Gal E) (red r)) :
    Iso (Gal E) (red r) (red r₁) := by
  have sRa : IsAttachedIntegerExponent σ ι (hf n) Ra := ((hy.att l n E₀ ι π _ Ra n0 u aRa).1 E σ le).1 b
  have sRb : IsAttachedIntegerExponent σ₁ ι (hf n) Rb := ((hy.att l n E₀ ι π₁ _ Rb n0 u₁ aRb).1 E σ₁ le).1 b₁
  obtain ⟨X, hX⟩ := ((hy.att l n E ι σ _ r n0 v ar).2.2.2.1 Ra sRa).2.2 ir
  have i1 : Iso (Gal E) (red r) (red Ra) := iso_red hX
  have i2 : Iso (Gal E₀) (red Ra) (red Rb) :=
    ((hy.att l n E₀ ι π _ Ra n0 u aRa).2.2.2.2.2.2.1 π₁ Rb fd rfl aRb cg).2
      (irr_mono (Gal_anti le) (irr_iso i1 ir))
  have i2' := iso_mono (Gal_anti le) i2
  obtain ⟨Y, hY⟩ := ((hy.att l n E ι σ₁ _ Rb n0 v₁ sRb).2.2.2.1 r₁ ar₁).2.2 (irr_iso i2' (irr_iso i1 ir))
  exact iso_trans (iso_trans i1 i2') (iso_red hY)

lemma cg_symm {ι : Ql l ≃+* ℂ} {π π' : Cusp K (Fin n)} (h : HasCongruentHeckePolynomials ι π π') : HasCongruentHeckePolynomials ι π' π := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP o s i => by rw [norm_sub_rev]; exact hB P hP o s i⟩

end mm1
end PolarisedDeformation
end
end
