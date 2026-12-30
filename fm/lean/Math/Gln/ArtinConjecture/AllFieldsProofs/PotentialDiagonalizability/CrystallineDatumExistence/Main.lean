import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineDatumExistence.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.IntegralRepresentationDatum
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

set_option maxHeartbeats 1600000 in
theorem main (B : Base p) (V : LRep p n) (hc : Crys B.𝒦.fixingSubgroup V)
    (lV : ResLiftQ B.𝒦 V) :
    ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (ϖ : OE E), IsSplittingCoefficientField B E ϖ →
      (∀ g ∈ B.𝒦.fixingSubgroup, ∀ i j, (V g : Matrix (Fin n) (Fin n) (Qp p)) i j ∈ E) →
      ∀ (X : DistinguishedElementData B.𝒦 E), X.u = B.x → ∀ {N : ℕ} (st : Fin N → SgK B.𝒦 E × ℕ),
      (∀ (γ : Γ p) (τ : SgK B.𝒦 E), (∀ b : B.𝒦, γ (b : Qp p) = (τ b : Qp p)) →
        HasHT B.𝒦.fixingSubgroup V γ (Finset.univ.val.map fun l => ((lamOfK n st τ l : ℕ) : ℤ))) →
        ∃ (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (δ : Dat (liftLam (lamOfK n st)) (inc (le_refl E)))
          (ρV : Γ p → GL (Fin n) (OE E)), (∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) ∧
          (∃ (ℬ : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hh : ℕ), 𝒜 * ℬ = ((1 : OE E) ⊗ₜ[ℤ_[p]] (xi p ^ hh)) • (1 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))) ∧
          Exact (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) (𝒜.map (algebraMap _ _)) ∧
          IsDatOf (𝒜.map (toR (inc (le_refl E)))) δ ∧ (∀ g ∈ B.𝒦.fixingSubgroup, toL ρV g = V g) ∧
          (∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P) ∧
          (∀ g ∈ B.𝒦.fixingSubgroup, δ.A0.val.map (mσ _ g).B = δ.A0.val) ∧
          ∃ Y : GL (Fin n) (OE E ⊗[ℤ_[p]] WittVectorsOfTilt p), Y.val.map (coeffTensorMap _ φW) = Y.val * 𝒜.map (coeffTensorMap _ ainfToWittTilt) ∧
            (∀ g ∈ B.𝒦.fixingSubgroup, σF g B.x = B.x →
            (ρV g).val.map (algebraMap _ _) * Y.val.map (coeffTensorMap _ (σW g)) = Y.val) := by
  intro E _ ϖ hE hVE _ _ N st hst
  have hK : FiniteDimensional ℚ_[p] B.𝒦 := inferInstance
  have Bs := bas p
  have hF : T.TiltProperties p := fl1
  have hA : T.Ai p := ai
  have hT : T.CoeffAinfFacts p := coeffAinfFacts_holds p
  have hspl := hE.split
  obtain ⟨ρV, hρV⟩ := exists_integral_rep_eq hc.1 lV.2 hVE
  have tspec : ∀ γ : Γ p, ∀ b : B.𝒦, γ (b : Qp p) = ((tauOf hspl γ b : E) : Qp p) := tauOf_spec hspl
  have c3 : ∀ (γ : Γ p) (i : ℤ), Module.finrank (Qp p) (HodgeTateSpace B.𝒦.fixingSubgroup
      (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρV g)) γ i) ≠ 0 → 0 ≤ i ∧ i ≤ N := by
    intro γ i hi
    have h1 := hst γ (tauOf hspl γ) (tspec γ) i
    have h2 : HodgeTateSpace B.𝒦.fixingSubgroup (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρV g)) γ i =
        HodgeTateSpace B.𝒦.fixingSubgroup V γ i := hodgeTateSpace_congr' (fun g hg => hρV g hg) γ i
    rw [h2, ← h1] at hi
    obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 (Multiset.count_ne_zero.1 hi)
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast lamOfK_le st _ l⟩
  have hπ : IsUnif B.𝒦 B.π := ⟨B.unif.1, norm_pos_iff.1 B.unif.2.1, B.unif.2.2.1, B.unif.2.2.2⟩
  have hu' : (B.x.untilt : ℂ_[p]) = B.π := B.h5.untilt
  have u1 : nF B.x < 1 := by rw [nF, hu', PadicComplex.norm_extends]; exact hπ.2.2.1
  have hcr : Crys B.𝒦.fixingSubgroup (fun g => Matrix.GeneralLinearGroup.map (OE E).val.toRingHom (ρV g)) :=
    crys_conj (local_admissibility_laws p) 1 hc.1.1 le_rfl (fun g hg => by rw [one_mul, inv_one, mul_one]; exact hρV g hg) hc
  obtain ⟨Y, 𝒜, ℬ, s1, s2, s3, s4⟩ := BreuilKisin.eg p n N B.𝒦 E ρV B.π B.x (ep p) hK inferInstance
    (fun γ a ha => hspl ((γ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp B.𝒦.val) ⟨a, ha⟩) hcr c3 hπ hu'
    hF.ep.1 hF.ep.2
  have hn : ∀ i j, Nice (𝒜 i j) := fun i j => nice_Sfr hF hT inferInstance hK u1 (s1 i j)
  obtain ⟨-, Z, Y', z1, z2, z3⟩ := int_basis hF hA nat hT zlift Y 𝒜 ℬ s2 s3
  have hc' := (nat.fin E inferInstance).1
  have hM := Bs.M _ hc'
  have hD := Bs.D _ hc'
  obtain ⟨S, S1, -, -, S4⟩ := hT.nice E inferInstance
  let a := algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E))
  have hn' : ∀ i j, IsNiceWithCoefficients (𝒜.map a i j) := fun i j => by
    have := S4 _ ((S1 _).2 (hn i j)) _ (AlgHom.id _ _)
    rwa [tensorAinfMap_id] at this
  have mp : ∀ {x : Ainf p} {P Q : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)},
      P * Q = ((1 : OE E) ⊗ₜ[ℤ_[p]] (x ^ N)) • (1 : Matrix _ _ _) →
      P.map a * Q.map a = iR p _ x ^ N • (1 : Matrix _ _ _) := fun e => by
    rw [← Matrix.map_mul, e, map_smul_one, Matrix.map_one _ (map_zero _) (map_one _), ← map_pow]; rfl
  have aφ : ∀ r, (mφ p _).R (a r) = a (coeffTensorMap _ φA r) := fun r => by simp [a, ← tensorAinfMap_id, tensorAinfMap_frobenius]
  have z2' : (Z.map a).map (mφ p _).R = Z.map a * 𝒜.map a := by
    rw [← Matrix.map_mul, ← z2]; ext1 i j; exact aφ _
  obtain ⟨X, b, P, Q, x1, x2, x3, x4, x5, x6, -, z, x8⟩ := mkP hF hA hM hD hn' z2' (mp z3) (mp s3)
  have gb : ∀ g ∈ B.𝒦.fixingSubgroup, b.val.map (mσ _ g).B = b.val := fun g hg => by
    rw [x2]
    ext i j
    simp only [Matrix.map_apply, RingHom.comp_apply]
    exact a0_fix u1 (s1 i j) g hg
  have inv : ∀ g ∈ B.𝒦.fixingSubgroup,
      (ρV g).val.map ((rB p _).comp (aR p _)) * P.map (mσ _ g).B = P := fun g hg => by
    obtain ⟨U, hU, -⟩ := s4 g hg
    have k1 : (ρV g).val.map (algebraMap _ _) * Z.map (coeffTensorMap _ (σA g)) =
        Z * (1 + ((1 : OE E) ⊗ₜ[ℤ_[p]] ((tm (ep p) - 1) * tm B.x)) • U) :=
      Matrix.map_injective (f := (coeffTensorMap (OE E) (ainfToWittTilt (p := p))).toRingHom) ainfToWittTilt_inj (by
        simp only [Matrix.map_mul]
        erw [z1, ← hU, ← z1]
        congr 1
        · ext1 i j; exact (coeffTensorMap (OE E) ainfToWittTilt).commutes _
        · ext1 i j; exact (cmap_cmap_eq_of_comm_sq _ _ _ _ (σW_ainfToWittTilt g) _).symm)
    let f : IntegersTensorAinf E →+* BmaxPlusWithCoefficients p (OE E) := (rB p _).comp ((mφ p _).R.comp a)
    have k2 := congrArg (·.map f) k1
    simp only [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _)] at k2
    refine step_one (E := E) (lam := fun _ _ => 0) hF hA hM hn' (mp s3) P Q (Z.map f) _ _ X b N g x1.1 x3 x4
      x2 x5 (gb g hg) ?_ ⟨B.x, u1, fun i j => ?_⟩ (Eq.trans ?_ k2)
    · ext1 i j; simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]
    · rw [map_smul_one]
      refine Dvd.dvd.mul_right ((frobenius_teichmuller_bmax (A := OE E) B.x ▸ dvd_pow_self _ (Fact.out : p.Prime).ne_zero).trans ?_) _
      rw [tx, Mor.morphism_map_toBmax]
      exact map_dvd _ (map_dvd _ (map_dvd a (show (1 : OE E) ⊗ₜ[ℤ_[p]] tm B.x ∣ _ from
        ⟨1 ⊗ₜ (tm (ep p) - 1), by simp [mul_comm]⟩)))
    · congr 1
      · ext1 i j; exact congrArg (rB p _) ((mφ p _).morphism_map_coeff _).symm
      · ext1 i j; simp [f, Mor.morphism_map_toBmax, σR_φR, a, σR_alg]
  obtain ⟨U₀, o1, o2⟩ := exists_open_subgroup_fix_embeddings E
  have ho : IsOpen ((B.𝒦.fixingSubgroup ⊓ U₀ : Subgroup (Γ p)) : Set (Γ p)) := hc.1.1.inter o1
  obtain ⟨v, hv⟩ := hD.iota_t
  obtain ⟨lam, γ, M, l1, l2, l3⟩ := step_two (bdRPlusProperties_holds p) Bs.C (core (bdRPlusProperties_holds p)) hD (B.𝒦.fixingSubgroup ⊓ U₀) ho
    (fun g hg => o2 g hg.2) (P.map (ιH hD)) (v.val ^ N • Q.map (ιH hD)) N (by
      rw [Matrix.mul_smul, ← Matrix.map_mul, x4, map_smul_one, smul_smul, map_pow, ← mul_pow, mul_comm,
        ιH_eq, hv, ← ιH_eq hD, Matrix.map_one _ (map_zero _) (map_one _)])
    fun g hg => ⟨Matrix.GeneralLinearGroup.map ((ιH hD).comp ((rB p _).comp (aR p _))) (ρV g), by
      conv_rhs => rw [← inv g hg.1, Matrix.map_mul]
      congr 1; ext1 i j
      simp only [Matrix.map_apply, ιH_eq, hD.iota_σ]⟩
  let δ : Dat lam (AlgHom.id ℤ_[p] (OE E)) := ⟨P, Q, N, x4, b, x5, x6, γ, M, ιH_eq hD ▸ l3⟩
  obtain ⟨H₁, ρ₁, g1⟩ := (Bs.L _ E n lam _ δ hc').gal fun i j =>
    ⟨B.𝒦.fixingSubgroup ⊓ U₀, ho, fun g hg => congrFun (congrFun (l2 g hg) i) j⟩
  have eq1 : ∀ g ∈ (B.𝒦.fixingSubgroup ⊓ U₀) ⊓ H₁, ρ₁ g = ρV g := fun g hg =>
    Units.ext (δ.galois_matrix_unique₂ (Bs.c _ hc') hM g ((g1.inv g hg.2).trans (inv g hg.1.1).symm))
  have ho' : IsOpen (((B.𝒦.fixingSubgroup ⊓ U₀) ⊓ H₁ : Subgroup (Γ p)) : Set (Γ p)) := ho.inter g1.op
  have g2 : GalOn δ ((B.𝒦.fixingSubgroup ⊓ U₀) ⊓ H₁) ρ₁ :=
    ⟨ho', fun a ha b hb => g1.hom a ha.2 b hb.2, fun g hg => g1.one g hg.2,
      fun k => (g1.cont k).imp fun U hU => ⟨hU.1, fun g hgU hg => hU.2 g hgU hg.2⟩,
      fun g hg => g1.inv g hg.2, fun g hg => g1.fixγ g hg.2, fun g hg => g1.fixE g hg.2⟩
  have hreal := Bs.R n E E (le_refl E) lam δ _ ρ₁ inferInstance g2
  have hHTL : IsHodgeTateLocal B.𝒦.fixingSubgroup V := (local_admissibility_laws p).hodgeTateOfDeRham n _ V ((local_admissibility_laws p).cris_dR n _ V hc)
  have hlam : lam = liftLam (lamOfK n st) := by
    funext σ
    obtain ⟨γσ, hγσ⟩ := exists_inv σ
    have h1 := hreal.2.2 γσ σ hγσ
    have h2 : HasHT ((B.𝒦.fixingSubgroup ⊓ U₀) ⊓ H₁) V γσ (Finset.univ.val.map fun l => (lam σ l : ℤ)) :=
      hasHodgeTate_congr (fun g hg => by rw [← hρV g hg.1.1, toL, toL, eq1 g hg]) h1
    have h3 := hst γσ (tauOf hspl γσ) (tspec γσ)
    have h4 : HasHT ((B.𝒦.fixingSubgroup ⊓ U₀) ⊓ H₁) V γσ
        (Finset.univ.val.map fun l => ((lamOfK n st (tauOf hspl γσ) l : ℕ) : ℤ)) :=
      ((((local_admissibility_laws p).res n _ _ V V 1 1 ho' (fun g hg => by simpa using hg.1.1) (fun g _ => by simp)).2.2.2.1
        hHTL).2 γσ _).1 (by simpa using h3)
    rw [anti_eq (l1 σ) (lamOfK_anti st _) (HasHT.uniq h2 h4), liftLam_eq hspl _ σ γσ hγσ]
  subst hlam
  have d1 : (𝒜.map a).map (coeffAinfToBdRPlus p _) * X.val.map (iota p _) * γ.val = (z⁻¹ * M).val * Del (liftLam (lamOfK n st)) (AlgHom.id _ _) := by
    rw [Units.val_mul, Matrix.mul_assoc (Units.val _), ← l3, ιH_eq, x8]
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  have hmap : 𝒜.map (toR (inc (le_refl E))) = 𝒜.map a := Matrix.ext fun i j => tensorAinfMap_id _
  let W : GL (Fin n) (BdRPlusWithCoefficients p (OE E)) := Matrix.GeneralLinearGroup.map (ιH hD) X * γ
  have hW : X.val.map (iota p _) * γ.val = W.val := by
    simp only [W, Units.val_mul, ← ιH_eq hD]; rfl
  refine ⟨𝒜, δ, ρV, s1, ⟨ℬ, N, s3⟩, ⟨z⁻¹ * M, W⁻¹, ?_⟩, ?_, hρV, inv, gb, Y, s2, fun g hg hx => ?_⟩
  rotate_left 2
  · obtain ⟨U, hU, hU0⟩ := s4 g hg
    have e0 : (1 + ((1 : OE E) ⊗ₜ[ℤ_[p]] ((tm (ep p) - 1) * tm B.x)) • (0 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))) = 1 :=
      Matrix.ext fun i j => by rw [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_zero, add_zero]
    rw [hU, hU0 hx, e0, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  · have : (𝒜.map a).map (coeffAinfToBdRPlus p _) * W.val = (z⁻¹ * M).val * Del (liftLam (lamOfK n st)) (AlgHom.id _ _) := by
      rw [← hW, ← Matrix.mul_assoc, d1]
    rw [← this, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  · rw [hmap]
    exact ⟨X, z⁻¹ * M, x1, x2, d1⟩
end ArtinAllFieldsProofs.IntegralRepresentationDatum
