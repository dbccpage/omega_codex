import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.ThirdDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Deformation.Part04
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem exists_Phi (s : Seeds D) (l : D.IsLevel A.set s.S)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (a n : ℕ) (e : D.K.Prime → Fin (n + 1) → R0 O n)
    (he : ∀ (v : TamePrime D.K) i, e v.1 i = rootCharts O s h a n v i)
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set)
    (hTS : ∀ v ∈ s.S.primes, ¬ Wild v → ∃ w ∈ T, w.place.prime s.F' = v.place.prime s.F')
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    {R : Type} [CommRing R] [IsDomain R] [Algebra (FirstStepSeriesRing O n T) R] (cnl : IsCNL R) (𝔮 : Ideal R) [𝔮.IsPrime]
    (σ : R →+* PowerSeries (ResidueField O))
    (inj : Function.Injective ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C))
    (keep : ∀ w ∈ T, ∀ x, algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w)) =
      1 + ∑ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C (e w i)) * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w)) - 1) ^ i.1)
    (other : ∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ η : Fin (n + 1) → R,
      (∀ i, ¬ IsUnit (η i)) ∧ ∀ x,
      algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (tau w')) = 1 + ∑ i, η i * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x (frob w')) - 1) ^ i.1)
    (hq : 𝔮.comap ((algebraMap (FirstStepSeriesRing O n T) R).comp MvPowerSeries.C) = ⊥)
    (hX : ∀ i, algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X i) ∈ 𝔮)
    (σloc : IsLocalHom σ) (σsurj : Function.Surjective σ) (σY : σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X none)) = PowerSeries.X)
    (σU : ∀ xv, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.X (some xv))) = 0)
    (σC : ∀ z : R0 O n, σ (algebraMap (FirstStepSeriesRing O n T) R (MvPowerSeries.C z)) = PowerSeries.C (MvPowerSeries.constantCoeff z))
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (z zc : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (hE : ∀ x y, x ≠ y → E x y 1 = 0 ∧
      (∀ g ∈ D.F ⊓ D.E.E, ∀ k ∈ D.F ⊓ D.E.E, E x y (g * k) = algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) * E x y k + E x y g * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y k)) ∧
      IsCont R (fun g : D.F.toSubgroup => E x y g.1) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y g = 0) ∧
      (∀ g ∈ inertiaOff D.K.G (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F'), E x y (complexConjugation p * g * (complexConjugation p)⁻¹) = 0) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y g.1.1 = z v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) =
        zc v x y * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y g.1.1 = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1))) ∧
      (∀ w' : D.K.Prime, ¬ Wild w' → (∃ w ∈ T, w'.place.prime s.F' = w.place.prime s.F') → ∃ c : R, ∀ g : Dec w',
        E x y (complexConjugation p * g.1.1 * (complexConjugation p)⁻¹) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) * algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1) = c * (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g.1.1) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g.1.1))) ∧
      ∀ c : FractionRing (R ⧸ 𝔮), ∃ g ∈ D.Γ, algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (E x y g)) ≠
        c * algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮)) (Ideal.Quotient.mk 𝔮 (algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ x g) - algebraMap (FirstStepSeriesRing O n T) R (deformedCharacter s a n (fv D a n (RootBound₂ O s h a n)) T γ y g)))) :
    letI : Algebra O R := algebraViaPowerSeriesRing O n T R
    letI : Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := baseAlgebraQuotientPowerSeries O n T R 𝔮
    letI : Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) := coeffAlgebraQuotientPowerSeries O n T R 𝔮
    ∃ Φ : PlainUniversalRing O D Unit n →ₐ[O] PowerSeries (ResidueField O), IsSumPt O s Φ ∧ RingHom.ker ((deformationFamily O s a n (RootBound₂ O s h a n) T γ R E z zc).hom O) ≤ RingHom.ker Φ := by
  letI : Algebra O R := algebraViaPowerSeriesRing O n T R
  letI : Algebra (R0 O n) (MvPowerSeries Unit (R ⧸ 𝔮)) := baseAlgebraQuotientPowerSeries O n T R 𝔮
  letI : Algebra O (MvPowerSeries Unit (R ⧸ 𝔮)) := coeffAlgebraQuotientPowerSeries O n T R 𝔮
  haveI := cnl
  set F := deformationFamily O s a n (RootBound₂ O s h a n) T γ R E z zc with hF
  let av : Fin n ⊕ Unit → PowerSeries (ResidueField O) := Sum.elim (fun _ => PowerSeries.X) (fun _ => 0)
  have hav : ∀ i, PowerSeries.constantCoeff (av i) = 0 := by rintro (i | i) <;> simp [av]
  have ψC := S3PhiPsi.evY_C σ av hav
  have ψX := S3PhiPsi.evY_X σ av hav
  let ψ : MvPowerSeries (Fin n ⊕ Unit) R →ₐ[O] PowerSeries (ResidueField O) :=
    { S3PhiPsi.evY σ av hav with
      commutes' := fun o => by
        show S3PhiPsi.evY σ av hav (algebraMap O _ o) = _
        rw [MvPowerSeries.algebraMap_apply, ψC]
        show σ (algebraMap (FirstStepSeriesRing O n T) R (algebraMap O (FirstStepSeriesRing O n T) o)) = _
        rw [MvPowerSeries.algebraMap_apply, σC]
        simp [MvPowerSeries.algebraMap_apply]
        rfl }
  have ψapp : ∀ f, ψ f = S3PhiPsi.evY σ av hav f := fun _ => rfl
  have ψXr : ψ (MvPowerSeries.X (Sum.inr ())) = 0 := by rw [ψapp, ψX]; rfl
  have ψXl : ∀ j, ψ (MvPowerSeries.X (Sum.inl j)) = PowerSeries.X := fun j => by rw [ψapp, ψX]; rfl
  have ψχ : ∀ x g, ψ (MvPowerSeries.C (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x g)) =
      S3PhiSer.bs (padicIntToResidueField O) ((p : ℤ_[p]) ^ x.1 * s.γ₁ g) := fun x g => by
    rw [ψapp, ψC]; exact map_deformedCharacter_eq_bs σ σY σU σC s a (RootBound₂ O s h a n) γ x g
  have bs1 : ∀ c, PowerSeries.constantCoeff (S3PhiSer.bs (padicIntToResidueField O) c) = 1 := S3PhiSer.constantCoeff_mappedBinomialSeries _
  have hKle : ∀ g : D.K.G, (g : 𝔾 p) ∈ (s.F' : Subgroup (𝔾 p)) ⊓ D.E.E := fun g =>
    ⟨s.galois.le (D.K_le_F g.2), D.k_le_E (D.K_le_k g.2)⟩
  have hη : ∀ (v : TamePrime D.K) i, ψ (MvPowerSeries.C (familyChart O s a n (RootBound₂ O s h a n) T γ R v i)) = 0 := by
    intro v i
    rw [ψapp, ψC]
    by_cases hw : ∃ w ∈ T, v.1.place.prime s.F' = w.place.prime s.F'
    · have hτ : s.γ₁ (tau v.1) = 0 :=
        s.anti₁.unr v.1.place (by simpa [Wild] using v.2) _ (hKle (tau v.1)) (isTau_tau v.2).1.1.1
      have hφ : s.γ₁ (frob v.1) ≠ 0 := by
        obtain ⟨w, hwT, hpr⟩ := hw
        have hm : v.1.place ∈ s.S.set ∪ A.set :=
          (hT w hwT).2.1 (hpr ▸ Place.mem_prime_self (s.F' : Subgroup (𝔾 p)) v.1.place)
        rcases hm with hm | hm
        · exact s.ne₁.2 v.1 (s.S.mem_primes.2 hm) v.2
        · exact (h v.1 hm).2.2
      obtain ⟨η, -, hη⟩ := other v.1 v.2 hw
      exact map_familyChart_eq_zero σ σY σU σC s a (RootBound₂ O s h a n) γ v hτ hφ ⟨η, hη⟩ i
    · simp [familyChart, hw]
  have mem_of_cc : ∀ f : PowerSeries (ResidueField O), PowerSeries.constantCoeff f = 0 →
      f ∈ maximalIdeal (PowerSeries (ResidueField O)) :=
    fun f hf u => not_isUnit_zero (hf ▸ u.map PowerSeries.constantCoeff)
  have mkR_cc : ∀ g i k, PowerSeries.constantCoeff (ψ ((mkR D (fun x g => MvPowerSeries.C (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x g))
      (fun x y g => MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.C (E x y g)) g - 1) i k)) = 0 := by
    intro g i k
    unfold mkR rE
    split_ifs <;> simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply] <;> split_ifs <;>
      simp [ψχ, ψXr, bs1]
  have XC_mem : ∀ r : R, (MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.C r : MvPowerSeries (Fin n ⊕ Unit) R) ∈
      maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := fun r u =>
    not_isUnit_zero (M₀ := R) (by simpa using u.map MvPowerSeries.constantCoeff)
  have frmU : ∀ v, IsScaledMulUnit (disc n) F.t (fun _ => 0)
      (frm fun x y => MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.C (trivializingElement z zc v x y)) := fun v =>
    disc_ok.unit_of_res fun i k => by
      by_cases e : i = k
      · subst e; simp [frm]
      · simpa [frm, Matrix.one_apply, e] using XC_mem _
  have frm1 : ∀ v, (frm fun x y => MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.C (trivializingElement z zc v x y)).map ψ.toRingHom = 1 := by
    intro v; ext i k
    by_cases e : i = k
    · subst e; simp [frm]
    · simp [frm, Matrix.one_apply, e, ψXr]
  have jmap : ∀ v, (F.j v).y.map ψ.toRingHom = (mkR D (fun x g => MvPowerSeries.C (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x g))
      (fun x y g => MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.C (E x y g)) (carry D v)).map ψ.toRingHom := by
    intro v
    show (scaledMul (disc n) F.t (fun _ => 0) _ (star D (disc n) F.t (fun _ => 0) (carry D v) _)).map ψ.toRingHom = _
    rw [map_scaledMul, disc_ok.map_star _ (frmU _), frm1, disc_ok.star_one, disc_ok.mul_one]
  have jmapE : ∀ v i k, ψ ((F.j v).y i k) = ψ (mkR D (fun x g => MvPowerSeries.C (deformedCharacterImage O s a n (RootBound₂ O s h a n) T γ R x g))
      (fun x y g => MvPowerSeries.X (Sum.inr ()) * MvPowerSeries.C (E x y g)) (carry D v) i k) :=
    fun v i k => congrArg (fun m => m i k) (jmap v)
  have ccF : ∀ a, PowerSeries.constantCoeff (ψ (F.co a)) = 0 := by
    rintro (sc | ⟨⟩ | ⟨g, i, k⟩)
    · rcases sc with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, k⟩ | j⟩) | ⟨g, ⟨i, k⟩ | j⟩ | ⟨v, i⟩ | ⟨v, ⟨i, k⟩ | j⟩
      · simp [Pl.co, Sol.co, Loc.co, Par.co, hF, deformationFamily, mkPt]
      · simp [Pl.co, Sol.co, Loc.co, Par.co, hF, deformationFamily, mkPt, ψχ, bs1]
      · simp [Pl.co, Sol.co, Loc.co, hF, deformationFamily, mkPt, ψXl]
      · by_cases e : i = k
        · subst e; simp [Pl.co, Sol.co, Loc.co, ElementCoordinate.val, hF, deformationFamily, mkPt, ψχ, bs1]
        · simp [Pl.co, Sol.co, Loc.co, ElementCoordinate.val, hF, deformationFamily, mkPt, Matrix.one_apply, e]
      · simp [Pl.co, Sol.co, Loc.co, ElementCoordinate.val, hF, deformationFamily, mkPt]
      · simpa [Pl.co, Sol.co, ElementCoordinate.val, hF, deformationFamily, mkPt] using mkR_cc g.1 i k
      · simp [Pl.co, Sol.co, ElementCoordinate.val, hF, deformationFamily, mkPt]
      · simp [Pl.co, Sol.co, hF, deformationFamily, mkPt, hη]
      · have e2 := mkR_cc (carry D v) i k
        rw [Matrix.sub_apply, map_sub, ← jmapE, ← map_sub, ← Matrix.sub_apply] at e2
        simpa [Pl.co, Sol.co, ElementCoordinate.val] using e2
      · simp [Pl.co, Sol.co, ElementCoordinate.val, hF, deformationFamily, mkPt]
    · simp [Pl.co, hF, deformationFamily, mkPt]
    · simpa [Pl.co, hF, deformationFamily, mkPt] using mkR_cc g i k
  have memF : ∀ a, F.co a ∈ maximalIdeal (MvPowerSeries (Fin n ⊕ Unit) R) := fun a u =>
    mem_of_cc _ (ccF a) (u.map ψ)
  have : IsCNL (MvPowerSeries (Fin n ⊕ Unit) R) := {}
  have : IsLocalHom (algebraMap O (MvPowerSeries (Fin n ⊕ Unit) R)) := ⟨fun o u => by
    by_contra hno
    have h0 : algebraMap O (MvPowerSeries (Fin n ⊕ Unit) R) o = 0 := by
      rw [MvPowerSeries.algebraMap_apply]
      show MvPowerSeries.C (algebraMap (FirstStepSeriesRing O n T) R (algebraMap O (FirstStepSeriesRing O n T) o)) = 0
      simp [MvPowerSeries.algebraMap_apply, IsLocalRing.ResidueField.algebraMap_eq, (residue_eq_zero_iff o).2 hno]
    exact not_isUnit_zero (h0 ▸ u)⟩
  have : IsCNL (PowerSeries (ResidueField O)) := {}
  have : IsLocalHom (algebraMap O (PowerSeries (ResidueField O))) := ⟨fun o u => by
    by_contra hno
    have h0 : algebraMap O (PowerSeries (ResidueField O)) o = 0 := by
      simp [MvPowerSeries.algebraMap_apply, IsLocalRing.ResidueField.algebraMap_eq, (residue_eq_zero_iff o).2 hno]
    exact not_isUnit_zero (h0 ▸ u)⟩
  have hmap : (uP O D Unit n).map (F.hom O) = F := Pl.map_hom memF
  have hP : (uP O D Unit n).map (ψ.comp (F.hom O)) = F.map ψ := by
    conv_rhs => rw [← hmap]
    rfl
  have γ₁1 : s.γ₁ 1 = 0 := by
    have := s.anti₁.add 1 (one_mem _) 1 (one_mem _)
    simpa using this
  refine ⟨ψ.comp (F.hom O), ⟨?_, ?_, ?_, ?_, ?_⟩, fun x hx => ?_⟩
  · refine (Ser.isLocalHom_iff _).2 fun a => ?_
    rw [AlgHom.comp_apply, Pl.hom, Ser.ev_X memF]
    exact mem_of_cc _ (ccF a)
  · intro j
    rw [hP]
    simpa [hF, deformationFamily, mkPt] using ψXl j
  · rw [hP]
    simp [hF, deformationFamily, mkPt]
  · intro v i
    rw [hP]
    simp only [Pl.map, Sol.map_j, El.map_y, Matrix.map_apply]
    rw [jmapE, show carry D (base D v) = 1 from if_pos (Lo.base_base v)]
    simp [mkR, rE, one_mem, ψχ, γ₁1, S3PhiSer.mappedBinomialSeries_zero]
  · intro g hg i
    rw [hP]
    simp only [Pl.map_r, Matrix.map_apply, hF, deformationFamily, mkPt, mkR, rE, if_pos (D.k_le_F hg), if_pos (D.k_le_E hg)]
    simp [ψχ]
    rfl
  · simp only [RingHom.mem_ker] at hx ⊢
    rw [AlgHom.comp_apply, hx, map_zero]


end ArtinAllFieldsProofs.GrowthAtP
