import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisChainMap.InfiniteCoordinates
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section coord
variable {B : Base} {D : Datum B}

def cI (ι : D.K →+* ℂ) : RamanujanSelberg.Ad D.K →+* ℂ :=
  (ext D ι).comp ((Pi.evalRingHom _ (InfinitePlace.mk ι)).comp (RingHom.fst _ _))

theorem twistedCoord_eq_ite (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) :
    twistedInfiniteCoordinate D j ι h = if Phi D j ι then Matrix.GeneralLinearGroup.map (cI ι) h
      else inverseTransposeHom₄ (Matrix.GeneralLinearGroup.map (cI ι) h) := rfl

variable {g : DworkFamily.St.AbsGaloisRat} {gK : D.K →+* D.K} {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D}
    {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K}

theorem infiniteCoord_adeleAut (hA : IsGamA D g gK Ah a) (he : a (pr D 1 0) = pr D 1 0) (ι : D.K →+* ℂ) (x : RamanujanSelberg.Ad D.K) :
    cI ι (a x) = cI (ι.comp gK) x := by
  show ext D ι (fs D (a x) (InfinitePlace.mk ι)) = ext D (ι.comp gK) (fs D x (InfinitePlace.mk (ι.comp gK)))
  rw [a_fst he, a_coord hA he]

theorem map_infiniteCoord_adeleAut (hA : IsGamA D g gK Ah a) (he : a (pr D 1 0) = pr D 1 0) (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) :
    Matrix.GeneralLinearGroup.map (cI ι) (Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K) h) =
      Matrix.GeneralLinearGroup.map (cI (ι.comp gK)) h :=
  Units.ext (Matrix.ext fun p q => infiniteCoord_adeleAut hA he ι (h.val p q))

theorem AhA_pos (j : DworkFamily.St.Qb →+* ℂ) (hA : IsGamA D g gK Ah a) (he : a (pr D 1 0) = pr D 1 0)
    (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι (AhA D g a h) = twistedInfiniteCoordinate D j (ι.comp gK) h := by
  have hφ := cmType_comp_galois_iff D j g gK hA.1 ι
  rw [twistedCoord_eq_ite, twistedCoord_eq_ite]
  unfold AhA
  by_cases hg : g ∈ DworkFamily.St.Gal B.E
  · rw [if_pos hg]
    by_cases hi : Phi D j ι
    · rw [if_pos hi, if_pos (hφ.2 (iff_of_true hi hg)), map_infiniteCoord_adeleAut hA he]
    · rw [if_neg hi, if_neg (fun h' => hi ((hφ.1 h').2 hg)), map_infiniteCoord_adeleAut hA he]
  · rw [if_neg hg, MonoidHom.comp_apply]
    by_cases hi : Phi D j ι
    · rw [if_pos hi, if_neg (fun h' => hg ((hφ.1 h').1 hi)), ← invTransposeGL_map, map_infiniteCoord_adeleAut hA he]
    · rw [if_neg hi, if_pos (hφ.2 (iff_of_false hi hg)), ← invTransposeGL_map, map_infiniteCoord_adeleAut hA he, invTransposeGL_invTransposeGL]

theorem finitePart_map_adeleAut_congr (he : a (pr D 1 0) = pr D 1 0) (x x' : RamanujanSelberg.G D.K D.N) (hx : adelicFinitePart D x = adelicFinitePart D x') :
    adelicFinitePart D (Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K) x) =
      adelicFinitePart D (Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K) x') := by
  refine Units.ext (Matrix.ext fun p q => ?_)
  have hpq : sn D (x.val p q) = sn D (x'.val p q) := congrArg (fun M : FiniteAdelicGL₁₁ D => M.val p q) hx
  show sn D (a (x.val p q)) = sn D (a (x'.val p q))
  rw [a_snd he, a_snd he (x'.val p q), hpq]

theorem finitePart_invTransposeGL (M : RamanujanSelberg.G D.K D.N) : adelicFinitePart D (inverseTransposeHom₄ M) = inverseTransposeHom₄ (adelicFinitePart D M) :=
  (invTransposeGL_map (RingHom.snd (InfiniteAdeleRing D.K) (FiniteAdeleRing (𝓞 D.K) D.K)) M).symm

theorem finitePart_adelicAut_of_fixes (hA : IsGamA D g gK Ah a) (he : a (pr D 1 0) = pr D 1 0) (x : RamanujanSelberg.G D.K D.N) :
    adelicFinitePart D (AhA D g a x) = Ah (adelicFinitePart D x) := by
  let xf : RamanujanSelberg.G D.K D.N := mkP (1 : GL (Fin D.N) (InfiniteAdeleRing D.K)) (adelicFinitePart D x)
  have hxf : IsFinPartA D (adelicFinitePart D x) xf := fun p q => ⟨by
    show (1 : Matrix (Fin D.N) (Fin D.N) (InfiniteAdeleRing D.K)) p q = _
    rw [Matrix.one_apply], rfl⟩
  have h1 := hA.2.2.2 _ _ hxf
  have h2 : adelicFinitePart D (AhA D g a xf) = Ah (adelicFinitePart D x) :=
    Units.ext (Matrix.ext fun p q => (h1 p q).2)
  rw [← h2]
  have hx : adelicFinitePart D x = adelicFinitePart D xf := Units.ext (Matrix.ext fun p q => rfl)
  unfold AhA
  split_ifs
  · exact finitePart_map_adeleAut_congr he x xf hx
  · simp only [MonoidHom.comp_apply]
    rw [finitePart_invTransposeGL, finitePart_invTransposeGL, finitePart_map_adeleAut_congr he x xf hx]

end coord
end ArtinGaloisProofs.GaloisConjugateCochains

namespace ArtinGaloisProofs.GaloisConjugateCochains
open ArtinGalois.Fam ArtinGalois.HarmonicFormComparison ArtinGalois.CuspidalCohomologyInputs

section wrap
variable {B : Base} {D : Datum B} {U : Subgroup (FiniteAdelicGL₁₁ D)} {V : Type} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ (GL (Fin D.N) D.K) V} {g : DworkFamily.St.AbsGaloisRat} {α : GL (Fin D.N) D.K →* GL (Fin D.N) D.K}
  {Ah : FiniteAdelicGL₁₁ D →* FiniteAdelicGL₁₁ D} {J : V →ₗ[ℂ] V} {ψ : Rep.res α (Rep.of (DiagonalInvariantFunctionsRep D U σ)) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)}
  {gK : D.K →+* D.K} {a : AdeleRing (𝓞 D.K) D.K ≃+* AdeleRing (𝓞 D.K) D.K}

theorem twistedCoord_adelicAut (j : DworkFamily.St.Qb →+* ℂ) (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a)
    (ι : D.K →+* ℂ) (h : RamanujanSelberg.G D.K D.N) : twistedInfiniteCoordinate D j ι (AhA D g a h) = twistedInfiniteCoordinate D j (ι.comp gK) h := by
  rcases Nat.eq_zero_or_pos D.N with h0 | hN
  · have : IsEmpty (Fin D.N) := by rw [h0]; infer_instance
    exact gl_empty _ _
  · obtain ⟨-, ⟨gK', a', -, -, -, hAh⟩, -⟩ := hdat
    exact AhA_pos j hA (ae_of D g gK Ah a a' hAh hA hN) ι h

theorem finitePart_adelicAut (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (x : RamanujanSelberg.G D.K D.N) :
    adelicFinitePart D (AhA D g a x) = Ah (adelicFinitePart D x) := by
  rcases Nat.eq_zero_or_pos D.N with h0 | hN
  · have : IsEmpty (Fin D.N) := by rw [h0]; infer_instance
    exact gl_empty _ _
  · obtain ⟨-, ⟨gK', a', -, -, -, hAh⟩, -⟩ := hdat
    exact finitePart_adelicAut_of_fixes hA (ae_of D g gK Ah a a' hAh hA hN) x

theorem adelicAut_rationalPointsToAdelic (hdat : IsGamDat D U σ g α Ah J ψ) (hA : IsGamA D g gK Ah a) (γ : GL (Fin D.N) D.K) :
    AhA D g a (rationalPointsToAdelic D γ) = rationalPointsToAdelic D (α γ) := by
  have hm : Matrix.GeneralLinearGroup.map (a : AdeleRing (𝓞 D.K) D.K →+* AdeleRing (𝓞 D.K) D.K) (rationalPointsToAdelic D γ) =
      rationalPointsToAdelic D (Matrix.GeneralLinearGroup.map gK γ) :=
    Units.ext (Matrix.ext fun p q => hA.2.2.1 (γ.val p q))
  have hα := hdat.1.2
  unfold AhA
  by_cases hg : g ∈ DworkFamily.St.Gal B.E
  · rw [if_pos hg, hm]
    congr 1
    refine Units.ext (Matrix.ext fun p q => Subtype.ext ?_)
    have := hα γ p q
    rw [if_pos hg] at this
    rw [this]
    exact hA.1 _
  · rw [if_neg hg, MonoidHom.comp_apply, hm]
    have h2 : inverseTransposeHom₄ (α γ) = Matrix.GeneralLinearGroup.map gK γ := by
      refine Units.ext (Matrix.ext fun p q => Subtype.ext ?_)
      have := hα γ p q
      rw [if_neg hg] at this
      rw [invTransposeGL_val]
      exact this.trans (hA.1 _).symm
    rw [← h2]
    unfold rationalPointsToAdelic
    rw [invTransposeGL_map, invTransposeGL_invTransposeGL]

end wrap
end ArtinGaloisProofs.GaloisConjugateCochains
