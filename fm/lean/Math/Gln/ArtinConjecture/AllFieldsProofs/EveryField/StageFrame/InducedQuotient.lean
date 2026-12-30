import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction ArtinAllFields.Ch ArtinAllFields.Cx.Lc ArtinAllFieldsProofs.FineGroupModule

variable {p n : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R'] [Algebra ℤ_[p] R'] {X : Side p K} {T : Set (Pl K)} {φ : R →+* R'}

theorem highChr_map {Hs : Subgroup (GA K n)} {Hh : Subgroup (GA K (n + 1))} (L : Hh →* Hs) (d : Hh →* GA K 1)
    {ψ : Hs →* Rˣ} {ψ' : Hs →* R'ˣ} (e : ∀ h, (ψ' h : R') = φ (ψ h)) {χ : (Af K)ˣ →* Rˣ} {χ' : (Af K)ˣ →* R'ˣ}
    (eχ : ∀ x, (χ' x : R') = φ (χ x)) (nil : IsNilpotent (p : R)) (x : Hh) :
    (highChr X T L d ψ' χ' x : R') = φ (highChr X T L d ψ χ x) := by
  let μ : Rˣ →* R'ˣ := Units.map (φ : R →* R')
  have h1 (h) : μ (ψ h) = ψ' h := Units.ext (e h).symm
  have h2 (y) : μ (eps p X.P R y) = eps p X.P R' y := Units.ext (FrameConstruction.eps_map nil φ X.P y)
  have h3 (y) : μ (χ y) = χ' y := Units.ext (eχ y).symm
  have key : μ (highChr X T L d ψ χ x) = highChr X T L d ψ' χ' x := by
    simp only [highChr, MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, map_mul, map_inv,
      map_pow, h1, h2, h3]
  rw [← key]
  rfl

theorem quo_gen (H : Hyp n R X T) (H' : Hyp n R' X T) [Module.Projective R H.W] {χ : (Af K)ˣ →* Rˣ} {χ' : (Af K)ˣ →* R'ˣ}
    {w : H.W →ₛₗ[φ] H'.W} (hom : Hom H H' χ χ' w) (quo : FrameConstruction.IsQuo (RingHom.ker φ) w)
    (eχ : ∀ x, (χ' x : R') = φ (χ x))
    {Hs : Subgroup (GA K n)} {ψ : Hs →* Rˣ} {ψ' : Hs →* R'ˣ} (hi : IsIndAt T H.π Hs ψ) (hi' : IsIndAt T H'.π Hs ψ')
    (e : ∀ h, (ψ' h : R') = φ (ψ h)) {V : Subgroup (GA K n)} (hV : IsOpen (V : Set (GA K n)))
    (cV : IsCompact (V : Set (GA K n))) (triv : ∀ h : Hs, (h : GA K n) ∈ V → ψ h = 1) (hs : HighSpec X T Hs) :
    Quo H H' χ χ' w := by
  obtain ⟨Hh, L, d, cL, cd, spec⟩ := hs
  have nil : IsNilpotent (p : R) := hom.src.nil
  have sχ : IsLocallyConstant (χ ∘ part T) := hom.src.smooth 0
  have sχ' : IsLocallyConstant (χ' ∘ part T) := hom.tgt.smooth 0
  obtain ⟨V', oV', cV', tV'⟩ := highChr_triv (X := X) (T := T) cL cd ψ χ nil sχ hV triv
  have eh (x) := highChr_map (X := X) (T := T) L d e eχ nil x
  have h𝒮 := spec H.π ψ χ hi nil sχ
  have h𝒮' := spec H'.π ψ' χ' hi' hom.tgt.nil sχ'
  refine ⟨hom, ⟨hom.low, ?_⟩, fun B => ⟨hom.high B, ?_⟩, fun b => ⟨hom.edge b, ?_⟩⟩
  · have h := good_sys_of X quo hV cV (χ := coefChr p T ψ) (χ' := coefChr p T ψ')
      (fun h m => triv _ m) (fun h => e _) (mem_coef_iff hi) (mem_coef_iff hi') (X.allow T H.𝓘)
    show Module.Projective R (X.sys (coef T (cong p K n) H.π) (X.allow T H.𝓘)).Ch ∧ FrameConstruction.IsQuo (RingHom.ker φ)
      (change w (X.sys (coef T (cong p K n) H.π) (X.allow T H.𝓘)) (X.sys (coef T (cong p K n) H'.π) (X.allow T H'.𝓘)))
    rw [hom.types]
    exact h
  · have h := good_sys_of X quo oV' cV' tV' eh h𝒮 h𝒮' (X.allow T (step n H.𝓘 B))
    show Module.Projective R (X.sys (coef T (cong p K (n + 1)) (X.ind T H.π χ)) (X.allow T (step n H.𝓘 B))).Ch ∧
      FrameConstruction.IsQuo (RingHom.ker φ) (change w (X.sys (coef T (cong p K (n + 1)) (X.ind T H.π χ)) (X.allow T (step n H.𝓘 B)))
        (X.sys (coef T (cong p K (n + 1)) (X.ind T H'.π χ')) (X.allow T (step n H'.𝓘 B))))
    rw [hom.types]
    exact h
  · have h := good_rel_of X quo oV' cV' tV' eh h𝒮 h𝒮' (X.allow T (step n H.𝓘 ∅)) (X.allow T (step n H.𝓘 {b}))
    show Module.Projective R (X.rel (coef T (cong p K (n + 1)) (X.ind T H.π χ)) (X.allow T (step n H.𝓘 ∅))
        (X.allow T (step n H.𝓘 {b}))).Ch ∧
      FrameConstruction.IsQuo (RingHom.ker φ) (change w (X.rel (coef T (cong p K (n + 1)) (X.ind T H.π χ)) (X.allow T (step n H.𝓘 ∅))
          (X.allow T (step n H.𝓘 {b})))
        (X.rel (coef T (cong p K (n + 1)) (X.ind T H'.π χ')) (X.allow T (step n H'.𝓘 ∅)) (X.allow T (step n H'.𝓘 {b}))))
    rw [hom.types]
    exact h

end ArtinAllFieldsProofs.StepFrameModP
