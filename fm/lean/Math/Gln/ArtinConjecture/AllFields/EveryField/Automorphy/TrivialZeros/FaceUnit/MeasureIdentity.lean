import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.LocalIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.FaceUnit.Retraction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Uniqueness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Op (Witt)
open Gal (wildLev)
open scoped ArtinAllFields.EF.An
variable {p a b : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {D : Setting p} {X T : D.K.Lev} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {𝔫 : Sh.Num D.K} {𝔨 : GlobalChoices₂ D.B}
  {v : D.B.PrimesAboveP D.K.K} {𝒯 : EF.Companions₂.Torus v.K}

omit [Fact (7 ≤ p)] in
theorem exists_hom {Λ G G' : Type} [CommRing Λ] [IsCNL Λ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G']
    (j : Λ →+* R) [IsLocalHom j] {χ : G →* Rˣ} (sm : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) (π : G →ₜ* G') : ∃ (P : 𝔸 Λ G →+* 𝔸 R G') (η : G →* 𝔸 R G'),
    (∀ x, Iwasawa.push _ π (tw χ (measureRingMap j x)) = P x) ∧ (∀ x, P (algebraMap _ _ x) = algebraMap _ _ (𝕆.map j x)) ∧ (∀ g, P (Iwasawa.of _ g) = η g) ∧
    (∀ g, η g = algebraMap _ _ (algebraMap R (𝕆 R) (χ g)) * Iwasawa.of _ (π g)) ∧ ∀ e : ℕ, ∃ O : OpenSubgroup G, ∀ g ∈ O, η g - 1 ∈ maximalIdeal _ ^ e := by
  obtain ⟨ta, tg, tm⟩ := Det.tw_spec (p := p) sm
  obtain ⟨P, e⟩ : ∃ P : 𝔸 Λ G →+* 𝔸 R G', ∀ x, Iwasawa.push _ π (tw χ (measureRingMap j x)) = P x := ⟨((Iwasawa.push (𝕆 R) π).toRingHom.comp (tw χ)).comp (measureRingMap j), fun _ => rfl⟩
  obtain ⟨η, k⟩ : ∃ η : G →* 𝔸 R G', ∀ g, P (Iwasawa.of _ g) = η g := ⟨P.toMonoidHom.comp (Iwasawa.of _), fun _ => rfl⟩
  refine ⟨P, η, e, fun x => ?_, k, fun g => ?_, Iwasawa.AdicCont.of_sub_one_mem (χ := η.toHomUnits) (PComplete.mem_maximalIdeal p _) fun g => ?_⟩
  · rw [← e, measureRingMap, Iwasawa.mapCoeff_algebraMap, ta, AlgHom.commutes]
  · rw [← k, ← e, measureRingMap, Iwasawa.mapCoeff_of, tg, map_mul, AlgHom.commutes, Iwasawa.push_of]
  · rw [MonoidHom.coe_toHomUnits, ← k, ← e, measureRingMap, Iwasawa.mapCoeff_of]
    exact fun u => tm g (.of_map (Iwasawa.push (𝕆 R) π) _ (by rwa [map_sub, map_one]))

theorem map_atInf {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] (𝒯 : EF.An.Torus K) {Y C : Type} [TopologicalSpace Y] [CompactSpace Y] [CommRing C] {μ : Set Y → 𝒯.E.𝔸 R}
    (d : Kron.IsDist .univ μ) {f : Y → R} (s : ∀ e : ℕ, IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal R ^ e) ∘ f)) {z : Y → Kˣ} (c : Continuous z) (ρ : 𝔸 R 𝒯.G →+* C) {e : ℕ}
    (le : maximalIdeal _ ^ e ≤ RingHom.ker ρ) : ρ (𝒯.atInf (EF.An.Diag.maps 𝒯 R) μ f z) = ArtinAllFields.Cx.integ (fun U => ρ (algebraMap _ _ (EF.An.Diag.inf 𝒯 R (μ U))))
      fun y => ρ (Iwasawa.of _ (𝒯.S.π (z y))⁻¹ * algebraMap _ _ (algebraMap R (𝕆 R) (f y))) := by
  have ev : (Iwasawa.aug (𝕆 R) 𝒯.G).toRingHom = evAt 1 := Iwasawa.ringHom_ext' _ (PComplete.mem_maximalIdeal p _) (by simp)
    (fun a => .trans (by simp) (EF.An.ContinuationRules.evAt_one_algebraMap (𝒯 := 𝒯) a).symm) fun g => .trans (by simp) (EF.An.ContinuationRules.evAt_one_of (𝒯 := 𝒯) g).symm
  have ct : EF.Op.IsCont (maximalIdeal (𝔸 R 𝒯.G)) fun y => Iwasawa.of _ (𝒯.S.π (z y))⁻¹ * algebraMap _ _ (algebraMap R (𝕆 R) (f y)) :=
    (((EF.Op.IsCont.mk (.of_compactSpace _) s).map (algebraMap R (𝕆 R)) (Ideal.map_le_iff_le_comap.1 (𝕆.maximalIdeal_eq (R := R)).ge)).map (J := maximalIdeal _) (algebraMap (𝕆 R) (𝔸 R 𝒯.G))
      (map_nonunit _)).mul_left (EF.An.Diag.smooth_char (EF.An.Diag.cont_univ (𝕆 R) 𝒯.G) (𝒯.S.π.continuous.comp c).inv)
  rw [← EF.Op.map_adic_of_nil (by exact d.map ((algebraMap (𝕆 R) (𝔸 R 𝒯.G)).comp (EF.An.Diag.inf 𝒯 R)).toAddMonoidHom) ct ρ le, EF.An.Torus.atInf, ← ev]
  refine congrArg ρ (congrArg _ (funext fun y => ?_))
  rw [mul_comm, ← Algebra.smul_def, algebraMap_smul]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem core_unit [IsDomain R] [CharZero R] [Algebra (Z2 p) R] (𝔬 : FieldChoices 𝔨 𝔫) (j : Witt p →+* R) [IsLocalHom j]
    (z2 : ∀ z : Z2 p, algebraMap _ R z = j (algebraMap _ _ z)) (r : EF.Companions₂.Retr 𝒯 X T) {w : Fin (a + 1) → ℤ} {w' : Fin (b + 1) → ℤ} {d d' : (wildLev D.K).H →* Rˣ}
    (sm : ∀ g, (d g).1 - 1 ∈ maximalIdeal R) (sm' : ∀ g, (d' g).1 - 1 ∈ maximalIdeal R)
    (wt : ∀ s : v.K.fixingSubgroup, HasDeg s.1 0 → (d ((wildLev D.K).loc (D.B.place v.emb) (D.B.dec v.emb s.1))).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ (∑ i, w i)).1)
    (wt' : ∀ s : v.K.fixingSubgroup, HasDeg s.1 0 → (d' ((wildLev D.K).loc (D.B.place v.emb) (D.B.dec v.emb s.1))).1 = padicIntHom p R (fixingCyclotomicCharacter s ^ (∑ i, w' i)).1) :
    ∃ (m : An.Two.Maps 𝒯.an.E R 𝒯.an.d) (c : (𝕆 R)ˣ), letI := j.toAlgebra;
      Iwasawa.push _ r.φ (glob (wildLev D.K) T (𝔬.unit j a b d d')) = c.1 • 𝒯.an.atInf m (EF.Op.kappa (𝔬.M v) 𝔨.s (a + 1) (b + 1) 𝒯.an.S R)
        (fun z => An.ref R w (Vec.cen (a + 1) (𝔬.M v) z.1) * An.ref R w' (Vec.cen (b + 1) (𝔬.M v) z.2))
        (fun z => (Vec.cen (a + 1) (𝔬.M v) z.1).det * (Vec.cen (b + 1) (𝔬.M v) z.2).det) := by
  let _ := j.toAlgebra
  have : EF.Op.Agree p R := ⟨fun y y' e => (z2 y).trans (congrArg j (EF.Op.WittRing.agree.out y y' e))⟩
  have root := letI := 𝔬.alg; EF.Op.Bd.CentralCharacter₄.root 𝔬.𝔰 𝔫.X v
  obtain ⟨π, e₁, pt⟩ : ∃ π : (wildLev D.K).H × (wildLev D.K).H →ₜ* 𝒯.G,
      Iwasawa.push _ r.φ (glob (wildLev D.K) T (𝔬.unit j a b d d')) = Iwasawa.push _ π (tw (d.coprod d') (measureRingMap j (𝔬.kap a b))) ∧
      ∀ z, π (MainConjecturePropagation.ThetaPropagation.pos 𝔬 z) = (𝒯.an.S.π ((Vec.cen (a + 1) (𝔬.M v) (z v).1).det * (Vec.cen (b + 1) (𝔬.M v) (z v).2).det))⁻¹ := by
    refine ⟨(r.φ.comp (T.art.comp ((wildLev D.K).mapH T le_rfl))).comp (ContinuousMonoidHom.fst _ _ ^ (a + 1) * ContinuousMonoidHom.snd _ _ ^ (b + 1)), ?_, fun z => ?_⟩
    · rw [← Iwasawa.push_push, ← Iwasawa.push_push]; rfl
    rw [det_cen, det_cen, map_mul, map_pow, map_pow]
    exact .trans (congrArg (r.φ.comp (T.art.comp ((wildLev D.K).mapH T le_rfl))) (by simp)) (phi_pos 𝔬 r a b z)
  obtain ⟨P, η, e₂, al, og, val, ct⟩ := exists_hom (p := p) j (χ := d.coprod d') (fun h => by simpa using Ideal.mul_sub_mul_mem _ (sm h.1) (sm' h.2)) π
  rw [e₁, e₂]
  refine ⟨EF.An.Diag.maps 𝒯.an R, exists_scalar p ((MainConjecturePropagation.ThetaPropagation.isUnit_kap 𝔬 a b).map P) fun C _ ρ e le => ?_⟩
  obtain ⟨O, tr⟩ := ct e
  obtain ⟨σ, hσ⟩ : ∃ σ : 𝕆 R →+* C, ∀ x, ρ (algebraMap _ _ x) = σ x := ⟨ρ.comp (algebraMap _ _), fun _ => rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : _ →* C, ∀ g, ρ (η g) = χ g := ⟨ρ.toMonoidHom.comp η, fun _ => rfl⟩
  obtain ⟨_, ⟨c, rfl⟩, k⟩ := map_kap 𝔬 𝒯.an a b (ρ.comp P) (σ.comp (𝕆.map j)) χ (fun x => (congrArg ρ (al x)).trans (hσ _)) (fun g => (congrArg ρ (og g)).trans (hχ g)) (e := e)
    (by simpa only [RingHom.mem_ker, map_pow, map_natCast] using le (Ideal.pow_mem_pow (PComplete.mem_maximalIdeal p _) e)) (O := O)
    (fun g m => (hχ g).symm.trans (((RingHom.sub_mem_ker_iff ρ).1 (le (tr g m))).trans ρ.map_one)) σ.range (fun x => ⟨_, rfl⟩) fun u n z => by
      rw [← hχ, val, pt, Pi.mulSingle_eq_of_ne n.symm]
      simp only [Prod.fst_one, Prod.snd_one, map_one, mul_one, inv_one, hσ]; exact ⟨_, rfl⟩
  refine ⟨c, k.trans (congrArg₂ _ (hσ c).symm ?_)⟩
  have cd (N) [NeZero N] := Matrix.GeneralLinearGroup.continuous_det.comp (Vec.CoefficientExtension₂.continuous_cen (N := N) (𝔬.M v))
  refine .trans ?_ (map_atInf 𝒯.an (EF.Op.isKappa (𝔬.M v) 𝔨.s (a + 1) (b + 1) 𝒯.an.S R 𝔨.Q root).dist (fun e => ?_) ?_ ρ le).symm
  · refine congrArg₂ _ (funext fun U => ?_) (funext fun z => ?_)
    · rw [kappa_inf 𝒯.an (𝔬.M v) 𝔨.s (a + 1) (b + 1) 𝔨.Q root j fun _ => rfl]; exact (hσ _).symm
    rw [← hχ, val, pt, Pi.mulSingle_eq_same, ρ.map_mul, ρ.map_mul, hσ, hσ, RingHom.comp_apply, BoundaryRing₂.mapAlg, ← mul_assoc, mul_comm, ← σ.map_mul, ← RingHom.map_mul]
    refine congrArg _ (congrArg σ (congrArg _ ?_))
    rw [ref_cen_eq_cenWt_mul 𝔬 v wt, ref_cen_eq_cenWt_mul 𝔬 v wt', ← RingHom.comp_apply, padicIntHom_unique (j.comp (padicIntHom p _)), mul_mul_mul_comm, ← RingHom.map_mul, MainConjecturePropagation.ThetaPropagation.pos, MainConjecturePropagation.ThetaPropagation.nu, MonoidHom.comp_apply,
      MonoidHom.mk'_apply, cens_mulSingle]; rfl
  · exact ((ArtinAllFieldsProofs.DistributionProduct.ProdKap.smooth_referenceCentreHom (Λ := R) (𝔬.M v) w e).comp_continuous continuous_fst).mul
      ((ArtinAllFieldsProofs.DistributionProduct.ProdKap.smooth_referenceCentreHom (Λ := R) (𝔬.M v) w' e).comp_continuous continuous_snd)
  · exact (cd (a + 1)).fst'.mul (cd (b + 1)).snd'

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FaceUnit₂
