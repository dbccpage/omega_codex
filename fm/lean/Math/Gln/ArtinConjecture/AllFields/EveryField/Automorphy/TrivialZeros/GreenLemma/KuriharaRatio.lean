import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Model
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Coordinates
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.KuriharaRatio.Main
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.KuriharaRatio.Point
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
open ArtinSoluble Gal RankInduction₂ Filter Topology MC.GreenLemmaOverField
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆 𝕀 cpt)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔈 : L.Loc.Curve p} {σ : Site k u} {P : Pt S N B} {i : Fin D.N} {b : ℤ}
  {x : Tay N.E (PlainUniversalRingEmpty O D (2 * D.b)) R} {η : σ.𝒯.G →* R} {a : CommonLineData N σ}
variable {M : Mod S x η a} (m : M.Pos) {τ : Line k S} (jet : IsJet σ P i x η) (hτ : a.MatchesLineData τ) (fit : a.Fits P τ 0)
include jet hτ fit

omit jet hτ fit in
theorem ratio_aux {B T X ι : Type} [CommRing B] [CommRing T] [Algebra B T] [CommRing X] [Fintype ι] (φ : T →+* X) (j : B →+* X) (alg : ∀ b, φ (algebraMap B T b) = j b)
    {e ℓ : ι → B} {s w α β d d' u Γ} (un : IsUnit d) (hu : IsUnit u) (eΓ : Γ = d' * u * Ring.inverse (d * u))
    (h : j ∘ ℓ ⬝ᵥ j ∘ e * φ s * d' = (j α * (j ∘ ℓ ⬝ᵥ j ∘ e * φ s) - j β * j ∘ ℓ ⬝ᵥ φ ∘ w) * d) :
    Γ * φ ((ℓ ⬝ᵥ e) • s) = φ (α • (ℓ ⬝ᵥ e) • s - β • ∑ n, ℓ n • w n) := by
  simp only [Algebra.smul_def, map_mul, map_sub, map_sum, alg, j.map_dotProduct]
  rw [eΓ, NearRatio.cancel rfl rfl hu, mul_comm, ← mul_assoc, h, Ring.mul_inverse_cancel_right _ _ un]; rfl

omit jet hτ fit in
theorem Mod.Pos.spc {χ} (sm : Line.IsSmall χ) : M.ρ.IsRep (𝕀 M.B σ.𝒯.G) a.T.set ∧ MC.GreenLemmaOverField.KuriharaRatioStationary.At k.t (M.j.comp (L.CharacterCase.CharacterBoundary.unr σ.v.K))
    (M.Y.twist ((KuriharaRatioDerivatives.chr M χ).comp (a.r.φ.comp a.T.toCl).toMonoidHom)) M.ρ (((MC.evAt (KuriharaRatioDerivatives.chr M χ)).comp m.mc).comp (An.Two.of _ _))
    (m.conds.map ((MC.evAt (KuriharaRatioDerivatives.chr M χ)).comp m.mc)) :=
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  ⟨a.r.isRep M.small, MC.GreenLemmaOverField.KuriharaRatioStationary.at_two a.r m.toMaps M.small m.far (KuriharaRatioDerivatives.small_character M sm) (d := m.conds) rfl⟩

omit jet fit in
theorem twist_frob (χ : σ.𝒯.G →* M.Bˣ) : M.Y.twist (χ.comp (a.r.φ.comp a.T.toCl).toMonoidHom) (frob τ.q.1) = M.Y (frob τ.q.1) := by
  simp [hτ.cl, M.aim.φ]

theorem Mod.Pos.exists_ev : ∃ J : 𝕆 M.B →+* R ⊗[N.E.κ] N.E.W, (∀ b, IsUnit (M.i b) → IsUnit (J (algebraMap M.B _ b))) ∧ ∀ᶠ χ in σ.generic, Line.IsSmall χ ∧
    letI d (ξ : τ.T'.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) := J (KuriharaRatioDerivatives.der ξ ((KuriharaRatioDerivatives.tws M χ).comp (KuriharaRatioDerivatives.low hτ)) (MC.Xi D.B k.t (M.j.comp (L.CharacterCase.CharacterBoundary.unr σ.v.K)) M.y τ.T'))
    (∀ θ, M.ev χ θ = J (MC.evAt (KuriharaRatioDerivatives.chr M χ) θ)) ∧ IsUnit (M.ev χ (m.mc (MC.xi (An.Two.of _ _) M.ρ a.T m.conds))) ∧ IsUnit (d τ.lam) ∧
    ∃ u, IsUnit u ∧ a.Γ τ x η χ = d τ.ξ * u * Ring.inverse (d τ.lam * u) := by
  obtain ⟨ι, hι⟩ : ∃ ι : @AlgHom N.E.Λ M.B R CommRing.toCommSemiring _ _ M.alg (N.E.algΛ R), ⇑ι = M.i := ⟨AlgHom.mk (R := N.E.Λ) M.i M.comm, rfl⟩
  obtain ⟨J, alg, H⟩ := KuriharaRatioDerivatives.exists_integ p ι
  rw [hι] at alg H
  refine ⟨J, alg, Eventually.mono fit fun χ f => ?_⟩
  have sm : Line.IsSmall χ := σ.𝒯.onto.forall.2 fun g => by rw [← a.r.here, ← KuriharaRatioDerivatives.tw_toCl hτ.T.ge]; exact f.1.1 _
  have s := KuriharaRatioDerivatives.sm_tws_comp_low M hτ sm
  have ev (θ) : M.ev χ θ = J (MC.evAt (KuriharaRatioDerivatives.chr M χ) θ) := by
    rw [← (KuriharaRatioDerivatives.small_character M sm).ev, ← H θ (GenericTwists.isCont_small (KuriharaRatioDerivatives.small_character M sm)), Order.ev]; exact congrArg _ (funext fun g => (KuriharaRatioDerivatives.i_ofO M _).symm)
  have un := KuriharaRatioDerivatives.unit_lam M hτ sm (KuriharaRatioDerivatives.fits_pt M hτ sm jet f.2)
  rw [H _ (s.cont _)] at un
  obtain ⟨z, dv⟩ := KuriharaRatioDerivatives.dvd_der hτ.T (KuriharaRatioDerivatives.small_y M) s (KuriharaRatioDerivatives.twist_y M χ hτ) (m.spc sm).1 (m.spc sm).2 (fun g => congrArg (KuriharaRatioDerivatives.tws M χ) (KuriharaRatioDerivatives.low_toCl hτ g)) hτ.lam
    (by rw [twist_frob hτ, ← M.eigen.1.eq_zero, ← KuriharaRatioDerivatives.char_Y M hτ, ModelEigenvalues.eval_char, one_smul])
  rw [← MC.map_xi] at dv
  have md := KuriharaRatioDerivatives.der_model ι k ((KuriharaRatioDerivatives.small_y M).mono (hτ.T.ge.trans τ.le'.le)) (x := x.sol.mat) (hι ▸ M.y_eq) s
  rw [hι, ← show _ = (algebraMap N.E.Λ M.B).comp ((algebraMap O N.E.Λ).comp k.j) from M.j_eq, H _ (GenericTwists.isCont_small s), s.ev, z] at md
  obtain ⟨u, hu, e⟩ := md J.map_zero
  refine ⟨sm, ev, by rw [ev]; exact isUnit_of_dvd_unit (J.toMonoidHom.map_dvd dv) un, un, u, hu, ?_⟩
  simp only [CommonLineData.Γ, CommonLineData.ratio, KuriharaRatioDerivatives.fn_eq M hτ sm, e, H _ (s.cont _), KuriharaRatioDerivatives.der]

theorem Mod.Pos.isUnit_xi : IsUnit (M.toQ σ (m.edge (MC.xi (An.Two.of _ _) M.ρ a.T m.conds))) :=
  (m.exists_ev jet hτ fit).elim fun _ h => (M.isUnit_iff m.toMaps _).2 (h.2.mono fun _ h => h.2.2.1)

theorem Mod.Pos.ratio {e ℓ : _ → M.B} (he : M.Y (frob τ.q.1) *ᵥ e = e) (hℓ : ℓ ᵥ* M.Y (frob τ.q.1) = ℓ) (ne : M.res (ℓ ⬝ᵥ e) ≠ 0)
    {s : An.Two σ.𝒯.E M.B} (un : IsUnit (M.toQ σ (m.edge s))) {w} (h : IsGreen M.ρ a.T τ.q.1 (An.Two.of _ _) m.conds (s • algebraMap M.B _ ∘ e) w) :
    letI ξ (g) := padicIntHom p M.B (τ.ξ (τ.T'.toCl g)).toAdd
    ∀ᶠ χ in σ.generic, a.Γ τ x η χ * M.ev χ (m.mc ((ℓ ⬝ᵥ e) • s)) = M.ev χ (m.mc (ξ (frob τ.q.1) • (ℓ ⬝ᵥ e) • s - ξ (tau τ.q.1) • ∑ n, ℓ n • w n)) := by
  obtain ⟨J, alg, H⟩ := m.exists_ev jet hτ fit
  have eig := MC.GreenLemmaOverField.KuriharaRatioStationary.eig_map ((algebraMap N.Λ C).comp M.res) (J.comp (algebraMap M.B _)) (fun b n => alg b ((Lat.unit_iff_r (E := N.E)).2 (M.res_eq b ▸ n))) he hℓ
    (fun z => ne (Subtype.ext z)) fun z => M.eigen.2 (Subtype.ext (KuriharaRatioDerivatives.char_Y M hτ ▸ z))
  filter_upwards [H] with χ ⟨sm, ev, _, un, u, hu, eΓ⟩
  have sc (b) : J.comp ((MC.evAt (KuriharaRatioDerivatives.chr M χ)).comp m.mc) (algebraMap M.B _ b) = J.comp (algebraMap M.B _) b := by
    simp only [RingHom.comp_apply]
    rw [← show _ = algebraMap M.B (An.Two σ.𝒯.E M.B) b from m.away_of (.C b), m.mc_away σ.𝒯.ℓ_eq, MC.evAt, ArtinAllFields.Pt.ofChr_algebraMap, MC.𝕆.of_C, RingHom.id_apply]
  rw [← twist_frob hτ (KuriharaRatioDerivatives.chr M χ)] at eig
  rw [ev, ev]
  exact ratio_aux _ _ sc un hu eΓ (KuriharaRatioDerivatives.der_eq hτ.T (KuriharaRatioDerivatives.small_y M) (KuriharaRatioDerivatives.sm_tws_comp_low M hτ sm) (KuriharaRatioDerivatives.twist_y M χ hτ) (m.spc sm).1 (m.spc sm).2
    (fun g n => by
      obtain ⟨w, o, i⟩ := id n
      simp [M.small.isRep.unr g n, show a.T.toCl g = 1 from (cl_coe g).symm.trans (cl_eq_one_of_mem_I o i)]) J eig (h.map _)
    (a := J.comp ((MC.evAt (KuriharaRatioDerivatives.chr M χ)).comp m.mc) s) (funext fun n => ((J.comp ((MC.evAt (KuriharaRatioDerivatives.chr M χ)).comp m.mc)).map_mul s _).trans (congrArg _ (sc (e n)))))

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma
