import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.ClassGroupWeil
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Semisimple
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Action
import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Homology

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Filter Matrix Polynomial Reduction Reduction.Homology

namespace HomologySum
variable {L : Type} [Field L] [NumberField L] {p N : ℕ} [Fact p.Prime]

theorem actsSemisimply (faltings : ProPGrothendieck.FW.F1) {κ F : Type} [Field κ] [CharZero κ] [Algebra L κ]
    [IsAlgClosure L κ] [Field F] [Algebra κ F] {J : Finset F} (hJ : IsForm L κ J)
    (T : TateModule L κ J p) : Semisimple.ActsSemisimply T.ρ := by
  classical
  have : IsAlgClosure ℚ κ := ⟨IsAlgClosure.isAlgClosed L, .trans ℚ L κ⟩
  let β := Module.finBasis ℚ L
  let X : ProPGrothendieck.FW.Fam κ :=
    { r := 1, F _ := F, J _ := J, A := Finset.univ.image fun i => algebraMap L κ (β i)
      gen _ := ⟨hJ.adjoin, hJ.fn.2⟩ }
  let b : (Fin T.N → ℚ_[p]) →+ X.T := (Pi.constAddMonoidHom (Fin 1) _).comp T.b
  have hb : ProPGrothendieck.FW.Fam.Bs b := ⟨fun v => (Function.const_eq_zero (ι := Fin 1)).trans (T.ker v),
    fun x n hx => (T.range (x (0 : Fin 1)) n (congrFun hx _)).imp fun _ h =>
      funext (Fin.forall_fin_one.2 h)⟩
  have hon (σ : κ ≃ₐ[L] κ) {u} (hu : X.Ga σ.toRingEquiv u) : ProPGrothendieck.FW.Fam.On b b u (T.ρ σ).toLin' := by
    refine fun v => funext fun i => ?_
    obtain ⟨t, hκ, ht, hu⟩ := hu.2 i
    exact ((Jacobians.Action.pushforwardRel_symm_iff_mapTorsion hκ).1 (T.acts σ t ⟨hκ, ht⟩ v)).trans
      ((Jacobians.Action.pushforwardRel_symm_iff_mapTorsion hκ).1 (hu (b v))).symm
  intro W hW
  obtain ⟨W', hW', h⟩ := faltings κ X X p _ _ b b hb hb W <| by
    rintro M ⟨g, u, -, hu, -, hM, -⟩
    let i := (algebraMap L κ).toRatAlgHom
    have hg : (g.toRingHom.toRatAlgHom.comp i).toLinearMap = i.toLinearMap :=
      β.ext fun j => hu.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    rw [Jacobians.on_unique hb hM (hon (.ofRingEquiv (f := g) (LinearMap.congr_fun hg)) hu)]
    exact Submodule.map_le_iff_le_comap.2 (hW _)
  refine ⟨W', fun σ x hx => ?_, h⟩
  obtain ⟨u, hu⟩ := Jacobians.exists_galoisAction_torsion (X := X) (g := σ.toRingEquiv)
    (Finset.forall_mem_image.2 fun _ _ => σ.commutes _) fun _ => hJ.lifts σ
  exact hW' (_, _) ⟨_, u, u, hu, hu, hon σ hu, hon σ hu⟩ ⟨x, hx, rfl⟩

variable {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]}

theorem semisimple (faltings : ProPGrothendieck.FW.F1) (kummer : Kummer) (classGroup : ClassGroupGlobal)
    (hρ : IsCurveHomology ρ) : AbelianCuspForms.Semisimple (Galois.extend ρ) := by
  obtain ⟨C, θ, hθ, b, hb⟩ := hρ
  obtain ⟨F, _, _, i, J, hi, hJ, h⟩ := exists_geometricField C ⟨θ, hθ⟩
  obtain ⟨T, -⟩ := classGroup L F J p hJ
  obtain ⟨e, he⟩ := kummer L _ F C i p T.N T.b hi T.ker T.range
  refine (actsSemisimply faltings hJ T).of_twisted_dual ρ.toMonoidHom (e.trans b.equivFun)
    (fun σ => ?_) (PadicAlgCl p)
  obtain ⟨s, t, hs, ht, hst⟩ := h σ
  obtain ⟨c, hc, hM⟩ : ∃ c : ℚ_[p], c ≠ 0 ∧
      (LinearMap.toMatrix b b (e.conj (T.ρ σ).toLin'))ᵀ * (ρ σ).val = c • 1 :=
    ⟨_, PadicInt.coe_ne_zero.2 (cyclotomicCharacter C.Ω p s.toRingEquiv).ne_zero,
      transpose_toMatrix_mul (hb s σ hs) fun f x y hy => by
        simpa using he s t (T.ρ σ) hst (T.acts σ t ht) (e.symm f) x y hy⟩
  rw [← Units.eq_mul_inv_iff_mul_eq, smul_one_mul, ← map_inv] at hM
  refine ⟨c, hc, fun x => ?_⟩
  change _ = c • (ρ σ⁻¹).valᵀ *ᵥ b.repr (e x)
  rw [← smul_mulVec, ← transpose_smul, ← hM, transpose_transpose, LinearMap.toMatrix_mulVec_repr]
  simp

theorem eventually_frobeniusPolynomial (kummer : Kummer) (reciprocal : WeilReciprocal)
    (weil : ClassGroupWeil) (hρ : IsCurveHomology ρ) : ∀ᶠ w : Place L in cofinite, ∃ P : ℤ[X],
      (∀ z ∈ P.aroots ℂ, ‖z‖ = √(w.asIdeal.absNorm : ℝ)) ∧ FrobeniusPolynomial ρ w P := by
  obtain ⟨C, θ, hθ, b, hb⟩ := hρ
  obtain ⟨F, _, _, J, hJ, h⟩ := exists_isTwistedDual C kummer ⟨θ, hθ⟩
  obtain ⟨T, hT⟩ := weil L F J p hJ
  have hp : ∀ᶠ w : Place L in cofinite, (p : 𝓞 L) ∉ w.asIdeal := by
    simpa using Ideal.finite_factors (I := Ideal.span {(p : 𝓞 L)}) (by simpa using NeZero.ne p)
  filter_upwards [hT, hp] with w ⟨P, hroots, hP⟩ hp
  have hnorm : ∀ z ∈ P.aroots ℂ, ‖z‖ = √(w.asIdeal.absNorm : ℝ) := fun z hz => by
    rw [← hroots z (mem_aroots'.1 hz).2, Real.sqrt_sq (norm_nonneg z)]
  refine ⟨P, hnorm, fun σ hσ => ?_⟩
  obtain ⟨s, hs, hdual⟩ := h σ
  obtain ⟨B, hB, hchar, -⟩ := hdual T (hb s σ hs)
  rw [cyclotomicCharacter_eq (θ := θ) (s := s.toRingEquiv) hp hs (.refl σ) hσ,
    PadicInt.coe_natCast] at hB
  obtain ⟨𝔓, hprime, hover, hσ⟩ := hσ
  rw [hP 𝔓 hprime hover σ hσ] at hchar
  exact reciprocal _ _ _ P B _ (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
    ⟨monic_of_injective (RingHom.injective_int _) (hchar ▸ B.charpoly_monic), hnorm⟩ hchar hB

end HomologySum

theorem homologyIsSum_of (fourteen : AbelianCuspForms.GaloisFormAllNumberFields) (faltings : ProPGrothendieck.FW.F1) (kummer : Kummer)
    (reciprocal : WeilReciprocal) (classGroup : ClassGroupGlobal) (weil : ClassGroupWeil) :
    HomologyIsSum := by
  intro L _ _ p N _ ρ hρ
  obtain ⟨P, hP⟩ := skolem.1 (HomologySum.eventually_frobeniusPolynomial kummer reciprocal weil hρ)
  refine ((fourteen L p).sum N _).1 ⟨HomologySum.semisimple faltings kummer classGroup hρ, ℚ,
    inferInstance, inferInstance, Rat.castHom _, fun v => (P v).map (Int.castRingHom _), ?_⟩
  obtain ⟨C, θ, hθ, hρ⟩ := hρ
  filter_upwards [hP, homologyFinitelyRamified_of kummer classGroup L C θ p N ρ hθ hρ] with v hv hu
  refine ⟨fun 𝔓 hprime hover σ => ⟨fun hσ => ?_, fun hσ => ?_⟩, fun c => ?_⟩
  · exact Units.ext (by simp [matrixOver, hu σ ⟨𝔓, hprime, hover, hσ⟩])
  · refine (charpoly_map (ρ σ).val (algebraMap _ _)).trans ?_
    rw [hv.2 σ ⟨𝔓, hprime, hover, hσ⟩, Polynomial.map_map, Polynomial.map_map]
    exact congrArg (P v).map (RingHom.ext_int _ _)
  · rw [Polynomial.map_map, RingHom.eq_intCast' (RingHom.comp _ _)]
    exact hv.1

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
