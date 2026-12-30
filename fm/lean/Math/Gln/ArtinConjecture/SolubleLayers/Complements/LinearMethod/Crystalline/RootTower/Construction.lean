import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Jets.Construction
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.RootTower.Relations
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineJets
open Lines Main.CrystallineBoundaryPoints

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} (M : Model G B)
  {C A A₀ Q : Type} [NormedField C] [NormedAlgebra (PadicAlgCl J.p) C] [NormedCommRing A] [NormedAlgebra C A] [NormedAlgebra (Ultra ℂ_[J.p]) C]
  [CommRing Q] [IsLocalRing Q] [Algebra c.Ep Q] [FiniteDimensional c.Ep Q] [CommRing A₀] [IsLocalRing A₀] [Algebra (PadicAlgCl J.p) A₀] [Module.Finite (PadicAlgCl J.p) A₀]
  {a : Q →ₐ[c.Ep] c.Ep} {f : G.fam.TT →+* Q} {r : MatRep M.S.GK (ZMod J.p) Q} (hF : Main.FamilyTheorems) (h : OfGerm a f) (hr : IsLift M a f r) {q : Q →+* A}
  (tow : ∀ x, algebraMap (Ultra ℂ_[J.p]) C (algebraMap ℂ_[J.p] _ (algebraMap (PadicAlgCl J.p) _ x)) = algebraMap _ C x)
  (hq : ∀ x, q (algebraMap c.Ep Q x) = algebraMap C A (algebraMap (PadicAlgCl J.p) C x.1)) (bs : Bases c.Ep C q)
include hF h hr tow hq bs

theorem exists_orderW : ∃ (Λ : Type) (_ : CommRing Λ) (_ : CA.IsCNL Λ) (_ : PComplete J.p Λ) (_ : Algebra (Fam.Coef.mk c.Ep).WW Λ) (ι : Λ →+* A) (z : M.Y.𝕋W →+* Λ)
    (ρ : MatRep M.S.GK (ZMod J.p) Λ), IsPoint ι ∧ (∀ x : (Fam.Coef.mk c.Ep).WW, ι (algebraMap _ Λ x) = algebraMap C A (algebraMap _ C x.1)) ∧
    (∃ (d : ℕ) (e : Module.Basis (Fin d) (Fam.Coef.mk c.Ep).WW Λ) (f : Module.Basis (Fin d) C A), ∀ k, ι (e k) = f k) ∧ IsLocalHom z ∧
    (∀ x, ι (z (algebraMap M.Y.𝕋 _ x)) = q (f (M.e x))) ∧ (∀ x, z (M.cst x) = algebraMap _ Λ x) ∧ ρ.IsRep Λ M.S.pR ∧ ∀ g i k, ι (ρ g i k) = q (r g i k) := by
  obtain ⟨⟨_, _, -, -, unit, -⟩, -⟩ := Fam.Partner.moreF.rings J c
  have : IsDiscreteValuationRing M.Y.O := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing M.eO.symm
  let _ : Algebra M.Y.O c.Ep := ((toQ M.toMain).codRestrict c.Ep fun o => (M.eO o).2.1).toAlgebra
  have : IsFractionRing M.Y.O c.Ep := isFractionRing_of_norm (fun x y e => toQ_injective M.toMain congr($e.1))
    fun x n => by obtain ⟨o, e⟩ := M.eO.surjective ⟨x, x.2, n⟩; have e := congrArg Subtype.val e; exact ⟨o, Subtype.ext e⟩
  let _ := ((algebraMap c.Ep Q).comp (algebraMap M.Y.O _)).toAlgebra
  have : IsScalarTower M.Y.O c.Ep Q := .of_algebraMap_eq' rfl
  let _ := (ofO M.toMain).toAlgebra
  let _ := (f.comp M.e.toRingHom).toAlgebra
  have : IsScalarTower M.Y.O M.Y.𝕋 Q := .of_algebraMap_eq fun o => ((congrArg f (e_ofO_eq_algebraMap M.toMain o)).trans (h.lin _)).symm
  have : CA.IsCNL (Fam.Coef.mk c.Ep).WW := {}
  exact exists_order (O := M.Y.O) ⟨M.Y.origin, fun o => show M.Y.origin (ofO M.toMain o) = o by simp [R.Family.origin, axis_ofO_eq_algebraMap]⟩ a (fun _ => nil_of a)
    (fun t => Subtype.ext ((h.res _).trans congr($(origin_e M.toMain t).1))) hr.rep (fun g i j => ⟨_, Subtype.ext (hr.seed g i j).symm⟩)
    (W := (Fam.Coef.mk c.Ep).WW) (i := (Fam.Tr.oW _).comp (Fam.Tr.toO M.toMain))
    ⟨fun o u => (isUnit_map_iff M.eO o).1 ((unit _).2 (le_antisymm (M.eO o).2.2 (not_lt.1 fun l => Fam.Tr.not_unit (o := Fam.Tr.toO M.toMain o) l u)))⟩ (scalars M hF)
    (isPoint_const _ C) q (fun o => (hq _).trans (congrArg _ (tow _).symm)) bs

variable [NormedAlgebra (PadicAlgCl J.p) A] [IsScalarTower (PadicAlgCl J.p) C A] [Crys.IsJet C A]

theorem exists_fits (h2 : Main.PartB2 Δ) (cl : Claims Δ) (low : G.D.F = Δ.d9.F) (hR : R.HasRho M.Y) {a₀ : A₀ →ₐ[PadicAlgCl J.p] PadicAlgCl J.p} (V : Vert M.seed a₀)
    (i : A₀ →ₐ[PadicAlgCl J.p] A) {g} (mem : g ∈ B.E₀) (bar : g ∉ B.LimitFieldOfE) :
    ∃ (R : Root J.p C A) (z : _), Fits M R (q.comp f) (r.map q) z ∧ R.g = g ∧ R.ψ = V.ψ i := by
  obtain ⟨Λ, _, _, _, _, ι, z, σ, point, ιW, basis, loc, comp, zW, rep, ισ⟩ := exists_orderW M hF h hr tow hq bs
  have inj : Function.Injective ι := injective_of_basis (v := (algebraMap _ C).comp (Fam.Coef.mk c.Ep).WW.subtype)
    ((algebraMap (Ultra ℂ_[J.p]) C).injective.comp Subtype.val_injective) ιW basis
  obtain ⟨ρ, hρ, -⟩ := hR.existsUnique
  obtain ⟨s, hE, om, ε, good, reg⟩ := exists_refl M cl low (hR.a ρ hρ)
  have inF {G' : Main.Ground Δ c} (M' : Model G' B) {g : 𝔾 J.p} (h : toAbsoluteGalois J.p g ∈ FrobeniusInertiaGalois₂.Gal Δ.d10.Ω) : g ∈ M'.S.F :=
    (M'.fits.F _).2 (FrobeniusInertiaGalois₂.Gal_anti (h2.inOmega G').5 h)
  obtain ⟨γ, P⟩ := exists_pivot M.E_eq hρ (hR.a ρ hρ) (inF M om) hE ε good reg
  have ch : (σ γ).charpoly.map ι = (((ρ.poly γ).reflect J.p).map (f.comp M.e.toRingHom)).map q := by
    rw [← Matrix.charpoly_map, show (σ γ).map ι = (r γ).map q from Matrix.ext (ισ γ), Matrix.charpoly_map, D.FamilyExistence₇.charpoly_eq (hr.det ρ hρ), ZMod.card]
  refine ⟨{
      D := M.setting, seed := M.seed, g, g_mem := mem, g_bar := bar
      W := ⟨(Fam.Coef.mk c.Ep).WW, _, isPoint_const _ C, fun u m => ⟨⟨_, unr_mem _ m⟩, tow u⟩⟩
      Λ, ι, point, ι_eq := ιW, basis, ρ := σ, rep, ρ_seed := fun g i j => ?_
      ψ := V.ψ i, ψ_mul := V.ψ_mul i, ψ_cont := V.ψ_cont i, ψ_smul := V.ψ_smul i, ψ_red := fun w _ j x _ => ?_, ψ_inertia := V.ψ_inertia i, ψ_algebraic := fun w _ j => ?_
      γ, γ_mem := P.mem, eps_γ := P.eps, ell_γ := P.ell, root := inj ?_, simple := ?_ }, z,
    ⟨rfl, rfl, rfl, inj, loc, fun w => (congrArg ι (zW w)).trans (ιW w), comp, fun g => Matrix.ext (ισ _), fun G' M' d a ha =>
      P.above _ _ _ (d.isBaseChange M M' h2) (d.K_eq M M') (d.fixedPlaces_eq M M') (M'.E_eq.trans M.E_eq.symm) a ha (inF M' ?_)⟩, rfl, rfl⟩
  · rw [ισ, red_eq a _ q hq, hr.seed, M.seed_eq, apply_ite (toQ _), apply_ite (algebraMap (PadicAlgCl J.p) C), map_zero, map_zero]; rfl
  · have := red_eq a₀ (IsJet.r (C := C)) (i : A₀ →+* A) fun x => (i.commutes x).trans (IsScalarTower.algebraMap_apply _ C A x)
    rw [V.coe_ψ, ← map_smul]
    exact (this _).trans (by rw [map_smul, Unip.red, smul_eq_mul, mul_one])
  · let _ := ((algebraMap C A).comp ((algebraMap (PadicAlgCl J.p) C).comp (algebraMap ℚ_[J.p] _))).toAlgebra
    have : IsScalarTower ℚ_[J.p] (PadicAlgCl J.p) A := .of_algebraMap_eq fun _ => (IsScalarTower.algebraMap_apply (PadicAlgCl J.p) C A _).symm
    exact (V.ψ_algebraic i c.Ep (fun j x => by rw [M.seed_eq]; exact (M.eO _).2.1) w j).imp fun _ k => ⟨k.1, Set.forall_mem_image.2 fun x _ => k.2 x⟩
  · rw [← Polynomial.eval_one_map, ch]; simp only [Polynomial.eval_one_map, P.root, RingHom.map_zero]
  · rw [← Polynomial.eval_one_map, ← Polynomial.derivative_map, ch]
    simp only [Polynomial.eval_one_map, Polynomial.derivative_map]
    exact ((unit_iff a).2 fun e => P.simple (M.eO.map_eq_zero_iff.1 (Subtype.ext (by rw [← origin_e, ← h.res]; exact congrArg Subtype.val e)))).map q
  · rw [map_mul, map_mul, map_inv]
    exact R.Construct.conj_Ω Δ.d10 (low ▸ (M.fits.F _).1 (M.S.K_le_F ha)) om

end ArtinSoluble.L.Crys.CrystallineJets
