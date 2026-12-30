import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.WideTori.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedIdealMembership
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
noncomputable section
namespace ArtinSoluble.L.Rep.WideToriPoints
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R A k : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R] [CommRing A]
  [CA.IsCNL A] [Field k] [Algebra A k] [Algebra A R] {S : Lev D.K} {x : 𝔸 D.B Λ S →+* R} {g γ : D.GK} {w : Place p}
  {ρ : Det D.GK (ZMod p) Λ} {r : MatRep D.GK (ZMod p) R}

theorem x_at (x : 𝔸 D.B Λ S →+* R) (g P) : x (at' D.B S g P) = P.eval₂ (x.comp (algebraMap Λ _)) (chi x g) := hom_eval₂ _ _ _ _

theorem tw_apply (b g) : tw x b r g = (x (algebraMap Λ _ (D.branch Λ b g)) * chi x g) • r g := by
  rw [D.map_branch, D.map_branch]; rfl

theorem branch_ramKer (b) (h : g.1 ∈ ramKer D.K D.pR) : D.branch R b g = 1 :=
  ArtinSoluble.R.Main.branch_eq_one _ b <| (ramKer_le_iff (L := D.Kω.toSubgroup) D.isGoodModulus_basePlaces.stable D.Kω.isClosed).2
    (fun w _ _ m => D.K1_le_Kω (D.K1_unram w ⟨m.1, D.K_le_F m.2⟩)) h

theorem eps_ramKer (h : g.1 ∈ ramKer D.K D.pR) : eps p g = 1 :=
  (ramKer_le_iff (L := (eps p).toMonoidHom.ker) D.isGoodModulus_basePlaces.stable (isClosed_singleton.preimage (eps p).continuous)).2
    (fun _ n _ m => Place.eps_eq_one_of_mem_I (fun h => n (.inl h)) m.1) h

theorem poly_ramKer {H} (hρ : IsDet ρ H) (γ) (h : g.1 ∈ ramKer D.K D.pR) : ρ.poly (γ * g) = ρ.poly γ := by
  let N : Subgroup D.GK := ⟨⟨⟨{g | ∀ h, ρ.poly (g * h) = ρ.poly h}, fun a b h => by rw [mul_assoc, a, b]⟩, fun h => by rw [one_mul]⟩,
    fun {g} a h => by rw [← a, mul_inv_cancel_left]⟩
  refine (ρ.poly_mul_comm _ _).trans (mem_of_mem_ramKer (H := N) D.isGoodModulus_basePlaces.stable ?_ hρ.unr h γ)
  change IsClosed {g | ∀ h, ρ.poly (g * h) = ρ.poly h}
  simp only [Polynomial.ext_iff, Set.setOf_forall]
  exact isClosed_iInter fun h => isClosed_iInter fun i => ((hρ.cont i).isClosed_eq (.const _)).preimage (continuous_id.mul continuous_const)

theorem spans_tw [IsLocalRing R] (irr : (Det.of r).Irreducible) (b) :
    Submodule.span (ResidueField R) (.range ((tw x b r).base (ResidueField R))) = ⊤ := by
  have := irr.map (residue R)
  rw [Det.map_of] at this
  rw [eq_top_iff, ← this.span_eq_top, Submodule.span_le, tw]
  generalize D.branch R b * chi x = χ
  rintro _ ⟨g, rfl⟩
  exact (Submodule.smul_mem_iff _ ((χ g).isUnit.map (residue R)).ne_zero).1 (Submodule.subset_span ⟨g, by ext; simp⟩)

theorem regular_of_base {K : LimitField p} {ν k' : Type} [Fintype ν] [DecidableEq ν] [Field k'] [Algebra A k'] [Algebra k k']
    [IsScalarTower A k k'] {W : MatRep K.toSubgroup ν k} {S} (h : Regular A (W.base k') S) (rep : W.IsRep A S) : Regular A W S := by
  have inv (W : MatRep K.toSubgroup ν k) {w : Place p} (h : localInv (W.base k').lin w = ⊥) : localInv W.lin w = ⊥ :=
    eq_bot_iff.2 fun y hy => _root_.funext fun i => (_root_.map_eq_zero (algebraMap k k')).1 <| congrFun (h.le (x := algebraMap k k' ∘ y)
      fun g hg => _root_.funext fun i => (RingHom.map_mulVec _ _ _ _).symm.trans (congrArg _ (congrFun (hy g hg) i))) i
  refine ⟨h.odd, h.complex, h.level, h.tame, rep, ?_, fun w m => ⟨inv _ (h.inv w m).1, inv _ (by rw [← MatRep.tate_base]; exact (h.inv w m).2)⟩⟩
  exact (Det.irreducible_iff.2 ((Det.irreducibleAt_of_span (G₀ := ⊤) (Det.map_of W (algebraMap k k'))
    (by rw [Subgroup.coe_top, Set.image_univ]; exact h.spans)).mono le_rfl (maximalIdeal_eq_bot.trans_le bot_le))).span_eq_top

variable (j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A) [IsLocalHom j] (hj : ∀ a, x (algebraMap _ _ a) = algebraMap A R (j a))
include hj

theorem isRep_tw (hS : D.IsGoodModulus S.S) (rep : r.IsRep A D.pR) (b) : (tw x b r).IsRep A S.S := by
  let _ := j.toAlgebra
  let _ := (x.comp (algebraMap (Iwasawa Λ (Torus D.K.toSubgroup S.S)) _)).toAlgebra
  have : IsScalarTower (Iwasawa Λ (Torus D.K.toSubgroup S.S)) A R := .of_algebraMap_eq hj
  rw [show tw x b r = (r.twist (chi x)).twist (D.branch R b) from MonoidHom.ext fun g => mul_smul (D.branch R b g).1 (chi x g).1 (r g)]
  have c : IsCont A fun g => (D.branch A b g : A) := isCont_char_iff.2 fun n => by
    filter_upwards [(D.Kω.isOpen.preimage (continuous_subtype_val (p := (· ∈ D.K.toSubgroup)))).mem_nhds (x := (1 : D.GK)) D.Kω.one_mem] with g hg
    simp [ArtinSoluble.R.Main.branch_eq_one D.toR b hg]
  refine .twist ?_ ((c.algebraMap R).congr fun g => D.map_branch _ b g)
    fun g ⟨w, _, hg⟩ => ArtinSoluble.R.Main.branch_eq_one _ b (D.K1_le_Kω (D.K1_unram w ⟨hg, D.K_le_F g.2⟩))
  exact (rep.mono (Set.union_subset hS.pPlaces_subset hS.R_subset)).twist ((Fix.chi_cont (D := D.toR) x fun _ => rfl).extend
    (by simp only [ringJacobson_eq_maximalIdeal]; exact fun a => map_nonunit j a)) fun g ⟨w, a, b⟩ => Fix.chi_unr x a b

variable (hr : ρ.map (x.comp (algebraMap Λ _)) = .of r)
include hr

theorem isRep_of {H} (hρ : IsDet ρ H) (irr : (Det.of r).Irreducible) : r.IsRep A D.pR := by
  let _ := (j.comp (algebraMap Λ _)).toAlgebra
  let _ := (x.comp (algebraMap Λ _)).toAlgebra
  have : IsScalarTower Λ A R := .of_algebraMap_eq fun a => (congrArg x (IsScalarTower.algebraMap_apply _ _ _ a)).trans (hj _)
  have : IsLocalHom (algebraMap Λ A) := RingHom.isLocalHom_comp j _
  have poly (g) : (ρ.poly g).map (algebraMap Λ R) = (r g).charpolyRev := congrArg (·.poly g) hr
  have tr (g) : (r g).trace = -algebraMap Λ R ((ρ.poly g).coeff 1) := by rw [← coeff_map, poly]; simp
  have rep : r.IsRep Λ D.pR := ⟨PComplete.mem_maximalIdeal p Λ, irr.cont (by simpa only [tr] using ((hρ.cont 1).algebraMap R).neg),
    fun g hg => irr.ext fun k => by rw [mul_one, Matrix.trace_mul_comm, ← map_mul, tr, tr, hρ.unr g hg]⟩
  exact rep.extend A

variable [IsLocalRing R]

theorem no_inv (b) (gD : g.1 ∈ w.D) (un : ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' D.B S g P))) :
    localInv ((tw x b r).base (ResidueField R)).lin w = ⊥ ∧ localInv (((tw x b r).base (ResidueField R)).tate A).lin w = ⊥ := by
  let _ := (j.comp (algebraMap Λ _)).toAlgebra
  let _ := (x.comp (algebraMap Λ _)).toAlgebra
  have : IsScalarTower Λ A R := .of_algebraMap_eq fun a => (congrArg x (IsScalarTower.algebraMap_apply _ _ _ a)).trans (hj _)
  have : IsLocalHom (algebraMap Λ A) := RingHom.isLocalHom_comp j _
  have k (c : Λ) : (1 - algebraMap Λ (ResidueField R) c • (tw x b r).base (ResidueField R) g).det ≠ 0 := by
    have := ((un ((ρ.poly g).comp (C (c * (D.branch Λ b g).1) * X)) (by simpa [coeff_zero_eq_eval_zero] using ρ.coeff_zero g)).map (residue R)).ne_zero
    rw [x_at, eval₂_comp, ← eval_map, ← Det.map_poly, hr, Det.of_poly, Amitsur.eval_charpolyRev, RingHom.map_det, map_sub, map_one, eval₂_mul, eval₂_C,
      eval₂_X, map_mul, mul_assoc, mul_smul, x.comp_apply, x.comp_apply, ← tw_apply] at this
    exact this
  constructor <;> refine eq_bot_iff.2 fun y hy => ?_
  · refine Matrix.eq_zero_of_mulVec_eq_zero (k 1) ?_
    rw [map_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    exact (hy g gD).symm
  · refine Matrix.eq_zero_of_vecMul_eq_zero (k (epsChar D.K.toSubgroup Λ Λ g⁻¹)) ?_
    have := hy g⁻¹ (inv_mem gD)
    rw [MatRep.lin_apply, MatRep.tate_apply, inv_inv, epsChar_extend (PComplete.mem_maximalIdeal p Λ), ← map_epsChar (Algebra.ofId Λ _),
      ← Matrix.transpose_smul, Matrix.mulVec_transpose] at this
    rw [Matrix.vecMul_sub, Matrix.vecMul_one, sub_eq_zero]
    exact this.symm

theorem localInv_twist_eq_bot (b) : ∀ w ∈ pPlaces p,
    localInv ((tw x b r).base (ResidueField R)).lin w = ⊥ ∧ localInv (((tw x b r).base (ResidueField R)).tate A).lin w = ⊥ := by
  intro w hw
  obtain ⟨y, i, k, n⟩ := D.B.exists_ell_ne D.K hw
  lift y to D.GK using k
  have u := fun (P : Λ[X]) (h : P.coeff 0 = 1) => (isUnit_at (S := S) (g := y) (mem_D hw i) n h).map x
  exact no_inv j hj hr b (w.I_le_D i) u

end ArtinSoluble.L.Rep.WideToriPoints
