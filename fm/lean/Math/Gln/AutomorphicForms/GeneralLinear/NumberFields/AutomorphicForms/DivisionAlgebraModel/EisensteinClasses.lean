import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.RamifiedPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.UltrametricMatrices
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.MaximalSubfields
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.SkolemNoether

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open SteinbergForms (Base Cyclic F n ℓ Alg Mat reducedNorm₂ reducedCharpoly baseReducedCharpoly baseReducedNorm unitReducedNorm Ramified)
namespace Iso
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Pl F)} (A : Away n S B)
open SteinbergForms.Definite.Orbits
open SteinbergForms.Away (proj projₐ adele)

lemma adele_proj (z) : adele (proj S z) = cut S z := (adelic_analysis_basis_statement F).ext _ _ (SteinbergForms.Away.arch_proj z) fun v => by
  rw [IwahoriNormaliser.finiteComponent_cut]; split_ifs with h; exacts [SteinbergForms.Away.ev_adele h _, SteinbergForms.Away.ev_proj h z]
lemma proj_cut (x : Mat (Ad F)) : (proj S).mapMatrix (cut S 1 • x) = (proj S).mapMatrix x := by
  ext a b : 1; simp [← adele_proj, SteinbergForms.Away.proj_adele]
def rho : Alg B (Ad F) →+* Mat (SteinbergForms.Away S) where
  toFun x := (proj S).mapMatrix (th A x)
  map_one' := by rw [th_one, proj_cut, map_one]
  map_mul' x y := by rw [th_mul, map_mul]
  map_zero' := by simp
  map_add' x y := by rw [map_add, map_add]
lemma rho_smul (z : Ad F) (x) : rho A (z • x) = proj S z • rho A x := by ext a b : 1; simp [rho]
lemma rho_alg (z : Ad F) : rho A (algebraMap _ _ z) = algebraMap _ _ (proj S z) := by simp only [Algebra.algebraMap_eq_smul_one, rho_smul, map_one]
lemma charpoly_rho (x) : (rho A x).charpoly = reducedCharpoly (Alg.map (projₐ S) x) := (SteinbergForms.charpoly_eq_map_reducedCharpoly _ _ (rho_alg A) x).trans (SteinbergForms.reducedCharpoly_map (projₐ S) x).symm
lemma isConj_rho {x y} (s : (rho A x).charpoly.Separable) (e : (rho A y).charpoly = (rho A x).charpoly) : IsConj (rho A x) (rho A y) := by
  let ρ : Alg B (SteinbergForms.Away S) →+* Mat (SteinbergForms.Away S) := Alg.lift (.id _) ((rho A).comp (Alg.of _)) fun a => by
    rw [RingHom.comp_apply, Alg.of_algebraMap, rho_alg]; rfl
  have k (x) : ρ (Alg.map (projₐ S) x) = rho A x := by induction x using Alg.induction <;> simp [ρ, rho_smul, *]
  simp only [charpoly_rho] at s e
  simpa only [← k] using! ρ.toMonoidHom.map_isConj ((exchange_away S).isConj s e)
lemma emb_proj (g : G F n) : emb adele (GeneralLinearGroup.map (proj S) g) = off S g := by
  ext a b : 2; rw [IwahoriNormaliser.off_val, ← adele_proj, map_sub, show proj S ((1 : Mat _) a b) = _ from congrFun₂ (proj S).mapMatrix.map_one a b]; rfl
lemma conj_iff {x y : AwayPartTimesOrders n S} : IsConj x y ↔ IsConj ((proj S).mapMatrix x.1.1.val) ((proj S).mapMatrix y.1.1.val) ∧ x.2 = y.2 := by
  refine ⟨fun h => ⟨((proj S).mapMatrix.toMonoidHom.map_isConj ((Units.coeHom _).map_isConj ((Subgroup.subtype _).map_isConj ((MonoidHom.fst ..).map_isConj h))) :),
    isConj_iff_eq.1 ((MonoidHom.snd ..).map_isConj h)⟩, fun ⟨⟨c, h⟩, e⟩ => isConj_iff.2 ⟨(⟨emb adele c, (IwahoriNormaliser.mem_range S _).2 fun v k => ?_⟩, 1), Prod.ext (Subtype.ext ?_) (by simpa)⟩⟩
  · ext a b : 2
    exact (map_add (pv v) ..).trans ((congrArg _ (SteinbergForms.Away.ev_adele k _)).trans (by simp [one_apply, apply_ite (pv v)]))
  · have o (x : AwayPartTimesOrders n S) := (emb_proj x.1.1).trans (IwahoriNormaliser.off_eq S ((IwahoriNormaliser.mem_range S _).1 x.1.2))
    refine mul_inv_eq_iff_eq_mul.2 (?_ : emb adele c * x.1.1 = y.1.1 * emb adele c)
    rw [← o x, ← o y, ← map_mul, ← map_mul]
    exact congrArg _ (Units.ext h)
lemma charpoly_of (δ : B) : (rho A (Alg.of _ δ)).charpoly = (baseReducedCharpoly δ).map (algebraMap F _) := by rw [charpoly_rho, Alg.map_of, SteinbergForms.reducedCharpoly_of]

variable (B) in
lemma exists_prdD_eq_of_irreducible {f : F[X]} (mo : f.Monic) (d : f.natDegree = n) (i : Irreducible f)
    (h : ∀ v : Pl F, (ℓ : 𝓞 F) ∈ v.asIdeal → Irreducible (f.map (algebraMap F (v.adicCompletion F)))) : ∃ x : B, baseReducedCharpoly x = f := by
  have := Fact.mk i
  let b := AdjoinRoot.powerBasis i.ne_zero
  have := b.finite
  have := NumberField.of_module_finite F (AdjoinRoot f)
  have m : minpoly F b.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic mo
  obtain ⟨φ⟩ := Cyclic.nonempty_algHom_of_subsingleton B (b.finrank.trans d) fun v l _ => subsingleton_primesOver b (by rw [m]; exact h v l)
  refine ⟨φ b.gen, eq_of_monic_of_dvd_of_natDegree_le mo (SteinbergForms.monic_reducedCharpoly _) ?_ ((SteinbergForms.natDegree_reducedCharpoly _).trans d.symm).le⟩
  exact ((minpoly.algHom_eq φ φ.injective _).trans m).symm.dvd.trans (minpoly.dvd _ _ (aeval_reducedCharpoly_self _))

lemma eis {v : Pl F} (h : Ramified B v) {x : Alg B (v.adicCompletion F)} (e : ‖reducedNorm₂ x‖ = (q v)⁻¹) : Eis v (reducedCharpoly x) := by
  have l : 1 < q v := GaussianFoundations.Ideles.one_lt_pnorm' v
  replace e : ‖(reducedCharpoly x).coeff 0‖ = (q v)⁻¹ := by simpa [SteinbergForms.reducedNorm_apply₂] using e
  have i := irreducible_reducedCharpoly_alg (x := x) (fun _ => h.eq_zero) fun f k t p => by
    rw [p, coeff_zero_eq_eval_zero, eval_pow, norm_pow] at e
    obtain ⟨j, w⟩ := GaussianFoundations.Ideles.exists_norm_eq_zpow (y := f.eval 0) fun z => by
      rw [z, norm_zero, zero_pow (by omega)] at e; exact (inv_pos.2 (one_pos.trans l)).ne e
    rw [w, ← _root_.zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_neg_one] at e
    have := Int.eq_one_or_neg_one_of_mul_eq_neg_one' (zpow_right_injective₀ (one_pos.trans l) l.ne' e)
    omega
  refine ⟨SteinbergForms.monic_reducedCharpoly x, e, fun k t => ?_⟩
  obtain ⟨a, z⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (v.adicCompletion F)) _ i.degree_pos.ne'
  have s := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (v.adicCompletion F) _ a
  rw [spectralNorm, ← minpoly.eq_of_irreducible_of_monic i z (SteinbergForms.monic_reducedCharpoly x), e] at s
  have := ((le_ciSup (spectralValueTerms_bddAbove _) k).trans_eq s).trans_lt
    (Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ l) (one_div_pos.2 (Nat.cast_pos.2 (Nat.zero_lt_of_lt t))))
  rwa [spectralValueTerms_of_lt_natDegree _ t, Real.rpow_lt_one_iff' (norm_nonneg _) (one_div_pos.2 (sub_pos.2 (Nat.cast_lt.2 t)))] at this

lemma det_eq {γ : Mat F} {δ : B} (e : baseReducedCharpoly δ = γ.charpoly) : γ.det = baseReducedNorm δ := by rw [det_eq_sign_charpoly_coeff, ← e, Fintype.card_fin]; rfl

variable {A} {r : (Alg B (Ad F))ˣ →* AwayPartTimesOrders n S} (R : IsAwayPartOrdersMap A r)
include R

lemma proj_r (x) : (proj S).mapMatrix (r x).1.1.val = rho A x.val := by
  rw [(R x).1, map_add, map_one, ← eq_sub_iff_add_eq', ← map_one (rho A), ← map_sub]; rfl
lemma isConj_nu {γ : GL (Fin n) F} {δ : Bˣ} (i : Irreducible (baseReducedCharpoly δ.val)) (e : baseReducedCharpoly δ.val = γ.val.charpoly) : IsConj (nu n S (rat γ)) (r (Alg.unitOf _ δ)) := by
  have k : rho A (sg A (rat γ).val) = (proj S).mapMatrix (rat γ).val := (congrArg _ (coordinates_section_eq_cut_smul ..)).trans (proj_cut _)
  refine conj_iff.2 ⟨?_, .trans (congrArg (ordersOn₂ S) (Units.ext ?_)) (R _).2.symm⟩
  · rw [proj_r R, show (nu n S (rat γ)).1.1.val = _ from off_val _, map_add, proj_cut, ← map_add, add_sub_cancel, ← k]
    refine (isConj_rho A (charpoly_of A _ ▸ i.separable.map) ?_).symm
    rw [SteinbergForms.val_unitAddr, charpoly_of, k, e, ← charpoly_map]; rfl
  · rw [SteinbergForms.val_unitNrd, SteinbergForms.val_unitAddr, SteinbergForms.reducedNorm_of₂, ← det_eq e]; exact (RingHom.map_det ..).symm
lemma reducedCharpoly_eq_of_isConj₂ {δ δ₁ : Bˣ} (h : IsConj (r (Alg.unitOf _ δ)) (r (Alg.unitOf _ δ₁))) : baseReducedCharpoly δ₁.val = baseReducedCharpoly δ.val := by
  obtain ⟨c, e⟩ := (conj_iff.1 h).1
  rw [proj_r R, proj_r R, SemiconjBy, ← Units.mul_inv_eq_iff_eq_mul] at e
  refine map_injective _ (algebraMap F (SteinbergForms.Away S)).injective ?_
  rw [← charpoly_of A, ← charpoly_of A, ← SteinbergForms.val_unitAddr, ← e, coe_units_inv, charpoly_units_conj]; rfl

end Iso
open Iso SteinbergForms.Definite.Orbits

theorem eisenstein_conjugacy_classes : EisensteinConjugacyClasses := fun B _ _ _ S _ I hS _ ho A r R => by
  obtain ⟨u, hu⟩ := SteinbergForms.Hasse.exists_over F ℓ
  have irr {f : F[X]} (mo : f.Monic) (h : ∀ v ∈ S, Eis v (f.map (algebraMap F _))) : Irreducible f :=
    mo.irreducible_of_irreducible_map _ _ ((I u).irr _ (h u ((hS u).2 hu)))
  refine ⟨fun γ h => ?_, fun δ h => ?_⟩
  · have i := irr (charpoly_monic _) h
    obtain ⟨x, e⟩ := exists_prdD_eq_of_irreducible B (charpoly_monic γ.val) (by simp) i fun v m => (I v).irr _ (h v ((hS v).2 m))
    exact ⟨.mk0 x (mt SteinbergForms.baseReducedNorm_eq_zero.2 (det_eq e ▸ (GeneralLinearGroup.det γ).ne_zero)), isConj_nu (A := A) R (e ▸ i) e⟩
  have E : ∀ v ∈ S, Eis v ((baseReducedCharpoly δ.val).map (algebraMap F _)) := fun v m => by
    rw [← SteinbergForms.reducedCharpoly_of]
    refine eis (ramified ((hS v).1 m) (ho v m)) ?_
    rw [← Alg.map_of (finiteComponentAlgHom v), SteinbergForms.reducedNorm_map₃, ← _root_.zpow_neg_one]
    exact (ords_eq_iff_norm (unitReducedNorm (Alg.unitOf _ δ)) ⟨v, m⟩ 1).1 (congrFun ((R (ofD F B δ)).2.symm.trans h) ⟨v, m⟩ :)
  have i := irr (SteinbergForms.monic_reducedCharpoly _) E
  refine ⟨?_, fun δ₁ c => ?_, fun d c => (exists_aeval i (Commute.units_val c)).imp fun _ => .symm⟩
  · obtain ⟨γ, e⟩ := IwahoriMatrixBounds.ex_charpoly (p := baseReducedCharpoly δ.val) (SteinbergForms.monic_reducedCharpoly _) (SteinbergForms.natDegree_reducedCharpoly _)
    exact ⟨.mkOfDetNeZero γ (det_eq e.symm ▸ mt SteinbergForms.baseReducedNorm_eq_zero.1 δ.ne_zero), fun v m => by simpa [e] using E v m, isConj_nu (A := A) R i e.symm⟩
  · obtain ⟨a, e⟩ := isConj_of_reducedCharpoly_eq i (reducedCharpoly_eq_of_isConj₂ (A := A) R c)
    exact isConj_iff.2 ⟨a, mul_inv_eq_iff_eq_mul.2 (Units.ext e)⟩

end GeneralLinearForms.JacquetLanglandsSteinberg
