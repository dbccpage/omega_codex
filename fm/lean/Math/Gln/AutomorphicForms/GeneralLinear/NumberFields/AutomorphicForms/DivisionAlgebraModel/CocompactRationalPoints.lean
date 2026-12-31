import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.DivisionAlgebraModel.RamifiedPlaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Normaliser
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.CocompactLattice

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open SteinbergForms (Base Cyclic F n ℓ Alg Mat reducedNorm₂ reducedCharpoly baseReducedCharpoly baseReducedNorm unitReducedNorm Ramified)
namespace Iso
variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Pl F)} (A : Away n S B)

lemma finiteComponentAlgHom_cut_one {v} (h : v ∈ S) : finiteComponentAlgHom v (cut S 1) = 0 := ite_eq_left h
lemma ext_off {x y : Alg B (Ad F)} (e : cut S 1 • x = cut S 1 • y) (h : ∀ v ∈ S, Alg.map (finiteComponentAlgHom v) x = Alg.map (finiteComponentAlgHom v) y) : x = y :=
  Alg.ext_coord fun i => by
    have k : cut S (Alg.coords x i) = cut S (Alg.coords y i) := by simpa [← IwahoriNormaliser.cut_eq] using congrArg (Alg.coords · i) e
    refine (adelic_analysis_basis_statement F).ext _ _ (congrArg pinf k :) fun v => ?_
    by_cases c : v ∈ S
    · simpa only [Alg.coord_map] using! congrArg (Alg.coords · i) (h v c)
    · simpa only [IwahoriNormaliser.finiteComponent_cut, c, ite_false] using congrArg (pv v) k
variable (B S) in
lemma sec : ∃ s : (∀ v : S, Alg B (v.1.adicCompletion F)) → Alg B (Ad F), Continuous s ∧ ∀ f, cut S 1 • s f = 0 ∧ ∀ v : S, Alg.map (finiteComponentAlgHom v.1) (s f) = f v := by
  have E := adelic_analysis_basis_statement F
  refine ⟨fun f => Alg.coords.symm fun i => ∑ v : S, ev v.1 (Alg.coords (f v) i), (map_continuous _).comp (continuous_pi fun i =>
    continuous_finsetSum _ fun v _ => (E.cont.2.2 v).2.comp (by fun_prop)), fun f => ⟨Alg.ext_coord fun i => ?_, fun v => Alg.ext_coord fun i => ?_⟩⟩
  · rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, ← IwahoriNormaliser.cut_eq, map_zero, Pi.zero_apply]
    refine E.ext _ _ (by simp [IwahoriNormaliser.infiniteComponent_cut, E.ev]) fun w => ?_
    rw [IwahoriNormaliser.finiteComponent_cut, map_zero, map_sum]
    exact ite_eq_left_iff.2 fun h => Finset.sum_eq_zero fun v _ => (E.ev ..).2.2 w fun e => h (e ▸ v.2)
  · rw [Alg.coord_map, ContinuousLinearEquiv.apply_symm_apply, map_sum]
    exact (Fintype.sum_eq_single v fun w h => (E.ev ..).2.2 v.1 (Subtype.val_injective.ne h.symm)).trans (E.ev ..).2.1
lemma map_finiteComponentAlgHom_section {v} (h : v ∈ S) (g) : Alg.map (finiteComponentAlgHom v) (sg A g) = 0 := by rw [← cut_smul_section, Alg.map_smul, finiteComponentAlgHom_cut_one h, zero_smul]

variable {A} {r : (Alg B (Ad F))ˣ →* AwayPartTimesOrders n S} (R : IsAwayPartOrdersMap A r)
include R

lemma onto : Function.Surjective r := fun ⟨⟨g, hg⟩, j⟩ => by
  obtain ⟨s, -, hs⟩ := sec B S
  have (v : S) : ∃ f : (Alg B (v.1.adicCompletion F))ˣ, ‖reducedNorm₂ f.val‖ = q v.1 ^ (-j.toAdd v) := by
    obtain ⟨a, h⟩ := v.1.valuedAdicCompletion_surjective F (WithZero.exp (-j.toAdd v))
    obtain ⟨x, rfl⟩ := SteinbergForms.reducedNorm_surjective_place₂ (B := B) v.1 a
    have z : reducedNorm₂ x ≠ 0 := fun z => WithZero.exp_ne_zero (h.symm.trans (z ▸ map_zero _))
    exact ⟨(SteinbergForms.isUnit_reducedNorm₂.1 z.isUnit).unit, (((adelic_analysis_basis_statement F).nrm ..).2.1 _).1 h⟩
  choose f hf using this
  have c (a b) : cut S 1 • (sg A a + s b) = sg A a := by rw [smul_add, cut_smul_section, (hs b).1, add_zero]
  have m (a b) (v : S) : Alg.map (finiteComponentAlgHom v.1) (sg A a + s b) = b v := by rw [map_add, map_finiteComponentAlgHom_section A v.2, (hs b).2, zero_add]
  have u (g : G F n) (f : ∀ v : S, (Alg B (v.1.adicCompletion F))ˣ) : (sg A g.val + s fun v => f v) * (sg A g⁻¹.val + s fun v => f⁻¹ v) = 1 :=
    ext_off (S := S) (by rw [← smul_mul_assoc, c, ← cut_smul_section, smul_mul_assoc, ← mul_smul_comm, c, ← ramifiedCoordinateMap_mul, Units.mul_inv, section_one_eq_cut_smul])
      fun v h => by rw [map_mul, m _ _ ⟨v, h⟩, m _ _ ⟨v, h⟩, map_one]; exact Units.mul_inv _
  refine ⟨⟨_, _, u g f, u g⁻¹ f⁻¹⟩, Prod.ext (Subtype.ext (Units.ext ((R _).1.trans ?_))) ((R _).2.trans (funext fun v => (ords_eq_iff_norm _ v _).2 ?_))⟩
  · refine .trans ?_ (congrArg _ (IwahoriNormaliser.off_eq S ((IwahoriNormaliser.mem_range S g).1 hg)))
    rw [off_val, map_sub, ← cut_th, ← map_smul, c, coordinates_section_eq_cut_smul, th_one, smul_sub]
  · rw [SteinbergForms.val_unitNrd, ← SteinbergForms.reducedNorm_map₃, m, hf]; rfl

lemma disc [AdeleTopologyProperties F] (h : ∀ v ∈ S, Ramified B v) : Disc (r.comp (Alg.unitOf (Ad F))) := fun K hK => by
  obtain ⟨s, cs, hs⟩ := sec B S
  have (v : S) : ∃ C, IsCompact C ∧ ∀ x, r x ∈ K → Alg.map (finiteComponentAlgHom v.1) x.val ∈ C := by
    obtain ⟨b, hb⟩ := ((hK.image (f := fun y : AwayPartTimesOrders n S => y.2.toAdd v) (by fun_prop)).finite_of_discrete.image fun j => q v.1 ^ (-j)).bddAbove
    obtain ⟨a, ha⟩ := NormedField.exists_lt_norm (v.1.adicCompletion F) (max 1 b)
    rw [max_lt_iff] at ha
    have z : 0 < ‖a‖ := one_pos.trans ha.1
    refine ⟨_, (h v v.2).isCompact_norm_reducedNorm_le_one.image (continuous_const_smul a), fun x m => ⟨a⁻¹ • _, ?_, smul_inv_smul₀ (norm_pos_iff.1 z) _⟩⟩
    rw [Set.mem_ofPred, SteinbergForms.reducedNorm_smul₂, norm_mul, norm_pow, norm_inv, inv_pow, inv_mul_le_iff₀ (pow_pos z _), mul_one, SteinbergForms.reducedNorm_map₃]
    exact ((ords_eq_iff_norm (unitReducedNorm x) v _).1 rfl).trans_le ((hb ⟨_, ⟨_, m, congrFun (R x).2 v⟩, rfl⟩).trans (ha.2.le.trans (le_self_pow₀ ha.1.le SteinbergForms.n_ne_zero)))
  choose C hC m using this
  have : IsModuleTopology (Ad F) (Mat (Ad F)) := inferInstanceAs (IsModuleTopology (Ad F) (Fin n → Fin n → Ad F))
  have cg : Continuous (sg A) := IsModuleTopology.continuous_of_linearMap _
  have cp := Alg.continuous_map (B := B) (φ := SteinbergForms.Away.projₐ (∅ : Finset (Pl F))) SteinbergForms.Away.continuous_proj
  refine ((SteinbergForms.Full.finite (((hK.prod (isCompact_univ_pi hC)).image (f := fun p => sg A p.1.1.1.val + s p.2) (by fun_prop)).image cp)).preimage
    Units.val_injective.injOn).subset fun δ k => ⟨_, ⟨(_, fun v => _), ⟨k, fun v _ => m v _ k⟩, ext_off (S := S) ?_ fun v k => ?_⟩, Alg.map_of ..⟩
  · rw [smul_add, cut_smul_section, (hs _).1, add_zero, MonoidHom.comp_apply, (R _).1, map_add, sg_th_eq_cut_smul, section_one_eq_cut_smul, ← smul_add, add_sub_cancel]; rfl
  · rw [map_add, map_finiteComponentAlgHom_section A k, (hs _).2 ⟨v, k⟩, zero_add]; rfl

omit R in
lemma fujisaki : ∃ C : Set (Alg B (Ad F))ˣ, IsCompact C ∧ ∀ x, ∃ δ, ∃ t : ℝ, Alg.unitOf (Ad F) δ * SteinbergForms.central (zr F (t / n)) * x ∈ C := by
  obtain ⟨C, c, k⟩ := SteinbergForms.Full.cocompact_units (B := B)
  let a : SteinbergForms.FullAdeleRing →ₐ[F] Ad F := { SteinbergForms.Away.adele with map_one' := SteinbergForms.FullAdeleRing.idem, commutes' := fun _ => SteinbergForms.FullAdeleRing.adele_proj _ }
  let p := Units.map (Alg.map (B := B) (SteinbergForms.Away.projₐ (∅ : Finset (Pl F)))).toMonoidHom
  refine ⟨_, c.image (Units.continuous_map (f := (Alg.map a).toMonoidHom) (Alg.continuous_map SteinbergForms.Away.continuous_adele)), fun x => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ln (unitReducedNorm (SteinbergForms.central (zr F (t / n)) * x)) = 0 := ⟨-ln (unitReducedNorm x), by
    have e (z) : unitReducedNorm (B := B) (SteinbergForms.central z) = GeneralLinearGroup.det (blockScalarDiagonal n z : G F n) := by ext1; simp [scalarUnit_val_eq_smul_one]
    rw [map_mul, (adelic_analysis_logarithm_statement F).mul, e, ← lnd, IwahoriNormaliser.logNormDet_scalarMatrix, ((adelic_analysis_logarithm_statement F).zr _).1, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 SteinbergForms.n_ne_zero), neg_add_cancel]⟩
  refine exists_comm.1 ⟨t, ?_⟩
  simp only [mul_assoc]
  generalize SteinbergForms.central (zr F (t / n)) * x = y at ht
  obtain ⟨δ, m⟩ := k (p y) <| by
    have : SteinbergForms.Away.idele (unitReducedNorm (p y)) = unitReducedNorm y := Units.ext (by simp [SteinbergForms.Away.val_idele, SteinbergForms.FullAdeleRing.idem, p])
    rw [SteinbergForms.modulus, MonoidHom.comp_apply, MonoidHom.comp_apply, this, ← Real.exp_log (GaussianFoundations.Ideles.inorm_pos _), GaussianFoundations.Ideles.inorm_eq]
    exact (congrArg Real.exp ht).trans Real.exp_zero
  refine ⟨δ, _, m, Units.ext ((map_mul (Alg.map a) ..).trans (congrArg₂ _ (Alg.map_of ..) (Alg.ext_coord fun i => ?_)))⟩
  exact (Alg.coord_map ..).trans ((congrArg a (Alg.coord_map ..)).trans (SteinbergForms.FullAdeleRing.adele_proj _))

end Iso
open Iso

theorem s_top : St_top := fun B _ _ _ S _ _ hS _ ho A r R cr sc => by
  refine ⟨onto (A := A) R, disc (A := A) R fun v h => ramified ((hS v).1 h) (ho v h), ?_⟩
  obtain ⟨C, c, k⟩ := fujisaki (B := B)
  refine ⟨_, c.image cr, (onto (A := A) R).forall.2 fun x => ?_⟩
  obtain ⟨δ, t, m⟩ := k x
  exact ⟨δ, t, _, m, by rw [realScalarOfLogDet, ← sc, ← map_mul]; exact map_mul r ..⟩

end GeneralLinearForms.JacquetLanglandsSteinberg
