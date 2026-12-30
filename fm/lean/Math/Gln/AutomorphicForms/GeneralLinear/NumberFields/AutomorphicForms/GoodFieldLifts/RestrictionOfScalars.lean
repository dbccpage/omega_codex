import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.CharacterRestrictions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.RestrictionOfScalarsLifts

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open GaussianFoundations QuaternionForms
open GaussianFoundations.Motives (Qbar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
namespace LLifts
variable (M : Model) {E : Type} [Field E] [NumberField E]

theorem ex (x : E →+* Qbar) : ∃ y, ∀ a, M.gal y (M.ε E a) = x a :=
  (Rules.ex M E ⟨2, Nat.prime_two⟩ ((M.e _).comp x)).imp fun _ h a => (M.e _).injective (h a)

def y (x : E →+* Qbar) : M.Z := (ex M x).choose

theorem gal_y (x : E →+* Qbar) (a : E) : M.gal (y M x) (M.ε E a) = x a := (ex M x).choose_spec a

theorem mem (x x' : E →+* Qbar) (z : M.Z) : (y M x)⁻¹ * z * y M x' ∈ M.H E ↔ ∀ a, M.gal z (x' a) = x a := by
  rw [M.mem]
  exact forall_congr' fun a => by rw [map_mul, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.symm_apply_eq, gal_y, gal_y]

theorem isOpen (x x' : E →+* Qbar) : IsOpen {z : M.Z | ∀ a, M.gal z (x' a) = x a} := by
  simp only [← mem]
  exact (M.isOpen E).preimage (f := fun z => (y M x)⁻¹ * z * y M x') (by fun_prop)

variable (K : Type) [Field K] [NumberField K] [Algebra K Qbar]

def c : M.H K →* M.Z := (MulAut.conj (y M (algebraMap K Qbar))).toMonoidHom.comp (M.H K).subtype

theorem c_cont : Continuous (c M K) := show Continuous fun u : M.H K => y M (algebraMap K Qbar) * u * (y M (algebraMap K Qbar))⁻¹ by fun_prop

def σ : M.H K →* Gal(Qbar/K) where
  toFun u := .ofRingEquiv (f := (M.gal (c M K u)).toRingEquiv) ((mem M _ _ _).1 (by simp [c, mul_assoc]))
  map_one' := AlgEquiv.ext fun a => by simp
  map_mul' u v := AlgEquiv.ext fun a => by simp

theorem σ_cont : Continuous (σ M K) := continuous_of_continuousAt_one _ fun s h => by
  rw [map_one, krullTopology_mem_nhds_one_iff] at h
  obtain ⟨F, _, h⟩ := h
  have := NumberField.of_module_finite K F
  exact mem_map.2 <| mem_of_superset (((isOpen M F.val.toRingHom F.val.toRingHom).preimage (c_cont M K)).mem_nhds fun a => by simp) fun u hu => h ((F.mem_fixingSubgroup_iff _).2 fun a m => hu ⟨a, m⟩)

variable {K} [Algebra K E]

def k (x : E →ₐ[K] Qbar) (u : M.H K) : M.H E :=
  ⟨(y M x.toRingHom)⁻¹ * c M K u * y M ((σ M K u).symm.toAlgHom.comp x).toRingHom, (mem M ..).2 fun a => (σ M K u).apply_symm_apply (x a)⟩

theorem k_mul (x : E →ₐ[K] Qbar) (u v : M.H K) : k M x (u * v) = k M x u * k M ((σ M K u).symm.toAlgHom.comp x) v := Subtype.ext <| by
  simp only [k, map_mul, Subgroup.coe_mul, mul_assoc, mul_inv_cancel_left]
  rfl

theorem k_cont (x : E →ₐ[K] Qbar) : Continuous (k M x) := by
  have l : IsLocallyConstant fun u => ((σ M K u).symm.toAlgHom.comp x).toRingHom := (IsLocallyConstant.iff_isOpen_fiber_apply).2 fun v => by
    convert (isOpen M x.toRingHom ((σ M K v).symm.toAlgHom.comp x).toRingHom).preimage (c_cont M K) using 1
    exact Set.ext fun u => RingHom.ext_iff.trans (forall_congr' fun a => (σ M K u).symm_apply_eq.trans eq_comm)
  exact ((continuous_const.mul (c_cont M K)).mul (l.comp (y M)).continuous).subtype_mk _

end LLifts
open GeneralLinearForms.GoodFieldModel.LLifts
open GeneralLinearForms.Local.LLifts (cl)

theorem lGroupLifts_exact_at_finite_places (M : Model) (R : M.Rules) (w : M.Well) (K : Type) [Field K] [NumberField K] (gK : GoodField K) : LGroupLiftsOnAdmissible K M.fam := by
  intro _ s E _ _ _ f δ has ok m r cr
  choose ψ tψ using fun i => (M.aut (E i) _).1 ⟨((R (E i)).1.sat _ _ (has i)).1, ok i⟩
  choose ρ cρ eρ using fun i => Automorphic.isChar_iff.1 ((R (E i)).2.2.1.dim _ _ _ (tψ i) (has i)).1
  let P : M.H K →* LGroup K E fun i => (f i).rank := .mk' (fun u => ⟨fun i x => ρ i (k M x u), σ M K u⟩) fun u v =>
    SemidirectProduct.ext (funext₂ fun i x => (congrArg (ρ i) (k_mul M x u v)).trans (map_mul ..)) (map_mul ..)
  have cl' : Continuous fun u => (P u).left := continuous_pi fun i => continuous_pi fun x => (cρ i).comp (k_cont M x)
  have cP : Continuous (r.comp P) := cr.comp (cl'.prodMk (σ_cont M K))
  let φ : C(M.H K, ℂ) := ⟨fun u => (r (P u)).val.trace, (continuous_subtype_val.comp cP).matrix_trace⟩
  obtain ⟨γ, tφ⟩ := M.sys K φ m (Automorphic.isChar_iff.2 ⟨r.comp P, cP, fun _ => rfl⟩) (.inl gK)
  obtain ⟨Y, hY, -⟩ := (R K).1.full γ ((M.aut K γ).2 ⟨φ, tφ⟩).1
  refine ⟨Y, γ, hY, by simpa [φ] using ((R K).2.2.1.dim _ _ _ tφ hY).2.symm, fun p e => ?_⟩
  obtain ⟨z, hz⟩ := Rules.all M p e
  have a : ∀ {F : Type} [Field F] [NumberField F] (x : F →+* Qbar), M.GivesPadicEmbedding (z * y M x) (e.comp x) := fun x a => by
    rw [map_mul, AlgEquiv.mul_apply, hz, gal_y]; rfl
  let J : CompletionLanglandsSubgroup (e.comp (algebraMap K Qbar)) →* M.H K := .mk' (fun g => ⟨_, (Rules.mem (a _) g).2 g.2⟩) fun g h => Subtype.ext (by simp [mul_assoc])
  have cj := (M.j p).continuous
  have cJ : Continuous J := Continuous.subtype_mk (by fun_prop) _
  have eJ : ∀ g, c M K (J g) = z⁻¹ * M.j p g * z := fun g => by simp [c, J, mul_assoc]
  refine ⟨P.comp J, cl'.comp cJ, (σ_cont M K).comp cJ, fun g => ⟨fun b => ?_, fun i x h => ?_, ?_⟩⟩
  · show e (M.gal (c M K (J g)) b) = _
    rw [eJ, ← hz, ← hz, ← M.usual, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  · have n := (Rules.mem (a x.toRingHom) g).2 h
    have fx : (σ M K (J g)).symm.toAlgHom.comp x = x := AlgHom.ext fun b => (σ M K (J g)).symm_apply_eq.2 <| .symm <|
      (mem M x.toRingHom x.toRingHom _).1 (by simpa [eJ, mul_assoc] using n) b
    refine (congrFun (w _ _ _ (tψ i) p _) _).trans ((Rules.eq (a _) (fun u v => by rw [← eρ, ← eρ, cl]) _).trans ((dite_eq_left n).trans ((eρ ..).symm.trans ?_)))
    exact congrArg (fun u => (ρ i u).val.trace) (Subtype.ext (by simp only [k, fx, eJ, _root_.mul_inv_rev, mul_assoc]))
  · exact (congrFun (w _ _ _ tφ p _) _).trans ((Rules.eq (a _) (cl (r.comp P)) _).trans (dite_eq_left (J g).2))

end GeneralLinearForms.GoodFieldModel
