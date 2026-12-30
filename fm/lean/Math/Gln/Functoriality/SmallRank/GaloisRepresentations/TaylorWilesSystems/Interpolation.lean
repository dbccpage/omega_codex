import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.GroupRingForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceGradedPieces
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.Interpolation
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (hk)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
export _root_.TameTaylorWilesSystems.CgU.IC (inj_of_basis)
variable (c : IC)
theorem prim_ex : ∃ ζ : Ql c.l, IsPrimitiveRoot ζ (c.l ^ c.K) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot (Ql c.l) (c.l ^ c.K)
def ζ0 : Ql c.l := Classical.choose c.prim_ex
theorem hprim : IsPrimitiveRoot c.ζ0 (c.l ^ c.K) := Classical.choose_spec c.prim_ex
def ζk (k : ZMod (c.l ^ c.K)) : Ql c.l := c.ζ0 ^ k.val
theorem hk (k : ZMod (c.l ^ c.K)) : c.ζk k ^ (c.l ^ c.K) = 1 := by
  rw [ζk, ← pow_mul, mul_comm, pow_mul, c.hprim.pow_eq_one, one_pow]
instance npos : NeZero (c.l ^ c.K) := ⟨(pow_pos (Fact.out : c.l.Prime).pos c.K).ne'⟩
theorem ζk_inj : Function.Injective c.ζk := fun k k' h => by
  have := c.hprim.pow_inj (ZMod.val_lt k) (ZMod.val_lt k') h
  exact ZMod.val_injective _ this
abbrev MM : Type := Fin c.dd → c.A
abbrev SpecialisationSpace₂ : Type := ZMod (c.l ^ c.K) → Fin c.dd → Ql c.l
def bM : Module.Basis (Σ _ : Fin c.dd, Fin 1 → ZMod (c.l ^ c.K)) (OE c.E) c.MM :=
  Pi.basis fun _ => AddMonoidAlgebra.basis (Fin 1 → ZMod (c.l ^ c.K)) (OE c.E)
instance instFreeSubtypeQlLMemSubringOEEMM : Module.Free (OE c.E) c.MM := Module.Free.of_basis c.bM
instance instFiniteSubtypeQlLMemSubringOEEMM : Module.Finite (OE c.E) c.MM := Module.Finite.of_basis c.bM
def jM : c.MM →ₗ[OE c.E] c.SpecialisationSpace₂ where
  toFun m := fun k i => c.evZ (c.hk k) (m i)
  map_add' m m' := by funext k i; simp [map_add]
  map_smul' o m := by
    funext k i
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, map_mul]
    rw [show c.evZ (c.hk k) (algebraMap (OE c.E) c.A o) = (o : Ql c.l) from ev_algebraMap c.E c.K _ o]
    rfl
theorem interpolationMap_single (i : Fin c.dd) (g : Fin 1 → ZMod (c.l ^ c.K)) :
    c.jM (Pi.single i (AddMonoidAlgebra.single g 1)) = fun k i' => if i' = i then c.ζk k ^ (g 0).val else 0 := by
  funext k i'
  show c.evZ (c.hk k) ((Pi.single i (AddMonoidAlgebra.single g 1) : Fin c.dd → c.A) i') = _
  by_cases h : i' = i
  · subst h; rw [Pi.single_eq_same, if_pos rfl]
    show ParahoricCharacters.ev c.E c.K _ _ = _
    rw [ev_single]; simp [ζk]
  · rw [Pi.single_eq_of_ne h, map_zero, if_neg h]
theorem jQ_jM_injective : Function.Injective (jQ c.jM) := by
  set b' := Algebra.TensorProduct.basis (Ql c.l) c.bM
  have hv : ∀ κ, jQ c.jM (b' κ) = c.jM (c.bM κ) := fun κ => by
    rw [Algebra.TensorProduct.basis_apply, LinearMap.liftBaseChange_tmul, one_smul]
  refine inj_of_basis b' _ ?_
  rw [Fintype.linearIndependent_iff]
  intro w hw κ0
  obtain ⟨i0, g0⟩ := κ0
  have hsum : ∀ k, ∑ g : Fin 1 → ZMod (c.l ^ c.K), w ⟨i0, g⟩ * c.ζk k ^ (g 0).val = 0 := fun k => by
    have h1 := congrFun (congrFun hw k) i0
    simp only [hv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [Fintype.sum_sigma, Finset.sum_eq_single i0] at h1
    · simpa [bM, Pi.basis_apply, AddMonoidAlgebra.basis_apply, interpolationMap_single] using h1
    · intro i _ hi
      refine Finset.sum_eq_zero fun g _ => ?_
      simp [bM, Pi.basis_apply, AddMonoidAlgebra.basis_apply, interpolationMap_single, Ne.symm hi]
    · simp
  let P : Polynomial (Ql c.l) := ∑ g : Fin 1 → ZMod (c.l ^ c.K),
    Polynomial.C (w ⟨i0, g⟩) * Polynomial.X ^ (g 0).val
  have hev : ∀ k, P.eval (c.ζk k) = 0 := fun k => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact hsum k
  have hdeg : P.natDegree < Fintype.card (ZMod (c.l ^ c.K)) := by
    rw [ZMod.card]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := c.l ^ c.K - 1) _ _ fun g _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have := ZMod.val_lt (g 0)
      omega
    · have := pow_pos (Fact.out : c.l.Prime).pos c.K
      omega
  have hP := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P c.ζk_inj hev hdeg
  have hc := congrArg (fun p => Polynomial.coeff p (g0 0).val) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single g0] at hc
  · simpa using hc
  · intro g _ hg
    rw [if_neg]
    intro h
    apply hg
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    exact ZMod.val_injective _ h.symm
  · simp
theorem jQ_jM_surjective : Function.Surjective (jQ c.jM) := by
  have h1 : Module.finrank (Ql c.l) (Ql c.l ⊗[OE c.E] c.MM) = c.dd * c.l ^ c.K := by
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (Ql c.l) c.bM)]
    simp [Fintype.card_sigma, ZMod.card]
  have h2 : Module.finrank (Ql c.l) c.SpecialisationSpace₂ = c.dd * c.l ^ c.K := by
    simp [Module.finrank_pi_fintype, ZMod.card, mul_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)).1 c.jQ_jM_injective
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (hk)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
export _root_.TameTaylorWilesSystems.CgU.IC (frob_gal)
variable (c : IC)
def sF (k : ZMod (c.l ^ c.K)) : Finset c.𝒜.X := Classical.choose (c.fin_ex (c.hk k))
theorem mem_sF_and_top_le_iSup_Pc (k : ZMod (c.l ^ c.K)) : c.x ∈ c.sF k ∧
    (⊤ : Submodule (Ql c.l) (Fin c.D0 → Ql c.l)) ≤ ⨆ x' ∈ c.sF k, c.RootOfUnityCoordinatePiece (c.hk k) x' :=
  Classical.choose_spec (c.fin_ex (c.hk k))
def InterpolationPoints : Type := Σ k : ZMod (c.l ^ c.K), {x' : c.𝒜.X // x' ∈ c.sF k ∧ c.Pd (c.hk k) x' ≠ ⊥}
instance instFinitePt : Finite c.InterpolationPoints := by
  refine Finite.of_injective (β := Σ k : ZMod (c.l ^ c.K), (c.sF k : Set c.𝒜.X))
    (fun p => ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩) ?_
  rintro ⟨k, x', h⟩ ⟨k', y', h'⟩ e
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  simp only [heq_eq_eq, Subtype.mk.injEq] at e2
  subst e2; rfl
def PointPiece (p : c.InterpolationPoints) : Submodule (Ql c.l) c.SpecialisationSpace₂ where
  carrier := {v | v p.1 ∈ c.Pd (c.hk p.1) p.2.1 ∧ ∀ k, k ≠ p.1 → v k = 0}
  add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, fun k hk => by
    simp [ha.2 k hk, hb.2 k hk]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun s v hv => ⟨Submodule.smul_mem _ s hv.1, fun k hk => by simp [hv.2 k hk]⟩
theorem single_mem (p : c.InterpolationPoints) {u : Fin c.dd → Ql c.l} (hu : u ∈ c.Pd (c.hk p.1) p.2.1) :
    (Pi.single p.1 u : c.SpecialisationSpace₂) ∈ c.PointPiece p :=
  ⟨by simpa using hu, fun k hk => by simp [Pi.single_apply, hk]⟩
theorem top_le : (⊤ : Submodule (Ql c.l) c.SpecialisationSpace₂) ≤ ⨆ p, c.PointPiece p := by
  intro v _
  rw [show v = ∑ k, Pi.single k (v k) from (Finset.univ_sum_single v).symm]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h := c.top_le_biSup_localisedPiece_of_top_le (c.hk k) (c.sF k) (c.mem_sF_and_top_le_iSup_Pc k).2 (Submodule.mem_top (x := v k))
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 h
  have hk' : (Pi.single k (v k) : c.SpecialisationSpace₂) = ∑ x' ∈ c.sF k, Pi.single k (μ x' : Fin c.dd → Ql c.l) := by
    rw [← hμ]; exact map_sum (LinearMap.single (Ql c.l) (fun _ : ZMod (c.l ^ c.K) => Fin c.dd → Ql c.l) k) _ _
  rw [hk']
  refine Submodule.sum_mem _ fun x' hx' => ?_
  by_cases hne : c.Pd (c.hk k) x' = ⊥
  · rw [(Submodule.eq_bot_iff _).1 hne _ (μ x').2, Pi.single_zero]; exact Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem (⟨k, ⟨x', hx', hne⟩⟩ : c.InterpolationPoints) (c.single_mem _ (μ x').2)
def InterpolatedHeckeMatrix (j : c.J) : Matrix (Fin c.dd) (Fin c.dd) c.A := c.R * mat c.bs (c.O c.A j) * c.C
theorem interpolatedHeckeMatrix_mulVec_eq_trace_smul {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (j : c.J) (x' : c.𝒜.X) {u : Fin c.dd → Ql c.l}
    (hu : u ∈ c.Pd hζ x') : (c.InterpolatedHeckeMatrix j).map (c.evZ hζ) *ᵥ u = (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace • u := by
  have hu' : c.C.map (c.evZ hζ) *ᵥ u ∈ c.RootOfUnityCoordinatePiece hζ x' := hu
  rw [InterpolatedHeckeMatrix, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    c.heckeMatrix_mulVec_eq_trace_smul₂ hζ x' j hu', Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.RC,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
def GoodFrobeniusInverses₂ : Set G := {g | ∃ j : c.J, g = j.1.2.2⁻¹}
def t₀ (g : G) : Module.End (OE c.E) c.MM :=
  if h : g ∈ c.GoodFrobeniusInverses₂ then (Matrix.toLin' (c.InterpolatedHeckeMatrix (Classical.choose h))).restrictScalars (OE c.E) else 0
def SpecialisedHeckeEnd (g : G) : Module.End (Ql c.l) c.SpecialisationSpace₂ :=
  if h : g ∈ c.GoodFrobeniusInverses₂ then LinearMap.pi fun k =>
    (Matrix.toLin' ((c.InterpolatedHeckeMatrix (Classical.choose h)).map (c.evZ (c.hk k)))).comp (LinearMap.proj k) else 0
theorem hc (g : G) (hg : g ∈ c.GoodFrobeniusInverses₂) (m : c.MM) : c.jM (c.t₀ g m) = c.SpecialisedHeckeEnd g (c.jM m) := by
  simp only [t₀, SpecialisedHeckeEnd, dif_pos hg]
  funext k i
  simp only [LinearMap.restrictScalars_apply, Matrix.toLin'_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  exact RingHom.map_mulVec (c.evZ (c.hk k)) _ _ i
theorem hact (g : G) (hg : g ∈ c.GoodFrobeniusInverses₂) (p : c.InterpolationPoints) (v : c.SpecialisationSpace₂) (hv : v ∈ c.PointPiece p) :
    c.SpecialisedHeckeEnd g v = (gen (c.𝒜.r p.2.1) g).val.trace • v := by
  have hj := Classical.choose_spec hg
  simp only [SpecialisedHeckeEnd, dif_pos hg]
  funext k
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply,
    Pi.smul_apply]
  by_cases hk : k = p.1
  · subst hk
    rw [c.interpolatedHeckeMatrix_mulVec_eq_trace_smul (c.hk _) _ _ hv.1, ← hj]
  · rw [hv.2 k hk, Matrix.mulVec_zero, smul_zero]
theorem hDn : c.GoodFrobeniusInverses₂ ⊆ Gal c.L := by
  rintro g ⟨j, rfl⟩; exact frob_gal j.2.2.2.2
theorem hcl : (Gal c.L : Set G) ⊆ closure c.GoodFrobeniusInverses₂ := by
  obtain ⟨pw, hpw, hpm⟩ := exists_prime_mem c.w
  exact TaylorWilesLevels.splitDense c.F c.L c.T {pw} (closure c.GoodFrobeniusInverses₂) c.cm isClosed_closure
    fun w' P' φ hw' hP' hB hφ => subset_closure ⟨⟨(w', P', φ), hw', hP', apart_of hpm fun hmem =>
      hB pw (Finset.mem_singleton_self _) hpw ((natCast_mem_iff_of_over hP' pw).2 hmem), hφ⟩, rfl⟩
theorem exists_continuous_trace_operator_extension : ∃ t : G → Module.End (OE c.E) c.MM, (∀ g ∈ c.GoodFrobeniusInverses₂, t g = c.t₀ g) ∧
    (∀ g ∈ Gal c.L, ∀ p, ∀ w ∈ (c.PointPiece p).comap (jQ c.jM),
      (t g).baseChange (Ql c.l) w = (gen (c.𝒜.r p.2.1) g).val.trace • w) ∧
    ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t g' m - t g m = ((c.l : OE c.E) ^ n) • m' :=
  TaylorWilesLevels.exists_extension_hecke_operators c.hmext c.fd c.L (fun p : c.InterpolationPoints => c.𝒜.r p.2.1) c.jM c.jQ_jM_injective c.PointPiece
    (fun p => by rw [LinearMap.range_eq_top.2 c.jQ_jM_surjective]; exact le_top)
    (by rw [LinearMap.range_eq_top.2 c.jQ_jM_surjective]; exact c.top_le) c.t₀ c.SpecialisedHeckeEnd c.GoodFrobeniusInverses₂ c.hDn c.hcl
    (fun p => c.𝒜.cont _) c.hc c.hact
end IC
end CgU
end
end LR
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (hk)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
variable (c : IC)
def tt : G → Module.End (OE c.E) c.MM := Classical.choose c.exists_continuous_trace_operator_extension
theorem tt_eig (g : G) (hg : g ∈ Gal c.L) (p : c.InterpolationPoints) (w : Ql c.l ⊗[OE c.E] c.MM)
    (hw : w ∈ (c.PointPiece p).comap (jQ c.jM)) :
    (c.tt g).baseChange (Ql c.l) w = (gen (c.𝒜.r p.2.1) g).val.trace • w :=
  (Classical.choose_spec c.exists_continuous_trace_operator_extension).2.1 g hg p w hw
theorem root_eq {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : ∃ k, c.ζk k = ζ := by
  obtain ⟨i, hi, rfl⟩ := c.hprim.eq_pow_of_pow_eq_one hζ
  refine ⟨(i : ZMod (c.l ^ c.K)), ?_⟩
  rw [ζk, ZMod.val_natCast, Nat.mod_eq_of_lt hi]
theorem jM_injective : Function.Injective c.jM := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  funext i
  apply ParahoricCharacters.gRsep c.l c.E c.K
  intro ζ hζ
  obtain ⟨k, rfl⟩ := c.root_eq hζ
  exact congrFun (congrFun hm k) i
def eQ : (Ql c.l ⊗[OE c.E] c.MM) ≃ₗ[Ql c.l] c.SpecialisationSpace₂ := LinearEquiv.ofBijective (jQ c.jM) ⟨c.jQ_jM_injective, c.jQ_jM_surjective⟩
theorem eQ_tmul (m : c.MM) : c.eQ (1 ⊗ₜ m) = c.jM m := by
  show jQ c.jM (1 ⊗ₜ m) = _
  rw [LinearMap.liftBaseChange_tmul, one_smul]
def TVg (g : G) : Module.End (Ql c.l) c.SpecialisationSpace₂ :=
  c.eQ.toLinearMap ∘ₗ (c.tt g).baseChange (Ql c.l) ∘ₗ c.eQ.symm.toLinearMap
theorem TVg_apply_jM (g : G) (m : c.MM) : c.TVg g (c.jM m) = c.jM (c.tt g m) := by
  simp only [TVg, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← c.eQ_tmul, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, c.eQ_tmul]
theorem TVg_eq_trace_smul_of_mem_pointPiece (g : G) (hg : g ∈ Gal c.L) (p : c.InterpolationPoints) (v : c.SpecialisationSpace₂) (hv : v ∈ c.PointPiece p) :
    c.TVg g v = (gen (c.𝒜.r p.2.1) g).val.trace • v := by
  have hw : c.eQ.symm v ∈ (c.PointPiece p).comap (jQ c.jM) := by
    rw [Submodule.mem_comap]
    show c.eQ (c.eQ.symm v) ∈ c.PointPiece p
    rw [LinearEquiv.apply_symm_apply]; exact hv
  simp only [TVg, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [c.tt_eig g hg p _ hw, map_smul, LinearEquiv.apply_symm_apply]
def specialisationScalarMul (y : c.A) : Module.End (Ql c.l) c.SpecialisationSpace₂ :=
  LinearMap.pi fun k => c.evZ (c.hk k) y • LinearMap.proj k
theorem specialisationScalarMul_jM (y : c.A) (m : c.MM) : c.specialisationScalarMul y (c.jM m) = c.jM (y • m) := by
  funext k i
  simp [specialisationScalarMul, jM, map_mul]
theorem specialisationScalarMul_eq_smul_of_mem_pointPiece (y : c.A) (p : c.InterpolationPoints) (v : c.SpecialisationSpace₂) (hv : v ∈ c.PointPiece p) :
    c.specialisationScalarMul y v = c.evZ (c.hk p.1) y • v := by
  funext k
  simp only [specialisationScalarMul, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply]
  by_cases hk : k = p.1
  · subst hk; rfl
  · rw [hv.2 k hk, smul_zero, smul_zero]
theorem tt_lin (g : G) (hg : g ∈ Gal c.L) (y : c.A) (m : c.MM) : c.tt g (y • m) = y • c.tt g m := by
  apply c.jM_injective
  rw [← c.TVg_apply_jM, ← c.specialisationScalarMul_jM, ← c.specialisationScalarMul_jM, ← c.TVg_apply_jM]
  have htop := c.top_le
  exact TaylorWilesLevels.comm_of_pieces c.PointPiece (c.TVg g) (c.specialisationScalarMul y)
    (fun p => ⟨_, fun v hv => c.TVg_eq_trace_smul_of_mem_pointPiece g hg p v hv⟩) (fun p => ⟨_, fun v hv => c.specialisationScalarMul_eq_smul_of_mem_pointPiece y p v hv⟩)
    (c.jM m) (htop Submodule.mem_top)
def tA (g : G) : c.MM →ₗ[c.A] c.MM :=
  if hg : g ∈ Gal c.L then
    { toFun := c.tt g
      map_add' := (c.tt g).map_add
      map_smul' := fun y m => c.tt_lin g hg y m }
  else 0
def Tm (g : G) : Matrix (Fin c.dd) (Fin c.dd) c.A := LinearMap.toMatrix' (c.tA g)
theorem Tm_mulVec_eq_trace_smul (p : c.InterpolationPoints) (g : G) (hg : g ∈ Gal c.L) (u : Fin c.dd → Ql c.l)
    (hu : u ∈ c.Pd (c.hk p.1) p.2.1) :
    (c.Tm g).map (c.evZ (c.hk p.1)) *ᵥ u = (gen (c.𝒜.r p.2.1) g).val.trace • u := by
  let TVm : Module.End (Ql c.l) c.SpecialisationSpace₂ :=
    LinearMap.pi fun k => (Matrix.toLin' ((c.Tm g).map (c.evZ (c.hk k)))).comp (LinearMap.proj k)
  have hagree : ∀ w, TVm (jQ c.jM w) = c.TVg g (jQ c.jM w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul q m =>
      rw [LinearMap.liftBaseChange_tmul, map_smul, map_smul]
      congr 1
      rw [c.TVg_apply_jM]
      funext k i
      simp only [TVm, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply]
      show ((c.Tm g).map (c.evZ (c.hk k)) *ᵥ (c.evZ (c.hk k) ∘ m)) i = c.evZ (c.hk k) ((c.tt g m) i)
      rw [← RingHom.map_mulVec]
      congr 2
      have : c.tt g m = c.tA g m := by simp [tA, dif_pos hg]
      rw [this, Tm, LinearMap.toMatrix'_mulVec]
    | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw']
  obtain ⟨w, hw⟩ := c.jQ_jM_surjective (Pi.single p.1 u)
  have h1 := hagree w
  rw [hw, c.TVg_eq_trace_smul_of_mem_pointPiece g hg p _ (c.single_mem p hu)] at h1
  have h2 := congrFun h1 p.1
  simpa [TVm] using h2
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Fv)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
variable (c : IC)
theorem localisedLatticePiece_congr {ζ ζ' : Ql c.l} (h : ζ = ζ') (hζ : ζ ^ (c.l ^ c.K) = 1) (hζ' : ζ' ^ (c.l ^ c.K) = 1)
    (x' : c.𝒜.X) : c.Pd hζ x' = c.Pd hζ' x' := by subst h; rfl
theorem ζk_zero : c.ζk 0 = 1 := by simp [ζk]
theorem χZ_w (k : ZMod (c.l ^ c.K)) (j : Fin c.a) {y : Fv c.w} (hy : Valued.v y = 1) :
    c.χZ (c.hk k) c.w j y = c.ζk k ^ ((j.val : ZMod (c.l ^ c.K)) * c.γ y).val := by
  simp only [χZ, χA_w, groupRingTameChar, if_pos hy]
  show ParahoricCharacters.ev c.E c.K _ _ = _
  rw [ev_single]; simp
theorem χZ_close (k : ZMod (c.l ^ c.K)) (j : Fin c.a) (y : Fv c.w) (hy : Valued.v y = 1) :
    ‖c.χZ (c.hk k) c.w j y - 1‖ < 1 := by
  rw [c.χZ_w k j hy]; exact root_pow_close (c.hk k) _
theorem reg (k : ZMod (c.l ^ c.K)) (hkc : c.ζk k ^ (c.l ^ c.c) ≠ 1) (i j : Fin c.a) (hij : c.b c.w i ≠ c.b c.w j) :
    ∃ y, Valued.v y = 1 ∧ c.χZ (c.hk k) c.w ⟨c.b c.w i, c.hb i⟩ y ≠ c.χZ (c.hk k) c.w ⟨c.b c.w j, c.hb j⟩ y := by
  obtain ⟨y, hy1, hyγ⟩ := c.γ_onto 1
  refine ⟨y, hy1, ?_⟩
  rw [c.χZ_w k _ hy1, c.χZ_w k _ hy1, hyγ, mul_one, mul_one]
  have hlt : ∀ i, c.b c.w i < c.l ^ c.K := fun i =>
    lt_of_lt_of_le (c.hb i) (c.hac.trans (Nat.pow_le_pow_right (Fact.out : c.l.Prime).pos c.hcK.le))
  simp only [Fin.val_mk, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt i), Nat.mod_eq_of_lt (hlt j)]
  intro heq
  apply hkc
  have hζ0 : c.ζk k ≠ 0 := fun h0 => by
    have := c.hk k; rw [h0, zero_pow (pow_pos (Fact.out : c.l.Prime).pos c.K).ne'] at this; exact zero_ne_one this
  set ζ := c.ζk k
  obtain ⟨d, hd, hdpos, hdlt⟩ : ∃ d, ζ ^ d = 1 ∧ 0 < d ∧ d < c.a := by
    rcases lt_or_gt_of_ne hij with h | h
    · refine ⟨c.b c.w j - c.b c.w i, ?_, by omega, by have := c.hb j; omega⟩
      have := heq.symm
      rw [show c.b c.w j = c.b c.w i + (c.b c.w j - c.b c.w i) by omega, pow_add] at this
      exact (mul_eq_left₀ (pow_ne_zero _ hζ0)).1 this
    · refine ⟨c.b c.w i - c.b c.w j, ?_, by omega, by have := c.hb i; omega⟩
      have := heq
      rw [show c.b c.w i = c.b c.w j + (c.b c.w i - c.b c.w j) by omega, pow_add] at this
      exact (mul_eq_left₀ (pow_ne_zero _ hζ0)).1 this
  have h1 : orderOf ζ ∣ c.l ^ c.K := orderOf_dvd_of_pow_eq_one (c.hk k)
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow (Fact.out : c.l.Prime)).1 h1
  have h2 : orderOf ζ ∣ d := orderOf_dvd_of_pow_eq_one hd
  have h3 : c.l ^ e < c.l ^ c.c := by
    rw [← he]; exact lt_of_le_of_lt (Nat.le_of_dvd hdpos h2) (lt_of_lt_of_le hdlt c.hac)
  have h4 : e ≤ c.c := ((Nat.pow_lt_pow_iff_right (Fact.out : c.l.Prime).one_lt).1 h3).le
  rw [← orderOf_dvd_iff_pow_eq_one, he]
  exact Nat.pow_dvd_pow _ h4
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (rc)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
variable (c : IC)
theorem occurs_of_Pd_ne_bot {k : ZMod (c.l ^ c.K)} {x' : c.𝒜.X} (h : c.Pd (c.hk k) x' ≠ ⊥) :
    c.𝒜.OccursAtLevel {c.w} c.b (c.χZ (c.hk k)) x' := by
  obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h
  have hz0 : c.C.map (c.evZ (c.hk k)) *ᵥ u ≠ 0 := fun h0 =>
    hu0 (inj_C c.RC _ (by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h0, Matrix.mulVec_zero]))
  have hu' : c.C.map (c.evZ (c.hk k)) *ᵥ u ∈ c.RootOfUnityCoordinatePiece (c.hk k) x' := hu
  rw [RootOfUnityCoordinatePiece, Submodule.mem_comap] at hu'
  refine (Submodule.ne_bot_iff _).2 ⟨_, ⟨hu'.1, by rw [← c.baseChangedForms_rootOfUnity_eq]; exact hu'.2⟩, fun h0 => hz0 ?_⟩
  exact cb_injective_of_linearIndependent _ (c.twistedFormsBasis_baseChange_spec (Ql c.l) (c.evZ (c.hk k))).1 (by rw [h0, map_zero])
theorem main (hBlk : ParahoricCharacters.IwahoriBlockCharacter) (hRc : T.LocalReciprocityProperties) (g₀ : G) (hg₀ : g₀ ∈ Ine c.P ⊓ Gal c.L) :
    tyI (fun j : Fin c.a => (Finset.univ.filter fun i => c.b c.w i = j).card) (fun _ => (1 : Ol c.l))
      (c.σ g₀).val ≤ Ideal.span {(c.l : Ol c.l) ^ (c.K - c.c)} := by
  have hrc : Valued.v (rc c.w c.P g₀) = 1 := (hRc c.L c.w c.P c.ov).1 g₀ hg₀
  obtain ⟨u, hu, hu0⟩ := c.x_piece
  have hne0 : c.Pd (c.hk 0) c.x ≠ ⊥ := by
    rw [c.localisedLatticePiece_congr c.ζk_zero (c.hk 0) c.hz1]
    exact (Submodule.ne_bot_iff _).2 ⟨u, hu, hu0⟩
  let p₀ : c.InterpolationPoints := ⟨0, ⟨c.x, (c.mem_sF_and_top_le_iSup_Pc 0).1, hne0⟩⟩
  have hcg : ∀ p : c.InterpolationPoints, HasSameResidualTraces c.L c.ρb (c.𝒜.r p.2.1) := by
    intro p g hg
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 p.2.2.2
    have hz0 : c.C.map (c.evZ (c.hk p.1)) *ᵥ v ≠ 0 := fun h0 =>
      hv0 (inj_C c.RC _ (by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h0, Matrix.mulVec_zero]))
    have he : c.e.map (c.evZ (c.hk p.1)) *ᵥ (c.C.map (c.evZ (c.hk p.1)) *ᵥ v) =
        c.C.map (c.evZ (c.hk p.1)) *ᵥ v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.eC]
    exact c.cg_piece (c.hk p.1) p.2.1 hv hz0 he g hg
  refine ParahoricCharacters.famTy c.l c.a c.E c.L c.K c.c c.dd c.ρb c.Tm c.InterpolationPoints (fun p => c.ζk p.1) (fun p => c.𝒜.r p.2.1)
    (fun p => c.Pd (c.hk p.1) p.2.1) p₀ c.σ g₀ _ (fun j => (j.val : ZMod (c.l ^ c.K)) * c.γ (rc c.w c.P g₀))
    c.fd c.apos c.hcK c.hac c.ovr c.irr (fun p => c.hk p.1) ?_ (fun p => p.2.2.2) (fun p => c.𝒜.cont _)
    ?_ ?_ ?_ c.ζk_zero c.lift c.iso hg₀.2
  · intro z hz
    obtain ⟨k, rfl⟩ := c.root_eq hz
    refine eq_top_iff.2 ((c.top_le_biSup_localisedPiece_of_top_le (c.hk k) (c.sF k) (c.mem_sF_and_top_le_iSup_Pc k).2).trans (iSup₂_le fun x' hx' => ?_))
    by_cases hne : c.Pd (c.hk k) x' = ⊥
    · rw [hne]; exact bot_le
    · exact le_iSup₂_of_le (⟨k, ⟨x', hx', hne⟩⟩ : c.InterpolationPoints) rfl le_rfl
  · exact hcg
  · intro p g hg v hv
    exact c.Tm_mulVec_eq_trace_smul p g hg v hv
  · intro p hpc
    have hpt := CongruencePoint.point c.D c.formsFiniteBaseChange c.h1 hBlk c.𝒜 c.hw c.ov c.hb c.hmono
      (χ := c.χZ (c.hk p.1)) (fun j => ((c.admissible_singleton_map_character (c.evZ (c.hk p.1))).1 c.w (Finset.mem_singleton_self _)).2.2.2 j)
      (fun j y hy => c.χZ_close p.1 j y hy) (c.reg p.1 hpc) c.hq1 p.2.1 (c.occurs_of_Pd_ne_bot p.2.2.2)
      (_root_.TameTaylorWilesSystems.CommonEigenvectors.irr_of_tr c.apos (c.𝒜.cont _).1.red c.ovr.1 c.irr (hcg p)) g₀ hg₀
    have hfun : (fun j => c.χZ (c.hk p.1) c.w j (rc c.w c.P g₀)) =
        fun j : Fin c.a => c.ζk p.1 ^ ((j.val : ZMod (c.l ^ c.K)) * c.γ (rc c.w c.P g₀)).val :=
      funext fun j => c.χZ_w p.1 j hrc
    rw [hfun] at hpt
    exact hpt
end IC
end CgU
open _root_.TameTaylorWilesSystems.CgU hiding IC in
open _root_.AutomorphyLifting.LR.CgU in
theorem interpolationModPower_of_heckeOperatorsExtend (hFm : T.FormsFiniteFreeBaseChange) (hLoc : T.LocalisationIdempotentBaseChange) (hH1 : T.H1) (hRc : T.LocalReciprocityProperties) (hM : PolarisedDeformation.D.HeckeOperatorsExtend) : T.InterpolationModPower := by
  intro l a _ E F L _ T ρb Γ _ U Δ D ι _ _ τ 𝒜 w P b K c x σ hCM hE hl hOver hIrr hAdm hP hq hac hocc hσ
    hiso g hg
  by_cases hKc : K ≤ c
  · rw [Nat.sub_eq_zero_of_le hKc, pow_zero, Ideal.span_singleton_one]; exact le_top
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [TypeIdealGenerators.typeIdeal_eq_span]
    refine (Ideal.span_le.2 ?_).trans bot_le
    rintro r (⟨i, rfl⟩ | ⟨I, f, g', rfl⟩)
    · have h1 : ((σ g).val : Matrix (Fin 0) (Fin 0) (Ol l)).charpoly = 1 := Matrix.det_isEmpty
      simp only [TypeIdealGenerators.charpolyGenerator, h1, Finset.univ_eq_empty, Finset.prod_empty, sub_self, Polynomial.coeff_zero]
      exact Ideal.zero_mem _
    · exact (f 0).elim0
  let ic : IC := IC.mk l a E F L T ρb Γ U Δ D ι τ 𝒜 w P b K c x σ hCM hE hOver hIrr hAdm hP hq hac hocc hσ
    hiso (by omega) ha hFm hLoc hH1 hM
  exact ic.main ParahoricCharacters.blkIw hRc g hg
end
end LR
end
end AutomorphyLifting
end
