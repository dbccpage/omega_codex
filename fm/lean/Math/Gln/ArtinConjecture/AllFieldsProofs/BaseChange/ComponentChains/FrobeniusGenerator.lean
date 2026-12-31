import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GoodComponentLevelChain
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev}

theorem collides_of_frob {𝔭 : Ideal T.Λ} {w : Place p} (hw : w ∉ T) {φ : F.G} (hφ : w.IsFrob F.G φ)
    (h : of ℤ_[p] (T.toCl φ) - 1 ∈ 𝔭) : T.Collides 𝔭 w := by
  intro g hg
  set C := (Subgroup.closure ({T.toCl φ} : Set T.LevelClassGroup)).topologicalClosure with hC
  have hC' : ∀ x ∈ C, of ℤ_[p] x - 1 ∈ 𝔭 := augIdeal_le.1 (by
    rw [hC, augIdeal_topologicalClosure, augIdeal_le]
    rintro _ rfl
    exact h)
  refine hC' _ ?_
  have hG : IsClosed ((F.G : Subgroup (𝔾 p)) : Set (𝔾 p)) := Subgroup.isClosed_of_isOpen _ F.K.isOpen
  have closed : IsClosed (Subtype.val '' {x : F.G | T.toCl x ∈ C} : Set (𝔾 p)) :=
    hG.isClosedEmbedding_subtypeVal.isClosedMap _
      ((Subgroup.isClosed_topologicalClosure _).preimage (map_continuous T.toCl))
  have key : ∀ (j : ℕ) (k : F.G), (((φ ^ j)⁻¹ * k : F.G) : 𝔾 p) ∈ w.I → T.toCl k ∈ C := fun j k hk => by
    have h1 : T.toCl ((φ ^ j)⁻¹ * k) = 1 := toCl_inertia hw hk
    rw [map_mul, map_inv, inv_mul_eq_one, map_pow] at h1
    rw [← h1]
    exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Set.mem_singleton _))) j
  have hx : (g : 𝔾 p) ∈ Subtype.val '' {x : F.G | T.toCl x ∈ C} := by
    refine mem_of_forall_galoisSeq closed fun M => ?_
    have hgD : (g : 𝔾 p) ∈ w.D ⊓ F.K.toSubgroup := Subgroup.mem_inf.2 ⟨hg, g.2⟩
    obtain ⟨j, y, h1, h2⟩ := Place.Aux.approxK (K := F.K) hφ hgD M.field
    obtain ⟨h1, h1'⟩ := Subgroup.mem_inf.1 h1
    have hy : y ∈ F.G := by
      have := mul_mem (show (φ : 𝔾 p) ^ j ∈ F.G from pow_mem φ.2 j) (show ((φ : 𝔾 p) ^ j)⁻¹ * y ∈ F.G from h1')
      rwa [mul_inv_cancel_left] at this
    exact ⟨y, ⟨⟨y, hy⟩, key j ⟨y, hy⟩ (by simpa using h1), rfl⟩, h2⟩
  obtain ⟨x, hx, e⟩ := hx
  rwa [Subtype.ext e] at hx

theorem exists_kills (hT : T.Full) : ∃ (g : Fin 5 → F.G) (η : Fin 5 → F.G → ℤ_[p]),
    (∀ i, η i ∈ T.homs ℤ_[p]) ∧ (Matrix.of fun i j => η i (g j)).det ≠ 0 ∧ ∀ i, F.ε (g i) = 1 := by
  obtain ⟨c, hc, surj, -, zero, -⟩ := F.exists_cyc
  obtain ⟨g₀, hg₀⟩ := surj 1
  let K := {g : F.G // c g = 0}
  let R : T.homs ℤ_[p] →ₗ[ℤ_[p]] K → ℚ_[p] :=
    { toFun := fun η k => ((η : F.G → ℤ_[p]) k.1 : ℚ_[p])
      map_add' := fun η η' => funext fun k => by simp
      map_smul' := fun a η => funext fun k => by simp [Algebra.smul_def, PadicInt.algebraMap_apply] }
  have key : LinearMap.ker R ≤ Submodule.span ℤ_[p] {(⟨c, hc T⟩ : T.homs ℤ_[p])} := fun η hη => by
    refine Submodule.mem_span_singleton.2 ⟨(η : F.G → ℤ_[p]) g₀, Subtype.ext (funext fun g => ?_)⟩
    obtain ⟨f, hf⟩ := T.mem_homs_iff.1 η.2
    obtain ⟨f', hf'⟩ := T.mem_homs_iff.1 (hc T)
    obtain ⟨P, hP⟩ := IsFiniteZpModule.exists_zpow (p := p) (T.toCl g₀)
    have lin : ∀ (f : T.LevelClassGroup →* Multiplicative ℤ_[p]) (a : ℤ_[p]),
        (f (P (.ofAdd a))).toAdd = a * (f (T.toCl g₀)).toAdd := fun f a => by
      refine PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => (f (P (.ofAdd a))).toAdd = a * (f (T.toCl g₀)).toAdd) a
        (isClosed_eq (continuous_toAdd.comp ((IsFiniteZpModule.continuous f).comp ((map_continuous P).comp continuous_ofAdd)))
          (continuous_id.mul continuous_const)) fun n => ?_
      rw [← nsmul_one n, ofAdd_nsmul, map_pow, map_pow, hP, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ : ∃ k : F.G, T.toCl k = T.toCl g * (P (.ofAdd (c g)))⁻¹ := ⟨T.out _, T.toCl_out _⟩
    have h0 : c k = 0 := by rw [hf', hk, map_mul, map_inv, toAdd_mul, toAdd_inv, lin, ← hf', ← hf', hg₀, mul_one, add_neg_cancel]
    have h1 : (η : F.G → ℤ_[p]) k = 0 := PadicInt.coe_eq_zero.1 (congrFun hη ⟨k, h0⟩)
    rw [hf, hk, map_mul, map_inv, toAdd_mul, toAdd_inv, lin, ← hf, ← hf, add_neg_eq_zero] at h1
    simp [h1, mul_comm]
  have h6 : 6 ≤ Module.finrank ℤ_[p] (T.homs ℤ_[p]) := by
    have := BaseChange₃.le_finrank_homs hT
    omega
  have h5 : 5 ≤ Module.finrank ℤ_[p] (LinearMap.range R) := by
    have h2 : Module.finrank ℤ_[p] (LinearMap.ker R) ≤ 1 :=
      (Submodule.finrank_mono key).trans ((finrank_span_le_card _).trans (by simp))
    have := Submodule.finrank_quotient_add_finrank (LinearMap.ker R)
    rw [R.quotKerEquivRange.finrank_eq] at this
    omega
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank h5
  choose η hη using fun i => (u i).2
  have hu : LinearIndependent ℚ_[p] fun i => R (η i) := by
    refine (LinearIndependent.iff_fractionRing ℤ_[p] ℚ_[p]).1 ?_
    simpa [hη, Function.comp_def] using hu.map' (LinearMap.range R).subtype (Submodule.ker_subtype _)
  let v : K → Fin 5 → ℚ_[p] := fun k i => R (η i) k
  have htop : Submodule.span ℚ_[p] (Set.range v) = ⊤ := by
    by_contra hne
    obtain ⟨d, hd0, hd⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    refine hd0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    refine Fintype.linearIndependent_iff.1 hu (fun i => d (Pi.single i 1)) (funext fun k => ?_) i
    have : d (v k) = 0 := LinearMap.mem_ker.1 (LinearMap.le_ker_iff_map.2 hd (Submodule.subset_span ⟨k, rfl⟩))
    rw [pi_eq_sum_univ' (v k), map_sum] at this
    simpa [v, mul_comm] using this
  obtain ⟨κ, a, -, hspan, hind⟩ := exists_linearIndependent' ℚ_[p] v
  let b := Module.Basis.mk hind (by rw [hspan, htop])
  have : Finite κ := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = 5 := (Module.finrank_eq_card_basis b).symm.trans (by simp)
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (a (e j)).1, fun i => η i, fun i => (η i).2, fun h => ?_, fun i => (zero _).1 (a (e i)).2⟩
  have hQ := congrArg (algebraMap ℤ_[p] ℚ_[p]) h
  rw [RingHom.map_det, map_zero, ← Matrix.det_transpose] at hQ
  have unit : IsUnit (Matrix.of fun j i => v (a (e j)) i) :=
    Matrix.linearIndependent_rows_iff_isUnit.1 (hind.comp _ e.injective)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 unit).ne_zero (Eq.trans rfl hQ)

end ArtinAllFieldsProofs.GoodComponentLevelChain
