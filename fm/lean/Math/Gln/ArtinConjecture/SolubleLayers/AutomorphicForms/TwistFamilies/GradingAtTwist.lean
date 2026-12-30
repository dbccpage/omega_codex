import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.Defs
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies
open ArtinSoluble.P Filter Topology IsLocalRing
open PadicHodge (Qp Γ)
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d f r : ℕ}
  {J : Type} [Fintype J] [DecidableEq J] [NeZero f] {n : ℕ} {ρ : Γ p → Module.End (Qp p) (Fin d → Qp p)} {deg : J → ZMod f}
  {κ l : (Γ p → Fin d → Qp p) →ₗ[Qp p] J → Qp p}

variable (H n ρ deg κ) in
structure IsGradedAnyDim : Prop where
  surj : ∀ v, ∃ c ∈ P.Z1 H ρ, κ c = v
  ker : ∀ c ∈ P.Z1 H ρ, κ c = 0 ↔ c ∈ P.B1 H ρ
  exp : ∀ c ∈ P.Z1 H ρ, ∀ ν, ImExp H ρ (idem p f (ν + n)) c → ∀ a, deg a ≠ ν → κ c a = 0
  expStar : ∀ c ∈ P.Z1 H ρ, ∀ ν, (∀ a, deg a = ν → κ c a = 0) → KerExpStar H ρ (idem p f (ν + n)) c

theorem IsGradedAnyDim.card (h : IsGradedAnyDim H n ρ deg κ) (e : ∀ ν : ZMod f, HasExps H ρ ν r) (hr : f * r = Fintype.card J) (ν) : r = Fintype.card {a // deg a = ν} := by
  refine (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun _ => r) (g := fun ν => Fintype.card {a // deg a = ν}) fun ν _ => ?_).1
    (by rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv deg)]; simpa) ν (Finset.mem_univ _)
  obtain ⟨e, m, ind⟩ := e (ν + n)
  suffices LinearIndependent (Qp p) fun i (a : {a // deg a = ν}) => κ (e i) a by simpa using this.fintype_card_le_finrank
  refine Fintype.linearIndependent_iff.2 fun u z => congrFun (ind u ((h.ker _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i).1)).1 (funext fun a => ?_)))
  by_cases q : deg a = ν
  · simpa using congrFun z ⟨a, q⟩
  · simp [fun i => h.exp _ (m i).1 ν (m i).2 a q]

theorem IsGradedAnyDim.isGraded (h : IsGradedAnyDim H n ρ deg κ) (e : ∀ ν, Fin r ≃ {a // deg a = ν}) {κ' : (Γ p → Fin d → Qp p) →ₗ[Qp p] ZMod f → Fin r → Qp p}
    (k : ∀ c ν i, κ' c ν i = κ c (e ν i)) : IsGraded H ρ n κ' := by
  have z (c ν) : κ' c ν = 0 ↔ ∀ a, deg a = ν → κ c a = 0 := by
    rw [funext_iff, (e ν).symm.surjective.forall]; simp [k]
  refine ⟨fun v => (h.surj fun a => v (deg a) ((e _).symm ⟨a, rfl⟩)).imp fun c q => ⟨q.1, funext₂ fun ν => (e ν).symm.surjective.forall.2 ?_⟩,
    fun c m => .trans ⟨fun q => funext fun a => (z c _).1 (congrFun q _) a rfl, fun q => funext fun ν => (z c ν).2 fun a _ => congrFun q a⟩ (h.ker c m),
    fun c m ν i ν' ne => (z c _).2 fun a q => h.exp c m ν i a (q ▸ ne), fun c m ν q => h.expStar c m ν ((z c ν).1 q)⟩
  rintro ⟨a, rfl⟩; rw [k, Equiv.apply_symm_apply, q.2]

variable {t s : Qp p} {c : J → Γ p → Fin d → Qp p} {y : ZMod f → J → Γ p → Fin d → Qp p} (h : Parts H ρ n t c y) (ker : ∀ c ∈ P.Z1 H ρ, l c = 0 ↔ c ∈ P.B1 H ρ)
include h ker

theorem Parts.sum_eq (j a) : ∑ ν, l (y ν j) a = t * l (c j) a := by
  simpa [sub_eq_zero] using congrFun ((ker _ (sub_mem (sum_mem fun ν _ => h.mem ν j) (Submodule.smul_mem _ _ (h.mem_c j)))).2 (h.sum j)) a

theorem Parts.gr (s0 : s ≠ 0) (dual : ∀ j, l (c j) = Pi.single j s) {M : Matrix J J (Qp p)} (hM : ∀ a j, M a j = l (y (deg a) j) a) (det : M.det ≠ 0) :
    IsGradedAnyDim H n ρ deg (M.mulVecLin ∘ₗ l) := by
  have u := M.isUnit_iff_isUnit_det.2 det.isUnit
  have eκ (x) : (M.mulVecLin ∘ₗ l) x = M *ᵥ l x := rfl
  generalize M.mulVecLin ∘ₗ l = κ at eκ ⊢
  have mem {c : J → _} (m : ∀ j, c j ∈ P.Z1 H ρ) (a : J → Qp p) : ∑ j, a j • c j ∈ P.Z1 H ρ := sum_mem fun j _ => Submodule.smul_mem _ _ (m j)
  have lc (v : J → Qp p) : l (∑ j, (v j / s) • c j) = v := by ext; simp [dual, Pi.single_apply, s0]
  have dec (x) (m : x ∈ P.Z1 H ρ) : x - ∑ j, (l x j / s) • c j ∈ P.B1 H ρ := (ker _ (sub_mem m (mem h.mem_c _))).1 (by rw [map_sub, lc, sub_self])
  have kk (x) (m : x ∈ P.Z1 H ρ) : κ x = 0 ↔ x ∈ P.B1 H ρ := by rw [eκ, (Matrix.mulVec_injective_iff_isUnit.2 u).eq_iff' M.mulVec_zero, ker x m]
  have ex (x) (m : x ∈ P.Z1 H ρ) (ν) (i : ImExp H ρ (idem p f (ν + n)) x ∨ x ∈ Set.range (y ν)) (a) (ne : deg a ≠ ν) : κ x a = 0 := by
    have := congrFun ((ker _ (mem (h.mem _) _)).2 (h.exp _ ν x m (dec x m) i _ ne)) a
    simpa [eκ, Matrix.mulVec, dotProduct, hM, div_mul_eq_mul_div, ← Finset.sum_div, s0, mul_comm (l x _)] using this
  refine ⟨(Matrix.mulVec_surjective_iff_isUnit.2 u).forall.2 fun v => ⟨_, mem h.mem_c (v · / s), by rw [eκ, lc]⟩, kk, fun x m ν i => ex x m ν (.inl i),
    fun x m ν z => h.expStar _ ν x m (dec x m) ((kk _ (mem (h.mem _) _)).1 (funext fun a => ?_))⟩
  replace ex (ν ne j) := ex _ (h.mem ν j) ν (.inr ⟨j, rfl⟩) a ne
  obtain ne | rfl := ne_or_eq (deg a) ν
  · simp [ex ν ne]
  have e (j) := (Fintype.sum_eq_single (deg a) fun ν ne => ex ν ne.symm j).symm.trans (h.sum_eq kk j a)
  replace z := mul_eq_zero_of_right t (z a rfl)
  rw [eκ, ← lc (l x), ← eκ] at z
  simpa [e, Finset.mul_sum, mul_left_comm t] using z

end ArtinSoluble.X.CohomologyInFamilies
