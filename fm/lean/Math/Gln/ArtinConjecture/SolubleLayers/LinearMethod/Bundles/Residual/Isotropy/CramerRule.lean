import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Determinant
namespace ArtinSoluble.L.LagrangianBundles.Tr.Iso
open Matrix Function Rep Rep.Point Lines
variable {A M σ : Type} [CommRing A] [AddCommGroup M] [Module A M] [Fintype σ] [DecidableEq σ]

theorem form_zero (two : IsUnit (2 : A)) (b : M →ₗ[A] M →ₗ[A] A) (sym : ∀ x y, b x y = b y x) (l Ψ : M →ₗ[A] σ → A)
    (h : ∀ x, l x = 0 → Ψ x = 0 ∧ b x = 0) {Z : Set (σ → A)} (sp : Submodule.span A Z = ⊤) (aff : ∀ x ∈ Z, ∀ y ∈ Z, x + x - y ∈ Z)
    (hZ : ∀ z ∈ Z, ∃ x, Ψ x = z ∧ b x x = 0) (x y) : b x y = 0 := by
  have top : Ψ.range = ⊤ := top_unique (sp.ge.trans (Submodule.span_le.2 fun z m => (hZ z m).imp fun _ h => h.1))
  have inj := OrzechProperty.injective_of_surjective_of_injective (l.ker.liftQ l le_rfl) (l.ker.liftQ Ψ fun x m => (h x m).1)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) (LinearMap.range_eq_top.1 ((Submodule.range_liftQ _ _ _).trans top))
  obtain ⟨τ, hτ⟩ := Ψ.exists_rightInverse_of_surjective top
  have e (x) : b (τ (Ψ x)) = b x := by
    rw [← sub_eq_zero, ← map_sub]
    exact (h _ ((Submodule.Quotient.eq l.ker).1 (inj (LinearMap.congr_fun hτ (Ψ x))))).2
  obtain ⟨β, s, e⟩ : ∃ β : (σ → A) →ₗ[A] (σ → A) →ₗ[A] A, (∀ x y, β x y = β y x) ∧ ∀ x y, b x y = β (Ψ x) (Ψ y) :=
    ⟨b.compl₁₂ τ τ, fun _ _ => sym _ _, fun x y => by rw [LinearMap.compl₁₂_apply, e, sym x (τ _), e, sym]⟩
  have z (z) (m : z ∈ Z) : β z z = 0 := by obtain ⟨x, rfl, h⟩ := hZ z m; rwa [← e]
  obtain rfl : β = 0 := LinearMap.ext_on sp fun x hx => LinearMap.ext_on sp fun y hy => (two.mul two).mul_right_eq_zero.1 <| by
    have := z _ (aff x hx y hy)
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, z x hx, z y hy, s y x] at this
    linear_combination -this
  exact e x y

theorem span_top [IsLocalRing A] {Z : Set (σ → A)}
    (h : ∀ a : σ → IsLocalRing.ResidueField A, (∀ z ∈ Z, ∑ i, a i * algebraMap A _ (z i) = 0) → ∀ i, a i = 0) : Submodule.span A Z = ⊤ := by
  refine (eq_top_or_exists_le_coatom _).resolve_right fun ⟨N, co, le⟩ => ?_
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.1 (isSimpleModule_iff_isCoatom.2 co)
  obtain rfl := IsLocalRing.eq_maximalIdeal hI
  obtain ⟨f, hf⟩ : ∃ f : (σ → A) →ₗ[A] IsLocalRing.ResidueField A, ∀ z, f z = 0 ↔ z ∈ N :=
    ⟨e.toLinearMap ∘ₗ N.mkQ, fun z => e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)⟩
  have k (z) : f z = ∑ i, (f fun j => if i = j then 1 else 0) * algebraMap A _ (z i) := by
    rw [f.pi_apply_eq_sum_univ z]; simp only [Algebra.smul_def, mul_comm]
  have := h _ fun z m => (k z).symm.trans ((hf z).2 (le (Submodule.subset_span m)))
  exact co.1 (top_unique fun z _ => (hf z).1 (by rw [k]; simp [this]))

variable {p : ℕ} {K : LimitField p} {Λ ν : Type} [CommRing Λ] [Algebra Λ A] [Fintype ν] [DecidableEq ν] {W : MatRep K.toSubgroup ν A} {c : σ → Chain K A ν}

theorem solve {T Z} (hZ : IsStable K Z) (M : GModel Λ W T Z σ) (u : IsUnit (M.det c)) (j) :
    ∃ h ∈ W.selmerCocyclesTrivialOn Λ T Z, (∀ i, Point.ev (c i) h = if i = j then 1 else 0) ∧ ∀ d, M.det (update c j d) = Point.ev d h * M.det c := by
  have sZ : ∀ g : K.toSubgroup, ∀ z ∈ Z, g • z ∈ Z := fun g => hZ g g.2
  obtain ⟨C, hd, hC⟩ : ∃ C : Chain K A ν → Fin M.n ⊕ σ → A, (∀ c, M.det c = (fromRows M.B (of fun i => C (c i))).det) ∧
      ∀ c x, Point.ev c (fun g => M.u (M.z, g • M.z) *ᵥ x) = C c ⬝ᵥ x :=
    ⟨fun c => c.sum fun g a => a ᵥ* M.u (M.z, g • M.z), fun _ => rfl, fun c x => by simp only [ev_apply, Finsupp.sum, sum_dotProduct, dotProduct_mulVec]⟩
  rw [hd, ← isUnit_iff_isUnit_det] at u
  obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 u (Pi.single (.inr j) 1)
  have z : M.B *ᵥ x = 0 := funext fun i => by simpa using congrFun hx (.inl i)
  have sy : IsSymbol Λ W.lin (inertiaOff K T) Z fun t => M.u t *ᵥ x := (M.presents A).1 z
  refine ⟨fun g => M.u (M.z, g • M.z) *ᵥ x, ⟨sy.cocycle sZ M.mem, sy.mem_trivialOn sZ M.mem⟩,
    fun i => (hC _ _).trans ((congrFun hx (.inr i)).trans (by simp [Pi.single_apply])), fun d => ?_⟩
  obtain ⟨a, ha : a ᵥ* _ = _⟩ := vecMul_surjective_iff_isUnit.2 u (C d)
  rw [hC, ← ha, ← dotProduct_mulVec, hx, dotProduct_single_one, hd, hd, ← smul_eq_mul, ← det_updateRow_sum, ← vecMul_eq_sum, ha]
  congr 1; ext (i | i) k
  · simp
  · by_cases e : i = j <;> simp [e]

omit [Fintype σ] in
theorem indep_comp {τ : Type} [DecidableEq τ] {e : τ → σ} (i : Injective e) : Indep Λ W c → Indep Λ W fun i => c (e i) := fun ⟨v, a, b, c⟩ =>
  ⟨v ∘ e, fun _ => a _, fun _ _ => b _ _, fun k => (c (e k)).imp fun _ h => ⟨h.1, fun j m => (h.2 _ m).trans (by simp only [i.eq_iff])⟩⟩

end ArtinSoluble.L.LagrangianBundles.Tr.Iso
