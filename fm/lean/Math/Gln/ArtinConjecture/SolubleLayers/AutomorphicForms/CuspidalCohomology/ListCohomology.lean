import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.ListDefs
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter Matrix ArtinSoluble.L.Op
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ finitePlaceInclusion₂ cpt)
open Z.K (cob)
variable {K : IntermediateField ℚ Qb} [NumberField K] {N : ℕ} {δ H : Type} [Fintype δ] [DecidableEq δ] [AddCommGroup H] [Module ℂ H]

def IsCoc (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (n : ℕ) (η : AdelicCochain K N ℂ δ) : Prop :=
  IsComplexCochain V U η ∧ (∀ s, s.length ≠ n + 1 → η s = 0) ∧ cob η = 0

namespace LCoh
open Z.K (cob_congr cob_zero cob_ofFn)

theorem exists_class {T W : Type} [CommRing T] [Algebra ℂ T] [AddCommGroup W] [Module ℂ W] (C : CochainComplex (ModuleCat.{0} T) ℕ) (n : ℕ)
    (f : C.X n →+ W) (inj : Function.Injective f) (lin : ∀ (z : ℂ) x, f (algebraMap ℂ T z • x) = z • f x) :
    ∃ c : W →ₛₗ[algebraMap ℂ T] C.homology n, (∀ x, ∃ z, (C.d n (n + 1)).hom z = 0 ∧ c (f z) = x) ∧ ∀ z, (C.d n (n + 1)).hom z = 0 →
      (c (f z) = 0 ↔ ∃ y, (C.d (n - 1) n).hom y = z) ∧ ∀ t : T, c (f (t • z)) = t • c (f z) := by
  let Z := LinearMap.ker (C.d n (n + 1)).hom
  obtain ⟨π, s, k⟩ : ∃ π : Z →ₗ[T] C.homology n, Function.Surjective π ∧ ∀ z, π z = 0 ↔ ∃ y, (C.d (n - 1) n).hom y = z := by
    let S := C.sc' (n - 1) n (n + 1)
    let e : (_ ⧸ LinearMap.range S.moduleCatToCycles) ≃ₗ[T] C.homology n :=
      ((C.homologyIsoSc' (n - 1) n (n + 1) (by cases n <;> simp) (by simp)).trans S.moduleCatHomologyIso).symm.toLinearEquiv
    exact ⟨e.toLinearMap ∘ₗ (LinearMap.range S.moduleCatToCycles).mkQ, e.surjective.comp (LinearMap.range S.moduleCatToCycles).mkQ_surjective,
      fun z => e.map_eq_zero_iff.trans ((Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun _ => Subtype.ext_iff))⟩
  let _ : Module ℂ Z := .compHom _ (algebraMap ℂ T)
  let g : Z →ₗ[ℂ] W := ⟨⟨fun z => f z, fun _ _ => f.map_add _ _⟩, fun z x => lin z x⟩
  obtain ⟨r, e⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (inj.comp Subtype.val_injective))
  obtain ⟨c, h⟩ : ∃ c : W →ₛₗ[algebraMap ℂ T] C.homology n, ∀ z : Z, c (f z) = π z :=
    ⟨⟨⟨fun w => π (r w), by simp⟩, fun z w => (congrArg π (r.map_smul z w)).trans (π.map_smul (algebraMap ℂ T z) (r w))⟩,
      fun z => congrArg π (LinearMap.congr_fun e z)⟩
  refine ⟨c, s.forall.2 fun z => ⟨z, z.2, h z⟩, fun z hz => ?_⟩
  rw [h ⟨z, hz⟩]
  exact ⟨k _, fun t => (h (t • ⟨z, hz⟩)).trans (π.map_smul ..)⟩

theorem list_cases {I : Type} (n : ℕ) (s : List I) : s.length ≠ n ∨ ∃ v : Fin n → I, .ofFn v = s :=
  (ne_or_eq ..).imp_right (by rintro rfl; exact ⟨_, s.ofFn_get⟩)

section
variable {T Γ M : Type} [CommRing T] [Group Γ] [AddCommGroup M] [Module T M] (ρ : Representation T Γ M) {n : ℕ}

variable (n) in
def hom : ((Fin n → Γ) → M) →ₗ[T] List Γ → M := .pi fun s =>
  if s.length = n + 1 then ρ (s.getD 0 1) ∘ₗ .proj (R := T) (φ := fun _ : Fin n → Γ => M) fun i => (s.getD i 1)⁻¹ * s.getD (i + 1) 1 else 0

theorem hom_ofFn (c) (v : Fin (n + 1) → Γ) : hom ρ n c (.ofFn v) = ρ (v 0) (c fun i => (v i.castSucc)⁻¹ * v i.succ) := by
  have e : ∀ i, v i = (List.ofFn v).getD i 1 := fun i => by rw [List.getD_eq_getElem _ _ (by simpa using i.2), List.getElem_ofFn]
  rw [hom, LinearMap.pi_apply, if_pos List.length_ofFn]
  generalize List.ofFn v = s at e
  simp only [e]; rfl

theorem hom_deg (c) {s} (h : List.length s ≠ n + 1) : hom ρ n c s = 0 := by rw [hom, LinearMap.pi_apply, if_neg h]; rfl

theorem hom_d (c : (Fin n → Γ) → M) :
    hom ρ (n + 1) (((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d n (n + 1)).hom c) = cob (hom ρ n c) := by
  have d : ((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d n (n + 1)).hom c = fun g : Fin (n + 1) → Γ =>
      ρ (g 0) (c fun i => g i.succ) + ∑ j : Fin (n + 1), (-1 : T) ^ (j.1 + 1) • c (j.contractNth (· * ·) g) := by
    rw [groupCohomology.inhomogeneousCochains.d_def]; rfl
  rw [d]; funext s
  obtain h | ⟨v, rfl⟩ := list_cases (n + 2) s
  · rw [hom_deg ρ _ h, cob_congr fun t _ _ => hom_deg ρ c (by omega), cob_zero]
  rw [cob_ofFn, Fin.sum_univ_succ]
  simp only [hom_ofFn, map_add, map_sum, map_smul]
  refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun j _ => ?_)
  rw [← Int.cast_smul_eq_zsmul T, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.succ_succAbove_zero]
  refine congrArg (fun g => (-1 : T) ^ (j.1 + 1) • ρ (v 0) (c g)) (funext fun i => ?_)
  rw [← Fin.inv_partialProd_mul_eq_contractNth, eq_inv_smul_iff.2 (Fin.partialProd_left_inv v)]
  simp [mul_assoc]

theorem hom_inj : Function.Injective (hom ρ n) := fun c c' e => funext fun g => by
  simpa only [hom_ofFn, Fin.partialProd_right_inv, Fin.partialProd_zero, map_one, Module.End.one_apply] using congrFun e (.ofFn (Fin.partialProd g))

def Eqv (η : List Γ → M) : Prop := η [] = 0 ∧ ∀ γ s, η (s.map (γ * ·)) = ρ γ (η s)

theorem hom_eqv (c) : Eqv ρ (hom ρ n c) := ⟨hom_deg ρ c (by simp), fun γ s => by
  obtain h | ⟨v, rfl⟩ := list_cases (n + 1) s
  · rw [hom_deg ρ c h, hom_deg ρ c (by simpa using h), map_zero]
  · rw [List.map_ofFn, hom_ofFn, hom_ofFn]; simp [mul_assoc]⟩

theorem exists_hom {η} (h : Eqv ρ η) (n) : ∃ c, ∀ s, s.length = n + 1 → hom ρ n c s = η s := by
  refine ⟨fun g => η (.ofFn (Fin.partialProd g)), fun s e => ?_⟩
  obtain ⟨v, rfl⟩ := Z.K.exists_ofFn e
  rw [hom_ofFn, ← h.2, List.map_ofFn]
  exact congrArg (fun v => η (.ofFn v)) (Fin.partialProd_left_inv v)

theorem exact_iff (c : (Fin n → Γ) → M) :
    (∃ y, ((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d (n - 1) n).hom y = c) ↔ ∃ θ, Eqv ρ θ ∧ cob θ = hom ρ n c := by
  have key : ∀ θ θ', cob θ = hom ρ n c → (∀ s, s.length = n → θ' s = θ s) → (∀ s, s.length ≠ n → θ' s = 0) → cob θ' = hom ρ n c :=
    fun θ θ' e a b => funext fun s => by
      by_cases h : s.length = n + 1
      · rw [← e]; exact cob_congr fun t _ _ => a t (by omega)
      · rw [hom_deg ρ _ h, cob_congr fun t _ _ => b t (by omega), cob_zero]
  rcases n with _ | n
  · have z : cob (0 : List Γ → M) = hom ρ 0 0 := Z.K.cobHom.map_zero.trans (map_zero _).symm
    rw [HomologicalComplex.shape _ _ _ (by simp)]
    exact ⟨fun ⟨_, e⟩ => ⟨0, ⟨rfl, by simp⟩, z.trans (congrArg _ e)⟩, fun ⟨θ, h, e⟩ => ⟨0, hom_inj ρ (z.symm.trans
      (key θ 0 e (fun s e => by rw [List.length_eq_zero_iff.1 e, h.1]; rfl) fun _ _ => rfl))⟩⟩
  refine ⟨fun ⟨y, e⟩ => ⟨_, hom_eqv ρ (n := n) y, (hom_d ρ (n := n) y).symm.trans (congrArg _ e)⟩, fun ⟨θ, h, e⟩ => ?_⟩
  obtain ⟨y, k⟩ := exists_hom ρ h n
  exact ⟨y, hom_inj ρ ((hom_d ρ y).trans (key θ _ e k fun _ => hom_deg ρ y))⟩

theorem main [Algebra ℂ T] [Module ℂ M] [IsScalarTower ℂ T M] {W : Type} [AddCommGroup W] [Module ℂ W] (j : M →ₗ[ℂ] W) (inj : Function.Injective j)
    (P Q : (List Γ → W) → Prop) (hP : ∀ η, P η ↔ ∃ θ, Eqv ρ θ ∧ j ∘ θ = η) (hQ : ∀ η, Q η ↔ P η ∧ (∀ s, s.length ≠ n + 1 → η s = 0) ∧ cob η = 0)
    (op : T → (List Γ → W) → List Γ → W) (hop : ∀ t θ, op t (j ∘ θ) = j ∘ (t • θ)) :
    ∃ c : (List Γ → W) →ₛₗ[algebraMap ℂ T] groupCohomology (Rep.of ρ) n, (∀ x, ∃ η, Q η ∧ c η = x) ∧ ∀ η, Q η →
      (c η = 0 ↔ ∃ θ, P θ ∧ cob θ = η) ∧ ∀ t, Q (op t η) ∧ c (op t η) = t • c η := by
  let f := j.compLeft (List Γ) ∘ₗ (hom ρ n).restrictScalars ℂ
  obtain ⟨c, s, k⟩ := exists_class (groupCohomology.inhomogeneousCochains (Rep.of ρ)) n f.toAddMonoidHom (inj.comp_left.comp (hom_inj ρ))
    fun z (x : (Fin n → Γ) → M) => (congrArg f (algebraMap_smul T z x)).trans (f.map_smul z x)
  have cj (θ : List Γ → M) : cob (j ∘ θ) = j ∘ cob θ := funext fun s => (Z.K.map_cob j θ s).symm
  have cl (z : (Fin n → Γ) → M) : cob (j ∘ hom ρ n z) = 0 ↔ ((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d n (n + 1)).hom z = 0 := by
    rw [cj, ← hom_d]
    exact (map_eq_zero_iff (j.compLeft (List Γ)) inj.comp_left).trans (map_eq_zero_iff _ (hom_inj ρ))
  have q (z h) : Q (j ∘ hom ρ n z) := (hQ _).2 ⟨(hP _).2 ⟨_, hom_eqv ρ z, rfl⟩, fun s e => by simp [hom_deg ρ z e], (cl z).2 h⟩
  refine ⟨c, fun x => (s x).elim fun z h => ⟨_, q z h.1, h.2⟩, fun η h => ?_⟩
  obtain ⟨p, b, d⟩ := (hQ η).1 h
  obtain ⟨θ, a, rfl⟩ := (hP η).1 p
  obtain ⟨z, rfl⟩ : ∃ z, hom ρ n z = θ := (exists_hom ρ a n).imp fun z e => funext fun s => (eq_or_ne _ _).elim (e s)
    fun h => (hom_deg ρ z h).trans ((map_eq_zero_iff j inj).1 (b s h)).symm
  rw [cl] at d
  refine ⟨(k z d).1.trans ((exact_iff ρ z).trans ?_), fun t => ?_⟩
  · simp only [hP, exists_exists_and_eq_and, cj, inj.comp_left.eq_iff]
  · rw [hop, ← map_smul]
    exact ⟨q _ ((LinearMap.ker ((groupCohomology.inhomogeneousCochains (Rep.of ρ)).d n (n + 1)).hom).smul_mem t d), (k z d).2 t⟩
end

omit [Fintype δ] [DecidableEq δ] in
theorem right_eq (r : MonoidAlgebra ℂ (FiniteAdelicGeneralLinear₂ K N)) (η : AdelicCochain K N ℂ δ) (s) : right.asAlgebraHom r η s = ArithmeticGroupCohomology.transl _ r (η s) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => funext g; rw [ArithmeticGroupCohomology.transl_single, Representation.asAlgebraHom_single]; rfl
end LCoh

theorem exists_coh (V : GL (Fin N) K →* Matrix δ δ ℂ) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) {T : Type} [CommRing T] [Algebra ℂ T] (a : (ArithmeticGroupCohomology.Level.triv ℂ U).Act T) (n : ℕ) :
    ∃ c : AdelicCochain K N ℂ δ →ₛₗ[algebraMap ℂ T] AutomorphicCohomology.coefficientCohomology a (rows V) (ArtinGalois.Z.iK K N) n, (∀ x, ∃ η, IsCoc V U n η ∧ c η = x) ∧ ∀ η, IsCoc V U n η →
      (c η = 0 ↔ Exact (IsComplexCochain V U) η) ∧ ∀ t, IsCoc V U n (right.asAlgebraHom (a.op t) η) ∧ c (right.asAlgebraHom (a.op t) η) = t • c η := by
  have e (γ) (x y : δ → ℂ) : x ᵥ* V γ = y ↔ x = y ᵥ* V γ⁻¹ := by
    constructor <;> rintro rfl <;> simp [← map_mul]
  refine LCoh.main (AutomorphicCohomology.coefficientRepresentation a (rows V) (ArtinGalois.Z.iK K N)) (n := n) ⟨⟨ArithmeticGroupCohomology.Fn.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩ Subtype.val_injective (IsComplexCochain V U) (IsCoc V U n)
    (fun η => ⟨fun h => ?_, ?_⟩) (fun _ => .rfl) (fun t => right.asAlgebraHom (a.op t)) fun t θ => funext (LCoh.right_eq _ _)
  · refine ⟨fun s => ⟨η s, fun u g => (h.right u u.2 s g).trans (one_smul ℂ _).symm⟩, ⟨Subtype.ext h.nil, fun γ s => ArithmeticGroupCohomology.Fn.ext fun g => ?_⟩, rfl⟩
    have := h.left γ s ((ArtinGalois.Z.iK K N γ)⁻¹ * g)
    rwa [mul_inv_cancel_left, e] at this
  · rintro ⟨θ, h, rfl⟩
    refine ⟨congrArg ArithmeticGroupCohomology.Fn.val h.1, fun γ s g => (e ..).2 ?_, fun u hu s g => ((θ s).2 ⟨u, hu⟩ g).trans (one_smul ℂ _)⟩
    exact (congrArg (ArithmeticGroupCohomology.Fn.val · (ArtinGalois.Z.iK K N γ * g)) (h.2 γ s)).trans (congrArg (fun g => (θ s).val g ᵥ* V γ⁻¹) (inv_mul_cancel_left _ g))

end ArtinSoluble.X.CuspidalCohomology
