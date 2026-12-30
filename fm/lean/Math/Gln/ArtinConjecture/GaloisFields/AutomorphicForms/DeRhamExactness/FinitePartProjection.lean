import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamExactness.VectorValuedPoincare
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix
noncomputable section
namespace ArtinGaloisProofs.DeRhamExactness
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

abbrev sF : AdeleRing (𝓞 D.K) D.K →+* FiniteAdeleRing (𝓞 D.K) D.K := RingHom.snd _ _
abbrev sI : AdeleRing (𝓞 D.K) D.K →+* InfiniteAdeleRing D.K := RingHom.fst _ _

theorem adele_ext {a b : AdeleRing (𝓞 D.K) D.K} (h1 : sI D a = sI D b) (h2 : sF D a = sF D b) : a = b :=
  Prod.ext h1 h2

def Fin1 (g : RamanujanSelberg.G D.K D.N) : Prop := ∀ a b, sF D (g.val a b) = if a = b then 1 else 0

theorem finPart_iff (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) :
    IsFinPartA D u h ↔ (∀ a b, sI D (h.val a b) = if a = b then 1 else 0) ∧ ∀ a b, sF D (h.val a b) = u.val a b := by
  unfold IsFinPartA
  constructor
  · intro H; exact ⟨fun a b => (H a b).1, fun a b => (H a b).2⟩
  · intro H a b; exact ⟨H.1 a b, H.2 a b⟩

theorem sF_mul_apply_eq_sum (M M' : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K)) (a b : Fin D.N) :
    sF D ((M * M') a b) = ∑ c, sF D (M a c) * sF D (M' c b) := by
  rw [Matrix.mul_apply, map_sum]; simp only [map_mul]

theorem sI_matrix_mul_apply (M M' : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K)) (a b : Fin D.N) :
    sI D ((M * M') a b) = ∑ c, sI D (M a c) * sI D (M' c b) := by
  rw [Matrix.mul_apply, map_sum]; simp only [map_mul]

def fM (m : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) : Matrix (Fin D.N) (Fin D.N) (AdeleRing (𝓞 D.K) D.K) :=
  Matrix.of fun a b => ((if a = b then 1 else 0 : InfiniteAdeleRing D.K), m a b)

theorem sF_fM_apply (m : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) a b : sF D (fM D m a b) = m a b := rfl
theorem sI_fM_eq_ite (m : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) a b :
    sI D (fM D m a b) = if a = b then 1 else 0 := rfl

theorem fM_mul_fM (m m' : Matrix (Fin D.N) (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)) : fM D m * fM D m' = fM D (m * m') := by
  refine Matrix.ext fun a b => adele_ext D ?_ ?_
  · rw [sI_matrix_mul_apply]; simp only [sI_fM_eq_ite]; simp
  · rw [sF_mul_apply_eq_sum]; simp only [sF_fM_apply]; rw [Matrix.mul_apply]

theorem fM_one_eq_one : fM D 1 = 1 := by
  refine Matrix.ext fun a b => adele_ext D ?_ ?_
  · rw [sI_fM_eq_ite, Matrix.one_apply]; split_ifs <;> simp
  · rw [sF_fM_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem exists_isFinPartA (u : FiniteAdelicGL₁₁ D) : ∃ h, IsFinPartA D u h :=
  ⟨⟨fM D u.val, fM D u⁻¹.val, by rw [fM_mul_fM, Units.mul_inv, fM_one_eq_one], by rw [fM_mul_fM, Units.inv_mul, fM_one_eq_one]⟩,
    (finPart_iff D u _).2 ⟨fun a b => sI_fM_eq_ite D _ a b, fun a b => sF_fM_apply D _ a b⟩⟩

theorem isFinPartA_finA₂ (u : FiniteAdelicGL₁₁ D) : IsFinPartA D u (adelicOfFinitePart D u) := Classical.epsilon_spec (exists_isFinPartA D u)

theorem eq_finA_of_isFinPartA (u : FiniteAdelicGL₁₁ D) (h : RamanujanSelberg.G D.K D.N) (hh : IsFinPartA D u h) : h = adelicOfFinitePart D u := by
  have h1 := (finPart_iff D u h).1 hh
  have h2 := (finPart_iff D u _).1 (isFinPartA_finA₂ D u)
  ext a b
  exact adele_ext D (by rw [h1.1, h2.1]) (by rw [h1.2, h2.2])

theorem finA_mul (u u' : FiniteAdelicGL₁₁ D) : adelicOfFinitePart D (u * u') = adelicOfFinitePart D u * adelicOfFinitePart D u' := by
  symm; apply eq_finA_of_isFinPartA
  have h1 := (finPart_iff D u _).1 (isFinPartA_finA₂ D u)
  have h2 := (finPart_iff D u' _).1 (isFinPartA_finA₂ D u')
  refine (finPart_iff D _ _).2 ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [Units.val_mul, sI_matrix_mul_apply]; simp only [h1.1, h2.1]; simp
  · rw [Units.val_mul, sF_mul_apply_eq_sum]; simp only [h1.2, h2.2]; rw [Units.val_mul, Matrix.mul_apply]

theorem finA_commute_of_fin1 (u : FiniteAdelicGL₁₁ D) (g : RamanujanSelberg.G D.K D.N) (hg : Fin1 D g) : g * adelicOfFinitePart D u = adelicOfFinitePart D u * g := by
  have h1 := (finPart_iff D u _).1 (isFinPartA_finA₂ D u)
  ext a b
  refine adele_ext D ?_ ?_
  · rw [Units.val_mul, Units.val_mul, sI_matrix_mul_apply, sI_matrix_mul_apply]; simp only [h1.1]; simp
  · rw [Units.val_mul, Units.val_mul, sF_mul_apply_eq_sum, sF_mul_apply_eq_sum]
    have e1 : ∀ c, sF D (g.val a c) = if a = c then 1 else 0 := hg a
    have e2 : ∀ c, sF D (g.val c b) = if c = b then 1 else 0 := fun c => hg c b
    simp only [h1.2, e1, e2]; simp

theorem finP_apply (x : RamanujanSelberg.G D.K D.N) a b : (adelicFinitePart D x).val a b = sF D (x.val a b) := rfl

theorem finP_mul_of_fin1 (x g : RamanujanSelberg.G D.K D.N) (hg : Fin1 D g) : adelicFinitePart D (x * g) = adelicFinitePart D x := by
  rw [map_mul]
  have : adelicFinitePart D g = 1 :=
    Units.ext (Matrix.ext fun a b => by rw [finP_apply, hg, Units.val_one, Matrix.one_apply])
  rw [this, mul_one]

theorem finP_mul_finA (x : RamanujanSelberg.G D.K D.N) (u : FiniteAdelicGL₁₁ D) : adelicFinitePart D (x * adelicOfFinitePart D u) = adelicFinitePart D x * u := by
  rw [map_mul]
  congr 1
  exact Units.ext (Matrix.ext fun a b => by rw [finP_apply]; exact ((finPart_iff D u _).1 (isFinPartA_finA₂ D u)).2 a b)

def cU (U : Subgroup (FiniteAdelicGL₁₁ D)) (x : RamanujanSelberg.G D.K D.N) : FiniteAdelicGL₁₁ D :=
  (adelicFinitePart D x)⁻¹ * (Quotient.out (QuotientGroup.mk (adelicFinitePart D x) : FiniteAdelicGL₁₁ D ⧸ U))

theorem cU_mem_subgroup (U : Subgroup (FiniteAdelicGL₁₁ D)) (x : RamanujanSelberg.G D.K D.N) : cU D U x ∈ U := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul U (adelicFinitePart D x)
  rw [cU, hh, ← mul_assoc, inv_mul_cancel, one_mul]; exact h.2

theorem cU_mul_eq_of_fin1 (U : Subgroup (FiniteAdelicGL₁₁ D)) (x g : RamanujanSelberg.G D.K D.N) (hg : Fin1 D g) : cU D U (x * g) = cU D U x := by
  rw [cU, cU, finP_mul_of_fin1 D x g hg]

theorem cU_mul_finA (U : Subgroup (FiniteAdelicGL₁₁ D)) (x : RamanujanSelberg.G D.K D.N) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U) :
    cU D U (x * adelicOfFinitePart D u) = u⁻¹ * cU D U x := by
  have e : (QuotientGroup.mk (adelicFinitePart D x * u) : FiniteAdelicGL₁₁ D ⧸ U) = QuotientGroup.mk (adelicFinitePart D x) :=
    QuotientGroup.eq.2 (by simpa [mul_assoc] using U.inv_mem hu)
  rw [cU, cU, finP_mul_finA, e, mul_inv_rev, mul_assoc]

def rU (U : Subgroup (FiniteAdelicGL₁₁ D)) (x : RamanujanSelberg.G D.K D.N) : RamanujanSelberg.G D.K D.N := x * adelicOfFinitePart D (cU D U x)

theorem rU_mul_eq_of_fin1 (U : Subgroup (FiniteAdelicGL₁₁ D)) (x g : RamanujanSelberg.G D.K D.N) (hg : Fin1 D g) : rU D U (x * g) = rU D U x * g := by
  rw [rU, rU, cU_mul_eq_of_fin1 D U x g hg, mul_assoc, finA_commute_of_fin1 D _ g hg, ← mul_assoc]

theorem rU_mul_eq_of_isFinPartA (U : Subgroup (FiniteAdelicGL₁₁ D)) (x h : RamanujanSelberg.G D.K D.N) (u : FiniteAdelicGL₁₁ D) (hu : u ∈ U) (hh : IsFinPartA D u h) :
    rU D U (x * h) = rU D U x := by
  rw [eq_finA_of_isFinPartA D u h hh, rU, rU, cU_mul_finA D U x u hu, mul_assoc, ← finA_mul, mul_inv_cancel_left]

abbrev pull {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ} (r : RamanujanSelberg.G D.K D.N → RamanujanSelberg.G D.K D.N) (ω : Alt D V k) :
    Alt D V k := (LinearMap.funLeft ℂ V r).compAlternatingMap ω

theorem pairT_pullback {V : Type} [AddCommGroup V] [Module ℂ V] (r : RamanujanSelberg.G D.K D.N → RamanujanSelberg.G D.K D.N) :
    ∀ (k : ℕ) (ω : Alt D V k) X x, chevalleyEilenbergPairTerm D k (pull D r ω) X x = chevalleyEilenbergPairTerm D k ω X (r x)
  | 0, _, _, _ => by simp [chevalleyEilenbergPairTerm]
  | k + 1, ω, X, x => by simp only [chevalleyEilenbergPairTerm]; rfl

theorem chevalleyEilenbergValue_pullback {V : Type} [AddCommGroup V] [Module ℂ V] (r : RamanujanSelberg.G D.K D.N → RamanujanSelberg.G D.K D.N)
    (hr : ∀ x Y, r (x * ex D j Y) = r x * ex D j Y) (k : ℕ) (ω : Alt D V k) X (ℓ : Module.Dual ℂ V) x :
    diagonalChevalleyEilenbergValue D j (triv D V) k (pull D r ω) X ℓ x = diagonalChevalleyEilenbergValue D j (triv D V) k ω X ℓ (r x) := by
  simp only [diagonalChevalleyEilenbergValue, dRho_triv, pairT_pullback, dC, rightDerivative₃, LinearMap.compAlternatingMap_apply, LinearMap.funLeft_apply,
    Function.comp_apply, hr]

theorem pullback_rU_mem_forms {V : Type} [AddCommGroup V] [Module ℂ V] (U : Subgroup (FiniteAdelicGL₁₁ D)) (k : ℕ) (ω : Alt D V k)
    (hω : ω ∈ Om D j (triv D V) ⊥ k) (hex : ∀ Y, Fin1 D (ex D j Y)) :
    pull D (rU D U) ω ∈ Om D j (triv D V) U k := by
  refine ⟨fun X hX => ?_, fun X ℓ x => ?_, fun X u hu h x hh => ?_, fun κ hk h hh X x => ?_⟩
  · simp [hω.1 X hX]
  · have := hω.2.1 X ℓ (rU D U x)
    simp only [IsSmoothAtInfinity₂, LinearMap.compAlternatingMap_apply, LinearMap.funLeft_apply, Function.comp_apply] at this ⊢
    simp only [rU_mul_eq_of_fin1 D U _ _ (hex _)]
    exact this
  · simp only [LinearMap.compAlternatingMap_apply, LinearMap.funLeft_apply, Function.comp_apply]
    rw [rU_mul_eq_of_isFinPartA D U x h u hu hh]
  · have h1 : Fin1 D h := fun a b => hh.1 a b
    have := hω.2.2.2 κ hk h hh X (rU D U x)
    simp only [triv, MonoidHom.one_apply, Module.End.one_apply] at this ⊢
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.funLeft_apply, Function.comp_apply]
    rw [this, rU_mul_eq_of_fin1 D U x h h1]

theorem exUp_of (hex : ∀ {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) Y, Fin1 D (ex D j Y)) : ArtinGalois.HarmonicFormComparison.ExUp := by
  intro B D j U hT n ω hω hc
  have hω0 : ω ∈ Om D j (triv D ℂ) ⊥ (n + 1) := ⟨hω.1, hω.2.1, fun X u hu h x hh => by
    rw [Subgroup.mem_bot] at hu; subst hu; exact hω.2.2.1 X 1 U.one_mem h x hh, hω.2.2.2⟩
  obtain ⟨β, hβ, hβc⟩ := hT n ω hω0 hc
  refine ⟨pull D (rU D U) β, pullback_rU_mem_forms D j U n β hβ (hex D j), fun X ℓ x => ?_⟩
  rw [chevalleyEilenbergValue_pullback D j (rU D U) (fun x Y => rU_mul_eq_of_fin1 D U x _ (hex D j Y)), hβc]
  congr 1
  exact hω.2.2.1 X (cU D U x) (cU_mem_subgroup D U x) (adelicOfFinitePart D (cU D U x)) x (isFinPartA_finA₂ D _)

end ArtinGaloisProofs.DeRhamExactness
