import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.QuotientDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
noncomputable section
namespace ArtinSoluble.L.Rep.DivisibilityProducts
open Matrix Submodule Function
section
variable {C T E ι n ν μ : Type} [CommRing C] [AddCommGroup T] [Module C T] [AddCommGroup E] [Module C E]

theorem moduleMulVec_map_rows [Fintype ν] (f : (n → C) →ₗ[C] E) (M : Matrix μ ν C) (e : Matrix ν n C) : mvec M (fun j => f (e j)) = fun i => f ((M * e) i) := by
  ext i; simp only [mvec, ← f.map_smul, ← map_sum]; congr 1; ext; simp [mul_apply]

theorem exists_rows [Fintype n] [DecidableEq n] (x : n → E) : ∃ f : (n → C) →ₗ[C] E, x = fun j => f ((1 : Matrix n n C) j) :=
  ⟨Fintype.linearCombination C x, (matVec_one (R := C) x).symm⟩

theorem exists_lift {π : (n → C) →ₗ[C] T} (s : Surjective π) (f : (n → C) →ₗ[C] E) (h : π.ker ≤ f.ker) : ∃ φ : T →ₗ[C] E, ∀ v, φ (π v) = f v :=
  ⟨π.ker.liftQ f h ∘ₗ (π.quotKerEquivOfSurjective s).symm.toLinearMap, by simp⟩

theorem span_eq {π : (ι → C) →ₗ[C] T} {π' : (n → C) →ₗ[C] T} (s : Surjective π') (l : μ → ι → C) :
    ∃ l' : μ → n → C, (span C (.range l)).map π = (span C (.range l')).map π' :=
  ⟨surjInv s ∘ π ∘ l, by simp only [map_span, ← Set.range_comp, comp_def, surjInv_eq]⟩

variable [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype ν] [DecidableEq ν]
theorem fitt_iff {π : (ι → C) →ₗ[C] T} (s : Surjective π) (L) (I : Ideal C) :
    fitt C (T ⧸ Submodule.map π L) ≤ I ↔ ∀ M : Matrix ι ι C, (∀ i, M i ∈ π.ker ⊔ L) → M.det ∈ I := by
  rw [fitt_le_iff_of_surjective (π := (L.map π).mkQ ∘ₗ π) ((mkQ_surjective _).comp s), sup_comm, ← comap_map_eq]; simp

theorem fittLe_congr {π : (ι → C) →ₗ[C] T} {π' : (n → C) →ₗ[C] T} (s : Surjective π) (s' : Surjective π') {L L' k I}
    (e : Submodule.map π L = .map π' L') (h : FittLe (π.ker ⊔ L) k I) : FittLe (π'.ker ⊔ L') k I := fun t => by
  obtain ⟨t', f⟩ := span_eq (π := π') s t
  rw [sup_assoc, ← fitt_iff s', Submodule.map_sup, ← e, f, ← Submodule.map_sup, fitt_iff s, ← sup_assoc]; exact h t'

variable {p : ℕ} {K : Subgroup (𝔾 p)}
structure DividesOnPresentation (D : Matrix μ n C) (u : K → Matrix ν n C) (B : Matrix n ν C) (r : ℕ) (Θ : C) (N : Submodule C (n → C))
    (l m : Fin r → n → C) : Prop where
  rel : ∀ i, D i ∈ N
  inj : ∀ w, ∃ v ∈ N, v ᵥ* B = w ᵥ* B
  loc : ∀ z ∈ pPlaces p, ∃ e : Matrix ν n C, ∀ g : K, g • z = z → ∀ i, u g i - (u g * B * e) i ∈ N ⊔ (span C (.range l) ⊔ span C (.range m))
  rank : FittLe N (r - 1) ⊥
  dvd : FittLe (N ⊔ span C (.range l)) 0 (.span {Θ})

theorem divides_iff {A : Type} [CommRing A] [Algebra A C] {W : MatRep K ν C} {S} {D : Matrix μ n C} {u} {B : Matrix n ν C} {r Θ}
    (P : Presents (W.Z1 A S) D u) (d : D * B = 0) (b : ∀ g, u g * B = W g - 1) : Divides A W S r Θ ↔ ∃ N l m, DividesOnPresentation D u B r Θ N l m := by
  have cob {κ E : Type} [AddCommGroup E] [Module C E] (f : (κ → C) →ₗ[C] E) (e : Matrix ν κ C) (g) :
      W.tensor E g (fun j => f (e j)) - (fun j => f (e j)) = fun i => f ((u g * B * e) i) := by
    rw [MatRep.tensor_apply, moduleMulVec_map_rows, b, Matrix.sub_mul, Matrix.one_mul]; exact funext fun _ => (f.map_sub ..).symm
  constructor
  · rintro ⟨ι, _, _, N, l, m, ⟨h, hZ, H⟩, f₁, f₂⟩
    obtain ⟨x, hx, rfl⟩ := (P _).surjOn hZ
    obtain ⟨π, rfl⟩ := exists_rows (C := C) x
    simp only [Set.mem_setOf_eq, moduleMulVec_map_rows, Matrix.mul_one] at hx H
    have s : Surjective π := by
      rw [← LinearMap.range_eq_top, ← ker_mkQ π.range, LinearMap.ker_eq_top]
      exact (H _ _).1 ⟨0, by ext; simp [mvec, eq_comm (a := (0 : _ ⧸ π.range))]⟩
    obtain ⟨l', el⟩ := span_eq (π := N.mkQ) s l
    obtain ⟨m', em⟩ := span_eq (π := N.mkQ) s m
    refine ⟨π.ker, l', m', congrFun hx, fun w => ?_, fun z hz => ?_,
      by simpa using fittLe_congr (L := ⊥) (L' := ⊥) N.mkQ_surjective s (by simp) (by simpa using f₁),
      fittLe_congr N.mkQ_surjective s el (by rwa [ker_mkQ])⟩
    · obtain ⟨φ, e⟩ := exists_lift s ((π.ker.map B.vecMulLinear).mkQ ∘ₗ B.vecMulLinear) fun v m => (Quotient.mk_eq_zero _).2 ⟨v, m, rfl⟩
      have := (H _ φ).1 ⟨_, funext fun g => (cob (π.ker.map B.vecMulLinear).mkQ 1 g).trans (by simp only [e, Matrix.mul_one]; rfl)⟩
      exact (Quotient.mk_eq_zero (π.ker.map B.vecMulLinear)).1 ((e w).symm.trans (LinearMap.congr_fun this _))
    · set L := π.ker ⊔ (span C (.range l') ⊔ span C (.range m'))
      obtain ⟨φ, e⟩ := exists_lift s L.mkQ (by rw [ker_mkQ]; exact le_sup_left)
      obtain ⟨y, hy⟩ := (H _ φ).2 (fun v hv => by
        have := mem_map_of_mem (f := N.mkQ) hv
        rw [Submodule.map_sup, el, em, ← Submodule.map_sup] at this
        obtain ⟨w, hw, k⟩ := this
        rw [← k, e]; exact (Quotient.mk_eq_zero _).2 (mem_sup_right hw)) z hz
      obtain ⟨y, rfl⟩ := L.mkQ_surjective.comp_left y
      exact ⟨y, fun g hg i => (Submodule.Quotient.eq L).1 ((e _).symm.trans (congrFun ((hy g hg).trans (cob L.mkQ y g)) i))⟩
  · rintro ⟨N, l, m, w⟩
    have z {v} (h : v ∈ N) : N.mkQ v = 0 := (Quotient.mk_eq_zero _).2 h
    refine ⟨n, inferInstance, inferInstance, N, l, m, ⟨fun g i => N.mkQ (u g i), ?_, fun E _ _ φ => ⟨?_, fun k v hv => ?_⟩⟩, w.rank, w.dvd⟩
    · have := (P ((n → C) ⧸ N)).mapsTo
      have := @this (fun j => N.mkQ ((1 : Matrix n n C) j))
      simp only [Set.mem_setOf_eq, moduleMulVec_map_rows, Matrix.mul_one] at this
      exact this (funext fun i => z (w.rel i))
    · rintro ⟨y, hy⟩
      obtain ⟨f, rfl⟩ := exists_rows (C := C) y
      let _ := Module.compHom E (algebraMap A C)
      have : IsScalarTower A C E := .of_algebraMap_smul fun _ _ => rfl
      have := (P E).injOn
      have := @this (fun j => f (B j)) (by rw [Set.mem_setOf_eq, moduleMulVec_map_rows, d]; exact funext fun _ => f.map_zero)
        (fun j => (φ ∘ₗ N.mkQ) ((1 : Matrix n n C) j))
      simp only [Set.mem_setOf_eq, moduleMulVec_map_rows, Matrix.mul_one] at this
      have q := this (funext fun i => (congrArg φ (z (w.rel i))).trans φ.map_zero) (funext fun g => by
        rw [← Matrix.mul_one (u g * B), ← cob]; exact congrFun hy g)
      have e (v : n → C) : f (v ᵥ* B) = φ (N.mkQ v) := by
        have := congrArg (mvec (of fun _ : Unit => v)) q
        rw [moduleMulVec_map_rows, moduleMulVec_map_rows, Matrix.mul_one] at this; exact congrFun this ()
      refine LinearMap.ext (N.mkQ_surjective.forall.2 fun x => ?_)
      obtain ⟨v, hv, k⟩ := w.inj x
      rw [← e, ← k, e, z hv]; simp
    · obtain ⟨e, h⟩ := w.loc v hv
      refine ⟨_, fun g hg => .trans (funext fun i => ?_) (cob (φ ∘ₗ N.mkQ) e g).symm⟩
      exact (LinearMap.sub_mem_ker_iff (f := φ ∘ₗ N.mkQ)).1
        (sup_le (c := (φ ∘ₗ N.mkQ).ker) (fun _ m => (congrArg φ (z m)).trans φ.map_zero) k (h g hg i))
end

section pi
variable {α n : Type} {C : α → Type} [∀ a, CommRing (C a)]
def piSub (N : ∀ a, Submodule (C a) (n → C a)) : Submodule (∀ a, C a) (n → ∀ a, C a) where
  carrier := {v | ∀ a, (v · a) ∈ N a}
  zero_mem' a := (N a).zero_mem
  add_mem' x y a := (N a).add_mem (x a) (y a)
  smul_mem' c _ x a := (N a).smul_mem (c a) (x a)

theorem piSub_sup (N : ∀ a, Submodule (C a) (n → C a)) {r} (l : Fin r → n → ∀ a, C a) :
    piSub N ⊔ span _ (.range l) = piSub fun a => N a ⊔ span _ (.range (l · · a)) := by
  refine le_antisymm (sup_le (fun _ h a => mem_sup_left (h a)) (span_le.2 (Set.range_subset_iff.2 fun i a => mem_sup_right (subset_span ⟨i, rfl⟩)))) fun v h => ?_
  choose x hx y hy e using fun a => mem_sup.1 (h a)
  choose c hc using fun a => (mem_span_range_iff_exists_fun _).1 (hy a)
  refine mem_sup.2 ⟨fun j a => x a j, hx, _, (mem_span_range_iff_exists_fun _).2 ⟨fun i a => c a i, rfl⟩, funext₂ fun j a => ?_⟩
  simpa [← hc] using congrFun (e a) j

theorem fittLe_pi [Fintype n] [DecidableEq n] {N : ∀ a, Submodule (C a) (n → C a)} {k} (Θ : ∀ a, C a)
    (h : ∀ a, FittLe (N a) k (.span {Θ a})) : FittLe (piSub N) k (.span {Θ}) := fun t M m => by
  rw [piSub_sup] at m
  choose c e using fun a => Ideal.mem_span_singleton.1 (h a _ (M.map (· a)) (m · a))
  exact Ideal.mem_span_singleton.2 ⟨c, funext fun a => ((Pi.evalRingHom C a).map_det M).trans (e a)⟩

theorem divides_pi {p : ℕ} [Fact p.Prime] {K : LimitField p} {A ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [∀ a, Algebra A (C a)] [Fintype ν]
    [DecidableEq ν] {W : MatRep K.toSubgroup ν A} {S r} (hW : W.IsRep A S) (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S)
    {Θ : ∀ a, C a} (h : ∀ a, Divides A (W.base (C a)) S r (Θ a)) : Divides A (W.base (∀ a, C a)) S r Θ := by
  obtain ⟨_, n, D, u, -, P, -⟩ := hW.exists_presents_Z1 hK hS
  obtain ⟨B, d, b⟩ : ∃ B : Matrix (Fin n) ν A, D * B = 0 ∧ ∀ g, u g * B = W g - 1 := by
    have c : cobd (W.tensor (ν → A)) (1 : Matrix ν ν A) ∈ W.Z1 A S (ν → A) := hW.cobd _
    obtain ⟨B, d, b⟩ := (P _).surjOn c
    exact ⟨B, (moduleMulVec_map_rows (LinearMap.id (R := A) (M := ν → A)) D B).symm.trans d, fun g => ((moduleMulVec_map_rows (LinearMap.id (R := A) (M := ν → A)) (u g) B).symm.trans (congrFun b g)).trans
      (congrArg (fun M : Matrix ν ν A => M - 1) ((moduleMulVec_map_rows (LinearMap.id (R := A) (M := ν → A)) (W g) 1).trans (mul_one (W g))))⟩
  have key (R : Type) [CommRing R] [Algebra A R] (Θ : R) := divides_iff (W := W.base R) (S := S) (r := r) (Θ := Θ) (B := B.map (algebraMap A R))
    (P.base_cocycle R) (by simp [← Matrix.map_mul, d]) (by simp [← Matrix.map_mul, b, Matrix.map_sub])
  choose N l m w using fun a => (key _ _).1 (h a)
  refine (key _ _).2 ⟨piSub N, fun i j a => l a i j, fun i j a => m a i j, fun i a => (w a).rel i, fun x => ?_, fun z hz => ?_, ?_, ?_⟩
  · choose v hv e using fun a => (w a).inj (x · a)
    exact ⟨fun j a => v a j, hv, funext₂ fun j a => by simpa [vecMul, dotProduct] using congrFun (e a) j⟩
  · choose e k using fun a => (w a).loc z hz
    refine ⟨.of fun i j a => e a i j, fun g hg i => ?_⟩
    rw [← sup_assoc, piSub_sup, piSub_sup]
    intro a; dsimp only; rw [sup_assoc]; convert k a g hg i using 1; ext; simp [mul_apply]
  · simpa using fittLe_pi (N := N) 0 fun a => by simpa using (w a).rank
  · rw [piSub_sup]; exact fittLe_pi _ fun a => (w a).dvd
end pi

section field
variable {R A P O : Type} [CommRing R] [CommRing A] [CommRing P] [CommRing O] [Algebra R P] [Algebra R O]
theorem exists_form [IsDomain R] [IsNoetherianRing R] {J : Ideal R} (hJ : J ≠ ⊤) (μ : P →ₗ[R] R) {z} (h : μ z ≠ 0) : ∃ μ : P →ₗ[R] R ⧸ J, μ ≠ 0 := by
  have := Ideal.Quotient.nontrivial_iff.2 hJ
  have : Nontrivial (μ.range →ₗ[R] R ⧸ J) := by
    rw [← not_subsingleton_iff_nontrivial, IsSMulRegular.subsingleton_linearMap_iff]
    rintro ⟨r, a, b⟩
    obtain rfl : r = 0 := (mul_eq_zero.1 (congrArg Subtype.val (Module.mem_annihilator.1 a ⟨_, z, rfl⟩))).resolve_right h
    exact IsSMulRegular.not_zero b
  obtain ⟨f, n⟩ := exists_ne (0 : μ.range →ₗ[R] R ⧸ J)
  exact ⟨f ∘ₗ μ.rangeRestrict, fun e => n (LinearMap.ext (μ.surjective_rangeRestrict.forall.2 (LinearMap.congr_fun e)))⟩

theorem exists_prime [IsNoetherianRing A] {E : Type} [AddCommGroup E] [Module R E] (j : A →+* P) (μ : P →ₗ[R] E) (h : μ ≠ 0) :
    ∃ (μ : P →ₗ[R] E) (𝔭 : Ideal A), μ ≠ 0 ∧ 𝔭.IsPrime ∧ ∀ a, a ∈ 𝔭 ↔ ∀ z, μ (j a * z) = 0 := by
  let I (μ : P →ₗ[R] E) : Ideal A :=
    { carrier := {a | ∀ z, μ (j a * z) = 0}
      zero_mem' := by simp
      add_mem' := fun a b z => by simp [add_mul, a z, b z]
      smul_mem' := fun c a h z => by simpa [mul_left_comm, mul_assoc] using h (j c * z) }
  obtain ⟨_, ⟨μ, n, rfl⟩, max⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherianRing A) (I '' {μ | μ ≠ 0}) ⟨_, μ, h, rfl⟩
  refine ⟨μ, I μ, n, ⟨fun e => n (LinearMap.ext fun z => by simpa using (Ideal.eq_top_iff_one _).1 e z), fun {a b} m => or_iff_not_imp_left.2 fun k => ?_⟩, fun _ => .rfl⟩
  rw [eq_of_le_of_not_lt (a := I μ) (b := I (μ ∘ₗ .mulLeft R (j a))) (fun c h z => by simpa [mul_left_comm] using h (j a * z))
    (max _ ⟨μ ∘ₗ .mulLeft R (j a), fun e => k (LinearMap.congr_fun e), rfl⟩)]
  exact fun z => by simpa [mul_assoc] using m z

open TensorProduct in
theorem exists_field [IsNoetherianRing A] [IsNoetherianRing O] [IsDomain O] (j : A →+* P) {u : O} (hu : ¬ IsUnit u) {J : Ideal R}
    (hJ : RingHom.ker (algebraMap R O) = J) (μ : P →ₗ[R] R ⧸ J) (h : μ ≠ 0) :
    ∃ (C : ℕ → Type) (_ : ∀ m, CommRing (C m)) (o : O →+* ∀ m, C m) (c : P →+* ∀ m, C m) (k : Type) (_ : Field k) (q : (∀ m, C m) →+* k),
      (∀ r, o (algebraMap R O r) = c (algebraMap R P r)) ∧ (∀ m, o u m ^ m = 0) ∧ (∀ x, (∀ᶠ m in .atTop, x m = 0) → q x = 0) ∧
      (∀ x, q (o x) = 0 → x = 0) ∧ ∃ μ : P →ₗ[R] R ⧸ J, μ 1 ≠ 0 ∧ ∀ a, q (c (j a)) = 0 → μ (j a) = 0 := by
  obtain ⟨ι, inj⟩ : ∃ ι : R ⧸ J →ₗ[R] O, Injective ι := hJ ▸ ⟨(Ideal.kerLiftAlg (Algebra.ofId R O)).toLinearMap, Ideal.kerLiftAlg_injective (Algebra.ofId R O)⟩
  obtain ⟨μ, 𝔭, n, _, mem⟩ := exists_prime j μ h
  let C (m : ℕ) := O ⊗[R] P ⧸ Ideal.span {algebraMap O (O ⊗[R] P) u ^ m}
  let d : O ⊗[R] P →+* ∀ m, C m := RingHom.pi fun _ => Ideal.Quotient.mk _
  let o := d.comp (algebraMap O _)
  let c := d.comp Algebra.TensorProduct.includeRight.toRingHom
  let Z : Ideal (∀ m, C m) :=
    { carrier := {x | ∀ᶠ m in .atTop, x m = 0}
      zero_mem' := .of_forall fun _ => rfl
      add_mem' := fun a b => (a.and b).mono fun m h => by rw [Pi.add_apply, h.1, h.2, add_zero]
      smul_mem' := fun c _ a => a.mono fun m h => mul_eq_zero_of_right (c m) h }
  obtain ⟨𝔮, _, le, dis⟩ := Z.exists_le_prime_disjoint ((nonZeroDivisors O).map o ⊔ 𝔭.primeCompl.map (c.comp j)) (Set.disjoint_right.2 fun _ m k => by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 m
    refine ha ((mem a).2 fun z => (map_eq_zero_iff ι inj).1 ((mul_eq_zero.1 ?_).resolve_left (nonZeroDivisors.ne_zero hx)))
    refine (Ideal.iInf_pow_eq_bot_of_isDomain _ (Ideal.span_singleton_ne_top hu)).le (Ideal.mem_iInf.2 fun i => ?_)
    obtain ⟨m, e, l⟩ := (Filter.Eventually.and k (Filter.eventually_ge_atTop i)).exists
    obtain ⟨t, e⟩ : algebraMap O (O ⊗[R] P) u ^ m ∣ algebraMap O _ x * 1 ⊗ₜ j a := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 e)
    rw [← map_pow, ← Algebra.smul_def, ← Algebra.smul_def] at e
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow u l).trans ⟨_, by simpa using congrArg ((ι ∘ₗ μ ∘ₗ .mulRight R z).liftBaseChange O) e⟩)
  have ker (x) := 𝔮.algebraMap_residueField_eq_zero (x := x)
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 n
  exact ⟨C, inferInstance, o, c, 𝔮.ResidueField, inferInstance, algebraMap _ _, fun r => congrArg d (by simp),
    fun m => (map_pow (Ideal.Quotient.mk _) _ m).symm.trans (Ideal.Quotient.mk_singleton_self _), fun x h => (ker x).2 (le h),
    fun x e => of_not_not fun n => Set.disjoint_left.1 dis ((ker _).1 e) (Submonoid.mem_sup_left ⟨x, mem_nonZeroDivisors_of_ne_zero n, rfl⟩),
    μ ∘ₗ .mulRight R z, by simpa using hz,
    fun a e => (mem a).1 (of_not_not fun n => Set.disjoint_left.1 dis ((ker _).1 e) (Submonoid.mem_sup_right ⟨a, n, rfl⟩)) z⟩
end field

open MvPowerSeries in
theorem exists_trunc (σ : Type) {C : ℕ → Type} [∀ m, CommRing (C m)] {k : Type} [CommRing k] (q : (∀ m, C m) →+* k)
    (h : ∀ x, (∀ᶠ m in .atTop, x m = 0) → q x = 0) :
    ∃ (T : ℕ → Type) (_ : ∀ m, CommRing (T m)) (t : ∀ m, MvPowerSeries σ (∀ m, C m) →+* T m) (ψ : (∀ m, T m) →+* MvPowerSeries σ k),
      (∀ f, ψ (t · f) = f.map q) ∧ (∀ m x, x m = 0 → t m (.C x) = 0) ∧
      ∀ m, ∃ I : Ideal (T m), I ^ m = ⊥ ∧ ∀ f, f.constantCoeff = 0 → t m f ∈ I := by
  let I (m) := RingHom.ker (constantCoeff (σ := σ) (R := C m))
  let t (m) := (Ideal.Quotient.mk (I m ^ m)).comp (MvPowerSeries.map (Pi.evalRingHom C m))
  have s : Surjective (RingHom.pi t) := fun y => by
    choose f e using fun m => Ideal.Quotient.mk_surjective (y m)
    exact ⟨fun d m => f m d, funext e⟩
  have ord (m) (n : ℕ) : ∀ f ∈ I m ^ n, n ≤ f.order := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      exact fun f h => Submodule.mul_induction_on h (fun a x b y => (add_le_add (ih a x) (one_le_order_iff_constCoeff_eq_zero.2 y)).trans le_order_mul)
        fun a b x y => (le_min x y).trans min_order_le_add
  have l : RingHom.ker (RingHom.pi t) ≤ RingHom.ker (MvPowerSeries.map q) := fun f e => MvPowerSeries.ext fun d =>
    h _ ((Filter.eventually_gt_atTop d.degree).mono fun m l => coeff_of_lt_order (f := f.map (Pi.evalRingHom C m))
      ((Nat.cast_lt.2 l).trans_le (ord m m _ (Ideal.Quotient.eq_zero_iff_mem.1 (congrFun e m)))))
  exact ⟨_, inferInstance, t, (RingHom.pi t).liftOfSurjective s ⟨_, l⟩, (RingHom.pi t).liftOfSurjective_comp_apply s ⟨_, l⟩, fun m x e => by simp [t, e],
    fun m => ⟨(I m).map (Ideal.Quotient.mk _), by rw [← Ideal.map_pow, Ideal.map_quotient_self], fun f e => Ideal.mem_map_of_mem _ (congrFun e m)⟩⟩

end ArtinSoluble.L.Rep.DivisibilityProducts
