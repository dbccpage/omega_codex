import Mathlib
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFiniteFlat
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.Correspondences
section
open Polynomial
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ]
abbrev Tr (κ : Type) [Field κ] (M : ℕ) : Type := AdjoinRoot (X ^ M : κ[X])
def rt (κ : Type) [Field κ] (M : ℕ) : Tr κ M := AdjoinRoot.root _
theorem truncated_root_pow_eq_zero (M : ℕ) : rt κ M ^ M = 0 := by
  have := AdjoinRoot.mk_self (f := (X ^ M : κ[X]))
  rwa [map_pow, AdjoinRoot.mk_X] at this
instance (M : ℕ) : Module.Finite κ (Tr κ M) := (monic_X_pow M).finite_adjoinRoot
theorem finrank_Tr (M : ℕ) : Module.finrank κ (Tr κ M) = M := by
  have := (AdjoinRoot.powerBasis' (monic_X_pow (R := κ) M)).finrank
  simpa using this
section
variable {T : Type} [CommRing T] [Algebra κ T]
def ev (M : ℕ) (t : T) (h : t ^ M = 0) : Tr κ M →ₐ[κ] T :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId κ T) t (by simpa using h)
@[simp] theorem lift_truncated_root (M : ℕ) (t : T) (h : t ^ M = 0) : ev M t h (rt κ M) = t := by simp [ev, rt]
theorem tr_ext {M : ℕ} {h h' : Tr κ M →ₐ[κ] T} (e : h (rt κ M) = h' (rt κ M)) : h = h' := AdjoinRoot.algHom_ext e
theorem tr_surj {M : ℕ} (u : Tr κ M) : ∃ P : κ[X], aeval (rt κ M) P = u := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective u
  exact ⟨P, AdjoinRoot.aeval_eq P⟩
theorem tr_zero {M : ℕ} (P : κ[X]) : aeval (rt κ M) P = 0 ↔ X ^ M ∣ P := by
  rw [rt, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
theorem algHom_truncated_root_pow_eq_zero {M : ℕ} (h : Tr κ M →ₐ[κ] T) : h (rt κ M) ^ M = 0 := by rw [← map_pow, truncated_root_pow_eq_zero, map_zero]
end
theorem tr_ker {M : ℕ} (ε : Tr κ M →ₐ[κ] κ) (u : Tr κ M) (hu : ε u = 0) : rt κ M ∣ u := by
  obtain ⟨P, rfl⟩ := tr_surj u
  have h0 : ε (rt κ M) = 0 := IsNilpotent.eq_zero ⟨M, algHom_truncated_root_pow_eq_zero ε⟩
  rw [← aeval_algHom_apply, h0, ← coeff_zero_eq_aeval_zero', ] at hu
  obtain ⟨Q, rfl⟩ := X_dvd_iff.2 (show P.coeff 0 = 0 by simpa using hu)
  simp
theorem tr_chain {M : ℕ} (I J : Ideal (Tr κ M)) : I ≤ J ∨ J ≤ I := by
  have key : ∀ I : Ideal (Tr κ M), ∃ i, ∀ P : κ[X], aeval (rt κ M) P ∈ I ↔ X ^ i ∣ P := by
    intro I
    obtain ⟨G, hG⟩ := (IsPrincipalIdealRing.principal (I.comap (aeval (rt κ M) : κ[X] →ₐ[κ] _))).principal
    have h : ∀ P : κ[X], aeval (rt κ M) P ∈ I ↔ G ∣ P := fun P => by
      rw [← Ideal.mem_span_singleton, ← Ideal.mem_comap, hG]
    have : G ∣ X ^ M := (h _).1 (by simp [truncated_root_pow_eq_zero])
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow prime_X M).1 this
    exact ⟨i, fun P => by rw [h, hi.dvd_iff_dvd_left]⟩
  obtain ⟨i, hi⟩ := key I
  obtain ⟨j, hj⟩ := key J
  rcases le_total i j with h | h
  · right; intro u hu; obtain ⟨P, rfl⟩ := tr_surj u
    exact (hi _).2 ((pow_dvd_pow _ h).trans ((hj _).1 hu))
  · left; intro u hu; obtain ⟨P, rfl⟩ := tr_surj u
    exact (hj _).2 ((pow_dvd_pow _ h).trans ((hi _).1 hu))

variable {A B : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B]
theorem surj_of_epi [Module.Finite κ B] (u : A →ₐ[κ] B)
    (H : ∀ (T : Type) [CommRing T] [Algebra κ T] (h h' : B →ₐ[κ] T), h.comp u = h'.comp u → h = h') :
    Function.Surjective u := by
  let := u.toRingHom.toAlgebra
  have : IsScalarTower κ A B := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite κ A B
  have : Algebra.IsEpi A B := by
    rw [Algebra.isEpi_iff_forall_one_tmul_eq]
    intro b
    have := H (B ⊗[A] B) ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).restrictScalars κ)
      ((Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := B)).restrictScalars κ) (by
        ext a
        exact ((Algebra.TensorProduct.includeRight (R := A) (A := B) (B := B)).commutes a).trans
          ((Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := B) (B := B)).commutes a).symm)
    exact DFunLike.congr_fun this b
  exact Algebra.isEpi_iff_surjective_algebraMap_of_finite.1 this

theorem detect [IsAlgClosed κ] [Module.Finite κ A] (t : A)
    (H : ∀ (T : Type) [CommRing T] [Algebra κ T] [Module.Finite κ T] (h : A →ₐ[κ] T) (ε : T →ₐ[κ] κ),
      (∀ u, ε u = 0 → IsNilpotent u) → h t = 0) : t = 0 := by
  by_contra ht
  have : IsNoetherianRing A := isNoetherian_of_tower κ inferInstance
  have : (Submodule.span A {t}).annihilator ≠ ⊤ := by
    intro h
    have : (1 : A) ∈ (Submodule.span A {t}).annihilator := h ▸ trivial
    rw [Submodule.mem_annihilator_span_singleton] at this
    exact ht (by simpa using this)
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ this
  let := Ideal.Quotient.field m
  let ε₀ : A ⧸ m →ₐ[κ] κ := IsAlgClosed.lift
  have hmem : t ∈ (⨅ i : ℕ, m ^ i • ⊤ : Submodule A A) := by
    refine Submodule.mem_iInf _ |>.2 fun n => ?_
    have hn : m ^ (n + 1) ≤ m := Ideal.pow_le_self n.succ_ne_zero
    have := H (A ⧸ m ^ (n + 1)) (Ideal.Quotient.mkₐ κ _) (ε₀.comp (Ideal.Quotient.factorₐ κ hn)) (by
      intro u hu
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
      have h1 : Ideal.Quotient.mk m u = 0 := ε₀.toRingHom.injective (by simpa using hu)
      exact ⟨n + 1, by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 h1) _⟩)
    rw [smul_eq_mul, Ideal.mul_top]
    exact Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq_zero_iff_mem.1 this)
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff m t).1 hmem
  have h1 : (1 - r : A) ∈ m := hle (by
    rw [Submodule.mem_annihilator_span_singleton, sub_smul, hr, one_smul, sub_self])
  exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem h1 r.2))

theorem tangent (ε : A →ₐ[κ] κ) (l₀ : A →ₗ[κ] κ)
    (H : ∀ h : A →ₐ[κ] DualNumber κ, (∀ u, (h u).fst = ε u) → ∃ a : κ, ∀ u, (h u).snd = a * l₀ u) :
    ∃ ξ, ε ξ = 0 ∧ ∀ u, ∃ a b : κ, u - (algebraMap κ A a + b • ξ) ∈ RingHom.ker ε ^ 2 := by
  set m := RingHom.ker ε with hm
  have hξ : ∃ ξ, ε ξ = 0 ∧ ∀ u, ε u = 0 → l₀ (u - l₀ u • ξ) = 0 := by
    by_cases h : ∃ ξ, ε ξ = 0 ∧ l₀ ξ ≠ 0
    · obtain ⟨ξ, h1, h2⟩ := h
      refine ⟨(l₀ ξ)⁻¹ • ξ, by simp [h1], fun u _ => ?_⟩
      simp [h2]
    · push Not at h
      exact ⟨0, by simp, fun u hu => by simp [h u hu]⟩
  obtain ⟨ξ, h1, h2⟩ := hξ
  have key : ∀ u, ε u = 0 → l₀ u = 0 → u ∈ m ^ 2 := by
    intro u hu hl
    by_contra hn
    obtain ⟨f, hf1, hf2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (p := (m ^ 2).restrictScalars κ) (x := u) (by simpa using hn) inferInstance
    have hf : ∀ x ∈ m ^ 2, f x = 0 := fun x hx => by
      have : f x ∈ Submodule.map f ((m ^ 2).restrictScalars κ) := ⟨x, hx, rfl⟩
      rwa [hf2] at this
    let f' : A →ₗ[κ] κ := f - f 1 • ε.toLinearMap
    have hmul : ∀ x y, f' (x * y) = ε x * f' y + ε y * f' x := by
      intro x y
      have := hf ((x - algebraMap κ A (ε x)) * (y - algebraMap κ A (ε y))) (by
        rw [pow_two]; exact Ideal.mul_mem_mul (by simp [hm, RingHom.mem_ker]) (by simp [hm, RingHom.mem_ker]))
      have e : (x - algebraMap κ A (ε x)) * (y - algebraMap κ A (ε y)) =
        x * y - ε x • y - ε y • x + (ε x * ε y) • (1 : A) := by
        simp only [Algebra.smul_def, map_mul]; ring
      rw [e] at this
      simp only [map_add, map_sub, map_smul, smul_eq_mul] at this
      simp only [f', LinearMap.sub_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_mul, smul_eq_mul]
      linear_combination this
    let h : A →ₐ[κ] DualNumber κ := AlgHom.ofLinearMap (ε.toLinearMap.prod f')
      (TrivSqZeroExt.ext (map_one ε) (show f' 1 = 0 by simp [f'])) (fun x y => by
        ext
        · exact map_mul ε x y
        · exact (hmul x y).trans (by simp [TrivSqZeroExt.snd_mul, mul_comm]; rfl))
    obtain ⟨a, ha⟩ := H h (fun _ => rfl)
    have := ha u
    change f' u = _ at this
    simp [f', hu, hl] at this
    exact hf1 this
  refine ⟨ξ, h1, fun u => ⟨ε u, l₀ (u - algebraMap κ A (ε u)), ?_⟩⟩
  rw [← sub_sub]
  exact key _ (by simp [h1]) (h2 _ (by simp))

theorem curve [Module.Finite κ A] (ε : A →ₐ[κ] κ) (l₀ : A →ₗ[κ] κ)
    (H : ∀ h : A →ₐ[κ] DualNumber κ, (∀ u, (h u).fst = ε u) → ∃ a : κ, ∀ u, (h u).snd = a * l₀ u) :
    ∃ (M : ℕ) (π : A →ₐ[κ] Tr κ M), Function.Surjective π ∧ (∀ u, ε u = 0 → IsNilpotent (π u)) ∧
      ∀ (T : Type) [CommRing T] [Algebra κ T] (h : A →ₐ[κ] T), (∀ u, ε u = 0 → IsNilpotent (h u)) →
        ∃ h' : Tr κ M →ₐ[κ] T, h'.comp π = h := by
  obtain ⟨ξ, h1, h2⟩ := tangent ε l₀ H
  set m := RingHom.ker ε with hm
  have : IsArtinianRing A := isArtinian_of_tower κ inferInstance
  have hξ : ξ ∈ m := h1
  have hm2 : m ≤ Ideal.span {ξ} ⊔ m ^ 2 := fun u hu => by
    obtain ⟨a, b, h⟩ := h2 u
    have ha : a = 0 := by
      have : ε (u - (algebraMap κ A a + b • ξ)) = 0 := Ideal.pow_le_self (I := m) two_ne_zero h
      simpa [h1, show ε u = 0 from hu] using this
    have : u = algebraMap κ A b * ξ + (u - (algebraMap κ A a + b • ξ)) := by simp [ha, Algebra.smul_def]
    rw [this]
    exact Submodule.add_mem_sup (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩) h
  have hpow : ∀ i, m ^ i ≤ Ideal.span {ξ ^ i} ⊔ m ^ (i + 1) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc m ^ (i + 1) = m ^ i * m := pow_succ _ _
        _ ≤ (Ideal.span {ξ ^ i} ⊔ m ^ (i + 1)) * m := Ideal.mul_mono_left ih
        _ = Ideal.span {ξ ^ i} * m ⊔ m ^ (i + 1 + 1) := by rw [Ideal.sup_mul, ← pow_succ]
        _ ≤ _ := by
          refine sup_le ((Ideal.mul_mono_right hm2).trans ?_) le_sup_right
          rw [Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, ← pow_succ]
          refine sup_le_sup_left ?_ _
          rw [show i + 1 + 1 = i + 2 from rfl, pow_add]
          exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_pow hξ i))
  have hall : ∀ (i : ℕ) (u : A), ∃ P : κ[X], u - aeval ξ P ∈ m ^ i := by
    intro i u
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨P, hP⟩ := ih
      obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hpow i hP)
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      refine ⟨P + C (ε c) * X ^ i, ?_⟩
      have : u - aeval ξ (P + C (ε c) * X ^ i) = ξ ^ i * (c - algebraMap κ A (ε c)) + z := by
        simp only [map_add, map_mul, aeval_C, map_pow, aeval_X]; linear_combination -e
      rw [this]
      refine add_mem ?_ hz
      rw [pow_succ]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hξ i) (by simp [hm, RingHom.mem_ker])
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes (R := A) (M := A)
    ⟨fun i => OrderDual.toDual (m ^ i), fun i j h => Ideal.pow_le_pow_right h⟩
  have hn' : m ^ n = m ^ (n + 1) := hn (n + 1) n.le_succ
  let φ : κ[X] →ₐ[κ] A ⧸ m ^ n := (Ideal.Quotient.mkₐ κ (m ^ n)).comp (aeval ξ)
  have hφ : Function.Surjective φ := fun u => by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨P, hP⟩ := hall n u
    exact ⟨P, (Ideal.Quotient.eq.2 hP).symm⟩
  obtain ⟨G, hG⟩ := (IsPrincipalIdealRing.principal (RingHom.ker φ)).principal
  have : G ∣ X ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hG, RingHom.mem_ker]
    simp only [φ, AlgHom.comp_apply, map_pow, aeval_X]
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hξ n)
  obtain ⟨M, -, hM⟩ := (dvd_prime_pow prime_X n).1 this
  have hk : Ideal.span {(X ^ M : κ[X])} = RingHom.ker φ := by
    rw [hG]; exact (Ideal.span_singleton_eq_span_singleton.2 hM).symm
  let E : Tr κ M ≃ₐ[κ] A ⧸ m ^ n := (Ideal.quotientEquivAlgOfEq κ hk).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)
  refine ⟨M, E.symm.toAlgHom.comp (Ideal.Quotient.mkₐ κ _), E.symm.surjective.comp Ideal.Quotient.mk_surjective,
    fun u hu => ?_, fun T _ _ h hh => ?_⟩
  · refine IsNilpotent.map ⟨n, ?_⟩ E.symm
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (I := m) hu n)
  · obtain ⟨r, hr1, hr2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (m ^ n)
      (IsNoetherian.noetherian _) (by rw [smul_eq_mul, ← pow_succ', ← hn'])
    have hu : IsUnit (h r) := by
      have := (hh _ hr1).isUnit_add_one
      simpa using this
    have hk : ∀ a ∈ m ^ n, h a = 0 := fun a ha => by
      have := congrArg h (hr2 a ha)
      rw [smul_eq_mul, map_mul, map_zero] at this
      exact hu.mul_right_eq_zero.1 this
    exact ⟨(Ideal.Quotient.liftₐ _ h hk).comp E.toAlgHom, by ext u; simp; rfl⟩
end UnitaryShimuraModels.FiniteAlgebraDimension
end
end
section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.FiniteAlgebraDimension
open AbS
variable {κ : Type} [Field κ] {g g' : ℕ} {X : AbS κ g} {Y : AbS κ g'}
abbrev Fn (X : AbS κ g) : Type 1 := ∀ (T : Type) [CommRing T] [Algebra κ T], X.P T → Prop
def Rep (X : AbS κ g) (S : Fn X) (A : Type) [CommRing A] [Algebra κ A] (x₀ : X.P A) : Prop :=
  ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
    (S T x ↔ ∃ h : A →ₐ[κ] T, P.map X h x₀ = x) ∧ ∀ h h' : A →ₐ[κ] T, P.map X h x₀ = P.map X h' x₀ → h = h'
structure Sub (S : Fn X) : Prop where
  zero : ∀ (T : Type) [CommRing T] [Algebra κ T], S T 0
  add : ∀ (T : Type) [CommRing T] [Algebra κ T] (x y : X.P T), S T x → S T y → S T (x + y)
  neg : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), S T x → S T (-x)
variable {A B T T' T'' : Type} [CommRing A] [Algebra κ A] [CommRing B] [Algebra κ B] [CommRing T] [Algebra κ T]
  [CommRing T'] [Algebra κ T'] [CommRing T''] [Algebra κ T''] {S S' : Fn X} {x₀ : X.P A} {y₀ : X.P B}
theorem map_map (h : T →ₐ[κ] T') (h' : T' →ₐ[κ] T'') (x : X.P T) :
    P.map X h' (P.map X h x) = P.map X (h'.comp h) x := by
  refine Subtype.ext ?_
  change spm h'.toRingHom ≫ spm h.toRingHom ≫ x.1 = spm (h'.comp h).toRingHom ≫ x.1
  rw [← Category.assoc, ← Spec.map_comp]; rfl
theorem map_id (x : X.P T) : P.map X (AlgHom.id κ T) x = x := by
  refine Subtype.ext ?_
  change spm (RingHom.id T) ≫ x.1 = x.1
  rw [specMap_id₁₀, Category.id_comp]
theorem app_map (φ : Hom X Y) (h : T →ₐ[κ] T') (x : X.P T) :
    Hom.app φ _ (P.map X h x) = P.map Y h (Hom.app φ _ x) := Hom.app_res _ _ _ _
theorem zero_of_le (I : Ideal T) (h : T →ₐ[κ] T') (hI : ∀ t ∈ I, h t = 0) {x : X.P T}
    (hx : P.map X (Ideal.Quotient.mkₐ κ I) x = 0) : P.map X h x = 0 := by
  have : h = (Ideal.Quotient.liftₐ I h hI).comp (Ideal.Quotient.mkₐ κ I) := by ext; rfl
  rw [this, ← map_map, hx, map_zero]
def Inf (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) : Prop :=
  P.map X (Ideal.Quotient.mkₐ κ (nilradical T)) x = 0
theorem Inf.sub : Sub (X := X) Inf where
  zero T _ _ := map_zero _
  add T _ _ x y hx hy := by rw [Inf, map_add, hx, hy, add_zero]
  neg T _ _ x hx := by rw [Inf, map_neg, hx, neg_zero]
theorem Inf.map {x : X.P T} (hx : Inf T x) (h : T →ₐ[κ] T') : Inf T' (P.map X h x) := by
  rw [Inf, map_map]
  exact zero_of_le _ _ (fun t ht => Ideal.Quotient.eq_zero_iff_mem.2 (IsNilpotent.map ht h)) hx
theorem Inf.app {x : X.P T} (hx : Inf T x) (φ : Hom X Y) : Inf T (Hom.app φ _ x) := by
  rw [Inf, ← app_map, hx, map_zero]
theorem Inf.eq_zero [IsReduced T] {x : X.P T} (hx : Inf T x) : x = 0 := by
  rw [← map_id x]; exact zero_of_le _ _ (fun t ht => IsNilpotent.eq_zero ht) hx
theorem Sub.and {Q : Fn X} (h : Sub S) (h' : Sub Q) : Sub (X := X) fun T _ _ x => S T x ∧ Q T x where
  zero T _ _ := ⟨h.zero T, h'.zero T⟩
  add T _ _ x y hx hy := ⟨h.add T x y hx.1 hy.1, h'.add T x y hx.2 hy.2⟩
  neg T _ _ x hx := ⟨h.neg T x hx.1, h'.neg T x hx.2⟩
theorem Sub.ker (φ : Hom X Y) : Sub (X := X) fun T _ _ x => Hom.app φ _ x = 0 where
  zero T _ _ := map_zero _
  add T _ _ x y hx hy := by rw [map_add, hx, hy, add_zero]
  neg T _ _ x hx := by rw [map_neg, hx, neg_zero]
theorem Sub.sum (h : Sub S) {ι : Type} (s : Finset ι) (x : ι → X.P T) (hx : ∀ i, S T (x i)) : S T (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (h.add T) (h.zero T) fun i _ => hx i
namespace Rep
theorem mem (r : Rep X S A x₀) (h : A →ₐ[κ] T) : S T (P.map X h x₀) := (r T _).1.2 ⟨h, rfl⟩
theorem self (r : Rep X S A x₀) : S A x₀ := map_id x₀ ▸ r.mem (AlgHom.id κ A)
theorem ex (r : Rep X S A x₀) {x : X.P T} (hx : S T x) : ∃ h : A →ₐ[κ] T, P.map X h x₀ = x := (r T x).1.1 hx
theorem inj (r : Rep X S A x₀) {h h' : A →ₐ[κ] T} (e : P.map X h x₀ = P.map X h' x₀) : h = h' := (r T 0).2 h h' e
theorem nat (r : Rep X S A x₀) {x : X.P T} (hx : S T x) (h : T →ₐ[κ] T') : S T' (P.map X h x) := by
  obtain ⟨u, rfl⟩ := r.ex hx; rw [map_map]; exact r.mem _
theorem ord [Module.Finite κ A] (r : Rep X S A x₀) : Ord X S (Module.finrank κ A) :=
  ⟨A, _, _, x₀, inferInstance, inferInstance, rfl, r⟩
theorem congr (r : Rep X S A x₀) (h : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), S T x ↔ S' T x) :
    Rep X S' A x₀ := fun T _ _ x => ⟨(h T x).symm.trans (r T x).1, (r T x).2⟩
theorem surj [Module.Finite κ B] (r' : Rep X S' B y₀) {u : A →ₐ[κ] B} (c : X.P κ)
    (hu : P.map X u x₀ = P.map X (Algebra.ofId κ B) c + y₀) : Function.Surjective u :=
  surj_of_epi u fun T _ _ h h' e => r'.inj (by
    have := congrArg (fun v => P.map X v x₀) e
    simp only [← map_map, hu, map_add] at this
    rwa [map_map, map_map, Subsingleton.elim (h.comp _) (h'.comp (Algebra.ofId κ B)), add_right_inj] at this)
theorem rank_le [Module.Finite κ A] [Module.Finite κ B] (r : Rep X S A x₀) (r' : Rep X S' B y₀) (h : S B y₀) :
    Module.finrank κ B ≤ Module.finrank κ A := by
  obtain ⟨u, hu⟩ := r.ex h
  exact LinearMap.finrank_le_finrank_of_surjective (f := u.toLinearMap) (r'.surj 0 (by simpa using hu))
theorem le_of_rank [Module.Finite κ A] [Module.Finite κ B] (r : Rep X S A x₀) (r' : Rep X S' B y₀) (h : S B y₀)
    (e : Module.finrank κ A = Module.finrank κ B) {x : X.P T} (hx : S T x) : S' T x := by
  obtain ⟨u, hu⟩ := r.ex h
  have hs : Function.Surjective u.toLinearMap := r'.surj 0 (by simpa using hu)
  let E := AlgEquiv.ofBijective u ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).2 hs, hs⟩
  obtain ⟨v, rfl⟩ := r.ex hx
  have : v = (v.comp E.symm.toAlgHom).comp u := by
    ext a; exact congrArg v (E.symm_apply_apply a).symm
  rw [this, ← map_map, hu]; exact r'.mem _
theorem closed (r : Rep X S A x₀) (h0 : S T 0) {y : X.P T} (hy : S T y) : ∃ J : Ideal T,
    ∀ (T' : Type) [CommRing T'] [Algebra κ T'] (h : T →ₐ[κ] T'), P.map X h y = 0 ↔ ∀ t ∈ J, h t = 0 := by
  obtain ⟨u, rfl⟩ := r.ex hy
  obtain ⟨v, hv⟩ := r.ex h0
  refine ⟨Ideal.span (Set.range fun a => u a - v a), fun T' _ _ h => ?_⟩
  have : P.map X h (P.map X v x₀) = 0 := by rw [hv, map_zero]
  rw [← this, map_map, map_map]
  constructor
  · intro e t ht
    have e := r.inj e
    refine (Ideal.span_le (I := RingHom.ker h)).2 ?_ ht
    rintro _ ⟨a, rfl⟩
    exact (map_sub h _ _).trans (sub_eq_zero.2 (DFunLike.congr_fun e a))
  · intro H
    congr 2
    ext a
    exact sub_eq_zero.1 ((map_sub h _ _).symm.trans (H _ (Ideal.subset_span ⟨a, rfl⟩)))
theorem quot (r : Rep X S A x₀) (π : A →ₐ[κ] B) (hπ : Function.Surjective π) (Q : Fn X)
    (H : ∀ (T : Type) [CommRing T] [Algebra κ T] (h : A →ₐ[κ] T),
      Q T (P.map X h x₀) ↔ ∃ h' : B →ₐ[κ] T, h'.comp π = h) :
    Rep X (fun T _ _ x => S T x ∧ Q T x) B (P.map X π x₀) := by
  intro T _ _ x
  refine ⟨⟨fun ⟨h1, h2⟩ => ?_, ?_⟩, fun h h' e => ?_⟩
  · obtain ⟨u, rfl⟩ := r.ex h1
    obtain ⟨v, rfl⟩ := (H T u).1 h2
    exact ⟨v, map_map _ _ _⟩
  · rintro ⟨v, rfl⟩
    rw [map_map]
    exact ⟨r.mem _, (H T _).2 ⟨v, rfl⟩⟩
  · rw [map_map, map_map] at e
    ext b
    obtain ⟨a, rfl⟩ := hπ b
    exact DFunLike.congr_fun (r.inj e) a
theorem sub (r : Rep X S A x₀) (J : Ideal A) (Q : Fn X)
    (H : ∀ (T : Type) [CommRing T] [Algebra κ T] (h : A →ₐ[κ] T), Q T (P.map X h x₀) ↔ ∀ t ∈ J, h t = 0) :
    Rep X (fun T _ _ x => S T x ∧ Q T x) (A ⧸ J) (P.map X (Ideal.Quotient.mkₐ κ J) x₀) :=
  r.quot _ Ideal.Quotient.mk_surjective Q fun T _ _ h => (H T h).trans
    ⟨fun hh => ⟨Ideal.Quotient.liftₐ J h hh, by ext; rfl⟩, fun ⟨v, e⟩ t ht => by
      rw [← e, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]⟩
theorem inf_iff (r : Rep X S A x₀) {ε : A →ₐ[κ] κ} (hε : P.map X ε x₀ = 0) (h : A →ₐ[κ] T) :
    Inf T (P.map X h x₀) ↔ ∀ u, ε u = 0 → IsNilpotent (h u) := by
  have : P.map X ((Algebra.ofId κ (T ⧸ nilradical T)).comp ε) x₀ = 0 := by rw [← map_map, hε, map_zero]
  rw [Inf, map_map, ← this]
  constructor
  · intro e u hu
    have := DFunLike.congr_fun (r.inj e) u
    simp only [AlgHom.comp_apply, hu, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · intro H
    congr 2
    ext u
    have := Ideal.Quotient.eq_zero_iff_mem.2 (show _ ∈ nilradical T from H (u - algebraMap κ A (ε u)) (by simp))
    rw [map_sub, map_sub, sub_eq_zero, AlgHom.commutes] at this
    exact this
theorem lg [IsAlgClosed κ] [Module.Finite κ A] (r : Rep X S A x₀) (hS : Sub S) (t : A)
    (H : ∀ (T : Type) [CommRing T] [Algebra κ T] [Module.Finite κ T] (h : A →ₐ[κ] T) (c : X.P κ) (x : X.P T),
      S κ c → S T x → Inf T x → P.map X h x₀ = P.map X (Algebra.ofId κ T) c + x → h t = 0) : t = 0 := by
  refine detect (κ := κ) t fun T _ _ _ h ε hε => H T h (P.map X (ε.comp h) x₀)
    (P.map X h x₀ + -P.map X (Algebra.ofId κ T) (P.map X (ε.comp h) x₀)) (r.mem _)
    (hS.add _ _ _ (r.mem _) (hS.neg _ _ (r.nat (r.mem _) _))) ?_ (by abel)
  rw [Inf, map_add, map_neg, map_map, map_map, map_map, add_neg_eq_zero]
  congr 2
  ext u
  have := Ideal.Quotient.eq_zero_iff_mem.2 (show _ ∈ nilradical T from hε (h u - algebraMap κ T (ε (h u))) (by simp))
  rw [map_sub, sub_eq_zero] at this
  exact this
theorem finite_pts [Module.Finite κ A] (r : Rep X S A x₀) : Finite {x : X.P κ // S κ x} :=
  Finite.of_surjective (fun h : A →ₐ[κ] κ => (⟨_, r.mem h⟩ : {x : X.P κ // S κ x})) fun x => by
    obtain ⟨h, e⟩ := r.ex x.2; exact ⟨h, Subtype.ext e⟩
theorem rank_eq_mul [IsAlgClosed κ] [Module.Finite κ A] [Module.Finite κ B] (r : Rep X S A x₀) (hS : Sub S)
    (r' : Rep X (fun T _ _ x => S T x ∧ Inf T x) B y₀) :
    Module.finrank κ A = Nat.card {x : X.P κ // S κ x} * Module.finrank κ B := by
  have := r.finite_pts
  have := Fintype.ofFinite {x : X.P κ // S κ x}
  choose u hu using fun c : {x : X.P κ // S κ x} =>
    r.ex (hS.add B _ _ (r.nat c.2 (Algebra.ofId κ B)) r'.self.1)
  have hs : ∀ c, Function.Surjective (u c) := fun c => r'.surj _ (hu c)
  let Φ : A →ₗ[κ] ({x : X.P κ // S κ x} → B) := LinearMap.pi fun c => (u c).toLinearMap
  have hΦ : Function.Bijective Φ := by
    constructor
    · refine (injective_iff_map_eq_zero Φ).2 fun t ht => r.lg hS t fun T _ _ _ h c x hc hx hi e => ?_
      obtain ⟨v, rfl⟩ := r'.ex (x := x) ⟨hx, hi⟩
      have : h = v.comp (u ⟨c, hc⟩) := r.inj (by
        rw [e, ← map_map, hu, map_add, map_map, Subsingleton.elim (v.comp _) (Algebra.ofId κ T)])
      rw [this, AlgHom.comp_apply, show u ⟨c, hc⟩ t = 0 from congrFun ht _, map_zero]
    · intro b
      choose a ha using fun c => hs c (b c)
      obtain ⟨t, ht⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun c => RingHom.ker (u c)) (fun c c' hne => by
        by_contra hn
        rw [Function.onFun, Ideal.isCoprime_iff_sup_eq] at hn
        obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
        let := Ideal.Quotient.field m
        let ε₀ : A ⧸ m →ₐ[κ] κ := IsAlgClosed.lift
        have key : ∀ c, RingHom.ker (u c) ≤ m → P.map X (ε₀.comp (Ideal.Quotient.mkₐ κ m)) x₀ = c.1 := by
          intro c hc
          let v : B →ₐ[κ] κ := AlgHom.liftOfSurjective (u c) (hs c) (ε₀.comp (Ideal.Quotient.mkₐ κ m)) (fun t ht => by
            have := Ideal.Quotient.eq_zero_iff_mem.2 (hc ht)
            simp [RingHom.mem_ker, this])
          have hv : v.comp (u c) = _ := AlgHom.liftOfSurjective_comp _ _ _ _
          rw [← hv, ← map_map, hu, map_add, (r'.self.2.map v).eq_zero, add_zero, map_map,
            Subsingleton.elim (v.comp _) (AlgHom.id κ κ), map_id]
        exact hne (Subtype.ext ((key c (le_sup_left.trans hle)).symm.trans (key c' (le_sup_right.trans hle))))) a
      refine ⟨t, funext fun c => ?_⟩
      have := ht c
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, ha] at this
      exact this
  rw [(LinearEquiv.ofBijective Φ hΦ).finrank_eq, Module.finrank_pi_fintype]
  simp
end Rep
theorem ord_rep {n : ℕ} (h : Ord X S n) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra κ A) (x₀ : X.P A)
    (_ : Module.Finite κ A), Module.finrank κ A = n ∧ Rep X S A x₀ := by
  obtain ⟨A, _, _, x₀, h1, -, h2, h3⟩ := h
  exact ⟨A, _, _, x₀, h1, h2, h3⟩
theorem ord_unique {n m : ℕ} (h : Ord X S n) (h' : Ord X S m) : n = m := by
  obtain ⟨A, _, _, x₀, _, rfl, r⟩ := ord_rep h
  obtain ⟨B, _, _, y₀, _, rfl, r'⟩ := ord_rep h'
  exact le_antisymm (r'.rank_le r r.self) (r.rank_le r' r'.self)

structure MatrixUnitDecomposition (H E : Fn X) (N : ℕ) (α β : Fin N → Hom X X) : Prop where
  hα : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), H T x → ∀ a, E T (Hom.app (α a) _ x)
  hβ : ∀ (T : Type) [CommRing T] [Algebra κ T] (y : Fin N → X.P T), (∀ a, E T (y a)) →
    H T (∑ a, Hom.app (β a) _ (y a)) ∧ ∀ b, Hom.app (α b) _ (∑ a, Hom.app (β a) _ (y a)) = y b
  hs : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), H T x → ∑ a, Hom.app (β a) _ (Hom.app (α a) _ x) = x
theorem MatrixUnitDecomposition.card {H E : Fn X} {N : ℕ} {α β : Fin N → Hom X X} (m : MatrixUnitDecomposition H E N α β) :
    Nat.card {x : X.P κ // H κ x} = Nat.card {x : X.P κ // E κ x} ^ N := by
  let e : {x : X.P κ // H κ x} ≃ (Fin N → {x : X.P κ // E κ x}) :=
    ⟨fun x a => ⟨_, m.hα κ x.1 x.2 a⟩, fun y => ⟨_, (m.hβ κ (fun a => (y a).1) fun a => (y a).2).1⟩,
      fun x => Subtype.ext (m.hs κ x.1 x.2),
      fun y => funext fun a => Subtype.ext ((m.hβ κ (fun a => (y a).1) fun a => (y a).2).2 a)⟩
  rw [Nat.card_congr e, Nat.card_fun]; simp
open PiTensorProduct in
theorem MatrixUnitDecomposition.ord {H E : Fn X} {N n : ℕ} {α β : Fin N → Hom X X} (m : MatrixUnitDecomposition H E N α β) (h : Ord X E n) :
    Ord X H (n ^ N) := by
  obtain ⟨A, _, _, x₀, _, rfl, r⟩ := ord_rep h
  let b := Basis.piTensorProduct (fun _ : Fin N => Module.finBasis κ A)
  let s := fun a : Fin N => singleAlgHom (R := κ) (A := fun _ : Fin N => A) a
  have hm : ∀ (T : Type) [CommRing T] [Algebra κ T] (h : (⨂[κ] _ : Fin N, A) →ₐ[κ] T),
      P.map X h (∑ a, Hom.app (β a) _ (P.map X (s a) x₀)) = ∑ a, Hom.app (β a) _ (P.map X (h.comp (s a)) x₀) := by
    intro T _ _ h
    simp only [map_sum, ← app_map, map_map]
  refine ⟨⨂[κ] _ : Fin N, A, inferInstance, inferInstance, ∑ a, Hom.app (β a) _ (P.map X (s a) x₀),
    Module.Finite.of_basis b, inferInstance, by rw [Module.finrank_eq_card_basis b]; simp,
    fun T _ _ x => ⟨⟨fun hx => ?_, ?_⟩, fun h h' e => ?_⟩⟩
  · choose v hv using fun a => r.ex (m.hα T x hx a)
    let f : MultilinearMap κ (fun _ : Fin N => A) T :=
      (MultilinearMap.mkPiAlgebra κ (Fin N) T).compLinearMap fun a => (v a).toLinearMap
    refine ⟨liftAlgHom f (by simp [f]) (by simp [f, Finset.prod_mul_distrib]), ?_⟩
    rw [hm, ← m.hs T x hx]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hv]
    congr 3
    ext t
    refine (lift.tprod (φ := f) (Pi.mulSingle a t)).trans ?_
    change ∏ c, v c (Pi.mulSingle (M := fun _ : Fin N => A) a t c) = v a t
    rw [Finset.prod_eq_single a (fun c _ hc => by simp [hc]) (by simp)]; simp
  · rintro ⟨h, rfl⟩
    rw [hm]
    exact (m.hβ T _ fun a => r.mem _).1
  · rw [hm, hm] at e
    refine algHom_ext fun a => r.inj ?_
    rw [← (m.hβ T (fun a => P.map X (h.comp (s a)) x₀) fun a => r.mem _).2 a, e,
      (m.hβ T (fun a => P.map X (h'.comp (s a)) x₀) fun a => r.mem _).2 a]
end UnitaryShimuraModels.FiniteAlgebraDimension
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Polynomial
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.FiniteAlgebraDimension
open AbS
variable {κ : Type} [Field κ] {g g' : ℕ} {X : AbS κ g} {Y : AbS κ g'}
theorem ker_rep (φ : Hom X Y) [IsFinite (Hom.m φ)] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra κ A) (x₀ : X.P A)
    (_ : Module.Finite κ A), Rep X (fun T _ _ x => Hom.app φ _ x = 0) A x₀ := by
  let o : Sp κ ⟶ Y.A := (0 : Y.Pt (𝟙 _)).1
  have ho : o ≫ Y.f = 𝟙 _ := (0 : Y.Pt (𝟙 _)).2
  let K := pullback (Hom.m φ) o
  have : IsAffine K := isAffine_of_isAffineHom (pullback.snd (Hom.m φ) o)
  let s : CommRingCat.of κ ⟶ Γ(K, ⊤) := Spec.preimage (K.isoSpec.inv ≫ pullback.snd (Hom.m φ) o)
  have hs : Spec.map s = K.isoSpec.inv ≫ pullback.snd (Hom.m φ) o := Spec.map_preimage _
  let : Algebra κ Γ(K, ⊤) := s.hom.toAlgebra
  have hf : IsFinite (Spec.map s) := by rw [hs]; infer_instance
  have h0 : ∀ (T : Type) [CommRing T] [Algebra κ T], (0 : Y.P T).1 = spm (algebraMap κ T) ≫ o := fun T _ _ =>
    (congrArg Subtype.val (map_zero (Pt.res Y (spm (algebraMap κ T)) (Category.comp_id _)))).symm
  have hw : pullback.fst (Hom.m φ) o ≫ X.f = pullback.snd (Hom.m φ) o := by
    rw [← Hom.over φ, ← Category.assoc, pullback.condition, Category.assoc, ho, Category.comp_id]
  have : Mono o := mono_of_mono_fac ho
  refine ⟨Γ(K, ⊤), inferInstance, inferInstance, ⟨K.isoSpec.inv ≫ pullback.fst (Hom.m φ) o, ?_⟩,
    (IsFinite.SpecMap_iff s).1 hf, fun T _ _ x => ⟨⟨fun hx => ?_, ?_⟩, fun h h' e => ?_⟩⟩
  · rw [Category.assoc, hw]; exact hs.symm
  · have e : x.1 ≫ Hom.m φ = spm (algebraMap κ T) ≫ o := (congrArg Subtype.val hx).trans (h0 T)
    let u : Γ(K, ⊤) ⟶ CommRingCat.of T := Spec.preimage (pullback.lift _ _ e ≫ K.isoSpec.hom)
    have hu : Spec.map u = pullback.lift _ _ e ≫ K.isoSpec.hom := Spec.map_preimage _
    have hc : s ≫ u = CommRingCat.ofHom (algebraMap κ T) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hu, hs]; simp; exact pullback.lift_snd _ _ _
    refine ⟨⟨u.hom, fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) a⟩, Subtype.ext ?_⟩
    change Spec.map u ≫ K.isoSpec.inv ≫ pullback.fst (Hom.m φ) o = x.1
    rw [hu]; simp; exact pullback.lift_fst _ _ _
  · rintro ⟨h, rfl⟩
    refine (app_map φ h _).trans ((congrArg _ (Subtype.ext ?_)).trans (map_zero _))
    rw [h0]
    change (K.isoSpec.inv ≫ pullback.fst (Hom.m φ) o) ≫ Hom.m φ = Spec.map s ≫ o
    rw [hs, Category.assoc, Category.assoc, pullback.condition]
  · have e' : spm h.toRingHom ≫ K.isoSpec.inv ≫ pullback.fst (Hom.m φ) o =
      spm h'.toRingHom ≫ K.isoSpec.inv ≫ pullback.fst (Hom.m φ) o := congrArg Subtype.val e
    have := Spec.map_injective ((cancel_mono _).1 e')
    exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom this)
theorem tors_rep (X : AbS κ g) {n : ℕ} (hn : 0 < n) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra κ A) (x₀ : X.P A)
    (_ : Module.Finite κ A), Rep X (fun T _ _ x => n • x = 0) A x₀ := by
  have : IsFinite (Hom.m (n • Hom.id X)) := by
    rw [Hom.m_nsmul_id]
    exact (RelativeGroupLaw.isFinite_and_flat_schemeNsmul X.L X.bundle X.comm n hn).1
  obtain ⟨A, _, _, x₀, _, r⟩ := ker_rep (n • Hom.id X)
  exact ⟨A, _, _, x₀, inferInstance, r.congr fun T _ _ x => by rw [Hom.app_nsmul_id]⟩
variable {T T' : Type} [CommRing T] [Algebra κ T] [CommRing T'] [Algebra κ T']
theorem closed {n : ℕ} (hn : 0 < n) {y : X.P T} (hy : n • y = 0) : ∃ J : Ideal T,
    ∀ (T' : Type) [CommRing T'] [Algebra κ T'] (h : T →ₐ[κ] T'), P.map X h y = 0 ↔ ∀ t ∈ J, h t = 0 := by
  obtain ⟨A, _, _, x₀, _, r⟩ := tors_rep X hn
  exact r.closed (smul_zero n) hy
theorem Rep.sub_ker {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] [Module.Finite κ A] {x₀ : X.P A}
    (r : Rep X S A x₀) {n : ℕ} (hn : 0 < n) (hy : n • x₀ = 0) (φ : Hom X Y) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra κ B) (y₀ : X.P B) (_ : Module.Finite κ B),
      Rep X (fun T _ _ x => S T x ∧ Hom.app φ _ x = 0) B y₀ := by
  obtain ⟨J, hJ⟩ := FiniteAlgebraDimension.closed hn (y := Hom.app φ _ x₀) (by rw [← map_nsmul, hy, map_zero])
  exact ⟨_, _, _, _, inferInstance, r.sub J _ fun T _ _ h => by rw [app_map, hJ]⟩

theorem app_tangent_eq_of_isDifferential {d : Lie X} {d' : Lie Y} {φ : Hom X Y} {D : d.V →ₗ[κ] d'.V} (h : Lie.IsDifferentialOf d d' φ D) (I : Ideal T)
    (hI : I * I = ⊥) (z : I ⊗[κ] d.V) : Hom.app φ _ (d.τ T I hI z) = d'.τ T I hI (D.lTensor I z) := by
  induction z with
  | zero => simp
  | tmul a v => exact h T I hI a v
  | add x y hx hy => simp only [map_add, hx, hy]
theorem inf_kill {O : Type} [Ring O] (ι : O →+* End X) {d : Lie X} {b : O} (h : Lie.IsDifferentialOf d d (End.h (ι b)) 0)
    [Module.Finite κ T] {x : X.P T} (hx : Inf T x) : ∃ n : ℕ, orderActionOnPoints ι (b ^ n) x = 0 := by
  set I := nilradical T
  have key : ∀ n, P.map X (Ideal.Quotient.mkₐ κ (I ^ (n + 1))) (orderActionOnPoints ι (b ^ n) x) = 0 := by
    intro n
    induction n with
    | zero =>
      have : orderActionOnPoints ι (b ^ 0) x = x := by rw [pow_zero, orderActionOnPoints, map_one]; exact Hom.app_id _ _
      rw [this]
      exact zero_of_le _ _ (fun t ht => Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using ht)) hx
    | succ n ih =>
      let J : Ideal (T ⧸ I ^ (n + 1 + 1)) := (I ^ (n + 1)).map (Ideal.Quotient.mk _)
      have hJ : J * J = ⊥ := by
        rw [← Ideal.map_mul, ← pow_add, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
        exact Ideal.pow_le_pow_right (by omega)
      obtain ⟨z, hz⟩ := (d.range _ J hJ (P.map X (Ideal.Quotient.mkₐ κ _) (orderActionOnPoints ι (b ^ n) x))).2 (by
        rw [map_map]
        exact zero_of_le _ _ (fun t ht => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ht)) ih)
      have : orderActionOnPoints ι (b ^ (n + 1)) x = orderActionOnPoints ι b (orderActionOnPoints ι (b ^ n) x) := by
        rw [pow_succ', orderActionOnPoints, map_mul]; exact Hom.comp_app _ _ _ _
      rw [this, ← app_map, ← hz, app_tangent_eq_of_isDifferential h]; simp
  have : IsNoetherianRing T := isNoetherian_of_tower κ inferInstance
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical T
  refine ⟨n, ?_⟩
  rw [← map_id (orderActionOnPoints ι (b ^ n) x)]
  refine zero_of_le _ _ (fun t ht => ?_) (key n)
  have := Ideal.pow_le_pow_right n.le_succ ht
  rwa [hn] at this

def dualNumberEpsIdeal (κ : Type) [Field κ] : Ideal (DualNumber κ) := RingHom.ker (TrivSqZeroExt.fstHom κ κ κ)
theorem dualNumberEpsIdeal_mul_self₂ : dualNumberEpsIdeal κ * dualNumberEpsIdeal κ = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_)
  have h1 : a.fst = 0 := ha
  have h2 : b.fst = 0 := hb
  ext <;> simp [h1, h2]
def tangentPointHom (d : Lie X) (I : Ideal T) (hI : I * I = ⊥) (e : I) : d.V →+ X.P T :=
  (d.τ T I hI).comp (TensorProduct.mk κ _ _ e).toAddMonoidHom
theorem tangentPointHom_injective (d : Lie X) (I : Ideal T) (hI : I * I = ⊥) (e : I) (f : T →+ κ)
    (hf : ∀ c t, f (algebraMap κ T c * t) = c * f t) (he : f e = 1) : Function.Injective (tangentPointHom d I hI e) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h : e ⊗ₜ[κ] v = 0 := d.inj _ _ hI (hv.trans (map_zero _).symm)
  let f' : I →ₗ[κ] κ := ⟨⟨fun a => f a, fun a b => map_add f _ _⟩, fun c a => by
    simp [Algebra.smul_def, hf]⟩
  have := congrArg (fun z => TensorProduct.lid κ _ (f'.rTensor _ z)) h
  simpa [f', he] using this
theorem mem_range_tangentPointHom_iff (d : Lie X) (I : Ideal T) (hI : I * I = ⊥) (e : I)
    (he : ∀ a ∈ I, ∃ c, a = algebraMap κ T c * e) (x : X.P T) :
    (∃ v, tangentPointHom d I hI e v = x) ↔ P.map X (Ideal.Quotient.mkₐ κ I) x = 0 := by
  rw [← d.range T I hI]
  refine ⟨fun ⟨v, hv⟩ => ⟨_, hv⟩, ?_⟩
  rintro ⟨z, rfl⟩
  induction z with
  | zero => exact ⟨0, by simp⟩
  | tmul a v =>
    obtain ⟨c, hc⟩ := he a a.2
    have : a = c • e := Subtype.ext (by simpa [Algebra.smul_def] using hc)
    exact ⟨c • v, by rw [this, TensorProduct.smul_tmul]; rfl⟩
  | add x y hx hy =>
    obtain ⟨v, hv⟩ := hx; obtain ⟨v', hv'⟩ := hy
    exact ⟨v + v', by rw [map_add, map_add, hv, hv']⟩
theorem tangentPointHom_smul (d : Lie X) (I : Ideal T) (hI : I * I = ⊥) (e : I) (u : T →ₐ[κ] T) (a : κ)
    (h : u e = algebraMap κ T a * e) (v : d.V) : tangentPointHom d I hI e (a • v) = P.map X u (tangentPointHom d I hI e v) :=
  ((d.nat _ _ u I I hI hI e (a • e) v (by simpa [Algebra.smul_def] using h)).trans
    (by rw [TensorProduct.smul_tmul]; rfl)).symm
def tv (d : Lie X) : d.V →+ X.P (DualNumber κ) := tangentPointHom d (dualNumberEpsIdeal κ) dualNumberEpsIdeal_mul_self₂ ⟨DualNumber.eps, rfl⟩
theorem tangentVector_injective (d : Lie X) : Function.Injective (tv d) :=
  tangentPointHom_injective d _ _ _ ⟨⟨TrivSqZeroExt.snd, rfl⟩, TrivSqZeroExt.snd_add⟩
    (fun c t => show TrivSqZeroExt.snd (_ * t) = c * t.snd by simp [TrivSqZeroExt.algebraMap_eq_inl]) rfl
theorem exists_tv_eq_iff_map (d : Lie X) (x : X.P (DualNumber κ)) :
    (∃ v, tv d v = x) ↔ P.map X (T' := DualNumber κ ⧸ dualNumberEpsIdeal κ) (Ideal.Quotient.mkₐ κ (dualNumberEpsIdeal κ)) x = 0 :=
  mem_range_tangentPointHom_iff d _ _ _ (fun a ha => ⟨a.snd, TrivSqZeroExt.ext
    (by simp [show a.fst = 0 from ha]) (by simp [TrivSqZeroExt.algebraMap_eq_inl])⟩) x
theorem exists_tv_eq_iff_map_fst_eq_zero (d : Lie X) (x : X.P (DualNumber κ)) :
    (∃ v, tv d v = x) ↔ P.map X (TrivSqZeroExt.fstHom κ κ κ) x = 0 := by
  rw [exists_tv_eq_iff_map]
  refine ⟨zero_of_le (dualNumberEpsIdeal κ) _ (fun t ht => ht), fun hx => ?_⟩
  have : Ideal.Quotient.mkₐ κ (dualNumberEpsIdeal κ) = (Algebra.ofId κ _).comp (TrivSqZeroExt.fstHom κ κ κ) := by
    refine AlgHom.ext fun t => Ideal.Quotient.eq.2 ?_
    simp [dualNumberEpsIdeal, RingHom.mem_ker, TrivSqZeroExt.algebraMap_eq_inl]
  rw [this, ← map_map, hx, map_zero]
theorem inf_tv (d : Lie X) (v : d.V) : Inf _ (tv d v) := by
  refine zero_of_le (dualNumberEpsIdeal κ) _ (fun t ht => Ideal.Quotient.eq_zero_iff_mem.2 ?_) ((exists_tv_eq_iff_map d _).1 ⟨v, rfl⟩)
  exact ⟨2, by rw [pow_two]; exact (dualNumberEpsIdeal_mul_self₂ (κ := κ)).le (Ideal.mul_mem_mul ht ht)⟩
theorem app_tv_eq_tv_of_isD {d : Lie X} {d' : Lie Y} {φ : Hom X Y} {D : d.V →ₗ[κ] d'.V} (h : Lie.IsDifferentialOf d d' φ D) (v : d.V) :
    Hom.app φ _ (tv d v) = tv d' (D v) := h _ _ _ _ _
def sc (a : κ) : DualNumber κ →ₐ[κ] DualNumber κ := TrivSqZeroExt.map (a • LinearMap.id)
theorem tangentVector_smul (d : Lie X) (a : κ) (v : d.V) : tv d (a • v) = P.map X (sc a) (tv d v) :=
  tangentPointHom_smul d _ _ _ _ a (TrivSqZeroExt.ext (by simp [sc]) (by simp [sc, TrivSqZeroExt.algebraMap_eq_inl])) v
theorem Rep.curve {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] [Module.Finite κ A] {x₀ : X.P A}
    (r : Rep X S A x₀) (h0 : S κ 0) (d : Lie X) (v₀ : d.V) (hv : ∀ v, S _ (tv d v) → ∃ a : κ, v = a • v₀) :
    ∃ (M : ℕ) (y₀ : X.P (Tr κ M)), Rep X (fun T _ _ x => S T x ∧ Inf T x) (Tr κ M) y₀ := by
  obtain ⟨ε, hε⟩ := r.ex h0
  have : ∃ l₀ : A →ₗ[κ] κ, ∀ h : A →ₐ[κ] DualNumber κ, (∀ u, (h u).fst = ε u) →
      ∃ a : κ, ∀ u, (h u).snd = a * l₀ u := by
    have hh : ∀ h : A →ₐ[κ] DualNumber κ, (∀ u, (h u).fst = ε u) → ∃ a : κ, tv d (a • v₀) = P.map X h x₀ := by
      intro h hh
      obtain ⟨v, e⟩ := (exists_tv_eq_iff_map_fst_eq_zero d (P.map X h x₀)).2 (by rw [map_map, ← hε]; congr 2; exact AlgHom.ext hh)
      obtain ⟨a, rfl⟩ := hv v (e ▸ r.mem h)
      exact ⟨a, e⟩
    by_cases hs : S _ (tv d v₀)
    · obtain ⟨h₀, e₀⟩ := r.ex hs
      refine ⟨(TrivSqZeroExt.sndHom κ κ).comp h₀.toLinearMap, fun h h1 => ?_⟩
      obtain ⟨a, ha⟩ := hh h h1
      rw [tangentVector_smul, ← e₀, map_map] at ha
      exact ⟨a, fun u => by rw [← r.inj ha]; simp [sc]⟩
    · refine ⟨0, fun h h1 => ⟨0, fun u => ?_⟩⟩
      obtain ⟨a, ha⟩ := hh h h1
      have ha0 : a = 0 := by
        by_contra hne
        refine hs ?_
        have := r.nat (ha ▸ r.mem h) (sc a⁻¹)
        rwa [← tangentVector_smul, inv_smul_smul₀ hne] at this
      rw [ha0, zero_smul, map_zero] at ha
      have : h = (Algebra.ofId κ _).comp ε := r.inj (by rw [← ha, ← map_map, hε, map_zero])
      simp [this, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
  obtain ⟨l₀, hl⟩ := this
  obtain ⟨M, π, h1, h2, h3⟩ := FiniteAlgebraDimension.curve ε l₀ hl
  refine ⟨M, _, r.quot π h1 Inf fun T _ _ h => (r.inf_iff hε h).trans ⟨h3 T h, ?_⟩⟩
  rintro ⟨h', rfl⟩ u hu
  exact (h2 u hu).map h'

theorem pow_of_add (p : ℕ) [Fact p.Prime] [CharP κ p] [Infinite κ] (i : ℕ) (hi : i ≠ 0)
    (h : ∀ a b : κ, (a + b) ^ i = a ^ i + b ^ i) : ∃ m, i = p ^ m := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  by_cases hp : p ∣ i
  · obtain ⟨j, rfl⟩ := hp
    have hp2 := (Fact.out : p.Prime).two_le
    have hj : j ≠ 0 := by rintro rfl; simp at hi
    obtain ⟨m, rfl⟩ := ih j (by nlinarith [Nat.pos_of_ne_zero hj]) hj fun a b => frobenius_inj κ p (by
      rw [map_add]; simp only [frobenius_def, ← pow_mul, mul_comm j p]; exact h a b)
    exact ⟨m + 1, by ring⟩
  · have e : ((Polynomial.X + 1 : κ[X]) ^ i) = Polynomial.X ^ i + 1 := Polynomial.funext fun a => by
      simpa using h a 1
    have := congrArg (fun P => (derivative P).eval 0) e
    simp [derivative_pow, (CharP.cast_eq_zero_iff κ p i)] at this
    refine ⟨0, ?_⟩
    by_contra hne
    rw [zero_pow (by simp at hne; omega), mul_zero, CharP.cast_eq_zero_iff κ p] at this
    exact hp this
theorem card_le_pow {G : Type} [AddCommGroup G] [Finite G] (f : AddMonoid.End G) (j : ℕ) :
    Nat.card (AddMonoidHom.ker (f ^ j : AddMonoid.End G)) ≤ Nat.card (AddMonoidHom.ker f) ^ j := by
  induction j with
  | zero =>
    have : Subsingleton (AddMonoidHom.ker (f ^ 0 : AddMonoid.End G)) := ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
    simpa using Finite.card_le_one_iff_subsingleton.2 this
  | succ j ih =>
    let φ : AddMonoidHom.ker (f ^ (j + 1) : AddMonoid.End G) →+ AddMonoidHom.ker (f ^ j : AddMonoid.End G) :=
      (AddMonoidHom.comp f (AddSubgroup.subtype _)).codRestrict _ fun x => by
        exact (DFunLike.congr_fun (pow_succ f j) x.1).symm.trans x.2
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker, pow_succ (Nat.card _)]
    refine Nat.mul_le_mul (le_trans ?_ ih) ?_
    · exact Nat.card_le_card_of_injective _ (QuotientAddGroup.kerLift_injective φ)
    · exact Nat.card_le_card_of_injective (fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩)
        fun x y e => Subtype.ext (Subtype.ext (Subtype.mk.inj e))
theorem vec_basis {Z G : Type} [CommRing Z] [AddCommGroup G] [Module Z G] [Finite G] (m : Ideal Z) [m.IsMaximal]
    (h : ∀ z ∈ m, ∀ x : G, z • x = 0) : ∃ (r : ℕ) (y : Fin r → G), Nat.card G = Nat.card (Z ⧸ m) ^ r ∧
      ∀ x, ∃ c : Fin r → Z, x = ∑ i, c i • y i := by
  have ht : Module.IsTorsionBySet Z G m := fun x z => h z z.2 x
  let := ht.module
  let := Ideal.Quotient.field m
  let b := Module.finBasis (Z ⧸ m) G
  refine ⟨_, b, by rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_fun]; simp, fun x => ?_⟩
  choose c hc using fun i => Ideal.Quotient.mk_surjective (b.repr x i)
  refine ⟨c, (b.sum_repr x).symm.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [← hc]; rfl
end UnitaryShimuraModels.FiniteAlgebraDimension
end
end
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.FiniteAlgebraDimension
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)
theorem N_ne (D : Dat k) : D.N ≠ 0 := by
  intro h; have := D.rkZ; have := D.g_pos; rw [h] at *; omega
def MemPowerPairIdeal (n : ℕ) (b : D.O) : Prop := ∃ b₁ b₂ : D.O, b = (l.b₀ : D.O) ^ n * b₁ + (l.p : D.O) ^ n * b₂
theorem memPowerPairIdeal_of_mem_pow {n : ℕ} {z : D.Z} (h : D.τ z ∈ w.asIdeal ^ n) : MemPowerPairIdeal l n z := by
  obtain ⟨a, b, rfl⟩ := (l.τ_pow n z).1 h
  exact ⟨a, b, by simp⟩
theorem b₀_mem : D.τ l.b₀ ∈ w.asIdeal := by
  simpa using (l.τ_pow 1 l.b₀).2 ⟨1, 0, by simp⟩
theorem π_mem : D.τ l.π ∈ w.asIdeal := by simpa [Loc.π] using l.r_mem
section
variable {N : Type} [Fintype N] {γ : WithZero (Multiplicative ℤ)}
def EntriesValuationLE (γ : WithZero (Multiplicative ℤ)) (Y : Matrix N N (Kw w)) : Prop := ∀ i j, Valued.v (Y i j) ≤ γ
omit [Fintype N] in
theorem EntriesValuationLE.add {A B : Matrix N N (Kw w)} (h : EntriesValuationLE γ A) (h' : EntriesValuationLE γ B) : EntriesValuationLE γ (A + B) := fun i j =>
  Valued.v.map_add_le (h i j) (h' i j)
theorem EntriesValuationLE.mul {A B : Matrix N N (Kw w)} {γ'} (h : EntriesValuationLE γ A) (h' : EntriesValuationLE γ' B) : EntriesValuationLE (γ * γ') (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  exact Valued.v.map_sum_le fun c _ => by rw [map_mul]; exact mul_le_mul' (h i c) (h' c j)
theorem EntriesValuationLE.mul_sub {A B A' B' : Matrix N N (Kw w)} (h : EntriesValuationLE γ (A - A')) (h' : EntriesValuationLE γ (B - B')) (hA : EntriesValuationLE 1 A')
    (hB : EntriesValuationLE 1 B) : EntriesValuationLE γ (A * B - A' * B') := by
  have : A * B - A' * B' = (A - A') * B + A' * (B - B') := by noncomm_ring
  rw [this]
  exact EntriesValuationLE.add (by simpa using h.mul hB) (by simpa using hA.mul h')
omit [Fintype N] in
theorem smoothnessCriterion_single [DecidableEq N] (a b : N) : EntriesValuationLE 1 (Matrix.single a b (1 : Kw w)) := fun i j => by
  by_cases h : a = i ∧ b = j <;> simp [Matrix.single_apply, h]
end
structure Units (n : ℕ) (e : D.O) (α β : Fin D.N → D.O) : Prop where
  h1 : ∀ a b, MemPowerPairIdeal l n (α a * β b - if a = b then e else 0)
  h2 : MemPowerPairIdeal l n (∑ a, β a * α a - 1)
theorem exists_units (n : ℕ) : ∃ e α β, Units l n e α β := by
  let o : Fin D.N := ⟨0, Nat.pos_of_ne_zero (N_ne D)⟩
  choose u hu using fun a b : Fin D.N => l.ρ_surj n (Matrix.single a b 1) (smoothnessCriterion_single a b)
  have key : ∀ a b c d, EntriesValuationLE (WithZero.exp (-n : ℤ)) ((l.ρ (u c d * u a b)).unop -
      Matrix.single a b 1 * Matrix.single c d 1) := fun a b c d => by
    rw [map_mul, MulOpposite.unop_mul]
    exact EntriesValuationLE.mul_sub (hu a b) (hu c d) (smoothnessCriterion_single _ _) (l.ρ_int _)
  refine ⟨u o o, fun a => u a o, fun a => u o a, fun a b => (l.ρ_ker n _).1 ?_, (l.ρ_ker n _).1 ?_⟩
  · have := key o b a o
    by_cases h : a = b
    · subst h
      rw [Matrix.single_mul_single_same, mul_one] at this
      intro i j
      have h2 := Valued.v.map_sub_le (this i j) (hu o o i j)
      simpa using h2
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm h)] at this
      simpa [h, EntriesValuationLE] using this
  · have e : (l.ρ (∑ a, u o a * u a o - 1)).unop = ∑ a, ((l.ρ (u o a * u a o)).unop -
        Matrix.single a o 1 * Matrix.single o a 1) := by
      simp only [Matrix.single_mul_single_same, mul_one, Finset.sum_sub_distrib, Matrix.sum_single_one, map_sub,
        map_sum, map_one, MulOpposite.unop_sub, MulOpposite.unop_one, Finset.unop_sum]
    intro i j
    rw [e, Matrix.sum_apply]
    exact Valued.v.map_sum_le fun a _ => key a o o a i j
theorem p_eq (n : ℕ) : ∃ c : D.O, MemPowerPairIdeal l n (c * l.b₀ - l.p) := by
  set β := integersToCompletion w (D.τ l.b₀)
  have hβ : Valued.v β = WithZero.exp (-1 : ℤ) := l.b₀_val
  have hβ0 : β ≠ 0 := fun h => by rw [h, map_zero] at hβ; exact WithZero.exp_ne_zero hβ.symm
  have hp := (l.ρ_ker 1 l.p).2 ⟨0, 1, by simp⟩
  obtain ⟨c, hc⟩ := l.ρ_surj n (β⁻¹ • (l.ρ l.p).unop) fun i j => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hβ, inv_mul_le_iff₀ WithZero.exp_pos, mul_one]
    exact hp i j
  refine ⟨c, (l.ρ_ker n _).1 fun i j => ?_⟩
  have : (l.ρ (c * l.b₀ - l.p)).unop = β • ((l.ρ c).unop - β⁻¹ • (l.ρ l.p).unop) := by
    rw [map_sub, map_mul, MulOpposite.unop_sub, MulOpposite.unop_mul, l.ρ_cen, smul_sub, smul_inv_smul₀ hβ0,
      Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  rw [this, Matrix.smul_apply, smul_eq_mul, map_mul, hβ]
  calc _ ≤ 1 * WithZero.exp (-n : ℤ) := mul_le_mul' (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega) (hc i j)
    _ = _ := one_mul _
section
variable {l} {M : Type} [AddCommGroup M] (a : D.O →+* AddMonoid.End M)
theorem a_mul (b c : D.O) (x : M) : a (b * c) x = a b (a c x) := by rw [map_mul]; rfl
theorem a_add (b c : D.O) (x : M) : a (b + c) x = a b x + a c x := by rw [map_add]; rfl
theorem a_sub (b c : D.O) (x : M) : a (b - c) x = a b x - a c x := by rw [map_sub]; rfl
theorem a_one (x : M) : a 1 x = x := by rw [map_one]; rfl
theorem a_cen (z : D.Z) (b : D.O) (x : M) : a z (a b x) = a b (a z x) := by
  rw [← a_mul, ← a_mul, Subring.mem_center_iff.1 z.2 b]
theorem a_nat (n : ℕ) (x : M) : a n x = n • x := by simp
variable (l) in
def TM (j : ℕ) (x : M) : Prop := a ((l.b₀ : D.O) ^ j) x = 0 ∧ l.p ^ j • x = 0
variable {a}
theorem TM.act {j : ℕ} {x : M} (h : TM l a j x) (b : D.O) : TM l a j (a b x) :=
  ⟨by have := a_cen a (l.b₀ ^ j) b x; push_cast at this; rw [this, h.1, map_zero], by rw [← map_nsmul, h.2, map_zero]⟩
theorem TM.mono {j n : ℕ} {x : M} (h : TM l a j x) (hn : j ≤ n) : TM l a n x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact ⟨by rw [pow_add, a_mul, h.1, map_zero], by rw [pow_add, mul_smul, h.2, smul_zero]⟩
theorem TM.kill {j n : ℕ} {x : M} (h : TM l a j x) (hn : j ≤ n) {b : D.O} (hb : MemPowerPairIdeal l n b) : a b x = 0 := by
  obtain ⟨b₁, b₂, rfl⟩ := hb
  have h1 := ((h.mono hn).act b₁).1
  have h2 := ((h.mono hn).act b₂).2
  rw [a_add, a_mul, a_mul, h1, ← Nat.cast_pow, a_nat, h2, add_zero]
theorem Units.abs {n : ℕ} {e : D.O} {α β : Fin D.N → D.O} (u : Units l n e α β) (H : M → Prop)
    (hH : ∀ b x, H x → H (a b x)) (hk : ∀ x, H x → TM l a n x) :
    (∀ x, H x → ∀ i, a e (a (α i) x) = a (α i) x) ∧
    (∀ y : Fin D.N → M, (∀ i, H (y i) ∧ a e (y i) = y i) → ∀ j, a (α j) (∑ i, a (β i) (y i)) = y j) ∧
    ∀ x, H x → ∑ i, a (β i) (a (α i) x) = x := by
  have h1 : ∀ y : Fin D.N → M, (∀ i, H (y i)) → ∀ j, a (α j) (∑ i, a (β i) (y i)) = a e (y j) := by
    intro y hy j
    have : ∀ i, a (α j) (a (β i) (y i)) = if j = i then a e (y i) else 0 := fun i => by
      have := (hk _ (hy i)).kill le_rfl (u.h1 j i)
      rw [a_sub, sub_eq_zero, a_mul] at this
      rw [this]; split_ifs <;> simp
    simp [map_sum, this]
  have h3 : ∀ x, H x → ∑ i, a (β i) (a (α i) x) = x := fun x hx => by
    have := (hk _ hx).kill le_rfl u.h2
    rw [a_sub, sub_eq_zero, map_sum, a_one] at this
    simp only [← a_mul]
    exact (AddMonoidHom.finset_sum_apply _ _ _).symm.trans this
  refine ⟨fun x hx i => ?_, fun y hy j => by rw [h1 y (fun i => (hy i).1), (hy j).2], h3⟩
  rw [← h1 (fun i => a (α i) x) (fun i => hH _ _ hx) i, h3 x hx]
end
theorem pow_smul_eq_zero_of_coprime_torsion {Z M : Type} [CommRing Z] [AddCommGroup M] [Module Z M] (x : M) {p : ℕ} (hp : p.Prime)
    {b π π' : Z} {m : ℤ} {m' n n' j : ℕ} (h : π + π' = m) (hm : ¬ (p : ℤ) ∣ m) (hm' : ¬ p ∣ m')
    (h1 : (b * π') ^ n • x = 0) (h2 : p ^ n' • x = 0) (h3 : π ^ j • m' • x = 0) : b ^ n • x = 0 := by
  let I := Ideal.torsionOf Z M x
  let q := Ideal.Quotient.mk I
  have hq : ∀ z, q z = 0 ↔ z • x = 0 := fun z => Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_torsionOf_iff x z)
  have hpn : IsNilpotent (p : Z ⧸ I) := ⟨n', by
    have := (hq (p ^ n' : ℕ)).2 (by rwa [Nat.cast_smul_eq_nsmul]); simpa using this⟩
  have hu : ∀ m : ℤ, ¬ (p : ℤ) ∣ m → IsUnit (m : Z ⧸ I) := fun m hm => by
    obtain ⟨u, v, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 hm
    have e' : (v : Z ⧸ I) * m = 1 - u * p := by
      have := congrArg (Int.cast : ℤ → Z ⧸ I) e; push_cast at this; linear_combination this
    exact isUnit_of_mul_isUnit_right (e' ▸ ((Commute.all _ _).isNilpotent_mul_left hpn).isUnit_one_sub)
  have hπ : IsNilpotent (q π) := ⟨j, by
    have := (hq (π ^ j * m')).2 (by rwa [mul_smul, Nat.cast_smul_eq_nsmul])
    rw [map_mul, map_natCast, map_pow] at this
    exact (hu m' (by exact_mod_cast hm')).mul_left_eq_zero.1 (by exact_mod_cast this)⟩
  have hπ' : IsUnit (q π') := by
    have : q π' = -q π + m := by rw [← map_intCast q, ← h, map_add]; ring
    rw [this]; exact hπ.neg.isUnit_add_right_of_commute (hu m hm) (Commute.all _ _)
  have := (hq _).2 h1
  rw [mul_pow, map_mul, map_pow q π'] at this
  exact (hq _).1 ((hπ'.pow n).mul_left_eq_zero.1 this)

variable {κ : Type} [Field κ] {s : 𝓞 k →+* κ}
theorem s_zero (hs : l.LiesOverPlace₃ s) (x : 𝓞 k) : s x = 0 ↔ x ∈ w.asIdeal := by
  have h : w.asIdeal ≤ RingHom.ker s := fun x hx => by simpa using hs x hx
  rw [w.isMaximal.eq_of_le (RingHom.ker_ne_top s) h, RingHom.mem_ker]
theorem p_zero (hs : l.LiesOverPlace₃ s) : (l.p : κ) = 0 := by simpa using (s_zero l hs _).2 l.p_mem
theorem charP (hs : l.LiesOverPlace₃ s) : CharP κ l.p := by
  exact (CharP.charP_iff_prime_eq_zero l.prime).2 (p_zero l hs)
theorem pi_rel (hs : l.LiesOverPlace₃ s) : ∃ n m : ℤ, l.π * l.π' = n ∧ l.π + l.π' = m ∧ (n : κ) = 0 ∧ (m : κ) ≠ 0 := by
  have h : D.a * D.a' = D.m₀ := Subtype.ext (by
    have : star (D.a : D.O) = D.t₀ - D.a := eq_sub_of_add_eq' D.a_tr
    have h := D.a_mul_star
    rw [this] at h
    simpa [Dat.a'] using h)
  have h1 : l.π * l.π' = (D.m₀ - l.r * D.t₀ + l.r ^ 2 : ℤ) := by
    simp only [Loc.π, Loc.π', Dat.a'] at *; push_cast; linear_combination h
  have h2 : l.π + l.π' = (D.t₀ - 2 * l.r : ℤ) := by simp only [Loc.π, Loc.π', Dat.a']; push_cast; ring
  have h0 := (s_zero l hs _).2 (π_mem l)
  refine ⟨_, _, h1, h2, ?_, fun h => l.dis_notMem ((s_zero l hs _).1 ?_)⟩
  · rw [← map_intCast (s.comp D.τ), ← h1, map_mul, RingHom.comp_apply, h0, zero_mul]
  · rw [← map_intCast (s.comp D.τ), ← h2, map_add, RingHom.comp_apply, h0, zero_add, RingHom.comp_apply] at h
    have : D.dis = D.τ l.π - D.τ l.π' := by simp [Dat.dis, Loc.π, Loc.π']
    rw [this, map_sub, h, h0, sub_zero]
variable {X : AbS κ D.g} {ι : D.O →+* End X} {d : X.Lie} {Dv : D.O →+* Module.End κ d.V}
theorem kottwitz_ker_lie_action_scalar_and_finrank (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) :
    (∀ v, Dv l.π v = 0 → ∀ z : D.Z, Dv z v = s (D.τ z) • v) ∧ Module.finrank κ (LinearMap.ker (Dv l.π)) = D.N := by
  obtain ⟨d', Dv', hD', h1, h2⟩ := hK
  have hr : s (D.τ D.a) = l.r := by
    have := (s_zero l hs _).2 l.r_mem
    rwa [map_sub, sub_eq_zero, map_intCast] at this
  have hπ : Dv' l.π = Dv' D.a - s (D.τ D.a) • 1 := by
    rw [hr, Int.cast_smul_eq_zsmul]; simp [Loc.π]
  obtain ⟨E, hE, -⟩ := lieD_holds κ _ _ X X d d' (Hom.id X)
  have hE' : ∀ v, tv d' (E v) = tv d v := fun v => (app_tv_eq_tv_of_isD hE v).symm.trans (Hom.app_id _ _)
  have hb : Function.Bijective E := ⟨fun v v' e => tangentVector_injective d (by rw [← hE', e, hE']), fun v => by
    obtain ⟨v', e⟩ := (exists_tv_eq_iff_map_fst_eq_zero d _).2 ((exists_tv_eq_iff_map_fst_eq_zero d' _).1 ⟨v, rfl⟩)
    exact ⟨v', tangentVector_injective d' (by rw [hE', e])⟩⟩
  have hc : ∀ b v, E (Dv b v) = Dv' b (E v) := fun b v => tangentVector_injective d' (by
    rw [hE', ← app_tv_eq_tv_of_isD (hD b), ← app_tv_eq_tv_of_isD (hD' b), hE'])
  have hk : ∀ v, Dv l.π v = 0 ↔ Dv' l.π (E v) = 0 := fun v => by rw [← hc, map_eq_zero_iff _ hb.1]
  constructor
  · intro v hv z
    apply hb.1
    rw [hc, map_smul]
    refine h1 z _ ?_
    have := (hk v).1 hv
    rwa [hπ, LinearMap.sub_apply, sub_eq_zero] at this
  · have := h2 (closedPoint κ)
    rw [Module.rankAtStalk_eq_finrank_of_free, ← hπ] at this
    rw [← (show Module.finrank κ (LinearMap.ker (Dv' l.π)) = D.N from this)]
    refine ((LinearEquiv.ofBijective E hb).ofSubmodules _ _ ?_).finrank_eq
    ext v
    obtain ⟨v, rfl⟩ := hb.2 v
    exact (Submodule.mem_map_equiv _).trans ((by rw [show (LinearEquiv.ofBijective E hb).symm (E v) = v from
      (LinearEquiv.ofBijective E hb).symm_apply_apply v] :
      _ ↔ v ∈ LinearMap.ker (Dv l.π)).trans (hk v))
theorem lie_b (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) : Dv l.b = 0 := by
  obtain ⟨n, m, h1, -, h3, -⟩ := pi_rel l hs
  ext v
  have : Dv l.π (Dv l.π' v) = 0 := by
    rw [← Module.End.mul_apply, ← map_mul, ← Subring.coe_mul, h1]
    simp [← Int.cast_smul_eq_zsmul κ, h3]
  have := (kottwitz_ker_lie_action_scalar_and_finrank l hs hK hD).1 _ this l.b₀
  rw [(s_zero l hs _).2 (b₀_mem l), zero_smul] at this
  simpa [Loc.b] using this
theorem lie_pow (hs : l.LiesOverPlace₃ s) (j : ℕ) (v : d.V) (h : Dv (l.π ^ j) v = 0) : Dv l.π v = 0 := by
  obtain ⟨n, m, h1, h2, h3, h4⟩ := pi_rel l hs
  have e : (l.π : D.Z) * l.π = m * l.π - n := by rw [← h1, ← h2]; ring
  have e' : ∀ v, Dv l.π (Dv l.π v) = (m : κ) • Dv l.π v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, ← Subring.coe_mul, e]
    simp [← Int.cast_smul_eq_zsmul κ, h3]
  induction j generalizing v with
  | zero => simp at h; simp [h]
  | succ j ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply] at h
    have := ih _ h
    rw [e'] at this
    exact (smul_eq_zero.1 this).resolve_left h4
def additiveOrderAction (Dv : D.O →+* Module.End κ d.V) : D.O →+* AddMonoid.End d.V := (Module.toAddMonoidEnd _ _).comp Dv
theorem lie_torsion_of_kottwitzCondition (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) (v : d.V)
    (hv : Dv l.π v = 0) : TM l (additiveOrderAction Dv) 1 v := by
  refine ⟨?_, by rw [pow_one, ← Nat.cast_smul_eq_nsmul κ, p_zero l hs, zero_smul]⟩
  have := (kottwitz_ker_lie_action_scalar_and_finrank l hs hK hD).1 _ hv l.b₀
  rw [(s_zero l hs _).2 (b₀_mem l), zero_smul] at this
  rw [pow_one]; exact this
theorem lie_line (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) {n : ℕ} (hn : 1 ≤ n)
    {e : D.O} {α β : Fin D.N → D.O} (u : Units l n e α β) :
    ∃ v₀, v₀ ≠ 0 ∧ Dv l.π v₀ = 0 ∧ Dv e v₀ = v₀ ∧ ∀ v, Dv l.π v = 0 → Dv e v = v → ∃ c : κ, v = c • v₀ := by
  have hst : ∀ b v, Dv l.π v = 0 → Dv l.π (Dv b v) = 0 := fun b v hv =>
    (a_cen (additiveOrderAction Dv) l.π b v).trans (by change Dv b (Dv l.π v) = 0; rw [hv, map_zero])
  obtain ⟨h1, h2, h3⟩ := u.abs (a := additiveOrderAction Dv) (fun v => Dv l.π v = 0) hst fun v hv => (lie_torsion_of_kottwitzCondition l hs hK hD v hv).mono hn
  let W := LinearMap.ker (Dv l.π) ⊓ LinearMap.eqLocus (Dv e) LinearMap.id
  let f : LinearMap.ker (Dv l.π) →ₗ[κ] (Fin D.N → W) := LinearMap.pi fun i =>
    ((Dv (α i)).comp (Submodule.subtype _)).codRestrict _ fun v => ⟨hst _ _ v.2, h1 v.1 v.2 i⟩
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun v hv => Subtype.ext ?_, fun y => ?_⟩
    · rw [← h3 v.1 v.2]
      refine Finset.sum_eq_zero fun i _ => ?_
      have : additiveOrderAction Dv (α i) v.1 = 0 := congrArg Subtype.val (congrFun hv i)
      rw [this, map_zero]
    · exact ⟨⟨∑ i, Dv (β i) (y i), Submodule.sum_mem _ fun i _ => hst _ _ (y i).2.1⟩,
        funext fun i => Subtype.ext (h2 (fun i => y i) (fun i => (y i).2) i)⟩
  have hr := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [(kottwitz_ker_lie_action_scalar_and_finrank l hs hK hD).2, Module.finrank_pi_fintype] at hr
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hr
  have h1 : Module.finrank κ W = 1 := (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (N_ne D)) (by rw [← hr, mul_one])).symm
  obtain ⟨v₀, hv, hv'⟩ := finrank_eq_one_iff'.1 h1
  refine ⟨v₀, fun h => hv (Subtype.ext h), v₀.2.1, v₀.2.2, fun v h h' => ?_⟩
  obtain ⟨c, hc⟩ := hv' ⟨v, h, h'⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩
end UnitaryShimuraModels.FiniteAlgebraDimension
end
end
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.FiniteAlgebraDimension
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
  {κ : Type} [Field κ] {s : 𝓞 k →+* κ} {X Y : AbS κ D.g} (ι : D.O →+* End X)
def ac (T : Type) [CommRing T] [Algebra κ T] : D.O →+* AddMonoid.End (X.P T) where
  toFun b := Hom.app (End.h (ι b)) _
  map_one' := AddMonoidHom.ext fun x => by rw [map_one]; exact Hom.app_id _ _
  map_mul' a b := AddMonoidHom.ext fun x => by rw [map_mul]; exact Hom.comp_app _ _ _ _
  map_zero' := AddMonoidHom.ext fun x => by rw [map_zero]; exact Hom.app_zero _ _
  map_add' a b := AddMonoidHom.ext fun x => by rw [map_add]; exact Hom.add_app _ _ _ _
variable (l) in
abbrev GF (j : ℕ) : Fn X := fun _ _ _ x => Loc.Tor l ι j x
abbrev EF (e : D.O) (H : Fn X) : Fn X := fun T _ _ x => H T x ∧ ac ι T e x = x
abbrev IsOrderStableFunctor (H : Fn X) : Prop := ∀ (T : Type) [CommRing T] [Algebra κ T] (b : D.O) (x : X.P T), H T x → H T (ac ι T b x)
variable {ι} {T : Type} [CommRing T] [Algebra κ T]
theorem tm {j : ℕ} {x : X.P T} : Loc.Tor l ι j x ↔ TM l (ac ι T) j x := Iff.rfl
theorem GF.sub (j : ℕ) : Sub (GF l ι j) where
  zero _ _ _ := ⟨map_zero _, smul_zero _⟩
  add T _ _ x y hx hy := tm.2 ⟨by rw [map_add, (tm.1 hx).1, (tm.1 hy).1, add_zero], by rw [smul_add, hx.2, hy.2, add_zero]⟩
  neg T _ _ x hx := tm.2 ⟨by rw [map_neg, (tm.1 hx).1, neg_zero], by rw [smul_neg, hx.2, neg_zero]⟩
theorem GF.st (j : ℕ) : IsOrderStableFunctor ι (GF l ι j) := fun _ _ _ b _ hx => (tm.1 hx).act b
theorem EF.sub {H : Fn X} (h : Sub H) (e : D.O) : Sub (EF ι e H) := h.and
  ⟨fun _ _ _ => map_zero _, fun _ _ _ x y hx hy => by rw [map_add, hx, hy], fun _ _ _ x hx => by rw [map_neg, hx]⟩
theorem ker_st {ι' : D.O →+* End Y} {φ : Hom X Y} (h : IsOrderLinearHom ι ι' φ) (b : D.O) {x : X.P T}
    (hx : Hom.app φ _ x = 0) : Hom.app φ _ (ac ι T b x) = 0 := by
  change Hom.app φ _ (Hom.app _ _ x) = 0
  rw [← Hom.comp_app, h b, Hom.comp_app, hx, map_zero]
variable {n : ℕ} {e : D.O} {α β : Fin D.N → D.O}
theorem Units.mu (u : Units l n e α β) {H : Fn X} (h : Sub H) (hs : IsOrderStableFunctor ι H)
    (hk : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), H T x → Loc.Tor l ι n x) :
    MatrixUnitDecomposition H (EF ι e H) D.N (fun a => End.h (ι (α a))) (fun a => End.h (ι (β a))) where
  hα T _ _ x hx a := ⟨hs T _ x hx, (u.abs (a := ac ι T) (H T) (hs T) (hk T)).1 x hx a⟩
  hβ T _ _ y hy := ⟨h.sum _ _ fun a => hs T _ _ (hy a).1, (u.abs (a := ac ι T) (H T) (hs T) (hk T)).2.1 y hy⟩
  hs T _ _ x hx := (u.abs (a := ac ι T) (H T) (hs T) (hk T)).2.2 x hx
theorem Units.muG (u : Units l n e α β) {j : ℕ} (hj : j ≤ n) :
    MatrixUnitDecomposition (GF l ι j) (EF ι e (GF l ι j)) D.N (fun a => End.h (ι (α a))) (fun a => End.h (ι (β a))) :=
  u.mu (GF.sub j) (GF.st j) fun _ _ _ _ hx => (tm.1 hx).mono hj
theorem pi_pow {M : Type} [AddCommGroup M] {a : D.O →+* AddMonoid.End M} {j : ℕ} {x : M} (h : TM l a j x) :
    a (l.π ^ j) x = 0 := by
  have := h.kill le_rfl (memPowerPairIdeal_of_mem_pow l (z := l.π ^ j) (by rw [map_pow]; exact Ideal.pow_mem_pow (π_mem l) j))
  simpa using this
variable {d : X.Lie} {Dv : D.O →+* Module.End κ d.V}
theorem act_tangentVector (hD : ∀ b, Lie.IsDifferentialOf d d (End.h (ι b)) (Dv b)) (b : D.O) (v : d.V) :
    ac ι _ b (tv d v) = tv d (Dv b v) := app_tv_eq_tv_of_isD (hD b) v
theorem struct [IsAlgClosed κ] (oc : OrdCalc) (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι)
    (u : Units l n e α β) (hn : 1 ≤ n) {j : ℕ} (hj : j ≤ n) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra κ A) (x₀ : X.P A) (_ : Module.Finite κ A) (M : ℕ) (y₀ : X.P (Tr κ M)),
      Rep X (EF ι e (GF l ι j)) A x₀ ∧ Rep X (fun T _ _ x => EF ι e (GF l ι j) T x ∧ Inf T x) (Tr κ M) y₀ ∧
      Nat.card {x : X.P κ // EF ι e (GF l ι j) κ x} * M = qw w ^ (j * D.N) := by
  have o := (oc k D w l).2.1 j κ X ι
  obtain ⟨A, _, _, x₀, _, -, r⟩ := ord_rep o
  obtain ⟨B, _, _, x₁, _, r'⟩ := r.sub_ker (pow_pos l.prime.pos j) r.self.2 (End.h (ι (e - 1)))
  have r₁ : Rep X (EF ι e (GF l ι j)) B x₁ := r'.congr fun T _ _ x => and_congr_right fun _ => by
    change ac ι T (e - 1) x = 0 ↔ _
    rw [a_sub, a_one, sub_eq_zero]
  have hS := EF.sub (ι := ι) (GF.sub (l := l) (ι := ι) j) e
  obtain ⟨d, Dv, hD, -⟩ := id hK
  obtain ⟨v₀, -, -, -, hv⟩ := lie_line l hs hK hD hn u
  obtain ⟨M, y₀, r₂⟩ := r₁.curve (hS.zero κ) d v₀ fun v h => hv v (lie_pow l hs j v (tangentVector_injective d (by
    rw [← act_tangentVector hD, pi_pow (tm.1 h.1), map_zero]))) (tangentVector_injective d (by rw [← act_tangentVector hD, h.2]))
  refine ⟨B, _, _, x₁, inferInstance, M, y₀, r₁, r₂, ?_⟩
  have h1 := r₁.rank_eq_mul hS r₂
  have h2 := ord_unique ((u.muG hj).ord r₁.ord) o
  rw [finrank_Tr] at h1
  rw [← h1]
  exact Nat.pow_left_injective (N_ne D) (by simp only; rw [h2, ← pow_mul, pow_two, mul_assoc])
theorem inf_tor [Module.Finite κ T] (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) {x : X.P T} (hx : Inf T x)
    (hv : Loc.HasTrivialConjComponent l ι x) : ∃ j, Loc.Tor l ι j x := by
  obtain ⟨d, Dv, hD, -⟩ := id hK
  obtain ⟨n, h1⟩ := inf_kill ι (lie_b l hs hK hD ▸ hD l.b) hx
  have hp : Dv l.p = 0 := by
    ext v; simp [← Nat.cast_smul_eq_nsmul κ, p_zero l hs]
  obtain ⟨n', h2⟩ := inf_kill ι (hp ▸ hD l.p) hx
  obtain ⟨m', j, hm', h3⟩ := hv
  obtain ⟨-, m, -, h4, -, h5⟩ := pi_rel l hs
  have := charP l hs
  let : Module D.Z (X.P T) := Module.compHom _ ((ac ι T).comp (Subring.subtype _))
  have h2' : l.p ^ n' • x = 0 := by rw [← a_nat (ac ι T), Nat.cast_pow]; exact h2
  have h6 : ac ι T ((l.b₀ : D.O) ^ n) x = 0 := pow_smul_eq_zero_of_coprime_torsion x l.prime h4
    (fun h => h5 ((CharP.intCast_eq_zero_iff κ l.p m).2 h)) hm' (b := l.b₀) (n := n) h1 h2' (j := j) h3
  refine ⟨n' + n, tm.2 ⟨?_, ?_⟩⟩
  · rw [pow_add, a_mul, h6, map_zero]
  · rw [add_comm, pow_add, mul_smul, h2', smul_zero]
theorem app_eq_zero_of_finite_algebras [IsAlgClosed κ] {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] [Module.Finite κ A] {x₀ : X.P A}
    (r : Rep X S A x₀) (hS : Sub S) {n : ℕ} (hn : 0 < n) (h0 : n • x₀ = 0) (φ : Hom X Y)
    (h1 : ∀ c, S κ c → Hom.app φ _ c = 0)
    (h2 : ∀ (T : Type) [CommRing T] [Algebra κ T] [Module.Finite κ T] (x : X.P T), S T x → Inf T x → Hom.app φ _ x = 0)
    {x : X.P T} (hx : S T x) : Hom.app φ _ x = 0 := by
  obtain ⟨J, hJ⟩ := FiniteAlgebraDimension.closed hn (y := Hom.app φ _ x₀) (by rw [← map_nsmul, h0, map_zero])
  obtain ⟨h, rfl⟩ := r.ex hx
  rw [app_map, hJ]
  intro t ht
  rw [r.lg hS t fun T _ _ _ h c x hc hx hi e => (hJ T h).1 (by
    rw [← app_map, e, map_add, app_map, h1 c hc, h2 T x hx hi, map_zero, add_zero]) t ht, map_zero]
theorem torsion_kernel_subfunctor (φ : Hom X Y) (j : ℕ) : Sub (KernelPrimaryTorsion l ι φ j) := (Sub.ker φ).and (GF.sub j)
theorem hasTrivialConjComponent_of_torsion {j : ℕ} {x : X.P T} (h : Loc.Tor l ι j x) : Loc.HasTrivialConjComponent l ι x :=
  ⟨1, j, l.prime.not_dvd_one, by rw [one_smul]; exact pi_pow (tm.1 h)⟩
theorem fact_j [IsAlgClosed κ] {Y₁ Y₂ : AbS κ D.g} {ι₁ : D.O →+* End Y₁} {φ₁ : Hom X Y₁} {φ₂ : Hom X Y₂}
    {ι₂ : D.O →+* End Y₂} (l₁ : IsOrderLinearHom ι ι₁ φ₁) (l₂ : IsOrderLinearHom ι ι₂ φ₂) {j m : ℕ} (u : Units l j e α β)
    (hp : ∀ x : X.P κ, Loc.HasTrivialConjComponent l ι x → Hom.app φ₁ _ x = 0 → Hom.app φ₂ _ x = 0)
    (o₁ : Ord X (KernelPrimaryTorsion l ι φ₁ j) m) (o₂ : Ord X (KernelPrimaryTorsion l ι φ₂ j) m)
    (hi : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), EF ι e (GF l ι j) T x → Inf T x →
      Hom.app φ₁ _ x = 0 → Hom.app φ₂ _ x = 0) {x : X.P T} (hx : Loc.Tor l ι j x) :
    Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0 := by
  obtain ⟨A, _, _, x₁, _, e₁, r₁⟩ := ord_rep o₁
  obtain ⟨B, _, _, x₂, _, e₂, r₂⟩ := ord_rep o₂
  have key : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T), KernelPrimaryTorsion l ι φ₁ j T x → Hom.app φ₂ _ x = 0 :=
    fun T _ _ x hx => app_eq_zero_of_finite_algebras r₁ (torsion_kernel_subfunctor φ₁ j) (pow_pos l.prime.pos j) r₁.self.2.2 φ₂
      (fun c hc => hp c (hasTrivialConjComponent_of_torsion hc.2) hc.1) (fun T _ _ _ x hx hx' => by
        have mu := u.muG (ι := ι) le_rfl
        rw [← mu.hs T x hx.2, map_sum]
        exact Finset.sum_eq_zero fun a _ => ker_st l₂ _
          (hi T _ (mu.hα T x hx.2 a) (hx'.app _) (ker_st l₁ _ hx.1))) hx
  exact ⟨fun h => key T x ⟨h, hx⟩, fun h =>
    (r₂.le_of_rank r₁ ⟨key A x₁ r₁.self, r₁.self.2⟩ (e₂.trans e₁.symm) ⟨h, hx⟩).1⟩
theorem fact_tor [IsAlgClosed κ] (oc : OrdCalc) (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι)
    {Y₁ Y₂ : AbS κ D.g} {ι₁ : D.O →+* End Y₁} {φ₁ : Hom X Y₁} {φ₂ : Hom X Y₂}
    {ι₂ : D.O →+* End Y₂} (l₁ : IsOrderLinearHom ι ι₁ φ₁) (l₂ : IsOrderLinearHom ι ι₂ φ₂) {j m : ℕ} (hj : 1 ≤ j)
    (hp : ∀ x : X.P κ, Loc.HasTrivialConjComponent l ι x → (Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0))
    (o₁ : Ord X (KernelPrimaryTorsion l ι φ₁ j) m) (o₂ : Ord X (KernelPrimaryTorsion l ι φ₂ j) m) {x : X.P T} (hx : Loc.Tor l ι j x) :
    Hom.app φ₁ _ x = 0 ↔ Hom.app φ₂ _ x = 0 := by
  obtain ⟨e, α, β, u⟩ := exists_units l j
  obtain ⟨A, _, _, x₀, _, M, y₀, -, r, -⟩ := struct oc hs hK u hj le_rfl
  have h0 := r.self.1.1.2
  obtain ⟨J₁, h₁⟩ := FiniteAlgebraDimension.closed (pow_pos l.prime.pos j) (y := Hom.app φ₁ _ y₀) (by rw [← map_nsmul, h0, map_zero])
  obtain ⟨J₂, h₂⟩ := FiniteAlgebraDimension.closed (pow_pos l.prime.pos j) (y := Hom.app φ₂ _ y₀) (by rw [← map_nsmul, h0, map_zero])
  rcases tr_chain J₁ J₂ with h | h
  · refine (fact_j l₂ l₁ u (fun x hx => (hp x hx).2) o₂ o₁ (fun T _ _ x h1 h2 h3 => ?_) hx).symm
    obtain ⟨v, rfl⟩ := r.ex ⟨h1, h2⟩
    rw [app_map] at h3 ⊢
    exact (h₁ T v).2 fun t ht => (h₂ T v).1 h3 t (h ht)
  · refine fact_j l₁ l₂ u (fun x hx => (hp x hx).1) o₁ o₂ (fun T _ _ x h1 h2 h3 => ?_) hx
    obtain ⟨v, rfl⟩ := r.ex ⟨h1, h2⟩
    rw [app_map] at h3 ⊢
    exact (h₂ T v).2 fun t ht => (h₁ T v).1 h3 t (h ht)
theorem fact_half [IsAlgClosed κ] (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι)
    {Y₁ Y₂ : AbS κ D.g} {φ₁ : Hom X Y₁} {φ₂ : Hom X Y₂} (q : HasQuasiInverse φ₁)
    (hp : ∀ x : X.P κ, Loc.HasTrivialConjComponent l ι x → Hom.app φ₁ _ x = 0 → Hom.app φ₂ _ x = 0)
    (ht : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) (j : ℕ), Loc.Tor l ι j x →
      Hom.app φ₁ _ x = 0 → Hom.app φ₂ _ x = 0) {x : X.P T} (hx : Loc.HasTrivialConjComponent l ι x) (h : Hom.app φ₁ _ x = 0) :
    Hom.app φ₂ _ x = 0 := by
  obtain ⟨ψ, n, hn, hψ⟩ := q
  obtain ⟨m, j, hm, hx⟩ := hx
  obtain ⟨A, _, _, x₀, _, r⟩ := tors_rep X hn
  obtain ⟨B, _, _, x₁, _, r₁⟩ := r.sub_ker hn r.self φ₁
  obtain ⟨C, _, _, x₂, _, r₂⟩ := r₁.sub_ker hn r₁.self.1 (m • End.h (ι ((l.π : D.O) ^ j)))
  have hv : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
      Hom.app (m • End.h (ι ((l.π : D.O) ^ j))) _ x = orderActionOnPoints ι ((l.π : D.O) ^ j) (m • x) := fun T _ _ x => by
    rw [Hom.app_nsmul, orderActionOnPoints, map_nsmul]
  have hS : Sub (X := X) fun T _ _ x => n • x = 0 :=
    ⟨fun _ _ _ => smul_zero _, fun _ _ _ x y hx hy => by rw [smul_add, hx, hy, add_zero],
      fun _ _ _ x hx => by rw [smul_neg, hx, neg_zero]⟩
  refine app_eq_zero_of_finite_algebras r₂ ((hS.and (Sub.ker φ₁)).and (Sub.ker _)) hn r₂.self.1.1 φ₂
    (fun c hc => hp c ⟨m, j, hm, (hv κ c).symm.trans hc.2⟩ hc.1.2) (fun T _ _ _ x hx hi => ?_)
    ⟨⟨?_, h⟩, (hv T x).trans hx⟩
  · obtain ⟨i, hi⟩ := inf_tor hs hK hi ⟨m, j, hm, (hv T x).symm.trans hx.2⟩
    exact ht T x i hi hx.1.2
  · rw [← Hom.app_nsmul_id, ← hψ, Hom.comp_app, h, map_zero]
end FiniteAlgebraDimension
open FiniteAlgebraDimension in
theorem fact1_of_ordCalc (oc : OrdCalc) : VisibleKernelByPointsAndOrder := by
  intro k _ _ D w l κ _ _ s X Y₁ Y₂ ι ι₁ ι₂ φ₁ φ₂ hs hK l₁ l₂ q₁ q₂ hp ⟨j₁, hj⟩ T _ _ x hx
  have key : ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) (j : ℕ), Loc.Tor l ι j x →
      (AbS.Hom.app φ₁ _ x = 0 ↔ AbS.Hom.app φ₂ _ x = 0) := fun T _ _ x j h => by
    obtain ⟨d, o₁, o₂⟩ := hj (j₁ + j + 1) (by omega)
    exact fact_tor oc hs hK l₁ l₂ (by omega) hp o₁ o₂ ((tm.1 h).mono (by omega))
  exact ⟨fact_half hs hK q₁ (fun x h => (hp x h).1) (fun T _ _ x j h => (key T x j h).1) hx,
    fact_half hs hK q₂ (fun x h => (hp x h).2) (fun T _ _ x j h => (key T x j h).2) hx⟩
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.FiniteAlgebraDimension
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
  {κ : Type} [Field κ] {s : 𝓞 k →+* κ} {X Y : AbS κ D.g} {ι : D.O →+* End X}
  {T : Type} [CommRing T] [Algebra κ T] {n : ℕ} {e : D.O} {α β : Fin D.N → D.O}
instance finQ (w : FinitePlace₂ k) : Finite (𝓞 k ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
theorem q_pow (l : Loc D w) : ∃ f, 0 < f ∧ qw w = l.p ^ f := by
  have := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  have : CharP (𝓞 k ⧸ w.asIdeal) l.p := (CharP.charP_iff_prime_eq_zero l.prime).2 (by
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 l.p_mem)
  obtain ⟨f, -, hf⟩ := FiniteField.card (𝓞 k ⧸ w.asIdeal) l.p
  exact ⟨f, f.2, by rw [qw, Nat.card_eq_fintype_card, hf]⟩
theorem one_lt_q (l : Loc D w) : 1 < qw w := by
  obtain ⟨f, h, e⟩ := q_pow l
  rw [e]; exact Nat.one_lt_pow h.ne' l.prime.one_lt
theorem τ_onto (l : Loc D w) : Function.Surjective ((Ideal.Quotient.mk w.asIdeal).comp D.τ) := fun x => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, hz⟩ := l.τ_surj 1 x
  exact ⟨z, Ideal.Quotient.eq.2 (by simpa using hz)⟩
theorem q_exp (hs : l.LiesOverPlace₃ s) {m : ℕ} (h : ∀ z : D.Z, s (D.τ z) ^ l.p ^ m = s (D.τ z)) : ∃ j, l.p ^ m = qw w ^ j := by
  have := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have := Fintype.ofFinite (𝓞 k ⧸ w.asIdeal)
  obtain ⟨f, hf, hq⟩ := q_pow l
  have hc : Fintype.card (𝓞 k ⧸ w.asIdeal) = l.p ^ f := by rw [← hq, qw, Nat.card_eq_fintype_card]
  have h1 : ∀ x : 𝓞 k ⧸ w.asIdeal, x ^ l.p ^ (m % f) = x := fun x => by
    obtain ⟨z, rfl⟩ := τ_onto l x
    have : Ideal.Quotient.mk w.asIdeal (D.τ z) ^ l.p ^ m = Ideal.Quotient.mk w.asIdeal (D.τ z) := by
      rw [← map_pow, Ideal.Quotient.eq, ← s_zero l hs, map_sub, map_pow, h, sub_self]
    rwa [← Nat.div_add_mod m f, pow_add, pow_mul, pow_mul, ← hc, FiniteField.pow_card_pow] at this
  have hpos : 0 < l.p ^ (m % f) := pow_pos l.prime.pos _
  have h2 := (FiniteField.forall_pow_eq_one_iff (𝓞 k ⧸ w.asIdeal) (l.p ^ (m % f) - 1)).1 fun x => by
    have : x ^ l.p ^ (m % f) = x := Units.ext (by simpa using h1 x)
    rwa [← Nat.sub_add_cancel hpos, pow_succ, mul_eq_right] at this
  have h3 : l.p ^ (m % f) < l.p ^ f := Nat.pow_lt_pow_right l.prime.one_lt (Nat.mod_lt _ hf)
  have h4 := Nat.eq_zero_of_dvd_of_lt h2 (by rw [hc]; omega)
  refine ⟨m / f, ?_⟩
  rw [hq, ← pow_mul]
  conv_lhs => rw [← Nat.div_add_mod m f, pow_add, show l.p ^ (m % f) = 1 by omega, mul_one]
theorem EF.cen {j : ℕ} {x : X.P T} (h : EF ι e (GF l ι j) T x) (z : D.Z) : EF ι e (GF l ι j) T (ac ι T z x) :=
  ⟨GF.st j T _ _ h.1, by rw [← a_cen, h.2]⟩
theorem two_le {S : Fn X} {M : ℕ} {y₀ : X.P (Tr κ M)} (r : Rep X S (Tr κ M) y₀) {x : X.P T} (hx : S T x)
    (h0 : S T 0) (hne : x ≠ 0) : 2 ≤ M := by
  by_contra hM
  obtain ⟨h, rfl⟩ := r.ex hx
  obtain ⟨h', e⟩ := r.ex h0
  have : ∀ h : Tr κ M →ₐ[κ] T, h (rt κ M) = 0 := fun h => by
    rw [← pow_one (h _), show 1 = 1 - M + M by omega, pow_add, algHom_truncated_root_pow_eq_zero, mul_zero]
  exact hne (by rw [← e, tr_ext ((this h).trans (this h').symm)])
theorem exists_generators_fixed_torsion [IsAlgClosed κ] (oc : OrdCalc) (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) (u : Units l n e α β) (hn : 1 ≤ n) :
    ∃ (r : ℕ) (y : Fin r → X.P κ), r < D.N ∧ Nat.card {x : X.P κ // EF ι e (GF l ι 1) κ x} = qw w ^ r ∧
      (∀ i, EF ι e (GF l ι 1) κ (y i)) ∧
      ∀ x, EF ι e (GF l ι 1) κ x → ∃ c : Fin r → D.Z, x = ∑ i, ac ι κ (c i) (y i) := by
  obtain ⟨A, _, _, x₀, _, M, y₀, r₁, r₂, hc⟩ := struct oc hs hK u hn hn
  have hS := EF.sub (ι := ι) (GF.sub (l := l) (ι := ι) 1) e
  let : Module D.Z (X.P κ) := Module.compHom _ ((ac ι κ).comp (Subring.subtype _))
  let G : Submodule D.Z (X.P κ) := ⟨⟨⟨{x | EF ι e (GF l ι 1) κ x}, fun h h' => hS.add _ _ _ h h'⟩, hS.zero κ⟩,
    fun z _ h => EF.cen h z⟩
  have : Finite G := r₁.finite_pts
  have := w.isMaximal
  let := Ideal.Quotient.field w.asIdeal
  have := RingHom.ker_isMaximal_of_surjective _ (τ_onto l)
  obtain ⟨r, y, h1, h2⟩ := vec_basis (G := G) (RingHom.ker ((Ideal.Quotient.mk w.asIdeal).comp D.τ)) fun z hz x =>
    Subtype.ext ((tm.1 x.2.1).kill le_rfl (memPowerPairIdeal_of_mem_pow l (by simpa using Ideal.Quotient.eq_zero_iff_mem.1 hz)))
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective (τ_onto l)).toEquiv] at h1
  have h1' : Nat.card {x : X.P κ // EF ι e (GF l ι 1) κ x} = qw w ^ r := h1
  refine ⟨r, fun i => y i, ?_, h1', fun i => (y i).2, fun x hx => ?_⟩
  · obtain ⟨d, Dv, hD, -⟩ := id hK
    obtain ⟨v₀, hv, h3, h4, -⟩ := lie_line l hs hK hD hn u
    have h5 := lie_torsion_of_kottwitzCondition l hs hK hD v₀ h3
    have hM : 2 ≤ M := two_le r₂ (x := tv d v₀) ⟨⟨tm.2 ⟨by rw [act_tangentVector hD]; exact (congrArg _ h5.1).trans (map_zero _),
      by rw [← map_nsmul, h5.2, map_zero]⟩, by rw [act_tangentVector hD, h4]⟩, inf_tv d v₀⟩ ⟨hS.zero _, Inf.sub.zero _⟩
      (by rwa [Ne, map_eq_zero_iff _ (tangentVector_injective d)])
    rw [h1', one_mul] at hc
    refine (Nat.pow_lt_pow_iff_right (one_lt_q l)).1 ?_
    have : 0 < qw w ^ r := pow_pos (zero_lt_one.trans (one_lt_q l)) _
    nlinarith
  · obtain ⟨c, hc⟩ := h2 ⟨x, hx⟩
    exact ⟨c, (congrArg G.subtype hc).trans (map_sum _ _ _)⟩
theorem card_points_le_card_points_pow {j : ℕ} (hj : j ≤ n) [Finite {x : X.P κ // EF ι e (GF l ι j) κ x}]
    [Finite {x : X.P κ // EF ι e (GF l ι 1) κ x}] :
    Nat.card {x : X.P κ // EF ι e (GF l ι j) κ x} ≤ Nat.card {x : X.P κ // EF ι e (GF l ι 1) κ x} ^ j := by
  have hS := EF.sub (ι := ι) (GF.sub (l := l) (ι := ι) j) e
  let G : AddSubgroup (X.P κ) := ⟨⟨⟨{x | EF ι e (GF l ι j) κ x}, fun h h' => hS.add _ _ _ h h'⟩, hS.zero κ⟩,
    fun h => hS.neg _ _ h⟩
  have : Finite G := ‹Finite {x : X.P κ // EF ι e (GF l ι j) κ x}›
  let f : AddMonoid.End G := (AddMonoidHom.comp (ac ι κ l.b₀) G.subtype).codRestrict _ fun x => EF.cen x.2 l.b₀
  have hf : ∀ (i : ℕ) (x : G), ((f ^ i) x).1 = ac ι κ ((l.b₀ : D.O) ^ i) x.1 := fun i x => by
    induction i with
    | zero => rw [pow_zero, pow_zero]; exact (a_one (ac ι κ) x.1).symm
    | succ i ih => rw [pow_succ', pow_succ', a_mul, ← ih]; rfl
  obtain ⟨c, hc⟩ := p_eq l n
  calc _ ≤ Nat.card (AddMonoidHom.ker (f ^ j : AddMonoid.End G)) :=
        Nat.card_le_card_of_injective (fun x => ⟨⟨x.1, x.2⟩, Subtype.ext ((hf j _).trans x.2.1.1)⟩)
          fun x y e => Subtype.ext (congrArg (fun z : AddMonoidHom.ker (f ^ j : AddMonoid.End G) => z.1.1) e)
    _ ≤ _ := card_le_pow f j
    _ ≤ _ := Nat.pow_le_pow_left (Nat.card_le_card_of_injective (β := {x : X.P κ // EF ι e (GF l ι 1) κ x})
      (fun x : AddMonoidHom.ker f => ⟨x.1.1, by
        have h0 : ac ι κ l.b₀ x.1.1 = 0 := congrArg Subtype.val x.2
        have h1 := (tm.1 x.1.2.1).kill hj hc
        rw [a_sub, a_mul, h0, map_zero, a_nat, zero_sub, neg_eq_zero] at h1
        exact ⟨tm.2 ⟨by rw [pow_one, h0], by rw [pow_one, h1]⟩, x.1.2.2⟩⟩)
          fun x y h => Subtype.ext (Subtype.ext
            (congrArg (fun z : {x : X.P κ // EF ι e (GF l ι 1) κ x} => z.1) h))) j
theorem rep_ring_inj {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀)
    {T : Type} [CommRing T] (f f' : A →+* T) (hc : ∀ a, f' (algebraMap κ A a) = f (algebraMap κ A a))
    (e : spm f ≫ x₀.1 = spm f' ≫ x₀.1) : f = f' := by
  let := (f.comp (algebraMap κ A)).toAlgebra
  exact congrArg AlgHom.toRingHom (r.inj (h := ⟨f, fun _ => rfl⟩) (h' := ⟨f', hc⟩) (Subtype.ext e))
theorem ex_frob (hs : l.LiesOverPlace₃ s) (a : ℕ) (T : Type) [CommRing T] [Algebra κ T] :
    ∃ σ' : T →+* T, ∀ y, σ' y = y ^ qw w ^ a := by
  rcases subsingleton_or_nontrivial T with h | h
  · exact ⟨RingHom.id T, fun _ => Subsingleton.elim _ _⟩
  · have := charP l hs
    have := charP_of_injective_algebraMap (algebraMap κ T).injective l.p
    have := Fact.mk l.prime
    obtain ⟨f, -, hf⟩ := q_pow l
    exact ⟨iterateFrobenius T l.p (f * a), fun y => by rw [iterateFrobenius_def, hf, pow_mul]⟩
variable {σ : κ →+* κ} {gA : Y.A ⟶ X.A} {Q : ℕ} {F : Hom X Y}
theorem frob_iff (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (h : ∀ y, σ' y = y ^ Q) (x : X.P T) :
    Hom.app F _ x = 0 ↔ spm σ' ≫ x.1 = spm σ' ≫ (0 : X.P T).1 := by
  rw [← hF T σ' x h, ← hF T σ' 0 h, map_zero]
  refine ⟨fun e => by rw [e], fun e => Subtype.ext (bc.pb.hom_ext e ?_)⟩
  rw [(Hom.app F _ x).2, (0 : Y.P T).2]
theorem frob_rep (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (hσ : ∀ y, σ' y = y ^ Q)
    {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀) {ε : A →ₐ[κ] κ}
    (hε : P.map X ε x₀ = 0) (h : A →ₐ[κ] T) :
    Hom.app F _ (P.map X h x₀) = 0 ↔ ∀ u, ε u = 0 → h u ^ Q = 0 := by
  have h0 : P.map X ((Algebra.ofId κ T).comp ε) x₀ = 0 := by rw [← map_map, hε, map_zero]
  have hh : ∀ h : A →ₐ[κ] T, spm σ' ≫ (P.map X h x₀).1 = spm (σ'.comp h.toRingHom) ≫ x₀.1 := fun h => by
    change spm σ' ≫ spm h.toRingHom ≫ x₀.1 = _
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  rw [frob_iff bc hF hσ, ← h0, hh, hh]
  constructor
  · intro e u hu
    have := DFunLike.congr_fun (rep_ring_inj r _ _ (by simp) e) u
    rw [← hσ]
    simpa [hu] using this
  · intro H
    congr 2
    ext u
    have := H (u - algebraMap κ A (ε u)) (by simp)
    rw [← hσ, map_sub, map_sub, sub_eq_zero, AlgHom.commutes] at this
    exact this
end FiniteAlgebraDimension
open FiniteAlgebraDimension AbS in
theorem frobOrd_of_ordCalc (oc : OrdCalc) : FrobOrd := by
  intro k _ _ D w l κ _ _ s σ a X X' gA ι F hs hK _ bc hF j hj
  obtain ⟨e, α, β, u⟩ := exists_units l (j + 1)
  obtain ⟨A, _, _, x₀, _, M, y₀, r₁, r₂, hc⟩ := struct oc hs hK u (by omega) j.le_succ
  obtain ⟨A', _, _, x₀', _, -, -, r₁', -⟩ := struct oc hs hK u (by omega) (j := 1) (by omega)
  obtain ⟨r, -, hr, h1, -⟩ := exists_generators_fixed_torsion oc hs hK u (by omega)
  have := r₁.finite_pts
  have := r₁'.finite_pts
  have hq := one_lt_q l
  have hM : qw w ^ a ≤ M := by
    have h2 := card_points_le_card_points_pow (l := l) (ι := ι) (e := e) j.le_succ
    rw [h1, ← pow_mul] at h2
    have h3 : qw w ^ (r * j) * qw w ^ a ≤ qw w ^ (r * j) * M := by
      refine le_trans ?_ (hc ▸ Nat.mul_le_mul_right M h2)
      rw [← pow_add]
      exact Nat.pow_le_pow_right hq.le (by nlinarith)
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)
  have hS := EF.sub (ι := ι) (GF.sub (l := l) (ι := ι) j) e
  obtain ⟨ε, hε⟩ := r₁.ex (hS.zero κ)
  obtain ⟨ε', hε'⟩ := r₂.ex (T := κ) (x := 0) ⟨hS.zero κ, Inf.sub.zero κ⟩
  let π : Tr κ M →ₐ[κ] Tr κ (qw w ^ a) := ev M (rt κ _) (pow_eq_zero_of_le hM (truncated_root_pow_eq_zero _))
  have r₃ := r₂.quot π (fun u => by
    obtain ⟨P, rfl⟩ := tr_surj u
    exact ⟨Polynomial.aeval (rt κ M) P, by rw [← Polynomial.aeval_algHom_apply, lift_truncated_root]⟩)
    (fun T _ _ x => Hom.app F _ x = 0) fun T _ _ h => by
      obtain ⟨σ', hσ⟩ := ex_frob (κ := κ) hs a T
      rw [frob_rep bc hF hσ r₂ hε']
      refine ⟨fun H => ⟨ev _ (h (rt κ M)) (H _ (IsNilpotent.eq_zero ⟨M, algHom_truncated_root_pow_eq_zero ε'⟩)), tr_ext (by simp [π])⟩, ?_⟩
      rintro ⟨h', rfl⟩ v hv
      obtain ⟨c, rfl⟩ := tr_ker ε' v hv
      rw [map_mul, mul_pow, AlgHom.comp_apply, lift_truncated_root, algHom_truncated_root_pow_eq_zero, zero_mul]
  have r₄ : Rep X (EF ι e (KernelPrimaryTorsion l ι F j)) _ _ := r₃.congr fun T _ _ x =>
    ⟨fun h => ⟨⟨h.2, h.1.1.1⟩, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.2, h.2⟩, by
      obtain ⟨σ', hσ⟩ := ex_frob (κ := κ) hs a T
      obtain ⟨v, rfl⟩ := r₁.ex (x := x) ⟨h.1.2, h.2⟩
      exact (r₁.inf_iff hε v).2 fun t ht => ⟨_, (frob_rep bc hF hσ r₁ hε v).1 h.1.1 t ht⟩⟩, h.1.1⟩⟩
  have := (u.mu (torsion_kernel_subfunctor F j) (fun T _ _ b x hx => ⟨?_, GF.st j T b x hx.2⟩)
    fun T _ _ x hx => (tm.1 hx.2).mono j.le_succ).ord r₄.ord
  · rwa [finrank_Tr, ← pow_mul] at this
  · obtain ⟨σ', hσ⟩ := ex_frob (κ := κ) hs a T
    have h := (frob_iff bc hF hσ x).1 hx.1
    rw [frob_iff bc hF hσ, ← map_zero (ac ι T b)]
    change spm σ' ≫ x.1 ≫ _ = spm σ' ≫ (0 : X.P T).1 ≫ _
    rw [← Category.assoc, h, Category.assoc]
end UnitaryShimuraModels
end
end
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.FiniteAlgebraDimension
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w}
  {κ : Type} [Field κ] {s : 𝓞 k →+* κ} {X : AbS κ D.g} {ι : D.O →+* End X}
  {T : Type} [CommRing T] [Algebra κ T] {n : ℕ} {e : D.O} {α β : Fin D.N → D.O}
  {d : X.Lie} {Dv : D.O →+* Module.End κ d.V}
theorem tens {V : Type} [AddCommGroup V] [Module κ V] (A B : V →ₗ[κ] V) (v₀ : V) (lam : V →ₗ[κ] κ) (h0 : lam v₀ = 1)
    (h : ∀ v, A v = 0 → B v = v → ∃ c : κ, v = c • v₀) (ξ : T ⊗[κ] V) (hA : A.lTensor T ξ = 0)
    (hB : B.lTensor T ξ = ξ) : ξ = TensorProduct.rid κ T (lam.lTensor T ξ) ⊗ₜ v₀ := by
  let Φ : V →ₗ[κ] V × V := A.prod (B - LinearMap.id)
  obtain ⟨Ψ₀, h₀⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_extend Ψ₀
  let G : V →ₗ[κ] V := LinearMap.id - lam.smulRight v₀
  have hG : G = (G ∘ₗ Ψ ∘ₗ LinearMap.inl κ V V) ∘ₗ A + (G ∘ₗ Ψ ∘ₗ LinearMap.inr κ V V) ∘ₗ (B - LinearMap.id) := by
    ext v
    have h1 : Φ (Ψ (Φ v)) = Φ v := by
      have := DFunLike.congr_fun hΨ ⟨Φ v, v, rfl⟩
      change Ψ (Φ v) = _ at this
      rw [this]
      exact congrArg Subtype.val (DFunLike.congr_fun h₀ ⟨Φ v, v, rfl⟩)
    have h2 : Φ (v - Ψ (Φ v)) = 0 := by rw [map_sub, h1, sub_self]
    obtain ⟨c, hc⟩ := h _ (congrArg Prod.fst h2) (sub_eq_zero.1 (congrArg Prod.snd h2))
    have h3 : G (v - Ψ (Φ v)) = 0 := by rw [hc]; simp [G, h0]
    rw [map_sub, sub_eq_zero] at h3
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ← map_add]
    rw [h3]; simp [Φ]
  have h1 : G.lTensor T ξ = 0 := by
    rw [hG]; simp [LinearMap.lTensor_comp, hA, hB]
  have h2 : ∀ ξ : T ⊗[κ] V, G.lTensor T ξ = ξ - TensorProduct.rid κ T (lam.lTensor T ξ) ⊗ₜ v₀ := fun ξ => by
    induction ξ with
    | zero => simp
    | tmul a v => simp [G, TensorProduct.tmul_sub, TensorProduct.smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]; abel
  rwa [h2, sub_eq_zero] at h1
theorem aeval_eps (R : κ[X]) : (aeval (DualNumber.eps : DualNumber κ) R).fst = R.coeff 0 ∧
    (aeval (DualNumber.eps : DualNumber κ) R).snd = R.coeff 1 := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
  | monomial n a =>
    rcases n with _ | _ | n <;>
      simp [aeval_monomial, TrivSqZeroExt.algebraMap_eq_inl, coeff_monomial, pow_succ, mul_assoc]
theorem eps_pow {M : ℕ} (h : 2 ≤ M) (a : κ) : (algebraMap κ (DualNumber κ) a * DualNumber.eps) ^ M = 0 :=
  pow_eq_zero_of_le h (by rw [mul_pow, pow_two DualNumber.eps, DualNumber.eps_mul_eps, mul_zero])
theorem sc_eps (a : κ) : sc a (algebraMap κ (DualNumber κ) 1 * DualNumber.eps) = algebraMap κ _ a * DualNumber.eps :=
  TrivSqZeroExt.ext (by simp [sc]) (by simp [sc, TrivSqZeroExt.algebraMap_eq_inl])
theorem low {i : ℕ} (δ : Tr κ (i + 1) →ₐ[κ] DualNumber κ) (hδ : δ (rt κ _) = DualNumber.eps) (Q : κ[X]) (a : κ)
    (t : Tr κ (i + 1)) (ht : δ t = algebraMap κ _ a * DualNumber.eps) :
    aeval t (Polynomial.X ^ i * Q) = aeval (rt κ (i + 1)) (C (a ^ i * Q.coeff 0) * Polynomial.X ^ i) := by
  obtain ⟨R, rfl⟩ := tr_surj t
  rw [← aeval_algHom_apply, hδ] at ht
  have h0 := (aeval_eps R).1
  have h1 := (aeval_eps R).2
  rw [ht] at h0 h1
  simp [TrivSqZeroExt.algebraMap_eq_inl] at h0 h1
  obtain ⟨S, rfl⟩ := X_dvd_iff.2 h0.symm
  have h2 : S.coeff 0 = a := by simpa using h1.symm
  rw [← aeval_comp, ← sub_eq_zero, ← map_sub, tr_zero]
  have : (Polynomial.X ^ i * Q).comp (Polynomial.X * S) - C (a ^ i * Q.coeff 0) * Polynomial.X ^ i =
      Polynomial.X ^ i * (S ^ i * Q.comp (Polynomial.X * S) - C (a ^ i * Q.coeff 0)) := by
    simp only [mul_comp, pow_comp, X_comp]; ring
  rw [this, pow_succ]
  refine mul_dvd_mul_left _ (X_dvd_iff.2 ?_)
  simp [coeff_zero_eq_eval_zero, eval_comp, ← h2]
theorem low_inj {i : ℕ} {a b c : κ} (h : aeval (rt κ (i + 1)) (C a * Polynomial.X ^ i) =
    aeval (rt κ (i + 1)) (C b * Polynomial.X ^ i) + aeval (rt κ (i + 1)) (C c * Polynomial.X ^ i)) : a = b + c := by
  rw [← map_add, ← sub_eq_zero, ← map_sub, tr_zero, X_pow_dvd_iff] at h
  simpa [sub_eq_zero] using h i i.lt_succ_self

structure Prim (s : 𝓞 k →+* κ) (ι : D.O →+* End X) (E : Fn X)
    (f : ∀ (T : Type) [CommRing T] [Algebra κ T], X.P T → T) : Prop where
  add : ∀ (T : Type) [CommRing T] [Algebra κ T] (x y : X.P T), E T x → E T y → f T (x + y) = f T x + f T y
  nat : ∀ (T T' : Type) [CommRing T] [Algebra κ T] [CommRing T'] [Algebra κ T'] (h : T →ₐ[κ] T') (x : X.P T),
    E T x → f T' (P.map X h x) = h (f T x)
  lin : ∀ (T : Type) [CommRing T] [Algebra κ T] (z : D.Z) (x : X.P T), E T x → f T (ac ι T z x) = s (D.τ z) • f T x
  strict : ∀ x : X.P (DualNumber κ), E _ x → P.map X (TrivSqZeroExt.fstHom κ κ κ) x = 0 → f _ x = 0
variable {f : ∀ (T : Type) [CommRing T] [Algebra κ T], X.P T → T}
theorem Prim.loc [IsAlgClosed κ] (hs : l.LiesOverPlace₃ s) (hK : KottwitzCondition₂ D s X ι) (hf : Prim s ι (EF ι e (GF l ι 1)) f) {M : ℕ}
    {y₀ : X.P (Tr κ M)} (r : Rep X (fun T _ _ x => EF ι e (GF l ι 1) T x ∧ Inf T x) (Tr κ M) y₀) (R : κ[X])
    (hR : aeval (rt κ M) R = f _ y₀) (hc : ∀ j, qw w ^ (j + 1) < M → R.coeff (qw w ^ (j + 1)) = 0) : f _ y₀ = 0 := by
  obtain ⟨d, Dv, hD, -⟩ := id hK
  have hS := (EF.sub (ι := ι) (GF.sub (l := l) (ι := ι) 1) e).and Inf.sub
  have hv : ∀ (T : Type) [CommRing T] [Algebra κ T] (h : Tr κ M →ₐ[κ] T),
      f T (P.map X h y₀) = aeval (h (rt κ M)) R := fun T _ _ h => by
    rw [hf.nat _ _ _ _ r.self.1, ← hR, aeval_algHom_apply]
  rw [← hR, tr_zero, X_pow_dvd_iff]
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  by_contra hne
  obtain ⟨Q, rfl⟩ : Polynomial.X ^ i ∣ R := X_pow_dvd_iff.2 fun j hj => ih j hj (hj.trans hi)
  have hQ : Q.coeff 0 ≠ 0 := by simpa [coeff_X_pow_mul'] using hne
  obtain ⟨ε, hε⟩ := r.ex (hS.zero κ)
  have hε0 : ε (rt κ M) = 0 := IsNilpotent.eq_zero ⟨M, algHom_truncated_root_pow_eq_zero ε⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    have h1 := hf.add κ 0 0 (hS.zero κ).1 (hS.zero κ).1
    rw [add_zero, left_eq_add, ← hε, hv, hε0] at h1
    exact hQ (by simpa [← coeff_zero_eq_eval_zero] using h1)
  have hM : 2 ≤ M := by omega
  let pe := fun a : κ => P.map X (ev M _ (eps_pow hM a)) y₀
  have h0 : P.map X (TrivSqZeroExt.fstHom κ κ κ) (pe 1) = 0 := by
    rw [map_map, ← hε]; congr 2; exact tr_ext (by simp [hε0])
  obtain ⟨v, hv1⟩ := (exists_tv_eq_iff_map_fst_eq_zero d _).2 h0
  have hpe : ∀ a, pe a = tv d (a • v) := fun a => by
    rw [tangentVector_smul, hv1]
    refine Eq.trans (congrArg (fun h => P.map X h y₀) (tr_ext ?_)) (map_map _ _ _).symm
    rw [AlgHom.comp_apply, lift_truncated_root, lift_truncated_root, sc_eps]
  have hi1 : i ≠ 1 := by
    rintro rfl
    have h1 := hf.strict _ (r.mem _).1 h0
    rw [hv, lift_truncated_root, map_one, one_mul] at h1
    have h2 := (aeval_eps (Polynomial.X ^ 1 * Q)).2
    rw [h1] at h2
    exact hne h2.symm
  let δ : Tr κ (i + 1) →ₐ[κ] DualNumber κ := ev _ _ (eps_pow (by omega) 1)
  have hδ : δ (rt κ _) = DualNumber.eps := by simp [δ]
  have key : ∀ (a : κ) (x : X.P (Tr κ (i + 1))), (EF ι e (GF l ι 1) _ x ∧ Inf _ x) → P.map X δ x = tv d (a • v) →
      f _ x = aeval (rt κ (i + 1)) (C (a ^ i * Q.coeff 0) * Polynomial.X ^ i) := fun a x hx h => by
    obtain ⟨u, rfl⟩ := r.ex hx
    rw [← hpe, map_map] at h
    rw [hv]
    exact low δ hδ Q a _ ((DFunLike.congr_fun (r.inj h) _).trans (lift_truncated_root _ _ _))
  have ex : ∀ a : κ, ∃ x : X.P (Tr κ (i + 1)), (EF ι e (GF l ι 1) _ x ∧ Inf _ x) ∧ P.map X δ x = tv d (a • v) :=
    fun a => ⟨_, r.mem (ev M (algebraMap κ _ a * rt κ (i + 1)) (by
      rw [mul_pow, pow_eq_zero_of_le hi (truncated_root_pow_eq_zero _), mul_zero])), by
        rw [← hpe, map_map]; congr 2; exact tr_ext (by
          rw [AlgHom.comp_apply, lift_truncated_root, lift_truncated_root, map_mul, AlgHom.commutes, hδ])⟩
  have := charP l hs
  have := Fact.mk l.prime
  obtain ⟨m, rfl⟩ := pow_of_add (κ := κ) l.p i hi0 fun a b => by
    obtain ⟨x, hx, ex⟩ := ex a
    obtain ⟨y, hy, ey⟩ := ‹∀ a : κ, ∃ x : X.P (Tr κ (i + 1)), _› b
    have h1 := hf.add _ x y hx.1 hy.1
    rw [key a x hx ex, key b y hy ey, key (a + b) _ (hS.add _ _ _ hx hy) (by rw [map_add, ex, ey, add_smul, map_add])] at h1
    exact mul_right_cancel₀ hQ (by rw [low_inj h1, add_mul])
  obtain ⟨j, hj⟩ := q_exp hs (m := m) fun z => by
    obtain ⟨x, hx, ex⟩ := ex 1
    have hπ : Dv l.π v = 0 := tangentVector_injective d (by
      have := pi_pow (tm.1 (r.mem (ev M _ (eps_pow hM (1 : κ)))).1.1)
      rw [← act_tangentVector hD, hv1, map_zero, ← this, pow_one])
    have h1 := hf.lin _ z x hx.1
    rw [key 1 x hx ex, key (s (D.τ z)) _ ⟨EF.cen hx.1 z, hx.2.app _⟩ (by
      rw [← (kottwitz_ker_lie_action_scalar_and_finrank l hs hK hD).1 v hπ z, ← act_tangentVector hD, ← one_smul κ v, ← ex]; exact (app_map _ _ _).symm),
      ← map_smul, ← smul_mul_assoc, smul_C] at h1
    have h2 := low_inj (b := s (D.τ z) • (1 ^ l.p ^ m * Q.coeff 0)) (c := 0) (h1.trans (by rw [C_0, zero_mul, map_zero (aeval _), add_zero]))
    rw [one_pow, one_mul, add_zero, smul_eq_mul] at h2
    exact mul_right_cancel₀ hQ h2
  rw [hj] at hi hi1 hne hc
  rcases j with _ | j
  · exact hi1 (pow_zero _)
  · exact hne (hc j hi)
theorem Prim.zero [IsAlgClosed κ] (hf : Prim s ι (EF ι e (GF l ι 1)) f) {A B : Type} [CommRing A] [Algebra κ A]
    [Module.Finite κ A] [CommRing B] [Algebra κ B] {x₀ : X.P A} {y₀ : X.P B} (r₁ : Rep X (EF ι e (GF l ι 1)) A x₀)
    (r : Rep X (fun T _ _ x => EF ι e (GF l ι 1) T x ∧ Inf T x) B y₀) (h1 : f _ y₀ = 0)
    (h2 : ∀ c, EF ι e (GF l ι 1) κ c → f κ c = 0) {x : X.P T} (hx : EF ι e (GF l ι 1) T x) : f T x = 0 := by
  obtain ⟨h, rfl⟩ := r₁.ex hx
  rw [hf.nat _ _ _ _ r₁.self, r₁.lg (EF.sub (GF.sub 1) e) (f A x₀) fun T _ _ _ h c x hc hx hi e => by
    obtain ⟨v, rfl⟩ := r.ex (x := x) ⟨hx, hi⟩
    rw [← hf.nat _ _ _ _ r₁.self, e, hf.add _ _ _ (r₁.nat hc _) hx, hf.nat _ _ _ _ hc, h2 c hc,
      hf.nat _ _ _ _ r.self.1, h1, map_zero, map_zero, add_zero], map_zero]
def fz (z : TorsionToLieAdditiveMap l ι d Dv) (lam : d.V →ₗ[κ] κ) (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) : T :=
  TensorProduct.rid κ T (lam.lTensor T (z.z T x))
theorem z_zero (z : TorsionToLieAdditiveMap l ι d Dv) : z.z T 0 = 0 := by
  have := z.add T 0 0 ((GF.sub 1).zero T) ((GF.sub 1).zero T)
  rwa [add_zero, left_eq_add] at this
section
variable {v₀ : d.V} {lam : d.V →ₗ[κ] κ} (h0 : lam v₀ = 1) (h : ∀ v, Dv l.π v = 0 → Dv e v = v → ∃ c : κ, v = c • v₀)
include h0 h
theorem z_eq (z : TorsionToLieAdditiveMap l ι d Dv) {x : X.P T} (hx : EF ι e (GF l ι 1) T x) : z.z T x = fz z lam T x ⊗ₜ v₀ := by
  refine tens (Dv l.π) (Dv e) v₀ lam h0 h _ ?_ ?_
  · have := pi_pow (tm.1 hx.1)
    rw [pow_one] at this
    rw [← z.lin T _ _ hx.1, ← z_zero z, ← this]; rfl
  · rw [← z.lin T _ _ hx.1]; exact congrArg _ hx.2
theorem fz_prim (hv : ∀ z : D.Z, Dv z v₀ = s (D.τ z) • v₀) (z : TorsionToLieAdditiveMap l ι d Dv) :
    Prim s ι (EF ι e (GF l ι 1)) (fz z lam) where
  add T _ _ x y hx hy := by rw [fz, z.add T x y hx.1 hy.1, map_add, map_add]; rfl
  nat T T' _ _ _ _ u x hx := by rw [fz, z.nat T T' u x hx.1, z_eq h0 h z hx]; simp [h0]
  lin T _ _ c x hx := by
    rw [fz, show z.z T (ac ι T c x) = _ from z.lin T c x hx.1, z_eq h0 h z hx]; simp [h0, hv]
  strict x hx h := by rw [fz, z.strict x hx.1 h, map_zero, map_zero]
theorem z_van (u : Units l n e α β) (hn : 1 ≤ n) (z : TorsionToLieAdditiveMap l ι d Dv)
    (H : ∀ x, EF ι e (GF l ι 1) T x → fz z lam T x = 0) {x : X.P T} (hx : Loc.Tor l ι 1 x) : z.z T x = 0 := by
  have mu := u.muG (ι := ι) hn
  rw [← mu.hs T x hx]
  refine (Finset.sum_induction _ (fun y => Loc.Tor l ι 1 y ∧ z.z T y = 0) (fun a b ha hb =>
    ⟨(GF.sub 1).add T _ _ ha.1 hb.1, by rw [z.add T a b ha.1 hb.1, ha.2, hb.2, add_zero]⟩)
    ⟨(GF.sub 1).zero T, z_zero z⟩ fun a _ => ?_).2
  have := mu.hα T x hx a
  exact ⟨GF.st 1 T _ _ this.1, by rw [z.lin T _ _ this.1, z_eq h0 h z this, H _ this]; simp⟩
end
def linearCombinationMap₂ {N : ℕ} (c : Fin N → κ) (z : Fin N → TorsionToLieAdditiveMap l ι d Dv) : TorsionToLieAdditiveMap l ι d Dv where
  z T _ _ x := ∑ j, c j • (z j).z T x
  add T _ _ x y hx hy := by simp only [fun j => (z j).add T x y hx hy, smul_add, Finset.sum_add_distrib]
  nat T T' _ _ _ _ h x hx := by simp only [fun j => (z j).nat T T' h x hx, map_sum, map_smul]
  lin T _ _ b x hx := by simp only [fun j => (z j).lin T b x hx, map_sum, map_smul]
  strict x hx h := by simp only [fun j => (z j).strict x hx h, smul_zero, Finset.sum_const_zero]
theorem fz_zsum_eq_sum_smul {N : ℕ} (c : Fin N → κ) (z : Fin N → TorsionToLieAdditiveMap l ι d Dv) (lam : d.V →ₗ[κ] κ) (x : X.P T) :
    fz (linearCombinationMap₂ c z) lam T x = ∑ j, c j • fz (z j) lam T x := by simp only [fz, linearCombinationMap₂, map_sum, map_smul]
end FiniteAlgebraDimension
open FiniteAlgebraDimension AbS in
theorem zDim_of_ordCalc (oc : OrdCalc) : TorsionToLieMapDimensionBound := by
  intro k _ _ D w l κ _ _ s X ι d Dv hs hK hD
  obtain ⟨e, α, β, u⟩ := exists_units l 1
  obtain ⟨A, _, _, x₀, _, M, y₀, r₁, r₂, hc⟩ := struct oc hs hK u le_rfl le_rfl
  obtain ⟨r, y, hr, h1, hy, hsp⟩ := exists_generators_fixed_torsion oc hs hK u le_rfl
  obtain ⟨v₀, hv0, hv1, -, hv⟩ := lie_line l hs hK hD le_rfl u
  obtain ⟨lam, h0⟩ := Module.Projective.exists_dual_eq_one κ hv0
  have pr := fz_prim (s := s) (ι := ι) h0 hv ((kottwitz_ker_lie_action_scalar_and_finrank l hs hK hD).1 v₀ hv1)
  have hq := one_lt_q l
  have hM : M = qw w ^ (D.N - r) := by
    rw [h1, one_mul, ← Nat.add_sub_cancel' hr.le, pow_add] at hc
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hc
  have hG : Nat.card {x : X.P κ // Loc.Tor l ι 1 x} = qw w ^ (r * D.N) := by
    rw [pow_mul, ← h1]; exact (u.muG le_rfl).card
  have hS := EF.sub (ι := ι) (GF.sub (l := l) (ι := ι) 1) e
  refine ⟨fun z => ?_, ?_, fun hc z hz T _ _ x hx => ?_⟩
  · choose R hR using fun j => tr_surj (fz (z j) lam _ y₀)
    let L : (Fin D.N → κ) →ₗ[κ] (Fin r ⊕ Fin (D.N - r - 1) → κ) := LinearMap.pi fun i => Fintype.linearCombination κ
      fun j => Sum.elim (fun i => fz (z j) lam κ (y i)) (fun i : Fin (D.N - r - 1) => (R j).coeff (qw w ^ ((i : ℕ) + 1))) i
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by
      simp; omega))
    refine ⟨c, hc0, fun T _ _ x hx => z_van h0 hv u le_rfl (linearCombinationMap₂ c z) (fun x hx => ?_) hx⟩
    have p := pr (linearCombinationMap₂ c z)
    refine p.zero r₁ r₂ (p.loc hs hK r₂ (∑ j, c j • R j) (by simp only [map_sum, map_smul, hR, fz_zsum_eq_sum_smul])
      fun j hj => ?_) (fun x hx => ?_) hx
    · rw [hM, Nat.pow_lt_pow_iff_right hq] at hj
      simpa [L, Fintype.linearCombination_apply] using congrFun hc (Sum.inr ⟨j, by omega⟩)
    · obtain ⟨a, rfl⟩ := hsp x hx
      refine (Finset.sum_induction _ (fun y => EF ι e (GF l ι 1) κ y ∧ fz (linearCombinationMap₂ c z) lam κ y = 0) (fun a b ha hb =>
        ⟨hS.add κ _ _ ha.1 hb.1, by rw [p.add κ a b ha.1 hb.1, ha.2, hb.2, add_zero]⟩)
        ⟨hS.zero κ, by rw [fz, z_zero, map_zero, map_zero]⟩ fun i _ => ⟨EF.cen (hy i) _, ?_⟩).2
      have : fz (linearCombinationMap₂ c z) lam κ (y i) = 0 := by
        simpa [L, Fintype.linearCombination_apply, fz_zsum_eq_sum_smul] using congrFun hc (Sum.inl i)
      rw [p.lin κ _ _ (hy i), this, smul_zero]
  · rw [hG]
    exact Nat.pow_lt_pow_right hq (by nlinarith)
  · rw [hG, Nat.pow_right_inj hq, mul_comm] at hc
    have hr' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (N_ne D)) hc
    obtain ⟨R, hR⟩ := tr_surj (fz z lam _ y₀)
    refine z_van h0 hv u le_rfl z (fun x hx => (pr z).zero r₁ r₂ ((pr z).loc hs hK r₂ R hR fun j hj => ?_)
      (fun c hc => by rw [fz, hz c hc.1, map_zero, map_zero]) hx) hx
    rw [hM, Nat.pow_lt_pow_iff_right hq] at hj
    omega
end UnitaryShimuraModels
end
end
section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField Polynomial
noncomputable section
namespace UnitaryShimuraModels
namespace ResidueFieldValuationLemmas
open AbS IntegralClosureCorrespondence

theorem p_zero (c : Ctx) : ((c.l.p : ℕ) : c.κ) = 0 := by
  have h1 := c.ov _ c.l.p_mem
  have h2 := (residue_eq_zero_iff (R := c.𝒪) _).2 h1
  simpa using h2

theorem alg_res (c : Ctx) [Fact c.l.p.Prime] [Algebra (ZMod c.l.p) c.κ] (x : c.κ) :
    IsAlgebraic (ZMod c.l.p) x := by
  obtain ⟨y, rfl⟩ := residue_surjective x
  have hz : IsAlgebraic ℤ (y : c.Ω) := (IsFractionRing.isAlgebraic_iff ℤ ℚ c.Ω).2 (c.alg y)
  obtain ⟨P, hP0, hP⟩ := hz
  have hc0 : P.content ≠ 0 := by simpa [content_eq_zero_iff] using hP0
  have hQ : aeval (y : c.Ω) P.primPart = 0 := by
    have h1 := hP
    rw [P.eq_C_content_mul_primPart, map_mul, aeval_C] at h1
    refine (mul_eq_zero.1 h1).resolve_left ?_
    simpa using hc0
  have hQy : P.primPart.eval₂ (Int.castRingHom c.𝒪) y = 0 := by
    apply Subtype.ext
    have e := hom_eval₂ P.primPart (Int.castRingHom c.𝒪) c.𝒪.subtype y
    have e2 : c.𝒪.subtype.comp (Int.castRingHom c.𝒪) = algebraMap ℤ c.Ω := RingHom.ext_int _ _
    rw [e2] at e
    exact e.trans (by rw [← aeval_def]; exact hQ)
  refine ⟨P.primPart.map (Int.castRingHom (ZMod c.l.p)), fun h0 => ?_, ?_⟩
  · have hd : (C (c.l.p : ℤ) : ℤ[X]) ∣ P.primPart := by
      rw [C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (fun q => coeff q i) h0
      simp only [coeff_map, coeff_zero, eq_intCast] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this
    have hu := P.isPrimitive_primPart _ hd
    have := Int.isUnit_iff.1 hu
    have h2 := (Fact.out : c.l.p.Prime).two_le
    omega
  · rw [aeval_def, eval₂_map]
    have e2 : (algebraMap (ZMod c.l.p) c.κ).comp (Int.castRingHom (ZMod c.l.p)) =
      (residue c.𝒪).comp (Int.castRingHom c.𝒪) := RingHom.ext_int _ _
    rw [e2, ← hom_eval₂, hQy, map_zero]

theorem exists_aff {R κ : Type} [CommRing R] [Field κ] {X : SmallScheme₄} (f : X ⟶ Sp R) [LocallyOfFiniteType f]
    (z : Sp κ ⟶ X) (ρ : R →+* κ) (hz : z ≫ f = spm ρ) :
    ∃ (A : Type) (_ : CommRing A) (ψ : R →+* A) (φ : A →+* κ) (e : Sp A ⟶ X),
      ψ.FiniteType ∧ φ.comp ψ = ρ ∧ spm φ ≫ e = z := by
  obtain ⟨x₀⟩ : Nonempty ↥(Sp κ) := inferInstance
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := z x₀) (U := ⊤) trivial
  have hsub : Set.range z ⊆ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    rintro _ ⟨x, rfl⟩
    have : x = x₀ := Subsingleton.elim _ _
    rw [this]; exact hxU
  let g : Sp κ ⟶ Spec Γ(X, U) := IsOpenImmersion.lift hU.fromSpec z hsub
  have hg : g ≫ hU.fromSpec = z := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Γ(X, U), inferInstance, (Spec.preimage (hU.fromSpec ≫ f)).hom, (Spec.preimage g).hom,
    hU.fromSpec, ?_, ?_, ?_⟩
  · have : LocallyOfFiniteType (Spec.map (Spec.preimage (hU.fromSpec ≫ f))) := by
      rw [Spec.map_preimage]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  · have h : Spec.preimage (hU.fromSpec ≫ f) ≫ Spec.preimage g = CommRingCat.ofHom ρ := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, ← Category.assoc, hg, hz]
    exact congrArg CommRingCat.Hom.hom h
  · show Spec.map (CommRingCat.ofHom (Spec.preimage g).hom) ≫ hU.fromSpec = z
    rw [CommRingCat.ofHom_hom, Spec.map_preimage, hg]

theorem fix_core (c : Ctx) {R A : Type} [CommRing R] [CommRing A] (ρ : R →+* c.κ) (ψ : R →+* A) (φ : A →+* c.κ)
    (hψ : ψ.FiniteType) (hρ : φ.comp ψ = ρ) (hfin : (Set.range ρ).Finite) :
    ∃ (r : ℕ) (σ : c.κ →+* c.κ), 0 < r ∧ (∀ x, σ x = x ^ qw c.w ^ r) ∧ σ.comp φ = φ := by
  have hp := c.l.prime
  haveI : Fact c.l.p.Prime := ⟨hp⟩
  haveI : CharP c.κ c.l.p := (CharP.charP_iff_prime_eq_zero hp).2 (p_zero c)
  letI : Algebra (ZMod c.l.p) c.κ := ZMod.algebra _ _
  letI := ψ.toAlgebra
  haveI : Algebra.FiniteType R A := hψ
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra R A).FG)
  obtain ⟨S, hS⟩ : ∃ S : Set c.κ, S = Set.range ρ ∪ φ '' (t : Set A) := ⟨_, rfl⟩
  have hSf : S.Finite := hS ▸ hfin.union (t.finite_toSet.image _)
  haveI : Finite S := hSf
  obtain ⟨L, hL⟩ : ∃ L, L = IntermediateField.adjoin (ZMod c.l.p) S := ⟨_, rfl⟩
  haveI : FiniteDimensional (ZMod c.l.p) L := hL ▸ IntermediateField.finiteDimensional_adjoin
    fun x _ => (alg_res c x).isIntegral
  haveI : Finite L := Module.finite_of_finite (ZMod c.l.p)
  have hSL : S ⊆ L := hL ▸ IntermediateField.subset_adjoin _ _
  have hmem : ∀ a : A, φ a ∈ L := fun a => by
    have ha : a ∈ Algebra.adjoin R (t : Set A) := by rw [ht]; trivial
    refine Algebra.adjoin_induction (p := fun x _ => φ x ∈ L) (fun x hx => ?_) (fun r => ?_)
      (fun x y _ _ hx hy => ?_) (fun x y _ _ hx hy => ?_) ha
    · exact hSL (hS ▸ Or.inr ⟨x, hx, rfl⟩)
    · refine hSL (hS ▸ Or.inl ⟨r, ?_⟩)
      rw [← hρ]; rfl
    · rw [map_add]; exact L.add_mem hx hy
    · rw [map_mul]; exact L.mul_mem hx hy
  letI := Fintype.ofFinite L
  haveI : CharP L c.l.p := charP_of_injective_algebraMap (algebraMap (ZMod c.l.p) L).injective _
  obtain ⟨n, -, hn⟩ := FiniteField.card L c.l.p
  obtain ⟨f, hf0, hf⟩ := FiniteAlgebraDimension.q_pow c.l
  haveI : ExpChar c.κ c.l.p := ExpChar.prime hp
  have hq : ∀ r : ℕ, qw c.w ^ r = c.l.p ^ (f * r) := fun r => by rw [hf, pow_mul]
  refine ⟨n, iterateFrobenius c.κ c.l.p (f * n), n.2, fun x => ?_, ?_⟩
  · rw [iterateFrobenius_def, hq]
  · ext a
    have h1 := FiniteField.pow_card_pow f (⟨φ a, hmem a⟩ : L)
    have h2 := congrArg (fun x : L => (x : c.κ)) h1
    simp only [hn] at h2
    rw [RingHom.comp_apply, iterateFrobenius_def, mul_comm, pow_mul]
    simpa using h2

theorem _root_.UnitaryShimuraModels.fixedByFrobeniusPower_holds : FixedByFrobeniusPower := by
  intro c h z hfin hz
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (residue c.𝒪).comp h.r := ⟨_, rfl⟩
  rw [← hρ] at hz
  haveI : LocallyOfFiniteType h.S.f := by have := h.proper; infer_instance
  obtain ⟨A, _, ψ, φ, e, hψ, hφ, he⟩ := exists_aff h.S.f z ρ hz
  have hfr : (Set.range ρ).Finite := by
    have e1 : ρ = (ResidueField.map h.r).comp (residue h.R) := by
      rw [hρ]; ext x; rfl
    rw [e1]
    exact (Set.finite_range (ResidueField.map h.r)).subset (by rintro _ ⟨x, rfl⟩; exact ⟨residue h.R x, rfl⟩)
  obtain ⟨r, σ, hr, h1, h2⟩ := fix_core c ρ ψ φ hψ hφ hfr
  refine ⟨r, σ, hr, h1, ?_, ?_⟩
  · rw [← hρ, ← hφ, ← RingHom.comp_assoc, h2]
  · rw [← he, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h2]

end ResidueFieldValuationLemmas
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace UnitaryShimuraModels
namespace ResidueFieldValuationLemmas
open LocalAnnihilatorLattice IntegralClosureCorrespondence
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem stepM {δ : D.G} {m : ℕ} (hT : l.Triv δ) (hI : IsIntegralMatrix₅ (m • l.cw δ)) {y : D.V} (hy : y ∈ D.Λ) :
    l.π' ∈ (Ann D (m • δ • y)).radical ∧ (l.p : D.Z) ∈ (Ann D (m • δ • y)).radical := by
  obtain ⟨tb, tp⟩ := tr_of_triv l hT
  obtain ⟨n₀, hn₀, hG⟩ := D.G_commensurable δ
  obtain ⟨j, M₀, hM, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn₀.ne' l.p l.prime.ne_one
  have rz : ∀ {u : D.V} (x : D.Z), u ∈ D.Λ → NilpotentOnDifferences D δ x → x ∈ (Ann D (δ • u)).radical := fun {u} x hu hx =>
    rad_congr (y' := δ • u - u) (by simpa using hu) (hx u)
  have rm : ∀ (x : D.Z), x ∈ (Ann D (δ • y)).radical → x ∈ (Ann D (m • δ • y)).radical := fun x ⟨n, hn⟩ =>
    ⟨n, by rw [mem_Ann, smul_comm]; exact D.Λ.toAddSubgroup.nsmul_mem hn m⟩
  have rb := rm _ (rz _ hy tb)
  have rp := rm _ (rz _ hy tp)
  have hp0 : l.p ^ j ≠ 0 := pow_ne_zero _ l.prime.ne_zero
  obtain ⟨k₁, hk, s, hs⟩ := fin_idem l.π hp0
  obtain ⟨k₂, hk', s', hs'⟩ := fin_idem l.b₀ hp0
  obtain ⟨e, he⟩ : ∃ e, e = l.π ^ k₁ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = l.b₀ ^ k₂ := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (l.p : D.Z) ^ j := ⟨_, rfl⟩
  have hee : e * e - e = P * s := by
    rw [he, hP, ← pow_add, ← two_mul, hs]; push_cast; rfl
  have hff : f * f - f = P * s' := by
    rw [hf, hP, ← pow_add, ← two_mul, hs']; push_cast; rfl
  obtain ⟨E, hE⟩ : ∃ E, E = (1 - e) * (1 - f) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : D.V, l.p ^ j • v = y := by
    refine ⟨((l.p ^ j : ℕ) : ℚ)⁻¹ • y, ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast hp0)]
  have hvP : P ∈ Ann D v := by rw [hP]; exact (prime_pow_mem_annihilator_iff l).2 (hv ▸ hy)
  have r1 : l.b₀ ∈ (Ann D ((E : D.O) • v)).radical := by
    refine ⟨k₂, ann_smul.2 ?_⟩
    have : l.b₀ ^ k₂ * E = (-s' * (1 - e)) * P := by
      rw [← hf, hE]; linear_combination (-(1 - e)) * hff
    rw [this]; exact Ideal.mul_mem_left _ _ hvP
  have r2 : (l.p : D.Z) ∈ (Ann D ((E : D.O) • v)).radical := by
    refine ⟨j, ann_smul.2 ?_⟩
    rw [← hP]; exact Ideal.mul_mem_right _ _ hvP
  obtain ⟨Y₁, hY⟩ := l.ι_range _ (wt_of_rad l r1 r2)
  have hEy : (E : D.O) • y = l.p ^ j • (E : D.O) • v := by rw [← hv, smul_comm]
  have hpY : l.ι (l.p ^ j • Y₁) ∈ D.Λ := by
    have h1 : l.ι (l.p ^ j • Y₁) = (E : D.O) • y - l.p ^ j • ((E : D.O) • v - l.ι Y₁) := by
      rw [map_nsmul, hEy, smul_sub]; abel
    rw [h1]
    exact D.Λ.sub_mem (D.Λ.smul_mem _ hy) (D.Λ.toAddSubgroup.nsmul_mem hY _)
  have h3 : m • δ • l.ι (l.p ^ j • Y₁) ∈ D.Λ := by
    rw [l.smul_embedding_eq_localMatrix_mul, ← map_nsmul, l.ι_mem, ← smul_mul_assoc]
    exact isIntegralMatrix_mul_square hI ((l.ι_mem _).1 hpY)
  have h4 : l.p ^ j • δ • ((E : D.O) • v - l.ι Y₁) ∈ D.Λ := by
    obtain ⟨lam, hlam⟩ : ∃ u, u = (E : D.O) • v - l.ι Y₁ := ⟨_, rfl⟩
    rw [← hlam]
    rw [← hlam] at hY
    obtain ⟨m', hm⟩ := rz _ hY tp
    obtain ⟨u, t, hut⟩ := nat_cop l m' hM
    have h5 : (l.p : D.Z) ^ j * (M₀ : D.Z) ∈ Ann D (δ • lam) := by
      have := ann_nat.2 (hG lam hY)
      push_cast at this
      exact this
    refine (prime_pow_mem_annihilator_iff l).1 ?_
    have e1 : (l.p : D.Z) ^ j = u * ((l.p : D.Z) ^ j * (M₀ : D.Z)) + ((l.p : D.Z) ^ j * t) * (l.p : D.Z) ^ m' := by
      linear_combination (-(l.p : D.Z) ^ j) * hut
    rw [e1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h5) (Ideal.mul_mem_left _ _ hm)
  have h5 : E ∈ Ann D (m • δ • y) := by
    rw [mem_Ann, smul_comm, ← G_z, hEy]
    have e1 : m • δ • l.p ^ j • (E : D.O) • v =
        m • δ • l.ι (l.p ^ j • Y₁) + m • l.p ^ j • δ • ((E : D.O) • v - l.ι Y₁) := by
      simp only [map_nsmul, smul_sub, smul_comm δ (l.p ^ j)]
      abel
    rw [e1]
    exact D.Λ.add_mem h3 (D.Λ.toAddSubgroup.nsmul_mem h4 m)
  refine ⟨?_, rp⟩
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k₁ = k₀ + 1 := ⟨k₁ - 1, by omega⟩
  obtain ⟨k₀', rfl⟩ : ∃ k₀, k₂ = k₀ + 1 := ⟨k₂ - 1, by omega⟩
  obtain ⟨t, ht⟩ := pi_mul_dvd l
  have e1 : l.π' = l.π' * E + (l.b₀ ^ k₀' * (1 - e)) * l.b + (l.π ^ k₀ * t) * (l.p : D.Z) := by
    rw [hE, hf, he]; simp only [Loc.b]
    linear_combination (l.π ^ k₀) * ht
  rw [e1]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.le_radical h5))
    (Ideal.mul_mem_left _ _ rb)) (Ideal.mul_mem_left _ _ rp)

theorem inv_pres {δ : D.G} {m : ℕ} (hm : 0 < m) (hS : D.Sim δ (m : ℚ)⁻¹) (hT : l.Triv δ)
    (hI : IsIntegralMatrix₅ (m • l.cw δ)) (hI' : IsIntegralMatrix₅ (l.cw δ⁻¹)) {y : D.V} (hy : y ∈ D.Λ) : δ⁻¹ • y ∈ D.Λ := by
  obtain ⟨u, hu⟩ := hS
  have hT' : l.Triv δ⁻¹ := by
    obtain ⟨a, b⟩ := tr_of_triv l hT
    exact triv_of_tr l (tr_inv a) (tr_inv b)
  obtain ⟨x, hx⟩ : ∃ x, x = δ⁻¹ • y := ⟨_, rfl⟩
  rw [← hx, D.perf]
  intro y' hy'
  obtain ⟨a1, a2⟩ := mem_radical_annihilator_smul l hT' hI' hy
  obtain ⟨b1, b2⟩ := stepM l hT hI hy'
  rw [← hx] at a1 a2
  obtain ⟨X, hX⟩ : ∃ X, X = m • δ • y' := ⟨_, rfl⟩
  rw [← hX] at b1 b2
  have c1 : l.π' ∈ (Ann D x ⊓ Ann D X).radical := by
    rw [Ideal.radical_inf]; exact ⟨a1, b1⟩
  have c2 : (l.p : D.Z) ∈ (Ann D x ⊓ Ann D X).radical := by
    rw [Ideal.radical_inf]; exact ⟨a2, b2⟩
  obtain ⟨n, h1, h2⟩ := rad_pow c1 c2
  obtain ⟨a, c, d, hacd⟩ := exists_bezout_three_pow l n
  have hy1 : y' = ((a * l.π' ^ n : D.Z) : D.O) • y' + ((l.π ^ n * c : D.Z) : D.O) • y' +
      ((d * (l.p : D.Z) ^ n : D.Z) : D.O) • y' := by
    rw [← add_smul, ← add_smul, ← Subring.coe_add, ← Subring.coe_add, hacd]; simp
  have t1 : D.ψ x (((a * l.π' ^ n : D.Z) : D.O) • y') = 0 := by
    obtain ⟨z₀, hz₀⟩ : ∃ z, z = ((a * l.π' ^ n : D.Z) : D.O) • y' := ⟨_, rfl⟩
    rw [← hz₀]
    have e1 : m • δ • z₀ = ((a * l.π' ^ n : D.Z) : D.O) • X := by
      rw [hz₀, hX, G_z, smul_comm]
    have e2 : m • δ • z₀ ∈ D.Λ := by
      rw [e1, Subring.coe_mul, mul_smul]
      exact D.Λ.smul_mem _ h1.2
    have e3 := hu x (m • z₀)
    rw [hx, smul_inv_smul, smul_comm δ m, (D.perf y).1 hy _ e2, ← hx] at e3
    have e4 : D.ψ (((m : ℚ)⁻¹) • x) (m • z₀) = 0 := u.injective (e3.symm.trans (map_zero u).symm)
    have e5 : m • ((m : ℚ)⁻¹ • x) = x := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast hm.ne')]
    rw [map_nsmul, ← AddMonoidHom.smul_apply, ← map_nsmul, e5] at e4
    exact e4
  have t2 : D.ψ x (((l.π ^ n * c : D.Z) : D.O) • y') = 0 := by
    have e1 := D.ψ_adj (star ((l.π ^ n * c : D.Z) : D.O)) x y'
    rw [star_star] at e1
    rw [← e1]
    refine (D.perf _).1 ?_ y' hy'
    have e : star ((l.π ^ n * c : D.Z) : D.O) = star (c : D.O) * ((l.π' ^ n : D.Z) : D.O) := by
      rw [Subring.coe_mul, star_mul, coe_pow', star_pow, star_pi, coe_pow']
    rw [e, mul_smul]
    exact D.Λ.smul_mem _ h1.1
  have t3 : D.ψ x (((d * (l.p : D.Z) ^ n : D.Z) : D.O) • y') = 0 := by
    have e : ((d * (l.p : D.Z) ^ n : D.Z) : D.O) • y' = l.p ^ n • (d : D.O) • y' := by
      have e0 : (((l.p : D.Z) ^ n : D.Z) : D.O) = ((l.p ^ n : ℕ) : D.O) := by push_cast; rfl
      rw [Subring.coe_mul, mul_smul, e0, Nat.cast_smul_eq_nsmul, smul_comm]
    rw [e, map_nsmul, ← AddMonoidHom.smul_apply, ← map_nsmul]
    exact (D.perf _).1 ((prime_pow_mem_annihilator_iff l).1 h2.1) _ (D.Λ.smul_mem _ hy')
  rw [hy1, map_add, map_add, t1, t2, t3]; simp

theorem val_le {x : Kw w} (h : Valued.v x < 1) : Valued.v x ≤ WithZero.exp (-1 : ℤ) := by
  rcases eq_or_ne (Valued.v x) 0 with h0 | h0
  · rw [h0]; exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

theorem uni_val (c : Ctx) : Valued.v (uni c) = WithZero.exp (-1 : ℤ) := c.l.b₀_val

theorem uni_ne (c : Ctx) : uni c ≠ 0 := fun h => by
  have := uni_val c
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem diagonal_inv_uniformizer_pow_mul (c : Ctx) (r : ℕ) : dg c r * Matrix.diagonal (Function.update (fun _ => 1) 0 ((uni c) ^ r)) = 1 := by
  rw [dg, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h : i = 0
  · subst h; simp [uni_ne]
  · simp [h]

theorem det_diagonal_inv_uniformizer_pow (c : Ctx) (r : ℕ) : (dg c r).det = ((uni c) ^ r)⁻¹ := by
  rw [dg, Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp

theorem p_val (c : Ctx) : Valued.v ((c.l.p : ℕ) : Kw c.w) ≤ WithZero.exp (-1 : ℤ) := by
  apply val_le
  have := val_lt (w := c.w) c.l.p_mem
  simpa [integersToCompletion] using this

theorem _root_.UnitaryShimuraModels.existsCanonicalQuotientElement_holds : ExistsCanonicalQuotientElement := by
  intro c r hr
  obtain ⟨f, hf0, hf⟩ := FiniteAlgebraDimension.q_pow c.l
  have hu := uni_ne c
  have hdet : (dg c r).det ≠ 0 := by rw [det_diagonal_inv_uniformizer_pow]; exact inv_ne_zero (pow_ne_zero _ hu)
  obtain ⟨δ, hc, hS, hT⟩ := c.l.sec (Matrix.GeneralLinearGroup.mkOfDetNeZero (dg c r) hdet) (-((f * r : ℕ) : ℤ))
  have hc' : c.l.cw δ = dg c r := hc
  have hT' : c.l.Triv δ := hT
  obtain ⟨m, hm⟩ : ∃ m, m = qw c.w ^ r := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm, hf]; exact pow_pos (pow_pos c.l.prime.pos _) _
  have hS' : c.D.Sim δ (m : ℚ)⁻¹ := by
    have e : (m : ℚ)⁻¹ = (c.l.p : ℚ) ^ (-((f * r : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, hm, hf]; push_cast; rw [pow_mul]
    rw [e]; exact hS
  obtain ⟨g, hg⟩ : ∃ g, g = Valued.v (uni c) := ⟨_, rfl⟩
  have hg1 : g ≤ 1 := by rw [hg, uni_val]; rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hgr : g ^ r ≤ 1 := pow_le_one' hg1 r
  have hg0 : g ^ r ≠ 0 := by rw [hg, ← map_pow]; exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hu)
  have hvm : Valued.v (m : Kw c.w) ≤ g ^ r := by
    have e : (m : Kw c.w) = ((c.l.p : ℕ) : Kw c.w) ^ (f * r) := by
      rw [hm, hf]; push_cast; rw [pow_mul]
    rw [e, map_pow]
    have h1 : Valued.v ((c.l.p : ℕ) : Kw c.w) ≤ g := by rw [hg, uni_val]; exact p_val c
    refine (pow_le_pow_left₀ (zero_le) h1 _).trans (pow_le_pow_right_of_le_one' hg1 ?_)
    exact Nat.le_mul_of_pos_left _ hf0
  have hint : IsIntegralMatrix₅ (m • c.l.cw δ) := by
    rw [hc']
    intro i j
    rw [Matrix.smul_apply, dg]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, nsmul_eq_mul, map_mul]
      by_cases h0 : i = 0
      · subst h0
        rw [Function.update_self, map_inv₀, map_pow, ← hg]
        calc _ ≤ g ^ r * (g ^ r)⁻¹ := mul_le_mul' hvm le_rfl
          _ = 1 := mul_inv_cancel₀ hg0
      · rw [Function.update_of_ne h0, map_one, mul_one]
        exact hvm.trans hgr
    · rw [Matrix.diagonal_apply_ne _ hij, smul_zero, map_zero]
      exact zero_le
  have hint' : IsIntegralMatrix₅ (c.l.cw δ⁻¹) := by
    have e1 : c.l.cw δ⁻¹ = Matrix.diagonal (Function.update (fun _ => 1) 0 ((uni c) ^ r)) := by
      have h1 : c.l.cw δ⁻¹ * c.l.cw δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc c.l.cw δ⁻¹ = c.l.cw δ⁻¹ * (dg c r * Matrix.diagonal (Function.update (fun _ => 1) 0 ((uni c) ^ r))) := by
            rw [diagonal_inv_uniformizer_pow_mul, mul_one]
        _ = _ := by rw [← mul_assoc, ← hc', h1, one_mul]
    rw [e1]
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      by_cases h0 : i = 0
      · subst h0
        rw [Function.update_self, map_pow, ← hg]
        exact hgr
      · rw [Function.update_of_ne h0, map_one]
    · rw [Matrix.diagonal_apply_ne _ hij, map_zero]
      exact zero_le
  refine ⟨δ, ⟨fun y hy => inv_pres c.l hm0 hS' hT' hint hint' hy, hT', ?_, ?_⟩, hc'⟩
  · rw [hm] at hS'
    push_cast at hS'
    exact hS'
  · rw [hc', det_diagonal_inv_uniformizer_pow, map_inv₀, map_pow, uni_val, ← WithZero.exp_nsmul, ← WithZero.exp_neg]
    congr 1
    simp

end ResidueFieldValuationLemmas
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
open AbS IntegralClosureCorrespondence

theorem quasiProjectiveStructure_holds : QuasiProjectiveStructure := by
  intro R _ X f h
  obtain ⟨m, M, h, j, hf, hj, hq, e⟩ := h
  rw [← e]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem torsionPointsFinite_holds : TorsionPointsFinite := by
  intro κ _ _ g X N hN
  have hfin : IsFinite (Hom.m (N • Hom.id X)) := by
    rw [Hom.m_nsmul_id]
    exact (GoodReductionJacobian.RelativeGroupLaw.isFinite_and_flat_schemeNsmul X.L X.bundle X.comm N hN).1
  refine ((fin_pts (Hom.m (N • Hom.id X)) (0 : X.Pt (𝟙 _)).1).preimage
    (f := fun x : X.Pt (𝟙 _) => x.1) (Subtype.val_injective.injOn)).subset ?_
  intro x hx
  have h1 : Hom.app (N • Hom.id X) (𝟙 _) x = 0 := by
    rw [Hom.app_nsmul_id]; exact hx
  exact congrArg Subtype.val h1
end UnitaryShimuraModels
end
end
