import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Order
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Lo
open ArtinSoluble Gal IsLocalRing
variable {n : ℕ} {R R' D : Type} [CommRing R] [CommRing R'] {t : Fin n → R}

section
variable {B B' : Type} [Ring B] [Algebra R B] [Ring B'] [Algebra R' B'] {ρ : D → B} {ρ' : D → B'}
  {δ : Fin (n + 1) → D → R} {δ' : Fin (n + 1) → D → R'}
theorem flag_map (h : HasFlag ρ δ) (φ : B →+* B') (e : ∀ g, φ (ρ g) = ρ' g)
    (e' : ∀ i g, φ (algebraMap R B (δ i g)) = algebraMap R' B' (δ' i g)) : HasFlag ρ' δ' := fun g => by
  simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_sub, e, e', map_zero] using congrArg φ (h g)
theorem flag_comap (h : HasFlag ρ' δ') (φ : B →+* B') (inj : Function.Injective φ) (e : ∀ g, φ (ρ g) = ρ' g)
    (e' : ∀ i g, φ (algebraMap R B (δ i g)) = algebraMap R' B' (δ' i g)) : HasFlag ρ δ := fun g => inj <| by
  simpa only [map_list_prod, List.map_ofFn, Function.comp_def, map_sub, e, e', map_zero] using h g

theorem flag_perm {π : Equiv.Perm (Fin (n + 1))} (h : HasFlag ρ fun i => δ (π i)) (c : ∀ g h, Commute (ρ g) (ρ h)) : HasFlag ρ δ :=
  fun g => ((π.ofFn_comp_perm _).prod_eq' (List.pairwise_ofFn.2 fun _ _ _ =>
    ((c _ _).sub_right (Algebra.commute_algebraMap_right _ _)).sub_left (Algebra.commute_algebraMap_left _ _))).symm.trans (h (g ∘ π))
end

theorem algebraMap_ot_eq_smul_one (r : R) : algebraMap R (Ot t) r = Ot.of t (r • 1) := by rw [map_smul, Ot.of_one, Algebra.algebraMap_eq_smul_one]

variable (t) in
def orderMap (f : R →+* R') : Ot t →+* Ot (f ∘ t) where
  toFun y := Ot.of _ (f.mapMatrix ((Ot.of t).symm y))
  map_one' := by rw [Ot.symm_one, map_one, Ot.of_one]
  map_mul' a b := congrArg (Ot.of _) (map_orderMul t f ((Ot.of t).symm a) ((Ot.of t).symm b))
  map_zero' := by simp only [map_zero]
  map_add' _ _ := by simp only [map_add]

theorem orderMap_algebraMap (f : R →+* R') (r : R) : orderMap t f (algebraMap R _ r) = algebraMap R' _ (f r) := by
  rw [algebraMap_ot_eq_smul_one, algebraMap_ot_eq_smul_one]
  refine congrArg (Ot.of _) (?_ : (r • 1 : Mat n R).map f = _)
  ext i k; by_cases c : i = k <;> simp [c]

theorem toMat_omul_mul_right (t u : Fin n → R) (a b : Mat n R) : toMat u (triangularAlgebraMul (t * u) a b) = triangularAlgebraMul t (toMat u a) (toMat u b) := by
  ext i k
  simp only [toMat_apply, orderMul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have : cst (t * u) i m k = cst t i m k * cst u i m k := by
    simp only [cst, ← Finset.prod_mul_distrib, ite_mul_ite, mul_one, Pi.mul_apply]
  rw [this]
  linear_combination (-cst t i m k * a i m * b m k) * wt_mul u i m k

def scale (t u : Fin n → R) : Ot (t * u) →ₐ[R] Ot t :=
  .ofLinearMap ((Ot.of t).toLinearMap ∘ₗ toMatLin u ∘ₗ (Ot.of _).symm.toLinearMap) (toMat_one u) (toMat_omul_mul_right t u)

theorem span_surj {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {y : D → M}
    (h : Submodule.span R (Set.range y) = ⊤) (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Submodule.span R (Set.range fun g => f (y g)) = ⊤ := by
  rw [Set.range_comp' f y, Submodule.span_image, h, Submodule.map_top, LinearMap.range_eq_top.2 hf]

theorem span_toMat {y : D → Mat n R} (h : Submodule.span R (Set.range y) = ⊤) (ht : ∀ j, IsUnit (t j)) :
    Submodule.span R (Set.range fun g => toMat t (y g)) = ⊤ := span_surj h (toMatLin t) fun m => by
  have : ∀ i k, wt t i k ∣ m i k := fun i k => (IsUnit.prod_univ_iff.2 fun j => by split_ifs <;> simp [ht]).dvd
  choose c hc using this
  exact ⟨.of c, (Matrix.ext hc).symm⟩

theorem span_map {y : D → Mat n R} (h : Submodule.span R (Set.range y) = ⊤) (f : R →+* R') :
    Submodule.span R' (Set.range fun g => (y g).map f) = ⊤ := by
  have : ∀ m ∈ Submodule.span R (Set.range y), m.map f ∈ Submodule.span R' (Set.range fun g => (y g).map f) := fun m hm => by
    induction hm using Submodule.span_induction with
    | mem _ h => obtain ⟨g, rfl⟩ := h; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simp
    | add _ _ _ _ a b => convert add_mem a b using 1; ext; simp
    | smul r _ _ a => convert Submodule.smul_mem _ (f r) a using 1; ext; simp
  refine eq_top_iff.2 fun m _ => ?_
  rw [Matrix.matrix_eq_sum_single m]
  exact sum_mem fun i _ => sum_mem fun k _ => by simpa using Submodule.smul_mem _ (m i k) (this (Matrix.single i k 1) (h ▸ trivial))

section
open Polynomial
theorem rev_diagonal (δ : Fin (n + 1) → R) : (Matrix.diagonal δ).charpolyRev = ∏ i, (1 - Polynomial.C (δ i) * Polynomial.X) := by
  rw [Matrix.charpolyRev, ← Matrix.det_diagonal]
  congr 1
  refine Matrix.ext fun i k => ?_
  by_cases c : i = k <;> simp [c]

theorem rev_map (f : R →+* R') (m : Mat n R) : (m.map f).charpolyRev = m.charpolyRev.map f := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← coe_mapRingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i k => ?_
  by_cases c : i = k <;> simp [c]

theorem coeff_prod (δ : Fin (n + 1) → R) : (∏ i, (1 - Polynomial.C (δ i) * Polynomial.X)).coeff 1 = -∑ i, δ i := by
  rw [← rev_diagonal, Matrix.coeff_charpolyRev_eq_neg_trace, Matrix.trace_diagonal]

theorem of_rev [Nontrivial R] {m : Mat n R} {δ : Fin (n + 1) → R} (h : m.charpolyRev = ∏ i, (1 - Polynomial.C (δ i) * Polynomial.X)) :
    m.trace = ∑ i, δ i ∧ m.charpoly = ∏ i, (Polynomial.X - Polynomial.C (δ i)) := by
  refine ⟨neg_injective (by rw [← coeff_prod, ← h, Matrix.coeff_charpolyRev_eq_neg_trace]), ?_⟩
  rw [← rev_diagonal] at h
  simpa [← Matrix.reverse_charpoly, Polynomial.reverse, ← Matrix.charpoly_diagonal] using congrArg (reflect (n + 1)) h

theorem map_omul_diag₂ (f : R →+* R') (h : f ∘ t = 0) (a b : Mat n R) (i) : f (triangularAlgebraMul t a b i i) = f (a i i) * f (b i i) := by
  simp [orderMul_apply, map_cst, h, cst_zero, ← le_antisymm_iff]

theorem isNilpotent_ot_of_diag (ht : ∀ j, IsNilpotent (t j)) {y : Mat n R} (h : ∀ i, IsNilpotent (y i i)) : IsNilpotent (Ot.of t y) := by
  let f := Ideal.Quotient.mk (nilradical R)
  have z : ∀ {r}, f r = 0 ↔ IsNilpotent r := Ideal.Quotient.eq_zero_iff_mem
  have e : (toMat t y).charpoly.map f = Polynomial.X ^ (n + 1) := by
    rw [← Matrix.charpoly_map, Matrix.charpoly_of_upperTriangular]
    · simp [toMat_apply, z.2 (h _)]
    · intro i k (c : k < i)
      rw [Matrix.map_apply, toMat_apply, wt_update t (j := ⟨k, by omega⟩) ⟨le_rfl, c⟩]; simp [z.2 (ht _)]
  have : IsNilpotent (Polynomial.X ^ (n + 1) - (toMat t y).charpoly) := Polynomial.isNilpotent_iff.2 fun i => by
    rw [← z, ← coeff_map, Polynomial.map_sub, e]; simp
  exact .of_pow (m := n + 1) (by simpa [Ot.aeval_charpoly] using this.map (aeval (Ot.of t y)))
end

variable (t) in
def Tri (up : Bool) (k y : Mat n R) (δ : Fin (n + 1) → R) : Prop :=
  triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k ∈ tri n R up ∧ ∀ i, triangularAlgebraMul t (triangularAlgebraMul t (uinv t k) y) k i i = δ i

theorem uni_map {up} {k : Mat n R} (h : IsUni up k) (f : R →+* R') : IsUni up (k.map f) :=
  ⟨fun i l c => by simp [h.1 i l c], fun i => by simp [h.2 i]⟩

theorem Tri.map {up} {k y : Mat n R} {δ} (h : Tri t up k y δ) (f : R →+* R') : Tri (f ∘ t) up (k.map f) (y.map f) fun i => f (δ i) := by
  rw [Tri, ← map_unipotentInverse, ← map_orderMul, ← map_orderMul]
  exact ⟨fun i l c => by simp [h.1 i l c], fun i => by simp [h.2 i]⟩

theorem omul_uinv_eq_one {up} {k : Mat n R} (h : IsUni up k) : triangularAlgebraMul t (uinv t k) k = 1 := congrArg El.y (h.uinv t).2.1

theorem exists_injective {ι M : Type} [Fintype ι] [Group D] [Monoid M] (χ : ι → D →* M)
    (h : ∀ i k, i ≠ k → ∃ g, ∀ m, 0 < m → χ i g ^ m ≠ χ k g ^ m) : ∃ g, Function.Injective fun i => χ i g := by
  classical
  by_contra! c
  obtain ⟨⟨i, k⟩, ne, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := fun a : ι × ι => (χ a.1).eqLocus (χ a.2))
    (g := fun _ => 1) (s := Finset.univ.offDiag) (Set.eq_univ_of_forall fun g => by
      obtain ⟨i, k, e, ne⟩ := Function.not_injective_iff.1 (c g)
      exact Set.mem_iUnion₂.2 ⟨(i, k), by simpa, g, e, one_mul g⟩)
  obtain ⟨g, hg⟩ := h i k (by simpa using ne)
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero g
  exact hg m m0 (by rw [← map_pow, ← map_pow]; exact hm)

variable {p : ℕ} [hp : Fact p.Prime]

theorem eq_one_of_pow [IsLocalRing R] [IsDomain R'] (f : R →+* R') (h0 : (p : R') = 0) {a : R} (ha : a - 1 ∈ maximalIdeal R) {m : ℕ}
    (m0 : 0 < m) (h : f a ^ m = 1) : f a = 1 := by
  have nu : ∀ r, f r = 0 → residue R r = 0 := fun r e => (residue_eq_zero_iff _).2 fun u => (u.map f).ne_zero e
  have := (CharP.charP_iff_prime_eq_zero hp.1).2 h0
  have := (CharP.charP_iff_prime_eq_zero (R := ResidueField R) hp.1).2 (by simpa using nu p (by simp))
  obtain ⟨e, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' p hp.1.ne_one
  rw [ExpChar.pow_prime_pow_mul_eq_one_iff, ← sub_eq_zero, ← geom_sum_mul, mul_eq_zero, sub_eq_zero] at h
  refine h.resolve_left fun h => nd ((CharP.cast_eq_zero_iff (ResidueField R) p m).1 ?_)
  rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at ha
  simpa [ha] using nu (∑ i ∈ Finset.range m, a ^ i) (by simpa using h)

theorem charZero_of_prime [IsDomain R] (h : Prime (p : R)) : CharZero R := by
  obtain z | ⟨l, hl, c⟩ := CharP.exists' R
  · exact z
  · exact (h.not_unit ((CharP.isUnit_natCast_iff hl.1).2 fun d => h.ne_zero ((CharP.cast_eq_zero_iff R l p).2 d))).elim

theorem artinRees [IsDomain R] [IsNoetherianRing R] (I : Ideal R) {a : R} (h : a ≠ 0) (k : ℕ) : ∃ m : ℕ, ∀ r, a * r ∈ I ^ m → r ∈ I ^ k := by
  obtain ⟨m, hm⟩ := IsCont.artinRees I (N := (⊤ : Ideal R)) Module.Finite.fg_top (Ideal.span {a}) k
  refine ⟨m, fun r hr => ?_⟩
  obtain ⟨s, hs, e⟩ := Ideal.mem_mul_span_singleton.1 (hm (a * r) (by simpa using hr) (Ideal.mem_span_singleton.2 ⟨r, rfl⟩))
  rwa [← mul_left_cancel₀ h ((mul_comm _ _).trans e)]

variable {A : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem isCont_factor {M N N' : Type} [TopologicalSpace D] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup N']
    [Module A N'] (φ : M →ₗ[A] N) (ψ : M →ₗ[A] N') (le : LinearMap.ker φ ≤ LinearMap.ker ψ) (e : D → M)
    (h : IsCont A fun g => φ (e g)) : IsCont A fun g => ψ (e g) :=
  (IsCont.of_injective (h := fun g => (LinearMap.ker φ).mkQ (e g)) ((LinearMap.ker φ).liftQ φ le_rfl)
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)) h).map ((LinearMap.ker φ).liftQ ψ le)

theorem isCont_entry_of_isNilpotent (hA : (p : A) ∈ maximalIdeal A) (ht : ∀ j, IsNilpotent (t j)) (y : F.G → Mat n R)
    (mul : ∀ g h, y (g * h) = triangularAlgebraMul t (y g) (y h)) (ker : ∀ g : F.G, ↑g ∈ pKer S → y g = 1)
    (fg : ∀ i k, (Submodule.span A (Set.range fun g => y g i k)).FG)
    (one : ∀ i g, ∃ a, a - 1 ∈ maximalIdeal A ∧ IsNilpotent (y g i i - algebraMap A R a)) (i k) : IsCont A fun g => y g i k := by
  let _ : Algebra A (Ot t) := Algebra.compHom _ (algebraMap A R)
  have : IsScalarTower A R (Ot t) := .of_algebraMap_eq fun _ => rfl
  let f := Ideal.Quotient.mk (nilradical R)
  have z : ∀ {r}, f r = 0 ↔ IsNilpotent r := Ideal.Quotient.eq_zero_iff_mem
  let en := fun i k => Matrix.entryLinearMap R R i k ∘ₗ (Ot.of t).symm.toLinearMap
  let π : Fin (n + 1) → Ot t →ₐ[R] R ⧸ nilradical R := fun i => .ofLinearMap (Algebra.linearMap R _ ∘ₗ en i i)
    (by simp [en]) fun a b => map_omul_diag₂ f (funext fun j => z.2 (ht j)) _ _ i
  refine (isCont_of_fg (S := S) hA (⟨⟨fun g => Ot.of t (y g), ker 1 (one_mem _)⟩, mul⟩ : F.G →* Ot t) ker ?_
    (fun i => (π i).restrictScalars A) (fun b hb => isNilpotent_ot_of_diag ht (y := (Ot.of t).symm b) fun i => z.1 (hb i))
    fun i g => ?_).map ((en i k).restrictScalars A)
  · refine ((Submodule.fg_pi fun i => Submodule.fg_pi (fg i)).map
      ((Ot.of t).toLinearMap.restrictScalars A ∘ₗ (Matrix.ofLinearEquiv A).toLinearMap)).of_le (Submodule.span_le.2 ?_)
    rintro _ ⟨g, rfl⟩
    exact ⟨fun i k => y g i k, fun i _ k _ => Submodule.subset_span ⟨g, rfl⟩, rfl⟩
  · obtain ⟨a, ha, e⟩ := one i g
    refine ⟨_, ha, ?_⟩
    rw [map_sub, map_one, add_sub_cancel]
    exact Ideal.Quotient.eq.2 e

theorem isCont_cocycle (hA : (p : A) ∈ maximalIdeal A) (ψ : F.G →* A) (h1 : ∀ g, ψ g - 1 ∈ maximalIdeal A) {c : F.G → R}
    (mul : ∀ g h, c (g * h) = c g + algebraMap A R (ψ g) * c h) (ker : ∀ g : F.G, ↑g ∈ pKer S → ψ g = 1 ∧ c g = 0)
    (fg : (Submodule.span A (Set.range c)).FG) : IsCont A c := by
  have b : ∀ a : F.G → A, (Submodule.span A (Set.range fun g => algebraMap A R (a g))).FG := fun a =>
    (Submodule.fg_range (Algebra.linearMap A R)).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ⟨a g, rfl⟩))
  refine isCont_entry_of_isNilpotent (S := S) (t := (0 : Fin 1 → R)) hA (fun _ => .zero)
    (fun g => !![algebraMap A R (ψ g), c g; algebraMap A R 0, algebraMap A R 1]) (fun g h => ?_) (fun g hg => ?_) ?_ ?_ 0 1
  · ext i k; fin_cases i <;> fin_cases k <;> simp [orderMul_apply, mul, add_comm]
  · ext i k; fin_cases i <;> fin_cases k <;> simp [ker g hg]
  · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨b ψ, fg⟩, Fin.forall_fin_two.2 ⟨b 0, b 1⟩⟩
  · exact Fin.forall_fin_two.2 ⟨fun g => ⟨_, h1 g, by simp⟩, fun g => ⟨1, by simp⟩⟩
end ArtinAllFields.EisensteinLadder.Lo
