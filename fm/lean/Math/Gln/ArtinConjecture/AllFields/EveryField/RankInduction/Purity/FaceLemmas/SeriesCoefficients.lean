import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.CauchyProduct
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.SeriesContinuity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.SeriesContinuity
open IsLocalRing Filter MC
open Pat (StageIndex₂ StageUltrafilter₃ OO ultraLimitHom)
open Sh (StageRingProduct)
variable {B G K : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] [Field K] [CommGroup G] [TopologicalSpace G] {R : ℕ → Type} [∀ j, CommRing (R j)] {x : StageRingProduct R →+* B}
  {M M' : StageIndex₂ → Type 1} [∀ i, AddCommMonoid (M i)] [∀ i : StageIndex₂, Module (R i.1) (M i)] [∀ i, AddCommMonoid (M' i)] [∀ i : StageIndex₂, Module (R i.1) (M' i)]
  {F : (∀ i, M i) → K} {F' : (∀ i, M' i) → K} {Z : OpenSubgroup G → G → ℤ → ∀ i, M i} {Z' : OpenSubgroup G → G → ℤ → ∀ i, M' i}

variable (x F Z) in
structure IsCoef (φ : B →+* K) : Prop where
  staged : Staged (φ.comp x) F
  pole : ∃ (m : ℕ) (z : Fin m → K), ∀ U (e : ℕ), ∃ N : ℕ, ∀ g (k : StageIndex₂ → ℤ), (∀ i, k i + N < 0) →
    ∃ c : Fin m → B, (∀ q, c q ∈ maximalIdeal B ^ e) ∧ (F fun i => Z U g (k i) i) = ∑ q, z q * φ (c q)
  meas : ∀ A : ∀ i : StageIndex₂, M i →ₗ[R i.1] R i.1, (∀ U g (e : ℕ), ∀ᶠ k in atBot, (x fun i => A i (Z U g k i)) ∈ maximalIdeal B ^ e) →
    ∃ θ : 𝔸 B G, ∀ U g k, co θ U g k = x fun i => A i (Z U g k i)

theorem IsCoef.coords [Algebra B K] (pt : IsPt x) (h : IsCoef x F Z (algebraMap B K)) : ∃ N₀ : Submodule B K, N₀.FG ∧ ∀ N ≥ N₀, ∃ F₀ : _ → N, (∀ T, F T = F₀ T) ∧
    ∀ κ : N →ₗ[B] B, ∃ (A : ∀ i : StageIndex₂, M i →ₗ[R i.1] R i.1) (θ : _), (∀ T, κ (F₀ T) = x fun i => A i (T i)) ∧ ∀ U, Reads x U (fun g k i => A i (Z U g k i)) θ := by
  obtain ⟨⟨ι, _, y, A, eq⟩, ⟨m, z, pole⟩, meas⟩ := h
  refine ⟨.span B (.range y ∪ .range z), Submodule.fg_span (Set.toFinite _), fun N le => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y' : ι → N, (fun q => (y' q).1) = y := ⟨fun q => ⟨y q, le (Submodule.subset_span (.inl ⟨q, rfl⟩))⟩, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ z' : Fin m → N, (fun q => (z' q).1) = z := ⟨fun q => ⟨z q, le (Submodule.subset_span (.inr ⟨q, rfl⟩))⟩, rfl⟩
  obtain ⟨F₀, df⟩ : ∃ F₀ : (∀ i, M i) → N, ∀ T, F₀ T = ∑ q, (x fun i => A q i (T i)) • y q := ⟨_, fun _ => rfl⟩
  replace eq (T) : F T = F₀ T := by simp [eq, df, Algebra.smul_def]
  refine ⟨F₀, eq, fun κ => ?_⟩
  obtain ⟨A', hA⟩ : ∃ A : ∀ i : StageIndex₂, M i →ₗ[R i.1] R i.1, ∀ T, κ (F₀ T) = x fun i => A i (T i) := by
    choose w hw using fun q => pt.surj (κ (y q))
    refine ⟨fun i => ∑ q, w q i • A q i, fun T => .trans (b := x (∑ q, (fun i => A q i (T i)) * w q)) (by simp [df, hw]) (congrArg x (by ext; simp [mul_comm]))⟩
  have tail (U) (e : ℕ) : ∃ N : ℕ, ∀ g (k : StageIndex₂ → ℤ), (∀ i, k i + N < 0) → (x fun i => A' i (Z U g (k i) i)) ∈ maximalIdeal B ^ e := (pole U e).imp fun _ h g k l => by
    obtain ⟨c, mem, e⟩ := h g k l
    rw [← hA, show (F₀ fun i => Z U g (k i) i) = ∑ q, c q • z q from Subtype.ext (by simp [← eq, e, Algebra.smul_def, mul_comm]), map_sum]
    exact sum_mem fun q _ => by rw [map_smul]; exact Ideal.mul_mem_right _ _ (mem q)
  obtain ⟨θ, h⟩ := meas A' fun U g e => (tail U e).elim fun N h => (eventually_lt_atBot (-N : ℤ)).mono fun k l => h g (fun _ => k) (by omega)
  exact ⟨A', θ, hA, fun U => ⟨h U, tail U⟩⟩

variable [∀ U : OpenSubgroup G, Finite (G ⧸ U.toSubgroup)]

variable (Z Z') in
def ser (υ : OpenSubgroup G → G → ℤ → StageRingProduct R) (U : OpenSubgroup G) (g : G) (k : ℤ) (i : StageIndex₂) (N : ℕ) : ℕ × (ℕ → M i) × (ℕ → M' i) :=
  let z (s : ℕ) := (box U N ×ˢ box U N).toList.getD s 1
  ((box U N ×ˢ box U N).toList.length, fun s => υ U (g / ((z s).1.1 * (z s).2.1)) (k - ((z s).1.2 + (z s).2.2)) i • Z U (z s).1.1 (z s).1.2 i, fun s => Z' U (z s).2.1 (z s).2.2 i)

theorem sum_getD {X V : Type} [AddCommMonoid V] (t : Finset X) (a : X) (f : X → V) : ∑ s ∈ .range t.toList.length, f (t.toList.getD s a) = ∑ z ∈ t, f z := by
  rw [← Finset.sum_map_toList t]
  induction t.toList with
  | nil => rfl
  | cons b l h => rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← h, add_comm]; rfl

theorem IsCoef.times (pt : IsPt x) {φ : B →+* K} (inj : Function.Injective φ) (h : IsCoef x F Z φ) (h' : IsCoef x F' Z' φ) {y} (ey : φ.comp x = y)
    {υ : OpenSubgroup G → G → ℤ → StageRingProduct R} {θ} (rd : ∀ U, Reads x U (υ U) θ) : ∃ (m : ℕ) (z : Fin m → K) (μ μ' : Fin m → 𝔸 B G),
    (∀ U g k, F (Z U g k) = ∑ q, z q * φ (co (μ q) U g k)) ∧ (∀ U g k, F' (Z' U g k) = ∑ q, z q * φ (co (μ' q) U g k)) ∧
    ∀ U g k (len : StageIndex₂ → ℕ) (fst : ℕ → ∀ i, M i) (snd : ℕ → ∀ i, M' i) r (d : Fin r → ℕ → StageRingProduct R) (T : Fin r → ∀ i, M' i),
      (∀ i : StageIndex₂, ∃ N ≥ i.1, (len i, (fst · i), (snd · i)) = ser Z Z' υ U g k i N) → (∀ s : StageIndex₂ → ℕ, (F' fun i => snd (s i) i) = ∑ a, (y fun i => d a (s i) i) • F' (T a)) →
      ∑ a, (F fun i => ∑ s ∈ .range (len i), d a s i • fst s i) * F' (T a) = ∑ q : Fin m × Fin m, z q.1 * z q.2 * φ (co (θ * μ q.1 * μ' q.2) U g k) := by
  subst ey
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra B K, algebraMap B K = φ := ⟨φ.toAlgebra, rfl⟩
  obtain ⟨N, fg, H⟩ := h.coords pt
  obtain ⟨N', fg', H'⟩ := h'.coords pt
  obtain ⟨F₀, eq, H⟩ := H (N ⊔ N') le_sup_left
  obtain ⟨F₁, eq', H'⟩ := H' (N ⊔ N') le_sup_right
  obtain ⟨m, z, κ, sum⟩ := AdicMatrixCoefficients.exists_coords inj (fg.sup fg')
  choose A μ hA r₁ using fun q => H (κ q)
  choose A' μ' hA' r₂ using fun q => H' (κ q)
  refine ⟨m, z, μ, μ', fun U g k => by simp only [eq, sum, hA, (r₁ _ U).eq], fun U g k => by simp only [eq', sum, hA', (r₂ _ U).eq], fun U g k len fst snd r d T se ex => ?_⟩
  choose L le se using se
  have key (q q') : co (θ * μ q * μ' q') U g k = ∑ a, κ q (F₀ fun i => ∑ s ∈ .range (len i), d a s i • fst s i) * κ q' (F₁ (T a)) := by
    simp only [hA, hA', map_sum, map_smul, smul_eq_mul]
    rw [pt.expand _ _ (fun i s => A' q' i (snd s i)) d _ fun s => ?_, ← pt.cauchy (rd U) (r₁ q U) (r₂ q' U) le]
    · refine congrArg x (funext fun i => ?_)
      have := se i
      simp only [ser, Prod.mk.injEq, funext_iff] at this
      simp only [this, map_smul, smul_eq_mul]
      exact (sum_getD _ 1 _).symm
    · rw [← hA', show (F₁ fun i => snd (s i) i) = ∑ a, (x fun i => d a (s i) i) • F₁ (T a) from Subtype.ext (by simp [← eq', ex, Algebra.smul_def])]
      simp [hA']
  simp only [eq, eq', sum, key, Finset.sum_mul_sum, ← Fintype.sum_prod_type' (α₁ := Fin m) (α₂ := Fin m), map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring

theorem exists_image {Λ O : Type} [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [CommRing O] [IsLocalRing O] (f : OO Λ →+* K) {o : O →+* OO Λ} (fin : o.Finite) :
    ∃ (B : Type) (_ : CommRing B) (_ : ArtinSoluble.CA.IsCNL B) (φ : B →+* K) (q : OO Λ →+* B), IsLocalHom q ∧ IsLocalHom (q.comp o) ∧ (q.comp o).Finite ∧
      Function.Injective φ ∧ IsPt (q.comp (Sh.lim Λ)) ∧ φ.comp q = f := by
  have : ArtinSoluble.CA.IsCNL (OO Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) from {}
  have := RingHom.ker_isPrime f
  have su := Ideal.Quotient.mk_surjective (I := RingHom.ker f)
  have c := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial _ su
  have pt := isPt (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) (B := OO Λ ⧸ RingHom.ker f) (Sh.Tot.isLim Λ) (q := Ideal.Quotient.mk (RingHom.ker f)) su
  have fn := (RingHom.Finite.of_surjective _ su).comp fin
  exact ⟨_, _, c, f.kerLift, _, .of_surjective _ su,
    ((local_hom_TFAE ((Ideal.Quotient.mk (RingHom.ker f)).comp o)).out 1 5).2 (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ fn.to_isIntegral _)),
    fn, f.kerLift_injective, pt, rfl⟩

theorem lim_mem {Λ : Type} [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] (q : OO Λ →+* B) [IsLocalHom q] {a : StageIndex₂ → Λ} {e : ℕ} (h : ∀ i, a i ∈ maximalIdeal Λ ^ e) :
    q (ultraLimitHom Λ a) ∈ maximalIdeal B ^ e :=
  have : ArtinSoluble.CA.IsCNL (OO Λ) := show ArtinSoluble.CA.IsCNL (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) from {}
  map_pow_le q e (Ideal.mem_map_of_mem q ((ArtinSoluble.UltraRing.mk_mem_pow (A := ArtinSoluble.UltraRing Λ)).2 (.of_forall fun _ => ArtinSoluble.UltraRing.mk_mem_pow.2 (.of_forall fun _ => h _))))

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.SeriesContinuity
