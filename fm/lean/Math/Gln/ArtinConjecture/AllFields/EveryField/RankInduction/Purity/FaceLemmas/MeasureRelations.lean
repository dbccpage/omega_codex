import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.MeasureRelations
open ArtinSoluble ArtinSoluble.CA IsLocalRing Iwasawa Filter MC
variable {p m : ℕ} [Fact p.Prime] {A B G k : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing k] [CommGroup G] [TopologicalSpace G]

def cf (j : ℤ) : 𝕆 B →ₗ[B] B := (𝕆.isLinear_coeff j).mk' _
theorem coeff_sum {ι : Type} (s : Finset ι) (x : ι → 𝕆 B) (j) : (∑ i ∈ s, x i).coeff j = ∑ i ∈ s, (x i).coeff j := map_sum (cf j) x s
theorem coeff_smul (b : B) (x : 𝕆 B) (j) : (algebraMap B _ b * x).coeff j = b * x.coeff j := Algebra.smul_def b x ▸ (cf j).map_smul b x

variable (f : A →+* B) [IsLocalHom f]

theorem coeff_measureMap_apply (θ : 𝔸 A G) (U g j) : co (measureRingMap f θ) U g j = f (co θ U g j) := by rw [co, measureRingMap, coeff_proj_mapCoeff, 𝕆.coeff_map, co]

theorem co_comb {ι : Type} [Fintype ι] (b : ι → B) (μ : ι → 𝔸 B G) (U g j) : co (∑ i, algebraMap B (𝕆 B) (b i) • μ i) U g j = ∑ i, b i * co (μ i) U g j := by
  simp only [co, ← coeff_smul, ← coeff_sum, map_sum, map_smul]; congr 1; simp [-algebraMap_smul]

theorem span_ser (fin : f.Finite) : ∃ (n : ℕ) (b : Fin n → B), ∀ x : 𝕆 B, ∃ y : Fin n → 𝕆 A, x = ∑ i, algebraMap B _ (b i) * 𝕆.map f (y i) := by
  algebraize [f]
  obtain ⟨n, b, sp⟩ := Module.Finite.exists_fin (R := A) (M := B)
  have one (I : Ideal A) (c) (m : c ∈ I.map f) : ∃ a : Fin n → A, c = ∑ i, b i * f (a i) ∧ ∀ i, a i ∈ I := by
    obtain ⟨a, m, e⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum I b c).1 (by rwa [sp, Ideal.smul_top_eq_map])
    exact ⟨a, by rw [← e, Finsupp.sum_fintype _ _ (by simp)]; exact Finset.sum_congr rfl fun i _ => mul_comm (f _) _, m⟩
  have two (N : ℕ) (c) : ∃ a : Fin n → A, c = ∑ i, b i * f (a i) ∧ ∀ e < N, c ∈ (maximalIdeal A ^ e).map f → ∀ i, a i ∈ maximalIdeal A ^ e := by
    induction N with
    | zero => simpa using one ⊤ c (by simp [Ideal.map_top])
    | succ N h =>
      by_cases m : c ∈ (maximalIdeal A ^ N).map f
      · exact (one _ c m).imp fun a h => ⟨h.1, fun e l _ i => Ideal.pow_le_pow_right (by omega) (h.2 i)⟩
      · exact h.imp fun a h => ⟨h.1, fun e l k => h.2 e ((Nat.le_of_lt_succ l).lt_of_ne fun z => m (z ▸ k)) k⟩
  choose a eq sm using two
  refine ⟨n, b, fun x => ?_⟩
  choose y h using fun i => (𝕆.exists_iff (c := fun j => a j.natAbs (x.coeff j) i)).2 fun e => by
    obtain ⟨N, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := (maximalIdeal A ^ e).map f) (by
      rw [Ideal.radical_eq_sInf]
      refine le_sInf fun P ⟨l, q⟩ => (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f fin.to_isIntegral P ?_)).ge
      rw [← (maximalIdeal.isMaximal A).eq_of_le (q.comap f).ne_top ((q.comap f).le_of_pow_le (Ideal.le_comap_of_map_le l))]; infer_instance) (maximalIdeal B).fg_of_isNoetherianRing
    filter_upwards [(𝕆.exists_iff (c := (x.coeff ·))).1 ⟨x, fun _ => rfl⟩ N, eventually_lt_atBot (-e : ℤ)] with j m l using sm _ _ e (by omega) (le m) i
  exact ⟨y, 𝕆.ext fun j => by simp only [coeff_sum, coeff_smul, 𝕆.coeff_map, h, ← eq]⟩

variable (G) in
open Kernel (piEquiv piEquiv_mapCoeff) in
theorem span_meas [IsFiniteZpModule p G] (fin : f.Finite) : ∃ (n : ℕ) (b : Fin n → B), ∀ μ : 𝔸 B G, ∃ ν : Fin n → 𝔸 A G, μ = ∑ i, algebraMap B (𝕆 B) (b i) • measureRingMap f (ν i) := by
  choose n b y h using span_ser f fin
  have c (x : 𝔸 A G) (j) : piEquiv (𝕆 B) G (measureRingMap f x) j = 𝕆.map f (piEquiv (𝕆 A) G x j) := piEquiv_mapCoeff ..
  refine ⟨n, b, fun μ => ⟨fun i => (piEquiv (𝕆 A) G).symm fun j => y (piEquiv (𝕆 B) G μ j) i, (piEquiv (𝕆 B) G).injective (funext fun j => ?_)⟩⟩
  simp only [map_sum, LinearEquiv.map_smul, Finset.sum_apply, Pi.smul_apply, c, LinearEquiv.apply_symm_apply, smul_eq_mul, ← h]

theorem descend [IsFiniteZpModule p G] (fin : f.Finite) (φ : B →+* k) (x x' : Fin m → k) (μ μ' : Fin m → 𝔸 B G) (u : 𝔸 A G) :
    ∃ (n : ℕ) (y y' : Fin n → k) (ν ν' : Fin n → 𝔸 A G), ∀ U g j, ∑ i, x i * φ (co (μ i) U g j) = ∑ i, y i * φ (f (co (ν i) U g j)) ∧
      ∑ i, x' i * φ (co (μ' i) U g j) = ∑ i, y' i * φ (f (co (ν' i) U g j)) ∧
      ∑ i : Fin m × Fin m, x i.1 * x' i.2 * φ (co (measureRingMap f u * μ i.1 * μ' i.2) U g j) = ∑ i : Fin n × Fin n, y i.1 * y' i.2 * φ (f (co (u * ν i.1 * ν' i.2) U g j)) := by
  choose n b ν h using span_meas G f fin
  have e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  have key (x : Fin m → k) (μ : Fin m → 𝔸 B G) : ∃ (y : Fin (m * n) → k) (ν : Fin (m * n) → 𝔸 A G), ∀ w U g j,
      ∑ i, x i * φ (co (w * μ i) U g j) = ∑ i, y i * φ (co (w * measureRingMap f (ν i)) U g j) := by
    refine ⟨fun i => x (e i).1 * φ (b (e i).2), fun i => ν (μ (e i).1) (e i).2, fun w U g j => ?_⟩
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [h (μ i)]
    simp only [e.apply_symm_apply, Finset.mul_sum, mul_smul_comm, co_comb, map_sum, φ.map_mul, mul_assoc]
  obtain ⟨⟨y, ν, a⟩, y', ν', a'⟩ := And.intro (key x μ) (key x' μ')
  refine ⟨_, y, y', ν, ν', fun U g j => ⟨by simpa only [one_mul, coeff_measureMap_apply] using a 1 U g j, by simpa only [one_mul, coeff_measureMap_apply] using a' 1 U g j, ?_⟩⟩
  simp only [Fintype.sum_prod_type, mul_assoc (x _), ← Finset.mul_sum, a']
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [mul_left_comm (x _), ← Finset.mul_sum, mul_right_comm _ (μ _), a]
  simp only [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  rw [← coeff_measureMap_apply f, map_mul, map_mul, mul_right_comm (measureRingMap f u)]; ring

theorem rel_ser (M : Submodule B (Fin m → B)) {x : Fin m → 𝕆 B} (h : ∀ j, (fun i => (x i).coeff j) ∈ M) (y : 𝕆 B) (j) : (fun i => (y * x i).coeff j) ∈ M := by
  refine (Submodule.Quotient.mk_eq_zero M).1 (IsHausdorff.haus' (I := maximalIdeal B) _ fun e => SModEq.zero.2 ?_)
  have ev (x : 𝕆 B) := (𝕆.exists_iff (c := (x.coeff ·))).1 ⟨x, fun _ => rfl⟩ e
  obtain ⟨a, sm⟩ := eventually_atBot.1 ((ev y).and (eventually_all.2 fun i => ev (x i)))
  have z : M.mkQ (∑ l ∈ .Icc a (j - a), y.coeff l • fun i => (x i).coeff (j - l)) = 0 := (Submodule.Quotient.mk_eq_zero M).2 (sum_mem fun _ _ => M.smul_mem _ (h _))
  rw [← M.mkQ_apply, ← sub_zero (M.mkQ _), ← z, ← map_sub, LinearMap.pi_apply_eq_sum_univ]
  exact sum_mem fun i _ => Submodule.smul_mem_smul (by simpa using 𝕆.coeff_mul (a := a) (b := a) (fun l h => (sm l h.le).1) (fun l h => (sm l h.le).2 i) j) trivial

theorem rel_meas (φ : B →+* k) {x : Fin m → k} {μ : Fin m → 𝔸 B G} {U} (h : ∀ g j, ∑ i, x i * φ (co (μ i) U g j) = 0) (w g j) : ∑ i, x i * φ (co (w * μ i) U g j) = 0 := by
  let L : (Fin m → B) →ₛₗ[φ] k := ⟨⟨fun b => ∑ i, x i * φ (b i), by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Finset.mul_sum, mul_left_comm]⟩
  simp only [co, map_mul, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum, coeff_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (QuotientGroup.forall_mk.2 fun a _ => rel_ser (LinearMap.ker L) (h (a⁻¹ * g)) _ j)

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas.MeasureRelations
