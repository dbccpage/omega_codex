import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalDensity.Torus

noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.AnticyclotomicPlaces
open Filter Topology ArtinSoluble.L.Pow LocalCharacterWeights
open P (padicLogarithm)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {G ι : Type} [CommGroup G] [TopologicalSpace G]

theorem exists_lin (f : Kˣ → ℚ_[p]) (mul : ∀ u v, f (u * v) = f u + f v) (cont : Continuous f) :
    ∃ L : K →ₗ[ℚ_[p]] ℚ_[p], ∀ u : Kˣ, ‖(u : K)‖ = 1 → f u = L (padicLogarithm (u : K)) := by
  have := ultra p K
  have one : f 1 = 0 := by simpa using mul 1 1
  have pow (u) (n : ℕ) : f (u ^ n) = n * f u := by induction n <;> simp [pow_succ, add_mul, *]
  have key {u v : Kˣ} (hu : ‖(u : K)‖ = 1) (hv : ‖(v : K)‖ = 1) (e : padicLogarithm (u : K) = padicLogarithm (v : K)) : f u = f v := by
    have h : ‖((u / v : Kˣ) : K)‖ = 1 := by rw [Units.val_div_eq_div_val, norm_div, hu, hv, div_one]
    have := (HasLog.of_norm p h).padicLog_eq_zero_iff.1 (by simp [(HasLog.of_norm p hu).padicLog_div (.of_norm p hv), e])
    obtain ⟨n, n0, e⟩ := (Units.isOfFinOrder_val.1 this).exists_pow_eq_one
    rw [div_pow, div_eq_one] at e
    simpa [pow, n0.ne'] using congrArg f e
  choose n hn u hu e using exists_padicLog_eq_nat_mul p (eventually_norm p K)
  replace hu (x) : ‖(u x : K)‖ = 1 := hu x
  have np {v : Kˣ} (h : ‖(v : K)‖ = 1) (n : ℕ) : ‖(v ^ n).1‖ = 1 := by rw [Units.val_pow_eq_pow_val, norm_pow, h, one_pow]
  have hl (x) := HasLog.of_norm p (hu x)
  obtain ⟨L, hL⟩ : ∃ L : K → ℚ_[p], ∀ (x : K) (m : ℕ) (v : Kˣ), ‖(v : K)‖ = 1 → padicLogarithm (v : K) = m * x → f v = m * L x := by
    refine ⟨fun x => (n x : ℚ_[p])⁻¹ * f (u x), fun x m v hv k => ?_⟩
    rw [mul_left_comm, eq_inv_mul_iff_mul_eq₀ (mod_cast hn x), ← pow, ← pow]
    exact key (np hv _) (np (hu x) _) (by simp only [Units.val_pow_eq_pow_val, (HasLog.of_norm p hv).padicLog_pow, (hl x).padicLog_pow, k, e]; ring)
  let F : K →+ ℚ_[p] := .mk' L fun x y => by
    have := mul (u x ^ n y) (u y ^ n x)
    rw [hL (x + y) (n x * n y) _ (by rw [Units.val_mul, norm_mul, np (hu x), np (hu y), mul_one]), hL x (n x * n y) _ (np (hu x) _),
      hL y (n x * n y) _ (np (hu y) _), ← mul_add] at this
    · exact mul_left_cancel₀ (by simp [hn]) this
    all_goals push_cast; simp only [((hl _).pow _).padicLog_mul ((hl _).pow _), (hl _).padicLog_pow, e]; ring
  have hF (v : Kˣ) (hv : ‖(v : K)‖ = 1) : f v = F (padicLogarithm (v : K)) := by simpa [F] using hL (padicLogarithm (v : K)) 1 v hv (by simp)
  have hc : Continuous F := continuous_of_continuousAt_zero F fun s hs => by
    have := cont.tendsto' 1 _ (one.trans F.map_zero.symm) hs
    refine (eventually_exists_padicLog_eq p (inter_mem (mem_map.1 this) (eventually_norm p K))).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    change F _ ∈ s
    rw [← hF v hv.2]; exact hv.1
  exact ⟨⟨F.toAddHom, fun a x => show F (a • x) = a • F x from (Padic.denseRange_ratCast p).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) fun q => map_ratCast_smul F ℚ_[p] ℚ_[p] q x⟩, hF⟩

theorem exists_coef (l : Kˣ →ₜ* Multiplicative ℚ_[p]) :
    ∃ a : K, ∀ u : Kˣ, ‖(u : K)‖ = 1 → algebraMap ℚ_[p] _ (l u).toAdd = ∑ σ : Emb p K, σ (padicLogarithm (u : K)) * σ a := by
  obtain ⟨L, h⟩ := exists_lin (fun u => (l u).toAdd) (map_mul l) l.continuous
  obtain ⟨a, rfl⟩ := ((Algebra.traceForm ℚ_[p] K).toDual (traceForm_nondegenerate _ _)).surjective L
  refine ⟨a, fun u hu => (congrArg _ (h u hu)).trans ((trace_eq_sum_embeddings (K := ℚ_[p]) (x := a * padicLogarithm (u : K)) _).trans ?_)⟩
  simp only [mul_comm a, map_mul]

theorem exists_der (C : Type) [Field C] [Algebra (PadicAlgCl p) C] (φ : Kˣ → G) (σ : Emb p K) : ∃ c : G →₀ C, ∀ (f : G → C) (w : Emb p K → C),
    (∀ u : Kˣ, ‖(u : K)‖ = 1 → f (φ u) = ∑ τ : Emb p K, τ (padicLogarithm (u : K)) • w τ) → (c.sum fun g a => a * f g) = w σ := by
  classical
  obtain ⟨c, hc, e⟩ := exists_form (eventually_norm p K) (Pi.single σ 1)
  refine ⟨(c.mapRange (algebraMap _ C) (map_zero _)).mapDomain φ, fun f w h => ?_⟩
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum_mapRange_index (by simp),
    Finsupp.sum, Finset.sum_congr rfl fun u m => by rw [h u (hc u m), Finset.mul_sum], Finset.sum_comm]
  simp only [Finsupp.sum] at e
  simp only [← Algebra.smul_def, smul_smul, ← Finset.sum_smul, e]; simp [Pi.single_apply]

theorem exists_forall_ne {H : Type} [Monoid H] [Fintype ι] (d : ι → H → ℚ_[p]) (add : ∀ i x y (n : ℕ), d i (x * y ^ n) = d i x + n * d i y)
    (h : ∀ i, ∃ x, d i x ≠ 0) : ∃ x, ∀ i, d i x ≠ 0 := by
  have ev (i x y) (h : d i x ≠ 0 ∨ d i y ≠ 0) : ∀ᶠ n : ℕ in cofinite, d i (x * y ^ n) ≠ 0 := by
    simp only [add]
    by_cases e : d i y = 0
    · simp [e, h.neg_resolve_right e]
    exact ((add_right_injective _).comp ((mul_left_injective₀ e).comp Nat.cast_injective)).tendsto_cofinite.eventually (eventually_cofinite_ne 0)
  suffices ∀ s : Finset ι, ∃ x, ∀ i ∈ s, d i x ≠ 0 by simpa using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨y, hy⟩ := h j
    obtain ⟨n, hn⟩ := ((ev j x y (.inr hy)).and (s.eventually_all.2 fun i m => ev i x y (.inl (hx i m)))).exists
    exact ⟨x * y ^ n, by simpa using hn⟩

theorem full [T2Space G] [Finite ι] {K : ι → PField p} [∀ i, FiniteDimensional ℚ_[p] (K i)] (π : ∀ i, (K i).fixingSubgroup →ₜ* G)
    (wide : ∀ f : ∀ i, (K i).fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∃ F : G →ₜ* Multiplicative ℤ_[p], ∀ i s, F (π i s) = f i s) :
    Blk.Full fun i => onUnits (π i) := fun l => by
  obtain ⟨n, h⟩ := (eventually_all (l := atTop) (p := fun u (n : ℕ) => ∀ x, ‖(p : ℚ_[p]) ^ n * (l u x).toAdd‖ ≤ 1) |>.2 fun u => by
    obtain ⟨B, h⟩ := CharacterCase.DL.bounded (l u)
    filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.mul_const B).eventually_le_const (u := 1) (by simp)] with n k x
    grw [norm_mul, h, k]).exists
  have this u : ∃ f : (K u).fixingSubgroup →ₜ* Multiplicative ℤ_[p], ∀ x, ((onUnits f x).toAdd : ℤ_[p]) = (p : ℚ_[p]) ^ n * (l u x).toAdd := by
    obtain ⟨a, c, e⟩ : ∃ a : _ → ℤ_[p], Continuous a ∧ ∀ x, a x = (p : ℚ_[p]) ^ n * (l u x).toAdd :=
      ⟨fun x => ⟨_, h u x⟩, (continuous_const.mul (continuous_toAdd.comp (map_continuous (l u)))).subtype_mk _, fun _ => rfl⟩
    have add x y : a (x * y) = a x + a y := PadicInt.ext (by simp [e, mul_add])
    have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
    obtain ⟨f, k⟩ := onUnits_surjective (K := K u) ⟨.mk' (fun x => Multiplicative.ofAdd (a x)) add, c⟩
    exact ⟨f, k ▸ e⟩
  choose f hf using this
  obtain ⟨L, e⟩ := wide f
  refine ⟨⟨.mk' (fun g => .ofAdd (((p : ℚ_[p]) ^ n)⁻¹ * ((L g).toAdd : ℤ_[p]))) (by simp [mul_add]),
    continuous_ofAdd.comp (continuous_const.mul (continuous_subtype_val.comp (continuous_toAdd.comp (map_continuous L))))⟩, fun u x => ?_⟩
  show ((p : ℚ_[p]) ^ n)⁻¹ * ((L (π u (art _ x))).toAdd : ℤ_[p]) = (l u x).toAdd
  rw [e, ← onUnits_apply, hf, inv_mul_cancel_left₀ (NeZero.ne _)]

end ArtinSoluble.L.LagrangianBundles.AnticyclotomicPlaces
