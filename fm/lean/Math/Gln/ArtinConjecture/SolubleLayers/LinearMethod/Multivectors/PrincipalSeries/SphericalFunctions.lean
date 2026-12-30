import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.PrincipalSeries.InvariantPairing
noncomputable section
namespace ArtinSoluble.L.Multivectors.PS
open Filter Topology
attribute [local irreducible] PS.K0
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {R : Type} [CommRing R] [Algebra ℂ_[p] R]
  {J : Subgroup (GL (Fin N) K)} (Λ : Line K N) {η : Fin N → Kˣ →* Rˣ} {f : GL (Fin N) K → R}

def Small (ϰ : J →* ℂ_[p]ˣ) (c : ℕ) : Prop := CongruenceSubgroupOfDepth K N c ≤ J ∧ ∀ u : J, u.1 ∈ CongruenceSubgroupOfDepth K N c → ϰ u = 1

theorem eventually_small (o : IsOpen (J : Set (GL (Fin N) K))) {ϰ : J →* ℂ_[p]ˣ} (h : IsLocallyConstant ϰ) : ∀ᶠ c in atTop, Small ϰ c := by
  obtain ⟨V, m, le⟩ := (mem_nhds_induced Subtype.val (1 : J) _).1 (h.eventually_eq 1)
  exact (basis.eventually_subset (o.mem_nhds J.one_mem)).and ((basis.eventually_subset m).mono fun _ s u m => (le (s m)).trans ϰ.map_one)

theorem comb_avg [CompactSpace J] {X : Type} (x : X →₀ R) {f : X → J → R} (h : ∀ g, IsLocallyConstant (f g)) :
    (comb x fun g => avg p (f g)) = avg p fun k => comb x (f · k) := by
  simp only [comb, Finsupp.sum, ← x.support.sum_coe_sort, smul_eq_mul, mul_avg (h _)]
  exact (sum_avg fun g : x.support => (h g).comp (x g * ·)).symm

theorem finite_avg (le : J ≤ K0 K N) {ϰ : J →* ℂ_[p]ˣ} {c} (sm : Small ϰ c) (s g) : ∃ (I : Type) (_ : Fintype I) (u : I → J) (a : I → ℂ_[p]),
    ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R] (F : _ → R), Inv (!s) c F →
      (avg p fun k : J => (ϰ k : ℂ_[p])⁻¹ • F (onSide s k.1 g)) = ∑ i, a i • F (onSide s (u i).1 g) := by
  obtain ⟨n, l, a, b⟩ := ((eventually_ge_atTop c).and ((eventually_conj g c).and (eventually_conj g⁻¹ c))).exists
  have := Subgroup.fintypeOfIndexNeZero (relIndex_ne (isOpen_congruenceSubgroupOfDepth (c := n)) le)
  refine ⟨_, this, Quotient.out, fun q => (((CongruenceSubgroupOfDepth K N n).subgroupOf J).index : ℂ_[p])⁻¹ * (ϰ q.out : ℂ_[p])⁻¹, fun R _ _ F h =>
    (avg_eq (U := (CongruenceSubgroupOfDepth K N n).subgroupOf J) fun u m k => ?_).trans (by simp only [Finset.smul_sum, mul_smul])⟩
  refine congrArg₂ (· • ·) (by rw [map_mul, sm.2 u (Kc_antitone l m), mul_one]) ?_
  cases s
  · simpa [mul_assoc] using congrFun (h _ (b u.1 (Subgroup.mem_subgroupOf.1 m))) (k * g)
  · simpa [mul_assoc] using congrFun (h _ (a _ (conj_mem (le k.2) (Subgroup.mem_subgroupOf.1 m)))) (g * k)

section
variable {M M' : Type} [AddCommGroup M] [Module ℂ_[p] M] [AddCommGroup M'] [Module ℂ_[p] M'] [Module R M] [Module R M']
  [IsScalarTower ℂ_[p] R M] [IsScalarTower ℂ_[p] R M'] {F : GL (Fin N) K → M} (h : IsLocallyConstant F)
include h

theorem lc_mean : IsLocallyConstant fun k : Λ.J => (Λ.ϰ k : ℂ_[p])⁻¹ • F k := Λ.smooth.comp₂ (h.comp_continuous continuous_subtype_val) (·.1⁻¹ • ·)

theorem lin_mean (l : M →ₗ[R] M') : l (Λ.mean F) = Λ.mean fun k => l (F k) :=
  (lin_avg (lc_mean Λ h) l).trans (congrArg _ (funext fun _ => l.map_smul_of_tower _ _))

theorem mean_side (s) (k : Λ.J) : (Λ.mean fun g => F (onSide s k.1 g)) = (Λ.ϰ k : ℂ_[p]) • Λ.mean F := by
  refine Eq.trans ?_ (lin_mean Λ h (LinearMap.lsmul ℂ_[p] M (Λ.ϰ k))).symm
  have l := lc_mean Λ (h.comp (LinearMap.lsmul ℂ_[p] M (Λ.ϰ k)))
  cases s
  · exact avg_shift l k 1 (by simp [smul_smul])
  · exact avg_shift l 1 k (by simp [smul_smul, mul_right_comm])
end

theorem mean_apply {χ : UpperBorel K N →* R} (v : Ind χ) (x) : (Λ.mean fun k => tr k v).1 x = Λ.mean fun k => v.1 (x * k) :=
  lin_mean Λ ((hasLevel_translate₂ v).lc fun k => k) (.proj x ∘ₗ (Ind χ).subtype)

theorem exists_formula (g) : ∃ (I : Type) (_ : Fintype I) (a : I → ℂ_[p]) (d : I → Fin N → Kˣ), ∀ (R : Type) [CommRing R] [Algebra ℂ_[p] R]
    (η : Fin N → Kˣ →* Rˣ) f, Λ.Eigen η f → f 1 = 1 → (Λ.mean fun k => f (k * g)) = ∑ i, a i • ∏ k, (η k (d i k) : R) ∨ ∃ x ∉ cell Λ.J, f x ≠ 0 := by
  obtain ⟨c, s⟩ := (eventually_small Λ.isOpen Λ.smooth).exists
  obtain ⟨I, _, u, a, h⟩ := finite_avg (le_K0 Λ.int) s false g
  choose! b k e using fun i (m : (u i).1 * g ∈ cell Λ.J) => show ∃ (b : UpperBorel K N) (k : Λ.J), (u i).1 * g = b * k from m.imp fun _ ⟨k, m, e⟩ => ⟨⟨k, m⟩, e⟩
  classical
  refine ⟨I, ‹_›, fun i => a i * if (u i).1 * g ∈ cell Λ.J then Λ.ϰ (k i) * ∏ j : Fin N, md (dg j (b i)) ^ (j.rev : ℕ) else 0, fun i j => dg j (b i),
    fun R _ _ η f E one => or_iff_not_imp_right.2 fun z =>
      (h R f fun u m => funext fun g => by simp [E.right g ⟨u, s.1 m⟩, s.2 ⟨u, s.1 m⟩ m]).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [mul_smul, onSide]
  split_ifs with m
  · rw [e i m, E.right, ← mul_one (b i).1, ((inPrincipalSeries_iff η).1 E.1).2, one, mul_one, chi_apply, Finset.prod_smul, mul_smul]
  · rw [not_not.1 fun n => z ⟨_, m, n⟩, zero_smul]

variable {Λ}

theorem exists_vector {ω} (h : Λ.IsSph η ω) : ∃ (f : Ind (chi η)) (x : _), Λ.Eigen η f.1 ∧ f.1 x = 1 ∧ ∀ g, ω g = Λ.mean fun k => f.1 (x * k * g) :=
  let ⟨f, e, ⟨x, o⟩, _, s⟩ := h.line; ⟨⟨f, (inPrincipalSeries_iff η).1 e.1⟩, x, e, o, fun g => by rw [s, o, mul_one]⟩

theorem exists_isSph (sm : SmoothChars η) (fit : ∀ (b : UpperBorel K N) m, ∏ i, (η i (dg i b) : R) = algebraMap ℂ_[p] R (Λ.ϰ ⟨b, m⟩))
    (supp : ∀ f, Λ.Eigen η f → ∀ k ∈ K0 K N, f k ≠ 0 → k ∈ cell Λ.J) :
    ∃ f, Λ.Eigen η f ∧ f 1 = 1 ∧ (¬∃ x ∉ cell Λ.J, f x ≠ 0) ∧ Λ.IsSph η fun g => Λ.mean fun k => f (k * g) := by
  obtain ⟨c, s⟩ := (eventually_small Λ.isOpen Λ.smooth).exists
  obtain ⟨f, one, r, z⟩ := exists_cellFn (χ := chi η) ((algebraMap ℂ_[p] R).toMonoidHom.comp ((Units.coeHom _).comp Λ.ϰ)) s.1
    (fun u m => by simp [s.2 u m]) (by
      rintro b ⟨_, m⟩ rfl
      simpa [chi_apply, modulus_eq_one_of_norm_eq_one (norm_diagonal_eq_one_of_mem_K0 (le_K0 Λ.int m) _)] using fit b m)
  have E : Λ.Eigen η f.1 := ⟨(inPrincipalSeries_iff η).2 f.2, fun g k => by rw [r, Algebra.smul_def, mul_comm]; rfl⟩
  have un : ∀ f', Λ.Eigen η f' → ∀ g, f' g = f' 1 * f.1 g := fun f' E' g => by
    have l := ((inPrincipalSeries_iff η).1 E'.1).2
    by_cases m : g ∈ cell Λ.J
    · obtain ⟨b, k, m, rfl⟩ := m
      rw [E'.right _ ⟨k, m⟩, E.right _ ⟨k, m⟩, ← mul_one b.1, l, f.2.2, one, mul_one, mul_smul_comm, mul_comm]
    obtain ⟨b, k, h, rfl⟩ := iwasawa g
    rw [z _ m, l, not_not.1 fun n => m ((cell_left b).2 (supp f' E' k h n)), mul_zero, mul_zero]
  refine ⟨f, E, one, fun ⟨x, a, b⟩ => b (z x a), sm, f, E, ⟨1, one⟩, fun f' e => ⟨f' 1, funext (un f' e)⟩, fun x g => ?_⟩
  simpa only [mean_apply, one_mul, tr_apply] using un _ ⟨(inPrincipalSeries_iff η).2 (Λ.mean fun k => tr k (tr g f)).2, fun x k => by
    simpa only [mean_apply, onSide, mul_assoc] using mean_side Λ ((lv (tr g f)).lc (x * ·)) false k⟩ x

end ArtinSoluble.L.Multivectors.PS
