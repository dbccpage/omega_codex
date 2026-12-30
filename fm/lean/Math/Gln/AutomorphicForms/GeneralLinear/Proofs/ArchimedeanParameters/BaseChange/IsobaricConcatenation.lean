import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.UnitaryWeakLifts
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ParameterBaseChange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.ArchimedeanParameters

theorem nth_mul (n : ℕ) (α e : ℂ) : Polynomial.nthRoots n (α ^ n * e) = (Polynomial.nthRoots n e).map (α * ·) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Polynomial.nthRoots_zero]
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq e hn
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  rw [hζ.nthRoots_eq hβ, hζ.nthRoots_eq (α := α * β) (by rw [mul_pow, hβ]), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp]; ring

theorem multiset_bind_finset_sum₃ {ι α β : Type*} (s : Finset ι) (m : ι → Multiset α) (g : α → Multiset β) :
    (∑ i ∈ s, m i).bind g = ∑ i ∈ s, (m i).bind g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]

theorem multiset_map_finset_sum_eq {ι α β : Type*} (s : Finset ι) (m : ι → Multiset α) (g : α → β) :
    (∑ i ∈ s, m i).map g = ∑ i ∈ s, (m i).map g := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, ih]

theorem ten_finset_sum {ι : Type*} (s : Finset ι) (a : Multiset ℂ) (X : ι → Multiset ℂ) :
    ten a (∑ i ∈ s, X i) = ∑ i ∈ s, ten a (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert x s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [ten, Multiset.map_add, Multiset.bind_add]

theorem bind_pair_neg_eq_map_add_add_map_sub (P : Multiset ℂ) (x : ℂ) :
    (P.bind fun z => ({x, -x} : Multiset ℂ).map (z + ·)) = P.map (· + x) + P.map (· - x) := by
  have : ∀ z : ℂ, ({x, -x} : Multiset ℂ).map (z + ·) = (z + x) ::ₘ {z - x} := by
    intro z
    simp [Multiset.insert_eq_cons, sub_eq_add_neg]
  simp only [this]
  rw [Multiset.bind_cons, Multiset.bind_singleton]

section fields
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem ind_eq (b : Sys K) (v : Pl k) (T : Finset (Pl K)) (hT : ∀ w, w ∈ T ↔ w.under (𝓞 k) = v) :
    ind K b v = ∑ w ∈ T, (b w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 k))) := by
  have : {w : Pl K | w.under (𝓞 k) = v} = ↑T := by ext w; simp [hT]
  unfold ind
  rw [this, finsum_mem_coe_finset]

theorem ind_congr (b b' : Sys K) (v : Pl k) (h : ∀ w : Pl K, w.under (𝓞 k) = v → b w = b' w) : ind K b v = ind K b' v := by
  unfold ind
  exact finsum_mem_congr rfl fun w hw => by rw [h w hw]

theorem sum_induced_eq_tensor_induced {ι : Type*} [Fintype ι] (v : Pl k) (T : Finset (Pl K)) (hT : ∀ w, w ∈ T ↔ w.under (𝓞 k) = v) (a : Multiset ℂ)
    (b : ι → Sys K) (e : Pl K → ℂ) (h : ∀ w : Pl K, w.under (𝓞 k) = v → ∑ i, b i w = a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k))) :
    ∑ i, ind K (fun w => (b i w).map (· * e w)) v = ten a (ind K (SatakeSystemBackground.ch e) v) := by
  simp_rw [ind_eq _ v T hT]
  rw [Finset.sum_comm, ten_finset_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [← multiset_bind_finset_sum₃, ← multiset_map_finset_sum_eq, h w ((hT w).1 hw), Multiset.map_map, Multiset.bind_map]
  simp only [ten, SatakeSystemBackground.ch, Multiset.singleton_bind, Function.comp]
  exact Multiset.bind_congr fun α _ => nth_mul _ α (e w)

theorem ev_down {P : Pl K → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ v : Pl k in cofinite, ∀ w : Pl K, w.under (𝓞 k) = v → P w := by
  have h' : {w | ¬ P w}.Finite := h
  refine (h'.image fun w : Pl K => w.under (𝓞 k)).subset ?_
  intro v hv
  by_contra hn
  exact hv fun w hw => by
    by_contra hp
    exact hn ⟨w, hp, hw⟩

theorem ev_of {P : Pl k → Prop} (S : Finset (Pl k)) (h : ∀ v ∉ S, P v) : ∀ᶠ v in cofinite, P v := by
  refine S.finite_toSet.subset fun v hv => ?_
  by_contra hn
  exact hv (h v hn)
end fields

section cat
variable {F : Type} [Field F] [NumberField F]
def cat (r : ℕ) (Y : Fin r → RealIsobaricSum F) : RealIsobaricSum F :=
  ⟨∑ i, (Y i).r, fun j => (Y (finSigmaFinEquiv.symm j).1).f (finSigmaFinEquiv.symm j).2, fun j => (Y (finSigmaFinEquiv.symm j).1).x (finSigmaFinEquiv.symm j).2⟩

theorem cat_sum {M : Type*} [AddCommMonoid M] (r : ℕ) (Y : Fin r → RealIsobaricSum F) (g : (i : Fin r) → Fin (Y i).r → M) :
    ∑ j : Fin (∑ i, (Y i).r), g (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 = ∑ i, ∑ j, g i j := by
  rw [finSigmaFinEquiv.symm.sum_comp (fun p : (i : Fin r) × Fin (Y i).r => g p.1 p.2), Fintype.sum_sigma]

theorem cat_sat (r : ℕ) (Y : Fin r → RealIsobaricSum F) (v : Pl F) (c : Fin r → Multiset ℂ) (h : ∀ i, (Y i).HasIsobaricSatakeParameters v (c i)) :
    (cat r Y).HasIsobaricSatakeParameters v (∑ i, c i) := by
  choose b hb using h
  refine ⟨fun j => b (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2, fun j => (hb _).1 _, ?_⟩
  have := cat_sum r Y (fun i j => (b i j).map fun z : ℂ => z * (q v ^ (-(Y i).x j) : ℝ))
  refine Eq.trans ?_ this.symm
  exact Finset.sum_congr rfl fun i _ => (hb i).2
end cat

end GeneralLinearForms.Proofs₂.ParameterBaseChange
