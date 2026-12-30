import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.PrescribedWhittakerWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Preliminaries.Closure
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Tower.FourierSum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion
open GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds (localComponent_adelicBlockEmbed₂ archComponent_adelicBlockEmbed)
open GeneralLinearForms.Proofs₂.ClosurePreservation (act_eq comm bound act_cont moderateGrowth_act avg_sum co_cont)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem archComponent_eq_one_of_near_zero₃ {n : ℕ} {S : Set (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem near_on {n : ℕ} {S : Finset (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : IsTrivialOffPlaces S y := ⟨archComponent_eq_one_of_near_zero₃ h, h.2.1⟩

theorem near_mono {n : ℕ} {S S' : Set (Pl k)} {M M' : (Ad k)ˣ} {ε : ℝ} {y : G k n} (h : Near S ε M y) (hS : S ⊆ S')
    (hM : ∀ u, ‖pv u M.val‖ ≤ ‖pv u M'.val‖) : Near S' ε M' y :=
  ⟨h.1, fun u hu => h.2.1 u fun hs => hu (hS hs), fun u => ⟨(h.2.2 u).1, fun a b => ((h.2.2 u).2 a b).trans (hM u)⟩⟩

theorem near_one {n : ℕ} (S : Set (Pl k)) (M : (Ad k)ˣ) : Near S 0 M (1 : G k n) := by
  refine ⟨by rw [map_one, Units.val_one, sub_self, norm_zero], fun v _ => map_one _,
    fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => ?_⟩⟩
  rw [map_one]; simp

theorem comm_on (c : St_cmp) {n : ℕ} {S : Finset (Pl k)} {x y : G k n} (hx : Ofs S x) (hy : IsTrivialOffPlaces S y) :
    x * y = y * x :=
  comm c (Or.inr hy.1) fun v => by
    by_cases hv : v ∈ S
    · exact Or.inl (hx v hv)
    · exact Or.inr (hy.2 v (by simpa using hv))

theorem smoothWeighted_act (c : St_cmp) (ht : St_ht) {S : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y)
    {F : G k (m + 1) → ℂ} {r : ℕ} (h : SmW r F) : SmW r (act μ F) := by
  intro N
  obtain ⟨C, hC⟩ := h N
  obtain ⟨C', h'⟩ := bound ht μ r C
  refine ⟨C', fun y g hy => ?_⟩
  have := h' (fun x => ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * N.choose j * F (x * jE (y ^ j)))
    (‖y.val - 1‖ ^ N) g (by positivity) (fun x => hC y x hy)
  refine le_of_eq_of_le (congrArg _ ?_) this
  simp only [act_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc g, mul_assoc g, comm c (Or.inr (hμ x hx).1) fun v => Or.inl (((c k (m + 1)).jE (y ^ j)).2 v)]
  ring

theorem o_tr (c : St_cmp) {S : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y)
    {F : G k (m + 1) → ℂ} (x : G k (m + 1)) (hx : Ofs S x) (w : ℂ) (h : ∀ g, F (g * x) = w * F g)
    (g : G k (m + 1)) : act μ F (g * x) = w * act μ F g := by
  rw [act_eq, act_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mul_assoc, comm_on c hx (hμ y hy), ← mul_assoc, h]; ring

theorem o_sat (c : St_cmp) (hc : St_cos) {S : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ}
    (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) {F : G k (m + 1) → ℂ} {u : Pl k} (hu : u ∉ S) {a : Multiset ℂ}
    (h : Sat u F a) : Sat u (act μ F) a := by
  have hx : ∀ κ : GL (Fin (m + 1)) (u.adicCompletion k), Ofs S (finitePlaceEmbedding u κ : G k (m + 1)) :=
    fun κ v hv => ((c k (m + 1)).jF u κ).2.2 v fun e => hu (e ▸ hv)
  refine ⟨h.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · have := o_tr (F := F) c hμ (finitePlaceEmbedding u κ) (hx κ) 1 (fun g => by rw [h.2.1 κ hκ, one_mul]) g
    rwa [one_mul] at this
  · have hf := GeneralLinearForms.Proofs₂.FourierCoefficientFifthPart.orb_fin hc k u (m + 1) i ϖ hϖ hi
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf]
    simp only [act_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have h2 := h.2.2 ϖ hϖ i hi (g * y)
    rw [hecke, finsum_mem_eq_finite_toFinset_sum _ hf] at h2
    rw [← Finset.mul_sum]
    have e : ∑ x ∈ hf.toFinset, F (g * finitePlaceEmbedding u x.out * y) = ∑ x ∈ hf.toFinset, F (g * y * finitePlaceEmbedding u x.out) :=
      Finset.sum_congr rfl fun x _ => by rw [mul_assoc, comm_on c (hx _) (hμ y hy), ← mul_assoc]
    rw [e, h2]; ring

theorem o_lev (c : St_cmp) {S : Finset (Pl k)} {μ : G k (m + 1) →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y)
    {F : G k (m + 1) → ℂ} (hF : Continuous F) {M M' : (Ad k)ˣ} (hM : IsModulus₂ S M) (hM' : IsModulus₂ S M')
    (h : Lev Set.univ M F) (h' : Lev S M' (act μ F)) : Lev Set.univ M' (act μ F) := by
  refine (c k (m + 1)).lev _ _ _ (act_cont μ hF) fun v _ => ?_
  intro y g hy
  by_cases hv : v ∈ S
  · exact h' y g (near_mono hy (by simpa using hv) fun _ => le_rfl)
  · have hn : Near Set.univ 0 M y := by
      refine ⟨hy.1, fun u hu => absurd trivial hu, fun u => ⟨(hy.2.2 u).1, fun a b => ?_⟩⟩
      by_cases e : u = v
      · subst e
        rw [hM.2.2 u (by simpa using hv), ← hM'.2.2 u (by simpa using hv)]
        exact (hy.2.2 u).2 a b
      · rw [hy.2.1 u (by simpa using e)]; simp
    have := o_tr (F := F) c hμ y (fun u hu => hy.2.1 u (by
      simp only [Set.mem_singleton_iff]; rintro rfl; exact hv hu)) 1 (fun g => by rw [h y g hn, one_mul]) g
    rwa [one_mul] at this

variable [AdeleTopologyProperties k]

theorem ty (hM : St_mat) (ha : St_avg) {n : ℕ} {F : G k n → ℂ} {c : k} {p : ℕ} (hc : Continuous F) (hq : IsInvariantRationalUnipotentFromRow p F)
    (hz : ∀ y g, IsUnipotentTrivialColumns₂ (p + 1) y → F (y * g) = psi (algebraMap k _ c * sup p y) * F g) (y g : G k n) (hy : IsUnipotentTrivialColumns₂ p y) :
    avg (fun x : Fin p → Ad k => F (col p x * (y * g))) =
      psi (algebraMap k _ c * sup p y) * avg (fun x : Fin p → Ad k => F (col p x * g)) := by
  have hm := hM (Ad k) n
  obtain ⟨x₀, y', hy', rfl⟩ := hm.zc p y hy
  have hs : sup p (y' * col p x₀) = sup p y' := by
    rw [hm.sup p _ _ hy'.1 (hm.col p x₀ 0).1.1, (hm.col p x₀ 0).2.2 p]; simp
  have e : ∀ x : Fin p → Ad k, F (col p x * (y' * col p x₀ * g)) =
      psi (algebraMap k _ c * sup p y') * F (col p (x + x₀) * g) := fun x => by
    have hn := hm.nor p (p + 1) (col p x)⁻¹ y' (by omega)
      ((hm.qs p).2.2 _ (GeneralLinearForms.Proofs₂.MirabolicTowerExpansion.mirabolic_zs hm (hm.col p x 0).1)) hy'
    rw [inv_inv] at hn
    have e1 : col p x * (y' * col p x₀ * g) = (col p x * y' * (col p x)⁻¹) * (col p (x + x₀) * g) := by
      rw [(hm.col p x x₀).2.1]; group
    rw [e1, hz _ _ hn.1, hn.2 (by omega)]
  simp_rw [e, hs]
  have h1 := (ha k (Fin p)).shift (fun x => F (col p x * g)) x₀
    (hc.comp ((GeneralLinearForms.Proofs₂.MatrixMapContinuity.cont_col p).mul continuous_const)) (GeneralLinearForms.Proofs₂.MirabolicTowerExpansion.per_F0 hM hq g)
  rw [← h1]
  unfold avg
  rw [integral_const_mul]

end GeneralLinearForms.Proofs₂.TestVectorFinitePlaces
