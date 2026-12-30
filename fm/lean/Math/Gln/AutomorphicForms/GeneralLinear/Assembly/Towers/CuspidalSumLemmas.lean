import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k]

theorem ev_notMem (S : Finset (Pl k)) : ∀ᶠ v in cofinite, v ∉ S := S.eventually_cofinite_notMem

theorem IsUnimodularCuspidalOff.mono {S T : Finset (Pl k)} {c : Sys k} (h : IsUnimodularCuspidalOff S c) (st : S ⊆ T) : IsUnimodularCuspidalOff T c :=
  ⟨h.1.imp fun _ hf v hv => hf v fun x => hv (st x), fun v hv => h.2 v fun x => hv (st x)⟩

theorem IsUnimodularCuspidalOff.tm {S : Finset (Pl k)} {c : Sys k} (h : IsUnimodularCuspidalOff S c) : Tm c := by
  obtain ⟨⟨f, hf⟩, h⟩ := h
  exact ⟨f.n, (ev_notMem S).mono fun v hv => ⟨(hf v hv).1, h v hv⟩⟩

theorem exists_par_cus_of_eventually_sat {f : Form k} {c : Sys k} (h : ∀ᶠ v in cofinite, Sat v f.φ (c v) ∧ ∀ z ∈ c v, ‖z‖ = 1) : ∃ S, Par f S c ∧ IsUnimodularCuspidalOff S c := by
  have : ∀ v ∉ (eventually_cofinite.1 h).toFinset, Sat v f.φ (c v) ∧ ∀ z ∈ c v, ‖z‖ = 1 := fun v hv => by
    simpa only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] using hv
  exact ⟨_, fun v hv => (this v hv).1, ⟨f, fun v hv => (this v hv).1⟩, fun v hv => (this v hv).2⟩

theorem IsWeaklyAutomorphic.congr {γ δ : Sys k} (h : IsWeaklyAutomorphic γ) (e : γ =ᶠ[cofinite] δ) : IsWeaklyAutomorphic δ := by
  obtain ⟨S, m, a, b⟩ := h
  refine ⟨S ∪ (eventually_cofinite.1 e).toFinset, m, fun c hc => (a c hc).mono Finset.subset_union_left, fun v hv => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_or, not_not] at hv
  rw [← hv.2, b v hv.1]

theorem IsUnimodularCuspidalOff.wa {S : Finset (Pl k)} {c : Sys k} (h : IsUnimodularCuspidalOff S c) : IsWeaklyAutomorphic c :=
  ⟨S, {c}, fun _ hc => Multiset.mem_singleton.1 hc ▸ h, fun v _ => by simp⟩

theorem IsWeaklyAutomorphic.add {γ δ : Sys k} (h : IsWeaklyAutomorphic γ) (h' : IsWeaklyAutomorphic δ) : IsWeaklyAutomorphic (γ + δ) := by
  obtain ⟨S, m, a, b⟩ := h
  obtain ⟨S', m', a', b'⟩ := h'
  refine ⟨S ∪ S', m + m', fun c hc => (Multiset.mem_add.1 hc).elim (fun x => (a c x).mono Finset.subset_union_left) fun x => (a' c x).mono Finset.subset_union_right, fun v hv => ?_⟩
  rw [Finset.mem_union, not_or] at hv
  rw [Pi.add_apply, b v hv.1, b' v hv.2, Multiset.add_bind]

theorem IsWeaklyAutomorphic.sum {ι : Type} (s : Finset ι) (γ : ι → Sys k) (h : ∀ i ∈ s, IsWeaklyAutomorphic (γ i)) : IsWeaklyAutomorphic (∑ i ∈ s, γ i) :=
  Finset.sum_induction γ IsWeaklyAutomorphic (fun _ _ => IsWeaklyAutomorphic.add) ⟨∅, 0, by simp, by simp⟩ h

theorem IsWeaklyAutomorphic.fam {γ : Sys k} (h : IsWeaklyAutomorphic γ) : ∃ (S : Finset (Pl k)) (r : ℕ) (c : Fin r → Sys k), (∀ i, IsUnimodularCuspidalOff S (c i)) ∧ ∀ v ∉ S, γ v = ∑ i, c i v := by
  obtain ⟨S, m, a, b⟩ := h
  induction m using Quotient.inductionOn with | h l => ?_
  refine ⟨S, l.length, l.get, fun i => a _ (by simp), fun v hv => ?_⟩
  rw [b v hv, ← List.sum_ofFn, show (fun i => l.get i v) = (· v) ∘ l.get from rfl, ← List.map_ofFn, List.ofFn_get]
  simp [Multiset.bind, Multiset.join]

theorem Bd.mul {φ ψ : Pl k → ℂ} (h : Bd φ) (h' : Bd ψ) : Bd fun v => φ v * conj (ψ v) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨D, h'⟩ := h'
  refine ⟨C * D, fun v => ?_⟩
  rw [norm_mul, RCLike.norm_conj]
  exact mul_le_mul (h v) (h' v) (norm_nonneg _) ((norm_nonneg _).trans (h v))

theorem IsUnimodularCuspidalOff.ip (M : PlaceMeanRules k) {S : Finset (Pl k)} {a b : Sys k} (ha : IsUnimodularCuspidalOff S a) (hb : IsUnimodularCuspidalOff S b) : HasMeanInnerProduct (tr a) (tr b) (if EqOff S a b then 1 else 0) :=
  M.off S _ _ ((M.tm a ha.tm).mul (M.tm b hb.tm)) ((s_TraceMeans_St_mean k S).2 a b ha.1 hb.1 fun v hv z hz => (Multiset.mem_add.1 hz).elim (ha.2 v hv z) (hb.2 v hv z))

end GeneralLinearForms.LanglandsGroupStatements
