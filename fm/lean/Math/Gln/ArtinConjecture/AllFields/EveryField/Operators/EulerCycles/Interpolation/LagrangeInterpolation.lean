import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.TameWildComponents
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.BoundaryRingPoints
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.LocalClassicalVectors
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocallyAlgebraicSpan
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
open ArtinAllFields.Cx Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc algHom)
open ArtinSoluble.L.Op (Quad AllEmbeddings)
open Kron (IsTest IsDist)
open MC (𝕆 Ints)
open scoped MC
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} {𝔰 : Stage Q K F}
  [Fact (7 ≤ p)] [NeZero N] {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Ints p O] {S : Set (Pl K)} {𝒱 : Weight N} {w : AllEmbeddings 𝒦 → ℤ}

theorem lagrange {X : Type} (V : Submodule ℂ_[p] (X → ℂ_[p])) (fd : FiniteDimensional ℂ_[p] V) : ∃ (n : ℕ) (x : Fin n → X) (e : Fin n → X → O),
    (∀ i, ee p O ∘ e i ∈ V) ∧ ∀ f, ee p O ∘ f ∈ V → ∀ y, f y = ∑ i, f (x i) * e i y := by
  induction d : Module.finrank ℂ_[p] V using Nat.strong_induction_on generalizing V with | _ n ih
  by_cases! z : ∀ f, ee p O ∘ f ∈ V → f = 0
  · exact ⟨0, Fin.elim0, 0, (·.elim0), fun f m y => by simp [z f m]⟩
  obtain ⟨f, m, ne⟩ := z
  obtain ⟨g, a, c, o, e⟩ := exists_prim p ne
  have mg : ee p O ∘ g ∈ V := e ▸ V.smul_mem c m
  obtain ⟨n, x, e, me, h⟩ := ih _ ((Submodule.finrank_lt_finrank_of_lt (s := V ⊓ LinearMap.ker (LinearMap.proj a))
    (inf_lt_left.2 fun le => by simpa [o] using le mg)).trans_eq d) _ inferInstance rfl
  refine ⟨n + 1, Fin.cons a x, Fin.cons (g - ∑ i, g (x i) • e i) e, Fin.cases ?_ fun i => (me i).1, fun f m y => ?_⟩
  swap
  · exact Set.mem_of_eq_of_mem (by ext; simp) (sub_mem mg (sum_mem (t := .univ) fun i _ => V.smul_mem (ee p O (g (x i))) (me i).1))
  · have := h (f - f a • g) ⟨Set.mem_of_eq_of_mem (by ext; simp) (sub_mem m (V.smul_mem (ee p O (f a)) mg)), by simp [o]⟩ y
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum] at this ⊢
    linear_combination this

theorem multi {Y : Type} {X : P → Type} (x₀ : ∀ v, X v) {M : (Y → (∀ v, X v) → O) → Prop} (zero : M 0) (add : ∀ a b, M a → M b → M (a + b))
    (W : ∀ v, (X v → O) → Prop) (w0 : ∀ v, W v 0) (H : Y → (∀ v, X v) → O)
    (lag : ∀ v, ∃ (n : ℕ) (x : Fin n → X v) (e : Fin n → X v → O), (∀ i, W v (e i)) ∧ ∀ y g, H y g = ∑ i, H y (update g v (x i)) * e i (g v))
    (base : ∀ x (f : ∀ v, X v → O), (∀ v, W v (f v)) → M fun y g => H y x * ∏ v, f v (g v)) : M H := by
  suffices ∀ s : Finset P, (∀ x (f : ∀ v, X v → O), (∀ v, W v (f v)) → M fun y g => H y (s.piecewise x g) * ∏ v ∈ s, f v (g v)) → M H from
    this .univ (by simpa using base)
  intro s
  induction s using Finset.induction with
  | empty => exact fun h => by simpa using h x₀ 0 w0
  | insert v s n ih =>
    refine fun h => ih fun x f m => ?_
    obtain ⟨_, z, e, me, k⟩ := lag v
    refine (congrArg M (funext₂ fun y g => ?_)).mpr (Finset.sum_induction (s := .univ) _ M add zero fun i _ =>
      h (update x v (z i)) (update f v (e i)) ((forall_update_iff f W).2 ⟨me i, fun v _ => m v⟩))
    rw [k, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_insert n, update_self, Finset.piecewise_eq_of_notMem _ _ _ n, mul_assoc, Finset.piecewise_insert, update_self,
      s.piecewise_congr (f := update x v (z i)) (fun u m => update_of_ne (ne_of_mem_of_not_mem m n) ..) fun _ _ => rfl]
    exact congrArg _ (congrArg _ (Finset.prod_congr rfl fun u m => by rw [update_of_ne (ne_of_mem_of_not_mem m n)]))

theorem slices (lev : IsLev p S) {h} (m : h ∈ alg 𝔰 S 𝒱 w) : (∀ (y : Mat K N N) v, ¬ IsUnit (y.map (𝔰.X.π v)) → h y = 0) ∧
    (∀ g, ∃ a : Mat K N N → ℂ_[p], IsSch (invOn N S) a ∧ ∀ y, h (mk 𝔰 y g) = a (sl p y)) ∧
    ∀ v, ∃ V ≤ LA 𝒱 (w ⟨v, ·⟩), V.FG ∧ ∀ y g, (fun u => h (mk 𝔰 y (update g v u))) ∈ V := by
  rw [alg_eq 𝔰 lev] at m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨Y, t, Φ, cc, rfl⟩ := m
    refine ⟨fun _ _ n => pur_eq_zero_of_not_isUnit 𝔰 n _, fun g => ⟨_, .ite t _, fun _ => pur_mk_eq_ite_prod 𝔰 g _⟩, fun v => ⟨.span _ {fun g => mc 𝒱 w v (Φ v g) g},
      (Submodule.span_singleton_le_iff_mem _ _).2 ⟨Φ v, cc v, trace_loc⟩, Submodule.fg_span_singleton _, fun y g =>
      Submodule.mem_span_singleton.2 ⟨if sl p y ∈ Y then ∏ u ∈ {v}ᶜ, mc 𝒱 w u (Φ u (g u)) (g u) else 0, funext fun x => ?_⟩⟩⟩
    rw [pur_mk_eq_ite_prod, Fintype.prod_eq_prod_compl_mul v, update_self, Pi.smul_apply, smul_eq_mul, ite_zero_mul]
    exact if_congr .rfl (congrArg (· * _) (Finset.prod_congr rfl fun u m => by rw [update_of_ne (by simpa using m)])) rfl
  | zero => exact ⟨fun _ _ _ => rfl, fun _ => ⟨_, .zero, fun _ => rfl⟩, fun _ => ⟨⊥, bot_le, Submodule.fg_bot, fun _ _ => rfl⟩⟩
  | add _ _ _ _ a b =>
    refine ⟨fun y v n => by simp [a.1 y v n, b.1 y v n], fun g => ?_, fun v => ?_⟩
    · obtain ⟨⟨_, s, e⟩, _, t, f⟩ := And.intro (a.2.1 g) (b.2.1 g)
      exact ⟨_, s.add t, by simp [e, f]⟩
    · obtain ⟨⟨_, l, s, e⟩, _, l', t, f⟩ := And.intro (a.2.2 v) (b.2.2 v)
      exact ⟨_, sup_le l l', s.sup t, fun y g => Submodule.add_mem_sup (e y g) (f y g)⟩
  | smul c _ _ a =>
    exact ⟨fun y v n => by simp [a.1 y v n], fun g => (a.2.1 g).elim fun _ h => ⟨_, h.1.const_smul c, by simp [h.2]⟩,
      fun v => (a.2.2 v).imp fun V h => ⟨h.1, h.2.1, fun y g => V.smul_mem c (h.2.2 y g)⟩⟩

theorem mem_submodule_of_forall_pur_mem (lev : IsLev p S) {h : Mat K N N → O} (m : ee p O ∘ h ∈ alg 𝔰 S 𝒱 w) (W : ∀ v, Submodule ℂ_[p] (GL (Fin N) (𝒦 v) → ℂ_[p]))
    (hW : ∀ v y g, (fun u => ee p O (h (mk 𝔰 y (update g v u)))) ∈ LA 𝒱 (w ⟨v, ·⟩) → (fun u => ee p O (h (mk 𝔰 y (update g v u)))) ∈ W v)
    (M : Submodule O (Mat K N N → O)) (hM : ∀ Y (f : ∀ v, GL (Fin N) (𝒦 v) → O), IsTest (invOn N S) Y → (∀ v, ee p O ∘ f v ∈ W v) → sliceTimesWildFunctions 𝔰 Y f ∈ M) : h ∈ M := by
  obtain ⟨z, sch, fin⟩ := slices lev m
  have inj : Injective (ee p O) := Ints.inj
  let M' (H : Mat K N N → (∀ v, GL (Fin N) (𝒦 v)) → O) := ∃ h ∈ M, (∀ (y : Mat K N N) v, ¬ IsUnit (y.map (𝔰.X.π v)) → h y = 0) ∧ ∀ y g, H y g = h (mk 𝔰 y g)
  have zero : M' 0 := ⟨0, zero_mem _, fun _ _ _ => rfl, fun _ _ => rfl⟩
  have add (a b) : M' a → M' b → M' (a + b) := fun ⟨_, m, z, e⟩ ⟨_, m', z', e'⟩ => ⟨_, add_mem m m', fun y v n => by simp [z y v n, z' y v n], by simp [e, e']⟩
  suffices M' fun y g => h (mk 𝔰 y g) by
    obtain ⟨h', m, z', e⟩ := this
    refine Set.mem_of_eq_of_mem (funext fun y => ?_) m
    obtain ⟨y, g, rfl⟩ | ⟨v, n⟩ := mk_or 𝔰 y
    · exact e y g
    · rw [z' y v n]; exact (map_eq_zero_iff _ inj).1 (z y v n)
  refine multi 1 zero add (fun v f => ee p O ∘ f ∈ W v) (fun v => by simp) _ (fun v => ?_) fun x f m => ?_
  · obtain ⟨V, le, fg, m⟩ := fin v
    have : FiniteDimensional ℂ_[p] V := Module.Finite.iff_fg.2 fg
    obtain ⟨n, x, e, me, k⟩ := lagrange (O := O) (V ⊓ W v) (Submodule.finiteDimensional_inf_left V (W v))
    exact ⟨n, x, e, fun i => (me i).2, fun y g => by simpa using k (fun u => h (mk 𝔰 y (update g v u))) ⟨m y g, hW v y g (le (m y g))⟩ (g v)⟩
  · obtain ⟨a, s, e⟩ := sch x
    obtain ⟨i, hi⟩ := inj.hasLeftInverse
    have := (s.comp i (by simpa using hi 0)).induction (P := fun a => M' fun y g => a (sl p y) * ∏ v, f v (g v))
      (by simp only [Pi.zero_apply, zero_mul]; exact zero) (fun _ _ a b => by simp only [Pi.add_apply, add_mul]; exact add _ _ a b)
      fun Y y t => ⟨_, M.smul_mem (i (a y)) (hM Y f t m), fun _ _ n => by simp [pur_eq_zero_of_not_isUnit 𝔰 n], by simp [pur_mk_eq_ite_prod]⟩
    simpa only [← e, comp_def, hi.eq] using this

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation
