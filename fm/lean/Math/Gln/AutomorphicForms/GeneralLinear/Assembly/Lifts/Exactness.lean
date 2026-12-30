import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.Cancellation
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation
import Gln.AutomorphicForms.GeneralLinear.Assembly.Exponents.Unitarity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] {s : ℕ} {f : Fin s → Form k}

def ps (j : ℕ) (a : Multiset ℂ) : ℂ := (a.map (· ^ j)).sum
theorem ps_add (j : ℕ) (a b : Multiset ℂ) : ps j (a + b) = ps j a + ps j b := by simp [ps]
theorem ps_bind {X : Type} (j : ℕ) (A : Multiset X) (a : X → Multiset ℂ) : ps j (A.bind a) = (A.map fun x => ps j (a x)).sum := by
  simp only [ps, Multiset.map_bind, Multiset.sum_bind]
theorem powerSum_tensor₅ (j : ℕ) (a b : Multiset ℂ) : ps j (a.bind fun z => b.map (z * ·)) = ps j a * ps j b := by
  rw [ps_bind]
  simp only [ps, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
theorem ps_conj (j : ℕ) (a : Multiset ℂ) : ps j (a.map conj) = conj (ps j a) := by
  simp only [ps, map_multiset_sum, Multiset.map_map, Function.comp, map_pow]

variable (f) in
def IsPowerSumOfForms (φ : UnitaryGroupProduct (fun i => (f i).n) → ℂ) : Prop := ∃ A : Multiset (Form k), ∀ v U, SatAt f v U → (∀ g ∈ A, HasSatakeParameterAt v g) ∧ ∀ j, ps j (sy A v) = φ (U ^ j)

variable {φ ψ : UnitaryGroupProduct (fun i => (f i).n) → ℂ}

theorem IsPowerSumOfForms.zero : IsPowerSumOfForms f 0 := ⟨0, fun v U _ => by simp [sy, ps]⟩
theorem IsPowerSumOfForms.single (g : Form k) (h : ∀ v U, SatAt f v U → ∃ a, Sat v g.φ a ∧ ∀ j, ps j a = φ (U ^ j)) : IsPowerSumOfForms f φ := ⟨{g}, fun v U hU => by
  obtain ⟨a, h1, h2⟩ := h v U hU
  exact ⟨fun _ x => Multiset.mem_singleton.1 x ▸ ⟨a, h1⟩, by simpa [sy, sat_eq h1] using h2⟩⟩
theorem IsPowerSumOfForms.add : IsPowerSumOfForms f φ → IsPowerSumOfForms f ψ → IsPowerSumOfForms f (φ + ψ) := fun ⟨A, a⟩ ⟨B, b⟩ => ⟨A + B, fun v U h =>
  ⟨fun g hg => (Multiset.mem_add.1 hg).elim ((a v U h).1 g) ((b v U h).1 g), fun j => by rw [system_add_multiset, ps_add, (a v U h).2, (b v U h).2]; rfl⟩⟩
theorem IsPowerSumOfForms.mul (pr : Main.Products k) : IsPowerSumOfForms f φ → IsPowerSumOfForms f ψ → IsPowerSumOfForms f (φ * ψ) := fun ⟨A, a⟩ ⟨B, b⟩ => by
  choose Y _ u hY _ using pr
  refine ⟨A.bind fun g => B.bind fun h => Finset.univ.val.map (Y g h).f, fun v U hU => ?_⟩
  have m := fun g (hg : g ∈ A) h (hh : h ∈ B) => members (u g h) (hY g h v _ _ ((a v U hU).1 g hg).sat ((b v U hU).1 h hh).sat)
  refine ⟨fun x hx => ?_, fun j => ?_⟩
  · obtain ⟨g, hg, hx⟩ := Multiset.mem_bind.1 hx
    obtain ⟨h, hh, hx⟩ := Multiset.mem_bind.1 hx
    exact (m g hg h hh).1 x hx
  · rw [Pi.mul_apply, ← (a v U hU).2, ← (b v U hU).2, sy, sy, sy, Multiset.bind_assoc, ps_bind, ps_bind j A, ← Multiset.sum_map_mul_right]
    refine congrArg _ (Multiset.map_congr rfl fun g hg => ?_)
    rw [Multiset.bind_assoc, ps_bind, ps_bind j B, ← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun h hh => (congrArg (ps j) (m g hg h hh).2).trans (powerSum_tensor₅ ..))

theorem exists_sub_of_mem_traceRing (X : UnramifiedCharacterRules k) (pr : Main.Products k) (h : φ ∈ traceRing _) : ∃ a b, IsPowerSumOfForms f a ∧ IsPowerSumOfForms f b ∧ φ + b = a := by
  have det : ∀ i (U : UnitaryGroupProduct fun i => (f i).n) j, ps j {(U i).val.charpoly.roots.prod} = ((U ^ j) i).val.det := fun i U j => by
    rw [← det_eq_prod_roots_charpoly]
    simp [ps]
  induction h using Subring.closure_induction with
  | mem φ h =>
    obtain ⟨i, h⟩ := Set.mem_iUnion.1 h
    refine ⟨φ, 0, ?_, .zero, add_zero _⟩
    obtain ⟨g, hg⟩ := twists_and_conjugates_conjugation k (f i)
    obtain ⟨ω, hω⟩ := twists_and_conjugates_determinant k (f i)
    obtain ⟨ω', hω'⟩ := twists_and_conjugates_conjugation k ω
    rcases h with rfl | rfl | rfl | rfl
    · exact .single (f i) fun v U h => ⟨_, h i, uni_pow _⟩
    · exact .single g fun v U h => ⟨_, hg v _ (h i), fun j => (ps_conj ..).trans (congrArg _ (uni_pow _ j))⟩
    · exact .single ω fun v U h => ⟨_, (hω v _ (h i)).1, det i U⟩
    · exact .single ω' fun v U h => ⟨_, hω' v _ (hω v _ (h i)).1, fun j => (ps_conj ..).trans (congrArg _ (det i U j))⟩
  | zero => exact ⟨0, 0, .zero, .zero, add_zero _⟩
  | one =>
    obtain ⟨g, hg⟩ := X.one
    exact ⟨1, 0, .single g fun v U _ => ⟨_, hg v (by simp), fun j => by simp [ps, ch]⟩, .zero, add_zero _⟩
  | add _ _ _ _ h h' =>
    obtain ⟨a, b, ha, hb, e⟩ := h
    obtain ⟨c, d, hc, hd, e'⟩ := h'
    exact ⟨_, _, ha.add hc, hb.add hd, by rw [← e, ← e']; ring⟩
  | neg _ _ h =>
    obtain ⟨a, b, ha, hb, e⟩ := h
    exact ⟨_, _, hb, ha, by rw [← e]; ring⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨a, b, ha, hb, e⟩ := h
    obtain ⟨c, d, hc, hd, e'⟩ := h'
    exact ⟨_, _, (ha.mul pr hc).add (hb.mul pr hd), (ha.mul pr hd).add (hb.mul pr hc), by rw [← e, ← e']; ring⟩

variable (k) in
def Aut : Prop := ∀ (s : ℕ) (f : Fin s → Form k) (m : ℕ) (r : Param (UnitaryGroupProduct fun i => (f i).n) m) (u : Pl k → UnitaryGroupProduct fun i => (f i).n),
  (∀ᶠ v in cofinite, SatAt f v (u v)) → IsWeaklyAutomorphic fun v => (r (u v)).val.charpoly.roots

theorem lifts (M : PlaceMeanRules k) (X : UnramifiedCharacterRules k) (ev : Main.Everywhere k) (au : Aut k) : Lifts k := by
  intro s f hf
  have ur : Main.Unramified k := fun g => (ev.1 g).2.2.2.1
  have ex : ∀ v, (∀ i, ∃ a, Sat v (f i).φ a) → ∃ U, SatAt f v U := fun v h => by
    choose a ha using h
    choose U hU using fun i => uni_ex (a i) (ha i).1 (ur _ v _ (ha i))
    exact ⟨U, fun i => hU i ▸ ha i⟩
  refine ⟨ex, fun m r => ?_⟩
  choose! u hu using ex
  replace hu : ∀ᶠ v in cofinite, SatAt f v (u v) := (eventually_all.2 hf).mono hu
  let Q : Multiset (Form k) → Pl k → Prop := fun A v => ∀ U, SatAt f v U → (∀ g ∈ A, HasSatakeParameterAt v g) ∧ sy A v = (r U).val.charpoly.roots
  suffices h : ∃ A, (∀ᶠ v in cofinite, Q A v) ∧ ((fun U => (r U).val.trace) ∈ traceRing _ → ∀ v, Q A v) by
    obtain ⟨A, h1, h2⟩ := h
    obtain ⟨Y, y1, y2⟩ := exists_unitary_isobaric_sum₂ A
    have l : ∀ v, Q A v → LiftAt f r Y v := fun v h U hU => (h U hU).2 ▸ y2 v (h U hU).1
    refine ⟨Y, ?_, y1, h1.mono l, fun h v => l v (h2 h v)⟩
    have := (numberFieldPlaces_residueCard_holds k).2.1
    obtain ⟨v, a, b⟩ := (h1.and hu).exists
    obtain ⟨c, hc, e⟩ := l v a _ b
    rw [← uni_card (r (u v)), e, Multiset.card_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Multiset.card_map, (hc i).1]
  obtain ⟨S, t, c, hc, e⟩ := (au s f m r u hu).fam
  choose g hg using fun i => (hc i).1
  have weak : ∀ᶠ v in cofinite, Q (Finset.univ.val.map g) v := ((ev_notMem S).and hu).mono fun v ⟨o, h⟩ U hU => ⟨fun x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨_, hg i v o⟩, by
    rw [sy_map_univ_eq_sum_sat, lift_roots r fun i => satake_uniqueness k _ v _ _ (hU i) (h i), e v o]
    exact Finset.sum_congr rfl fun i _ => sat_eq (hg i v o)⟩
  by_cases hr : (fun U => (r U).val.trace) ∈ traceRing _
  swap
  · exact ⟨_, weak, fun h => absurd h hr⟩
  generalize Finset.univ.val.map g = C at weak
  obtain ⟨_, b, ⟨A, hA⟩, ⟨B, hB⟩, rfl⟩ := exists_sub_of_mem_traceRing X ev.2.2.1 hr
  have eq : ∀ v U, SatAt f v U → (r U).val.charpoly.roots + sy B v = sy A v := fun v U h => vandermonde_moment_uniqueness.2 _ _
    (fun z => by
      have : ‖(0 : ℂ)‖ = 1 := (Multiset.mem_add.1 z).elim (fun z => (Multiset.mem_add.1 z).elim (s_uni _ _ _) (norm_eq_one_of_mem_sy ur (hB v U h).1 _)) (norm_eq_one_of_mem_sy ur (hA v U h).1 _)
      simp at this)
    fun j _ => (ps_add ..).trans (by rw [(hB v U h).2, ps, uni_pow, ← map_pow]; exact ((hA v U h).2 j).symm)
  have eA : ∀ x ∈ A, Eigen x := fun x hx => hu.mono fun v h => (hA v _ h).1 x hx
  have eB : ∀ x ∈ B, Eigen x := fun x hx => hu.mono fun v h => (hB v _ h).1 x hx
  have eC : ∀ x ∈ C, Eigen x := fun x hx => (weak.and hu).mono fun v h => (h.1 _ h.2).1 x hx
  obtain ⟨A₁, A₂, -, r2, rfl⟩ := Multiset.rel_add_left.1 (cancel M ur (C + B) A (fun x hx => (Multiset.mem_add.1 hx).elim (eC x) (eB x)) eA
    ((weak.and hu).mono fun v h => by rw [system_add_multiset, (h.1 _ h.2).2, eq v _ h.2]))
  have all : ∀ v, Q A₁ v := fun v U h => ⟨fun x hx => (hA v U h).1 x (Multiset.mem_add.2 (.inl hx)), by
    have := eq v U h
    rw [system_add_multiset, rel_eq M ur r2 (fun x hx => ⟨eB x hx, (hB v U h).1 x hx⟩) fun x hx => ⟨eA x (Multiset.mem_add.2 (.inr hx)), (hA v U h).1 x (Multiset.mem_add.2 (.inr hx))⟩] at this
    exact (add_right_cancel this).symm⟩
  exact ⟨A₁, .of_forall all, fun _ => all⟩

end GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
