import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.SoftFiltration
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.TrivialLineBundles
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.Pol.Lines
open Ch Fn Function Topology Filter ArtinAllFields.Cx.Lc
variable {R G I 𝒜 Z V : Type} {F : V → Type} [CommRing R] [TopologicalSpace Z] [Fintype V] [∀ v, NontriviallyNormedField (F v)]
  [∀ v, IsUltrametricDist (F v)] [∀ v, ProperSpace (F v)] (E : Lines Z F) (ϖ : ∀ v, F v) (T : Finset V) {κ : Z → R} {ℓ : Z → 𝒜}

def reg : Set Z := {z | ∀ v, E.t z v ≠ 0}

variable (F) in
abbrev NormOneTuple : Type := {u : ∀ v, F v // ∀ v, ‖u v‖ = 1}

theorem NormOneTuple.ne (u : NormOneTuple F) (v) : u.1 v ≠ 0 := fun e => by simpa [e] using u.2 v
def NormOneTuple.update (u : NormOneTuple F) {v} (a : F v) (h : ‖a‖ = 1) : NormOneTuple F := ⟨Function.update u.1 v a, fun w => by obtain rfl | k := eq_or_ne w v <;> simp [*, u.2]⟩

variable (R) in
def φ : (Z → R) →ₗ[R] Z → NormOneTuple F → R := .pi fun z => .pi fun u => .proj z ∘ₗ E.δ R .univ (T.piecewise u.1 ϖ)

theorem φ_apply (z u) : E.φ R ϖ T κ z u = E.δ R .univ (T.piecewise u.1 ϖ) κ z := rfl

def core (κ : Z → R) : Z → R := E.δ R Tᶜ ϖ (E.Δ R T (fun _ => rounding₂) κ)

theorem φ_core (z u) : E.φ R ϖ T κ z u = E.δ R T u.1 (E.core ϖ T κ) z := by
  rw [φ_apply, δ_split, core, E.δ_comm Tᶜ, E.δ_comm Tᶜ, E.delta_round u.2]

theorem van_core (v) : E.Van v (E.core ϖ T κ) := by
  by_cases m : v ∈ T
  exacts [E.van_δ (E.van_Δ m round_zero₂) _, E.van_Δ (Finset.mem_compl.2 m) (mul_zero _)]

theorem δ_cut (inv : ∀ (u : NormOneTuple F) z, ℓ (E.sc u z) = ℓ z) (u : NormOneTuple F) (a z) :
    E.δ R T u.1 ({z | ℓ z = a}.indicator κ) z = if ℓ z = a then E.δ R T u.1 κ z else 0 := by
  have (T' : Finset V) : ℓ (E.sc (T'.piecewise u.1 1) z) = ℓ z := inv ⟨T'.piecewise u.1 1, fun v => by by_cases m : v ∈ T' <;> simp [m, u.2]⟩ z
  by_cases h : ℓ z = a <;> simp [δ_apply, this, h]

variable {ϖ} (hϖ : ∀ v, IsUnif (ϖ v))
include hϖ

theorem core_mem (h : κ ∈ schwartzFunctions₂ R Z) : E.core ϖ T κ ∈ schwartzFunctions₂ R Z :=
  E.δ_mem (E.Δ_mem h (fun _ => continuous_round) (a := 1) (by simp) (by simp)) fun v => (hϖ v).ne

theorem inv_core (h : κ ∈ schwartzFunctions₂ R Z) {v} (m : v ∉ T) (e : E.φ R ϖ (insert v T) κ = 0) : E.Inv v (E.core ϖ T κ) := fun a ha => by
  rw [core, A_δ, E.A_Δ m]
  refine (congrArg _ (funext fun z => ?_)).trans (map_zero _)
  choose u hu k using fun v => exists_norm_one_rnd_eq_mul (E.t z v)
  let u' := NormOneTuple.update ⟨u, hu⟩ a ha
  have := E.δ_inj hϖ (T := (insert v T)ᶜ) (E.δ_mem (T := insert v T) h u'.ne) (by rw [δ_comm, ← δ_split]; exact funext (congrFun₂ e · u'))
  rw [E.Δ_insert m, E.A_Δ m, E.Δ_congr (g := fun v x => u v * x) fun w hw => by simp [u', NormOneTuple.update, ne_of_mem_of_not_mem hw m]] at this
  simpa [Δ_apply, k, u', NormOneTuple.update] using congrFun this z

theorem bounds [Group G] [MulAction G Z] {𝔉 : Fib G I} {D n : ℕ} {Δ₀ : Subgroup G} {α : G →* Equiv.Perm 𝒜} (L : Labels R 𝔉 D Δ₀ α E.reg ℓ)
    (st : ∀ γ, ∀ b ∈ schwartzFunctions₂ R Z, rep R G Z R γ b ∈ schwartzFunctions₂ R Z) (comm : ∀ (γ : G) h z, E.sc h (γ • z) = γ • E.sc h z)
    (inv : ∀ (u : NormOneTuple F) z, ℓ (E.sc u z) = ℓ z) (lc : ∀ z ∈ E.reg, ∀ᶠ y in 𝓝 z, ℓ y = ℓ z) (l : D ≤ n) {x}
    (hx : IsCh 𝔉 (rep R G Z R) (schwartzFunctions₂ R Z) (n + 1) x) (cl : ∀ t, del 𝔉 x t = 0)
    (tr : n = D → ∀ h : ∀ v, F v, (∀ v, h v ≠ 0) → ∀ z, (fun t => E.δ R .univ h (x t) z) ∈ triv R D Δ₀ L.valid) :
    ∃ w, IsCh 𝔉 (rep R G Z R) (schwartzFunctions₂ R Z) (n + 2) w ∧ ∀ t, x t = del 𝔉 w t := by
  have near (T) {κ : Z → R} (z) (ne : E.core ϖ T κ z ≠ 0) := lc z fun v => mt (E.van_core ϖ T v z) ne
  refine L.filtered st (E.φ R ϖ) (fun T γ κ => funext₂ fun z u => by simp [φ_apply, δ_apply, comm]) (fun T κ h => ⟨?_, ?_⟩)
    (fun κ h e => E.δ_inj hϖ (T := .univ) h (funext fun z => by simpa [φ_apply] using congrFun₂ (e ∅) z ⟨1, by simp⟩)) (fun T κ h e a => ?_) l hx cl
    fun e T z u => tr e _ (fun v => by by_cases m : v ∈ T <;> simp [m, u.ne, (hϖ v).ne]) z
  · exact fun z ne v e => ne (funext fun u => E.van_Δ (Finset.mem_univ v) (mul_zero _) z e)
  · obtain ⟨C, -, cov⟩ := (IsSch.isTest (E.core_mem T hϖ h) (s := {0}ᶜ) (by simp)).1.elim_nhds_subcover (fun z => {y | ℓ y = ℓ z}) (near T)
    refine (C.finite_toSet.image ℓ).subset (Set.image_subset_iff.2 fun z ne => by_contra fun no => ne (funext fun u => ?_))
    have : {y | ℓ y = ℓ z}.indicator (E.core ϖ T κ) = 0 := funext fun y => Set.indicator_apply_eq_zero.2 fun e => by_contra fun ne =>
      let ⟨c, m, k⟩ := Set.mem_iUnion₂.1 (cov ne); no ⟨c, m, (Eq.symm k).trans e⟩
    simpa [this, φ_core] using (E.δ_cut (κ := E.core ϖ T κ) T inv u (ℓ z) z).symm
  have hc := E.core_mem T hϖ h
  have mem : {z | ℓ z = a}.indicator (E.core ϖ T κ) ∈ schwartzFunctions₂ R Z := IsSch.of_le hc ((IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    by_cases ne : E.core ϖ T κ z = 0
    · filter_upwards [hc.1.eventually_eq z] with y k; simp [Set.indicator, k, ne]
    · filter_upwards [hc.1.eventually_eq z, near T z ne] with y k k'; simp [Set.indicator, k, k']) (by simp +contextual)
  have fix (v) (m : v ∉ T) : E.Inv v ({z | ℓ z = a}.indicator (E.core ϖ T κ)) := fun u hu => funext fun z => by
    have := E.δ_cut (κ := E.core ϖ T κ) (insert v ∅) inv (NormOneTuple.update ⟨1, by simp⟩ u hu) a z
    simp only [δ, E.Δ_insert (Finset.notMem_empty v)] at this
    simpa [NormOneTuple.update, E.inv_core T hϖ h m (e _ (Finset.ssubset_insert m)) u hu] using this
  obtain ⟨κ', h', eq⟩ := E.solve hϖ (T := Tᶜ) mem fun v m => ⟨fix v (Finset.mem_compl.1 m), fun z e => by simp [E.van_core ϖ T v z e]⟩
  refine ⟨κ', h', fun T' no => funext₂ fun z u => ?_, funext₂ fun z u => ?_⟩ <;> rw [φ_apply, δ_split]
  · obtain ⟨v, m, k⟩ := Finset.not_subset.1 no
    rw [← T'.insert_erase m, E.Δ_insert (by simp), A_δ, A_δ, E.inv_of_δ hϖ h' (eq ▸ fix v k) _ (u.2 v), map_zero, map_zero]; rfl
  · rw [eq, E.δ_cut T inv]
    by_cases k : ℓ z = a <;> simp [k, φ_core]

end ArtinAllFields.Zeta.Pol.Lines
