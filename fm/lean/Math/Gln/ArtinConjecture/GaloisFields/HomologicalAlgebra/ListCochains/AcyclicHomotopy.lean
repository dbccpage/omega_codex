import Gln.ArtinConjecture.GaloisFields.Statements.DeRhamDuality.WhitneyForms
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ListCochainAcyclicHomotopy
open ArtinGalois.Z ArtinGalois.WhitneyFormsOnLists ArtinSoluble
open ArtinSoluble.Z.K (cob)

section lists
variable {I A : Type*} [AddCommGroup A]

theorem cob_cons (c : List I → A) (x : I) (s : List I) :
    cob c (x :: s) = c s - cob (fun t => c (x :: t)) s := by rw [cob]

theorem cob_nil (c : List I → A) : cob c [] = 0 := by rw [cob]

theorem cob_congr (s : List I) : ∀ f g : List I → A,
    (∀ u, u.length + 1 = s.length → f u = g u) → cob f s = cob g s := by
  induction s with
  | nil => intro f g _; rw [cob_nil, cob_nil]
  | cons x s ih =>
    intro f g h
    rw [cob_cons, cob_cons, h s rfl]
    congr 1
    exact ih _ _ fun u hu => h (x :: u) (by simp [hu])

theorem cob_sub (f g : List I → A) : cob (f - g) = cob f - cob g := by
  funext s
  induction s generalizing f g with
  | nil => simp [cob_nil]
  | cons x s ih =>
    have h : (fun t => (f - g) (x :: t)) = (fun t => f (x :: t)) - (fun t => g (x :: t)) := rfl
    simp only [Pi.sub_apply, cob_cons]
    rw [show (fun t => f (x :: t) - g (x :: t)) = (fun t => f (x :: t)) - (fun t => g (x :: t)) from rfl, ih,
      Pi.sub_apply]
    abel

theorem cob_zero : cob (0 : List I → A) = 0 := by
  simpa using cob_sub (0 : List I → A) 0

theorem cob_cob (c : List I → A) : cob (cob c) = 0 := by
  funext s
  induction s generalizing c with
  | nil => rw [cob_nil]; rfl
  | cons x s ih =>
    rw [cob_cons]
    have h : (fun t => cob c (x :: t)) = c - cob (fun t => c (x :: t)) := by
      funext t; exact cob_cons c x t
    rw [h, cob_sub, Pi.sub_apply, ih]
    simp
end lists

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]

variable (κ : List (GL (Fin N) K) → List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → ℂ)

def E (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ := θ - Kop κ θ

def cn (x : GL (Fin N) K) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ :=
  fun t => if t = [] then 0 else θ (x :: t)

def D : ℕ → ArtinSoluble.L.Op.AdelicCochain K N ℂ δ → ArtinSoluble.L.Op.AdelicCochain K N ℂ δ
  | 0, _ => 0
  | n + 1, θ => fun s =>
      match s with
      | [] => 0
      | x :: r => E κ (cn x θ) (x :: r) - cob (D n (cn x θ)) (x :: r)

def TotalListDifferential (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ := fun s => D κ s.length θ s

theorem Dt_nil_eq_zero (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : TotalListDifferential κ θ [] = 0 := rfl

theorem Dt_cons_eq_sub_coboundary (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) (x : GL (Fin N) K) (r : List (GL (Fin N) K)) :
    TotalListDifferential κ θ (x :: r) = E κ (cn x θ) (x :: r) - cob (TotalListDifferential κ (cn x θ)) (x :: r) := by
  have h : TotalListDifferential κ θ (x :: r) = E κ (cn x θ) (x :: r) - cob (D κ r.length (cn x θ)) (x :: r) := rfl
  rw [h]
  congr 1
  apply cob_congr
  intro u hu
  have : u.length = r.length := by simpa using hu
  rw [← this]; rfl

variable {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {κ} (hκ : IsIdentityLiftKernel U κ)
include hκ

theorem Kop_eq (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) (s : List (GL (Fin N) K)) (a : FiniteAdelicGeneralLinear₂ K N) :
    Kop κ θ s a = ∑ t ∈ (hκ.fin s a).toFinset, κ s t a • θ t a := by
  funext j
  rw [Finset.sum_apply]
  refine finsum_eq_sum_of_support_subset _ ?_
  intro t ht
  simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at ht
  simpa using ht.1

theorem E_sub (f g : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : E κ (f - g) = E κ f - E κ g := by
  funext s a
  simp only [E, Pi.sub_apply, Kop_eq hκ, smul_sub, Finset.sum_sub_distrib]
  abel

theorem E_zero : E κ (0 : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) = 0 := by
  simpa using E_sub hκ (0 : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) 0

theorem E_nil (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) (h : θ [] = 0) : E κ θ [] = 0 := by
  funext a
  simp only [E, Pi.sub_apply, Kop_eq hκ, h, Pi.zero_apply, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun t ht => ?_
  have hl := hκ.len [] t a (by simpa using ht)
  rw [List.length_nil, List.length_eq_zero_iff] at hl
  subst hl
  simp [h]

theorem E_cob (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) (h : θ [] = 0) : E κ (cob θ) = cob (E κ θ) := by
  rw [E, E, cob_sub, hκ.chain δ θ h]

theorem Dt_map_sub (f g : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : TotalListDifferential κ (f - g) = TotalListDifferential κ f - TotalListDifferential κ g := by
  suffices ∀ n, ∀ s : List (GL (Fin N) K), s.length = n → ∀ f g : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ,
      TotalListDifferential κ (f - g) s = TotalListDifferential κ f s - TotalListDifferential κ g s by
    funext s; exact this _ s rfl f g
  intro n
  induction n with
  | zero =>
    intro s hs f g
    obtain rfl := List.length_eq_zero_iff.1 hs
    simp [Dt_nil_eq_zero]
  | succ n ih =>
    intro s hs f g
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
    have hc : cn x (f - g) = cn x f - cn x g := by
      funext t
      by_cases ht : t = [] <;> simp [cn, ht]
    have hb : cob (TotalListDifferential κ (cn x f - cn x g)) (x :: r) = cob (TotalListDifferential κ (cn x f) - TotalListDifferential κ (cn x g)) (x :: r) :=
      cob_congr _ _ _ fun u hu => ih u (by simp at hu hs; omega) _ _
    rw [Dt_cons_eq_sub_coboundary, Dt_cons_eq_sub_coboundary, Dt_cons_eq_sub_coboundary, hc, E_sub hκ, hb, cob_sub]
    simp only [Pi.sub_apply]
    abel

theorem totalListDifferential_zero : TotalListDifferential κ (0 : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) = 0 := by
  simpa using Dt_map_sub hκ (0 : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) 0

theorem E_one (v : FiniteAdelicGeneralLinear₂ K N → δ → ℂ) :
    E κ (fun t : List (GL (Fin N) K) => if t.length = 1 then v else 0) = 0 := by
  funext s a
  simp only [E, Pi.sub_apply, Pi.zero_apply, Kop_eq hκ]
  by_cases hs : s.length = 1
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hs
    have h1 : ∑ t ∈ (hκ.fin [x] a).toFinset, κ [x] t a = 1 := by
      rw [← hκ.aug x a]
      refine (finsum_eq_sum_of_support_subset _ ?_).symm
      intro t ht
      simpa using ht
    rw [Finset.sum_congr rfl fun t ht => by
      rw [if_pos (show t.length = 1 from hκ.len [x] t a (by simpa using ht))]]
    rw [← Finset.sum_smul, h1]
    simp
  · rw [Finset.sum_eq_zero fun t ht => by
      rw [if_neg (by rw [hκ.len s t a (by simpa using ht)]; exact hs)]; simp]
    simp [hs]

theorem totalListDifferential_length_one (v : FiniteAdelicGeneralLinear₂ K N → δ → ℂ) :
    TotalListDifferential κ (fun t : List (GL (Fin N) K) => if t.length = 1 then v else 0) = 0 := by
  funext s
  cases s with
  | nil => rfl
  | cons x r =>
    have h : cn x (fun t : List (GL (Fin N) K) => if t.length = 1 then v else 0) = 0 := by
      funext t
      by_cases ht : t = [] <;> simp [cn, ht]
    rw [Dt_cons_eq_sub_coboundary, h, E_zero hκ, totalListDifferential_zero hκ, cob_zero]
    simp

omit hκ in
theorem cone_coboundary_eq_or_nil_ne_zero (x : GL (Fin N) K) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) :
    cn x (cob θ) = θ - cob (cn x θ) - (fun t => if t.length = 1 then θ [x] else 0) ∨ θ [] ≠ 0 := by
  by_cases h : θ [] = 0
  swap
  · exact Or.inr h
  left
  funext t
  match t with
  | [] => simp [cn, h, cob_nil]
  | [y] => simp [cn, cob_cons, cob_nil]
  | y :: z :: r =>
    have e : cob (fun t => θ (x :: t)) (y :: z :: r) = cob (cn x θ) (y :: z :: r) := by
      apply cob_congr
      intro u hu
      have : u ≠ [] := by intro hu'; simp [hu'] at hu
      simp [cn, this]
    simp [cn, cob_cons θ x, e]

theorem htpy : ∀ n, ∀ s : List (GL (Fin N) K), s.length = n → ∀ θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ,
    θ [] = 0 → cob (TotalListDifferential κ θ) s + TotalListDifferential κ (cob θ) s = E κ θ s := by
  intro n
  induction n with
  | zero =>
    intro s hs θ h
    obtain rfl := List.length_eq_zero_iff.1 hs
    rw [cob_nil, Dt_nil_eq_zero, E_nil hκ θ h, add_zero]
  | succ n ih =>
    intro s hs θ h
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
    have hcn : cn x θ [] = 0 := by simp [cn]
    have key : cob (TotalListDifferential κ (cob (cn x θ))) (x :: r) = E κ (cob (cn x θ)) (x :: r) := by
      rw [cob_congr (x :: r) (TotalListDifferential κ (cob (cn x θ))) (E κ (cn x θ) - cob (TotalListDifferential κ (cn x θ)))
        (fun u hu => by
          rw [Pi.sub_apply, ← ih u (by simp at hu hs; omega) _ hcn]; abel),
        cob_sub, cob_cob, E_cob hκ _ hcn]
      simp
    rw [Dt_cons_eq_sub_coboundary, (cone_coboundary_eq_or_nil_ne_zero x θ).resolve_right (not_not.2 h), E_sub hκ, E_sub hκ, E_one hκ, Dt_map_sub hκ, Dt_map_sub hκ,
      totalListDifferential_length_one hκ, cob_sub, cob_sub, cob_zero]
    simp only [Pi.sub_apply, Pi.zero_apply, sub_zero]
    rw [key]
    abel

omit hκ in
def T (γ : GL (Fin N) K) (u : FiniteAdelicGeneralLinear₂ K N) (M : Matrix δ δ ℂ) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ :=
  fun s a => θ (s.map (γ * ·)) (iK K N γ * a * u) ᵥ* M

variable (γ : GL (Fin N) K) {u : FiniteAdelicGeneralLinear₂ K N} (M : Matrix δ δ ℂ)

omit hκ in
theorem T_cob (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : cob (T γ u M θ) = T γ u M (cob θ) := by
  funext s
  induction s generalizing θ with
  | nil => funext a; simp [T, cob_nil]
  | cons x s ih =>
    have h : (fun t => T γ u M θ (x :: t)) = T γ u M (fun t => θ (γ * x :: t)) := rfl
    rw [cob_cons, h, ih]
    funext a
    simp [T, cob_cons, Matrix.sub_vecMul]

omit hκ in
theorem cone_translate (x : GL (Fin N) K) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) :
    cn x (T γ u M θ) = T γ u M (cn (γ * x) θ) := by
  funext t a
  by_cases ht : t = [] <;> simp [cn, T, ht]

theorem T_E (hu : u ∈ U) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : E κ (T γ u M θ) = T γ u M (E κ θ) := by
  funext s a
  simp only [E, Pi.sub_apply, T, Kop_eq hκ, Matrix.sub_vecMul, Matrix.sum_vecMul, Matrix.smul_vecMul]
  congr 1
  have e : ∀ t, κ (s.map (γ * ·)) (t.map (γ * ·)) (iK K N γ * a * u) = κ s t a := fun t => by
    rw [hκ.lev u hu, hκ.inv]
  refine Finset.sum_nbij' (fun t => t.map (γ * ·)) (fun t => t.map (γ⁻¹ * ·)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simpa [e] using ht
  · intro t ht
    have := e (t.map (γ⁻¹ * ·))
    simp [List.map_map, Function.comp_def] at this ht ⊢
    rwa [← this]
  · intro t _; simp [List.map_map, Function.comp_def]
  · intro t _; simp [List.map_map, Function.comp_def]
  · intro t _
    rw [e]

theorem totalListDifferential_comm_operator (hu : u ∈ U) (θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ) : TotalListDifferential κ (T γ u M θ) = T γ u M (TotalListDifferential κ θ) := by
  suffices ∀ n, ∀ s : List (GL (Fin N) K), s.length = n → ∀ θ : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ,
      TotalListDifferential κ (T γ u M θ) s = T γ u M (TotalListDifferential κ θ) s by
    funext s; exact this _ s rfl θ
  intro n
  induction n with
  | zero =>
    intro s hs θ
    obtain rfl := List.length_eq_zero_iff.1 hs
    funext a
    simp [T, Dt_nil_eq_zero]
  | succ n ih =>
    intro s hs θ
    obtain ⟨x, r, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
    rw [Dt_cons_eq_sub_coboundary, cone_translate, T_E hκ γ M hu,
      cob_congr (x :: r) _ (T γ u M (TotalListDifferential κ (cn (γ * x) θ))) (fun v hv => ih v (by simp at hv hs; omega) _),
      T_cob]
    funext a
    simp only [T, List.map_cons, Dt_cons_eq_sub_coboundary κ θ (γ * x), Pi.sub_apply, Matrix.sub_vecMul]

theorem isCx_Dt_of_isCx {V : GL (Fin N) K →* Matrix δ δ ℂ} {η : ArtinSoluble.L.Op.AdelicCochain K N ℂ δ}
    (h : ArtinSoluble.L.Op.IsComplexCochain V U η) : ArtinSoluble.L.Op.IsComplexCochain V U (TotalListDifferential κ η) := by
  refine ⟨rfl, fun γ s a => ?_, fun u hu s a => ?_⟩
  · have e : T γ 1 (V γ) η = η := by funext s a; simp [T, h.left]
    have := congrFun (congrFun (totalListDifferential_comm_operator hκ γ (V γ) (one_mem U) η) s) a
    rw [e] at this
    simpa [T] using this.symm
  · have e : T 1 u 1 η = η := by funext s a; simp [T, h.right u hu]
    have := congrFun (congrFun (totalListDifferential_comm_operator hκ 1 1 hu η) s) a
    rw [e] at this
    simpa [T] using this.symm

end ArtinGaloisProofs.ListCochainAcyclicHomotopy

theorem ArtinGalois.WhitneyFormsOnLists.htpyAlg_holds : ArtinGalois.WhitneyFormsOnLists.HtpyAlg := by
  unfold ArtinGalois.WhitneyFormsOnLists.HtpyAlg
  intro K _ _ N δ _ _ V U κ q hκ η hη hc _
  refine ⟨ArtinGaloisProofs.ListCochainAcyclicHomotopy.TotalListDifferential κ η, ArtinGaloisProofs.ListCochainAcyclicHomotopy.isCx_Dt_of_isCx hκ hη, ?_⟩
  funext s a j
  have h := ArtinGaloisProofs.ListCochainAcyclicHomotopy.htpy hκ s.length s rfl η hη.nil
  rw [hc, ArtinGaloisProofs.ListCochainAcyclicHomotopy.totalListDifferential_zero hκ] at h
  simpa [ArtinGaloisProofs.ListCochainAcyclicHomotopy.E] using congrFun (congrFun h a) j
