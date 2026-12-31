import Gln.GaussianModel.Arakelov.Transfer.CellValues
import Gln.GaussianModel.Arakelov.Transfer.Defs
import Gln.GaussianModel.Varieties.Transfer.Koszul

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties Discrete GaussianFoundations.Laurent RamanujanBound
open GaussianVarieties.Transfer (Term Formula)
open Fintype (card)
open Maass (Scale)
open GaussianFoundations (Site)
variable {τ : Scale} {U : Ruler} {𝔽 F R σ L ν α J Ω : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R}
  [Fintype σ] [DecidableEq σ] [Fintype L] [DecidableEq L] [Fintype ν] [DecidableEq ν] [Fintype α] [Fintype J] [Fintype Ω] [DecidableEq Ω] {b : ℕ}
  {ι : Link τ U b} {ρ : Realisation τ γ 𝔽}

theorem solutions_eq (T : Submodule 𝔽 (Ω → 𝔽)) (M) (f : J → α → 𝔽) : solutions T M f = solve T M fun j p => (LinearMap.mulRight 𝔽 (f j p)).compLeft Ω := rfl

variable (ι ρ) in
theorem Link.tendsto_terms (l : L ↪ Site) (t : Option J → Term (Letter Qbar ν L)) (f : J → α → F) {w : ℕ → ℕ} (hw : ∀ i, w i = b * γ.n i) :
    letI T j := (t j).eval fun s => (ι.mat ρ l fun _ => letter _ s).vecMulLinear
    Tendsto (fun i => size (solutions (extend R (value (t none) (w i))) (fun j => extend R (value (t (some j)) (w i))) fun j p => γ.lift (f j p) i) / γ.n i ^ card L) γ.filter
      (𝓝 (size (solutions (T none) (T <| some ·) (ρ.coef <| f · ·)))) := by
  have ceil (i) : ⌈(b : ℝ) * γ.n i⌉₊ = b * γ.n i := by rw [← Nat.cast_mul, Nat.ceil_natCast]
  obtain rfl := funext fun i => (hw i).trans (ceil i).symm
  obtain ⟨β, δ, _, _, A, B, e⟩ := exists_formulas α t
  obtain ⟨x, a, lines⟩ := ι.exists_lines (ν := ν) ρ l
  let Z : Letter Qbar ν L ⊕ J × α → Matrix ν ν (L × Qbar × ℝ ⊕ Qbar ⊕ J × α) :=
    Sum.elim (·.map (.map id .inl)) fun s => of fun u v => .inr (if u = v then .inr s else .inl 0)
  have real {𝔽 κ : Type} [Ring 𝔽] [Fintype κ] [DecidableEq κ] (x : _ → Matrix κ κ 𝔽) (c : Qbar →+* 𝔽) (f : J × α → 𝔽) :
      Sum.elim (realise x c) (f · • 1) = fun s => realise x (Sum.elim c f) (Z s) := by
    ext (s | s) ⟨u, p⟩ ⟨v, q⟩
    · simp [Z, realise_map]
    · by_cases u = v <;> simp [Z, realise, one_apply, *]
  have stage (w) : (fun s : Letter Qbar ν L => (letter w s).map (algebraMap Qbar R)) = realise (fun s => (Line.jet _ s).map (algebraMap Qbar R)) (algebraMap Qbar R) :=
    funext (map_realise _ _)
  have pos := Nat.cast_pos (α := ℝ) |>.2 ι.pos
  have lim {β : Type} [Fintype β] (A : Formula _ β δ) :
      Tendsto (fun i => frank (Sum.elim (fun s : Letter Qbar ν L => (letter ⌈(b : ℝ) * γ.n i⌉₊ s).map (algebraMap Qbar R)) fun s : J × α => γ.lift (f s.1 s.2) i • 1) A / γ.n i ^ card L)
        γ.filter (𝓝 (frank (Sum.elim (fun s => ι.mat ρ l fun _ => letter _ s) fun s => ρ.coef (f s.1 s.2) • 1) A)) := by
    rw [funext (a · |>.2)]; erw [real x (ρ.coef.comp (algebraMap ..))]
    rw [frank_realise _ (.inl ·) (by simp), show Sum.elim _ _ = (ρ.coef <| Sum.elim (algebraMap Qbar F) f.uncurry ·) by ext (_ | _) <;> rfl, ← realise_map, lines]
    refine ((tendsto_lineRank γ pos (Sum.elim (algebraMap Qbar F) f.uncurry) (fun e i => Sum.elim (algebraMap Qbar R) (fun s : J × α => γ.lift (f s.1 s.2) i) e)
      (Sum.forall.2 ⟨fun c => (AlgHomClass.commutes _ c).trans (AlgHomClass.commutes γ.emb c).symm, fun _ => γ.mk_lift _⟩) _).const_mul _).congr fun i => ?_
    rw [stage, real, frank_realise _ (.inl ·) (by simp)]
    rw [show (⌈(b : ℝ) * γ.n i⌉₊ : ℝ) = b * γ.n i by simp [ceil], mul_pow]; field_simp
  simp only [solutions_eq, value, extend_eval, e]
  refine (((lim A).sub (lim B)).const_sub _).congr fun i => ?_
  have := γ.pos i
  rw [sub_div, sub_div]; congr 1; simp [ceil, mul_pow]; field_simp

theorem size_solutions_widen {w} (T : Submodule 𝔽 (ν × (σ → Fin w) → 𝔽)) (M) (f : J → α → 𝔽) :
    size (solutions (widen T) (widen <| M ·) f) = w ^ 3 * size (solutions T M f) := by
  have inf {M : Type} [AddCommGroup M] [Module 𝔽 M] [FinDim 𝔽 M] (T : Submodule 𝔽 M) (Y) (f : J → α → _) := size_solve_pi (β := Spare → Fin w) (T := T) (Y := Y) (f := f)
  refine .trans ?_ ((inf T M _).trans (by simp [solutions_eq]; exact .inl rfl))
  rw [← size_map (T := solutions ..) (φ := (LinearEquiv.piCongrRight fun _ : α => sliced 𝔽 w).toLinearMap) (by simp), Submodule.map_equiv_eq_comap_symm]
  exact congrArg size (Submodule.ext ((LinearEquiv.piCongrRight fun _ : α => sliced 𝔽 w).surjective.forall.2 fun x => by simp [solutions_eq, mem_solve, widen, -LinearEquiv.piCongrRight_symm]; exact fun _ => .rfl))

theorem Link.Pair.tendsto {l : Spare ⊕ σ ↪ Site} {T : Option J → ∀ i, Submodule Qbar (ν × _ → _)} {T' : Option J → _} (h : ∀ j, ι.Pair ρ l (T j) (T' j)) (f : J → α → F)
    {s : ℕ → U} (hs : Tendsto s γ.filter U.l) (hw : ∀ i, U.w (s i) = b * γ.n i) :
    Tendsto (fun i => size (solutions (extend R (T none (s i))) (fun j => extend R (T (some j) (s i))) fun j p => γ.lift (f j p) i) / γ.n i ^ card σ) γ.filter
      (𝓝 (size (solutions (T' none) (T' <| some ·) (ρ.coef <| f · ·)))) := Metric.tendsto_nhds.2 fun ε pos => by
  have := ι.pos
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (2 * (card α + card J) * b ^ card σ + 1)
  choose t near using fun j => exists_term (h j).1 p
  have real (j) := ((ι.generic ρ l).gap_eq (h j).2 (.term (t j))).trans_le (ι.gap_le (near j) :)
  have x := abs_solve_sub (f := fun j p => (LinearMap.mulRight 𝔽 (ρ.coef (f j p))).compLeft _) (real none) (real <| some ·)
  filter_upwards [hs.eventually (eventually_all.2 near), Metric.tendsto_nhds.1 (ι.tendsto_terms ρ l t f hw) (b ^ 3 * δ) (by positivity)] with i near y
  have stage (j) : gap size (widen (extend R (T j (s i)))) (extend R (value (t j) _)) ≤ δ * U.w (s i) ^ card (Spare ⊕ σ) := by
    grw [← near j, ← gap_extend (𝔽 := R)]; apply le_of_eq; congr 1; ext; simp [widen, mem_extend]; exact forall_comm
  have z := abs_solve_sub (f := fun j p => (LinearMap.mulRight R (γ.lift (f j p) i)).compLeft _) (stage none) (stage <| some ·)
  simp only [← solutions_eq, size_solutions_widen] at x z
  generalize size (solutions (J := J) (α := α) (extend R (T none (s i))) _ _) = A, size (solutions (J := J) (α := α) (extend R (value (t none) (U.w (s i)))) _ _) = A' at y z ⊢
  have := γ.pos i
  obtain ⟨A, rfl⟩ : ∃ a : ℝ, a * γ.n i ^ card σ = A := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  obtain ⟨A', rfl⟩ : ∃ a : ℝ, a * γ.n i ^ card (Spare ⊕ σ) = A' := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
  replace z : |b ^ 3 * A - A'| ≤ (card α + card J) * (b ^ card (Spare ⊕ σ) * δ) := le_of_mul_le_mul_right (a := |(γ.n i ^ card (Spare ⊕ σ) : ℝ)|)
    (by rw [← abs_mul]; convert z using 1 <;> simp [hw, -abs_mul] <;> ring_nf) (by positivity)
  rw [mul_div_cancel_right₀ _ (by positivity), Real.dist_eq] at y ⊢
  refine lt_of_le_of_lt (le_of_mul_le_mul_left (a := |(b ^ 3 : ℝ)|) ?_ (by positivity)) small
  grw [← abs_mul, mul_sub, abs_sub_le _ A', z, (abs_sub_le ..).trans (add_le_add y.le ((abs_sub_comm ..).trans_le x))]
  simp [pow_add]; linarith

variable {S : Blocks} {X : Variety Qbar} [e : Embedded X S]

variable (X) in
def mark (m : S.Mark) (n : ℕ) : Submodule Qbar X.A := ((m.ideal (S.units n)).map e.reduce).restrictScalars Qbar

theorem size_sol (ψ : X.A →ₗ[Qbar] Ω → Qbar) {g} (inj : ∀ x ∈ X.deg (e.degree g), ψ x = 0 → x = 0) (m : J → S.Mark) (n : ℕ) (f : J → α → R) :
    size (Problem.sol (.range fun j => (m j, f j)) (S.units n) g) =
      size (solutions (extend R ((X.deg (e.degree g)).map ψ)) (fun j => extend R ((X.deg (e.degree g) ⊓ mark X (m j) n).map ψ)) f) := by
  let θ : S.Ring ≃ₐ[Qbar] X.A := .ofBijective (Ideal.Quotient.liftₐ _ e.reduce fun _ => e.reduce_eq_zero.2)
    ⟨(injective_iff_map_eq_zero _).2 (Ideal.Quotient.mk_surjective.forall.2 fun _ h => Ideal.Quotient.eq_zero_iff_mem.2 (e.reduce_eq_zero.1 h)), .of_comp (g := S.reduce) e.surjective⟩
  let M (j) := (((m j).ideal (S.units n)).map S.reduce).restrictScalars Qbar
  have deg : (S.sections g).map θ.toLinearMap = X.deg (e.degree g) := by rw [e.deg_eq, Blocks.sections, ← Submodule.map_comp]; rfl
  have marks (j) : (M j).map θ.toLinearMap = mark X (m j) n := Submodule.ext fun _ =>
    (Ideal.mem_map_iff_of_surjective θ.toAlgHom θ.surjective).symm.trans (by rw [Ideal.map_mapₐ]; rfl)
  let Ψ : TensorProduct Qbar R S.Ring →ₗ[R] Ω → R := TensorProduct.AlgebraTensorModule.lift (.toSpanSingleton R _ ((Algebra.linearMap Qbar R).compLeft Ω ∘ₗ ψ ∘ₗ θ.toLinearMap))
  have map (V : Submodule Qbar _) : (V.baseChange R).map Ψ = extend R ((V.map θ.toLinearMap).map ψ) := by
    simp [Submodule.baseChange_eq_span, Submodule.map_span, extend, Set.image_image, Ψ]; rfl
  have inf (j) : (S.sections g).baseChange R ⊓ (M j).baseChange R = (S.sections g ⊓ M j).baseChange R := by ext; simp [Marked.mem_baseChange, forall_and]
  simp only [← deg, ← marks, ← Submodule.map_inf θ.toLinearMap θ.injective, ← map, ← inf]
  refine .trans (congrArg size (Submodule.ext fun _ => by simp only [Problem.mem_sol, mem_solve, Set.forall_mem_range]; rfl))
    (size_solve_map (f := fun j p => .mulRight R (f j p ⊗ₜ 1)) Ψ (fun x m z => ?_) fun j p x m => ⟨?_, ?_⟩).symm
  · have k (l : R →ₗ[Qbar] Qbar) : ψ (θ (Marked.slice l x)) = l ∘ Ψ x := by clear m z; induction x <;> ext <;> simp_all [Ψ, ← Algebra.commutes, ← Algebra.smul_def, mul_comm]
    simpa using (Marked.mem_baseChange (A := ⊥)).2 fun l => θ.map_eq_zero_iff.1 (inj _ (deg.le ⟨_, Marked.mem_baseChange.1 m l, rfl⟩) (by simp [k, z]))
  · refine Marked.mem_baseChange.2 fun l => ?_
    convert Marked.mem_baseChange.1 m (l ∘ₗ .mulRight _ (f j p)) using 1
    clear m; induction x <;> simp_all [add_mul]
  · clear m
    induction x with
    | tmul => ext; simp [Ψ, mul_assoc, Algebra.commutes]
    | add _ _ a b => simp only [map_add, a, b]

variable (X) in
theorem exists_continuity (m : J → S.Mark) {a : S.ι → ℝ} (pos : ∀ k, 0 < a k) {ε : ℝ} (p : 0 < ε) : ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∃ v, ∀ (m' : J → S.Mark) (g : S.ι → ℕ),
    (∀ j, (m j).Near η (m' j)) → (∀ k, if S.moving k then |g k - a k * n| ≤ η * n else g k = ⌈a k⌉) →
      |dim (X.deg (e.unit g) ⊓ ⨅ j, mark X (m' j) n) - v| ≤ ε * S.vol (S.units (n : ℝ)) := by
  obtain ⟨_⟩ := nonempty_ground
  refine (Problem.exists_near Setting.R Unit m (fun k _ => pos k) p).imp fun η h => ⟨h.1, h.2.mono fun n h => ⟨_, fun m' g x y =>
    le_of_eq_of_le (congrArg (|· - _|) ?_) (h m' (g ·) 1 x y)⟩⟩
  obtain ⟨ψ, h⟩ := (Module.finBasis Qbar (X.deg (e.unit g))).equivFun.toLinearMap.exists_extend
  have inj (x) (m : x ∈ X.deg (e.unit g)) (z : ψ x = 0) : x = 0 := congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff _).1 (congr($h ⟨x, m⟩).symm.trans z))
  rw [← size, size_sol ψ inj, ← dim_map (Y := _ ⊓ _) ψ fun x m => inj x m.1, ← size_extend (𝔽 := Setting.R)]
  refine .trans (by simp [size_pi]) (congrArg size (a₁ := .pi .univ fun _ : Unit => extend _ ((X.deg (e.unit g) ⊓ ⨅ j, mark X (m' j) n).map ψ)) (Submodule.ext fun x => ?_))
  have mem (y) : y ∈ (X.deg (e.unit g) ⊓ ⨅ j, mark X (m' j) n).map ψ ↔ y ∈ (X.deg (e.unit g)).map ψ ∧ ∀ j, y ∈ (X.deg (e.unit g) ⊓ mark X (m' j) n).map ψ := by
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_iInf]
    exact ⟨by grind, fun ⟨⟨z, m, e⟩, h⟩ => ⟨z, ⟨m, fun j => (h j).elim fun _ h => sub_eq_zero.1 (inj _ (sub_mem h.1.1 m) (by simp [e, h.2])) ▸ h.1.2⟩, e⟩⟩
  simp [solutions_eq, mem_solve, mem_extend, mem, -Submodule.mem_map, Unique.forall_iff, forall_and]; exact and_congr .rfl forall_comm

end Arakelov.Transfer
