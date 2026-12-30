import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Cusps
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.FreeBasis

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
open Function SurfaceGroup

variable {r : ℕ} {P Q F : Type} [Group P] [TopologicalSpace P]

abbrev Free (r : ℕ) := ProSurface 0 (r + 1)

def basis (i : Fin r) : Free r := η (Push.gen (.inr (.inr i)))

theorem mem_of_basis (f : Free r →ₜ* P) (S : Subgroup P) (hS : IsClosed (S : Set P))
    (h : ∀ i, f (basis i) ∈ S) (w) : f w ∈ S :=
  denseRange_η.induction_on (p := (f · ∈ S)) w (hS.preimage f.2) <|
    Push.mem_of_gen (S.comap (f.1.comp η)) (Sum.rec finZeroElim (Sum.rec finZeroElim h))

theorem ext_basis [T2Space P] (f f' : Free r →ₜ* P) (h : ∀ i, f (basis i) = f' (basis i)) : ∀ w, f w = f' w :=
  mem_of_basis (.id _) (f.1.eqLocus f'.1) (isClosed_eq f.2 f'.2) h

@[simp] theorem comp_cons {X Y : Type} (f : X → Y) (x : X) (v : Fin r → X) :
    f ∘ Matrix.vecCons x v = Matrix.vecCons (f x) (f ∘ v) := Fin.comp_cons ..

@[simp] theorem comp_nil {X Y : Type} (f : X → Y) : f ∘ ![] = ![] := Matrix.empty_eq _

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
  [FunLike F P Q] [MonoidHomClass F P Q] [ContinuousMapClass F P Q]

def eval (v : Fin r → P) : Free r →ₜ* P := Completion.lift (Push.ofValues (Sum.elim ![] (Sum.elim ![] v)))

@[simp] theorem eval_basis (v : Fin r → P) (i) : eval v (basis i) = v i := by simp [eval, basis]

@[simp] theorem map_eval (f : F) (v : Fin r → P) : ∀ w, f (eval v w) = eval (f ∘ v) w :=
  ext_basis (.comp ⟨.mk' f (map_mul f), map_continuous f⟩ (eval v)) _
    fun i => (congrArg f (eval_basis v i)).trans (eval_basis (f ∘ v) i).symm

theorem eval_one {v : Fin r → P} (h : ∀ i, v i = 1) : ∀ w, eval v w = 1 := ext_basis _ 1 (by simpa)

theorem power_pow_eq_one {u : P} {k : ℕ} (h : u ^ k = 1) : ∀ m, power u m ^ k = 1 :=
  Completion.ext fun m => by rw [power_η, ← zpow_natCast, zpow_comm, zpow_natCast, h, one_zpow]

theorem power_commute (u : P) : ∀ m, power u m * u = u * power u m :=
  Completion.ext fun m => by rw [power_η]; group

abbrev Parity := Multiplicative (ZMod 2)

theorem exists_colouring {G : Type} [Group G] {u z : G} (h : ∀ x (j l : ℤ), u ^ j * x * z ^ l = x → Even j) :
    ∃ m : G → Parity, ∀ x (j l : ℤ), m (u ^ j * x * z ^ l) = .ofAdd (j : ZMod 2) * m x := by
  let R (x y : G) := ∃ j l : ℤ, u ^ j * x * z ^ l = y
  choose a b e using fun x => Classical.epsilon_spec (p := R x) ⟨x, 0, 0, by simp⟩
  refine ⟨fun x => .ofAdd (-a x), fun x j l => ?_⟩
  have hR : R (u ^ j * x * z ^ l) = R x := funext fun y => propext
    ⟨fun ⟨s, t, h⟩ => ⟨s + j, l + t, by rw [← h]; group⟩, fun ⟨s, t, h⟩ => ⟨s - j, t - l, by rw [← h]; group⟩⟩
  have e' := (e _).trans ((congrArg Classical.epsilon hR).trans (e x).symm)
  dsimp only
  generalize a (u ^ j * x * z ^ l) = s, b (u ^ j * x * z ^ l) = t at e' ⊢
  have := (h (u ^ a x * x * z ^ b x) (s + j - a x) (l + t - b x) (.trans (by group) e')).intCast_zmod_two
  rw [← ofAdd_add]
  push_cast at this
  exact congrArg _ (by linear_combination -this)

def KeepsOrder (i : Fin r) (Z : Free r) (k₀ : ℕ) : Prop :=
  ∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (v : Fin r → Q) (m : Q) (k : ℕ),
    (∀ w, eval v w ^ k = 1) → eval (update v i (m * v i * m⁻¹)) Z ^ (k * k₀) = 1

theorem exists_parity_cover {k : ℕ} (hk : k ≠ 0) : ∃ (D : Type) (_ : Group D) (_ : Finite D) (ε : D →* Parity),
    Surjective ε ∧ ∀ d, d ^ k = 1 → ε d = 1 := by
  have : NeZero (k * 2) := ⟨by omega⟩
  let f := ZMod.castHom (dvd_mul_left 2 k) (ZMod 2)
  refine ⟨_, _, inferInstance, f.toAddMonoidHom.toMultiplicative, ZMod.ringHom_surjective f, ?_⟩
  refine ZMod.natCast_zmod_surjective.forall.2 fun j (h : k • (j : ZMod (k * 2)) = 0) => show f j = 0 from ?_
  rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, mul_dvd_mul_iff_left hk] at h
  rwa [map_natCast, ZMod.natCast_eq_zero_iff]

variable {i : Fin r} {Z : Free r} {k₀ : ℕ}

open RegularWreathProduct in
theorem KeepsOrder.exists_odd_cycle (h : KeepsOrder i Z k₀) (hk : k₀ ≠ 0)
    (hZ : eval (Pi.mulSingle i (.ofAdd 1) : Fin r → Parity) Z ≠ 1) {G : Type} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (q : Free r →ₜ* G) :
    ∃ (x : G) (j l : ℤ), q (basis i) ^ j * x * q Z ^ l = x ∧ ¬ Even j := by
  by_contra! H
  obtain ⟨m, hm⟩ := exists_colouring H
  have right (x) : m (x * q Z) = m x := by simpa using hm x 0 1
  have left (x) : m x = .ofAdd 1 * m ((q (basis i))⁻¹ * x) := by simpa using hm ((q (basis i))⁻¹ * x) 1 0
  obtain ⟨D, _, _, ε, hε, hD⟩ := exists_parity_cover (mul_ne_zero (Nat.card_pos (α := G)).ne' hk)
  choose s hs using hε
  let : TopologicalSpace (D ≀ᵣ G) := ⊥
  have : DiscreteTopology (D ≀ᵣ G) := ⟨rfl⟩
  have order := h (D ≀ᵣ G) (fun j => inl (q (basis j))) ⟨s ∘ m, 1⟩ (Nat.card G) fun w => by
    obtain ⟨x, hx⟩ := mem_of_basis (eval fun j => inl (q (basis j))) (inl (D := D)).range (isClosed_discrete _) (by simp) w
    rw [← hx, ← map_pow, pow_card_eq_one', map_one]
  generalize hΦ : eval (P := D ≀ᵣ G) (update _ i _) = Φ at order
  have key : ∀ w, (Φ w).2 = q w ∧ (∀ x, (Φ w).1 (x * q Z) = (Φ w).1 x) ∧
      ∀ x, ε ((Φ w).1 x) = eval (Pi.mulSingle i (.ofAdd 1)) w :=
    mem_of_basis (Φ.prod (q.prod (eval (Pi.mulSingle i (.ofAdd 1) : Fin r → Parity))))
      { carrier := {p | p.1.2 = p.2.1 ∧ (∀ x, p.1.1 (x * q Z) = p.1.1 x) ∧ ∀ x, ε (p.1.1 x) = p.2.2}
        one_mem' := by simp
        mul_mem' := fun ⟨a, b, c⟩ ⟨a', b', c'⟩ => by simp [← mul_assoc, a, b, c, a', b', c']
        inv_mem' := fun ⟨a, b, c⟩ => by simp [← mul_assoc, a, b, c] }
      (isClosed_discrete _) fun j => by
        subst hΦ
        by_cases e : j = i <;> simp [e, ← mul_assoc, right, hs, mul_inv_eq_iff_eq_mul, ← left]
  have pow (k : ℕ) : (Φ (Z ^ k)).1 1 = (Φ Z).1 1 ^ k := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', -map_pow, (key Z).1, ← (key (Z ^ k)).2.1 (q Z)⁻¹, ih]
  exact hZ (((key Z).2.2 1).symm.trans (hD _ (by rw [← pow, map_pow, order]; rfl)))

theorem KeepsOrder.exists_conj_power (h : KeepsOrder i Z k₀) (hr : 2 ≤ r) (hk : k₀ ≠ 0)
    (hZ : eval (Pi.mulSingle i (.ofAdd 1) : Fin r → Parity) Z ≠ 1) : ∃ γ m, Z = γ * power (basis i) m * γ⁻¹ := by
  obtain ⟨⟨γ, j, l⟩, e⟩ : 1 ∈ Set.range fun p : Free r × _ × _ =>
      p.1⁻¹ * (power (basis i) (p.2.1 ^ 2 * η (.ofAdd 1)) * p.1 * power Z p.2.2) := by
    refine mem_of_finite_quotients (isCompact_range (by fun_prop)).isClosed fun G _ _ _ _ q hq => ?_
    obtain ⟨x, _, l, e, hj⟩ := h.exists_odd_cycle hk hZ q
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.1 hj
    obtain ⟨x, rfl⟩ := hq x
    rw [zpow_add_one, zpow_mul', zpow_ofNat] at e
    exact ⟨_, ⟨(x, η (.ofAdd j), η (.ofAdd l)), rfl⟩, by simp [e]⟩
  have ne : power (basis i) (j ^ 2 * η (.ofAdd 1)) ≠ 1 := fun e => by
    simpa [show ∀ p : Parity, p ^ 2 = 1 by decide] using congr(eval (fun _ => (.ofAdd 1 : Parity)) $e)
  dsimp only at e
  generalize j ^ 2 * η (.ofAdd 1) = j at e ne
  have e : power (basis i) j = γ * power Z l⁻¹ * γ⁻¹ := by
    rw [map_inv, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, ← inv_mul_eq_one.1 e]
  obtain ⟨m, hm : power (basis i) m = _⟩ := mem_inertia.1 (inertia_malnormal (γ := γ * Z * γ⁻¹)
    (i := i.castSucc) (j := i.castSucc) (by omega) ne (mem_inertia.2 ⟨j, rfl⟩)
    (mem_inertia.2 ⟨j, e.trans (by rw [e, conj_mul, ← power_commute]; group)⟩)).2
  exact ⟨γ⁻¹, m, by rw [hm]; group⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Stability
