import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.LeadingForms.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Purity₂.PurityLeadingForms
open Filter Topology Chars
open Crys (Lead)
open Crys.Disc (half)
variable {p : ℕ} [Fact p.Prime] {C ι σ V : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedAlgebra ℚ_[p] C] [Fintype ι] [DecidableEq ι] [Fintype σ] [AddCommGroup V] {m : ℕ} {F : Crys.Disc p C → C} {v : C}

theorem lead_mul (h : Lead F m v) (c : C) : Lead (fun ξ => c * F ξ) m (c * v) := (Lead.const c).mul h

theorem lead_sub {F' v'} (h : Lead F m v) (k : Lead F' m v') : Lead (fun ξ => F ξ - F' ξ) m (v - v') := by
  simpa [sub_eq_add_neg] using h.add (lead_mul k (-1))

theorem lead_prod {F : σ → Crys.Disc p C → C} {m : σ → ℕ} {v : σ → C} (h : ∀ i, Lead (F i) (m i) (v i)) :
    Lead (fun ξ => ∏ i, F i ξ) (∑ i, m i) (∏ i, v i) := by
  simpa [Lead, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] using tendsto_finsetProd .univ fun i _ => h i

theorem lead_tw (h : Lead F m v) (c : C) (y : 𝔾 p → ℤ_[p]) (g) : Lead (fun ξ => c * tw y ξ g * F ξ) m (c * v) := by
  simpa [tw] using (lead_mul (Lead.of_approx (Approx.apply (C := C) (Multiplicative.ofAdd (y g)))) c).mul h

variable (p C m) in
theorem lead_bound : ∃ B : ℝ, ∀ (F : Crys.Disc p C → C) v M, Approx (half p C) F → Lead F m v → (∀ ξ ∈ half p C, ‖F ξ‖ ≤ M) → ‖v‖ ≤ M * B := by
  obtain ⟨ξ, mem, ne⟩ := (Crys.Disc.mem_half.and (Crys.Disc.t_ne (p := p) (C := C))).exists
  refine ⟨‖(Crys.Disc.t ξ ^ m)⁻¹‖ + 2 ^ (m + 1) * ‖Crys.Disc.t ξ‖, fun F v M a l b => ?_⟩
  obtain ⟨c, l', k⟩ := Lead.scalar a fun _ => l.lower
  obtain rfl := l.unique l'
  grw [norm_le_insert ((Crys.Disc.t ξ ^ m)⁻¹ • F ξ) v, k M b ξ mem ne, norm_smul, b ξ mem]
  linarith

theorem lead_lim {G : ℕ → Crys.Disc p C → C} {u : ℕ → C} {ε : ℕ → ℝ} (a : Approx (half p C) F) (b : ∀ k, Approx (half p C) (G k))
    (le : ∀ k, ∀ ξ ∈ half p C, ‖F ξ - G k ξ‖ ≤ ε k) (z : Tendsto ε atTop (𝓝 0)) (l : ∀ k, Lead (G k) m (u k)) :
    ∃ v, Lead F m v ∧ Tendsto u atTop (𝓝 v) := by
  induction m using Nat.strong_induction_on generalizing u with | _ m ih => ?_
  obtain ⟨v, h⟩ := Lead.next (m := m) a fun j lt => by
    obtain ⟨v, h, t⟩ := ih j lt fun k => (l k).lower lt
    rwa [tendsto_const_nhds_iff.1 t]
  obtain ⟨B, hB⟩ := lead_bound p C m
  exact ⟨v, h, tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm
    (fun k => (norm_sub_rev _ _).trans_le (hB _ _ _ (a.sub (b k)) (lead_sub h (l k)) (le k))) (by simpa using z.mul_const B))⟩

def dot (u : σ → ℤ_[p]) : Multiplicative (σ → ℤ_[p]) →ₜ* Multiplicative ℤ_[p] :=
  ⟨.mk' (fun g => .ofAdd (u ⬝ᵥ g.toAdd)) (dotProduct_add u), continuous_const.dotProduct (R := ℤ_[p]) continuous_toAdd⟩

@[simp] theorem dot_apply (u : σ → ℤ_[p]) (g) : dot u g = .ofAdd (u ⬝ᵥ g.toAdd) := rfl

theorem lead_mon (c : Multiplicative ℤ_[p]) (u : ι → Multiplicative ℤ_[p]) :
    Lead (fun ξ : Crys.Disc p C => (ξ c : C) * ∏ i, (ξ (u i) - 1 : C)) (Fintype.card ι) (∏ i, algebraMap ℚ_[p] C (u i).toAdd) := by
  have a : Lead (fun ξ : Crys.Disc p C => (ξ c : C)) 0 1 := Lead.of_approx (Approx.apply c)
  have b := lead_prod fun i => Lead.apply (C := C) (u i)
  simpa using a.mul b

def Δ (c : V) (u : ι → V) (f : V → C) : C := ∑ J : Finset ι, (-1) ^ Jᶜ.card * f (c + ∑ i ∈ J, u i)

theorem lead_diff {f : Disc p C σ → C} (h : Approx (ball C .univ 2⁻¹) f) : ∃ a : ℕ → Multiplicative (σ → ℤ_[p]) →₀ C,
    ∀ c (u : ι → σ → ℤ_[p]), ∃ v, Lead (fun ξ : Crys.Disc p C => Δ c u fun u => f (ξ.comp (dot u))) (Fintype.card ι) v ∧
      Tendsto (fun k => (a k).sum fun g x => x * ∏ i, algebraMap ℚ_[p] C ↑(u i ⬝ᵥ g.toAdd)) atTop (𝓝 v) := by
  obtain ⟨ε, -, pos, z⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a ha using fun k => h _ (pos k)
  refine ⟨a, fun c u => ?_⟩
  have ap {f : Disc p C σ → C} (h : Approx (ball C .univ 2⁻¹) f) : Approx (half p C) fun ξ => Δ c u fun u => f (ξ.comp (dot u)) :=
    (UnifLim.sum _ fun J _ => ((Approx.const _).mul Crys.Disc.affinoid (by
      simpa only [one_mul] using h.affine Crys.Disc.affinoid 1 (dot _) fun ξ m => by
        rw [one_mul]; exact fun _ _ => m _ trivial)).unif).approx
  refine lead_lim (ε := fun k => ∑ _J : Finset ι, ε k) (ap h) (fun k => ap (f := poly (a k)) fun _ e => ⟨a k, by simp [e.le]⟩) (fun k ξ m => ?_)
    (by simpa using z.const_mul _) fun k => ?_
  · rw [Δ, Δ, ← Finset.sum_sub_distrib]
    exact norm_sum_le_of_le _ fun J _ => by simpa [← mul_sub] using ha k (ξ.comp (dot (c + ∑ i ∈ J, u i))) fun _ _ => m _ trivial
  have l (g) : Lead (fun ξ : Crys.Disc p C => a k g * (ξ (dot c g) * ∏ i, (ξ (dot (u i) g) - 1 : C))) (Fintype.card ι)
      (a k g * ∏ i, algebraMap ℚ_[p] C ↑(u i ⬝ᵥ g.toAdd)) := lead_mul (by
    simpa only [dot_apply, toAdd_ofAdd] using lead_mon (C := C) (dot c g) fun i => dot (u i) g) _
  refine (Lead.sum (a k).support fun g _ => l g).congr fun ξ _ => ?_
  simp only [Δ, poly, Finsupp.sum, sub_eq_add_neg, Fintype.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun g _ => ?_
  simp [sum_dotProduct]; ring

theorem exists_coeffs {Φ : (𝔾 p → Cˣ) → C} {Y : Set (𝔾 p → ℤ_[p])} {O : ι → Submodule ℤ_[p] (𝔾 p → ℤ_[p])}
    (hol : ∀ (σ : Type) [Fintype σ] (y : σ → 𝔾 p → ℤ_[p]), (∀ j, y j ∈ Y) → Approx (ball C .univ 2⁻¹) fun θ => Φ (tw (fun g j => y j g) θ))
    (zero : ∀ i, ∀ y ∈ O i, ∀ ξ, Φ (tw y ξ) = 0) {a b : ι → 𝔾 p → ℤ_[p]} (ha : ∀ i, a i ∈ Y) (hb : ∀ i, b i ∈ Y)
    (oa : ∀ i j, j ≠ i → a j ∈ O i) (ob : ∀ i j, j ≠ i → b j ∈ O i) : ∃ D : Finset ι → C, ∀ c ∈ Y, (∀ i, c ∈ O i) → ∀ t t' : ι → ℤ_[p],
      Lead (fun ξ => Φ (tw (c + ∑ i, (t i • a i + t' i • b i)) ξ)) (Fintype.card ι)
        (∑ J, D J * ((∏ i ∈ J, algebraMap ℚ_[p] C (t i)) * ∏ i ∈ Jᶜ, algebraMap ℚ_[p] C (t' i))) := by
  have (J : Finset ι) : ∃ D : C, ∀ v, Lead (fun ξ => Δ 0 (fun i => if i ∈ J then a i else b i) fun y => Φ (tw y ξ)) (Fintype.card ι) v → D = v :=
    (fun F : Crys.Disc p C → C => (⟨limUnder (Crys.Disc.centre p C) fun ξ => (ξ.t ^ Fintype.card ι)⁻¹ • F ξ, fun _ h => Tendsto.limUnder_eq h⟩ :
      ∃ D : C, ∀ v, Lead F (Fintype.card ι) v → D = v)) _
  choose D hD using this
  refine ⟨D, fun c hc oc t t' => ?_⟩
  let y : Option (ι ⊕ ι) → 𝔾 p → ℤ_[p] := fun j => j.elim c (Sum.elim a b)
  obtain ⟨s, h⟩ := lead_diff (ι := ι) (hol _ y (by rintro (_ | i | i); exacts [hc, ha i, hb i]))
  choose v l lim using h
  let f := Fintype.linearCombination ℤ_[p] y
  replace l (c u) : Lead (fun ξ => Δ (f c) (fun i => f (u i)) fun y => Φ (tw y ξ)) (Fintype.card ι) (v c u) := (l c u).congr fun ξ _ => by
    have this (u) : tw (fun g j => y j g) (ξ.comp (dot u)) = tw (f u) ξ := funext fun g =>
      congrArg (fun x => ξ (.ofAdd x)) (show u ⬝ᵥ (fun j => y j g) = f u g by simp [f, Fintype.linearCombination_apply, dotProduct])
    simp only [Δ, this, map_add, map_sum]
  obtain ⟨e, he⟩ : ∃ e : _ → _, ∀ j, f (e j) = y j := ⟨(Pi.single · 1), by simp [f]⟩
  have eD (J) : D J = v 0 fun i => if i ∈ J then e (some (.inl i)) else e (some (.inr i)) :=
    hD J _ ((l _ _).congr fun ξ _ => by simp only [apply_ite f, he, map_zero]; rfl)
  convert l (e none) fun i => t i • e (some (.inl i)) + t' i • e (some (.inr i)) using 2
  · simp only [map_add, map_smul, he]
    rw [Δ, Fintype.sum_eq_single (.univ : Finset ι) fun J n => ?_]
    · simp [y]
    obtain ⟨i, n⟩ := not_forall.1 (mt Finset.eq_univ_of_forall n)
    exact mul_eq_zero_of_right _ (zero i _ (add_mem (oc i) (sum_mem fun j m => have k := ne_of_mem_of_not_mem m n
      add_mem (Submodule.smul_mem _ _ (oa i j k)) (Submodule.smul_mem _ _ (ob i j k)))) _)
  simp only [eD]
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun J _ => (lim _ _).mul_const _) ((lim _ _).congr fun k => ?_)
  simp only [Finsupp.sum, Finset.sum_mul, add_dotProduct, PadicInt.coe_add, map_add, Fintype.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.prod_mul_prod_compl J, mul_assoc, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 2 <;> refine Finset.prod_congr rfl fun i m => ?_
  · simp [m, mul_comm]
  · simp [Finset.mem_compl.1 m, mul_comm]

variable {U U' : Disc p C σ → Prop}

def Near (U : Disc p C σ → Prop) : Prop :=
  ∀ r < (1 : ℝ), ∃ h : Disc p C σ → C, Approx (ball C .univ r) h ∧ h 1 ≠ 0 ∧ ∀ θ ∈ ball C .univ r, h θ ≠ 0 → U θ

theorem Near.mono (h : Near U) (k : ∀ θ, U θ → U' θ) : Near U' := fun r l => (h r l).imp fun _ h => ⟨h.1, h.2.1, fun θ a b => k θ (h.2.2 θ a b)⟩

theorem Near.and (h : Near U) (k : Near U') : Near fun θ => U θ ∧ U' θ := fun r l =>
  let ⟨_, a, b, c⟩ := h r l
  let ⟨_, a', b', c'⟩ := k r l
  ⟨_, a.mul (affinoid_ball l) a', mul_ne_zero b b', fun θ m n => (mul_ne_zero_iff.1 n).imp (c θ m) (c' θ m)⟩

variable (p C σ) in
def zariskiBallGenericFilter : Filter (Disc p C σ) where
  sets := {A | ∃ h : Disc p C σ → C, Approx (ball C .univ 2⁻¹) h ∧ (∃ θ ∈ ball C .univ 2⁻¹, h θ ≠ 0) ∧ ∀ θ ∈ ball C .univ 2⁻¹, h θ ≠ 0 → θ ∈ A}
  univ_sets := ⟨_, .const 1, ⟨1, one_mem_ball (by norm_num), one_ne_zero⟩, by simp⟩
  sets_of_superset h k := h.imp fun _ h => ⟨h.1, h.2.1, fun θ a b => k (h.2.2 θ a b)⟩
  inter_sets := fun ⟨_, a, ⟨_, m, b⟩, c⟩ ⟨_, a', ⟨_, m', b'⟩, c'⟩ => ⟨_, a.mul (affinoid_ball (by norm_num)) a',
    by_contra fun n => b (a.eq_zero_of_mul (p := p) a' (by norm_num) m' b' (fun θ m k => by_contra fun l => n ⟨θ, m, mul_ne_zero l k⟩) _ m),
    fun θ m n => (mul_ne_zero_iff.1 n).imp (c θ m) (c' θ m)⟩

theorem exists_mem {X : Set (Disc p C σ)} (d : GermDense X) (h : ∀ᶠ θ in zariskiBallGenericFilter p C σ, U θ) : ∃ θ ∈ X, U θ := by
  obtain ⟨h, a, ⟨_, m, b⟩, c⟩ := h
  by_contra n
  exact b (a.eq_zero (p := p) (by norm_num) d (one_mem_ball (by norm_num)) (fun θ x m => by_contra fun k => n ⟨θ, x, c θ m (by simpa using k)⟩) _ m)

instance : (zariskiBallGenericFilter p C σ).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h => (exists_mem (.ball one_pos) h).imp fun _ => And.right

theorem Near.ev (h : Near U) (θ₀) : ∀ᶠ θ in zariskiBallGenericFilter p C σ, U (θ₀ * θ) := by
  obtain ⟨r, le, l, m⟩ : ∃ r : ℝ, 2⁻¹ ≤ r ∧ r < 1 ∧ θ₀ ∈ ball C .univ r :=
    let ⟨r, _, l, m⟩ := exists_ball (p := p) θ₀; ⟨_, le_max_left _ r, max_lt (by norm_num) l, ball_mono (le_max_right _ _) m⟩
  obtain ⟨h, a, b, c⟩ := h r l
  refine ⟨_, (a.translate_ball l m).mono (ball_mono le), ?_, fun θ k => c _ (mul_mem_ball l m (ball_mono le k))⟩
  by_contra! n
  exact b (a.eq_zero (p := p) (by linarith) (.ball (r := 2⁻¹) (by norm_num)) m (fun θ k _ => n θ k) _ (one_mem_ball (by linarith)))

theorem tw_mul (y : 𝔾 p → σ → ℤ_[p]) (θ η : Disc p C σ) : tw y (θ * η) = tw y θ * tw y η := rfl
@[simp] theorem tw_one {A : Type} [AddCommGroup A] [TopologicalSpace A] (y : 𝔾 p → A) : tw y (1 : Chars _ C) = 1 := rfl

theorem Near.ev' {A : (𝔾 p → Cˣ) → Prop} {χ y} {θ₁ : Disc p C σ} (h : Near fun θ => A (χ * tw y θ₁ * tw y θ)) (θ₀) :
    ∀ᶠ θ in zariskiBallGenericFilter p C σ, A (χ * tw y (θ₀ * θ)) := by
  simpa only [mul_assoc, ← tw_mul, mul_inv_cancel_left] using h.ev (θ₁⁻¹ * θ₀)

end ArtinSoluble.L.Purity₂.PurityLeadingForms
