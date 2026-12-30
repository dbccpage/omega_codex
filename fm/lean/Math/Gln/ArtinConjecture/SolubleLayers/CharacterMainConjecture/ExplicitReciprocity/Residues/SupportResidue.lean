import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.Annulus
noncomputable section
namespace ArtinSoluble.C.Rec.Sh
open Filter Topology Disc
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {ι X S Q K : Type} [Fintype ι] [DecidableEq ι] {j : ℕ} [CommRing Q] [IsLocalRing Q]
  [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {χ : K →*₀ ℂ_[p]} {k : Emb p K → ℤ}

lemma mon_sub {D : Disc p ι X} {l : Filter S} {x y : S → X} (h : ∀ i b, Tendsto (fun s => D.T (x s) i b - D.T (y s) i b) l (𝓝 0)) (a) :
    Tendsto (fun s => D.mon a (x s) - D.mon a (y s)) l (𝓝 0) := by
  have b (x : S → X) (J : Finset ι) : IsBoundedUnder (· ≤ ·) l ((‖·‖) ∘ fun s => ∏ i ∈ J, D.T (x s) i (a i)) :=
    isBoundedUnder_of ⟨1, fun s => (padicComplexIntegers₄ p).prod_mem fun i _ => (mem_int.1 (T_mem i (a i))).2 _⟩
  unfold mon
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons i J k ih =>
    have t := ((h i (a i)).zero_mul_isBoundedUnder_le (b x J)).add (ih.zero_mul_isBoundedUnder_le (b y {i}))
    rw [add_zero] at t; exact t.congr fun s => by simp only [Finset.prod_cons, Finset.prod_singleton]; ring

lemma to_origin {G : Cover p K ι} {I v τ} (F : CFr G χ k I v) (hv : G.q τ v ≠ 0) {r} (r1 : r < 1) (U : Ultrafilter G.X) (b : ∀ᶠ x in U, G.D.rad x ≤ r)
    (h : ∀ i, Tendsto (qk G k (I i)).1 U (𝓝 0)) (h' : Tendsto (qk G k τ).1 U (𝓝 0)) (i c) : Tendsto (fun x => G.D.T x i c - G.D.T 0 i c) U (𝓝 0) := by
  obtain ⟨a, t⟩ := F.zeros.near r r1 U b h
  have e : G.q τ (a • v) ^ _ = 0 := tendsto_nhds_unique (tendsto_of_T (x := id) (qk G k τ).2 t) h'
  obtain rfl : a = 0 := by simpa [G.q_smul, hv] using eq_zero_of_pow_eq_zero e
  exact tendsto_sub_nhds_zero_iff.2 (by simpa using t i c)

variable {L : Cover p K (Fin 1)} {G : Cover p K (Fin (j + 1))} {G' : Cover p K (Fin (j + 2))} {ρ ρ' : Rad (Fin 1 ⊕ Fin (j + 1))}
local notation "P₁" => p₁ (Cover.D L) (Cover.D G)
local notation "P₂" => p₂ (Cover.D L) (Cover.D G)

lemma centre (φ : (L.D.prod G.D).hol →+* Q) (h : ∀ t ∈ (annulus L.D G.D ρ ρ').N, IsUnit (φ t)) :
    ∃ r < 1, ∃ U : Ultrafilter (L.X × G.X), (∀ᶠ x in U, (L.D.prod G.D).rad x ≤ r) ∧ ∀ F, ¬ IsUnit (φ F) → Tendsto F.1 U (𝓝 0) :=
  exists_ultra (ρ := ρ) (ρ' := ρ') ((IsLocalRing.maximalIdeal Q).comap φ) fun t m t0 a b => m (h t ⟨mem_free₂.2 ⟨t0, by simp [a, b]⟩, t0, a.trans b.symm⟩)

variable (m : Mul L G G') {I : Fin (j + 2) → Emb p K} {v : G'.X}
def up : G'.D.hol →+* (L.D.prod G.D).hol := (m.mor.mono le_top).hom
lemma up_qk_eq_mul (τ) : up m (qk G' k τ) = P₁ (qk L k τ) * P₂ (qk G k τ) :=
  Subtype.ext (funext fun x => (congrArg (· ^ (k τ).toNat) (m.q_map τ x.1 x.2)).trans (mul_pow ..))

variable (χ k I v) in
structure Leg (i : Fin (j + 2)) (x : L.X) where
  y : G.X
  hx : L.IsBase (fun _ => I i) x
  hy : G.IsBase (I ∘ i.succAbove) y
  eq : m.map x y = v
  A : CFr L χ k (fun _ => I i) x
  B : CFr G χ k (I ∘ i.succAbove) y
variable {m}
def Leg.cls {i x} (E : Leg χ k m I v i x) := (L.frac (fun _ => I i) x (onUnits (smooth χ k)) k).tmul (G.frac (I ∘ i.succAbove) E.y (onUnits (smooth χ k)) k)

lemma Leg.shift {i x} (E : Leg χ k m I v i x) (hχ : HasIntegerWeights χ k) (hk : ∀ τ, 1 ≤ k τ) {a : K} (a0 : a ≠ 0) :
    ∃ E' : Leg χ k m I v i (a⁻¹ • x), E'.y = a • E.y ∧ (L.D.prod G.D).pull (L.D.prod G.D) (Prod.map (a • ·) (a⁻¹ • ·)) E.cls = E'.cls := by
  have i0 := inv_ne_zero a0
  have hx := E.hx.smul i0
  have hy := E.hy.smul (inv_ne_zero i0)
  refine ⟨⟨_, hx, hy, by simp [E.eq, a0], (nonempty_cfr_of_hasIntegerWeights hx hχ hk).some, (nonempty_cfr_of_hasIntegerWeights hy hχ hk).some⟩, by simp, ?_⟩
  have z {n} {G : Cover p K (Fin n)} {I v} (h : G.IsBase I v) {a : K} (a0 : a ≠ 0) :
      G.D.pull G.D (a • ·) (G.frac I v (onUnits (smooth χ k)) k) = (algChar k a)⁻¹ • G.frac I (a⁻¹ • v) (onUnits (smooth χ k)) k := by
    refine ((h.fractionHypotheses_smooth hχ fun _ => hk _).act_frac a0).trans ?_
    rw [← CoverLemmas.frac_base (v := v) (inv_ne_zero a0)]; simp only [mul_inv_cancel_left₀ a0]
  rw [cls, (L.isAdic a0).pull_tmul (G.isAdic i0), z E.hx a0, z E.hy i0, cls]
  ext; simp only [M.tmul_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm, ← mul_inv, ← LF.algChar_mul, mul_inv_cancel₀ a0]; simp [algChar]

variable (F : CFr G' χ k I v) {x : Fin (j + 2) → L.X} (E : ∀ i, Leg χ k m I v i (x i)) (hI : Function.Injective I)
include hI

include E in
lemma qk_ne_zero (i) : qk L k (I i) ≠ 0 := fun e =>
  let ⟨l, h⟩ := exists_ne i
  (E l).hx.ne (I i) (fun ⟨_, e⟩ => h (hI e)) (eq_zero_of_pow_eq_zero (congrArg (·.1 (x l)) e))

include E in
lemma cover (φ : (L.D.prod G.D).hol →+* Q) (hN : ∀ t ∈ (annulus L.D G.D ρ ρ').N, IsUnit (φ t)) (h : ∀ i, φ (up m (qk G' k (I i))) = 0) :
    φ (up m F.e) = 0 ∨ ∃ i, φ (P₁ (qk L k (I i))) = 0 ∧ ∀ l ≠ i, φ (P₂ (qk G k (I l))) = 0 := by
  refine (idem_local (φ.comp (up m)) h F.idem).imp_right fun (e1 : φ (up m F.e) = 1) => ?_
  obtain ⟨r, r1, U, b, t⟩ := centre φ hN
  have r0 : 0 ≤ r := b.exists.elim fun _ h => (norm_nonneg _).trans h
  obtain ⟨b1, b2⟩ := eventually_and.1 (b.mono fun _ => ReciprocityFractions.rad_prod_le.1)
  have no (y : L.X × G.X → L.X × G.X) (z : ∀ s, m.map (y s).1 (y s).2 = 0) (c : ∀ᶠ s in U, (L.D.prod G.D).rad (y s) ≤ r) :
      ¬ ∀ i b, Tendsto (fun s => (L.D.prod G.D).T s i b - (L.D.prod G.D).T (y s) i b) U (𝓝 0) := fun d => by
    have e (s) : (up m F.e).1 (y s) = 0 := (congrArg F.e.1 (z s)).trans (by simpa using e_val F 0)
    simpa [e] using (tendsto_sub (x := id) r1 b c (mon_sub d) (up m F.e)).sub (t (up m F.e - 1) (by simp [e1]))
  simp only [up_qk_eq_mul, map_mul] at h
  obtain ⟨i, u⟩ : ∃ i, IsUnit (φ (P₂ (qk G k (I i)))) := by
    by_contra! n
    refine no (fun s => (s.1, 0)) (by simp) (b1.mono fun _ h => ReciprocityFractions.rad_prod_le.2 ⟨h, G.rad_zero.trans_le r0⟩) (Sum.forall.2 ⟨by simp [Disc.prod], ?_⟩)
    exact to_origin (E 0).B ((E 0).hy.ne (I 0) fun ⟨l, e⟩ => Fin.succAbove_ne _ l (hI e)) r1 (U.map Prod.snd) b2 (fun _ => t _ (n _)) (t _ (n _))
  have z := u.mul_left_eq_zero.1 (h i)
  refine ⟨i, z, fun l ne => (IsUnit.mul_right_eq_zero (not_not.1 fun n => ?_)).1 (h l)⟩
  refine no (fun s => (0, s.2)) (by simp) (b2.mono fun _ h => ReciprocityFractions.rad_prod_le.2 ⟨L.rad_zero.trans_le r0, h⟩) (Sum.forall.2 ⟨?_, by simp [Disc.prod]⟩)
  exact to_origin (E l).A ((E l).hx.ne (I i) fun ⟨_, e⟩ => ne (hI e)) r1 (U.map Prod.fst) b1 (fun _ => t _ n) (t (P₁ (qk L k (I i))) (by simp [z]))

lemma piece {i x} (E : Leg χ k m I v i x) (φ : (L.D.prod G.D).hol →+* Q) (hN : ∀ t ∈ (annulus L.D G.D ρ ρ').N, IsUnit (φ t))
    (h1 : φ (P₁ (qk L k (I i))) = 0) (h2 : ∀ l ≠ i, φ (P₂ (qk G k (I l))) = 0) :
    φ (P₁ (E.A.ψ * E.A.γ) * P₂ (E.B.ψ * E.B.γ) - P₁ (E.A.e * E.A.γ * off L k I) * P₂ (E.B.γ * off G k I) * up m (F.ψ * F.γ)) = 0 ∧
    φ ((∏ l, Function.update (fun l => P₁ (qk L k (I l))) i (P₂ (qk G k (I i))) l) * (P₁ (E.A.ψ * E.A.γ) * P₂ (E.B.ψ * E.B.γ)) -
      P₁ E.A.e * up m (F.ψ * F.γ)) = 0 := by
  have h3 (l) : φ (up m (qk G' k (I l))) = 0 := by by_cases e : l = i <;> simp [up_qk_eq_mul, e, h1, h2]
  replace h2 (l) := h2 _ (Fin.succAbove_ne i l)
  obtain ⟨r, r1, U, b, t⟩ := centre φ hN
  have t0 {F} (h : φ F = 0) := t F (by simp [h])
  obtain ⟨⟨a, b⟩, lim⟩ := (E.A.zeros.prod E.B.zeros).near r r1 U b (Sum.forall.2 ⟨fun _ => t0 h1, fun l => t0 (h2 l)⟩)
  have un (F : (L.D.prod G.D).hol) (h : F.1 (a • x, b • E.y) ≠ 0) : IsUnit (φ F) :=
    not_not.1 fun n => h (tendsto_nhds_unique (tendsto_of_T (x := id) F.2 lim) (t F n))
  have e : φ (P₁ E.A.ψ) * φ (P₂ E.B.ψ) = φ (P₁ E.A.e) * φ (up m F.ψ) := by
    simp only [← φ.comp_apply]
    rw [step_local (x := a • x) E.A.step (φ.comp P₁) (fun _ => h1) fun F => un (P₁ F), step_local (x := a • x) E.A.stepE (φ.comp P₁) (fun _ => h1) fun F => un (P₁ F),
      step_local (x := b • E.y) E.B.step (φ.comp P₂) h2 fun F => un (P₂ F),
      step_local (x := m.map (a • x) (b • E.y)) F.step (φ.comp (up m)) h3 fun F => un (up m F)]
    simp only [φ.comp_apply, ← map_mul]
    refine congrArg φ (Subtype.ext (funext fun _ => ?_))
    change E.A.ψ.1 _ * E.B.ψ.1 _ = E.A.e.1 _ * F.ψ.1 _
    rw [LinearMap.map_smul₂, map_smul, E.eq, smul_smul, E.A.val, E.B.val, F.val, e_val]
    by_cases s : ‖a‖ = 1 <;> simp [onUnits, s, smooth, LF.algChar_mul, mul_div_mul_comm, mul_comm (algChar k b / χ b)]
  have i1 := map_eq_zero_of_mem_sp (φ.comp P₁) (fun _ => h1) E.A.inv
  have i2 := map_eq_zero_of_mem_sp (φ.comp P₂) h2 E.B.inv
  have i3 := map_eq_zero_of_mem_sp (φ.comp (up m)) h3 F.inv
  have o1 : P₁ (off L k fun _ : Fin 1 => I i) = (∏ l ∈ .univ \ {i}, P₁ (qk L k (I l))) * P₁ (off L k I) := by
    rw [← map_prod, ← map_mul]; exact congrArg _ ((off_comp L k hI fun _ => i).trans (by rw [Finset.image_const Finset.univ_nonempty]; rfl))
  have o2 : P₂ (off G k (I ∘ i.succAbove)) = P₂ (qk G k (I i)) * P₂ (off G k I) := by simp [off_comp G k hI]
  have o3 : up m (off G' k I) = P₁ (off L k I) * P₂ (off G k I) := by simp only [off, map_prod, up_qk_eq_mul, Finset.prod_mul_distrib]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [map_mul, map_sub, map_one, φ.comp_apply, o1, o2, o3] at i1 i2 i3 ⊢
  have alg {ψ₁ ψ₂ ε ψ γ₁ γ₂ γ u w X Z : Q} (e : ψ₁ * ψ₂ = ε * ψ) (i1 : ψ₁ * (γ₁ * (u * X) - 1) = 0) (i2 : ψ₂ * (γ₂ * (w * Z) - 1) = 0)
      (i3 : ψ * (γ * (X * Z) - 1) = 0) : ψ₁ * γ₁ * (ψ₂ * γ₂) - ε * γ₁ * X * (γ₂ * Z) * (ψ * γ) = 0 ∧ w * u * (ψ₁ * γ₁ * (ψ₂ * γ₂)) - ε * (ψ * γ) = 0 :=
    ⟨by linear_combination γ₁ * γ₂ * (e - ε * i3),
      by linear_combination w * u * γ₁ * γ₂ * (e - ε * i3) + γ * (ψ₂ * γ₂ * w * Z * i1 + ψ₁ * i2 - (γ₁ * u * X * γ₂ * w * Z - 1) * e)⟩
  exact alg e i1 i2 i3

theorem residue {U : Unif p K} (hL : L.IsShift U) (hu : ∀ u : K, ‖u‖ = 1 → ∀ x, L.D.rad (u • x) = L.D.rad x)
    (hρ : rr p (lft ρ') 0 = rr p (lft ρ) 0 ^ p ^ U.f) (lo : ∀ i, rr p (lft ρ') 0 < L.D.rad (x i)) (hi : ∀ i, L.D.rad (x i) < rr p (lft ρ) 0)
    {r : ℝ} (r1 : r < 1) (lt : ∀ i, r < rr p ρ i) (lt' : ∀ i, r < rr p ρ' i) (hy : ∀ i (a : K), ‖a‖ = 1 → G.D.rad (a • (E i).y) ≤ r)
    {h} {s : Fin (j + 2) → (L.D.prod G.D).hol} {A : Matrix (Fin (j + 2)) (Fin (j + 2)) _} (hg : F.ψ * F.γ * (h - 1) ∈ sp fun i => qk G' k (I i))
    (hA : (A *ᵥ fun i => up m (qk G' k (I i))) = up m h • s) (hs : ∀ i, s i ∈ (annulus L.D G.D ρ ρ').S i) :
    (annulus L.D G.D ρ ρ').d (∏ i, s i) (up m (F.ψ * F.γ) * A.det) = ∑ i : Fin (j + 2), (-1 : ℂ_[p]) ^ (i : ℕ) • (E i).cls := by
  have one (i) := one_leg hL hu (E i).A (qk_ne_zero E hI i) hρ (lo i) (hi i)
  simp only [up_qk_eq_mul] at hA
  refine Pol.split (u := fun i => P₁ (qk L k (I i))) (w := fun i => P₂ (qk G k (I i))) hs hA ?_ (fun i => ?_)
    (fun i Q _ _ => piece F hI (E i)) fun Q _ _ φ hN z => ?_
  · rw [← map_one (up m), ← map_sub, ← map_mul]
    exact map_mem_spanRange (up m) hg id fun i => up_qk_eq_mul m _
  · rw [show (-1 : ℂ_[p]) ^ (i : ℕ) = ((Equiv.Perm.sign i.cycleRange.symm : ℤ) : ℂ_[p]) by simp, Int.cast_smul_eq_zsmul]
    apply Pol.Res.perm
    rw [show Function.update (fun i => P₂ (qk G k (I i))) i (P₁ (qk L k (I i))) ∘ i.cycleRange.symm =
      Fin.cons (P₁ (qk L k (I i))) fun l => P₂ (qk G k (I (i.succAbove l))) from funext (Fin.cases (by simp) (by simp))]
    exact res_prod (E i).B (qk_ne_zero E hI i) (one i).1 (one i).2.1 r1 lt lt' fun a h => hy i a (e_one _ h)
  simp only [← up_qk_eq_mul m] at z
  refine (cover F E hI φ hN z).imp (fun e => by simpa [e] using map_eq_zero_of_mem_sp (φ.comp (up m)) z F.cut) (.imp fun i h => ⟨?_, h⟩)
  obtain ⟨t, a, b⟩ := (one i).2.2
  have u := hN (P₁ t) ⟨p₁_mem a.1, p₁_ne a.1, by rw [ord_p₁ a.1, ord_p₁ a.1, a.2]⟩
  simpa [u.mul_right_eq_zero, sub_eq_zero] using map_eq_zero_of_mem_sp (φ.comp P₁) (fun _ => h.1) b
end ArtinSoluble.C.Rec.Sh
