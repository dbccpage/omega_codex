import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Integrands
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
open PuncturedDisc₂ (Fn)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} {Λ : Legs F}
  {J R : Type} [NormedCommRing R] [NormedAlgebra ℂ_[p] R] [LinearOrder J] [Fintype J]
open Asymptotics

theorem uniformiserPowers_add {J : Type} (a b : J → ℤ) : uniformiserPowers Λ (a + b) = uniformiserPowers Λ a * uniformiserPowers Λ b := funext fun _ => zpow_add ..

def IsFlat (N : ℕ) (θ : Kˣ →ₜ* Rˣ) (g : Fn Λ R) (r : Emb p K → R) : Prop := ∀ σ (u : Kˣ), ‖(u : K)‖ = 1 →
  (fun y => g.ev y - θ u⁻¹ * r σ) =O[PuncturedDisc₂.toward Λ (u • Λ.t σ)] fun y => Λ.l σ y ^ N

inductive Cob (s : Finset J) (θ : J → Kˣ →ₜ* Rˣ) : (Node Λ J → R) → Prop
  | single {Φ Θ} (n : J → ℤ) : Adm s Θ → (∀ ω, Φ ω = (∏ j ∈ s, (θ j (uniformiserPowers Λ n j) : R)) * Θ (uniformiserPowers Λ n • ω) - Θ ω) → Cob s θ Φ
  | add {Φ Θ Ξ} : Cob s θ Θ → Cob s θ Ξ → (∀ ω, Φ ω = Θ ω + Ξ ω) → Cob s θ Φ

def HasRes (N : ℕ) (s : Finset J) (θ : J → Kˣ →ₜ* Rˣ) (Φ : Node Λ J → R) (c : (J → Emb p K) → R) : Prop :=
  ∃ (Ξ Θ : Node Λ J → R) (a : (J → Option J) → (J → Emb p K) → R), (∀ ω, Φ ω = Ξ ω + Θ ω) ∧ Cob s θ Θ ∧ Adm s Ξ ∧ a (fun _ => none) = c ∧
    (∀ ω, ∀ j ∈ s, ‖ω.u j‖ ≠ 1 → Ξ ω = 0) ∧ ∀ par σ (γ : J → Kˣ), (∀ j, ‖(γ j : K)‖ = 1) →
      (fun ω => Ξ ω - a par σ * ∏ j ∈ s, (θ j (γ j)⁻¹ : R)) =O[near Λ par σ γ] fun ω => ‖fun j => Λ.l (σ j) (ω.y j)‖ ^ N

section
variable (Λ) (par : J → Option J) (σ : J → Emb p K) (γ : J → Kˣ)
theorem tendsto_pt (j) : Tendsto (Node.pt · j) (near Λ par σ γ) (PuncturedDisc₂.toward Λ (γ j • Λ.t (σ j))) :=
  tendsto_comap_iff.2 (tendsto_inf_right (tendsto_iInf' j (tendsto_inf_right tendsto_comap)))

theorem l_bdd (τ z) : (fun y : PuncturedDisc₂.Pts Λ => Λ.l τ y) =O[PuncturedDisc₂.toward Λ z] fun _ => (1 : ℂ_[p]) := by
  obtain ⟨B, -, h⟩ := Ser.approx_bound (Disc.mem_holIn.1 (Λ.B1.q_mem (cEmb τ))) one_half_lt_one
  refine .of_bound (B + ‖Λ.l τ z‖) ((tendsto_comap.eventually_le_const one_half_pos).mono fun y l => ?_)
  rw [norm_one, mul_one, ← sub_add_cancel y.1 z, Legs.l, Cover.q_add]
  exact norm_add_le_of_le (h _ l) le_rfl

theorem size_bdd : (fun ω => ‖fun j => Λ.l (σ j) (ω.y j)‖) =O[near Λ par σ γ] fun _ => (1 : ℝ) :=
  (isBigO_pi.2 fun j => ((l_bdd Λ (σ j) _).comp_tendsto (tendsto_pt Λ par σ γ j)).trans (isBigO_const_one ℝ (1 : ℂ_[p]) _)).norm_left
end

variable {N : ℕ} {s : Finset J} {θ θ' : J → Kˣ →ₜ* Rˣ} {Φ Φ' E : Node Λ J → R} {c c' : (J → Emb p K) → R} {k : J}
theorem Cob.zero : Cob s θ (0 : Node Λ J → R) := .single 0 .zero (by simp)
theorem Cob.hasRes (h : Cob s θ Φ) : HasRes N s θ Φ 0 := ⟨0, Φ, 0, by simp, h, .zero, rfl, by simp, fun _ _ _ _ => by simpa using isBigO_zero _ _⟩

namespace HasRes
theorem one : HasRes N ∅ θ (fun _ : Node Λ J => 1) 1 := ⟨1, 0, 1, by simp, .zero, .one, rfl, by simp, fun _ _ _ _ => by simpa using isBigO_zero _ _⟩

theorem add (h : HasRes N s θ Φ c) (h' : HasRes N s θ Φ' c') : HasRes N s θ (Φ + Φ') (c + c') := by
  obtain ⟨Ξ, Θ, a, e, b, x, rfl, z, o⟩ := h
  obtain ⟨Ξ', Θ', a', e', b', x', rfl, z', o'⟩ := h'
  exact ⟨_, Θ + Θ', a + a', fun ω => by simp only [Pi.add_apply, e, e']; ring, b.add b' fun _ => rfl, x.add x', rfl,
    fun ω j m n => by simp [z ω j m n, z' ω j m n], fun par σ γ u => ((o par σ γ u).add (o' par σ γ u)).congr_left fun ω => by simp only [Pi.add_apply]; ring⟩

variable (lt : ∀ j ∈ s, j < k)
include lt
theorem mul (h : HasRes N s θ' Φ c) (adm : Adm {k} E) (i : Option J) (ne : i ≠ some k)
    (hθ : ∀ γ : J → Kˣ, ∏ j ∈ s, (θ' j (γ j) : R) = θ k (i.elim 1 γ) * ∏ j ∈ s, (θ j (γ j) : R))
    (inv : ∀ (γ : J → Kˣ) ω, i.elim 1 γ = γ k → ω.par k = i → E (γ • ω) = E ω) (supp : ∀ ω, ‖ω.u k‖ ≠ 1 ∨ ω.par k ≠ i → E ω = 0) (r : Emb p K → R)
    (flat : ∀ par σ (γ : J → Kˣ), (∀ j, ‖(γ j : K)‖ = 1) → par k = i →
      (fun ω => E ω - θ k (γ k / i.elim 1 γ)⁻¹ * r (σ k)) =O[near Λ par σ γ] fun ω => ‖fun j => Λ.l (σ j) (ω.y j)‖ ^ N) :
    HasRes N (insert k s) θ (fun ω => E ω * Φ ω) fun σ => if none = i then r (σ k) * c σ else 0 := by
  obtain ⟨Ξ, Θ, a, e, b, x, rfl, z, o⟩ := h
  have nk : k ∉ s := fun m => (lt k m).false
  refine ⟨_, fun ω => E ω * Θ ω, fun par σ => if par k = i then r (σ k) * a par σ else 0, fun ω => by simp only [e, mul_add], ?_, adm.mul x, rfl,
    fun ω j m n => ?_, fun par σ γ u => ?_⟩
  · clear e
    induction b with
    | add _ _ e a b => exact a.add b fun ω => by rw [e, mul_add]
    | @single _ Θ n t e =>
      obtain ⟨n', n1, n2⟩ : ∃ n' : J → ℤ, uniformiserPowers Λ n' k = i.elim 1 (uniformiserPowers Λ n) ∧ ∀ j ≠ k, uniformiserPowers Λ n' j = uniformiserPowers Λ n j :=
        ⟨Function.update n k (i.elim 0 n), by cases i <;> simp [uniformiserPowers], by simp +contextual [uniformiserPowers]⟩
      refine .single n' (adm.mul t) fun ω => ?_
      have e1 : E (uniformiserPowers Λ n' • ω) = E ω := by
        by_cases q : ω.par k = i
        · refine inv _ _ (.trans ?_ n1.symm) q
          cases i
          exacts [rfl, n2 _ fun h => ne (h ▸ rfl)]
        · rw [supp ω (.inr q), supp (uniformiserPowers Λ n' • ω) (.inr q)]
      have e2 : uniformiserPowers Λ n' = Pi.mulSingle k (uniformiserPowers Λ n' k / uniformiserPowers Λ n k) * uniformiserPowers Λ n := funext fun j => by by_cases q : j = k <;> simp [q, n2]
      rw [e, e1, hθ, Finset.prod_insert nk, n1, Finset.prod_congr rfl fun j m => congrArg (fun u => (θ j u : R)) (n2 j (lt j m).ne), e2, mul_smul, t.free k lt]
      ring
  · rcases Finset.mem_insert.1 m with rfl | m
    exacts [by simp [supp ω (.inl n)], by simp [z ω j m n]]
  · by_cases q : par k = i
    · have A := flat par σ γ u q
      have B := o par σ γ u
      have C := A.mul (B.trans ((size_bdd Λ par σ γ).pow N))
      simp only [one_pow, mul_one] at C
      refine ((C.add (A.const_mul_left (a par σ * ∏ j ∈ s, (θ' j (γ j)⁻¹ : R)))).add (B.const_mul_left (θ k (γ k / i.elim 1 γ)⁻¹ * r (σ k)))).congr_left fun ω => ?_
      have : (θ k (γ k)⁻¹ : R) = θ k (γ k / i.elim 1 γ)⁻¹ * θ k (i.elim 1 fun j => (γ j)⁻¹) := by
        rw [← Units.val_mul, ← map_mul]; cases i
        exacts [by simp, by rw [Option.elim, Option.elim, ← mul_inv, div_mul_cancel]]
      simp only [if_pos q, Finset.prod_insert nk, hθ, this]; ring
    · refine EventuallyEq.trans_isBigO (mem_inf_of_left fun ω (m : ω.par = par) => ?_) (isBigO_zero (E' := R) _ _)
      simp [q, supp ω (.inr (m ▸ q))]

theorem root (h : HasRes N s θ Φ c) {g : Fn Λ R} {r} (f : IsFlat N (θ k) g r) :
    HasRes N (insert k s) θ (fun ω => PuncturedDisc₂.Fn.ev (ω.pt k) ((ω.tip k).rec 0 g 0 0) * Φ ω) fun σ => r (σ k) * c σ := by
  refine h.mul (θ := θ) lt (.tip k (Kind.rec 0 g 0 0) (fun _ => continuous_const) rfl) none (by simp) (by simp) (fun γ ω e q => ?_) (fun ω n => ?_) r fun par σ γ u q => ?_
  · rw [ω.tip_smul_eq k (q ▸ e), Node.smul_pt, ← e, Option.elim, one_smul]
  · rcases ω.tip_trichotomy k with t | t | t | ⟨i, u, t⟩ <;> first | (rw [t.1]; exact map_zero _) | tauto
  · refine EventuallyEq.trans_isBigO ?_ (((f (σ k) (γ k) (u k)).comp_tendsto (tendsto_pt Λ par σ γ k)).trans
      (IsBigO.pow (.of_norm_le fun ω : Node Λ J => norm_le_pi_norm (fun j => Λ.l (σ j) (ω.y j)) k) N))
    have t : Tendsto (Node.u · k) (near Λ par σ γ) _ := tendsto_inf_right (tendsto_iInf' k (tendsto_inf_left tendsto_comap))
    filter_upwards [t.eventually ((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).eventually_mem (by
      rw [q, Option.elim, div_one]; exact mem_sphere_zero_iff_norm.2 (u k))), mem_inf_of_left (mem_principal_self _)] with ω a (b : ω.par = par)
    rw [Node.tip, b, q, kind_none (mem_sphere_zero_iff_norm.1 a), Option.elim, div_one]; rfl

theorem line {i : J} (m : i ∈ s) (h : HasRes N s (θ * Pi.mulSingle i (θ k)) Φ c) (lc : IsLocallyConstant (θ k)) :
    HasRes N (insert k s) θ (fun ω => PuncturedDisc₂.Fn.ev (ω.pt k)
      ((ω.tip k).rec 0 0 (fun j u => algebraMap R (Fn Λ R) (if j = i then θ k u⁻¹ else 0)) 0) * Φ ω) 0 := by
  refine h.mul lt (.tip k (Kind.rec 0 0 (fun j u => algebraMap R (Fn Λ R) (if j = i then θ k u⁻¹ else 0)) 0)
    (fun j => ((lc.comp_continuous continuous_inv).comp fun x : Rˣ => algebraMap R (Fn Λ R) (if j = i then x else 0)).continuous) rfl) (some i)
    (by simpa using (lt i m).ne) (fun γ => ?_) (fun γ ω e q => ?_) (fun ω n => ?_) 1 fun par σ γ u q => ?_
  · change ∏ j ∈ s, (θ j (γ j) : R) * (Pi.mulSingle i (θ k) : J → Kˣ →ₜ* Rˣ) j (γ j) = _
    rw [Finset.prod_mul_distrib, mul_comm, Finset.prod_eq_single_of_mem i m] <;> simp +contextual
  · rw [ω.tip_smul_eq k (q ▸ e)]; cases ω.tip k <;> simp only [map_zero, AlgHom.commutes]
  · rcases ω.tip_trichotomy k with t | t | t | ⟨j, u, t⟩ <;> rw [t.1] <;> try exact map_zero _
    have : j ≠ i := by rintro rfl; tauto
    simp [this]
  · refine EventuallyEq.trans_isBigO ?_ (isBigO_zero (E' := R) _ _)
    have t : Tendsto (Node.u · k) (near Λ par σ γ) _ := tendsto_inf_right (tendsto_iInf' k (tendsto_inf_left tendsto_comap))
    rw [q, Option.elim] at t
    have l := lc.eventually_eq (γ k / γ i)
    rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at l
    filter_upwards [t.eventually ((IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).eventually_mem (by
      rw [mem_sphere_zero_iff_norm, Units.val_div_eq_div_val, norm_div, u, u, div_one])), mem_inf_of_left (mem_principal_self _), t.eventually l]
      with ω a (b : ω.par = par) l
    rw [mem_sphere_zero_iff_norm] at a
    obtain ⟨v, e⟩ := exists_unit a
    rw [Node.tip, b, q, ← e, kind_some i (e ▸ a)]
    simp only [AlgHom.commutes, if_true, map_inv, l v e]; simp

theorem step (low : ∀ i < k, i ∈ s) (adm : Adm s Φ) (h : HasRes N s θ Φ c) {Ξ : J → Node Λ J → R}
    (h' : ∀ i ∈ s, ∃ c, HasRes N s (θ * Pi.mulSingle i (θ k)) (Ξ i) c) (lc : IsLocallyConstant (θ k)) {g : Fn Λ R} {r} (f : IsFlat N (θ k) g r) (G : Fn Λ R)
    (e : ∀ ω, Φ' ω + G.ev (ω.pt k) * Φ ω = (ω.tip k).rec (θ k (.mk0 _ Λ.U.ne)⁻¹ * G.ev ((Units.mk0 _ Λ.U.ne)⁻¹ • ω.pt k) * Φ ω)
      (g.ev (ω.pt k) * Φ ω) (fun i u => θ k u⁻¹ * Ξ i ω) (G.ev (ω.pt k) * Φ ω)) :
    HasRes N (insert k s) θ Φ' fun σ => r (σ k) * c σ := by
  have A := Finset.sum_induction _ (HasRes (Λ := Λ) N (insert k s) θ · 0) (fun _ _ a b => by simpa using a.add b) Cob.zero.hasRes
    fun i m => (h' i m).choose_spec.line lt m lc
  have B := (Cob.single (θ := θ) (Pi.single k (-1)) ((Adm.tip k (Kind.rec G G (fun _ _ => G) 0) (fun _ => continuous_const) rfl).mul adm) fun _ => rfl).hasRes (N := N)
  have C := ((h.root lt f).add A).add B
  rw [add_zero, add_zero] at C
  convert C using 1
  funext ω
  have q : uniformiserPowers Λ (Pi.single k (-1)) = Pi.mulSingle k (Units.mk0 _ Λ.U.ne)⁻¹ := funext fun j => by by_cases q : j = k <;> simp [q, uniformiserPowers]
  have n : ‖(uniformiserPowers Λ (Pi.single k (-1)) • ω).u k‖ ≤ 1 ↔ ‖ω.u k‖ < 1 := by
    have : (ω.par k).elim 1 (uniformiserPowers Λ (Pi.single k (-1))) = 1 := by
      cases h : ω.par k
      exacts [rfl, by simp [q, (ω.lt _ _ h).ne]]
    rw [smul_u, this, q, div_one, Pi.mulSingle_eq_same, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 Λ.U.ne)]
    exact ⟨(·.trans_lt Λ.U.lt), Λ.U.max _⟩
  have cut (ω : Node Λ J) : (ω.tip k).rec G G (fun _ _ => G) 0 = if ‖ω.u k‖ ≤ 1 then G else 0 := by
    rcases ω.tip_trichotomy k with t | t | t | ⟨j, u, t⟩ <;> rw [t.1]
    exacts [(if_pos t.2.le).symm, (if_neg t.2.not_ge).symm, (if_pos t.2.1.le).symm, (if_pos t.2.1.le).symm]
  simp only [Pi.add_apply, Finset.sum_apply, cut (_ • ω), n]
  rw [eq_sub_of_add_eq (e ω), q, adm.free k lt, Finset.prod_eq_single_of_mem k (by simp) (by simp +contextual), Node.smul_pt, Pi.mulSingle_eq_same]
  rcases ω.tip_trichotomy k with t | t | t | ⟨j, u, t⟩ <;> rw [t.1]
  · rw [if_pos t.2]; simp [mul_assoc]
  · rw [if_neg t.2.not_gt]; simp
  · rw [if_neg t.2.1.not_lt]; simp [sub_eq_add_neg]
  · rw [if_neg t.2.1.not_lt]; simp [sub_eq_add_neg, low j (ω.lt _ _ t.2.2.1)]
end HasRes
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
