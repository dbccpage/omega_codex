import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.RadialIntegrands
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.TriangularCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.PuncturedDisc.FunctionAlgebra
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
open PuncturedDisc₂ (Fn)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} {Λ : Legs F}
  {J R S O ι κ : Type} [LinearOrder J] [Fintype J] [Fintype ι] [Fintype κ] [CommRing O]
open Matrix
open scoped Kronecker

def tot (s : Finset J) (P : J → Matrix ι ι O) (ψ : κ → J → ι → O) (m : J → ι) : O := ∑ a, ∏ j ∈ s, (P j *ᵥ ψ a j) (m j)

def sel (t : Option (J × ι)) (j : J) : Unit ⊕ ι := t.elim (.inl ()) fun q => if j = q.1 then .inr q.2 else .inl ()

def next {α : Type} (k : J) (ψ : κ → J → ι × (Unit ⊕ ι) → α) (A : Option (J × ι) → ι → α) (a : Option (J × ι) × κ) (j : J) (c : ι) : α :=
  if j = k then A a.1 c else ψ a.2 j (c, sel a.1 j)

theorem tot_next {s : Finset J} {k} (n : k ∉ s) (P : J → Matrix ι ι O) (G : J → ι → O) (ψ : κ → J → ι × (Unit ⊕ ι) → O) (m : J → ι) :
    ∃ X : Option (J × ι) → O, (∀ A, tot (insert k s) P (next k ψ A) m = ∑ t, (P k *ᵥ A t) (m k) * X t) ∧
      tot s (fun j => P j ⊗ₖ ext (G j) (P j)) ψ (fun j => (m j, sel none j)) = X none ∧
      ∀ i ∈ s, ∀ c, tot s (fun j => P j ⊗ₖ ext (G j) (P j)) ψ (fun j => (m j, sel (some (i, c)) j)) = G i c * X none + ∑ d, P i c d * X (some (i, d)) := by
  obtain ⟨Y, hY⟩ : ∃ Y : κ → J → Unit ⊕ ι → O, ∀ a j t, (P j *ᵥ fun c => ψ a j (c, t)) (m j) = Y a j t := ⟨_, fun _ _ _ => rfl⟩
  have kr (a j t) : ((P j ⊗ₖ ext (G j) (P j)) *ᵥ ψ a j) (m j, t) = ∑ d, ext (G j) (P j) t d * Y a j d := by
    simp only [← hY, mulVec, dotProduct, Fintype.sum_prod_type_right, kronecker_apply, Finset.mul_sum, mul_assoc, mul_left_comm]
  have sp {i} (h : i ∈ s) (f : J → Unit ⊕ ι → O) (c) : ∏ j ∈ s, f j (sel (some (i, c)) j) = f i (.inr c) * ∏ j ∈ s.erase i, f j (.inl ()) := by
    rw [← s.mul_prod_erase _ h]; exact congrArg₂ _ (by simp [sel]) (Finset.prod_congr rfl (by simp +contextual [sel]))
  refine ⟨fun t => ∑ a, ∏ j ∈ s, Y a j (sel t j), fun A => ?_, by simp only [tot, kr]; simp [sel, IteratedIntegrals.ext], fun i h c => ?_⟩
  · unfold next
    simp only [tot, Fintype.sum_prod_type, Finset.prod_insert n, Finset.mul_sum, if_true]
    congr! 4 with t _ a _ j h
    simp only [if_neg (ne_of_mem_of_not_mem h n), hY]
  · simp only [tot, kr, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sp h fun j t => ∑ d, ext (G j) (P j) t d * Y a j d]
    simp only [sp h (Y a)]
    rw [← s.mul_prod_erase _ h]
    simp [sel, IteratedIntegrals.ext, add_mul, Finset.sum_mul, mul_assoc]

def last (π : Kˣ) (ρ : Kˣ → Matrix ι ι O) (b : Kˣ → ι → O) (h : ι → O) (t : Option (J × ι)) (c : ι) : Kind K J → O :=
  t.elim (Kind.rec (b π⁻¹ c) (h c) (fun _ u => b u⁻¹ c) 0) fun q => Kind.rec 0 0 (fun i u => if q.1 = i then ρ u⁻¹ c q.2 else 0) 0

variable [NormedCommRing R] [NormedAlgebra ℂ_[p] R] [NormedCommRing S] [NormedAlgebra ℂ_[p] S]

theorem adm_next (k : J) (π) {ρ : Kˣ → Matrix ι ι (Fn Λ R)} {b} (cρ : Continuous ρ) (cb : Continuous b) (h) {ψ : Node Λ J → κ → J → ι × (Unit ⊕ ι) → R}
    (adm : ∀ a j c, Adm {j} (ψ · a j c)) (a j c) : Adm {j} fun ω => next k (ψ ω) (fun t c => (last π ρ b h t c (ω.tip k)).ev (ω.pt k)) a j c := by
  by_cases e : j = k <;> simp only [next, e, if_true, if_false]
  · refine .tip k (last π ρ b h a.1 c) (fun i => ?_) (by cases a.1 <;> rfl)
    cases a.1
    exacts [(continuous_apply c).comp (cb.comp continuous_inv), Continuous.if_const _ ((cρ.comp continuous_inv).matrix_elem _ _) continuous_const]
  · exact adm _ _ _

def chr (δ : J → Kˣ →ₜ* Rˣ) (e : Multiset J) : Kˣ →ₜ* Rˣ := (e.map δ).prod
section
variable (δ : J → Kˣ →ₜ* Rˣ) (e e' : Multiset J)
@[simp] theorem chr_zero : chr δ 0 = 1 := rfl
@[simp] theorem chr_cons (j) : chr δ (j ::ₘ e) = δ j * chr δ e := by simp [chr]
@[simp] theorem chr_add : chr δ (e + e') = chr δ e * chr δ e' := by simp [chr]
end

variable (Λ) in
def cv (δ : Kˣ →ₜ* Rˣ) (u : Kˣ) : Fn Λ R := algebraMap R _ (δ u)
@[simp] theorem characterValue_one (u) : cv Λ (1 : Kˣ →ₜ* Rˣ) u = 1 := rfl
@[simp] theorem characterValue_mul₄ (δ η : Kˣ →ₜ* Rˣ) (u) : cv Λ (δ * η) u = cv Λ δ u * cv Λ η u := rfl
@[simp] theorem eval_cv (δ : Kˣ →ₜ* Rˣ) (u y) : (cv Λ δ u).ev y = δ u := rfl

variable [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
theorem cv_mul_cocycle (δ : Kˣ →ₜ* Rˣ) (u v) : cv Λ δ (u * v) = cv Λ δ u * u • cv Λ δ v := by ext; simp

theorem adm_tot (s) (P : Matrix ι ι (Fn Λ R)) {ψ : Node Λ J → κ → J → ι → R} (adm : ∀ a j c, Adm {j} (ψ · a j c)) (m) :
    Adm s fun ω => tot s (fun j => P.map (PuncturedDisc₂.Fn.ev (ω.pt j))) (ψ ω) m := by
  have := Adm.sum .univ fun a => Adm.prod s fun j => Adm.sum .univ fun c => (adm a j c).ev_mul (P (m j) c)
  exact this

attribute [-simp] Multiset.add_cons
variable [DecidableEq ι]
theorem HasRes.next {N} {s : Finset J} {k} (lt : ∀ j ∈ s, j < k) (low : ∀ i < k, i ∈ s) {θ : J → Kˣ →ₜ* Rˣ} {P : Matrix ι ι (Fn Λ R)} {ρ : Kˣ → Matrix ι ι (Fn Λ R)}
    {b : Kˣ → ι → Fn Λ R} {h G : ι → Fn Λ R} {g r} {m : J → ι} (hP : ∀ u c, (P * ρ u) (m k) c = cv Λ (θ k) u * u • P (m k) c)
    (hb : ∀ u, (P *ᵥ b u) (m k) = cv Λ (θ k) u * u • G (m k) - G (m k)) (hh : (P *ᵥ h) (m k) = g - G (m k)) (lc : IsLocallyConstant (θ k)) (f : IsFlat N (θ k) g r)
    {ψ : Node Λ J → κ → J → ι × (Unit ⊕ ι) → R} (adm : ∀ a j c, Adm {j} (ψ · a j c)) {c}
    (h0 : HasRes N s θ (fun ω => tot s (fun j => (P ⊗ₖ ext G P).map (PuncturedDisc₂.Fn.ev (ω.pt j))) (ψ ω) fun j => (m j, sel none j)) c)
    (h1 : ∀ i ∈ s, ∃ c, HasRes N s (θ * Pi.mulSingle i (θ k))
      (fun ω => tot s (fun j => (P ⊗ₖ ext G P).map (PuncturedDisc₂.Fn.ev (ω.pt j))) (ψ ω) fun j => (m j, sel (some (i, m k)) j)) c) :
    HasRes N (insert k s) θ (fun ω => tot (insert k s) (fun j => P.map (PuncturedDisc₂.Fn.ev (ω.pt j)))
      (IteratedIntegrals.next k (ψ ω) fun t c => (last (.mk0 _ Λ.U.ne) ρ b h t c (ω.tip k)).ev (ω.pt k)) m) fun σ => r (σ k) * c σ := by
  refine h0.step lt low (adm_tot s (P ⊗ₖ ext G P) adm _) h1 lc f (G (m k)) fun ω => ?_
  obtain ⟨X, e, e0, e1⟩ := tot_next (fun m => (lt k m).false) (fun j => P.map (PuncturedDisc₂.Fn.ev (ω.pt j))) (fun j c => (G c).ev (ω.pt j)) (ψ ω) m
  have kr (y) : (P ⊗ₖ ext G P).map (PuncturedDisc₂.Fn.ev y) = P.map (PuncturedDisc₂.Fn.ev y) ⊗ₖ ext (fun c => (G c).ev y) (P.map (PuncturedDisc₂.Fn.ev y)) := by
    ext ⟨a, _ | _⟩ ⟨c, _ | _⟩ <;> simp [IteratedIntegrals.ext]
  have mv (y) (x : ι → Fn Λ R) (a) : (P.map (PuncturedDisc₂.Fn.ev y) *ᵥ fun c => (x c).ev y) a = ((P *ᵥ x) a).ev y := by simp [mulVec, dotProduct]
  have z : (P *ᵥ fun _ => 0) = 0 := mulVec_zero P
  simp only [kr, e, e0, mv, Fintype.sum_option, Fintype.sum_prod_type, last, Option.elim]
  rcases ω.tip_trichotomy k with t | t | t | ⟨i, u, t⟩ <;> rw [t.1] <;>
    simp only [z, hb, hh, Pi.zero_apply, _root_.map_zero, zero_mul, Finset.sum_const_zero, _root_.map_sub, _root_.map_mul, eval_cv, PuncturedDisc₂.Fn.ev_act]
  · ring
  · ring
  · ring
  · have col (c) : (P *ᵥ fun d => ρ u⁻¹ d c) (m k) = _ := hP u⁻¹ c
    rw [e1 i (low i (ω.lt _ _ t.2.2.1)), Fintype.sum_eq_single i fun j n => by simp [n, z]]
    simp only [if_true, col, _root_.map_mul, eval_cv, PuncturedDisc₂.Fn.ev_act, t.2.2.2, mul_assoc, ← Finset.mul_sum, map_apply]; ring

variable (Λ S) in
structure GoodSpecialisation (δ : J → Kˣ →ₜ* Rˣ) (D : ℕ) where
  f : R →A[ℂ_[p]] S
  θ : J → Kˣ →ₜ* Sˣ
  x : Kˣ →ₜ* Sˣ
  L : Fn Λ S
  N : ℕ
  Q : J → (Kˣ → Fn Λ S) → (Emb p K → S) → Prop
  reg : IsLeftRegular L
  lc : ∀ e, IsLocallyConstant (chr θ e)
  eq : ∀ j u, f (δ j u) = θ j u * x u
  act : ∀ u, u • L = cv Λ x u * L
  splits : ∀ j (e : Multiset J), e.card < D → Splits (L ^ (e.card + 1)) (cv Λ (θ j * chr θ e)) fun w g => ∃ r, IsFlat N (θ j * chr θ e) g r ∧ (e = 0 → Q j w r)

variable {δ : J → Kˣ →ₜ* Rˣ} {D : ℕ} {e : ι → Multiset J} {ρ : Kˣ → Matrix ι ι (Fn Λ R)} {X : GoodSpecialisation Λ S δ D} {P : Matrix ι ι (Fn Λ S)}

def grow (k : J) (e : ι → Multiset J) (a : ι × (Unit ⊕ ι)) : Multiset J := e a.1 + a.2.elim (fun _ => 0) (k ::ₘ e ·)

variable (δ e ρ) in
structure IsUni : Prop where
  cont : Continuous ρ
  mul : ∀ u v, ρ (u * v) = ρ u * u • ρ v
  tri : ∀ u, Tri (fun a => (e a).card) (fun a => cv Λ (chr δ (e a)) u) (ρ u)

def tw (η : Kˣ →ₜ* Rˣ) (ρ : Kˣ → Matrix ι ι (Fn Λ R)) (u : Kˣ) : Matrix ι ι (Fn Λ R) := cv Λ η u • ρ u

theorem IsUni.tw_cont (h : IsUni δ e ρ) (η) : Continuous (tw η ρ) :=
  ((continuous_algebraMap R (Fn Λ R)).comp (Units.continuous_val.comp η.continuous)).smul h.cont
theorem IsUni.tw_mul (h : IsUni δ e ρ) (η u v) : tw η ρ (u * v) = tw η ρ u * u • tw η ρ v := Matrix.ext fun a c => by
  simp only [tw, h.mul, cv_mul_cocycle, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, smul_mul']
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem IsUni.grow (h : IsUni δ e ρ) (k) {b : Kˣ → ι → Fn Λ R} (cb : Continuous b) (hb : ∀ u v, b (u * v) = b u + tw (δ k) ρ u *ᵥ (u • b v)) :
    IsUni δ (grow k e) fun u => ρ u ⊗ₖ ext (b u) (tw (δ k) ρ u) := by
  refine ⟨continuous_matrix fun a c => (h.cont.matrix_elem _ _).mul ?_, fun u v => ?_, fun u => ?_⟩
  · exact (continuous_const.matrix_fromBlocks continuous_const (continuous_matrix fun a _ => (continuous_apply a).comp cb) (h.tw_cont _)).matrix_elem _ _
  · rw [smul_kron, smul_ext, ← mul_kronecker_mul, ext_mul, h.mul, hb, h.tw_mul]
  · refine (congrArg₂ (Tri · · _) ?_ ?_).mp ((h.tri u).kron (((h.tri u).smul (cv Λ (δ k) u)).extend (b u))) <;> funext ⟨a, t⟩ <;> cases t <;> simp [IteratedIntegrals.grow]

variable (e ρ X P) in
structure IsPer : Prop where
  tri : Tri (fun a => (e a).card) (fun a => X.L ^ ((e a).card + 1)) P
  det : ∃ n : ℕ, P.det = X.L ^ n
  eq : ∀ u, cv Λ X.x u • (P * (ρ u).map (PuncturedDisc₂.Fn.map X.f)) = diagonal (fun a => cv Λ (chr X.θ (e a)) u) * u • P

theorem IsPer.tw_eq (h : IsPer e ρ X P) (k u) : P * (tw (δ k) ρ u).map (PuncturedDisc₂.Fn.map X.f) = diagonal (fun a => cv Λ (X.θ k * chr X.θ (e a)) u) * u • P := by
  have : (tw (δ k) ρ u).map (PuncturedDisc₂.Fn.map X.f) = cv Λ (X.θ k) u • cv Λ X.x u • (ρ u).map (PuncturedDisc₂.Fn.map X.f) := by ext; simp [tw, X.eq, mul_assoc]
  rw [this, Matrix.mul_smul, Matrix.mul_smul, h.eq, ← Matrix.smul_mul, ← diagonal_smul]; rfl

theorem IsPer.grow (h : IsPer e ρ X P) (k) {b : Kˣ → ι → Fn Λ R} {G : ι → Fn Λ S}
    (hb : ∀ u a, (P *ᵥ fun c => (b u c).map X.f) a = cv Λ (X.θ k * chr X.θ (e a)) u * u • G a - G a) :
    IsPer (grow k e) (fun u => ρ u ⊗ₖ ext (b u) (tw (δ k) ρ u)) X (P ⊗ₖ ext G P) := by
  refine ⟨?_, ?_, fun u => ?_⟩
  · refine (congrArg₂ (Tri · · _) ?_ ?_).mp (h.tri.kron (h.tri.extend G)) <;> funext ⟨a, t⟩ <;> cases t <;> simp [IteratedIntegrals.grow]; ring
  · obtain ⟨n, d⟩ := h.det
    exact ⟨_, by rw [det_kronecker, IteratedIntegrals.ext, det_fromBlocks_zero₁₂, det_one, one_mul, ← pow_add, d, ← pow_mul]⟩
  · have e1 (M) : (ρ u ⊗ₖ ext (b u) M).map (PuncturedDisc₂.Fn.map X.f) = (ρ u).map (PuncturedDisc₂.Fn.map X.f) ⊗ₖ ext (fun c => (b u c).map X.f) (M.map (PuncturedDisc₂.Fn.map X.f)) := by
      ext ⟨a, _ | _⟩ ⟨c, _ | _⟩ : 1 <;> simp [IteratedIntegrals.ext]
    have e2 : diagonal (fun a => cv Λ (chr X.θ (IteratedIntegrals.grow k e a)) u) =
        diagonal (fun a => cv Λ (chr X.θ (e a)) u) ⊗ₖ ext 0 (diagonal fun a => cv Λ (X.θ k * chr X.θ (e a)) u) := by
      change _ = _ ⊗ₖ fromBlocks (diagonal 1) 0 0 _
      rw [fromBlocks_diagonal, diagonal_kronecker_diagonal]
      congr 1; funext ⟨a, t⟩; cases t <;> simp [IteratedIntegrals.grow]
    rw [e1, e2, smul_kron u, smul_ext, ← mul_kronecker_mul, ← mul_kronecker_mul, ← smul_kronecker, h.eq, ext_mul, ext_mul, h.tw_eq]
    congr 2; funext a; simp [hb, mulVec_diagonal]

variable (S) {g : R} (kill : ∀ j (e : Multiset J), e.card < D → Kills (algebraMap R (Fn Λ R) g) (cv Λ (δ j * chr δ e))) (w : ∀ j, PuncturedDisc₂.Fn.Z1 Λ (δ j))
include kill

theorem tower (s : Finset J) : (∀ j ∈ s, ∀ i < j, i ∈ s) → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → Multiset J) (o : ι) (ρ : Kˣ → Matrix ι ι (Fn Λ R)),
    (∀ a, e a = 0 ↔ a = o) → (∀ a, ((e a).card + 1) * 2 ^ s.card ≤ D) → IsUni δ e ρ →
    ∃ (κ : Type) (_ : Fintype κ) (φ : Node Λ J → κ → J → ι → R) (n : J → ℕ), (∀ a j c, Adm {j} (φ · a j c)) ∧ ∀ (X : GoodSpecialisation Λ S δ D) P, IsPer e ρ X P →
    ∃ (ψ : Node Λ J → κ → J → ι → S) (r : J → Emb p K → S), (∀ a j c, Adm {j} (ψ · a j c)) ∧ (∀ ω a j c, ω.tip j ≠ .root → ψ ω a j c = X.f (φ ω a j c)) ∧
      (∀ j ∈ s, X.Q j (fun u => (g ^ n j • (w j).1 u).map X.f) (r j)) ∧ ∀ m : J → ι, ∃ c, ((∀ j, m j = o) → ∀ σ, c σ = ∏ j ∈ s, r j (σ j)) ∧
        HasRes X.N s (fun j => X.θ j * chr X.θ (e (m j))) (fun ω => tot s (fun j => P.map (PuncturedDisc₂.Fn.ev (ω.pt j))) (ψ ω) m) c := by
  induction s using Finset.induction_on_max with
  | empty =>
    intros
    exact ⟨Unit, inferInstance, 0, 0, fun _ _ _ => .zero, fun X P _ => ⟨0, 0, fun _ _ _ => .zero, by simp, by simp, fun m => ⟨1, by simp, by simpa [tot] using HasRes.one⟩⟩⟩
  | insert k s lt ih =>
    intro low ι _ _ e o ρ ho bd uni
    have nk : k ∉ s := fun m => (lt k m).false
    replace low : ∀ i < k, i ∈ s := fun i l => (Finset.mem_insert.1 (low k (by simp) i l)).resolve_left l.ne
    have sm (a) : (e a).card < D := (Nat.le_mul_of_pos_right _ (by positivity)).trans (bd a)
    obtain ⟨n₀, b, cb, top, hb⟩ := exists_lift (uni.tw_cont (δ k)) (uni.tw_mul _) (δ := fun a => cv Λ (δ k * chr δ (e a))) (fun u => (uni.tri u).smul _)
      (fun u => by ext; simp) (fun a => kill k _ (sm a)) (o := o) (by simpa using ho) (w k).2.1 fun u v => by rw [(w k).2.2, (ho o).2 rfl]; ext; simp
    obtain ⟨κ, _, φ, n, adm, H⟩ := ih (fun j m i l => low i (l.trans (lt j m))) _ (grow k e) (o, .inl ()) _ (by rintro ⟨a, _ | _⟩ <;> simp [grow, ho])
      (by
        simp only [Finset.card_insert_of_notMem nk, pow_succ] at bd
        rintro ⟨a, c | c⟩ <;> simp [grow]
        exacts [by have := bd a; grind, by linarith [bd a, bd c]]) (uni.grow k cb hb)
    refine ⟨_, inferInstance, _, Function.update n k n₀, adm_next k (.mk0 _ Λ.U.ne) (uni.tw_cont (δ k)) cb 0 adm, fun X P per => ?_⟩
    have cρ := (uni.tw_cont (δ k)).matrix_map (PuncturedDisc₂.Fn.continuous_map (Λ := Λ) X.f)
    have cb' : Continuous fun u c => (b u c).map X.f := by fun_prop
    obtain ⟨h, G, q, eq⟩ := exists_period cρ X.reg per.tri per.det.choose_spec (fun a => cv_mul_cocycle (X.θ k * chr X.θ (e a))) (per.tw_eq k)
      (fun a => X.splits k _ (sm a)) cb' fun u v => funext fun a => by simp [hb, mulVec, dotProduct]
    choose w' q w0 using q
    choose r₀ flat q using q
    obtain ⟨ψ, r, adm, same, hr, res⟩ := H X _ (per.grow k eq)
    refine ⟨_, Function.update r k (r₀ o), adm_next k (.mk0 _ Λ.U.ne) cρ cb' (-h) adm, fun ω a j c t => ?_, fun j m => ?_, fun m => ?_⟩
    · unfold next
      split_ifs with x
      · subst x
        refine congrArg (PuncturedDisc₂.Fn.ev _) (?_ : _ = PuncturedDisc₂.Fn.map X.f _)
        generalize ω.tip j = x at t
        cases a.1 <;> cases x <;> simp [last, apply_ite (PuncturedDisc₂.Fn.map X.f)] at t ⊢
      · exact same _ _ _ _ t
    · rcases Finset.mem_insert.1 m with rfl | m
      · have := q o ((ho o).2 rfl)
        rw [w0 o (by simp [ho])] at this
        simpa only [Function.update_self, top, Algebra.smul_def, _root_.map_pow] using this
      · simpa only [Function.update_of_ne (lt j m).ne] using hr j m
    · obtain ⟨c, hc, r0⟩ := res fun j => (m j, sel none j)
      have key := HasRes.next (θ := fun j => X.θ j * chr X.θ (e (m j))) (P := P) (ρ := fun u => (tw (δ k) ρ u).map (PuncturedDisc₂.Fn.map X.f)) (b := fun u c => (b u c).map X.f)
        (h := -h) (G := P *ᵥ h + G) (m := m) (c := c) lt low (fun u c => by rw [per.tw_eq, diagonal_mul]; rfl) (fun u => eq u (m k))
        (by simp [mulVec_neg]) (by rw [← chr_cons]; exact X.lc _) (flat (m k)) adm
      refine ⟨fun σ => r₀ (m k) (σ k) * c σ, fun t σ => ?_, key ?_ fun i _ => ?_⟩
      · beta_reduce
        rw [Finset.prod_insert nk, hc fun j => by rw [t]; rfl, t, Function.update_self]
        exact congrArg _ (Finset.prod_congr rfl fun j m => by rw [Function.update_of_ne (lt j m).ne])
      · exact (congrArg (HasRes _ _ · _ _) (by simp [grow, sel])).mp r0
      · obtain ⟨c, -, r1⟩ := res fun j => (m j, sel (some (i, m k)) j)
        exact ⟨c, (congrArg (HasRes _ _ · _ _) (funext fun j => by by_cases x : j = i <;> simp [grow, sel, x, mul_assoc])).mp r1⟩

theorem exists_integrand (le : 2 ^ Fintype.card J ≤ D) : ∃ (Φ : Node Λ J → R) (n : J → ℕ), Adm .univ Φ ∧ ∀ X : GoodSpecialisation Λ S δ D,
    ∃ (Ψ : Node Λ J → S) (r : J → Emb p K → S), Adm .univ Ψ ∧ (∀ ω, (∀ j, ω.tip j ≠ .root) → Ψ ω = X.f (Φ ω)) ∧
      (∀ j, X.Q j (fun u => (g ^ n j • (w j).1 u).map X.f) (r j)) ∧
      HasRes X.N .univ X.θ (fun ω => (∏ j, X.L.ev (ω.pt j)) * Ψ ω) fun σ => ∏ j, r j (σ j) := by
  obtain ⟨κ, _, φ, n, adm, H⟩ := tower S kill w .univ (by simp) Unit 0 () 1 (by simp) (by simpa)
    ⟨continuous_const, fun u v => by ext : 1; simp, fun u a b _ => by simp⟩
  refine ⟨_, n, Adm.sum .univ fun a => .prod .univ fun j => adm a j (), fun X => ?_⟩
  obtain ⟨ψ, r, adm, same, q, res⟩ := H X (.of fun _ _ => X.L) ⟨fun a b _ => by simp, ⟨1, by simp⟩, fun u => by ext : 1; simp [X.act]⟩
  obtain ⟨c, hc, res⟩ := res fun _ => ()
  obtain rfl := funext (hc fun _ => rfl)
  exact ⟨_, r, Adm.sum .univ fun a => .prod .univ fun j => adm a j (), fun ω t => by simp [same, t], fun j => q j (by simp),
    by simpa [tot, mulVec, dotProduct, Finset.prod_mul_distrib, Finset.mul_sum] using res⟩
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
