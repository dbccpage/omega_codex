import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.SheafClass
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.Koszul

namespace ArthurParameters.Spectator.Round.Plane

open RamanujanBound Function Module Filter Line Matrix

noncomputable section

variable {k K G : Type} [Field k] {r c Q : ℕ} [CommRing K] [Algebra k K] {P : Plane k K c} {t : Fin (r + 1) → K} {ℜ : (base k r).Alg} [AddCommGroup G]
  {F : K →+* K} {L M : P.Line}

variable (P) in
structure RaisesCoordinatesToPowers (F : K →+* K) (a b : ℕ) : Prop where
  pos : 0 < a ∧ 0 < b
  w : F P.w = P.w ^ a
  y : F P.y = P.y ^ b
  mem {j m : ℤ} {x : K} : x ∈ P.S j m → F x ∈ P.S (a * j) (b * m)

theorem RaisesCoordinatesToPowers.id : P.RaisesCoordinatesToPowers (.id K) 1 1 := by constructor <;> simp

variable (R : Rees ℜ (fun j => P.S j j) t) (hF : P.RaisesCoordinatesToPowers F 1 Q)

def lattice (L : P.Line) : Lattice R F K := ⟨fun e => (L + e • P.h₁ + (Q * e) • P.h₂).Γ.toAddSubgroup, fun h m => mul_Γ (S_le_Γ (hF.mem h) rfl) m⟩

theorem mem_lattice {e x} : x ∈ lattice R hF L e ↔ x ∈ (L + e • P.h₁ + (Q * e) • P.h₂).Γ := .rfl

variable (F Q t) in
structure Line.Dual (L : P.Line) where
  (twist c : ℕ)
  s : Fin 3 → K
  σ : Fin (r + 1) → Fin 3 → K
  s_mem (a) : s a ∈ (-L + (twist : ℤ) • P.h₁ + (Q * twist : ℤ) • P.h₂).Γ
  σ_mem (i a) : σ i a ∈ (L + (c - twist : ℤ) • P.h₁ + (Q * (c - twist) : ℤ) • P.h₂).Γ
  sum (i) : s ⬝ᵥ σ i = F (t i ^ c)

include R hF in
theorem pow_mem_Γ (i) (n : ℕ) : F (t i ^ n) ∈ ((n : ℤ) • P.h₁ + (Q * n : ℤ) • P.h₂).Γ :=
  S_le_Γ (hF.mem (j := n) (m := n) (by simpa [R.hom_coord] using R.mem (deg_pow i n)))

variable {R hF} in
abbrev Line.Dual.mul (D : L.Dual Q t F) (Φ : Frame (lattice R hF M)) {N} (eq : L + M = N) : Frame (lattice R hF N) where
  ι := Fin 3 × Φ.ι
  twist := D.twist + Φ.twist
  c := D.c + Φ.c
  l a := (Φ.l a.2).comp (.mulLeft (D.s a.1))
  l_smul a z v := (congrArg (Φ.l a.2) (mul_left_comm ..)).trans (Φ.l_smul ..)
  l_mem a e v m := by
    subst eq
    simpa [add_assoc] using Φ.l_mem a.2 (e := e + D.twist) (mul_Γ (D.s_mem a.1) m)
  x i a := D.σ i a.1 * Φ.x i a.2
  x_mem i a := by subst eq; exact mul_Γ (D.σ_mem i a.1) (Φ.x_mem i a.2)
  sum i e v m := by
    subst eq
    rw [Fintype.sum_prod_type, pow_add, map_mul, ← D.sum, dotProduct, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := Φ.sum i (e := e + D.twist) (mul_Γ (D.s_mem a) m)
    simp only [smul_eq_mul, mul_left_comm _ (D.σ i a), ← Finset.mul_sum, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft] at this ⊢
    rw [this]
    ring

def form (f : P.Line → G) (L M : P.Line) : G := f (L + M) - f L - f M + f 0

def Quadratic (f : P.Line → G) : Prop := ∀ X L M, f (X + L + M) - f (X + L) - f (X + M) + f X = form f L M

theorem shift_eq {f : P.Line → G} (h : ∀ X L, L.Gen → f (X + L) = f X) (X L) : f (X + L) = f X := by
  obtain ⟨n, g, l⟩ := (L.eventually_gen.and (eventually_ge_atTop 0)).exists
  rw [← h X _ g, ← h (X + L) _ (gen_twist n n), add_assoc, add_assoc]

variable [Infinite k]

include R hF in
theorem Spans.exists_dual {g : Fin 3 → P.Line} {s} (h : Spans g s) :
    ∃ n : ℕ, ∀ i, ∃ σ : Fin 3 → K, (∀ a, σ a ∈ ((n : ℤ) • P.h₁ + (Q * n : ℤ) • P.h₂ - g a).Γ) ∧ s ⬝ᵥ σ = F (t i ^ n) :=
  let ⟨n, H⟩ := h.eventually
  ⟨n.toNat, fun i => H _ n.self_le_toNat _ (n.self_le_toNat.trans (mod_cast Nat.le_mul_of_pos_left _ hF.pos.2)) _ (pow_mem_Γ R hF i _)⟩

include R hF in
theorem Line.nonempty_dual (L : P.Line) : Nonempty (L.Dual Q t F) := by
  obtain ⟨n, g⟩ := (tendsto_natCast_atTop_atTop.eventually (-L).eventually_gen).exists
  obtain ⟨s, h⟩ := (g.add (gen₂.smul (Q * n - n) (by nlinarith [hF.pos.2])) rfl).spans
  obtain ⟨c, H⟩ := h.exists_dual R hF
  choose σ m e using H
  exact ⟨n, c, s, σ, fun a => cast_Γ (h.mem a), fun i a => cast_Γ (m i a), e⟩

variable {R hF} (Φ : Frame (lattice R hF 0))

include Φ

theorem nonempty_frame (L : P.Line) : Nonempty (Frame (lattice R hF L)) := (L.nonempty_dual R hF).map (·.mul Φ (add_zero L))

theorem Spans.relation {ν : Bundle ℜ → G} (hν : AdditiveOn 0 ν) {g : Fin 3 → P.Line} {s} (h : Spans g s) (L : P.Line) :
    ∑ a, (lattice R hF (L - g a)).cls ν - (lattice R hF L).cls ν =
      ∑ a, (lattice R hF (L - g 0 - g 1 - g 2 + g a)).cls ν - (lattice R hF (L - g 0 - g 1 - g 2)).cls ν := by
  obtain ⟨n, H⟩ := h.exists_dual R hF
  choose σ hσ one using H
  have fr := nonempty_frame Φ
  have z := zero_mem (ℜ.deg (0 : ℤ))
  let K₁ := Lattice.pi (fun a => lattice R hF (L - g a)) .univ
  let K₂ := Lattice.pi (fun a => lattice R hF (L - g 0 - g 1 - g 2 + g a)) .univ
  have mem {L : Fin 3 → P.Line} {e v} : v ∈ Lattice.pi (fun a => lattice R hF (L a)) .univ e ↔ ∀ a, v a ∈ (L a + e • P.h₁ + (Q * e) • P.h₂).Γ := by simp [mem_lattice]
  let dot (s : Fin 3 → K) := dotProductBilin K K s
  let ρ (i) : End K (Fin 3 → K) := F (t i ^ n) • .id - (dot s).smulRight (σ i)
  have right (e v) (m : v ∈ K₁ e) : s ⬝ᵥ v ∈ (L + e • P.h₁ + (Q * e) • P.h₂).Γ := sum_mem fun a _ => mul_Γ (h.mem a) (mem.1 m a)
  have hρ (i e v) (m : v ∈ K₁ e) : ρ i v ∈ K₁.ker (dot s) (e + n) := Lattice.mem_ker.2
    ⟨mem.2 fun a => Submodule.sub_mem _ (mul_Γ (pow_mem_Γ R hF i n) (mem.1 m a)) (mul_Γ (right e v m) (hσ i a)), by simp [ρ, dot, one, mul_comm]⟩
  have Z : Nonempty (Frame (K₁.ker (dot s))) := Frame.of_retract (ι := Unit) (N := fun _ => K₁) (fun _ => Frame.pi (fun _ => fr _) _) (fun _ => .id) (fun _ _ _ m => m.1) n
    (fun i _ => ρ i) (fun i _ => hρ i) (by simp +contextual [ρ])
  have one' : Short (R.hom 0) 0 (K₁.ker (dot s)) K₁ (lattice R hF L) .id (dot s) := .of_zero (fun _ _ => id) right fun i =>
    ⟨n, ρ i, .toSpanSingleton K _ (σ i), by simp +contextual [ρ], fun e v m => ⟨hρ i e v m, by simp [ρ]⟩,
      fun e v m => ⟨mem.2 fun a => mul_Γ m (hσ i a), by simp [dot, one, mul_comm]⟩⟩
  have two : Short (R.hom 0) 0 (lattice R hF (L - g 0 - g 1 - g 2)) K₂ (K₁.ker (dot s)) (.toSpanSingleton K _ s) (crossProduct s) := by
    refine .of_zero (fun e v m => ⟨mem.2 fun a => mul_Γ m (h.mem a), by simp⟩) (fun e v m => Lattice.mem_ker.2 ⟨mem.2 fun a => ?_, dot_self_cross s v⟩) fun i =>
      ⟨n, dot (σ i), crossProduct.flip (σ i), fun _ v _ => ?_, fun e v m => ⟨show ∑ a, σ i a * v a ∈ _ from sum_mem fun a _ => mul_Γ (hσ i a) (mem.1 m a), ?_⟩,
        fun e v m => ⟨mem.2 fun a => ?_, ?_⟩⟩
    · replace m := mem.1 m
      rw [sub_three L g a] at m
      rw [cross_eq]
      exact Submodule.sub_mem _ (mul_Γ (h.mem (a + 1)) (m (a + 2))) (mul_Γ (h.mem (a + 2)) (m (a + 1)))
    · simp [dot, dotProduct_comm (σ i) s, one, mul_comm]
    · simp [dot, cross_cross_eq_smul_sub_smul, one, dotProduct_comm v (σ i)]
    · rw [LinearMap.flip_apply, cross_eq, sub_three L g a]
      exact Submodule.sub_mem _ (mul_Γ (mem.1 m.1 (a + 1)) (hσ i (a + 2))) (mul_Γ (mem.1 m.1 (a + 2)) (hσ i (a + 1)))
    · rw [LinearMap.flip_apply, cross_cross_eq_smul_sub_smul', one, dotProduct_comm v, show s ⬝ᵥ v = 0 from m.2, zero_smul, sub_zero]
  rw [← cls_pi hν z (fun _ => fr _), ← cls_pi hν z (fun _ => fr _), one'.cls_eq hν z Z (Frame.pi (fun _ => fr _) _) (fr _),
    two.cls_eq hν z (fr _) (Frame.pi (fun _ => fr _) _) Z]
  abel

theorem quadratic_cls {ν : Bundle ℜ → G} (hν : AdditiveOn 0 ν) : Quadratic fun L => (lattice R hF L).cls ν := fun X L M => by
  have H {g s} := Spans.relation Φ hν (g := g) (s := s)
  obtain ⟨f, e⟩ : ∃ f : P.Line → G, ∀ L, (lattice R hF L).cls ν = f L := ⟨_, fun _ => rfl⟩
  simp only [e] at H ⊢
  have h₁ {L M : P.Line} (a : L.Gen) (b : M.Gen) := shift_eq (f := fun X => f (X + L + M) - f (X + L) - f (X + M) + f X) fun X N g => by
    have := H (exists_spans a b g).choose_spec (X + L + M + N)
    simp only [Fin.sum_univ_three, cons_val] at this
    linear_combination (norm := abel_nf) -this
  have h₂ {L : P.Line} (a : L.Gen) (M) := shift_eq (f := fun X => f (X + L + M) - f (X + L) - f (X + M) + f X) fun X N g => by
    linear_combination (norm := abel_nf) h₁ a g X M
  simpa [form] using shift_eq (f := fun X => f (X + L + M) - f (X + L) - f (X + M) + f X) (fun X N g => by linear_combination (norm := abel_nf) h₂ g L X M) 0 X

omit Φ in
theorem form_cls {hF : P.RaisesCoordinatesToPowers (.id K) 1 1} (Φ : Frame (lattice R hF 0)) {ν : Bundle ℜ → G} {z} {d : ℤ} (hν : AdditiveOn z ν) (hz : z ∈ ℜ.deg d) (u : IsUnit (R.hom z)) (L M) :
    form (fun L => (lattice R hF L).cls ν) L M = 0 := by
  obtain ⟨f, e⟩ : ∃ f : P.Line → G, ∀ L, (lattice R hF L).cls ν = f L := ⟨_, fun _ => rfl⟩
  have h₁ {L : P.Line} (a : L.Gen) := shift_eq (f := fun X => f (X + L) - f X) fun X M b => by
    obtain ⟨x, y, h⟩ := (codim_unit (R.mem hz) u).spans (S_le_Γ (R.mem hz)) a b
    obtain ⟨n, H⟩ := h.exists_dual R hF
    have fr := nonempty_frame Φ
    have hx : x ∈ L.Γ := h.mem 1
    have hy : y ∈ M.Γ := h.mem 2
    let K₁ := Lattice.pi (fun a => lattice R hF (X + ![L, M] a)) .univ
    have mem {e v} : v ∈ K₁ e ↔ v 0 ∈ (X + L + e • P.h₁ + e • P.h₂).Γ ∧ v 1 ∈ (X + M + e • P.h₁ + e • P.h₂).Γ := by simp [K₁, mem_lattice]
    have s : Short (R.hom z) d (lattice R hF X) K₁ (lattice R hF (X + M + L)) (.toSpanSingleton K _ ![x, y]) (y • .proj 0 - x • .proj 1) := by
      refine ⟨fun e v m => ⟨mem.2 ⟨mul_Γ m hx, mul_Γ m hy⟩, by simp; ring⟩, fun e v m => Submodule.sub_mem _ (mul_Γ hy (mem.1 m).1) (mul_Γ hx (mem.1 m).2), fun i => ?_⟩
      obtain ⟨σ, hσ, one⟩ := H i
      have h₀ := hσ 0
      have h₁ := hσ 1
      have h₂ := hσ 2
      simp only [dotProduct, Fin.sum_univ_three, cons_val] at h₀ h₁ h₂ one
      refine ⟨n, σ 1 • .proj 0 + σ 2 • .proj 1, .toSpanSingleton K _ ![σ 2, -σ 1], fun e v m => Submodule.add_mem _ (mul_Γ h₁ (mem.1 m).1) (mul_Γ h₂ (mem.1 m).2),
        fun e v m => mem.2 ⟨mul_Γ m h₂, mul_Γ m (neg_mem h₁)⟩, fun e v m => ⟨-σ 0 * v, mul_Γ (neg_mem h₀) m, ?_⟩,
        fun e v m => ⟨-σ 0 • v, mem.2 ⟨mul_Γ (neg_mem h₀) (mem.1 m).1, mul_Γ (neg_mem h₀) (mem.1 m).2⟩, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩,
        fun e v m => ⟨-σ 0 * v, mul_Γ (neg_mem h₀) m, ?_⟩⟩ <;> rw [← one] <;> simp <;> ring
    have := s.cls_eq hν hz (fr _) (Frame.pi (fun _ => fr _) _) (fr _)
    rw [cls_pi hν hz (fun _ => fr _)] at this
    simp only [e, Fin.sum_univ_two, cons_val] at this
    linear_combination (norm := abel) -this
  simpa [form, e, sub_add, sub_eq_zero] using shift_eq (f := fun X => f (X + M) - f X) (fun X N g => by linear_combination (norm := abel_nf) h₁ g X M) 0 L

end

end ArthurParameters.Spectator.Round.Plane
