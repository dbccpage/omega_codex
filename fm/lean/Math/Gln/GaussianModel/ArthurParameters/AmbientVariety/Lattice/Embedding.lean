import Gln.GaussianModel.ArthurParameters.AmbientVariety.Lattice.InvariantForms

noncomputable section

namespace ArthurParameters.Ambient.Pair

open RamanujanBound

open Filter MvPolynomial
open scoped MatrixGroups

variable {F : Local} {k ι : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n a b e d : ℕ} {𝒯 : Kind F k n} (Γ : Subgroup SL(n, F.K)) {z w : Pair 𝒯}

theorem exists_finset {e : ι → ℕ} {g : ι → Marked 𝒯 → k} (l : a < b) (l' : b < F.q * a) (h : ∀ i, IsForm .univ (F.p ^ e i * a) (F.p ^ e i * b) (g i))
    (B : Lat F.O F.K n) (P : Set ι) : ∃ I : Finset P, ∀ m, m.pair.LiesOnComponent B → ∀ i : P, g i m ≠ 0 → ∃ i ∈ I, g i m ≠ 0 := by
  classical
  obtain ⟨_, _, c, i⟩ := exists_embeds (𝒯 := 𝒯) l l' B
  choose j G v using fun x : P => i.eventually_eval l.pos (closed_between _ _) le_rfl (pow_pos F.p_pos _) ((h x).mono (Set.subset_univ _))
  obtain ⟨I, -, m⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True) (fun I : Finset P => Ideal.span (G '' I)) ⟨∅, trivial⟩
  refine ⟨I, fun x o i n => ?_⟩
  by_contra! z
  have : Ideal.span (G '' I) ≤ RingHom.ker (eval (c · x)) := Ideal.span_le.2 (Set.image_subset_iff.2 fun i m => by simp [v i x o, z i m])
  simpa [v _ x o, n] using this (m (j := insert i I) trivial (Ideal.span_mono (Set.image_mono (by simp))) (Ideal.subset_span ⟨i, by simp, rfl⟩))

variable [IsSmallLattice Γ]

structure Coordinates (a b e : ℕ) (c : ι → Marked 𝒯 → k) : Prop where
  pos : 0 < b
  modular (i : ι) : IsModular Γ (F.p ^ e * a) (F.p ^ e * b) (c i)
  plucker : ∃ S : Finset (Lat F.O F.K n), (∀ z : Pair 𝒯, ∃ γ ∈ Γ, ∃ B ∈ S, (γ • z).LiesOnComponent B) ∧
    ∀ B ∈ S, ∃ (κ : Type) (_ : Finite κ) (c' : κ → _) (j : κ → ι), Embeds {z | z.LiesOnComponent B} a b c' ∧ ∀ l m, m.pair.LiesOnComponent B → c (j l) m = c' l m ^ F.p ^ e
  peak (m : Marked 𝒯) : ∃ i, c i m ≠ 0 ∧ ∀ m', c i m' ≠ 0 → ∃ γ ∈ Γ, m.pair.Near (γ • m'.pair)

variable (𝒯) in
theorem exists_coordinates (l : a < b) (l' : b < F.q * a) : ∃ (ι : Type) (_ : Finite ι) (e : ℕ) (c : ι → Marked 𝒯 → k), Coordinates Γ a b e c := by
  obtain ⟨S, s⟩ := exists_components 𝒯 Γ
  choose κ _ c h using fun B : S => exists_embeds (𝒯 := 𝒯) l l' B.1
  choose j g u' p q using exists_peak (𝒯 := 𝒯) Γ l l'
  choose I hI using fun B A => exists_finset l l' (u' · |>.1) B {z | z.bot = A ∧ z.top = B}
  let P := Σ (B : S) (A : Finset.Icc (B.1.scale 1) B), I B A
  obtain ⟨e, r, le⟩ := ((eventually_all.2 fun x : Σ B, κ B => ((h x.1).isForm x.2).eventually_modular Γ l l').and
    (eventually_all.2 fun x : P => eventually_ge_atTop (j x.2.2.1.1))).exists
  choose f u v using r
  choose d le using fun x => Nat.exists_eq_add_of_le (le x)
  refine ⟨_, inferInstance, e, Sum.elim f fun x : P => g x.2.2.1.1 ^ F.p ^ d x, l.pos,
    Sum.rec u fun x => ⟨((u' _).pow _).of_eq (by rw [le x]; ring) (by rw [le x]; ring), fun γ i m => by simp [(u' _).2 γ i]⟩,
    ⟨S, fun z => (s z _ z.on_top).imp fun _ g => ⟨g.1, _, g.2, on_smul.2 z.on_top⟩,
    fun B m => ⟨_, inferInstance, _, (.inl ⟨⟨B, m⟩, ·⟩), h ⟨B, m⟩, fun l => v ⟨_, l⟩⟩⟩, fun m => ?_⟩
  obtain ⟨γ, i, s⟩ := s _ _ m.pair.on_top
  let z := γ • m.pair
  obtain ⟨w, t, n⟩ := hI z.top z.bot z.mark z.on_top ⟨z, rfl, rfl⟩ (p z)
  refine ⟨.inr ⟨⟨z.top, by simpa [z]⟩, ⟨z.bot, Finset.mem_Icc.2 ⟨z.scale_top_le, z.between.le⟩⟩, w, t⟩,
    pow_ne_zero _ (mt ((u' w).eq_zero (m' := z.mark) i rfl).1 n), fun m' n => ?_⟩
  obtain ⟨δ, j, x⟩ := q w m' (ne_zero_pow (pow_ne_zero _ F.p_ne_zero) n)
  rw [Near, between_iff, w.2.1, w.2.2, ← between_iff] at x
  exact ⟨γ⁻¹ * δ, mul_mem (inv_mem i) j, (near_smul (γ := γ)).1 (by rwa [mul_smul, smul_inv_smul])⟩

namespace Coordinates

variable {Γ} {c : ι → Marked 𝒯 → k} (h : Coordinates Γ a b e c) {m m' : Marked 𝒯} {A B : Lat F.O F.K n} {f : Marked 𝒯 → k}
include h

omit [IsSmallLattice Γ]

theorem exists_between (z : ∀ i, c i m ≠ 0 → ∃ m', m'.pair.Between A B ∧ c i m' ≠ 0) : ∃ γ ∈ Γ, (γ • m.pair).Between A B := by
  obtain ⟨i, p, q⟩ := h.peak m
  obtain ⟨m', o, z⟩ := z i p
  obtain ⟨γ, g, x⟩ := q m' z
  exact ⟨γ⁻¹, inv_mem g, smul_between.2 (x.between (by simpa))⟩

theorem inj (e : ∀ i, c i m = c i m') : ∃ γ ∈ Γ, γ • m.pair = m'.pair := by
  obtain ⟨S, s, p⟩ := h.plucker
  obtain ⟨δ, d, B, s, o'⟩ := s m'.pair
  obtain ⟨γ, g, o⟩ := h.exists_between (m := m) fun i z => ⟨δ • m', o', by rwa [(h.modular i).2 δ d, ← e]⟩
  obtain ⟨κ, _, c', j, p, q⟩ := p B s
  have := F.charP_closed k
  refine ⟨δ⁻¹ * γ, mul_mem (inv_mem d) g, ?_⟩
  rw [mul_smul, inv_smul_eq_iff]
  exact p.inj (m := γ • m) (m' := δ • m') o o' fun l => iterateFrobenius_inj k F.p _ <|
    (q l _ o).symm.trans (.trans (by rw [(h.modular _).2 γ g, (h.modular _).2 δ d, e]) (q l _ o'))

variable [Finite ι]

theorem exists_cones : ∃ S : Finset (Lat F.O F.K n), (∀ z : Pair 𝒯, ∃ γ ∈ Γ, ∃ B ∈ S, (γ • z).LiesOnComponent B) ∧ ∀ B ∈ S,
    (space F k ι).Closed {x | x ≠ 0 → ∃ m, m.pair.LiesOnComponent B ∧ (c · m) = x} ∧ ∀ d > 0, ∀ f, IsForm .univ (d * a) (d * b) f →
      ∃ φ ∈ (space F k ι).ring, φ 0 = 0 ∧ ∀ m, m.pair.LiesOnComponent B → φ (c · m) = f m := by
  refine h.plucker.imp fun S => .imp_right fun p B s => ?_
  obtain ⟨κ, _, c', j, p, q⟩ := p B s
  have := F.charP_closed k
  choose ρ r u using fun l => Affine.exists_root (coord_mem (F := F) (k := k) (j l)) e
  have v {m} (o : m.pair.LiesOnComponent B) (l) : ρ l (c · m) = c' l m := iterateFrobenius_inj k F.p e ((congrFun (u l) _).trans (q l m o))
  have z (l) : ρ l 0 = 0 := by simpa using congrFun (u l) 0
  have key {d f} (l : 0 < d) (w : IsForm .univ (d * a) (d * b) f) :
      ∃ φ : (κ → k) → k, (fun x => φ (ρ · x)) ∈ (space F k ι).ring ∧ φ 0 = 0 ∧ ∀ m, m.pair.LiesOnComponent B → φ (c' · m) = f m := by
    replace w := w.mono {z : Pair 𝒯 | z.LiesOnComponent B}.subset_univ
    obtain ⟨e, _, g⟩ := p.eventually_eval h.pos (closed_between _ _) le_rfl l w
    obtain ⟨G, o, g⟩ := exists_homogeneous (d := F.p ^ e * d) p.isForm h.pos (w.pow (F.p ^ e)).of_eq g
    choose φ y using fun x => IsAlgClosed.exists_pow_nat_eq (G.eval x) (pow_pos F.p_pos e)
    refine ⟨φ, Affine.of_pow _ (e := e) ?_, ?_, fun m o => iterateFrobenius_inj k F.p e ((y _).trans (g m o))⟩
    · simp only [Pi.pow_def, y, eval_eq]
      exact fun_sum_mem fun _ => Subalgebra.mul_mem _ (Affine.const _ _) (fun_prod_mem fun l => pow_mem (r l) _)
    · simpa [constantCoeff_eq, o.coeff_eq_zero (d := 0) (by simp [l.ne'])] using y 0
  refine ⟨?_, fun d l f w => let ⟨φ, r, x, y⟩ := key l w; ⟨_, r, by simp only [z]; exact x, fun m o => by simp only [v o, y m o]⟩⟩
  choose φ s x y using fun i => key (pow_pos F.p_pos e) (h.modular i).1
  refine ((p.closed r).inter (Affine.closed_forall fun i => Affine.closed_eq (s i) (coord_mem i))).congr fun t _ => ⟨fun ⟨p, q⟩ ne => ?_, fun p => ?_⟩
  · obtain ⟨m, o, e⟩ := p (Function.ne_iff.1 fun z : (ρ · t) = 0 => ne (funext fun i => by rw [← q i, z, x]; rfl))
    exact ⟨m, o, funext fun i => by rw [← y i m o, funext e, q i]⟩
  obtain rfl | ne := eq_or_ne t 0
  · exact ⟨by simp [z], by simp only [Set.mem_ofPred_eq, z]; exact x⟩
  obtain ⟨m, o, rfl⟩ := p ne
  exact ⟨fun _ => ⟨m, o, fun l => (v o l).symm⟩, by simp [v o, y _ m o]⟩

theorem exists_marked {x : ι → k} (ne : x ≠ 0) (z : ∀ G : MvPolynomial ι k, (∀ m, G.eval (c · m) = 0) → G.eval x = 0) : ∃ m, (c · m) = x := by
  obtain ⟨S, s, p⟩ := h.exists_cones
  by_contra! n
  obtain ⟨φ, r, ne, v⟩ := Affine.closed_biUnion (fun B s => (p B s).1) x trivial (by simp [ne, n])
  obtain ⟨e, G, g⟩ := mem_space.1 r
  refine pow_ne_zero _ ne (g x ▸ z G fun m => ?_)
  obtain ⟨γ, i, B, s, o⟩ := s m.pair
  simp [g, v (c · m) trivial (Set.mem_biUnion s fun _ => ⟨γ • m, o, funext fun _ => (h.modular _).2 γ i m⟩)]

theorem exists_eval (l : 0 < d) (w : IsModular Γ (d * a) (d * b) f) : ∃ (e : ℕ) (G : MvPolynomial ι k), ∀ m, G.eval (c · m) = f m ^ F.p ^ e := by
  obtain ⟨S, s, p⟩ := h.exists_cones
  choose! φ r x y using fun B s => (p B s).2 d l f w.1
  have fac : f.FactorsThrough (flip c) := fun m m' e => by
    obtain ⟨γ, g, t⟩ := h.inj (congrFun e)
    obtain ⟨δ, i, B, s, o⟩ := s m'.pair
    have := y B s (δ • γ • m) (by simpa [t])
    have := y B s (δ • m') o
    simp only [(h.modular _).2 _ i, (h.modular _).2 _ g, w.2 _ i, w.2 _ g] at *
    exact ‹_ = f m›.symm.trans ((congrArg _ e).trans this)
  let C := Affine.closed_biUnion fun B s => (p B s).1
  obtain ⟨ψ, r, v⟩ : (flip c).extend f 0 ∈ C.sub.ring := by
    refine Affine.of_closed (I := S) (T := fun B => {x | x ≠ 0 → ∃ m, m.pair.LiesOnComponent B ∧ (c · m) = x})
      (fun B s t _ n => ((p B s).1 t trivial n).imp fun _ q => ⟨C.le_sub q.1, q.2.1, fun t _ => q.2.2 t trivial⟩) (fun t m => by simpa using m.2)
      fun B s => ⟨_, C.le_sub (r B s), fun t _ u => ?_⟩
    obtain rfl | ne := eq_or_ne t 0
    · rw [Function.extend_apply' (f := flip c) f 0 0 fun ⟨m, e⟩ => let ⟨i, n, _⟩ := h.peak m; n (congrFun e i)]; exact x B s
    obtain ⟨m, o, rfl⟩ := u ne
    exact (y B s m o).trans (fac.extend_apply ..).symm
  obtain ⟨e, G, g⟩ := mem_space.1 r
  refine ⟨e, G, fun m => ?_⟩
  obtain ⟨γ, i, B, s, o⟩ := s m.pair
  rw [g, v _ trivial (Set.mem_biUnion s fun _ => ⟨γ • m, o, funext fun _ => (h.modular _).2 γ i m⟩), ← fac.extend_apply 0]; rfl

end Coordinates

end ArthurParameters.Ambient.Pair
