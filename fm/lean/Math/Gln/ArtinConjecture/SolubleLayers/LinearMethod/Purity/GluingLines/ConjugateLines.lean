import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.Absorption
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GluingLines.MovingFactor
namespace ArtinSoluble.L.Purity₂.GluingLines
open Matrix Lin Filter
set_option linter.unusedSectionVars false
variable {k ι m n A B : Type} [Field k] [CharZero k] [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {ζ : Matrix m n k → (ι → k) → k} {F G H : (ι → k) → A → B → k} {q q' q'' : ι}
  {P : Matrix m m k} {Q : Matrix n n k} {τ : Equiv.Perm ι}

structure Par (F G : (ι → k) → A → B → k) : Prop where
  l : ∀ α β, IsPolynomialOnLines fun t => F t α β
  r : ∀ α β, IsPolynomialOnLines fun t => G t α β
  eq : ∀ α α' β β' t, F t α β * G t α' β' = F t α' β * G t α β'

theorem Par.symm (h : Par F G) : Par G F := ⟨h.r, h.l, fun α α' β β' t => by linear_combination -h.eq α α' β' β t⟩

theorem Par.shift (h : Par F G) (y) : Par (fun t => F (t + y)) fun t => G (t + y) :=
  ⟨fun α β => (h.l α β).shift y, fun α β => (h.r α β).shift y, fun _ _ _ _ _ => h.eq ..⟩

theorem Par.of_ev (l : ∀ α β, IsPolynomialOnLines fun t => F t α β) (r : ∀ α β, IsPolynomialOnLines fun t => G t α β)
    (e : ∀ᶠ t in zariskiGeneralPointFilter k _, ∀ α α' β β', F t α β * G t α' β' = F t α' β * G t α β') : Par F G :=
  ⟨l, r, fun _ _ _ _ => ((l _ _).mul (r _ _)).eq ((l _ _).mul (r _ _)) (e.mono fun _ e => e ..)⟩

theorem Par.trans (h : Par F G) (g : Par G H) (nz : ∃ t α β, G t α β ≠ 0) : Par F H := by
  obtain ⟨t, a, b, nz⟩ := nz
  refine .of_ev h.l g.r (((h.r a b).ev nz).mono fun t nz α α' β β' => mul_left_cancel₀ nz ?_)
  linear_combination H t α' β' * h.eq α a β b t - H t α β' * h.eq α' a β b t + F t a β * g.eq α α' b β' t

def Twin (ζ : Matrix m n k → (ι → k) → k) (q q' : ι) : Prop := Par (J ζ (Pi.single q 1)) (J ζ (Pi.single q' 1))

def HasNonzeroJacobians (ζ : Matrix m n k → (ι → k) → k) : Prop := ∀ q, ∃ t α β, J ζ (Pi.single q 1) t α β ≠ 0

def Sym (ζ : Matrix m n k → (ι → k) → k) (P : Matrix m m k) (Q : Matrix n n k) (τ : Equiv.Perm ι) : Prop :=
  ∀ (W : Matrix m n k) t, ζ (P * W * Q) (t ∘ τ) = ζ W t

theorem Merged.lpJ (h : Merged ζ) (y α β) : IsPolynomialOnLines fun t => J ζ y t α β :=
  ((h.lp _).mul ((h.lp _).shift y)).sub (((h.lp _).shift y).mul (h.lp _))

theorem Merged.ev_of_not_twin (h : Merged ζ) (w : ¬ Twin ζ q q') : ∀ᶠ t in zariskiGeneralPointFilter k _, ∃ α α' β β',
    J ζ (Pi.single q 1) t α β * J ζ (Pi.single q' 1) t α' β' ≠ J ζ (Pi.single q 1) t α' β * J ζ (Pi.single q' 1) t α β' := by
  have := mt (Par.mk (h.lpJ _) (h.lpJ _)) w
  simp only [not_forall] at this
  obtain ⟨α, α', β, β', t, ne⟩ := this
  exact (((h.lpJ _ _ _).mul (h.lpJ _ _ _)).ev_ne ((h.lpJ _ _ _).mul (h.lpJ _ _ _)) ne).mono fun t x => ⟨α, α', β, β', x⟩

theorem Sym.J (s : Sym ζ P Q τ) (y t α β) : J ζ y t α β = J ζ (y ∘ τ) (t ∘ τ) (α ᵥ* Q) (P *ᵥ β) := by
  rw [GluingLines.J, ← s 0 t, ← s 0 (t + y), ← s (vecMulVec β α) t, ← s (vecMulVec β α) (t + y)]
  simp [GluingLines.J, mul_vecMulVec, vecMulVec_mul, Pi.add_comp]

theorem Twin.map (w : Twin ζ q q') (h : Merged ζ) (s : Sym ζ P Q τ) : Twin ζ (τ q) (τ q') :=
  ⟨h.lpJ _, h.lpJ _, fun α α' β β' t => by simpa [s.J _ t, Pi.single_comp_equiv] using w.eq _ _ _ _ _⟩

theorem Merged.common (h : Merged ζ) (l : HasNonzeroJacobians ζ) (r : Twin ζ q q) (y : ι → k) (hy : ∀ q', y q' ≠ 0 → Twin ζ q q') :
    Par (J ζ y) (J ζ (Pi.single q 1)) := by
  let p (y : ι → k) := Par (J ζ y) (J ζ (Pi.single q 1)) ∧ Par (fun t => J ζ (Pi.single q 1) (t + y)) (J ζ (Pi.single q 1))
  have nz : ∀ q (y : ι → k), ∃ t α β, J ζ (Pi.single q 1) (t + y) α β ≠ 0 := fun q y => let ⟨t, e⟩ := l q; ⟨t - y, by simpa using e⟩
  have z : p 0 := ⟨⟨h.lpJ _, h.lpJ _, by simp [J]⟩, by simp only [add_zero]; exact r⟩
  rw [← Finset.univ_sum_single y]
  refine (Finset.sum_induction _ p (fun x y a b => ⟨?_, ?_⟩) z fun q' _ => ?_).1
  · have c := (b.1.shift x).trans a.2 (nz q x)
    refine .of_ev (h.lpJ _) (h.lpJ _) ((((h.lp 0).shift x).ev (x := -x) (by simpa using h.ne)).mono fun t nz α α' β β' => mul_left_cancel₀ nz ?_)
    have e := a.1.eq α α' β β' t; have e' := c.eq α α' β β' t
    generalize J ζ (Pi.single q 1) = K at e e'
    simp only [J, ← add_assoc] at e e' ⊢
    linear_combination ζ 0 (t + x + y) * e + ζ 0 t * e'
  · simpa only [add_assoc] using (b.2.shift x).trans a.2 (nz q x)
  by_cases n : y q' = 0
  · rwa [n, Pi.single_zero]
  have w := hy q' n
  generalize y q' = u
  have a : ∀ t α β, J ζ (Pi.single q' u) t α β = u * J ζ (Pi.single q' 1) t α β := fun t α β => by
    simp only [J, h.ma _ t q' u]; ring
  have b : ∀ t : ι → k, J ζ (Pi.single q' 1) (t + Pi.single q' u) = J ζ (Pi.single q' 1) t := fun t => by
    ext; simp only [J, add_assoc, ← Pi.single_add, h.ma _ t q' u, h.ma _ t q' (u + 1)]; ring
  refine ⟨⟨h.lpJ _, h.lpJ _, fun α α' β β' t => ?_⟩, .trans (by simpa only [b] using Par.shift w (Pi.single q' u)) (Par.symm w) (l q')⟩
  rw [a, a]; linear_combination u * (Par.symm w).eq α α' β β' t

theorem Merged.no_twin [IsAlgClosed k] (h : Merged ζ) (l : HasNonzeroJacobians ζ) (s : Sym ζ P Q τ) {V : Type} [AddCommGroup V] [Module k V]
    (j : V →ₗ[k] Matrix m n k) (fix : ∀ w, P * j w * Q = j w)
    (span : ∀ w, w ∈ AddSubmonoid.closure {d | ∃ (N : ℕ) (φ : m → k) (e : n → k), j d = ∑ i ∈ .range N, P ^ i * vecMulVec φ e * Q ^ i})
    {t y : ι → k} {a b : Bool → V → k} (ht : t ∘ τ = t) (hy : y ∘ τ = y) (sup : ∀ q', y q' ≠ 0 → τ.SameCycle q q') (ne : ζ 0 t ≠ 0)
    (mv : ∀ l, IsPolynomialOnLines (a l) ∧ IsPolynomialOnLines (b l) ∧ ∃ w w', a l w * b l w' ≠ a l w' * b l w)
    (fac : ∀ u : k, ∃ H : V → k, IsPolynomialOnLines H ∧ ∀ w, ζ (j w) (t + u • y) = (a true w + u * b true w) * (a false w + u * b false w) * H w) :
    ¬ Twin ζ q (τ q) := fun w => by
  have r : Twin ζ q q := Par.trans w (Par.symm w) (l _)
  have par : ∀ u : k, Par (J ζ (u • y)) (J ζ (Pi.single q 1)) := fun u => h.common l r _ fun q' n => by
    obtain ⟨i, rfl⟩ := (sup q' (right_ne_zero_of_mul n)).exists_nat_pow_eq
    clear n
    induction i with
    | zero => exact r
    | succ i ih => rw [pow_succ']; exact Par.trans w (ih.map h s) (l _)
  have inv : ∀ N : Matrix n m k, (∀ α β, (α ᵥ* Q) ⬝ᵥ N *ᵥ P *ᵥ β = α ⬝ᵥ N *ᵥ β) → ∀ β, Q *ᵥ N *ᵥ P *ᵥ β = N *ᵥ β := fun N e β =>
    funext fun i => by simpa only [← dotProduct_mulVec, single_dotProduct, one_mul] using e (Pi.single i 1) β
  obtain ⟨U, c, hU, col⟩ : ∃ (U : n → k) (c : k), Q *ᵥ U = c • U ∧ ∀ u : k, ∃ v, ∀ α β, J ζ (u • y) t α β = (α ⬝ᵥ U) * (v ⬝ᵥ β) := by
    by_cases! z : ∀ (u : k) α β, J ζ (u • y) t α β = 0
    · exact ⟨0, 0, by simp, fun u => ⟨0, by simp [z]⟩⟩
    obtain ⟨u₀, α₀, β₀, nz⟩ := z
    choose N e using fun u : k => h.bil (u • y) t
    have col : ∀ u : k, ∃ v, ∀ α β, J ζ (u • y) t α β = (α ⬝ᵥ N u₀ *ᵥ β₀) * (v ⬝ᵥ β) := fun u =>
      ⟨(J ζ (u₀ • y) t α₀ β₀)⁻¹ • (α₀ ᵥ* N u), fun α β => by
        rw [smul_dotProduct, ← dotProduct_mulVec, ← e, ← e, smul_eq_mul]; field_simp
        linear_combination ((par u).trans (par u₀).symm (l q)).eq α α₀ β β₀ t⟩
    obtain ⟨v, hv⟩ := col u₀
    have i := inv (N u₀) (fun α β => by rw [← e, ← e, s.J _ t α β, ht, Pi.smul_comp, hy]) β₀
    rw [show N u₀ *ᵥ P *ᵥ β₀ = (v ⬝ᵥ P *ᵥ β₀) • N u₀ *ᵥ β₀ from funext fun i => by
      simpa [e, mul_comm] using hv (Pi.single i 1) (P *ᵥ β₀), mulVec_smul] at i
    exact ⟨_, _, (eq_inv_smul_iff₀ fun z => nz (by rw [e, ← i, z]; simp)).2 i, col⟩
  obtain ⟨M, hM⟩ := h.pure t ne
  obtain ⟨Y, hY⟩ : ∃ Y : Submodule k (n → k), ∀ ξ, ξ ∈ Y ↔ Q *ᵥ ξ = c • ξ := ⟨Module.End.eigenspace Q.mulVecLin c, fun _ => Module.End.mem_eigenspace_iff⟩
  have st : ∀ w, ∀ ξ ∈ Y, M *ᵥ j w *ᵥ ξ ∈ Y := fun w ξ hξ => by
    rw [hY] at hξ ⊢
    conv_lhs => rw [← fix, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [inv M fun α β => ?_, hξ, mulVec_smul, mulVec_smul]
    have := s (vecMulVec β α) t
    simp only [ht, mul_vecMulVec, vecMulVec_mul _ _ Q, hM (vecMulVec _ _), det_one] at this
    exact add_left_cancel (mul_left_cancel₀ ne this)
  have rk : ∀ d, (∃ (N : ℕ) (φ : m → k) (e : n → k), j d = ∑ i ∈ .range N, P ^ i * vecMulVec φ e * Q ^ i) →
      ∃ x e, M *ᵥ x ∈ Y ∧ ∀ ξ ∈ Y, j d *ᵥ ξ = (e ⬝ᵥ ξ) • x := by
    rintro d ⟨N, φ, e, hd⟩
    obtain ⟨x, hx⟩ : ∃ x, ∀ ξ ∈ Y, j d *ᵥ ξ = (e ⬝ᵥ ξ) • x := ⟨∑ i ∈ .range N, c ^ i • P ^ i *ᵥ φ, fun ξ hξ => by
      have p : ∀ i : ℕ, Q ^ i *ᵥ ξ = c ^ i • ξ := fun i => by
        induction i with
        | zero => simp
        | succ i ih => rw [pow_succ, ← mulVec_mulVec, (hY _).1 hξ, mulVec_smul, ih]; module
      rw [hd, sum_mulVec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mulVec_mulVec, p, mulVec_smul, mul_vecMulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_comm]⟩
    by_cases! z : ∀ ξ ∈ Y, e ⬝ᵥ ξ = 0
    · exact ⟨0, 0, by simp, fun ξ hξ => by simp [hx ξ hξ, z ξ hξ]⟩
    obtain ⟨ξ, hξ, nz⟩ := z
    exact ⟨x, e, by simpa only [hx ξ hξ, mulVec_smul, Y.smul_mem_iff nz] using st d ξ hξ, hx⟩
  refine one_factor (F₀ := fun w => (1 + j w * M).det) (F := fun u w => ζ (j w) (t + u • y))
    (fun a b => by simpa [eq_comm] using (IsForm.det 1 M).line (j a) (j b)) (by simp) span (fun w nz d hd d' hd' => ?_) mv fac
  obtain ⟨μ₁, μ₂, μ₃, μ₄, U₁, U₂, pl⟩ := exists_plane M ((hY U).2 hU) nz (st w) (rk d hd) (rk d' hd')
  refine ⟨μ₁, μ₂, μ₃, μ₄, U₁, U₂, ((h.lp (j w)).cofinite (hM _ ▸ mul_ne_zero ne nz) y).and (((h.lp 0).cofinite ne y).mono fun u ne' => ?_)⟩
  obtain ⟨M', hM'⟩ := h.pure _ ne'
  obtain ⟨v, hv⟩ := col u
  obtain ⟨v, rfl⟩ : ∃ v, M' = M + vecMulVec U v := ⟨(ζ 0 t * ζ 0 (t + u • y))⁻¹ • v, ext_bil fun α β => by
    have := hv α β
    simp only [J, hM (vecMulVec _ _), hM' (vecMulVec _ _), det_one] at this
    simp only [add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp; linear_combination this⟩
  simp only [hM' (j _)]
  simpa only [Plane, map_add, map_smul] using pl (ζ 0 (t + u • y)) v

end ArtinSoluble.L.Purity₂.GluingLines
