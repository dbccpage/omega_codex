import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Residues.SupportResidue
open Filter
namespace ArtinSoluble.C.Rec.Mul
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {j : ℕ} {L : Cover p K (Fin 1)} {G : Cover p K (Fin (j + 1))} {G' : Cover p K (Fin (j + 2))} {U : Unif p K}

theorem exists_shell (m : Mul L G G') (hL : L.IsShift U) (hG : G.IsShift U)
    (hu : ∀ u : K, ‖u‖ = 1 → ∀ x, L.D.rad (u • x) = L.D.rad x)
    {I : Fin (j + 2) → Emb p K} {v : G'.X} {x : Fin (j + 2) → L.X} {y : Fin (j + 2) → G.X} (hv : G'.IsBase I v)
    (hx : ∀ i, L.IsBase (fun _ => I i) (x i)) (hy : ∀ i, G.IsBase (I ∘ i.succAbove) (y i)) (hxy : ∀ i, m.map (x i) (y i) = v)
    {χ : K →*₀ ℂ_[p]} {k : Emb p K → ℤ} (hχ : HasIntegerWeights χ k) (hk : ∀ τ, 1 ≤ k τ) :
    letI Ψ := onUnits (smooth χ k)
    letI D := L.D.prod G.D
    letI up : G'.D.hol →+* D.hol := (m.mor.mono le_top).hom
    ∃ (f : Fin (j + 2) → G'.D.hol) (g e : G'.D.hol), G'.D.IsRes (fun i => f i) g (G'.frac I v Ψ k) ∧
      (e - 1) * g ∈ Ideal.span (Set.range f) ∧
      ∃ S ∈ Rad.radiiTendToOne (Fin 1 ⊕ Fin (j + 1)), ∀ ρ ∈ S, ∀ ρ' ∈ S, ρ'.w (.inl 0) = p ^ U.f * ρ.w (.inl 0) →
        (∃ θ : D.hol, θ ≠ 0 ∧ (∀ i, D.ord ρ θ (.inr i) = 0 ∧ D.ord ρ' θ (.inr i) = 0) ∧
          up e * θ ∈ Ideal.span (Set.range (up ∘ f))) ∧
        ∀ (h : G'.D.hol) (s : Fin (j + 2) → D.hol) (A : Matrix (Fin (j + 2)) (Fin (j + 2)) D.hol),
          (h - 1) * g ∈ Ideal.span (Set.range f) → (∀ i, up h * s i = A.mulVec (up ∘ f) i) → (∀ i, s i ≠ 0) →
          (∀ i l, i ≠ Fin.succ l → D.ord ρ (s i) (.inr l) = 0 ∧ D.ord ρ' (s i) (.inr l) = 0) →
          (∀ l, D.ord ρ (s (.succ l)) = D.ord ρ' (s (.succ l))) →
          D.polar ρ ↑(up g * A.det) ↑(∏ i, s i) - D.polar ρ' ↑(up g * A.det) ↑(∏ i, s i) -
            ∑ i : Fin (j + 2), (-1 : ℂ_[p]) ^ (i : ℕ) •
              (L.frac (fun _ => I i) (x i) Ψ k).tmul (G.frac (I ∘ i.succAbove) (y i) Ψ k) ∈
            LinearMap.range ((D.pull D (Prod.map (U.π • ·) (U.π⁻¹ • ·))).toLinearMap - 1) := open Sh in by
  obtain ⟨F⟩ := nonempty_cfr_of_hasIntegerWeights hv hχ hk
  let E (i) : Leg χ k m I v i (x i) := ⟨y i, hx i, hy i, hxy i, (nonempty_cfr_of_hasIntegerWeights (hx i) hχ hk).some, (nonempty_cfr_of_hasIntegerWeights (hy i) hχ hk).some⟩
  have := FiniteDimensional.proper ℚ_[p] K
  choose b _ hb using fun i => (isCompact_closedBall (0 : K) 1).exists_isMaxOn (f := fun a => G.D.rad (a • y i)) (by simp)
    (continuous_pi fun l => (hy i).zeros.cont l 1).norm.continuousOn
  obtain ⟨r, r1, -, hr⟩ := exists_above one_pos fun i => max_lt (L.D.rad_lt (x i)) (G.D.rad_lt (b i • y i))
  refine ⟨fun i => qk G' k (I i), F.ψ * F.γ, F.e, F.res, mul_comm (F.ψ * F.γ) _ ▸ F.cut, _, eventually_rim_lt_radius p _ r1,
    fun ρ lt ρ' lt' w => ⟨?_, fun h s A hg hA s0 o1 o2 => ?_⟩⟩
  · obtain ⟨t, a, b⟩ : up m F.e * ∏ i, p₁ L.D G.D (qk L k (I i)) ∈ sat (annulus L.D G.D ρ ρ').N (sp fun i => up m (qk G' k (I i))) :=
      mem_sat fun Q _ _ φ a b => by
        rw [map_mul, map_prod]
        rcases cover F E hv.inj φ a b with z | ⟨i, z, -⟩
        exacts [mul_eq_zero_of_left z _, mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) z)]
    have z := mem_free₂.1 (Submonoid.mul_mem _ a.1 (Submonoid.prod_mem _ (t := .univ) fun i _ => p₁_mem (qk_ne_zero E hv.inj i)))
    rw [mul_left_comm] at b
    exact ⟨_, z.1, fun i => z.2 i trivial, b⟩
  have hρ : rr p (lft ρ') 0 = rr p (lft ρ) 0 ^ p ^ U.f := by
    rw [rr, rr, ← Real.rpow_mul_natCast p.cast_nonneg]; congr 1; simp [lft, w, mul_comm]
  set C := LinearMap.range (((L.D.prod G.D).pull (L.D.prod G.D) (Prod.map (U.π • ·) (U.π⁻¹ • ·))).toLinearMap - 1)
  have key (i) := climb (ρ := lft ρ) (x := x i) hL (fun x => ∃ E' : Leg χ k m I v i x, (∀ a : K, ‖a‖ ≤ 1 → G.D.rad (a • E'.y) ≤ r) ∧ E'.cls - (E i).cls ∈ C)
    (fun x ⟨E₁, h1, h2⟩ => by
      obtain ⟨E₂, e1, e2⟩ := E₁.shift hχ hk U.ne
      refine ⟨E₂, fun a h => ?_, ?_⟩
      · rw [e1, smul_smul]; exact h1 _ (by rw [norm_mul]; exact mul_le_one₀ h (norm_nonneg _) U.lt.le)
      · rw [← sub_add_sub_cancel _ E₁.cls, ← e2]; exact C.add_mem ⟨E₁.cls, rfl⟩ h2)
    ⟨E i, fun a h => le_trans (hb i (mem_closedBall_zero_iff.2 h)) (max_le_iff.1 (hr i)).2, by simp⟩
    (fun z => by simpa using (hx i).zeros.inj (a₁ := 0) (a₂ := 1) (by simp [z])) ((max_le_iff.1 (hr i)).1.trans_lt (lt _))
  choose x' key lo hi using key
  choose E' small cls using key
  have e := residue F E' hv.inj hL hu hρ (fun i => hρ ▸ lo i) hi r1 lt lt' (fun i a h => small i a h.le) (h := h) (s := s) (A := A)
    (by rwa [mul_comm]) (funext fun i => (hA i).symm) (Fin.cases (mem_free₂.2 ⟨s0 _, fun l _ => o1 _ l l.succ_ne_zero.symm⟩)
      fun i => ⟨mem_free₂.2 ⟨s0 _, fun l h => o1 _ l fun e => h (Fin.succ_injective _ e).symm⟩, s0 _, o2 i⟩)
  dsimp only [annulus, torus, up] at e
  rw [e, ← Finset.sum_sub_distrib]
  exact C.sum_mem fun i _ => by rw [← smul_sub]; exact C.smul_mem _ (cls i)

end ArtinSoluble.C.Rec.Mul
