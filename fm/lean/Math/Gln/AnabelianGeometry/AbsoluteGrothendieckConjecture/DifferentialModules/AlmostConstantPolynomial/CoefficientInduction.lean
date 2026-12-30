import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.CornerBounds

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {μ0 : ℝ} {r m : ℕ}
variable (S : Fam CC μ0 r m) {Γ : Finset CC} {x l : CC} {lam e : ℝ} {a : Fin m → ℕ} {n' : ℕ}

def almostInvariantAlmostConstant (H : Set S.G) (ε ε' : ℝ) : Prop := ∀ a : Fin m → ℕ,
    ∃ (Low : ∀ z : Ix m, (S.pt z).Ψ → Prop) (a1 n1 : ℕ),
    (∀ (z : Ix m) (hz : ∀ i, z.a i ≠ ⊤), (∀ i, z.a i = a i) → n1 ≤ z.n → ∀ (κ : CC) (f : (S.ph z hz).Ψ), κ ≠ 0 →
      ‖f‖ ≤ ‖κ‖ → (∀ σ ∈ H, ‖(S.sP z hz σ).τ f - f‖ ≤ ε * ‖κ‖) → Low z (κ⁻¹ • (S.ex z hz).j f)) ∧
    (∀ z f f', Low z f → ‖f'‖ ≤ 1 → ‖f - f'‖ ≤ ε → Low z f') ∧
    (∀ z i hi z' (h : Adj i z z') f, z'.a i = ⊤ → Low z ((S.ed z i hi).ι f) → Low z' ((S.tg z i hi z' h).φ f) ∧
      ∀ z'' (h'' : Adj i z z''), (a1 : ℕ∞) ≤ z''.a i → ∀ c : CC,
        ‖(S.tg z i hi z'' h'').φ f - algebraMap CC _ c‖ ≤ max ε' ‖(S.tg z i hi z' h).φ f - algebraMap CC _ c‖) ∧
    ∀ (z' : Ix m) (hz' : z'.a = ⊤), ∃ ν : ℕ, ∀ (z : Ix m) (hz : z.a = ⊤) (hn : z'.n ≤ z.n) f, ν ≤ z.n →
      Low z ((S.dk z hz).ι f) → ‖(S.td z hz z' hz' hn).φ f - algebraMap CC _ (S.ev z hz f)‖ ≤ ε'

def con_Cl (x l : CC) (lam : ℝ) (a : Fin m → ℕ) (n' : ℕ) (P0 : Polynomial CC) (d k : ℕ) (η : ℝ) : Prop :=
  ∃ (ak : Fin m → ℕ) (nk : ℕ), (∀ j, a j ≤ ak j) ∧ n' ≤ nk ∧ ∀ z : Ix m, (∀ i, (ak i : ℕ∞) ≤ z.a i) →
    nk ≤ z.n → ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P → ∀ j ≤ k,
      ‖P.coeff (d - j) - algebraMap CC _ (P0.coeff (d - j))‖ ≤ η

theorem con_step (C : discScaleHypotheses μ0 r Γ x l lam e) (hs : S.Stage Γ lam a n')
    (PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K)) (hm : PR.Monic)
    (hcp : (S.pt (con_z0 n')).IsGrowthSpaceCharPoly x lam l (PR.map (S.dk (con_z0 n') (con_z0_a n')).ι))
    (hP01 : ∀ k, ‖(con_P0 S n' PR).coeff k‖ ≤ 1)
    (H : Set S.G) (hv : ∀ σ ∈ H, ‖S.v σ - 1‖ ≤ e) (hx : ∀ σ ∈ H, ‖S.ac σ x / S.v σ - x‖ ≤ lam)
    (ε ε' : ℝ) (heε : e ≤ ε) (hI : almostInvariantAlmostConstant S H ε ε') (k : ℕ)
    (hk : con_Cl S x l lam a n' (con_P0 S n' PR) PR.natDegree k ε) :
    con_Cl S x l lam a n' (con_P0 S n' PR) PR.natDegree (k + 1) (max ε ε') := by
  obtain ⟨ak, nk, hak, hnk, hC⟩ := hk
  have heη : e ≤ max ε ε' := heε.trans (le_max_left _ _)
  by_cases hK : PR.natDegree < k + 1
  · refine ⟨ak, nk, hak, hnk, fun z hz hn P hP j hj => ?_⟩
    by_cases h : j ≤ k
    · exact (hC z hz hn P hP j h).trans (le_max_left _ _)
    · have e1 : PR.natDegree - j = PR.natDegree - k := by omega
      rw [e1]; exact (hC z hz hn P hP k le_rfl).trans (le_max_left _ _)
  have hK' : k + 1 ≤ PR.natDegree := by omega
  have hover : ∀ b : Fin m → ℕ, (∀ j, ak j ≤ b j) → ∀ z : Ix m, (∀ j, z.a j = b j ∨ z.a j = ⊤) →
      ∀ j, (a j : ℕ∞) ≤ z.a j := fun b hb z hz j => by
    rcases hz j with h | h
    · rw [h]; exact Nat.cast_le.2 ((hak j).trans (hb j))
    · rw [h]; exact le_top
  have hlow : ∀ b : Fin m → ℕ, (∀ j, ak j ≤ b j) → ∀ (Low : ∀ z : Ix m, (S.pt z).Ψ → Prop) (n1 : ℕ),
      (∀ (z : Ix m) (hz : ∀ i, z.a i ≠ ⊤), (∀ i, z.a i = b i) → n1 ≤ z.n →
        ∀ (κ : CC) (f : (S.ph z hz).Ψ), κ ≠ 0 → ‖f‖ ≤ ‖κ‖ →
        (∀ σ ∈ H, ‖(S.sP z hz σ).τ f - f‖ ≤ ε * ‖κ‖) → Low z (κ⁻¹ • (S.ex z hz).j f)) →
      (∀ z f f', Low z f → ‖f'‖ ≤ 1 → ‖f - f'‖ ≤ ε → Low z f') →
      (∀ (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) (z' : Ix m) (h : Adj i z z') (f : T1 (S.ed z i hi).K),
        z'.a i = ⊤ → Low z ((S.ed z i hi).ι f) → Low z' ((S.tg z i hi z' h).φ f)) →
      ∀ z : Ix m, n1 + nk + Finset.univ.sup b ≤ z.n → (∀ j, z.a j = b j ∨ z.a j = ⊤) →
      ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P → Low z (P.coeff (PR.natDegree - (k + 1)) -
        algebraMap CC _ ((con_P0 S n' PR).coeff (PR.natDegree - (k + 1)))) := by
    intro b hb Low n1 hL1 hL2 hL3 z hzn hz
    let w : Ix m := ⟨z.n, fun j => b j, fun j => Or.inr (Nat.cast_le.2 (by
      have : b j ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ j)
      omega))⟩
    have hwn : w.n = z.n := rfl
    have hwa : ∀ j, (a j : ℕ∞) ≤ w.a j := hover b hb w fun _ => Or.inl rfl
    refine con_low_face S C hs _ hP01 _ ε heε Low hL2 hL3 w z rfl hz hwa (by omega) ?_
    refine con_low_base S C hs PR hm hcp hP01 H hv hx ε heε (k + 1) hK' b n1 Low hL1 hL2 w
      (fun j => ENat.natCast_ne_top _) (fun _ => rfl) (by omega) hwa (by omega) ?_
    exact fun P hP j hj => hC w (fun i => Nat.cast_le.2 (hb i)) (by omega) P hP j (by omega)
  obtain ⟨a', N, ha', hB⟩ := con_down ak (fun z => ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P →
      ‖P.coeff (PR.natDegree - (k + 1)) -
        algebraMap CC _ ((con_P0 S n' PR).coeff (PR.natDegree - (k + 1)))‖ ≤ max ε ε') n' (by
      intro z hz hn
      obtain ⟨Low, a1, n1, hL1, hL2, hL3, hL4⟩ := hI ak
      exact con_low_top S C hs PR hcp _ ε' _ (le_max_right _ _) heη Low z hz hn (hL4 z hz)
        (n1 + nk + Finset.univ.sup ak) fun N hN => hlow ak (fun _ => le_rfl) Low n1 hL1 hL2
          (fun z i hi z' h f ht hl => (hL3 z i hi z' h f ht hl).1) (con_z0 N) hN fun _ => Or.inr rfl) (by
      intro b hb
      obtain ⟨Low, a1, n1, hL1, hL2, hL3, -⟩ := hI b
      refine ⟨a1, n1 + nk + Finset.univ.sup b, fun z i hN hz hi hB z'' h'' h1 => ?_⟩
      exact con_low_step S C hs _ _ ε' _ (le_max_right _ _) heη a1 Low hL3 z i hi (hover b hb z hz)
        (by omega) (hlow b hb Low n1 hL1 hL2
          (fun z i hi z' h f ht hl => (hL3 z i hi z' h f ht hl).1) z hN hz) hB z'' h'' h1)
  refine ⟨a', N + nk + Finset.univ.sup a', fun j => (hak j).trans (ha' j), by omega,
    fun z hz hn P hP j hj => ?_⟩
  by_cases h : j ≤ k
  · exact (hC z (fun i => (Nat.cast_le.2 (ha' i)).trans (hz i)) (by omega) P hP j h).trans
      (le_max_left _ _)
  · obtain rfl : j = k + 1 := by omega
    let w : Ix m := ⟨z.n, fun j => a' j, fun j => Or.inr (Nat.cast_le.2 (by
      have : a' j ≤ Finset.univ.sup a' := Finset.le_sup (Finset.mem_univ j)
      omega))⟩
    have hwn : w.n = z.n := rfl
    exact con_up S C hs _ _ _ heη w z (hover a' ha' w fun _ => Or.inl rfl) (by omega) rfl hz
      (hB w (by omega) fun _ => rfl) P hP

end
end AbsoluteGrothendieck.DifferentialModuleFamily
