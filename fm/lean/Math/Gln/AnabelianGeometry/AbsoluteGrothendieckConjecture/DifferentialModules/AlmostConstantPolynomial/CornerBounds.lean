import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.AlmostConstantElements

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ} {r m : ℕ}
variable (S : Fam CC μ0 r m) {Γ : Finset CC} {x l : CC} {lam e : ℝ} {a : Fin m → ℕ} {n' : ℕ}

theorem con_low_top (C : discScaleHypotheses μ0 r Γ x l lam e) (hs : S.Stage Γ lam a n')
    (PR : Polynomial (T1 (S.dk (con_z0 n') (con_z0_a n')).K))
    (hcp : (S.pt (con_z0 n')).IsGrowthSpaceCharPoly x lam l (PR.map (S.dk (con_z0 n') (con_z0_a n')).ι))
    (k : ℕ) (ε' η : ℝ) (hη1 : ε' ≤ η) (hη2 : e ≤ η) (Low : ∀ z : Ix m, (S.pt z).Ψ → Prop)
    (z' : Ix m) (hz' : z'.a = ⊤) (hn' : n' ≤ z'.n)
    (hL4 : ∃ ν : ℕ, ∀ (z : Ix m) (hz : z.a = ⊤) (hn : z'.n ≤ z.n) (f : T1 (S.dk z hz).K), ν ≤ z.n →
      Low z ((S.dk z hz).ι f) → ‖(S.td z hz z' hz' hn).φ f - algebraMap CC _ (S.ev z hz f)‖ ≤ ε')
    (N0 : ℕ) (hLV : ∀ N, N0 ≤ N → ∀ P, (S.pt (con_z0 N)).IsGrowthSpaceCharPoly x lam l P →
      Low (con_z0 N) (P.coeff k - algebraMap CC _ ((con_P0 S n' PR).coeff k))) :
    ∀ P, (S.pt z').IsGrowthSpaceCharPoly x lam l P → ‖P.coeff k - algebraMap CC _ ((con_P0 S n' PR).coeff k)‖ ≤ η := by
  obtain ⟨ν, hν⟩ := hL4
  obtain ⟨N, hνN, hN0, hzN⟩ : ∃ N : ℕ, ν ≤ N ∧ N0 ≤ N ∧ z'.n ≤ N := ⟨ν + N0 + z'.n, by omega, by omega, by omega⟩
  have hnN : n' ≤ N := hn'.trans hzN
  obtain ⟨Q, -, -, hQ, hQt⟩ := C.hEd _ (S.dk (con_z0 N) (con_z0_a N)) Γ x l lam C.lam_pos C.lam_ge
    C.lam_lt C.sep C.xΓ (hs (con_z0 N) (fun _ => le_top) hnN)
  have hlow := hLV N hN0 _ hQ
  rw [coeff_map, ← (S.dk (con_z0 N) (con_z0_a N)).embeddingAlgebraMap, ← map_sub] at hlow
  have h1 := hν (con_z0 N) (con_z0_a N) hzN _ hνN hlow
  have h2 := con_disc S C PR hcp (con_z0 N) (con_z0_a N) hnN Q hQt k
  rw [map_sub, map_sub (S.ev _ _), S.ev_const₃, Tgt.phi_algebraMap₂] at h1
  refine con_all C _ (hQt _ (S.td (con_z0 N) (con_z0_a N) z' hz' hzN)) k _ η hη2 ?_
  rw [coeff_map, ← sub_add_cancel (_ - _) (algebraMap CC _ (S.ev (con_z0 N) (con_z0_a N) (Q.coeff k) -
    (con_P0 S n' PR).coeff k))]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1.trans hη1) ?_)
  rw [norm_algebraMap']; exact h2.trans hη2

theorem con_low_step (C : discScaleHypotheses μ0 r Γ x l lam e) (hs : S.Stage Γ lam a n') (c0 : CC)
    (k : ℕ) (ε' η : ℝ) (hη1 : ε' ≤ η) (hη2 : e ≤ η) (a1 : ℕ) (Low : ∀ z : Ix m, (S.pt z).Ψ → Prop)
    (hL3 : ∀ z i hi z' (h : Adj i z z') f, z'.a i = ⊤ → Low z ((S.ed z i hi).ι f) →
      Low z' ((S.tg z i hi z' h).φ f) ∧
      ∀ z'' (h'' : Adj i z z''), (a1 : ℕ∞) ≤ z''.a i → ∀ c : CC,
        ‖(S.tg z i hi z'' h'').φ f - algebraMap CC _ c‖ ≤
          max ε' ‖(S.tg z i hi z' h).φ f - algebraMap CC _ c‖)
    (z : Ix m) (i : Fin m) (hi : z.a i ≠ ⊤) (ha : ∀ i, (a i : ℕ∞) ≤ z.a i) (hn : n' ≤ z.n)
    (hL : ∀ P, (S.pt z).IsGrowthSpaceCharPoly x lam l P → Low z (P.coeff k - algebraMap CC _ c0))
    (hb : ∀ P, (S.pt (con_top z i)).IsGrowthSpaceCharPoly x lam l P → ‖P.coeff k - algebraMap CC _ c0‖ ≤ η)
    (z'' : Ix m) (h'' : Adj i z z'') (ha1 : (a1 : ℕ∞) ≤ z''.a i) :
    ∀ P, (S.pt z'').IsGrowthSpaceCharPoly x lam l P → ‖P.coeff k - algebraMap CC _ c0‖ ≤ η := by
  obtain ⟨Q, -, -, hQ, hQt⟩ := C.hEd _ (S.ed z i hi) Γ x l lam C.lam_pos C.lam_ge
    C.lam_lt C.sep C.xΓ (hs z ha hn)
  have hlow := hL _ hQ
  rw [coeff_map, ← (S.ed z i hi).embeddingAlgebraMap, ← map_sub] at hlow
  have h3 := (hL3 z i hi (con_top z i) (con_top_adj z i) _ (con_top_a z i) hlow).2 z'' h'' ha1 0
  rw [map_zero, map_zero, sub_zero, sub_zero, map_sub, map_sub, Tgt.phi_algebraMap₂, Tgt.phi_algebraMap₂] at h3
  have hb2 := hb _ (hQt _ (S.tg z i hi (con_top z i) (con_top_adj z i)))
  rw [coeff_map] at hb2
  refine con_all C _ (hQt _ (S.tg z i hi z'' h'')) _ _ η hη2 ?_
  rw [coeff_map]
  exact h3.trans (max_le hη1 hb2)

theorem con_down (ak : Fin m → ℕ) (Bd : Ix m → Prop) (N0 : ℕ)
    (h0 : ∀ z : Ix m, z.a = ⊤ → N0 ≤ z.n → Bd z)
    (h1 : ∀ b : Fin m → ℕ, (∀ j, ak j ≤ b j) → ∃ a1 N1 : ℕ, ∀ (z : Ix m) (i : Fin m), N1 ≤ z.n →
      (∀ j, z.a j = b j ∨ z.a j = ⊤) → z.a i ≠ ⊤ → Bd (con_top z i) →
      ∀ z'' : Ix m, Adj i z z'' → (a1 : ℕ∞) ≤ z''.a i → Bd z'') :
    ∃ (a' : Fin m → ℕ) (N : ℕ), (∀ j, ak j ≤ a' j) ∧ ∀ z : Ix m, N ≤ z.n → (∀ j, z.a j = a' j) → Bd z := by
  have key : ∀ s : ℕ, s ≤ m → ∃ (a' : Fin m → ℕ) (N : ℕ), (∀ j, ak j ≤ a' j) ∧ ∀ z : Ix m, N ≤ z.n →
      (∀ j : Fin m, (j.val + s < m → z.a j = ⊤) ∧ (m ≤ j.val + s → z.a j = a' j)) → Bd z := by
    intro s
    induction s with
    | zero =>
      intro _
      exact ⟨ak, N0, fun _ => le_rfl, fun z hz h => h0 z (funext fun j => (h j).1 j.2) hz⟩
    | succ s ih =>
      intro hs
      obtain ⟨a', N, hak, hB⟩ := ih (by omega)
      let i : Fin m := ⟨m - (s + 1), by omega⟩
      have hiv : i.val = m - (s + 1) := rfl
      obtain ⟨a1, N1, hst⟩ := h1 a' hak
      refine ⟨Function.update a' i (max (a' i) a1), N + N1 + a' i, fun j => ?_, fun z'' hN hz => ?_⟩
      · by_cases hj : j = i
        · subst hj; rw [Function.update_self]; exact (hak _).trans (le_max_left _ _)
        · rw [Function.update_of_ne hj]; exact hak j
      · have hzi : z''.a i = ((max (a' i) a1 : ℕ) : ℕ∞) := by
          rw [(hz i).2 (by omega), Function.update_self]
        let z : Ix m := ⟨z''.n, Function.update z''.a i (a' i), fun j => by
          by_cases h : j = i
          · subst h; rw [Function.update_self]; right; exact Nat.cast_le.2 (by omega)
          · rw [Function.update_of_ne h]; exact z''.ok j⟩
        have hzi0 : z.a i = (a' i : ℕ∞) := Function.update_self _ _ _
        have hzj : ∀ j, j ≠ i → z.a j = z''.a j := fun j h => Function.update_of_ne h _ _
        have hzj2 : ∀ j : Fin m, j ≠ i → m ≤ j.val + (s + 1) → z.a j = a' j := fun j h h' => by
          rw [hzj j h, (hz j).2 h', Function.update_of_ne h]
        have hzn : z.n = z''.n := rfl
        refine hst z i (by omega) (fun j => ?_) (by rw [hzi0]; exact ENat.coe_ne_top _) ?_ z''
          ⟨rfl, fun j h => (hzj j h).symm, ?_⟩ ?_
        · by_cases h : j = i
          · subst h; exact Or.inl hzi0
          · rcases Nat.lt_or_ge (j.val + (s + 1)) m with h' | h'
            · right; rw [hzj j h, (hz j).1 h']
            · exact Or.inl (hzj2 j h h')
        · refine hB _ (show N ≤ z''.n by omega) (fun j => ?_)
          by_cases h : j = i
          · subst h
            exact ⟨fun _ => con_top_a z _, fun h' => by omega⟩
          · have hne : j.val ≠ i.val := fun h' => h (Fin.ext h')
            rw [(con_top_adj z i).2.1 j h]
            exact ⟨fun h' => by rw [hzj j h, (hz j).1 (by omega)], fun h' => hzj2 j h (by omega)⟩
        · rw [hzi0, hzi]; exact Nat.cast_le.2 (le_max_left _ _)
        · rw [hzi]; exact Nat.cast_le.2 (le_max_right _ _)
  obtain ⟨a', N, h, hB⟩ := key m le_rfl
  exact ⟨a', N, h, fun z hN hz => hB z hN fun j => ⟨fun h' => by omega, fun _ => hz j⟩⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
