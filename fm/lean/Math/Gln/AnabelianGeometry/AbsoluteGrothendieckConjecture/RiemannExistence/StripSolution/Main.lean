import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.StripSolution.Gluing

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.StripSolution
open Filter Topology AbsoluteGrothendieck.BanachHolomorphicSplitting
noncomputable section

theorem jmp_eq_jmp_castSucc_of_re_lt {M : Type} [One M] {m : ℕ} {a : Fin (m + 1) → ℂ} (ha : StrictMono fun i : Fin (m + 1) => (a i).re)
    (g : Fin (m + 1) → M) {u : ℂ} (hu : u.re < (a (Fin.last m)).re) :
    jmp a g u = jmp (fun i : Fin m => a i.castSucc) (fun i : Fin m => g i.castSucc) u := by
  have ha' : StrictMono fun i : Fin m => (a i.castSucc).re := ha.comp Fin.strictMono_castSucc
  by_cases h : ∃ i : Fin m, u.re = (a i.castSucc).re ∧ u.im < (a i.castSucc).im
  · obtain ⟨i, h1, h2⟩ := h
    rw [jump_eq_of_mem_halfLine ha.injective g h1 h2]
    exact (jump_eq_of_mem_halfLine (a := fun i : Fin m => a i.castSucc) ha'.injective (fun i : Fin m => g i.castSucc) h1 h2).symm
  · rw [jump_eq_one_of_notMem_halfLines (a := fun i : Fin m => a i.castSucc) _ (not_exists.1 h)]
    refine jump_eq_one_of_notMem_halfLines g fun i => ?_
    refine Fin.lastCases ?_ (fun j => not_exists.1 h j) i
    exact fun h' => hu.ne h'.1

theorem strip_ind (hC : CartanOrCartierStatement) (hG : GroupProperty) (hL : Loc_Cut) (E : Type) [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] (al be : ℝ) (m : ℕ) : ∀ (a : Fin m → ℂ) (P : Fin m → E),
    StrictMono (fun i : Fin m => (a i).re) → (∀ i : Fin m, al < (a i).re ∧ (a i).re < be) →
    (∀ i : Fin m, ∃ N : E, IsNormalizedLog (P i) N) → ∃ Ph : ℂ → E,
      (∀ u : ℂ, al < u.re → u.re < be → u ∉ Set.range a → SecAt (jmp a P u) Ph u ∧ IsUnit (Ph u)) ∧
      (∀ i : Fin m, BdAt Ph (a i)) ∧
      ∀ s : ℝ, al ≤ s → (∀ i : Fin m, (a i).re < s) → GG (OpenVerticalStrip s be) Ph := by
  induction m with
  | zero =>
    intro a P _ _ _
    refine ⟨fun _ => 1, fun u _ _ _ => ⟨?_, isUnit_one⟩, fun i => i.elim0, fun s _ _ => ⟨[], by simp, by simp⟩⟩
    rw [jump_eq_one_of_notMem_halfLines P fun i => i.elim0, secAt_one]
    exact analyticAt_const
  | succ m ih =>
    intro a P ha hb hN
    have ha' : StrictMono fun i : Fin m => (a i.castSucc).re := ha.comp Fin.strictMono_castSucc
    obtain ⟨Ph, p1, p2, p3⟩ := ih (fun i : Fin m => a i.castSucc) (fun i : Fin m => P i.castSucc) ha'
      (fun i => hb _) (fun i => hN _)
    obtain ⟨N, hN'⟩ := hN (Fin.last m)
    obtain ⟨d1, d2⟩ := hb (Fin.last m)
    obtain ⟨Ps, q1, q2, q3, q4⟩ := hL E _ N (a (Fin.last m)) al hN' d1
    have ev : ∀ᶠ s : ℝ in 𝓝[<] (a (Fin.last m)).re, s ∈ Set.Ioo al (a (Fin.last m)).re ∧
        ∀ i : Fin m, s ∈ Set.Ioo (a i.castSucc).re (a (Fin.last m)).re :=
      Filter.Eventually.and (Ioo_mem_nhdsLT d1)
        (Filter.eventually_all.2 fun i => Ioo_mem_nhdsLT (ha (Fin.castSucc_lt_last i)))
    obtain ⟨s, ⟨s1, s2⟩, s3⟩ := ev.exists
    obtain ⟨F, c, c', c1, c2, c3, n1, n2, n3⟩ := glue hC hG s1.le s2 d2 (p3 s s1.le fun i => (s3 i).1) q2 q4
    refine ⟨F, fun u u1 u2 u3 => ?_, fun i => ?_, fun r _ hr => n3 r (hr _)⟩
    · by_cases h : u.re < c'
      · obtain ⟨e1, e2⟩ := p1 u u1 u2 fun ⟨i, hi⟩ => u3 ⟨_, hi⟩
        rw [jmp_eq_jmp_castSucc_of_re_lt ha P (h.trans c3)]
        exact ⟨(n1 u u1 h).sec e1, (n1 u u1 h).unit e2⟩
      · have hc : c < u.re := by linarith [not_lt.1 h]
        have n := n2 u hc u2
        obtain ⟨e1, e2⟩ := q1 u u1 fun hi => u3 ⟨_, hi.symm⟩
        refine ⟨n.sec ?_, n.unit (q2 u)⟩
        by_cases h' : u.re = (a (Fin.last m)).re ∧ u.im < (a (Fin.last m)).im
        · rw [jump_eq_of_mem_halfLine ha.injective P h'.1 h'.2]
          exact e1 h'.1 h'.2
        · rw [jump_eq_one_of_notMem_halfLines P, secAt_one]
          · exact e2 h'
          · intro i
            refine Fin.lastCases h' (fun j hj => ?_) i
            linarith [hj.1, (s3 j).1]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · exact (n2 _ (by linarith) d2).bd q3
      · exact (n1 _ (hb _).1 (by linarith [(s3 j).1])).bd (p2 j)

theorem strip_solution_of_local_solution : BanachHolomorphicSplitting.CartanOrCartierStatement → BanachHolomorphicSplitting.GroupProperty → Loc_Cut → Strip_Cut := by
  intro hC hG hL E _ _ _ m a P al be ha hb hN
  obtain ⟨Ph, h1, h2, -⟩ := strip_ind hC hG hL E al be m a P ha hb hN
  exact ⟨Ph, h1, h2⟩

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.StripSolution
