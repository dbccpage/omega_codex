import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.CoboundarySolution
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle ArtinGalois.CyclotomicTiltDescent ArtinGaloisProofs.step178

theorem ArtinGalois.CyclotomicTiltDescent.step178_holds : ArtinGalois.CyclotomicTiltDescent.Step178 := by
  unfold ArtinGalois.CyclotomicTiltDescent.Step178
  intro hall q _
  intro z hz hp γ m hm hε hε'
  obtain ⟨hA, hb, hst⟩ := hall q
  obtain ⟨h1, h2, h3⟩ := hA z hz hp γ m hm hε hε'
  have hS : ∀ x, MemFractionalPowerSpan z x → MemFractionalPowerSpan z (σF γ x) := fun x hx => (hst z hz γ x).2 hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G k hG hk n
    simp only [Pi.sub_apply, completedCircleAction]
    exact part1_n hz hp hm h1 (hG.2 n) (hk n)
  · intro H hH
    refine ⟨fun n => quo z (rX q n) (sol z γ (H n * varpi z ^ rX q n)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k
      refine (hH.1.1 (k + 2 * q ^ (m - 1) + 2)).subset fun n hn => ?_
      simp only [Set.mem_ofPred_eq] at hn ⊢
      intro hd
      exact hn (part2_n hz hp hm h1 h2 h3 (hH.2 n) hd).1
    · intro n
      exact quotient_mem_OE hz (sol_inV' _)
    · intro n
      exact quo_inV' (sol_inV' _)
    · intro k hk
      refine ⟨fun n => (part2_n hz hp hm h1 h2 h3 (hH.2 n) (hk n)).1, fun n => ?_⟩
      simp only [Pi.sub_apply, completedCircleAction]
      exact (part2_n hz hp hm h1 h2 h3 (hH.2 n) (hk n)).2
  · intro G k hG hk n
    refine part3_n hz hp hm h1 h2 h3 hS (hG.2 n) ?_
    have := hk n
    simpa only [Pi.sub_apply, completedCircleAction] using this
  · intro FV FV' k hV hV' hk
    have key := fun n => part4_n hz hp hm h1 h2 h3 hS hb (hV.2 n) (hV'.2 n) (hV.1.2 n) (hV'.1.2 n) (hk n)
    exact ⟨fun n => (key n).1, fun n => (key n).2⟩
