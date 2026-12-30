import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.SmallSubgroup.ChartAutomorphisms

namespace AbsoluteGrothendieck.CurvePlaceCharts
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences Polynomial Filter Topology
open AbsoluteGrothendieck.GoodReductionLogForms (Val Tr)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
noncomputable section
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]

theorem small_subgroup_of_charts_of_reflection (X : Cv C) (hE : PlaceIsSimplePointOfPlaneModel X) (hN : ExistsNonspecialDivisor X) (hC : PlaceChartsExist X) (hR : NonspecialDivisorReflection X)
    (hG : GroupProperty) : CoreStatement₂ X := by
  classical
  intro l I u y hl hI hgd
  obtain ⟨g, hg⟩ : ∃ g : ℕ, IsRiemannGenus C X.F g := ⟨_, FunctionFieldAdelesRiemannRoch.isRiemannGenus_genus⟩
  have hex : ∀ Z : Place C X.F, ∃ u' y' : X.F, Gd Z u' y' ∧ (Z ∈ I → u' = u Z ∧ y' = y Z) := by
    intro Z
    by_cases hZ : Z ∈ I
    · exact ⟨_, _, hgd Z hZ, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨u', y', h⟩ := hE Z
      exact ⟨u', y', h, fun h => absurd h hZ⟩
  choose u' y' hgd' huy using hex
  choose p h0 hp using fun Z : Place C X.F => hC Z _ _ (hgd' Z)
  obtain ⟨B, b1, b2, b3⟩ := hN g I hg hI
  obtain ⟨B₁, c1, c2, c3⟩ := hN g _ hg (hI.diff (Set.finite_range B))
  obtain ⟨B₂, d1, d2, d3⟩ := hN g _ hg ((hI.diff (Set.finite_range B)).diff (Set.finite_range B₁))
  have n1 : ∀ i j : Fin g, B₁ i ≠ B j := fun i j h => (c2 i).2 ⟨j, h.symm⟩
  have n2 : ∀ i j : Fin g, B₂ i ≠ B j := fun i j h => (d2 i).1.2 ⟨j, h.symm⟩
  have n3 : ∀ i j : Fin g, B₁ i ≠ B₂ j := fun i j h => (d2 j).2 ⟨i, h⟩
  obtain ⟨R₁, r1⟩ := co_refl hR hg h0 hp b1 c1 (fun i j => (n1 j i).symm) c3
  obtain ⟨R₂, r2⟩ := co_refl hR hg h0 hp b1 d1 (fun i j => (n2 j i).symm) d3
  obtain ⟨R, r3⟩ := co_refl hR hg h0 hp c1 b1 n1 b3
  obtain ⟨β, r4⟩ := co_refl hR hg h0 hp (ZA := Sum.elim B₁ B₂) (c1.sumElim d1 n3) b1
    (by rintro (i | i) j; exacts [n1 i j, n2 i j]) b3
  have e4 : (cs fun i : Fin g ⊕ Fin g => p (Sum.elim B₁ B₂ i)) = fun z : Fin g ⊕ Fin g → C =>
      cs (fun i => p (B₁ i)) (fun i => z (Sum.inl i)) + cs (fun i => p (B₂ i)) (fun i => z (Sum.inr i)) := by
    funext z
    rw [← co_cs_sum]; congr 1
    funext i; cases i <;> rfl
  rw [e4] at r4
  have hU := co_abs hG hl (co_cs_zero _) r1 r2 r3 r4
  have hT := eventually_forall_norm_le_of_eventually_nhds_zero (eventually_all.2 fun i : Fin g => co_tr (hp (B i)))
  obtain ⟨r, ⟨U, U1, U2, U3⟩, hT, hr⟩ := (hU.and (hT.and self_mem_nhdsWithin)).exists
  have hr : 0 < r := hr
  have hmem : ∀ a : Fin g → C, ‖a‖ ≤ r → cs (fun i => p (B i)) a ∈ U := fun a ha => by
    rw [← SetLike.mem_coe, U1]; exact ⟨a, mem_closedBall_zero_iff.2 ha, rfl⟩
  have hev : ∀ᶠ a : Fin g → C in 𝓝 0, cs (fun i => p (B i)) a ∈ U := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : Fin g → C) hr] with a ha
    exact hmem a (mem_closedBall_zero_iff.1 ha)
  refine ⟨Finset.univ.image B, U, ?_, U2, U3, ?_, ?_⟩
  · intro Z hZ
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hZ
    exact b2 i
  · intro τ σ hs hτ hfix x hx
    rw [← SetLike.mem_coe, U1] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le] at ha
    have key : ∀ (i : Fin g) (b : C), ‖b‖ ≤ r → Tr σ (p (B i) b) (p (B i) (τ b)) := by
      intro i b hb
      obtain ⟨f1, f2⟩ := hfix (B i) (Finset.mem_image_of_mem B (Finset.mem_univ i))
      obtain ⟨f3, f4⟩ := huy _ (b2 i)
      exact hT b hb i τ σ hs hτ (by rw [f3, f1]) (by rw [f4, f2])
    have e : aJ σ (cs (fun i => p (B i)) a) = cs (fun i => p (B i)) fun i => τ (a i) := by
      unfold cs
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => placeDifferenceClass_of_semi hs (key i _ (ha i)) ?_
      simpa using key i 0 (by simpa using hr.le)
    rw [e]
    exact hmem _ ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => by rw [hτ]; exact ha i)
  · intro 𝓕 W Z hW
    obtain ⟨a, a1, a2⟩ := exists_tendsto_chart_of_cvg (hp Z) (W := W) (𝓕 := 𝓕) (by rwa [h0])
    have key : ∀ᶠ b : C in 𝓝 0, cl (p Z b) (p Z 0) ∈ U := by
      by_cases hZ : ∃ i : Fin g, B i = Z
      · obtain ⟨i, rfl⟩ := hZ
        have t : Tendsto (fun b : C => (Pi.single i b : Fin g → C)) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_single (A := fun _ : Fin g => C) i).tendsto 0
        refine (t.eventually hev).mono fun b hb => ?_
        rwa [co_cs_single] at hb
      · obtain ⟨γ, r5⟩ := co_refl hR hg h0 hp (ZA := fun _ : Unit => Z) (fun _ _ _ => rfl) b1
          (fun _ j h => hZ ⟨j, h.symm⟩) b3
        have t : Tendsto (fun b : C => fun _ : Unit => b) (𝓝 0) (𝓝 0) :=
          (continuous_pi fun _ => continuous_id).tendsto (0 : C)
        filter_upwards [t.eventually (co_ev r5), ((co_tend r5).comp t).eventually hev] with b k1 k2
        have k3 := U.neg_mem k2
        rw [Function.comp_apply, ← eq_neg_of_add_eq_zero_left k1] at k3
        simpa [cs] using k3
    filter_upwards [a2, a1.eventually key] with n e1 e2
    rw [e1]; rwa [h0] at e2

end
end AbsoluteGrothendieck.CurvePlaceCharts
