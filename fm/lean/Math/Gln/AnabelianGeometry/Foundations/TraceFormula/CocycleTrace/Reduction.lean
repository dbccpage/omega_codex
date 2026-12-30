import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.Part01
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.FiniteImageExtension
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR LocalFrobenius ComapCoprimePartFixed Corestriction₂ CocycleTracePart01
theorem cocycleTrace_implication_holds : InvariantsImplication := by
  intro hI h1 hL t1 t2 t3 t5 t6 l p _ ka K _ _ _ hB H Z d f hH hZ hV hR
  have self : ∀ F ∈ H, ∀ n, 1 ≤ n → IsFrobeniusPowerOnConstants p F n → IsUnramifiedNormalTower p H H Z f F n := fun F hF n hn hp =>
    ⟨hH, le_rfl, fun g hg h hh => H.mul_mem (H.mul_mem hg hh) (H.inv_mem hg), fun _ h => h.1, hZ, hR, hF, hn, hp⟩
  have key : ∀ F ∈ H, ∀ n, 1 ≤ n → IsFrobeniusPowerOnConstants p F n → LefschetzTraceFormula p H Z f F n := fun F hF n hn hp => by
    obtain ⟨⟨P, f', hP⟩, -⟩ := hL l p ka K hB H Z d f hH hR
    refine lefschetzFormula_of_conj P ?_
    have hR' := isEllAdicRepUnramifiedOff_conj P hR
    obtain ⟨H₁, a1, a2, a3, a4, a5⟩ := exh hH hR' fun g hg i j => by
      have := FiniteImageExtension.ob (f' g i j)
      simp only [← hP g hg]; exact this
    generalize (fun g => P.val * f g * P⁻¹.val) = φ at hR' a5
    have hT : IsUnramifiedNormalTower p H H₁ Z φ F n := ⟨a1, a2, a3, a4, hZ, hR', hF, hn, hp⟩
    obtain ⟨t, b1, b2, b3⟩ := (hI l p ka K hB).exists_subset_ncard_eq 3
    have c3 : 3 ≤ {o : PlaceOrbitQuotient (GeometricGaloisSubgroup₇ p H₁) | o.out ≠ ⊤ ∧ below o.out ∈ Z ∪ t}.ncard := by
      have g := finite_geometric_places_above h1 hB a1 (hZ.union b2)
      refine b3 ▸ (Set.ncard_le_ncard (fun V hV => ?_) (g.image fun o => below o.out)).trans (Set.ncard_image_le g)
      obtain ⟨v, s, rfl⟩ := b1 hV
      obtain ⟨a, -, e⟩ := (mk_eq (s := s) (mk (GeometricGaloisSubgroup₇ p H₁) s)).1 rfl
      have e' : below (mk (GeometricGaloisSubgroup₇ p H₁) s).out = below s := by rw [← e, below_act]
      exact ⟨_, ⟨fun k => v (by rw [← e', k]; rfl), e' ▸ Or.inr hV⟩, e'⟩
    have L : ∀ F, IsUnramifiedNormalTower p H H₁ Z φ F n → LefschetzTraceFormula p H₁ Z φ F n := fun F hT => t6 l p ka K hB H H₁ Z d φ F n hT a5 hV _ Set.subset_union_left (hZ.union b2)
      (t1 l p ka K hB H H₁ _ d φ F n (isUnramifiedNormalTower_mono hT Set.subset_union_left (hZ.union b2)) a5 c3)
    obtain ⟨c1, c2⟩ := t5 l p ka K hB H H₁ Z d φ F n hT (L F hT).1
    refine ⟨c1, fun T hT' => ?_⟩
    choose T₁ hT₁ using fun q : GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H) => ex_tt (isUnramifiedNormalTower_mul_of_geometric hT q.out.2)
    have := geometricSubgroup_quotient_finite hT
    have := Fintype.ofFinite (GeometricGaloisSubgroup₇ p H ⧸ (GeometricGaloisSubgroup₇ p H₁).subgroupOf (GeometricGaloisSubgroup₇ p H))
    have m0 : ((GeometricGaloisSubgroup₇ p H₁).relIndex (GeometricGaloisSubgroup₇ p H) : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    refine mul_left_cancel₀ m0 ?_
    rw [t3 l p ka K hB H H₁ Z d φ F n hT, mul_left_comm, c2 T T₁ hT' hT₁, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => (L _ (isUnramifiedNormalTower_mul_of_geometric hT q.out.2)).2 _ (hT₁ q)
  refine ⟨?_, fun F hF n r hn hp hr => ?_⟩
  · obtain ⟨r, F, hC⟩ := cs hB hH
    exact (key F hC.2.2.2.1 r hC.1 (by simpa using hC.2.2.2.2.1 1)).1
  obtain ⟨⟨T, hT⟩, e⟩ := t2 l p ka K hB H H Z d f F n (self F hF n hn hp)
  exact ⟨T, hT, by rw [e r hr, (key F hF n hn hp).2 T hT, mul_assoc]⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
