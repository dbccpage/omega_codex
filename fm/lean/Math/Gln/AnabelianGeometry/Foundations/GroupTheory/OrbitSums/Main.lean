import Gln.AnabelianGeometry.Foundations.GroupTheory.OrbitSums.Fibers
noncomputable section
open Classical MulAction
namespace PadicSections.G.FunctionFieldLanglands.OrbitSumCombinatorics

theorem groupoid_sum_holds : OrbitSumFubini := by
  intro Γ X Y Om _ _ _ _ _ p f hp hf
  obtain ⟨⟨hinv, T, hT⟩, hfin⟩ := hf
  obtain ⟨R, hR1, hR2⟩ := exists_finset_orbit_representatives (G := Γ) f T hT
  have hgs : gs Γ f = ∑ r ∈ R, f r / (Nat.card (stabilizer Γ r) : Om) := by
    unfold gs
    refine finsum_orbit_eq_sum_representatives (G := Γ) (fun x => f x / (Nat.card (stabilizer Γ x) : Om)) ?_ R hR1 ?_
    · intro γ x
      rw [hinv, card_stabilizer_smul₂]
    · intro x hx
      exact hR2 x (fun h => hx (by simp [h]))
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨⟨fiber_indicator_stabilizer_smul p f hp hinv y, ?_⟩, ?_⟩
    · refine ⟨T.image (fun t => if h : ∃ γ : Γ, γ • p t = y then h.choose • t else t), fun x hx => ?_⟩
      have hpx : p x = y := by
        by_contra hn
        exact hx (Set.indicator_of_notMem (s := {x | p x = y}) hn f)
      have hfx : f x ≠ 0 := by rwa [Set.indicator_of_mem (s := {x | p x = y}) hpx] at hx
      obtain ⟨γ, hγ⟩ := hT x hfx
      have ex : ∃ δ : Γ, δ • p (γ • x) = y := ⟨γ⁻¹, by rw [hp, inv_smul_smul, hpx]⟩
      have key : (if h : ∃ δ : Γ, δ • p (γ • x) = y then h.choose • (γ • x) else γ • x)
          = ex.choose • (γ • x) := dif_pos ex
      have hmem : ex.choose * γ ∈ stabilizer Γ y := by
        have e : γ • y = p (γ • x) := by rw [hp, hpx]
        rw [mem_stabilizer_iff, mul_smul, e]
        exact ex.choose_spec
      refine ⟨⟨ex.choose * γ, hmem⟩, ?_⟩
      rw [Subgroup.smul_def]
      show (ex.choose * γ) • x ∈ _
      rw [mul_smul, ← key]
      exact Finset.mem_image_of_mem _ hγ
    · intro x hx
      have hpx : p x = y := by
        by_contra hn
        exact hx (Set.indicator_of_notMem (s := {x | p x = y}) hn f)
      have hfx : f x ≠ 0 := by rwa [Set.indicator_of_mem (s := {x | p x = y}) hpx] at hx
      haveI := hfin x hfx
      exact Finite.of_injective (fun s : stabilizer (stabilizer Γ y) x =>
        (⟨(s.1 : Γ), mem_stabilizer_iff.2 (mem_stabilizer_iff.1 s.2)⟩ : stabilizer Γ x))
        (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : stabilizer Γ x => (z : Γ)) h)))
  · rw [hgs, finsum_eq_sum_of_support_subset
      (s := R.image fun r => (Quotient.mk _ (p r) : orbitRel.Quotient Γ Y))]
    · simp only [orbitSum_fiber_indicator_eq_sum_filter p f hp hinv R hR1 hR2]
      exact (Finset.sum_fiberwise_of_maps_to (fun r hr => Finset.mem_image_of_mem _ hr) _).symm
    · intro O hO
      rw [Function.mem_support, orbitSum_fiber_indicator_eq_sum_filter p f hp hinv R hR1 hR2] at hO
      obtain ⟨r, hr, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hO
      rw [Finset.mem_filter] at hr
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨r, hr.1, hr.2⟩)
  · intro hΓ
    haveI := Fintype.ofFinite Γ
    rw [hgs]
    let orb : X → Finset X := fun r => Finset.univ.image fun γ : Γ => γ • r
    have horb : ∀ r, (orb r : Set X) = orbit Γ r := by
      intro r
      ext z
      simp [orb, mem_orbit_iff]
    rw [finsum_eq_sum_of_support_subset (s := R.biUnion orb)]
    · rw [Finset.sum_biUnion]
      · rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        have e1 : ∑ x ∈ orb r, f x = (orb r).card * f r := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [orb, Finset.mem_image] at hx
          obtain ⟨γ, -, rfl⟩ := hx
          exact hinv γ r
        rw [e1]
        have e2 : Nat.card Γ = Nat.card (stabilizer Γ r) * (orb r).card := by
          rw [← Subgroup.card_mul_index (stabilizer Γ r), MulAction.index_stabilizer, ← horb,
            Set.ncard_coe_finset]
        have h3 : (Nat.card (stabilizer Γ r) : Om) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
        have h4 : ((orb r).card : Om) ≠ 0 := by
          refine Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨r, ?_⟩).ne'
          simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨1, one_smul _ _⟩
        rw [e2]
        push_cast
        field_simp
      · intro r1 h1 r2 h2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro z hz1 hz2
        simp only [orb, Finset.mem_image, Finset.mem_univ, true_and] at hz1 hz2
        obtain ⟨a, rfl⟩ := hz1
        obtain ⟨b, hb⟩ := hz2
        exact hne (hR1 r1 h1 r2 h2 (b⁻¹ * a) (by rw [mul_smul, ← hb, inv_smul_smul]))
    · intro x hx
      obtain ⟨γ, hγ⟩ := hR2 x hx
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨_, hγ, ?_⟩
      simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨γ⁻¹, inv_smul_smul γ x⟩
