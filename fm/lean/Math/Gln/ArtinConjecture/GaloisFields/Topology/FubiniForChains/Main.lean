import Gln.ArtinConjecture.GaloisFields.Topology.FubiniForChains.SingleDoubleCoset
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.LabelFubiniReduction
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble ArtinGaloisProofs.DoubleCosetFubini

theorem fubiniLabelOfCoverTranslation_holds : FubiniLabelOfCoverTranslation := by
  unfold FubiniLabelOfCoverTranslation LabelledChainFubini
  intro hCv hTr hLab hSF K _ _ N X X' o o' c c' ch ch' L L' hΦ ho hX hX' hP hP' h h' W W' hW hW' A _ cc hcob hsp
    hinv hsupp
  obtain ⟨C, hC, hCs⟩ := hsupp
  let c₀ : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A := fun t a a'' => cc t (a * h) (a'' * h')
  let φ : (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A) →+ (FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A) :=
    AddMonoidHom.mk' (fun F a a'' => F (a * h) (a'' * h')) fun _ _ => rfl
  have hcob0 : ArtinSoluble.Z.K.cob c₀ = 0 := by
    funext s
    have h1 := cob_map φ cc s
    rw [hcob, Pi.zero_apply, map_zero] at h1
    exact h1
  have hsp0 : ∀ t, ¬ ArtinSoluble.L.Op.Spans t → c₀ t = 0 := by
    intro t ht; funext a a''; simp [c₀, hsp t ht]
  have hWu : ∀ u ∈ X.U, h⁻¹ * u * h ∈ W := by
    intro u hu; rw [hW]; rw [show h * (h⁻¹ * u * h) * h⁻¹ = u by group]; exact hu
  have hWu' : ∀ u ∈ X'.U, h'⁻¹ * u * h' ∈ W' := by
    intro u hu; rw [hW']; rw [show h' * (h'⁻¹ * u * h') * h'⁻¹ = u by group]; exact hu
  have hinv0 : ∀ γ t a a', ∀ u ∈ X.U, ∀ u' ∈ X'.U,
      c₀ (t.map (γ * ·)) (iK K N γ * a * u) (iK K N γ * a' * u') = c₀ t a a' := by
    intro γ t a a' u hu u' hu'
    show cc _ (iK K N γ * a * u * h) (iK K N γ * a' * u' * h') = cc t (a * h) (a' * h')
    rw [show iK K N γ * a * u * h = iK K N γ * (a * h) * (h⁻¹ * u * h) by group,
      show iK K N γ * a' * u' * h' = iK K N γ * (a' * h') * (h'⁻¹ * u' * h') by group]
    exact hinv γ t _ _ _ (hWu u hu) _ (hWu' u' hu')
  have hR : ∀ t a a', ∀ u ∈ W, ∀ u' ∈ W', cc t (a * u) (a' * u') = cc t a a' := by
    intro t a a' u hu u' hu'
    simpa using hinv 1 t a a' u hu u' hu'
  have hR0 : ∀ t a a', ∀ u ∈ X.U, ∀ u' ∈ X'.U, c₀ t (a * u) (a' * u') = c₀ t a a' := by
    intro t a a' u hu u' hu'
    simpa using hinv0 1 t a a' u hu u' hu'
  obtain ⟨C₀, hC₀, hs0⟩ : ∃ C₀ : Set (FiniteAdelicGeneralLinear₂ K N), IsCompact C₀ ∧ ∀ t a a', c₀ t a a' ≠ 0 → a⁻¹ * a' ∈ C₀ := by
    refine ⟨(fun g => h * g * h'⁻¹) '' C, hC.image ((continuous_const.mul continuous_id).mul continuous_const), ?_⟩
    intro t a a' hne
    refine ⟨(a * h)⁻¹ * (a' * h'), hCs t _ _ hne, ?_⟩
    show h * ((a * h)⁻¹ * (a' * h')) * h'⁻¹ = a⁻¹ * a'
    group
  have hTf := finite_doubleCoset_image_of_isCompact X.U X'.U X'.opn hC₀
  obtain ⟨T, hmemT⟩ : ∃ T : Finset (Quotient (doubleCosetSetoid₃ X.U X'.U)), ∀ g ∈ C₀, Quotient.mk (doubleCosetSetoid₃ X.U X'.U) g ∈ T :=
    ⟨hTf.toFinset, fun g hg => hTf.mem_toFinset.2 ⟨g, hg, rfl⟩⟩
  have hL : ∀ t a, (∑ᶠ a' : FiniteAdelicGeneralLinear₂ K N ⧸ W', cc t (a * h) a'.out) =
      ∑ q ∈ T, ∑ᶠ z : FiniteAdelicGeneralLinear₂ K N ⧸ ConjugateIntersectionLevel X.U X'.U q.out, if a⁻¹ * z.out ∈ X.U then c₀ t z.out (z.out * q.out) else 0 := by
    intro t a
    rw [reindex X'.U W' h' hW' (fun y => cc t (a * h) y) (fun y w hw => by simpa using hR t (a * h) y 1 W.one_mem w hw)]
    refine decomp X.U X'.U T (fun q => q.out) a (c₀ t) (fun y y' u hu => by simpa using hR0 t y y' u hu 1 X'.U.one_mem)
      (fun y y' u hu => by simpa using hR0 t y y' 1 X.U.one_mem u hu)
      (fun i _ j _ hij u hu u' hu' => mul_out_mul_ne_out_of_ne _ _ i j hij u hu u' hu') ?_
      (fin_supp X'.U X'.opn hC₀ (c₀ t a) a fun y hy => hs0 t a y hy)
    intro y hy
    obtain ⟨u, hu, u', hu', he⟩ := exists_eq_mul_doubleCoset_out_mul₂ X.U X'.U (a⁻¹ * y)
    exact ⟨_, hmemT _ (hs0 t a y hy), u, hu, u', hu', he⟩
  have hR' : ∀ t a', (∑ᶠ a : FiniteAdelicGeneralLinear₂ K N ⧸ W, cc t a.out (a' * h')) =
      ∑ q ∈ T, ∑ᶠ z : FiniteAdelicGeneralLinear₂ K N ⧸ ConjugateIntersectionLevel X'.U X.U q.out⁻¹, if a'⁻¹ * z.out ∈ X'.U then c₀ t (z.out * q.out⁻¹) z.out else 0 := by
    intro t a'
    rw [reindex X.U W h hW (fun y => cc t y (a' * h')) (fun y w hw => by simpa using hR t y (a' * h') w hw 1 W'.one_mem)]
    refine decomp X'.U X.U T (fun q => q.out⁻¹) a' (fun y y' => c₀ t y' y)
      (fun y y' u hu => by simpa using hR0 t y' y 1 X.U.one_mem u hu)
      (fun y y' u hu => by simpa using hR0 t y' y u hu 1 X'.U.one_mem)
      (fun i _ j _ hij u hu u' hu' => mul_out_inv_mul_ne_out_inv_of_ne _ _ i j hij u hu u' hu') ?_
      (fin_supp X.U X.opn hC₀.inv (fun y => c₀ t y a') a' fun y hy => by
        show (a'⁻¹ * y)⁻¹ ∈ C₀
        rw [show (a'⁻¹ * y)⁻¹ = y⁻¹ * a' by group]; exact hs0 t y a' hy)
    intro y hy
    obtain ⟨u, hu, u', hu', he⟩ := exists_eq_mul_doubleCoset_out_mul₂ X.U X'.U (y⁻¹ * a')
    have he' : (y⁻¹ * a')⁻¹ = (u * (Quotient.mk (doubleCosetSetoid₃ X.U X'.U) (y⁻¹ * a')).out * u')⁻¹ := congrArg (·⁻¹) he
    refine ⟨_, hmemT _ (hs0 t y a' hy), u'⁻¹, X'.U.inv_mem hu', u⁻¹, X.U.inv_mem hu, ?_⟩
    rw [show a'⁻¹ * y = (y⁻¹ * a')⁻¹ by group, he']; group
  rw [integ_translate_chain, integ_translate_chain]
  have e1 : (ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) fun t a => ∑ᶠ a' : FiniteAdelicGeneralLinear₂ K N ⧸ W', cc t (a * h) a'.out) =
      ∑ q ∈ T, ArtinSoluble.L.Op.integ (labelSimplexChain X L ch) fun t a =>
        ∑ᶠ z : FiniteAdelicGeneralLinear₂ K N ⧸ ConjugateIntersectionLevel X.U X'.U q.out, if a⁻¹ * z.out ∈ X.U then c₀ t z.out (z.out * q.out) else 0 := by
    rw [← integ_sum]; congr 1; funext t a; exact hL t a
  have e2 : (ArtinSoluble.L.Op.integ (labelSimplexChain X' L' ch') fun t a' => ∑ᶠ a : FiniteAdelicGeneralLinear₂ K N ⧸ W, cc t a.out (a' * h')) =
      ∑ q ∈ T, ArtinSoluble.L.Op.integ (labelSimplexChain X' L' ch') fun t a' =>
        ∑ᶠ z : FiniteAdelicGeneralLinear₂ K N ⧸ ConjugateIntersectionLevel X'.U X.U q.out⁻¹, if a'⁻¹ * z.out ∈ X'.U then c₀ t (z.out * q.out⁻¹) z.out else 0 := by
    rw [← integ_sum]; congr 1; funext t a'; exact hR' t a'
  rw [e1, e2]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact per_b hCv hTr hLab hSF X X' o o' c c' ch ch' L L' hΦ ho hX hX' hP hP' A c₀ hcob0 hsp0 hinv0 q.out

end ArtinGalois.LabelFubiniReduction
