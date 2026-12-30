import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.InducedSystems
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticExtensions

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open GeneralLinearForms.Descent (degs allFieldsUnramifiedCharacterRules_holds was unr fl)
open Module (finrank)

theorem s_stages : St_stages := fun k K _ _ _ _ _ => (InducedSystems.towerTransitivity_holds ℚ k K).2.2

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] {α : Sys K} {γ : Sys k} {n : ℕ}
theorem over_of {P : Finset (Pl ℚ)} {S : Finset (Pl k)} {S' : Finset (Pl K)} (o : Over P S) (o' : Over P S') : Over S S' := fun w => by
  rw [o' w, o, under_under]
theorem proj {v : Pl k} (h : ∀ z ∈ γ v, ‖z‖ = 1) : ind K (tn α (res K γ)) v = tn (ind K α) γ v :=
  (s_InducedParameters_St_prj k K v α).1 γ fun c => by simpa using h 0 c
theorem res_card {w : Pl K} (h : (γ (w.under (𝓞 k))).card = n ∧ ∀ z ∈ γ (w.under (𝓞 k)), ‖z‖ = 1) : (res K γ w).card = n ∧ ∀ z ∈ res K γ w, ‖z‖ = 1 :=
  ⟨by simpa [res] using h.1, fun z hz => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, h.2 y hy, one_pow]⟩
variable (k K) in
theorem card_ind : ∃ S : Finset (Pl k), ∀ v ∉ S, ∀ (n : ℕ) (α : Sys K), (∀ w, w.under (𝓞 k) = v → (α w).card = n ∧ ∀ z ∈ α w, ‖z‖ = 1) →
    (ind K α v).card = finrank k K * n ∧ ∀ z ∈ ind K α v, ‖z‖ = 1 := by
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement k (discr K : 𝓞 k) (Int.cast_ne_zero.2 (discr_ne_zero K))
  refine ⟨S, fun v hv n α h => ⟨((s_InducedParameters_St_prj k K v α).2.2.2.2 n fun w hw => (h w hw).1).2.2 fun c => hv ((hS v).2 c), fun z hz => ?_⟩⟩
  obtain ⟨T, hT, -, -, e⟩ := s_GodementJacquet_St_fib k K v
  rw [show ind K α v = _ from e α] at hz
  obtain ⟨w, hw, hz⟩ := Multiset.mem_sum.1 hz
  obtain ⟨y, hy, hz⟩ := Multiset.mem_bind.1 hz
  have f := ((numberFieldPlaces_aux_holds k K).2.2 w).1
  have := (h w ((hT w).1 hw)).2 y hy
  rwa [← (Polynomial.mem_nthRoots f).1 hz, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) f.ne'] at this

variable (k K)
theorem s_down : St_down k K := by
  rintro cr st ⟨⟨S₁, e, h1, h2⟩, -⟩ ⟨u, P₀, li⟩ f S₀ b hf
  have hb : IsCuspidalSystemOfRank S₀ f.n b := ⟨f, rfl, hf⟩
  have r : 0 < finrank k K := Module.finrank_pos
  obtain ⟨T, hT⟩ := card_ind k K
  refine (was k).toI _ (cr k K f.n (finrank k K) (ind K b) (ind K (ch 1)) b S₁ S₀ u r ((ev_notMem (T ∪ S₀.image (·.under (𝓞 k)))).mono fun v h => ?_) hb
    ⟨finrank k K, fun i => ch (e ^ i.val), fun _ => 1, ⟨fun i => h1 i, fun v hv => (h2 v hv).trans (Finset.sum_range _)⟩, fun _ => one_pos, by simp⟩
    fun m hm => ⟨m, P₀, fun P s S S' o o' τ hτ => ⟨res K τ, (li P s S S' o o' m (by omega) τ hτ).big (by nlinarith), fun p hp => ?_⟩⟩)
  · rw [mul_comm]
    exact hT v (fun c => h (by simp [c])) _ b fun w hw => hb.card w fun c => h (Finset.mem_union_right _ (Finset.mem_image.2 ⟨w, c, hw⟩))
  · have key := fun β : Sys K => (congrFun (st k K _) p).symm.trans (ind_at o (fun v hv => proj (α := β) (hτ.2.1.card v hv).2) p hp)
    exact ⟨(congrArg (inductionToRat · p) (one_tensorSystem _).symm).trans (key _), key b⟩

theorem s_up : St_up k K := by
  rintro cr st ⟨χ, P₀, hχ, H⟩ f ef
  obtain ⟨S₀, c, hf, -⟩ := (was k).eig (fl k) f ef
  have hc : IsCuspidalSystemOfRank S₀ f.n c := ⟨f, rfl, hf⟩
  have off := ev_up (K := K) (ev_notMem S₀)
  have r : 0 < finrank k K := Module.finrank_pos
  have n := (allFieldsUnramifiedCharacterRules_holds K).norm χ hχ
  obtain ⟨u, -⟩ := (degs K).inf.exists
  have w := cr K k f.n 1 (tn (res K c) (ch χ)) (ch χ) c ∅ S₀ u le_rfl (off.mono fun w hw => have a := res_card (hc.card _ hw)
      ⟨by rw [tn, card_tensorMultiset, a.1]; rfl, norm_eq_one_of_mem_ten a.2 (by simp [ch, n])⟩) hc ((rk_chr hχ).big one_pos)
    fun m hm => ⟨finrank k K * m, P₀ ∪ S₀.image (·.under (𝓞 ℚ)), fun P s S S' o o' τ hτ => by
      obtain ⟨s1, s2⟩ := Finset.union_subset_iff.1 s
      refine ⟨_, (H P s1 S' S o' o u m τ hτ).big (by nlinarith), fun p hp => ⟨by rw [st, tw_eq], ?_⟩⟩
      rw [tensorSystem_comm, ← ind_at o' (fun v hv => proj (hc.card v fun x => hv ((o' v).2 (s2 (Finset.mem_image_of_mem _ x)))).2) p hp, st, tw_eq, tensorSystem_comm]
      exact congrArg (inductionToRat · p) (funext fun _ => (tensor_assoc₃ ..).symm)⟩
  obtain ⟨Y, hY⟩ := (was K).toI _ (((was K).tw ∅ _ _ ((allFieldsUnramifiedCharacterRules_holds K).inv χ hχ)).1 w)
  refine ⟨Y, (off.and hY).mono fun w ⟨hw, s⟩ a ha => ?_⟩
  have : χ w ≠ 0 := fun z => by simpa [z] using n w
  rw [tensorSystem_comm, ← tw_eq] at s
  rw [← FunctorialLifts₂.sat_eq ha, FunctorialLifts₂.sat_eq (hf _ hw)]
  simpa [tw, res, this] using s

end GeneralLinearForms.Cyclic
