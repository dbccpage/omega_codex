import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.A.H IntermediateField ProPGrothendieck.SurfaceActionLimitTower.A MulAction Module
open scoped Pointwise Classical
theorem x1_top (G : Type) [Group G] [TopologicalSpace G] (A : Type) [Monoid A] :
    Nat.card {l : (⊤ : OpenSubgroup G).toSubgroup →* A // IsLocallyConstant l} = Nat.card {l : G →* A // IsLocallyConstant l} :=
  Nat.card_congr
    { toFun := fun l => ⟨l.1.comp ((MonoidHom.id G).codRestrict _ fun _ => trivial), l.2.comp_continuous (continuous_id.subtype_mk _)⟩
      invFun := fun l => ⟨l.1.comp (Subgroup.subtype _), l.2.comp_continuous continuous_subtype_val⟩
      left_inv := fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl)
      right_inv := fun _ => Subtype.ext (MonoidHom.ext fun _ => rfl) }
theorem x1_of (p1 : P1) (p2 : P2) : ProPGrothendieck.CurveTowers.W.X.X1 := by
  intro p X V hp ok
  refine ⟨fun W h a a0 => exists_order_at_place p1 hp ok h a0, fun n S d ds => ⟨fun a dv => sum_divisor_orders_eq_zero p1 hp ok V ds dv, fun hd => degree_zero_divisor_class_finite_order p1 hp ok V ds hd⟩, fun g U s ω cd ps fw hw => ?_⟩
  obtain ⟨Q, W, ι, e, ds, cov⟩ := exists_place_in_each_orbit (⊤ : OpenSubgroup X.F).toSubgroup (S := fun _ : Unit => U) fun _ => ⟨ps.1, fun _ _ _ _ => rfl⟩
  obtain rfl : W (ι ()) = U := congrFun e ()
  choose σ' pa' using fun q => ((p1 p X ⊤ hp ok).1 _ (ds q).1).1
  have σy : Function.update σ' (ι ()) s (ι ()) = s := Function.update_self ..
  have pa : ∀ q, X.IsParameterAtPlace (W q) (Function.update σ' (ι ()) s q) := fun q => by
    by_cases c : q = ι ()
    · rw [c, σy]; exact ps
    · rw [Function.update_of_ne c]; exact pa' q
  obtain ⟨K, r, hL, n, hK, n2, cd', ⟨m, mM, li⟩, hc, fi, rm, RS⟩ := exists_level_riemann_inequality_and_residue_zero p1 hp ok ⊤ ds cov pa
  obtain rfl : g = n := Nat.pow_right_injective hp.two_le (cd.symm.trans ((x1_top X.F _).symm.trans cd'))
  have h1 : ∀ z ≠ ι (), (W z).valuation (ω / X.d (Function.update σ' (ι ()) s z)) = 1 := fun z c =>
    hw _ _ (pa z) ⟨(ds z).1, fun i γ _ e => c ((ds _).2 _ γ trivial (by simpa using e)).symm⟩
  obtain ⟨z, hz⟩ : ∃ z, z ≠ ι () := by
    by_contra! c
    have fx : X.x ∈ K := (hK _).2 fun γ _ => ok.2.2.2.1 γ trivial
    have dx := ok.2.2.2.2.1
    rcases (W (ι ())).mem_or_inv_mem X.x with o | o
    · obtain ⟨b, e⟩ := hc X.x fx fun q => c q ▸ o
      rw [e, X.d.map_algebraMap] at dx
      exact zero_ne_one dx
    · obtain ⟨b, e⟩ := hc X.x⁻¹ (inv_mem fx) fun q => c q ▸ o
      rw [show X.x = algebraMap _ _ b⁻¹ by rw [map_inv₀, ← e, inv_inv], X.d.map_algebraMap] at dx
      exact zero_ne_one dx
  have w0 : ω ≠ 0 := fun o => by simpa [o] using h1 z hz
  obtain ⟨m', -, hm⟩ := (p2 p X ⊤ hp ok).2.2 _ _ ps
  have d0 : X.d s ≠ 0 := fun o => by simp [o] at hm
  obtain ⟨e, he⟩ := exists_order_at_place p1 hp ok ps.1 (div_ne_zero w0 d0)
  have := form_order_eq_two_mul_sub_two hL hc rm (y := ι ()) (δ := fun z => X.d (Function.update σ' (ι ()) s z)) n2 ((hK ω).2 fun γ _ => fw γ trivial) (RS (ι ())) h1 (by simp only [σy]; exact he s ps)
    (fun i => by
      obtain ⟨⟨f, f1, e⟩, -⟩ := mM i
      exact (hK _).2 fun γ u => by rw [e, div_eq_mul_inv, smul_mul', smul_inv'', ← ok.2.2.2.2.2.1, f1 γ u]) (fun i z => (mM i).2 _ _ (pa z)) li
  exact this ▸ he
theorem x1_holds : ProPGrothendieck.CurveTowers.W.X.X1 := x1_of p1_holds (p2_of p1_holds)
end ProPGrothendieck.CurveTowers.W
