import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.FibreSums
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open NumberField Matrix MeasureTheory Complex ArtinGalois.Z
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z4pull
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X Y : Setup K N)

theorem sum_pullback_eq_sum_fibre {M : Type} [AddCommMonoid M] (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ)
    (h : (Fin (Fintype.card (mix X Y).ι) → (mix X Y).Z) → ℤ → M) (h0 : ∀ a, h a 0 = 0)
    (hadd : ∀ a b₁ b₂, h a (b₁ + b₂) = h a b₁ + h a b₂) :
    (pb X Y ch).sum h = ch.sum fun σ n => ∑ x ∈ fib X Y (X.tag σ), h (lift' X Y σ x) n := by
  unfold pb
  rw [Finsupp.sum_sum_index h0 hadd]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [← Finsupp.sum_finsetSum_index h0 hadd]
  exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (h0 _)

theorem exists_lift_of_mem_pullback_support (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) {σ' : Fin (Fintype.card (mix X Y).ι) → (mix X Y).Z}
    (h : σ' ∈ (pb X Y ch).support) : ∃ σ ∈ ch.support, ∃ x ∈ fib X Y (X.tag σ), σ' = lift' X Y σ x := by
  unfold pb at h
  obtain ⟨σ, hσ, h1⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
  obtain ⟨x, hx, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h1)
  exact ⟨σ, hσ, x, hx, Finset.mem_singleton.1 (Finsupp.support_single_subset h2)⟩

variable {X Y}

theorem pullback_support_mem_cone {o : Fin (Fintype.card X.ι) ≃ X.ι} {c : ℝ} {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ}
    (hF : X.IsFund o c ch) : ∀ σ' ∈ (pb X Y ch).support, (∀ i, (σ' i).1 ∈ (mix X Y).cone) ∧
      ∀ i j, (σ' i).2 = (σ' j).2 := by
  intro σ' hσ'
  obtain ⟨σ, hσ, x, -, rfl⟩ := exists_lift_of_mem_pullback_support X Y ch hσ'
  exact ⟨fun i => (hF.1 σ hσ).1 i, fun _ _ => rfl⟩

theorem tag_vact_eq_smul {d : ℕ} (hd : 0 < d) (g : GL (Fin N) K) (t : Fin d → X.Z) :
    X.tag (fun a => X.vertexAction₂ g (t a)) = iK K N g • X.tag t := by
  simp [Setup.tag, hd, Setup.vertexAction₂]

theorem tag_eq {d : ℕ} (hd : 0 < d) (t : Fin d → X.Z) (i : Fin d) (h : ∀ i j, (t i).2 = (t j).2) :
    X.tag t = (t i).2 := by
  simp [Setup.tag, hd, h _ i]

theorem Bdc_lift (hS : X.Std) (hVU : Y.U ≤ X.U) {c : ℝ} {d : ℕ} (hd : 0 < d) (t : Fin d → X.Z)
    (hB : X.Bdc c (Finset.univ.image t)) (x : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) (hx : x ∈ fib X Y (X.tag t)) :
    (mix X Y).Bdc c (Finset.univ.image (lift' X Y t x)) := by
  obtain ⟨a, ha, v, hv, hlat, hlen⟩ := hB
  have htag : X.tag t = (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := by
    simp only [Setup.tag, hd, dif_pos]
    exact ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  rw [htag, mem_fib hVU, levelProjection_eq_iff hVU] at hx
  have hu : a⁻¹ * x.out ∈ X.U := by
    have e : ((a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)).out⁻¹ * x.out ∈ X.U := hx
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul X.U a
    rw [hw] at e
    simpa [mul_assoc] using X.U.mul_mem w.2 e
  have hxo : x.out = a * (a⁻¹ * x.out) := by group
  refine ⟨x.out, fun z hz => ?_, v, hv, ?_, fun y hy => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
    exact (QuotientGroup.out_eq' x).symm
  · rw [hxo]; exact CapProductCycle.inLat_mul X hS hu hlat
  · have hy' : y ∈ convexHull ℝ ((Finset.univ.image t).image Prod.fst : Set X.H) := by
      have e : (Finset.univ.image (lift' X Y t x)).image Prod.fst = (Finset.univ.image t).image Prod.fst := by
        simp only [Finset.image_image]; rfl
      rw [← e]; exact hy
    have := hlen y hy'
    have e1 : X.m (y, (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) = X.detProduct₂ y * Setup.adet a := z6quo.m_eq X y a
    have e2 : (mix X Y).m (y, ((x.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ (mix X Y).U)) = (mix X Y).detProduct₂ y * Setup.adet x.out :=
      z6quo.m_eq (mix X Y) y x.out
    have e3 : (mix X Y).m (y, ((x.out : FiniteAdelicGeneralLinear₂ K N) : FiniteAdelicGeneralLinear₂ K N ⧸ (mix X Y).U)) = X.m (y, (a : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) := by
      rw [e1, e2, hxo, z6quo.adelicDet_mul₄, z6quo.adet_eq_one_of_mem X hu, mul_one]; rfl
    unfold Setup.scaleFreeLength at this ⊢
    rw [e3]
    exact this

theorem Bdc_empty (W : Setup K N) {c : ℝ} {d : ℕ} [IsEmpty (Fin d)] (t : Fin d → W.Z) :
    W.Bdc c (Finset.univ.image t) := by
  refine ⟨1, by simp, Pi.single ⟨0, W.pos⟩ 1, fun h => by simpa using congrFun h ⟨0, W.pos⟩, ?_, ?_⟩
  · intro w i
    simp only [map_one, inv_one, Units.val_one, Matrix.one_mulVec]
    by_cases hi : i = ⟨0, W.pos⟩
    · subst hi; simp
    · simp [Pi.single_apply, hi]
  · intro y hy
    simp at hy

theorem pullback_cycle_condition (hS : X.Std) (hVU : Y.U ≤ X.U) {o : Fin (Fintype.card X.ι) ≃ X.ι} {c : ℝ}
    {ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ} (hF : X.IsFund o c ch) :
    ∀ (e : Fintype.card (mix X Y).ι = Fintype.card (mix X Y).ι - 1 + 1)
      (f : (Fin (Fintype.card (mix X Y).ι - 1) → (mix X Y).Z) → ℤ),
      (∀ g t, f (fun a => (mix X Y).vertexAction₂ g (t a)) = f t) → (∀ t, (mix X Y).Bdc c (Finset.univ.image t) → f t = 0) →
      ∑ σ ∈ (pb X Y ch).support, (pb X Y ch) σ * ∑ k : Fin (Fintype.card (mix X Y).ι - 1 + 1),
        (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = 0 := by
  intro e f hinv hbd
  by_cases hd : Fintype.card X.ι - 1 = 0
  · haveI : IsEmpty (Fin (Fintype.card (mix X Y).ι - 1)) := by
      rw [show Fintype.card (mix X Y).ι - 1 = 0 from hd]; infer_instance
    have hf : ∀ t, f t = 0 := fun t => hbd t (Bdc_empty _ t)
    simp [hf]
  have hd' : 0 < Fintype.card X.ι - 1 := Nat.pos_of_ne_zero hd
  have hc : 0 < Fintype.card X.ι := SlabIntegralUnfolding.card_pos X
  let Fx : (Fin (Fintype.card X.ι - 1) → X.Z) → ℤ := fun t => ∑ x ∈ fib X Y (X.tag t), f (lift' X Y t x)
  have hFi : ∀ g t, Fx (fun a => X.vertexAction₂ g (t a)) = Fx t := by
    intro g t
    simp only [Fx]
    rw [tag_vact_eq_smul hd' g t, sum_fib_smul hVU]
    exact Finset.sum_congr rfl fun x _ => hinv g (lift' X Y t x)
  have hFb : ∀ t, X.Bdc c (Finset.univ.image t) → Fx t = 0 := fun t hB =>
    Finset.sum_eq_zero fun x hx => hbd _ (Bdc_lift hS hVU hd' t hB x hx)
  have h2 := hF.2.1 e Fx hFi hFb
  have lhs := sum_pullback_eq_sum_fibre X Y ch (fun σ' n => n * ∑ k : Fin (Fintype.card (mix X Y).ι - 1 + 1),
    (-1) ^ k.val * f (fun a => σ' (e ▸ k.succAbove a))) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
  refine (lhs.trans ?_).trans h2
  refine Finset.sum_congr rfl fun σ hσ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [Fx]
  rw [tag_eq hd' _ ⟨0, hd'⟩ (fun i j => (hF.1 σ hσ).2 _ _), tag_eq hc σ _ (hF.1 σ hσ).2]
  rfl

end ArtinGaloisProofs.z4pull
