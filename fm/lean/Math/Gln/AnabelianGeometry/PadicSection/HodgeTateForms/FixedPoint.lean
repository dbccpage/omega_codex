import Gln.AnabelianGeometry.PadicSection.IntermediateStatements
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Gauss
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Kummer
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.KummerToArtinSchreier
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.ArtinSchreier

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z₀ M : X.Cover} {z v : ValuationSubring X.Ω}
  {t f : X.Ω} {δ : X.Galois} {r : X.constants}

theorem exists_descent (hz : IsPlace X.k z) (hZM : Z₀ ≤ M) (hgM : X.geometric ≤ M)
    (hM : M ≤ X.universalCover) (hstab : ∀ δ : X.Galois, δ • z = z → ∀ f ∈ M, δ f ∈ M) :
    ∃ S, Z₀ ≤ S ∧ X.geometric ⊔ S = M ∧ ∀ δ ∈ Z₀.fixingSubgroup, δ • z = z → δ ∈ S.fixingSubgroup := by
  let D := Z₀.fixingSubgroup ⊓ MulAction.stabilizer X.Galois z
  have hconj : ∀ δ ∈ D, ∀ τ ∈ M.fixingSubgroup, δ * τ * δ⁻¹ ∈ M.fixingSubgroup := by
    intro δ hδ τ hτ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
    intro f hf
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ _ (hstab δ⁻¹ (D.inv_mem hδ).2 f hf)]
    exact δ.apply_symm_apply f
  have hH : ((D ⊔ M.fixingSubgroup : Subgroup X.Galois) : Set X.Galois) = D * M.fixingSubgroup :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ fun δ hδ =>
      Subgroup.mem_normalizer_iff.2 fun τ =>
        ⟨hconj δ hδ τ, fun h => by simpa [mul_assoc] using hconj δ⁻¹ (D.inv_mem hδ) _ h⟩
  have hclosed : IsClosed ((D ⊔ M.fixingSubgroup : Subgroup X.Galois) : Set X.Galois) := by
    rw [hH]
    exact (((InfiniteGalois.fixingSubgroup_isClosed Z₀).inter (isClosed_stabilizer z)).isCompact.mul
      (InfiniteGalois.fixingSubgroup_isClosed M).isCompact).isClosed
  obtain ⟨S, hS⟩ : ∃ S : X.Cover, S.fixingSubgroup = D ⊔ M.fixingSubgroup :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨D ⊔ M.fixingSubgroup, hclosed⟩⟩
  refine ⟨S, ?_, le_antisymm (sup_le hgM ?_) ?_, fun δ h h' => hS ▸ Subgroup.mem_sup_left ⟨h, h'⟩⟩
  · rw [le_iff_fixingSubgroup_le, hS]
    exact sup_le inf_le_left (le_iff_fixingSubgroup_le.1 hZM)
  · rw [le_iff_fixingSubgroup_le, hS]
    exact le_sup_right
  · refine le_iff_fixingSubgroup_le.2 fun σ hσ => ?_
    obtain ⟨hg, hσ⟩ := mem_fixingSubgroup_sup.1 hσ
    rw [hS, ← SetLike.mem_coe, hH] at hσ
    obtain ⟨δ, hδ, τ, hτ, rfl⟩ := hσ
    have hδg := (Subgroup.mul_mem_cancel_right _ (le_iff_fixingSubgroup_le.1 hgM hτ)).1 hg
    exact mul_mem (le_universalCover_iff.1 hM z δ hz ((inertial_iff hz).2 ⟨hδ.2, hδg⟩)) hτ

theorem exists_neighbourhood (hZ₀ : X.IsEtale Z₀) (hz : X.IsRational Z₀ z) (hZM : Z₀ ≤ M)
    (hgM : X.geometric ≤ M) (hM : M ≤ X.universalCover)
    (hstab : ∀ δ : X.Galois, δ • z = z → ∀ f ∈ M, δ f ∈ M ∧ v.valuation (δ f) = v.valuation f)
    (hf : f ∈ M) :
    ∃ Z, Z₀ ≤ Z ∧ Z ≤ M ∧ X.IsEtale Z ∧ Z ⊓ X.geometric = Z₀ ⊓ X.geometric ∧ X.IsRational Z z ∧
      X.IsGaloisFixed Z v ∧ f ∈ Z ⊔ X.geometric := by
  obtain ⟨S, hZS, hSM, hS⟩ := exists_descent hz.isPlace hZM hgM hM fun δ h f hf => (hstab δ h f hf).1
  have hSle : S ≤ M := hSM ▸ le_sup_right
  have := (isEtale_adjoin (Set.finite_singleton f) (Set.singleton_subset_iff.2 (hM hf))).finite
  obtain ⟨K, hKS, hK, hfK⟩ := exists_finite_le_sup (Y := .adjoin X.F {f})
    (IntermediateField.adjoin_simple_le_iff.2 (hSM.ge hf))
  have hle : Z₀ ⊔ K ≤ S := sup_le hZS hKS
  have hsub : (Z₀ ⊔ K).fixingSubgroup ≤ Z₀.fixingSubgroup := le_iff_fixingSubgroup_le.1 le_sup_left
  have lift : ∀ σ ∈ Z₀.fixingSubgroup, ∃ δ ∈ (Z₀ ⊔ K).fixingSubgroup, δ • z = z ∧
      ∀ a : X.Ω, IsAlgebraic X.k a → δ a = σ a := fun σ hσ => by
    obtain ⟨δ, h₁, h₂, h₃⟩ := isGaloisFixed_iff.1 hz.isGaloisFixed σ hσ
    exact ⟨δ, le_iff_fixingSubgroup_le.1 hle (hS δ h₁ h₂), h₂, h₃⟩
  refine ⟨Z₀ ⊔ K, le_sup_left, hle.trans hSle, hZ₀.sup ⟨hK, hKS.trans (hSle.trans hM)⟩, ?_, ?_, ?_, ?_⟩
  · refine le_antisymm (le_inf (inf_geometric_le_iff.2 fun a ha hk => ?_) inf_le_right)
      (inf_le_inf_right _ le_sup_left)
    refine mem_iff_forall_fixed.2 fun σ hσ => ?_
    obtain ⟨δ, h₁, -, h₃⟩ := lift σ hσ
    rw [← h₃ a hk, mem_iff_forall_fixed.1 ha δ h₁]
  · exact isRational_iff_isGaloisFixed.2 ⟨hz.isPlace, isGaloisFixed_iff.2 fun σ h => lift σ (hsub h)⟩
  · intro σ hσ g hg
    obtain ⟨δ, h₁, h₂, h₃⟩ := lift σ⁻¹ (hsub (inv_mem hσ))
    have hfix : σ (δ g) = g := mem_iff_forall_fixed.1 hg (σ * δ) <| mem_fixingSubgroup_sup.2
      ⟨mul_mem hσ h₁, mem_fixingSubgroup_geometric.2 fun a ha => by
        rw [AlgEquiv.mul_apply, h₃ a ha]; exact σ.apply_symm_apply a⟩
    conv_lhs => rw [← hfix, apply_mem_smul]
    rw [← v.valuation_le_one_iff, ← v.valuation_le_one_iff,
      (hstab δ h₂ g (sup_le (hle.trans hSle) hgM hg)).2]
  · exact IntermediateField.adjoin_simple_le_iff.1
      (hfK.trans (sup_le le_sup_right (le_sup_right.trans le_sup_left)))

theorem exists_generating_germs (hZ₀ : X.IsEtale Z₀) (z : ValuationSubring X.Ω) :
    ∃ G : Finset X.Ω, (∀ f ∈ G, f ∈ germs z) ∧ ∀ L : Subfield X.Ω, (∀ a, algebraMap X.k X.Ω a ∈ L) →
      (∀ f ∈ G, f ∈ L) → ∀ f ∈ Z₀, f ∈ L := by
  classical
  obtain ⟨x, -, hx⟩ := X.isCurve.finite
  have := hZ₀.finite
  have : Algebra.EssFiniteType X.k (IntermediateField.adjoin X.k {x}) :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton x))
  have : Algebra.EssFiniteType X.k X.F := .comp X.k (IntermediateField.adjoin X.k {x}) X.F
  have : Algebra.EssFiniteType X.k Z₀ := .comp X.k X.F Z₀
  obtain ⟨G, hG⟩ := IntermediateField.essFiniteType_iff (K := Z₀.restrictScalars X.k) |>.1 this
  refine ⟨G.image fun f => if f ∈ z then f else f⁻¹, Finset.forall_mem_image.2 fun f hf => ?_,
    fun L hk hL f hf => ?_⟩
  · have hu : f ∈ X.universalCover := hZ₀.le (hG.le (IntermediateField.subset_adjoin _ _ hf))
    split_ifs with h
    exacts [⟨hu, h⟩, mem_germs.2 ⟨inv_mem hu, (z.mem_or_inv_mem f).resolve_left h⟩]
  · refine IntermediateField.adjoin_le_iff (T := L.toIntermediateField hk) |>.2 (fun g hg => ?_) (hG.ge hf)
    have := Finset.forall_mem_image.1 hL hg
    split_ifs at this
    exacts [this, (inv_mem_iff.1 this : g ∈ L)]

theorem IsParameter.exists_small_disc (ht : IsParameter z t) {G : Finset X.Ω} (hG : ∀ f ∈ G, f ∈ germs z) :
    ∃ ε > (0 : ℝ), ∀ r : X.constants, r ≠ 0 → ‖toComplex X r‖ < ε →
      ∀ f ∈ G, ∀ i ≠ 0, ‖coeff i (expansion z (t / r) f)‖ ≤ 1 := by
  have : ∀ᶠ x in nhds (0 : ℂ_[p]), ∀ f ∈ G, ∀ i ≠ 0, ‖x ^ i * coeff i (expansion z t f)‖ ≤ 1 := by
    refine G.eventually_all.2 fun f hf => ?_
    obtain ⟨ρ, hρ, h⟩ := ht.exists_radius (hG f hf)
    filter_upwards [Metric.closedBall_mem_nhds 0 hρ] with x hx i hi
    rw [mem_closedBall_zero_iff] at hx
    rw [norm_mul, norm_pow, mul_comm]
    exact le_trans (by gcongr) (h i hi)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨ε, hε, fun r hr hrε f hf i hi => ?_⟩
  rw [ht.expansion_div_constant hr (hG f hf), PowerSeries.coeff_rescale]
  exact h (by rwa [dist_zero_right]) f hf i hi

theorem IsGaussPoint.apply_mem_closure (ht : IsParameter z t) (hr : r ≠ 0)
    (hv : IsGaussPoint (ht.div_constant hr) v) (hδ : δ • z = z) (hδt : δ t = t)
    (hf : f ∈ Subfield.closure ((ht.div_constant hr).bounded : Set X.Ω)) :
    δ f ∈ Subfield.closure ((ht.div_constant hr).bounded : Set X.Ω) ∧
      v.valuation (δ f) = v.valuation f := by
  have key : ∀ f ∈ (ht.div_constant hr).bounded,
      δ f ∈ (ht.div_constant hr).bounded ∧ v.valuation (δ f) = v.valuation f := by
    intro f hf
    obtain ⟨hg, C, hC⟩ := (IsParameter.mem_bounded _).1 hf
    have hg' : δ f ∈ germs z :=
      mem_germs.2 ⟨apply_mem_of_normal δ (mem_germs.1 hg).1, (smul_eq_iff_forall.1 hδ f).2 hg.2⟩
    have hn : ∀ i, ‖coeff i (expansion z (t / r) (δ f))‖ = ‖coeff i (expansion z (t / r) f)‖ := fun i => by
      have h := expansion_apply ht.isPlace hδ t f
      rw [hδt] at h
      rw [ht.expansion_div_constant hr hg, ht.expansion_div_constant hr hg', h]
      simp [PowerSeries.coeff_rescale]
    have hb : δ f ∈ (ht.div_constant hr).bounded :=
      (IsParameter.mem_bounded _).2 ⟨hg', C, fun i => (hn i).trans_le (hC i)⟩
    have hval : ∀ i, v.valuation (taylorCoeff z (t / r) (δ f) i) =
        v.valuation (taylorCoeff z (t / r) f i) := fun i => by
      simpa only [le_antisymm_iff, valuation_le_iff_norm_le hv.isPadic, coeff_expansion] using hn i
    exact ⟨hb, (hv.isGreatest _ hb).unique (by simpa only [hval] using hv.isGreatest f hf)⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.1 hf
  rw [Subring.closure_eq] at ha hb
  rw [map_div₀ δ, map_div₀, map_div₀, (key a ha).2, (key b hb).2]
  exact ⟨div_mem (Subfield.subset_closure (key a ha).1) (Subfield.subset_closure (key b hb).1), rfl⟩

theorem IsLogarithmicLimit.exists_artinSchreier {P : PowerSeries ℂ_[p]} (hP : IsLogarithmicLimit z t P)
    (hp : 5 ≤ p) (ht : IsParameter z t) {n : ℕ} (hn : P.order = n) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : X.constants, r ≠ 0 ∧ ‖toComplex X r‖ < ε ∧ ∃ b ∈ germs z, ∀ i,
      ‖coeff i (expansion z (t / r) b)‖ ≤ 1 ∧
        ‖coeff i (expansion z (t / r) (b ^ p - b - (t / r) ^ (n + 1)))‖ < 1 := by
  have : IsAlgClosed X.constants := IsAlgClosure.isAlgClosed X.k
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (-p : X.constants) (n := p - 1) (by omega)
  have hϖ₀ : ϖ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_eq_neg, Nat.cast_eq_zero] at hϖ
    omega
  obtain ⟨j, _, ⟨r, rfl⟩, hr, hrε, h⟩ := exists_artinSchreier_series hp (ϖ := toComplex X ϖ)
    (by rw [← map_pow, hϖ, map_neg, map_natCast]) hP.integral hn hε (denseRange_toComplex X)
  replace hr : r ≠ 0 := (map_ne_zero _).1 hr
  have hu := ht.div_constant hr
  obtain ⟨s, hs, hs₁, hsP⟩ := hP.approx j
  have hval : z.valuation s = 1 := by
    simpa using z.valuation.map_one_add_of_lt (z.mem_nonunits_iff.1 hs₁)
  have hs₀ : s ≠ 0 := by rintro rfl; simp at hval
  have hsg : s ∈ germs z := mem_germs.2 ⟨hs, (z.valuation_le_one_iff _).1 hval.le⟩
  have hL : logDerivative t s ∈ germs z := by
    rw [logDerivative, div_eq_mul_inv]
    exact mul_mem (ht.derivation_mem_germs hsg)
      (mem_germs.2 ⟨inv_mem hs, (z.valuation_le_one_iff _).1 (by simp [hval])⟩)
  have hc := constant_mem_germs ht.isPlace
  obtain ⟨b, hb, hsb⟩ : ∃ b ∈ germs z, s = 1 + ϖ * b :=
    ⟨_, mul_mem (hc ϖ⁻¹) (sub_mem hsg (one_mem _)), by simp [hϖ₀]⟩
  refine ⟨r, hr, hrε, b, hb, ?_⟩
  rw [hu.expansion_sub (sub_mem (pow_mem hb _) hb) (pow_mem hu.mem_germs _),
    hu.expansion_sub (pow_mem hb _) hb, hu.expansion_pow hb, hu.expansion_pow hu.mem_germs,
    hu.expansion_self]
  refine h (expansion z t s) _ _ ?_ ?_ hsP ?_
  · rw [constantCoeff_expansion, value_eq ht.isPlace (a := 1) hs₁, map_one]
  · rw [← expansion_derivation, ← ht.expansion_mul hL hsg, logDerivative, div_mul_cancel₀ _ hs₀]
  · rw [← ht.expansion_div_constant hr hsg, hsb, hu.expansion_add (one_mem _) (mul_mem (hc ϖ) hb),
      hu.expansion_one, hu.expansion_mul (hc ϖ) hb, hu.expansion_constant]

theorem hasResolution_of_forms (hp : 5 ≤ p)
    (h : ∀ z : ValuationSubring X.Ω, IsPlace X.k z → ∃ t ∈ (⊥ : X.Cover), IsParameter z t ∧
      ∃ (P : PowerSeries ℂ_[p]) (n : ℕ), IsLogarithmicLimit z t P ∧ P.order = n ∧ ∀ i, n + 1 ≠ p ^ i) :
    X.HasResolution := by
  classical
  intro Z₀ z T hZ₀ hz hT
  obtain ⟨t, htF, ht, P, n, hP, hn, he⟩ := h z hz.isPlace
  obtain ⟨G, hG, hgen⟩ := exists_generating_germs hZ₀ z
  have hGT : ∀ f ∈ G ∪ T, f ∈ germs z := Finset.forall_mem_union.2 ⟨hG, fun f hf => mem_germs.2
    ⟨sup_le hZ₀.le X.geometric_le_universalCover (hT f hf).1, z.nonunits_subset (hT f hf).2⟩⟩
  obtain ⟨ε, hε, hsmall⟩ := ht.exists_small_disc hGT
  obtain ⟨r, hr, hrε, b, hb, hAS⟩ := hP.exists_artinSchreier hp ht hn hε
  have hu := ht.div_constant hr
  obtain ⟨v, hv⟩ := hu.exists_isGaussPoint
  have hbounded : ∀ f ∈ G ∪ T, f ∈ hu.bounded := fun f hf =>
    hu.mem_bounded.2 ⟨hGT f hf, max 1 ‖coeff 0 (expansion z (t / r) f)‖, fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      exacts [le_max_right _ _, le_max_of_le_left (hsmall r hr hrε f hf i hi)]⟩
  have hbb : b ∈ hu.bounded := hu.mem_bounded.2 ⟨hb, 1, fun i => (hAS i).1⟩
  let L := Subfield.closure (hu.bounded : Set X.Ω)
  have hconst : ∀ a : X.Ω, IsAlgebraic X.k a → a ∈ L := fun a ha =>
    Subfield.subset_closure (hu.constant_mem_bounded ⟨a, mem_algebraicClosure_iff.2 ha⟩)
  have hZL := hgen L (fun a => hconst _ (isAlgebraic_algebraMap a)) fun f hf =>
    Subfield.subset_closure (hbounded f (Finset.mem_union_left _ hf))
  let M : X.Cover := L.toIntermediateField fun a => hZL _ (Z₀.algebraMap_mem a)
  have hgM : X.geometric ≤ M := IntermediateField.adjoin_le_iff.2 hconst
  have hM : L ≤ X.universalCover.toSubfield := Subfield.closure_le.2 fun f hf => (hu.mem_bounded.1 hf).1.1
  obtain ⟨Z, hZ₀Z, hZM, hZ, hc, hrat, hfix, hbZ⟩ := exists_neighbourhood (M := M) hZ₀ hz hZL hgM hM
    (fun δ hδ f hf => hv.apply_mem_closure ht hr hδ (mem_iff_forall_fixed.1 htF δ (by simp)) hf)
    (Subfield.subset_closure hbb : b ∈ L)
  refine ⟨Z, v, hZ₀Z, hZ, hc, hrat, hv.isTypeTwo, fun f hf => ?_, hfix, ?_⟩
  · refine (hv.mem_iff (hbounded f (Finset.mem_union_right _ hf))).2 fun i => ?_
    rcases eq_or_ne i 0 with rfl | hi
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expansion,
        value_eq hz.isPlace (a := 0) (by simpa using (hT f hf).2)]
      simp
    · exact hsmall r hr hrε f (Finset.mem_union_right _ hf) i hi
  have huZ : t / r ∈ Z ⊔ X.geometric := div_mem (bot_le (a := Z ⊔ X.geometric) htF)
    (le_sup_right (a := Z) (mem_geometric_of_isAlgebraic (mem_algebraicClosure_iff.1 r.2)))
  have huv : t / r ∈ v := (hv.mem_iff hu.self_mem_bounded).2 fun i => by
    rw [hu.expansion_self, PowerSeries.coeff_X]
    split_ifs <;> simp
  exact two_le_genusAt hp hv.isPadic hu.transcendental huZ hbZ huv ((hv.mem_iff hbb).2 fun i => (hAS i).1)
    (fun f hf => hv.valuation_derivation_le (sup_le hZM hgM hf)) n.succ_ne_zero he
    ((hv.mem_nonunits_iff (sub_mem (sub_mem (pow_mem hbb _) hbb) (pow_mem hu.self_mem_bounded _))).2
      fun i => (hAS i).2)

end MainClauses.AnabelianReciprocity.PadicSection.Forms
