import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.DualLatticeRiemannRoch
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.AbelianQuotient
noncomputable section
open Classical Matrix Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {Om : Type} [Field Om]

theorem exists_lifted_weight_invariant (H : LocalExtensionProperties X x t) {D : WeightData ka K Om k} (hD : D.IsValidWeightData) (hx : x ∈ D.T) : ∃ W₀ : G X k → Om,
    (∀ W', IsNormTraceLift₂ X D x W' ↔ ∀ δ ∈ OnePlusExtendedSubalgebra X (D.J x), W' δ = W₀ δ) ∧ IsTwistedClassLift X x (D.N x) (D.J x) W₀ (D.W x) ∧
    (∀ h ∈ Kb X x (D.N x), h ∈ OnePlusExtendedSubalgebra X (D.J x) ∧ ∀ δ ∈ OnePlusExtendedSubalgebra X (D.J x), W₀ (h * δ) = W₀ δ) ∧ OnePlusExtendedSubalgebra X (D.J x) ≤ Kb X x 0 := by
  obtain ⟨hI, hJ', hs, hc, hid, L, hL, hW⟩ := hD.2.2.2.2 x hx
  have hle : ∀ y ∈ D.i x, y ∈ D.J x := fun y hy => (hs.ge (Submodule.mem_sup_right hy) :)
  have hB : OnePlusExtendedSubalgebra X (D.i x) ≤ OnePlusExtendedSubalgebra X (D.J x) := onePlusExtendedSubalgebra_mono hle
  have hA : OnePlusExtendedSubalgebra X (D.c x) ≤ OnePlusExtendedSubalgebra X (D.J x) := onePlusExtendedSubalgebra_mono fun y hy => (hs.ge (Submodule.mem_sup_left hy) :)
  have hJ : IsNilpotentLevelSubalgebra x (D.N x) (D.J x) := ⟨hI.1, hJ', fun h hh => hle _ (hI.2.2 h hh)⟩
  obtain ⟨Q, _, f, f1, f2, f3, f4⟩ := exists_abelian_quotient_characters_factor_norm Om H hI hJ hs hc hid
  have hτ : ∀ g ∈ OnePlusExtendedSubalgebra X (D.J x), tg X g ∈ OnePlusExtendedSubalgebra X (D.J x) := fun _ => tg_mem_JJ H.ok
  have hom : ∀ a ∈ OnePlusExtendedSubalgebra X (D.J x), ∀ b ∈ OnePlusExtendedSubalgebra X (D.J x), f (TwistedNorm₃ X (a * b)) = f (TwistedNorm₃ X a) * f (TwistedNorm₃ X b) := fun a ha b hb => map_nm_mul_of_map_mul_on_subgroup hτ f1 ha hb _
  let w : Q → Om := fun q => if h : ∃ γ, io X γ ∈ OnePlusExtendedSubalgebra X (D.J x) ∧ f (io X γ) = q then D.W x h.choose else 0
  have hw : ∀ γ, io X γ ∈ OnePlusExtendedSubalgebra X (D.J x) → w (f (io X γ)) = D.W x γ := fun γ hγ => by
    have h : ∃ γ', io X γ' ∈ OnePlusExtendedSubalgebra X (D.J x) ∧ f (io X γ') = f (io X γ) := ⟨γ, hγ, rfl⟩
    simp only [w, dif_pos h]
    rw [hW _ (mem_onePlusExtendedSubalgebra_one_of_io_mem H hJ h.choose_spec.1), hW _ (mem_onePlusExtendedSubalgebra_one_of_io_mem H hJ hγ)]
    exact congrArg _ (List.map_congr_left fun y hy => by rw [f4 _ (hL y hy).2 _ _ h.choose_spec.1 hγ h.choose_spec.2])
  have key : IsNormTraceLift₂ X D x fun δ => w (f (TwistedNorm₃ X δ)) := fun c hc κ hκ γ γ' e e' => by
    have m : io X γ ∈ OnePlusExtendedSubalgebra X (D.J x) := e ▸ nm_mem_of_stable hτ (hA hc) _
    obtain ⟨m', e2⟩ := f3 κ hκ _ e'
    show w _ = _
    rw [hom c (hA hc) κ (hB hκ), e, e2, ← f1 _ m _ m', ← map_mul, hw _ (by rw [map_mul]; exact mul_mem m m')]
  refine ⟨fun δ => w (f (TwistedNorm₃ X δ)), fun W' => ⟨fun h δ hδ => ?_, fun h c hc κ hκ γ γ' e e' => ?_⟩,
    fun δ hδ => ⟨fun u hu => congrArg w ?_, fun h hh => congrArg w ?_, fun γ hγ => ?_⟩, fun h hh => ⟨(f2 h hh).1, fun δ hδ => congrArg w ?_⟩, fun g hg => ?_⟩
  · obtain ⟨c, hc', κ, hκ, rfl⟩ := exists_mul_eq_of_mem_onePlusExtendedSubalgebra H hJ hs hid hδ
    obtain ⟨γ, e⟩ := exists_norm_eq_io_of_commute H hc hc'
    obtain ⟨γ', e'⟩ := exists_io_sub_one_eq_sum_iterate_tg H hI hκ
    exact (h c hc' κ hκ γ γ' e e').trans (key c hc' κ hκ γ γ' e e').symm
  · exact (h _ (mul_mem (hA hc) (hB hκ))).trans (key c hc κ hκ γ γ' e e')
  · have m := mul_mem (inv_mem hu) hδ
    rw [hom _ m _ (hτ u hu), show f (TwistedNorm₃ X (tg X u)) = f (TwistedNorm₃ X u) from map_nm_apply_eq_of_iterate_eq_self hτ f1 (iterate_tg_degree_eq_self H) hu, mul_comm,
      ← hom _ hu _ m, mul_inv_cancel_left]
  · rw [hom _ hδ _ (f2 h hh).1, (f2 h hh).2.2, mul_one]
  · have m : io X γ ∈ OnePlusExtendedSubalgebra X (D.J x) := inv_mem_iff.1 ((Subgroup.mul_mem_cancel_right _ (nm_mem_of_stable hτ hδ X.n)).1 (f2 _ hγ).1)
    have := f1 _ m _ (f2 _ hγ).1
    rw [mul_inv_cancel_left, (f2 _ hγ).2.1, mul_one] at this
    show w _ = _
    rw [this, hw γ m]
  · rw [hom _ (f2 h hh).1 _ hδ, (f2 h hh).2.2, one_mul]
  · exact Subgroup.subset_closure fun V hV => cong_zero_of_mem_Kx₂ (mem_Kx_of_sub_one_mem_constantExtensionSpan H hJ' (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ hg) hV)

theorem isBiinvariantCompactSupport_wt_central_mul {N : ℤ} {J : NonUnitalMatrixSubalgebra ka K k} {W : G X k → Om} (h1 : ∀ δ ∈ OnePlusExtendedSubalgebra X J, ∀ h ∈ Kb X x N, W (δ * h) = W δ)
    (h2 : ∀ h ∈ Kb X x N, h ∈ OnePlusExtendedSubalgebra X J ∧ ∀ δ ∈ OnePlusExtendedSubalgebra X J, W (h * δ) = W δ) (h3 : OnePlusExtendedSubalgebra X J ≤ Kb X x 0)
    (h4 : (Kb X x N : Subgroup (G X k)).relIndex (Kb X x 0) ≠ 0) (s : G X k) (hs : ∀ g, s * g = g * s) :
    IsBiinvariantCompactSupport X x N fun δ => wt X x N J W (s * δ) := by
  refine ⟨fun u h hh => ⟨?_, ?_⟩, ?_⟩
  · show wt _ _ _ _ _ _ = wt _ _ _ _ _ _
    rw [← mul_assoc, hs, mul_assoc]
    exact if_ctx_congr (Subgroup.mul_mem_cancel_left _ (h2 h hh).1) (fun m => by rw [(h2 h hh).2 _ m]) fun _ => rfl
  · show wt _ _ _ _ _ _ = wt _ _ _ _ _ _
    rw [← mul_assoc]
    exact if_ctx_congr (Subgroup.mul_mem_cancel_right _ (h2 h hh).1) (fun m => by rw [h1 _ m h hh]) fun _ => rfl
  · have := Subgroup.fintypeOfIndexNeZero h4
    refine ⟨Finset.univ.image fun q : (Kb X x 0 : Subgroup (G X k)) ⧸ (Kb X x N).subgroupOf (Kb X x 0) => s⁻¹ * q.out.1, fun u hu => ?_⟩
    have m : s * u ∈ Kb X x 0 := h3 (by by_contra h; exact hu (if_neg h))
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨_, m⟩)), ?_⟩
    rw [_root_.mul_inv_rev, inv_inv, mul_assoc]
    have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (Kb X x N).subgroupOf (Kb X x 0)) ⟨_, m⟩))
    exact this

theorem io_scalar_mul_comm (s : Kˣ) (g : G X k) : io X (sc k s) * g = g * io X (sc k s) := by
  have : (io X (sc k s)).val = Matrix.scalar (Fin k) (algebraMap K X.L s) := by
    show (Matrix.diagonal _).map _ = Matrix.diagonal _
    rw [Matrix.diagonal_map (map_zero _)]; rfl
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, this]
  exact Matrix.scalar_commute _ (fun _ => Commute.all _ _) _

theorem localWeightCharacters_of_premises : E0 → ClosureApproximationDescent → WeightLiftsMatch := by
  intro h0 hB ka K _ _ _ X Om _ _ k hX hk _ D _ hD _
  have core := fun x (hx : x ∈ D.T) => exists_lifted_weight_invariant (localExtensionProperties_of_isUnif h0 hX (SUnitFiniteGeneration.unif_ex hX.2.1 x).choose_spec) hD hx
  choose! W c1 c2 c3 c4 using core
  have hN : ∀ x, 0 ≤ D.N x := fun x => by
    by_cases hx : x ∈ D.T
    · exact zero_le_one.trans (hD.2.2.2.2 x hx).1.1
    · exact (hD.2.2.2.1 x hx).ge
  have hb := fun x => hB ka K X Om k hX hk x _ (hN x)
  refine ⟨fun x hx => ⟨⟨_, (c1 x hx _).2 fun _ _ => rfl⟩, fun W' h => ⟨fun δ hδ => ?_, fun W'' h' δ hδ => ?_⟩⟩, fun r => ?_⟩
  · have e := (c1 x hx _).1 h
    obtain ⟨a1, a2, a3⟩ := c2 x hx δ hδ
    rw [e δ hδ]
    exact ⟨fun u hu => (e _ (mul_mem (mul_mem (inv_mem hu) hδ) (tg_mem_JJ hX hu))).trans (a1 u hu),
      fun g hg => (e _ (mul_mem hδ (c3 x hx g hg).1)).trans (a2 g hg), a3⟩
  · exact ((c1 x hx _).1 h δ hδ).trans ((c1 x hx _).1 h' δ hδ).symm
  have bi : ∀ x ∈ D.T, IsBiinvariantCompactSupport X x (D.N x) (bx X D r W x) := fun x hx => by
    have := isBiinvariantCompactSupport_wt_central_mul (fun δ hδ => (c2 x hx δ hδ).2.1) (c3 x hx) (c4 x hx) (hb x).2.2.2
    unfold bx
    by_cases e : x = D.z
    · simp only [if_pos e]; exact this _ (io_scalar_mul_comm _)
    · simpa only [if_neg e, one_mul] using this 1 (by simp)
  choose ch hch using fun u x => (hb x).2.1 u
  refine ⟨fun u => if ∀ x ∉ D.T, ch u x ∈ Kb X x 0 then ∏ x ∈ D.T, bx X D r W x (ch u x) else 0, W,
    fun x hx => (c1 x hx _).2 fun _ _ => rfl, hN, hD.2.2.2.1, bi, fun u c _ hc => ?_⟩
  have m : ∀ x, (c x)⁻¹ * ch u x ∈ Kb X x (D.N x) := fun x => Subgroup.subset_closure fun V hV => by
    have := cong_mul_inv (hc x V hV) (hch u x V hV)
    rwa [_root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  refine if_congr (forall₂_congr fun x hx => ?_) (Finset.prod_congr rfl fun x hx => ?_) rfl
  · have := m x
    rw [hD.2.2.2.1 x hx] at this
    rw [← Subgroup.mul_mem_cancel_right _ this (y := c x), mul_inv_cancel_left]
  · rw [← ((bi x hx).1 (c x) _ (m x)).2, mul_inv_cancel_left]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
