import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightsOfDouble.RationalCoordinates

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SeriesGrowthTranscendence
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
theorem wd_low {p : ℕ} [Fact p.Prime] {Q D G ι : Type} [Group Q] [TopologicalSpace Q] [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype ι] [DecidableEq ι] (i : Q →* D) (s : D →* Q) (ci : Continuous i) (cs : Continuous s) (si : ∀ z, s (i z) = z) (κ : G →* MulAut Q) (ck : Continuous fun z : G × Q => κ z.1 z.2)
    (r : G → padicAbsGaloisGroup p) (O : OpenSubgroup Q) (kp : ∀ e, ∀ z ∈ O, κ e z ∈ O) {x : ι → D} {n : D → ι → ℚ_[p]} (h : wdCo (O.toSubgroup.comap s) x n) (W : HasWeightsZeroOneAlong p (κ ·) r Set.univ) :
    ∃ ρ : G →* Matrix ι ι ℚ_[p], Continuous ρ ∧ (∀ e, ρ e = wdM x n (fun u => i (κ e⁻¹ (s u))) + (1 - wdM x n fun u => i (s u))) ∧ HasHodgeTateWeightsZeroOne₂ r ρ := by
  have mi : ∀ z ∈ O, i z ∈ O.toSubgroup.comap s := fun z hz => by
    change s (i z) ∈ O
    rwa [si]
  have mk : ∀ e, ∀ u ∈ O.toSubgroup.comap s, i (κ e (s u)) ∈ O.toSubgroup.comap s := fun e u hu => mi _ (kp e _ hu)
  let B : G → Matrix ι ι ℚ_[p] := fun e => wdM x n fun u => i (κ e⁻¹ (s u))
  have hB : ∀ a b, B (a * b) = B a * B b := fun a b => by
    refine Eq.trans ?_ (wd_mul h h (i.comp ((κ b⁻¹).toMonoidHom.comp s)) (ci.comp ((ck.comp (.prodMk_right _)).comp cs)) (mk _) x _ fun k => mk _ _ (h.mem k)).symm
    refine congrArg (wdM x n) (funext fun u => ?_)
    change _ = i (κ b⁻¹ (s (i (κ a⁻¹ (s u)))))
    rw [si, _root_.mul_inv_rev, map_mul, MulAut.mul_apply]
  have b1 : B 1 = wdM x n fun u => i (s u) := by simp only [B, inv_one, map_one, MulAut.one_apply]
  refine ⟨wdU B hB, Continuous.add (continuous_pi fun k => h.con.comp_continuous (ci.comp (ck.comp (continuous_inv.prodMk continuous_const))) fun e => mk _ _ (h.mem k)) continuous_const,
    fun e => by rw [← b1]; rfl, fun v => ?_⟩
  have e : v = bc (B 1) *ᵥ v + ∑ k, v k • fun a => algebraMap ℚ_[p] ℂ_[p] ((1 - B 1) a k) := by
    funext a
    simp [mulVec, dotProduct, one_apply, mul_sub, mul_comm]
  rw [e]
  refine add_mem ?_ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, zero_le_one, .of_forall fun e => ?_⟩))
  · have z := cocycle_one_iff_continuousOn_and_additive.1 (cocycle_homOfRationalCoordinates h v)
    have := W O (MonoidHom.mk' (fun u => .ofAdd (homOfRationalCoordinates n v (i u))) fun a b => by
      rw [← ofAdd_add, ← z.2 _ (mi _ a.2) _ (mi _ b.2), ← map_mul]; rfl) (z.1.comp_continuous (ci.comp continuous_subtype_val) fun u => mi _ u.2)
    replace := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] fun k => (⟨s (x k), h.mem k⟩ : O)) this
    rw [b1]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨ψ, ⟨c, a, k, hk, w⟩, rfl⟩
    obtain ⟨l, zl, el⟩ := wd_ext s cs O.toSubgroup ψ c a
    refine ⟨k, hk, w.mono fun e w => funext fun b => ?_⟩
    have g : ∀ u : O, homOfRationalCoordinates n (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun k => (⟨s (x k), h.mem k⟩ : O)) ψ) (i u) = ψ u := fun u => by
      rw [← el (i u) u (si _), h.gen l zl _ (mi _ u.2)]
      exact Finset.sum_congr rfl fun k _ => congrArg _ (el _ _ rfl).symm
    change _ * (bc (B e + (1 - B 1)) *ᵥ _) b = ψ _
    rw [w trivial ⟨κ e⁻¹ (s (x b)), kp _ _ (h.mem b)⟩ _ (by simp), b1, bc, Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      add_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply]
    have k1 := (mulVec_eq_homOfRationalCoordinates x n (fun u => i (κ e⁻¹ (s u))) _ b).trans ((wd_sL n (r e) _ _).trans (congrArg _ (g ⟨_, kp e⁻¹ _ (h.mem b)⟩)))
    have k2 := (mulVec_eq_homOfRationalCoordinates x n (fun u => i (s u)) _ b).trans ((wd_sL n (r e) _ _).trans (congrArg _ (g ⟨_, h.mem b⟩)))
    exact congrArg _ ((congrArg₂ (· + ·) k1 (sub_eq_zero.2 k2.symm)).trans (add_zero _))
  · have : wdU B hB e * (1 - B 1) = 1 - B 1 := by
      change (B e + (1 - B 1)) * _ = _
      simp [mul_add, add_mul, mul_sub, sub_mul, ← hB]
    have f : ∀ a, r e • algebraMap ℚ_[p] ℂ_[p] a = algebraMap ℚ_[p] ℂ_[p] a := padicAbsGalois_smul_algebraMap _
    funext a
    conv_rhs => rw [← this]
    simp only [f, pow_zero, one_smul, mul_apply, map_sum, map_mul]
    rfl
theorem transpose_mul_J_mul_apply {R : Type} [CommRing R] {h : ℕ} (A : Matrix (Ix h) (Ix h) R) (a b : Ix h) : (Aᵀ * J (Fin h) R * A) a b = -sy (A · a) (A · b) := by
  simp [sy, mul_apply, J, one_apply, add_comm, sub_eq_add_neg, Finset.sum_add_distrib]
theorem wd_up {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* MulAut Y.Q) (ck : Continuous fun z : G × Y.Q => φ z.1 z.2)
    (r : G →* padicAbsGaloisGroup p) (O : Subgroup Y.Q) (kp : ∀ e, ∀ z ∈ O, φ e z ∈ O) {g : ℕ} {x : Ix g → Y.Q} {n : Y.Q → Ix g → ℚ_[p]} (hx : Y.IsSurfaceSystemOf O x) (h : wdCo O x n)
    (H : ∀ e, NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp Y.a) (tp Y.b) (φ e) (padicCyclotomicChar (r e) : ℤ_[p]ˣ)) :
    ∃ ρ : G →* Matrix (Ix g) (Ix g) ℚ_[p], Continuous ρ ∧ (∀ e, ρ e = wdM x n (φ e⁻¹)) ∧ ∀ e, ((padicCyclotomicChar (r e) : ℤ_[p]) : ℚ_[p]) • ((ρ e)ᵀ * J (Fin g) ℚ_[p] * ρ e) = J (Fin g) ℚ_[p] := by
  have c : ∀ e, Continuous (φ e) := fun e => ck.comp (.prodMk_right _)
  refine ⟨⟨⟨fun e => wdM x n (φ e⁻¹), wd_id h (by simp)⟩, fun a b => ?_⟩, continuous_pi fun k => h.con.comp_continuous (ck.comp (continuous_inv.prodMk continuous_const)) fun e => kp _ _ (h.mem k),
    fun _ => rfl, fun e => ?_⟩
  · refine Eq.trans ?_ (wd_mul h h (φ b⁻¹).toMonoidHom (c _) (kp _) x _ fun k => kp _ _ (h.mem k)).symm
    funext u
    simp
  · ext a b
    have := (shapiro_of_systemsCocyclesSecondHomology systemsCocyclesSecondHomology_holds p Y O g x hx).2 (φ e⁻¹) _ (c _) (fun v => ⟨fun q => by simpa using kp e _ q, kp _ v⟩) (H e⁻¹) _ _ (cocycle_homOfRationalCoordinates h (Pi.single a 1)) (cocycle_homOfRationalCoordinates h (Pi.single b 1))
    have u : zC p (padicCyclotomicChar (r e) : ℤ_[p]ˣ) * zC p (padicCyclotomicChar (r e⁻¹) : ℤ_[p]ˣ) = 1 := by
      rw [← map_mul, ← Units.val_mul, ← map_mul, ← map_mul]; simp
    have o := transpose_mul_J_mul_apply (wdM x n id) a b
    rw [wd_id h (α := id) fun _ => rfl, transpose_one, Matrix.one_mul, Matrix.mul_one, ← wd_id h (α := id) fun _ => rfl] at o
    rw [o, Matrix.smul_apply, transpose_mul_J_mul_apply]
    apply (algebraMap ℚ_[p] ℂ_[p]).injective
    simp only [sy, Function.comp, homOfRationalCoordinates_single] at this
    simp only [sy, smul_eq_mul, map_mul, map_neg, map_sum, map_sub]
    erw [this]
    rw [mul_neg, ← mul_assoc]
    erw [u]
    rw [one_mul]
    rfl
theorem wd_sub {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {κ : E → Q → Q} {r : E → padicAbsGaloisGroup p} {S : Set E} (W : HasWeightsZeroOneAlong p κ r S)
    (G : Subgroup E) (h : ∀ e ∈ G, e ∈ S) : HasWeightsZeroOneAlong p (fun e : G => κ e) (fun e : G => r e) Set.univ := fun O f c => by
  refine Submodule.span_mono ?_ (W O f c)
  rintro ψ ⟨c, a, k, hk, w⟩
  exact ⟨c, a, k, hk, ((continuous_subtype_val.tendsto (1 : G)).eventually w).mono fun e w _ => w (h _ e.2)⟩
end ProPGrothendieck.MarkedSurfaceGroups
