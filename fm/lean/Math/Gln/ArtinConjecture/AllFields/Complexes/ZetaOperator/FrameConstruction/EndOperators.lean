import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ChangeOfRings
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Operators
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.BoundaryValue
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.FrameConstruction
open Ch ArtinAllFields.Cx
variable {p n q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  {X : Side p K} {S T : Set (Pl K)} {φ : R →+* R'} {la : (Af K)ˣ → R}
  {H : Hyp n R X S} {H' : Hyp n R' X S} {χ : (Af K)ˣ →* Rˣ} {b : Bool} {κ : X.KroneckerData R} {κ' : X.KroneckerData R'} {c : R}

theorem exists_bdry (e : IsKroneckerKernelImage φ κ κ') (nil : IsNilpotent (p : R)) (S n b) : ∃ c : Rˣ, HasBdry κ' S n b (φ c) := by
  obtain ⟨c, -, k⟩ := boundary_map κ nil n b
  obtain ⟨u, k⟩ := k R' ⟨φ, alg_map nil φ⟩ κ' fun N => funext₂ (e N N)
  refine ⟨Units.map (algebraMap ℤ_[p] R).toMonoidHom u * c, ?_⟩
  change HasBdry κ' S n b (φ (algebraMap ℤ_[p] R u * c))
  rw [map_mul, alg_map nil, ← Algebra.smul_def]; exact k S

theorem one_map (e : IsKroneckerKernelImage φ κ κ') (lev : IsLev p S) (nil : IsNilpotent (p : R)) (cl : IsClassFn S la) :
    zetaOne κ' S (fun x => φ (la x)) = φ (zetaOne κ S la) := zetaOne_map κ lev nil ⟨φ, alg_map nil φ⟩ (e 1 1) cl

theorem hom_end (h : H.Ok χ) (b) : IsHom (-(deg K * n : ℕ)) (H.endMap χ b) := (h.isEquiv b).1

theorem exists_inv (h : H.Ok χ) (b) : ∃ g : H.low.Ch ⊗[R] (X.one S χ).Ch →ₗ[R] (H.edge χ b).Ch, IsHom (deg K * n : ℕ) g ∧
    Sim R (fun x => g (H.endMap χ b x)) (fun x => x) ∧ Sim R (fun x => H.endMap χ b (g x)) fun x => x :=
  let ⟨g, a, l, r⟩ := (h.isEquiv b).inv; ⟨g, a.cast (neg_neg _), .of l, .of r⟩

theorem sim_unit (h : H.Ok χ) (b) {u : Kˣ} (hu : IsSUnit S (princ u)) :
    Sim R (fun x : (H.edge χ b).Ch => ((χ (part S (princ u)) : R) - 1) • x) fun _ => 0 := by
  obtain ⟨g, hg, l, -⟩ := exists_inv h b
  have := ((sim_map (ord_low h).dg (ord_one h).dg (f := .id) (g := (χ (part S (princ u)) : R) • .id) (g' := .id) IsHom.id
    (.of (RankOneChains.htpy_unit X h.1 hu))).left hg).right (hom_end h b)
  simp only [TensorProduct.map_smul_right, TensorProduct.map_id, LinearMap.smul_apply, LinearMap.id_apply, map_smul] at this
  exact (((l.smul (ord_edge h b).dg _).symm.trans (this.trans l)).add (.refl fun x => -x)).congr (fun x => by module) fun x => (add_neg_cancel x).symm

variable (κ T la) in
def bv (x : (Af K)ˣ) : R := eps p .univ R x⁻¹ * zetaOne κ T fun h => la (x * h)

theorem cls_div (X : Side p K) (lev : IsLev p S) (nil : IsNilpotent (p : R)) (cl : IsClassFn S la) : IsClassFn S fun x => eps p .univ R x⁻¹ * la x := by
  simp only [map_inv]; exact cls_map₂ (cls_eps X lev nil) cl fun a b => a⁻¹.val * b

theorem zeta_bv_eq_sum (o : Ord X T H.low) (κ : X.KroneckerData R) (cl : IsClassFn T la) {ι : Type} [Fintype ι] {e : ι → (Af K)ˣ → R} {g : ι → (Af K)ˣ}
    (ce : ∀ i, IsClassFn T (e i)) (eq : ∀ x y, la (x * y) = ∑ i, e i x * la (g i * y)) (z) : X.zeta T (kernel κ n n) (bv T la κ) H.low z =
      ∑ i, zetaOne κ T (fun y => la (g i * y)) • X.zeta T (kernel κ n n) (fun x => eps p .univ R x⁻¹ * e i x) H.low z := by
  refine Eq.trans (congrArg (X.zeta T (kernel κ n n) · H.low z) (funext fun x => ?_)) ((o.lin κ z).sum _ _ fun i => cls_div X o.lev o.nil (ce i))
  rw [bv, funext (eq x), (lin_one κ o.lev o.nil).sum _ (e · x) fun i => cls_shift cl (g i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable (H) in
def tot : H.low.Ch ⊗[R] (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch →ₗ[R] H.low.Ch := (TensorProduct.rid R _).toLinearMap ∘ₗ (mass R X S).lTensor _

theorem tot_tmul (x y) : tot H (x ⊗ₜ y) = mass R X S y • x := by simp [tot]
theorem aug_apply (x) : H.aug b x = tot H (H.endMap 1 b x) := rfl

theorem tot_map {g : Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch} (e : ∀ y, mass R X S (g y) = c * mass R X S y) (f : Module.End R H.low.Ch) (z) :
    tot H (TensorProduct.map f g z) = c • f (tot H z) := by
  induction z with
  | zero => simp only [map_zero, smul_zero]
  | add _ _ a b => simp only [map_add, smul_add, a, b]
  | tmul x y => simp only [TensorProduct.map_tmul, tot_tmul, e, map_smul, mul_smul]

theorem Hom.aug {w : H.W →ₛₗ[φ] H'.W} (h : Hom H H' 1 1 w) (b x) : H'.aug b (change w _ _ x) = change w H.low H'.low (H.aug b x) := by
  have m : ∀ y, mass R' X S (RankOneChains.chg X S 1 φ 1 y) = φ (mass R X S y) := RankOneChains.gen_ind X h.src.1 (fun a c s => by
    rw [map_smulₛₗ (RankOneChains.chg X S 1 φ 1), RankOneChains.chg_gen X h.src.1 fun x => (h.chr x).symm, map_smul, map_smul, RankOneChains.mass_gen X h.src.1, RankOneChains.mass_gen X h.tgt.1]
    split_ifs <;> simp) fun x y a b => by simp only [map_add, a, b]
  have : H'.endMap 1 b (change w _ _ x) = TensorProduct.map (change w H.low H'.low) (RankOneChains.chg X S 1 φ 1) (H.endMap 1 b x) := by
    obtain ⟨W, π, 𝓘⟩ := H'
    obtain rfl : 𝓘 = H.𝓘 := h.types
    exact h.src.endMap_change h.tgt (Set.mem_singleton b) w h.π h.chr x
  rw [aug_apply, aug_apply, this]
  induction H.endMap 1 b x with
  | zero => simp only [map_zero]
  | add _ _ a b => simp only [map_add, a, b]
  | tmul x y => simp only [TensorProduct.map_tmul, tot_tmul, m, map_smulₛₗ]

variable (h : H.Ok 1)
include h

theorem hom_tot : IsHom 0 (tot H) := by
  have hM := (ord_low h).dg
  have hN := (ord_one h).dg
  refine ⟨fun n x m => KunnethModels.X_le hM hN ((DifferentialGrading.X (n + 0)).comap (tot H).toAddMonoidHom) (fun i j e x a y b => ?_) m,
    KunnethModels.ind₂ hM hN (fun i j x a y _ => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  · rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, tot_tmul]
    by_cases z : (j : ℤ) = 0
    · rw [show n + 0 = i by omega]; exact hM.smul_mem _ a
    · rw [RankOneChains.mass_deg X h.1 z b, zero_smul]; exact zero_mem _
  · simp only [d_tmul hM hN a, map_add, map_zsmul, tot_tmul, RankOneChains.mass_d X h.1, zero_smul, smul_zero, add_zero, hM.d_smul]

theorem hom_aug (b) : IsHom (-(deg K * n : ℕ)) (H.aug b) := ((hom_tot h).comp (hom_end h b)).cast (add_zero _)

theorem exists_point (b) : ∃ pt : H.low.Ch →ₗ[R] (H.edge 1 b).Ch, IsHom (deg K * n : ℕ) pt ∧ Sim R (fun x => H.aug b (pt x)) fun x => x := by
  obtain ⟨g, hg, -, r⟩ := exists_inv h b
  have k := hom_tmul (ord_low h).dg (ord_one h).dg (e := 0) (y := RankOneChains.gen X S 1 1 [default]) (Sys.of_mem rfl) (by rw [RankOneChains.d_gen X h.1]; simp [cob, RankOneChains.gen])
  exact ⟨_, hom_comp hg k, ((r.left (hom_tot h)).right k).congr (fun _ => rfl) fun x => by simp [tot_tmul, RankOneChains.mass_gen X h.1]⟩

theorem aug_zeta (bd : HasBdry κ S n b c) (lev : IsLev p T) (le : S ⊆ T) (cl : IsClassFn T la) :
    Sim R (fun x => H.aug b (X.zeta T (kernel κ _ _) la (H.edge 1 b) x)) fun x => c • X.zeta T (kernel κ n n) (bv T la κ) H.low (H.aug b x) := by
  obtain ⟨ι, _, e, g, ce, eq⟩ := cls_decomp X lev.finite cl
  refine ((Sim.of (bd H 1 h T lev le ι la e _ (fun i => ⟨ce i, cls_shift cl (g i)⟩) eq)).left (hom_tot h)).congr (fun _ => rfl) fun x => ?_
  simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, zeta_bv_eq_sum ((ord_low h).mono lev le) κ cl ce eq, aug_apply,
    fun i => tot_map (H := H) (RankOneChains.mass_zeta X h.1 κ lev le (cls_shift cl (g i)))]

theorem aug_hecke {v : Pl K} (hv : v ∉ S) (i x) : H.aug b (hecke v (i + 1) (H.edge 1 b) x) =
    (Ideal.absNorm v.asIdeal : R) ^ (i + 1) • hecke v (i + 1) H.low (H.aug b x) - (Ideal.absNorm v.asIdeal : R) ^ i • hecke v i H.low (H.aug b x) := by
  have m (k y) : mass R X S (hecke v k (X.one S 1) y) = (if k = 0 then 1 else if k = 1 then -1 else 0) * mass R X S y := by
    rw [RankOneChains.hecke_eq X h.1 hv]; split_ifs <;> simp [RankOneChains.mass_tr X h.1]
  refine (congrArg (tot H) (LinearMap.congr_fun (h.endMap_hecke (Set.mem_singleton b) hv (i + 1)) x)).trans ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, tot_map (m _), aug_apply]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun j l => by
    have := Finset.mem_range.1 l
    rw [if_neg (by omega), if_neg (by omega), zero_smul, smul_zero]]
  simp [sub_eq_neg_add]

end ArtinAllFields.Zeta.FrameConstruction
