import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Descent.LocalRestriction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.RegularSections
open Filter Topology
namespace ArtinSoluble.L.Crys.Desc
open Blk Chars CrystallineBlocks

theorem cramer {R V n : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype n] [DecidableEq n] (b : Module.Basis n R V)
    (v : V [⋀^n]→ₗ[R] R) (t : n → V) (x : V) : v t • x = ∑ k, v (Function.update t k x) • t k := by
  rw [v.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply, smul_assoc, ← Finset.smul_sum]
  refine congrArg _ (b.ext_elem fun i => ?_)
  have := congrFun (Matrix.mulVec_cramer (b.toMatrix t) (b.repr x)) i
  simpa [b.det_apply, b.toMatrix_update, Matrix.mulVec, dotProduct, Matrix.cramer_apply, b.toMatrix_apply, mul_comm] using this.symm

set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S S' : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {X : Geo S} {X' : Geo S'} (E : X.Step X') {χ : S.X} (F : S.Frames) (F' : S'.Frames) {i j : ν}

def Almost (i : ν) (χ : S.X) : Prop := ∃ N ≠ 0, ∀ g, ((χ (S.π S.v g) : C) * S.ψ₀ (S.v, i) g) ^ N = (S.eps (S.π S.v g) : C) ^ N

theorem Almost.comp (h : Almost i χ) : Almost (S := S') i (χ.comp E.φ) := h.imp fun N h => ⟨h.1, fun g => by
  rw [χ_inc, Site.ψ₀, ψ_inc E, S'.eps_eq]
  exact (h.2 _).trans (by rw [S.eps_eq]; rfl)⟩

theorem Almost.off {k η} (h : Almost i χ) (ne : j ≠ i) (e : Shift k η (S.gal (S.v, j) χ)) : Off η := off_of fun m t _ _ => by
  by_contra n
  obtain ⟨N, N0, h⟩ := h
  have a := h (art _ (BlockBundleRank.P _))
  rw [S.eps_eq, padicCyclotomicCharacter₆, cyclotomicCharacter_artinMap, ← BlockBundleRank.ord, BlockBundleRank.ord_P, BlockBundleRank.P_val, ← map_natCast (algebraMap ℚ_[p] (S.K S.v)), Algebra.norm_algebraMap,
    zpow_neg, zpow_natCast, mul_inv_cancel₀ (NeZero.ne _), map_one, map_one, one_pow] at a
  have b := (collide e t n).2
  generalize (∑ σ, (m σ - t - k σ) : ℤ) = s at b
  refine S.generic S.v j i ne (BlockBundleRank.P _) rfl N (s * N) N0 ?_
  rw [zpow_mul, zpow_natCast, ← b, r_gal, ← one_mul (_ ^ N), ← a, ← mul_pow, mul_assoc]
  congr 2
  exact (map_mul ..).symm.trans (congrArg (fun u : Aˣ => IsJet.r (C := C) u.1) (mul_div_cancel (onUnits (S.ψ (S.v, i)) (BlockBundleRank.P _)) _))

theorem conj_of {η : (S.K S.v)ˣ →ₜ* Aˣ} {η' : (S'.K S'.v)ˣ →ₜ* Aˣ} (e : ∀ w, η' (recip w) = η (recip (weilInclusion E w))) (χ : S.X) :
    Conj 1 (ofChar (twist η (onUnits (S.π S.v)) χ)) (ofChar (twist η' (onUnits (S'.π S'.v)) (χ.comp E.φ))) := by
  refine ⟨fun w => by simp only [inv_one, one_mul, mul_one]; exact (weilInclusion E w).2, fun w => ?_⟩
  ext
  simp only [ofChar_apply, Blk.twist_apply, onUnits_recip, χ_inc, e, inv_one, one_mul, mul_one]; rfl

include E in
theorem pull_shift (j) : ∃ c : A, ∀ {δ η : (S.K S.v)ˣ →ₜ* Aˣ} {δ' η' : (S'.K S'.v)ˣ →ₜ* Aˣ} (s : Shift (S.gap (S.v, j)) δ η)
    (s' : Shift (S'.gap (S'.v, j)) δ' η') (a : Conj 1 (ofChar δ) (ofChar δ')) (b : Conj 1 (ofChar η) (ofChar η')) (x),
    b.pull ((F.F S.v).shift s x) = c • (F'.F S'.v).shift s' (a.pull x) := by
  choose c _ hc using (F.F S.v).exists_smul_l (F'.F S'.v) S.odd (s := 1) (j := IntermediateField.inclusion E.below.le) fun _ => rfl
  simp only [one_smul] at hc
  obtain ⟨d, e⟩ : ∃ d : ℂ_[p], ∏ σ, (F.F S.v).l σ ^ S.gap (S.v, j) σ = d • ∏ σ, (F'.F S'.v).l σ ^ S'.gap (S'.v, j) σ :=
    ⟨∏ σ, c σ ^ S.gap (S.v, j) σ, by rw [← prod_gap E (F'.F S'.v).l]; simp only [hc, smul_pow, Finset.prod_smul]⟩
  have e : ∏ σ, (F.F S.v).ell A σ ^ S.gap (S.v, j) σ = cp p A d • ∏ σ, (F'.F S'.v).ell A σ ^ S'.gap (S'.v, j) σ := by
    simpa [Frame.ell] using congrArg (Per.map (isHom_scalarMap p A)) e
  refine ⟨cp p A d, fun s s' a b x => ?_⟩
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  rw [Frame.shift, Frame.shift, IsPeriod.mul_cls _ hz, b.pull_cls (((F.F S.v).isPeriod s).mem hz), a.pull_cls hz,
    IsPeriod.mul_cls _ (a.mem hz), ← Blk.cls_smul _ (((F'.F S'.v).isPeriod s').mem (a.mem hz))]
  refine congrArg _ (funext₂ fun w i => ?_)
  simp [Matrix.mulVec, dotProduct, e]

theorem pull_cls (b : Conj 1 (ofChar (S.gal (S.v, j) χ)) (ofChar (S'.gal (S'.v, j) (χ.comp E.φ)))) {w} (h : w ∈ S.Z (S.v, j) χ) :
    b.pull (S.cls _ χ w) = S'.cls (S'.v, j) _ fun g => w (inc E g) := by
  obtain ⟨r, a, -, c⟩ := (isGal (S.v, j) χ).mat
  refine (b.pull_cls (gal_mem a (c h))).trans (congrArg _ (funext fun g => ?_))
  simp only [inv_one, one_mul, mul_one, one_smul]; rfl

include F' in
theorem exists_coords (P : BallNeighbourhood χ) (P' : BallNeighbourhood (χ.comp E.φ)) (le : P.r ≤ P'.r) {b : S'.β} (o : Off (twist (S'.δ b) (onUnits (S'.π b.1)) (χ.comp E.φ))) :
    ∃ t : Emb p (S'.K b.1) → ∀ ξ, S'.Block b ξ, (∀ σ, IsSec (monomials S'.G C) P'.U (t σ)) ∧
      ∀ s : ∀ ξ : S.X, S'.Block b (ξ.comp E.φ), IsSec (monomials S.G C) P.U s → ∃ (v : S.X → A) (a : _ → S.X → A),
        Approx P.U v ∧ (∀ σ, Approx P.U (a σ)) ∧ IsUnit (v χ) ∧ ∀ᶠ ξ in P.ballZariskiNhds, v ξ • s ξ = ∑ σ, a σ ξ • t σ (ξ.comp E.φ) := by
  classical
  have := isLocalRing C A
  obtain ⟨e⟩ := o.nonempty_basis S.odd
  choose t ht te using fun σ => (isFam_twist P'.aff (S'.δ b) (onUnits (S'.π b.1))).exists_sec S.odd P'.mem o.2 (e σ)
  refine ⟨t, ht, fun s hs => ?_⟩
  have lo (σ) : IsSec (monomials S.G C) P.U fun ξ : S.X => t σ (ξ.comp E.φ) := (ht σ).comp P.aff.unif (fun ξ : S.X => ξ.comp E.φ)
    (fun ξ h g _ => (h (E.φ g) trivial).trans le) (by rintro _ ⟨g, rfl⟩; exact (Approx.apply (E.φ g)).unif)
  have unit {ι : Type} {g : ι → A} (h : Ideal.span (.range g) = ⊤) : ∃ i, IsUnit (g i) := by
    by_contra! k
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_unique (h ▸ Ideal.span_le.2 (Set.range_subset_iff.2 k)))
  obtain ⟨N, g, hg, off, vol⟩ := hs.isFam.exists_vol S.odd (F'.B b.1)
  obtain ⟨m, hm⟩ := unit ((off χ P.mem).1 o)
  obtain ⟨v, hv, ev⟩ := vol _ lo m
  choose a ha ea using fun σ => vol (fun τ ξ => Function.update (t · (ξ.comp E.φ)) σ (s ξ) τ) (fun τ => by
    by_cases h : τ = σ
    · simpa only [h, Function.update_self] using hs
    · simpa only [Function.update_of_ne h] using lo τ) m
  refine ⟨v, a, hv.approx, fun σ => (ha σ).approx, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := unit ((F'.B b.1).span_vol o)
    rw [AlternatingMap.eq_smul_basis_det e ((F'.B b.1).vol _)] at hy
    rw [← ev χ P.mem o]
    simp only [te]
    exact hm.mul (isUnit_of_mul_isUnit_left hy)
  filter_upwards [CrystallineBlocks.eventually_mem P, (Site.reg_linear (P := P) (.of_approx (hg m).approx) (IsJet.r (C := C)).toLinearMap).ne
    ((CrystallineBlocks.isUnit_iff C).1 hm)] with ξ mem ne
  have o := (off ξ mem).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨m, rfl⟩) ((CrystallineBlocks.isUnit_iff C).2 ne))
  simp only [← ev ξ mem o, ← ea _ ξ mem o, mul_smul, ← Finset.smul_sum]
  exact congrArg _ (cramer (o.nonempty_basis S.odd).some ..)

theorem high (c : χ ∈ S.clean) (c' : χ.comp E.φ ∈ S'.clean) (sp : Almost i χ) (ne : j ≠ i) {k : ℕ → S.H S.v → C}
    (h : S.Spanned (F.blocks.hi (S.v, j)) χ k) : S'.Spanned (F'.blocks.hi (S'.v, j)) (χ.comp E.φ) fun n g => k n (inc E g) := by
  obtain ⟨P, d, w, x, hw, hx, hk⟩ := h
  obtain ⟨P', le⟩ := Site.exists_nbd_le_radius (S := S') (χ.comp E.φ) P.lt
  obtain ⟨t, ht, co⟩ := exists_coords E F' P P' le (b := (S'.v, j)) ((sp.comp E).off ne (S'.shift _ _))
  obtain ⟨W, hW⟩ : ∃ W : _ → S'.X → S'.H S'.v → A, W = fun σ ξ => CrystallineBlocks.rep (S'.v, j) ξ ((F'.F S'.v).shift (S'.shift (S'.v, j) ξ) (t σ ξ)) := ⟨_, rfl⟩
  have sec (σ) : P'.Sec (F'.blocks.hi (S'.v, j)) (W σ) := by
    subst hW
    exact ⟨(sec_rep c' ((ht σ).shift (F'.F S'.v) (S'.shift _))).1, (Site.eventually_clean c' P').mono fun ξ h => by
      rw [hi_eq F' h]; exact ⟨_, ⟨_, rfl⟩, rfl⟩⟩
  have one (l) : ∃ y : _ → S.X → C, (∀ σ, P.Reg (y σ)) ∧ ∀ᶠ ξ : S.X in P.ballZariskiNhds, ξ.comp E.φ ∈ S'.clean →
      ∀ g, red C (w l ξ) (inc E g) = ∑ σ, y σ ξ * red C (W σ (ξ.comp E.φ)) g := by
    obtain ⟨f, s, hf, f0, hs, es⟩ := CrystallineBlocks.exists_isSec F c (.inr (sp.off ne)) (hw l)
    obtain ⟨u, hu⟩ := pull_shift E F F' j
    have cδ := conj_of E (δ_inc E j)
    have cψ := conj_of E (η := onUnits (S.ψ (S.v, j))) (η' := onUnits (S'.ψ (S'.v, j))) fun w => by
      rw [onUnits_recip, onUnits_recip]; exact ψ_inc E j _
    obtain ⟨v, a, hv, ha, v0, ev⟩ := co _ (hs.pull cδ)
    have r {v : S.X → A} (h : Approx P.U v) : P.Reg fun ξ => IsJet.r (C := C) (v ξ) := Site.reg_linear (.of_approx h) (IsJet.r (C := C)).toLinearMap
    have den := (r hv).mul (.of_approx hf)
    have d0 := mul_ne_zero ((CrystallineBlocks.isUnit_iff C).1 v0) f0
    refine ⟨_, fun σ => (den.inv d0).mul ((BallNeighbourhood.Reg.const (IsJet.r (C := C) u)).mul (r (ha σ))), ?_⟩
    filter_upwards [es, ev, den.ne d0, (hw l).mem] with ξ es ev ne mem cl g
    have Z := Submodule.smul_of_tower_mem _ (f ξ) (F.blocks.hi_le _ _ mem)
    have e := ((pull_cls E (cψ ξ) Z).symm.trans (congrArg _ es.symm)).trans
      (hu (S.shift (S.v, j) ξ) (S'.shift (S'.v, j) (ξ.comp E.φ)) (cδ ξ) (cψ ξ) (s ξ))
    have e := congrArg (fun x => CrystallineBlocks.rep (S'.v, j) (ξ.comp E.φ) (v ξ • x)) e
    rw [map_smul, rep_cls cl (res_mem E Z), smul_comm (v ξ) u, ← map_smul, ev] at e
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_inv_mul_iff_mul_eq₀ ne]
    have e := congrArg (fun x => IsJet.r (C := C) (x g)) e
    simpa only [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, red_apply, hW, mul_assoc] using e
  choose y hy e using one
  let q := (Fintype.equivFin (Emb p (S'.K S'.v))).symm
  refine ⟨P', _, fun m => W (q m), fun m n => ∑ l, x l n * y l (q m) (S.seq χ n), fun m => sec _, fun m => .fun_sum fun l _ => ?_, ?_⟩
  · simpa only [mul_one] using (hx l).mul ((Site.tendsto_reg (hy l (q m))).isBigO_one C)
  filter_upwards [hk, Site.seq_gen c', (Site.tendsto_seq_zar P).eventually (eventually_all.2 e)] with n hk gen e
  rw [← seq_comp] at gen ⊢
  ext g
  simp only [hk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ gen.1, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, ← q.sum_comp]

end ArtinSoluble.L.Crys.Desc
