import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.BlockTriangular
noncomputable section
open scoped Classical
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc InductionInStages₄
variable {p N M : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (k : ℕ)

def twSub (π : Submodule R (GA K N → W)) : Submodule R (GA K N → W) :=
  π.comap (LinearMap.pi fun a => eps p S R (X.cls a) ^ k • LinearMap.proj a)

variable {X S k} {π : Submodule R (GA K N → W)} {f : GA K N → W} (δ : Fin N → (Af K)ˣ →* Rˣ)

theorem mem_twSub : f ∈ twSub X S k π ↔ (fun a => eps p S R (X.cls a) ^ k • f a) ∈ π := .rfl

theorem InductionInStages₄.smooth_tw (nil : IsNilpotent (p : R)) : (∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) ↔
    ∀ᶠ x in 𝓝 1, ∀ a, eps p S R (X.cls (x * a)) ^ k • f (x * a) = eps p S R (X.cls a) ^ k • f a :=
  eventually_congr <| (((eps_smooth S nil).comp_continuous (continuous_cls X)).eventually_eq 1).mono fun x (e : eps p S R (X.cls x) = _) => by simp [e]

theorem mem_coef_twSub (lev : IsLev p S) (nil : IsNilpotent (p : R)) :
    f ∈ coef S (cong p K N) (twSub X S k π) ↔ X.twist (fun x => ((eps p .univ R ^ k : (Af K)ˣ →* Rˣ) x : R)) f ∈ coef S (cong p K N) π := by
  change _ ↔ (fun a => eps p .univ R (X.cls a) ^ k • f a) ∈ _
  refine and_congr (forall_congr' fun x => ?_) (and_congr (forall₂_congr fun u m => ?_) (and_congr (smooth_tw nil) ?_))
  · rw [mem_twSub, ← π.smul_mem_iff' (eps p .univ R (X.cls x) ^ k)]
    simp only [map_mul, cls_part, InductionInStages₄.eps_part, Set.univ_inter, mul_pow, mul_smul, Pi.smul_def]
  · simp [cls_part, eps_unit (R := R) .univ S lev.wild (isSUnit_cls X S m)]
  · simp only [smul_eq_zero_iff_eq]

theorem InductionInStages₄.wt_tw (t) : X.wt S δ t = eps p S R (∏ i, t i) ^ k * X.wt S (fun i => eps p .univ R ^ k * δ i) t := by
  rw [BorelIwasawa.wt_apply, BorelIwasawa.wt_apply, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Additive.ofMul.injective ?_
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, InductionInStages₄.eps_part, Set.univ_inter, ofMul_mul, ofMul_inv]; abel

theorem twSub_flagged_eq_flagged_eps_pow : twSub X S k (X.principalSeriesAt W S δ) = X.principalSeriesAt W S fun i => eps p .univ R ^ k * δ i := by
  refine Submodule.ext fun f => mem_twSub.trans (forall₄_congr fun b t i a => ?_)
  simp only [← Units.smul_def, smul_comm (X.wt S δ t) (_ ^ k : Rˣ)]
  rw [wt_tw (k := k)]
  simp only [map_mul, cls_part, InductionInStages₄.eps_part, Set.inter_self, BorelIwasawa.cls_tri X i, mul_pow, mul_smul, smul_left_cancel_iff]

theorem twSub_par (nil : IsNilpotent (p : R)) (B : Sh.Blk N M K) (V : Rep.{0} R (GA K M)) :
    twSub X S k (indSub (parRel X S δ B) V) = indSub (parRel X S (fun i => eps p .univ R ^ k * δ i) B) (fstRep X k V) := by
  refine Submodule.ext fun f => mem_twSub.trans ?_
  have all (δ : Fin N → _ →* Rˣ) (P : _ → Prop) : (∀ b ∈ parRel X S δ B, P b) ↔
      ∀ b g t, B.IsTri X (part S b) g t → P (b, g, ((X.wt S δ t)⁻¹ * nu R X B g).val) :=
    ⟨fun h b g t i => h _ ⟨t, i, rfl⟩, by rintro h ⟨b, g, r⟩ ⟨t, i, e⟩; dsimp only at e; rw [e]; exact h b g t i⟩
  refine and_congr ?_ (and_congr (smooth_tw nil).symm ?_)
  · rw [all, all]
    refine forall₅_congr fun b g t i a => ?_
    have : eps p S R (X.cls b) = eps p .univ R (X.cls g) * eps p S R (∏ i, t i) := by
      have : part S g = g := ga_ext fun v => (evalGL_part ..).trans <| ite_eq_left_iff.2 fun n => by
        by_cases m : v ∈ B.V
        · refine Units.ext (Matrix.ext fun x y => .trans ?_ (i.block v m x y))
          simp [ev_entry, n, one_apply, (idx_mono v).injective.eq_iff]
        · rw [← i.at_, evalGL_part, if_neg m]
      rw [← this, cls_part, InductionInStages₄.eps_part, Set.univ_inter, ← map_mul, ← blk_cls i, cls_part, InductionInStages₄.eps_part, Set.inter_self]
    simp only [← Units.smul_def, fstRho_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, ← inv_smul_eq_iff, smul_smul]
    refine Eq.congr_left (congrArg (fun x : Rˣ => x • V.ρ g (f (a * b))) (Additive.ofMul.injective ?_))
    rw [wt_tw (k := k)]
    simp only [map_mul, this, mul_pow, ofMul_mul, ofMul_inv]; abel
  · simp only [all, smul_eq_zero_iff_eq]

end ArtinAllFields.EF.Sh.Face
