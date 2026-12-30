import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Pullback
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Pairing
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.ChainMap
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.ShearCocycle
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamChainMap
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.KernelCoordinates
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}

theorem BlockSchwartzKernel.coef_zero {G Γ I J 𝒜 B Y : Type} [Group G] [Group Γ] [AddCommGroup B] [Module R B] {𝔉 : Fib G I} {D} {α : G →* Equiv.Perm 𝒜} {good f}
    {Ψ : Sys R Γ J B} {Φ : Sys R (G × Γ) (I × J) (Y → W)} {mv k ℓ} (h : 𝔉.IsPull α good Ψ Φ mv k ℓ) (hf : 𝔉.IsFam D α good f) {s b u t}
    (hb : b ∈ Ψ.sub s) (l : u ⊆ s) (no : ¬ 𝔉.ok t) : Pl.coef f ℓ (k b) u t = 0 := funext fun y => by_contra fun ne =>
  no ((hf.per _ (List.forall_mem_map.2 fun j m => (h.lat j b (h.base.sub_anti (by simp) (by simp [l m]) hb) y (right_ne_zero_of_smul ne)).1)).supp t
    (left_ne_zero_of_smul ne)).2.1

theorem BlockSchwartzKernel.lat_high (x : AmalgamFibre.AmalgamVertex n K) (t) (a₁ : GA K n) (y) :
    thetaLat X S (x.high t) (a₁, (X.emb (AmalgamFibre.mat (x.t - t))).val * st X x.t y) = mirrorLattices X S true x (a₁, y) := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul (lat p n S) a₁
  have := (thetaLat_move (S := S) X (.plain (levi (x.v.g, x.u))) (a₁, st X x.t y) 1 (AmalgamFibre.mat (x.t - t)))
  rw [one_smul, one_mul, inv_one, Units.val_one, Matrix.mul_one] at this
  simp only [mirrorLattices, e, ← st_eq]
  exact this.trans (thetaLat_lat X _ _ u.2).symm

theorem BlockSchwartzKernel.cup_high {M A B C : Type} [AddCommGroup M] (η : List (SubspaceFlagVertex K n) → C → M) {g t} {r : List (FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K)} {c c'} {x : A} {y : B}
    (h : ∀ v ⊆ r, (c : _ → A → C) (v.map (Prod.map id (AmalgamFibre.AmalgamVertex.high t))) x = (c' : _ → B → C) (v.map toBig) y) :
    cup g (fun r => η (r.map forget)) c ((r.map (Prod.map id (AmalgamFibre.AmalgamVertex.high t))).map (Prod.map id id)) x =
      cup g (fun r => η (r.map (forget ·.1))) c' (r.map toBig) y := by
  simp only [Prod.map_id, List.map_id, cup, List.length_map, ← List.map_take, ← List.map_drop, h _ (r.drop_subset _)]
  rw [List.map_map, List.map_map]
  exact congrArg (η · _) (List.map_congr_left fun x _ => Vx.ext rfl (by simp [forget, relabel, Set.image_image]))

set_option maxHeartbeats 600000 in
theorem theta_strict (κ : X.KroneckerData R) {H : Hyp n R X S} (h : H.Ok 1) {a f} (hf : f ∈ H.atLat a) (x : (AmalgamFibre.cover (R := R) X S 1 a .univ).Ch) :
    H.theta (kernel κ _ _) (H.mirrorChainMap 1 a .univ _ (Sys.map _ (H.mir 1 a .univ) id (fun φ z => φ z.2 • f z.1) x)) =
      (big n R X).pair H (deg K * n * (n + 1)) (bigKer κ) f (amalgamPullback R X S a true x) := by
  have : NeZero n := ⟨h.pos⟩
  refine LinearMap.congr_fun (f := H.theta _ ∘ₗ H.mirrorChainMap 1 a .univ _ ∘ₗ Sys.map _ _ _ _) (g := Dat.pair _ H _ _ f ∘ₗ amalgamPullback R X S a true)
    (Sys.hom_ext fun s ne φ m => ?_) x
  by_cases ok : AmalgamFibre.Ok X S a .univ s; swap
  · obtain rfl : φ = 0 := by simpa [ok] using m
    rw [Sys.of_zero, map_zero, map_zero]
  have hφ : ParabolicAmalgam.IsSchwartzOnS S φ := by simpa [ok, ParabolicAmalgam.mem_sch_iff_isSchwartzOnS] using m
  obtain ⟨x₀, s, rfl⟩ := List.exists_cons_of_ne_nil ne
  have kr : X.IsKernel (kernel κ n (n + 1)) := RankOneMeasure.kernel_cocycle X κ
  have kb := (isCocycle_bigKer (n := n) κ).1
  have fam := (X.isFund n (n + 1)).toIsFam
  have P := (PullbackLattices.isTransfer (X := X) (π := H.π) h.lev h.nil h.proper).isPull
  have Q := isPull_mirrorCorrespondence (X := X) a true h.lev (AmalgamFibre.fibGrp X S a) h.nil
  have m' : _ ∈ (H.high 1 .univ).sub ((x₀ :: s).map (AmalgamFibre.AmalgamVertex.high x₀.t)) := ParabolicAmalgam.chart_mem h (BlockSchwartzKernel.mem_tens hf hφ (Kron.pt X.P x₀.t))
  have key (a₁ y) := (congrArg (fun z => thetaKer (R := R) X S _ (a₁, z)) (show BlockSchwartzKernel.st X x₀.t y = stack (y.1, y.2 - Kron.pt X.P x₀.t ᵥ* y.1) by
    simp [BlockSchwartzKernel.st_eq, shift])).trans (BlockSchwartzKernel.thetaKer_chart h hf hφ (fun i j => ParabolicAmalgam.idem_mem.2 (by
      have := ParabolicAmalgam.pt_mem h.lev.wild (ok _ (.head _)).2.1 j
      rw [← map_inv, Blk.val_ad] at this
      simpa [Matrix.mul_apply, mulVec, dotProduct, Fin.eq_zero i, mul_right_comm _ (a.1.val _ _), -coe_units_inv] using this)) a₁ y)
  simp only [LinearMap.comp_apply]
  rw [(ParabolicAmalgam.isMap_tmul hf).map_of m, Hyp.mirrorChainMap, (isHom_mirrorChainMap h a _ _).1.desc_of (by rw [List.map_id]; exact ParabolicAmalgam.tmul_mem hf m), List.map_id,
    amalgamPullback, (isCo_pullCo a true h.lev h.nil).desc_of m, pullCo, Q.map_pull fam m _ fun _ => Sys.of_zero]
  refine ((isHom_theta h kr).1.desc_of m').trans (Fib.pull_eq_of_coef _ fun u l t r o => ?_)
  have hA := Pl.mem_cell.1 ((Fib.mem_pullable.1 (P.pullable fam m') _ (List.map_subset _ l)).2 t) (r.map (Prod.map id (AmalgamFibre.AmalgamVertex.high x₀.t)))
    ⟨by simpa using o.1, by rw [List.map_map]; exact o.2.1, by
      have := List.map_subset (AmalgamFibre.AmalgamVertex.high x₀.t) o.2.2; rwa [List.map_map] at this ⊢⟩
  have hB := (isMap_toBig a h.lev _).sub r o.1 _ (Pl.mem_cell.1 ((Fib.mem_pullable.1 (Q.pullable fam m) _ l).2 t) r o)
  rw [id_eq] at hB
  refine (BlockSchwartzKernel.cup_high H.low.of fun v le => funext fun a₁ => ?_).trans ((big_system_ok.isCap h _ kb hf).cap_of big_system_ok.valid_cov (isTransfer_one h).valid hB).symm
  by_cases k : (fib K n (n + 1)).ok t; swap
  · rw [BlockSchwartzKernel.coef_zero P fam m' (List.map_subset _ l) k, BlockSchwartzKernel.coef_zero Q fam m l k]
    exact (integ_zero (kr.dist _ trivial).empty).trans (ite_eq_right_iff.2 fun a => by
      simp only [Pi.zero_apply, zero_smul]; exact integ_zero (kb.dist _ a).empty).symm
  refine BlockSchwartzKernel.integ_high κ h.lev ok (.head _) (fun i a b => (k i a b).imp fun F h x m => h x (o.2.1 (List.map_subset _ le m)))
    (List.Subset.trans (List.map_subset _ le) o.2.2) (isSch_section_of_mem_tests hA a₁) (big_system_ok.isSchwartz_smul_zone h hf.1 (Dat.isSch hB) a₁) (fun y i => ?_) fun y e => ?_
  · simp only [Pl.coef, key]; simp [quotientKernelSection, zetaCorrespondence₃, i]
  simp only [Pl.coef, key, smul_assoc, List.map_map]
  refine congrArg₂ (fun l (w : H.W) => X.fund n (n + 1) l t • w) (List.map_congr_left fun x m => ?_) rfl
  rw [Function.comp, ← e x (l m), BlockSchwartzKernel.lat_high]

end ArtinAllFields.Zeta.DualThetaLift
