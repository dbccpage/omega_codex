import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.Transfer
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaNaturality
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S}

theorem isHom_theta (h : H.Ok 1) {c : Ker n (n + 1) K R} (hc : X.IsKernel c) :
    (H.high 1 .univ).IsCo (thetaCo X S c H.low.of) ∧ IsHom (-(deg K * n : ℕ)) (H.theta c) := by
  have : NeZero n := ⟨h.pos⟩
  have t := DualThetaLift.PullbackLattices.isTransfer (X := X) (π := H.π) h.lev h.nil h.proper
  exact ⟨(t.isCo hc.1 H.low.isCo_of).1, (t.isHom hc).cast (by simp only [dimX, deg]; push_cast; ring)⟩

theorem theta_change {R' : Type} [CommRing R'] [Algebra ℤ_[p] R'] (φ : R →ₐ[ℤ_[p]] R') {H' : Hyp n R' X S} (h : H.Ok 1) (h' : H'.Ok 1) (e : H'.𝓘 = H.𝓘)
    (w : H.W →ₛₗ[φ.toRingHom] H'.W) (hw : ∀ f ∈ H.π, w ∘ f ∈ H'.π) {c : Ker n (n + 1) K R} (hc : X.IsKernel c) (x) :
    H'.theta (fun s U => φ (c s U)) (change w _ _ x) = change w _ _ (H.theta c x) := by
  have : NeZero n := ⟨h.pos⟩
  have hε (u : (Af K)ˣ) : φ.toRingHom (eps p X.P R u) = eps p X.P R' u := φ.commutes _
  have hc' : X.IsKernel fun s U => φ (c s U) := by
    refine ⟨⟨by ext; simp [hc.nil], fun s a => (hc.dist s a).map φ.toRingHom.toAddMonoidHom, fun s U a t d => by simp [hc.supp s U a t d], ?_⟩,
      fun s l => by ext; simp [hc.deg s l], fun s U a t => by simpa [ArtinSoluble.Z.K.map_cob] using congrArg φ (hc.closed s U a t)⟩
    rintro _ ⟨γ, rfl⟩ s U a t
    refine .trans ?_ (congrArg φ (hc.sym _ ⟨γ, rfl⟩ s U a t))
    rw [map_mul φ]
    exact congrArg₂ _ (hε _).symm rfl
  have ch {N} {π : Submodule R (GA K N → H.W)} {π' : Submodule R' (GA K N → H'.W)} (k : ∀ f ∈ π, w ∘ f ∈ π') {A A'} (e : A' = A) :
      IsChange w (X.sys (coef S (cong p K N) π) A) (X.sys (coef S (cong p K N) π') A') :=
    ⟨rfl, fun _ _ => rfl, fun _ f ⟨a, b, c, C, d, z⟩ => ⟨fun x => k _ (a x), fun u hu x => congrArg w (b u hu x), c.mono fun _ h x => congrArg w (h x),
      C, d, fun x hx => (congrArg w (z x hx)).trans w.map_zero⟩, fun s f z => mem_vanish.2 fun a ha => (congrArg w (mem_vanish.1 z a (e ▸ ha))).trans w.map_zero⟩
  have m₁ : IsChange w H.low H'.low := ch hw (by rw [e])
  have m₂ : IsChange w (H.high 1 .univ) (H'.high 1 .univ) := by
    refine ch (fun f hf a => ⟨fun v => congrArg w ((hf a).1 v), fun t => ?_, ?_⟩) (by rw [e])
    · simp only [Function.comp_apply, (hf a).2.1, map_smulₛₗ, one_mul, MonoidHom.inv_apply, MonoidHom.pow_apply, ← map_pow, ← map_inv, hε]
    · simpa only [Function.comp_def, map_smulₛₗ, hε] using hw _ (hf a).2.2
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s f m =>
    have m' := m₂.sub s f m
    rw [m₂.of m, Hyp.theta, Hyp.theta, (isHom_theta h hc).1.desc_of m, (isHom_theta h' hc').1.desc_of m']
    refine ((DualThetaLift.PullbackLattices.isTransfer (X := X) (π := H.π) h.lev h.nil h.proper).toShape.isTr.compare hc.1 m (w ∘ ·) (fun _ _ => m₁.of)
      fun u _ t r _ mem r' _ => funext fun a => ?_).symm
    refine (Lc.integ_mapₛₗ (hc.dist _ trivial) ((Tr.mem_testsOn_iff_isSch.1 mem.1).1.comp (· a) rfl) w).symm.trans (congrArg _ (funext fun y => ?_))
    obtain ⟨T, A, B⟩ := ((DualThetaLift.PullbackLattices.thetaKer_sum X m).and (DualThetaLift.PullbackLattices.thetaKer_sum X m')).exists
    have ec {N} (g : GA K N) : φ.toRingHom (DualThetaLift.PullbackLattices.ec R X g) = DualThetaLift.PullbackLattices.ec R' X g := hε _
    simp only [Ch.Pl.coef, A, B, map_zsmul, map_sum, DualThetaLift.PullbackLattices.tm, apply_dite w, apply_ite w, map_zero, LinearMap.map_smulₛₗ, map_pow, ec, Function.comp_apply]

end ArtinAllFields.Zeta
