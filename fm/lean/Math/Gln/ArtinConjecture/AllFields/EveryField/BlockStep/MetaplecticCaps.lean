import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.LeviCap
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.WholeComplex
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.TwistCommutator
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLiftBoundary
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.Defs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open Ch _root_.ArtinAllFields.Cx Sh ArtinAllFields.Zeta
variable {p n M Q q r : ℕ} [Fact p.Prime] {K R R' : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing R'] [Algebra ℤ_[p] R']
  [NeZero q] {X : Side p K} {S : Set (Pl K)} {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K}

def DifferentialVanishesOnKernel (H : Hyp n R X S) (k : ℤ) (f : (H.edge 1 false).Ch → H.low.Ch) : Prop := ∃ (N : Module.End R H.low.Ch) (Θ : (H.high 1 .univ).Ch →ₗ[R] H.low.Ch),
  IsHom (-k) N ∧ IsHom (-((deg K * n : ℕ) + k)) Θ ∧ FrameConstruction.Sim R f fun x => N (H.aug false x) + Θ (FrameConstruction.endIn H 1 false x)

namespace MetaplecticCaps
open FrameConstruction
variable {H : Hyp n R X S} {e : ℤ} {f f' : (H.edge 1 false).Ch → H.low.Ch}

theorem dies_of_sim (s : Sim R f' f) : DifferentialVanishesOnKernel H e f → DifferentialVanishesOnKernel H e f' := fun ⟨_, _, a, b, c⟩ => ⟨_, _, a, b, s.trans c⟩
theorem dies_comp_left_of_isHom {F : Module.End R H.low.Ch} {e'} (hF : IsHom (-e') F) : DifferentialVanishesOnKernel H e f → DifferentialVanishesOnKernel H (e + e') fun x => F (f x) := fun ⟨N, Θ, a, b, c⟩ =>
  ⟨F ∘ₗ N, F ∘ₗ Θ, (hF.comp a).cast (by ring), (hF.comp b).cast (by ring), (c.left hF).trans (.of_eq fun _ => map_add ..)⟩

variable (H e) in
def dead : Submodule R ((H.edge 1 false).Ch → H.low.Ch) where
  carrier := {f | DifferentialVanishesOnKernel H e f}
  zero_mem' := ⟨0, 0, .zero, .zero, .of_eq (by simp)⟩
  add_mem' := fun ⟨N, Θ, a, b, c⟩ ⟨N', Θ', a', b', c'⟩ => ⟨N + N', Θ + Θ', a.add a', b.add b', (c.add c').trans (.of_eq fun _ => add_add_add_comm ..)⟩
  smul_mem' r _ h := add_zero e ▸ dies_comp_left_of_isHom (e' := 0) (F := r • (LinearMap.id : Module.End R H.low.Ch)) (IsHom.id.smul (RankOneChains.isDifferentialGraded_low_chains H) r) h

theorem hom_mass (h : H.Ok 1) : IsHom 0 (con (A := H.low.Ch) (mass R X S)) := hom_tot h

theorem hom_massAt (h : H.Ok 1) (c) : IsHom 0 (con (A := H.low.Ch) (RankOneChains.massAt R X S c)) := by
  classical
  have hM := (ord_low h).dg
  have hN := (ord_one h).dg
  have de : RankOneChains.LatticeCoefficients.Dens (RankOneChains.massAt R X S c) fun ℓ => if ↑ℓ = c then 1 else 0 := fun _ _ => by rw [RankOneChains.massAt_gen X h.1]; grind
  have t (x : H.low.Ch) (y) : con (RankOneChains.massAt R X S c) (x ⊗ₜ y) = RankOneChains.massAt R X S c y • x := rfl
  refine ⟨fun n x m => KunnethModels.X_le hM hN ((DifferentialGrading.X (n + 0)).comap (con (RankOneChains.massAt R X S c)).toAddMonoidHom) (fun i j e x a y b => ?_) m,
    KunnethModels.ind₂ hM hN (fun i j x a y _ => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  · rw [AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe, t]
    by_cases z : (j : ℤ) = 0
    · rw [show n + 0 = i by omega]; exact hM.smul_mem _ a
    · rw [de.deg h.1 z b, zero_smul]; exact zero_mem _
  · simp only [d_tmul hM hN a, map_add, map_zsmul, t, de.map_d h.1, zero_smul, smul_zero, add_zero, hM.d_smul]

theorem sim_sum {ι : Type} {I : Finset ι} {f g : ι → (H.edge 1 false).Ch → H.low.Ch} (s : ∀ a ∈ I, Sim R (f a) (g a)) : Sim R (fun x => ∑ a ∈ I, f a x) fun x => ∑ a ∈ I, g a x :=
  (Sim.sum I.attach fun a => s a.1 a.2).congr (fun _ => (I.sum_attach _).symm) fun _ => (I.sum_attach _).symm

theorem bockstein_first_cap {τ : Chr q K} (ok : RankOneChains.Ok p S (1 : (Af K)ˣ →* Rˣ)) (cy : IsCyc R q) (z : (q : R) = 0) (sm : IsLocallyConstant (τ ∘ part S)) {κ} (b : RankOneChains.IsCap (R := R) X S 1 τ 1 κ) :
    Sim R (capOne 1 X S (cOne (R := R)) τ) ⇑((-1 : R) • κ) := by
  have I : BocksteinCap.Inv (X.one S (1 : (Af K)ˣ →* Rˣ)) fun s => (BocksteinCap.letter (s.map fun v => τ (part S (princ v.g.det))) : R) := ⟨X.valid_sys, fun γ s => by
    have e (v) : ((X.one S (1 : (Af K)ˣ →* Rˣ)).act γ v).g = γ * v.g := rfl
    rcases s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp only [List.map, BocksteinCap.letter, e, map_mul, mul_div_mul_left_eq_div]⟩
  refine .trans (.of_eq (LinearMap.congr_fun (g := (-1 : R) • BocksteinCap.cp _ _ _) (Sys.hom_ext fun s _ f m => ?_))) ((Sim.of (bockstein_cap_rank_one X ok cy sm one_le_two b).symm).smul X.valid_sys.isDifferentialGraded₂ (-1))
  rw [capOne, ((isGauge_one τ).isCap (isClass_one z).1).cap_of X.valid_sys X.valid_sys m, LinearMap.smul_apply, BocksteinCap.cp, (I.isCo 1).desc_of m, List.map_id, BocksteinCap.capCo, Ch.aw]
  by_cases l : s.length - 1 = 0
  · simp [l]
  obtain ⟨v, w, e⟩ := List.length_eq_two.1 (show (s.drop (s.length - (1 + 1))).length = 2 by simp; omega)
  obtain ⟨φ, h⟩ : ∃ f : ZMod q →+* R, ∀ x, (x.val : R) = f x := ⟨ZMod.castHom (ringChar.dvd z) R, by simp⟩
  rw [e, smul_smul, ← ((X.one S 1).isCo_of.lin (s.take (s.length - 1))).smul _ f m]
  refine congrArg _ (funext fun a => congrArg (· * f a) ?_)
  simp only [List.map, cOne, BocksteinCap.letter, Int.cast_natCast, h, ta, map_inv, toAdd_inv, toAdd_div, map_sub, map_neg]; ring

variable (h : Modp H u 0 τ ψ) (κ : X.KroneckerData R) {la : (Af K)ˣ → R} (po : RankOneChains.IsPolar p S la)
include h

include po in
theorem zeta_aug_zeta_mem_dead {c : Module.End R (H.edge 1 false).Ch} (hc : IsHom (-e) c) {F : Module.End R (H.high 1 .univ).Ch} (hF : IsHom (-e) F) (s : Sim R (fun x => endIn H 1 false (c x)) fun x => F (endIn H 1 false x)) :
    (fun x => X.zeta S (kernel κ n n) (fun _ => 1) H.low (H.aug false (c (X.zeta S (kernel κ _ _) la (H.edge 1 false) x)))) ∈ dead H e := by
  obtain ⟨a, t⟩ := theta_edge κ h.ok false
  have th := (isHom_theta h.ok (isKernel κ (N₁ := n) (N₂ := n + 1))).2
  simp only [RankOneMeasure.eps_eq_one X h.ch, Units.val_one, ite_self] at t
  refine (Submodule.smul_mem_iff' _ a).1 ⟨0, H.theta (kernel κ _ _) ∘ₗ F ∘ₗ X.zeta S (kernel κ _ _) la _, .zero, (th.comp (hF.comp ((ord_high h.ok _).hom κ po.cls))).cast (by ring),
    ((((Sim.of t.symm).right hc).trans (s.left th)).right ((ord_edge h.ok false).hom κ po.cls)).congr (fun _ => rfl) fun x => ?_⟩
  rw [(comm_endIn h.ok false).zeta ((ord_edge h.ok false).std κ po.cls) le_rfl]; exact zero_add _

include po in
theorem dies_con_massAt (j) : DifferentialVanishesOnKernel H 0 fun x => con (RankOneChains.massAt R X S j) (H.endMap 1 false (X.zeta S (kernel κ _ _) la (H.edge 1 false) x)) := by
  have hE := (ord_low h.ok).dg
  obtain ⟨ι, _, e, g, ce, eq⟩ := cls_decomp X h.ok.lev.finite po.cls
  obtain ⟨c, -, bd⟩ := boundary κ S n false
  obtain ⟨z, hz, bd⟩ : ∃ z : ι → Module.End R H.low.Ch, (∀ i, IsHom 0 (z i)) ∧ Sim R (fun x => H.endMap 1 false (X.zeta S (kernel κ _ _) la _ x))
      fun x => ∑ i, TensorProduct.map (z i) (X.zeta S (kernel κ 1 1) (fun y => la (g i * y)) _) (H.endMap 1 false x) :=
    ⟨fun i => c.val • X.zeta S (kernel κ n n) (fun x => eps p .univ R x⁻¹ * e i x) _, fun i => ((ord_low h.ok).hom κ (cls_div X h.ok.lev h.ok.nil (ce i))).smul hE c,
      (Sim.of (bd H 1 h.ok S h.ok.lev le_rfl ι la e _ (fun i => ⟨ce i, cls_shift po.cls (g i)⟩) eq)).congr (fun _ => rfl) fun x => by
        simp only [Function.comp_apply, TensorProduct.map_smul_left, Finset.smul_sum, LinearMap.sum_apply]⟩
  choose a ha using fun i => RankOneChains.massAt_zeta X h.ok.1 κ h.ch h.basis.pic (la := fun y => la (g i * y)) (polar_map h.ok.lev po (.id R) (g i))
  refine dies_of_sim ((bd.left (hom_massAt h.ok j)).trans (.of_eq fun x => ?_))
    ((dead H 0).sum_mem (t := .univ) fun i _ => Submodule.smul_mem _ (a i) ⟨z i, 0, hz i, .zero, .refl _⟩)
  simp only [map_sum, Finset.sum_apply, Pi.smul_apply, LinearMap.zero_apply, add_zero, Hyp.aug, LinearMap.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction H.endMap 1 false x with
  | zero => simp
  | tmul x y => simp [con, ha, mul_smul]
  | add x y a b => simp only [map_add, a, b, smul_add]

theorem aug_cap {cap} (hc : EdgeCaps (H := H) (b := false) 0 τ cap) (i) {F : Module.End R (X.one S (1 : (Af K)ˣ →* Rˣ)).Ch} (a : R)
    (s : ∀ κ, RankOneChains.IsCap (R := R) X S 1 (τ (i.getD 0)) (if i = none then 2 else 1) κ → Sim R F ⇑(a • κ)) :
    Sim R (fun x => con (mass R X S ∘ₗ F) (H.endMap 1 false x)) fun x => a • H.aug false (cap i x) := by
  obtain ⟨c, b⟩ := (RankOneChains.isRed X (χ := 1) (h.quo (i.getD 0)).src.1 fun x => ((h.quo _).chr x).symm).exists_isIteratedBockstein h.cyc (if i = none then 2 else 1)
  refine .trans ((((sim_map (ord_low h.ok).dg (ord_one h.ok).dg (f := .id) .id (s c ⟨_, (h.isDef _).val, b⟩)).left (hom_mass h.ok)).right (EndMap.isEquiv h.ok false).1).congr (fun x => ?_) fun x => ?_)
    ((((h.quo _).cap_end h.cyc (hc i) b).left (hom_mass h.ok)).smul (ord_low h.ok).dg a).symm
  · rw [con, LinearMap.lTensor_comp]; rfl
  · rw [TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul]; rfl

variable {B : Blk (n + 1) M K} (hB : ∀ v, ¬ B.Has v n) {ζ : K} {k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q} (co : Meta.IsCocycle X S B ζ k) {G : Type} [Group G] {𝔅 : Set (GA K n × G × R)} {V : Rep.{0} R G}
  (ab : Absorbs p S 𝔅 (stab k)) (hH : H = ⟨V, indSub 𝔅 V, ∅, ∅⟩) (ku : ∀ a m, (kL k (sc (u a)) m).cast = (ψ a (X.cls m.1)).toAdd)
include co ab hH ku

theorem sees (a) : Sees H (ψ a) := by
  have e (j) (m : j ∈ stab k) : ψ a (X.cls j.1) = 1 := Multiplicative.toAdd.injective (by
    have : kL k (sc (u a)) j = kL k (sc (u a)) 1 := by simpa only [kL, map_one, one_mul] using m (levi (sc (u a))) 1
    rw [← ku a j, this, ku a 1, Prod.fst_one, map_one, map_one])
  have e' (T) (j : GA K n) (m : ArtinAllFields.Cx.Blk.pm T (j, 1) ∈ stab k) : ψ a (X.cls (part T j)) = 1 := by simpa only [ArtinAllFields.Cx.Blk.pm, MonoidHom.coe_prodMap, Prod.map] using e _ m
  subst hH
  refine ⟨h.basis.cls a, fun j m => e' _ _ (ab.off (j, 1) ⟨m, one_mem _⟩), fun w f m => ⟨fun b i g => ?_, ?_, m.2.2.imp fun _ h => ⟨h.1, fun a n => smul_eq_zero_of_right _ (h.2 a n)⟩⟩⟩
  · beta_reduce
    rw [map_smul, smul_comm, m.1 b i g, map_mul, map_mul, map_mul, e' _ _ (ab.fst b i), mul_one]
  filter_upwards [m.2.1, ((h.basis.cls a).smooth.comp_continuous ((Lc.continuous_cls X).comp (Lc.continuous_part S))).eventually_eq (1 : GA K n)] with x b c g
  simp only [Function.comp_apply, map_one] at c
  simp only [map_mul, b, c, one_mul]

include hB

theorem lemma_one [Fintype (RankOneChains.Pic X S)] {g I} {c : _ → R} (cl : IsClass (g + 1) c) (nf : HasNf X S k u τ g c I) :
    ∃ (D : Module.End R (H.edge 1 false).Ch) (F : Module.End R (H.high 1 .univ).Ch) (N : _ → Module.End R H.low.Ch),
      IsHom (-(g + 1 : ℕ)) D ∧ IsHom (-(g + 1 : ℕ)) F ∧ (∀ i, IsHom (-(g + 1 : ℕ)) (N i)) ∧ endIn H 1 false ∘ₗ D = F ∘ₗ endIn H 1 false ∧
      Sim R (fun x => H.aug false (D x)) fun x => ∑ i, N i (con (RankOneChains.massAt R X S i) (H.endMap 1 false x)) +
        ∑ a ∈ I, mulCls H (ψ a) (·.toAdd.val) (con (mass R X S ∘ₗ capOne (g + 1) X S c (τ a)) (H.endMap 1 false x)) := by
  have of (a) {s f} := (sees h co ab hH ku a).of (·.toAdd.val) (s := s) (f := f)
  have ep := RankOneMeasure.eps_eq_one X h.ch X.P
  subst hH
  have st : X.IsStep S (indSub 𝔅 V) 1 ⟨∅, ∅⟩ := h.ok
  obtain ⟨F, hF, e⟩ := cap_endIn co ab hB ep st cl
  obtain ⟨N, L, hN, s, eq⟩ := levi_cap co ab st h.basis cl nf (fun a => mulCls ⟨V, indSub 𝔅 V, ∅, ∅⟩ (ψ a) (·.toAdd.val)) fun ℓ a s f m =>
    (of a m).trans (congrArg _ (funext fun y => congrArg (· • f y) (by
      rw [← ku a (y, ℓ), ZMod.cast_eq_val, ZMod.val_natCast]
      conv_rhs => rw [← Nat.div_add_mod (ZMod.val _) p, Nat.cast_add, Nat.cast_mul, h.ch, zero_mul, zero_add])))
  have D (A A') := (isGauge_rel (V := V) co ab hB ep A A').isCocycle cl
  refine ⟨_, F, N, (D _ _).isHom X.valid_rel X.valid_rel, hF, hN, e, ((((Sim.of (toLevi_cap co ab st.1 hB st cl g.succ_ne_zero (D _ _).1)).trans
    (s.right (EndMap.isEquiv_toLevi st false).1)).left st.kunneth.2.2.1).left (hom_mass h.ok)).congr (fun _ => rfl) fun x => ?_⟩
  have := LinearMap.congr_fun eq (X.toLevi S false _ 1 _ _ x)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply] at this
  exact this.symm

include po in
theorem dies_of_isClass {g I} {c : _ → R} (cl : IsClass (g + 1) c) (nf : HasNf X S k u τ g c I) {cap} (hc : EdgeCaps (H := H) (b := false) 0 τ cap) (j : Fin (r + 1) → CyclicPatchedModules.Cap r) (w : Rˣ)
    (dg : ∀ a, (CyclicPatchedModules.capDeg (j a) : ℤ) = (g + 1 : ℕ))
    (s : ∀ a ∈ I, Sim R (fun x => con (mass R X S ∘ₗ capOne (g + 1) X S c (τ a)) (H.endMap 1 false x)) fun x => w.1 • H.aug false (cap (j a) x)) :
    DifferentialVanishesOnKernel H (g + 1 : ℕ) fun x => ∑ a ∈ I, X.zeta S (kernel κ n n) (fun z => ((ψ a z).toAdd.val : R)) H.low (H.aug false (cap (j a) (X.zeta S (kernel κ _ _) la (H.edge 1 false) x))) := by
  have := RankOneChains.finite_pic X S
  have := Fintype.ofFinite (RankOneChains.Pic X S)
  obtain ⟨D, F, N, hD, hF, hN, e, l⟩ := lemma_one h hB co ab hH ku cl nf
  obtain ⟨cW, hW⟩ := h.exists_caps .univ
  have se := sees h co ab hH ku
  have hZ := (ord_low h.ok).hom κ (cls_map po.cls fun _ => (1 : R))
  have d₁ := dies_of_sim (((l.trans ((Sim.refl _).add (sim_sum fun a m => (s a m).left ((se a).hom (·.toAdd.val))))).symm.left hZ).right ((ord_edge h.ok false).hom κ po.cls)) (zeta_aug_zeta_mem_dead h κ po hD hF (.of_eq (LinearMap.congr_fun e)))
  have d₂ (i) := dies_comp_left_of_isHom (e' := 0) hZ (dies_comp_left_of_isHom (hN i) (dies_con_massAt h κ po i))
  have d₃ (a) := dies_comp_left_of_isHom (e' := 0) ((se a).hom (·.toAdd.val)) (zeta_aug_zeta_mem_dead h κ po (h.hom_edgeCap hc (j a)) (h.hom_cap hW (j a)) (h.cap_endIn hc hW (j a)))
  simp only [add_zero, zero_add, dg] at d₂ d₃
  refine ((dead H _).smul_mem_iff' w).1 (dies_of_sim (.of_eq fun x => ?_)
    ((dead H _).sub_mem (Submodule.sum_mem _ (t := I) fun a _ => Submodule.smul_mem _ w.1 (d₃ a)) ((dead H _).sub_mem d₁ (Submodule.sum_mem _ (t := .univ) fun i _ => d₂ i))))
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, map_add, map_sum, map_smul, (se _).comm h.ok h.ch κ, Units.smul_def, Finset.smul_sum, smul_add, Finset.sum_add_distrib]
  abel
end MetaplecticCaps

theorem differentialVanishesOnKernel_cap {B : Blk (n + 1) M K} (hV : B.V ⊆ wild p K) (hB : ∀ v, ¬ B.Has v n) (co : ∀ ζ, IsPrimitiveRoot ζ p → ∃ k, Meta.IsCocycle (q := q) X S B ζ k)
    {G : Type} [Group G] {𝔅 : Set (GA K n × G × R)} (V : Rep.{0} R G) (off : ∀ a : GA K n, (part Sᶜ a, 1, 1) ∈ 𝔅)
    (fine : ∀ b ∈ 𝔅, ∃ g t, B.IsTri X (levi (part S b.1, 1)) g t ∧ g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q)
    {H : Hyp n R X S} (hH : H = ⟨V, indSub 𝔅 V, ∅, ∅⟩) (h : FrameConstruction.Modp H u 0 τ ψ) {cap : CyclicPatchedModules.Cap r → Module.End R (H.edge 1 false).Ch} (hc : FrameConstruction.EdgeCaps 0 τ cap)
    (κ : X.KroneckerData R) {la : (Af K)ˣ → R} (po : RankOneChains.IsPolar p S la) :
    let f a c x := X.zeta S (kernel κ n n) (fun z => ((ψ a z).toAdd.val : R)) H.low (H.aug false (cap c (X.zeta S (kernel κ _ _) la (H.edge 1 false) x)))
    DifferentialVanishesOnKernel H 1 (fun x => ∑ a, f a (some a) x) ∧ DifferentialVanishesOnKernel H 2 (f 0 none) := by
  obtain ⟨ζ, pr, kum⟩ := h.basis.kummer
  obtain ⟨k, co⟩ := co ζ pr
  have ab := MetaplecticCaps.absorbs co hB fine
  have ku (a) := co.unit (Matrix.GeneralLinearGroup.scalar (Fin 1) (u a)) (ψ a) (by rw [RankOneChains.RankOneCoordinates.det_scalar]; exact h.basis.unit a) (h.basis.cls a) (by rw [RankOneChains.RankOneCoordinates.det_scalar]; exact kum a)
  have z : (q : R) = 0 := by obtain ⟨e, rfl⟩ := h.basis.pow; simp [h.ch]
  refine ⟨MetaplecticCaps.dies_of_isClass h κ po hB co ab hH ku (MetaplecticCaps.isClass_one z) (MetaplecticCaps.nf_one co ab h.ok.lev h.basis z) hc some (-1) (fun _ => rfl)
    fun a _ => MetaplecticCaps.aug_cap h hc (some a) _ fun _ b => MetaplecticCaps.bockstein_first_cap h.ok.1 h.cyc z (h.basis.smooth a) b, ?_⟩
  have := MetaplecticCaps.dies_of_isClass h κ po hB co ab hH ku MetaplecticCaps.isClass_two (MetaplecticCaps.nf_two co ab h.ok.lev h.basis) hc (fun _ => none) 1 (fun _ => rfl) fun a m => MetaplecticCaps.aug_cap h hc none _ fun _ b => by
    rw [Finset.mem_singleton.1 m, Units.val_one, one_smul]; exact .of (MetaplecticCaps.bockstein_second_cap h.ok.1 h.cyc (h.basis.smooth 0) b)
  simp only [Finset.sum_singleton] at this; exact this

end ArtinAllFields.EF.BlockStep₂
