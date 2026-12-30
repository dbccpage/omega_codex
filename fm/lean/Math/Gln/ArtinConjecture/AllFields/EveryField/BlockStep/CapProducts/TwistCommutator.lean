import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.TorsorCap
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.CapCommutation
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.GroupRingBaseChange
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamChangeOfRings
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx ArtinAllFields.Zeta FrameConstruction Topology
variable {p n q r g : ℕ} [Fact p.Prime] [NeZero q] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)} {H : Hyp n R X S}
  {ψ : Chr p K}

variable (H ψ) in
structure Sees : Prop where
  cls : IsClassFn S ψ
  off : ∀ j ∈ cong p K n, ψ (X.cls (part Sᶜ j)) = 1
  mult : Mult H.π fun a => ψ (X.cls (part S a))

variable (H ψ) in
def mulCls (u : Multiplicative (ZMod p) → R) : Module.End R H.low.Ch := Sys.map _ _ id (X.twist fun x => u (ψ x))

theorem Mult.span {A W W' Y Z : Type} [CommRing A] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module A W'] [Fintype Z] [DecidableEq Z] {π : Submodule R (Y → W)} {φ : Y → Z}
    (h : Mult π φ) (w : W → W') (z : w 0 = 0) : Mult (.span A ((fun f a => w (f a)) '' (π : Set (Y → W)))) φ := fun u f m => by
  induction m using Submodule.span_induction with
  | zero => simp [← Pi.zero_def]
  | add _ _ _ _ a b => simp only [Pi.add_apply, smul_add]; exact add_mem a b
  | smul r _ _ a => simp only [Pi.smul_apply, ← smul_comm r]; exact Submodule.smul_mem _ r a
  | mem _ m =>
    obtain ⟨f, m, rfl⟩ := m
    rw [show (fun y => u (φ y) • w (f y)) = ∑ z, u z • fun y => w ((if φ y = z then 1 else 0 : R) • f y) by ext; simp [apply_ite w, z]]
    exact sum_mem fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (if · = z then 1 else 0) f m, rfl⟩)

namespace Sees
variable (h : Sees H ψ) (u : Multiplicative (ZMod p) → R)
include h

theorem mem {f} (m : f ∈ coef S (cong p K n) H.π) : (fun a => u (ψ (X.cls a)) • f a) ∈ coef S (cong p K n) H.π := by
  obtain ⟨a, b, c, e⟩ := m
  refine ⟨fun x => by simpa only [map_mul] using h.mult (fun z => u (ψ (X.cls x) * z)) _ (a x), fun j m x => by simp only [map_mul, h.off j m, b j m, mul_one], ?_,
    e.imp fun _ h => ⟨h.1, fun a n => smul_eq_zero_of_right _ (h.2 a n)⟩⟩
  filter_upwards [c, (h.cls.smooth.comp_continuous (Lc.continuous_cls X)).eventually_eq (1 : GA K n)] with x b c g
  simp only [Function.comp_apply, map_one] at c
  simp only [map_mul, b, c, one_mul]

theorem isMap : H.low.IsMap H.low id id (X.twist fun x => u (ψ x)) := by
  refine ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => funext fun _ => smul_add .., fun _ _ _ => funext fun _ => smul_comm ..⟩,
    fun γ _ _ f _ => funext fun a => ?_, fun _ _ _ => h.mem u, fun _ _ _ _ z => by rw [List.map_id]; exact fun a m => smul_eq_zero_of_right _ (z a m)⟩
  change u (ψ _) • f _ = u (ψ _) • f _
  rw [id_eq, map_mul X.cls, ← map_inv, X.cls_emb, mul_comm (princ _), h.cls.princ]

theorem hom : IsHom 0 (mulCls H ψ u) := (h.isMap u).isHom X.valid_sys X.valid_sys
theorem of {s f} (m : f ∈ coef S (cong p K n) H.π) : mulCls H ψ u (Sys.of _ s f) = Sys.of _ s fun a => u (ψ (X.cls a)) • f a := by rw [mulCls, (h.isMap u).map_of m, List.map_id]; rfl

theorem expand : mulCls H ψ u = ∑ z, u z • mulCls H ψ (if · = z then 1 else 0) := Sys.hom_ext fun s _ f m => by
  have := map_sum (H.low.isCo_of.lin s).lm (fun z => u z • ⟨_, h.mem (if · = z then 1 else 0) m⟩) .univ
  simp only [map_smul] at this
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, h.of _ m]
  exact .trans (congrArg (Sys.of _ s) (funext fun y => by simp only [Submodule.coe_sum, Submodule.coe_smul]; simp)) this

theorem zeta (ok : H.Ok 1) (κ : X.KroneckerData R) (x) : X.zeta S (kernel κ n n) (fun x => u (ψ x)) H.low x = ∑ z, u z • X.zeta S (kernel κ n n) (if ψ · = z then 1 else 0) H.low x := by
  simpa using ((ord_low ok).lin κ x).sum .univ u fun z => cls_map h.cls (if · = z then (1 : R) else 0)

theorem ext : Sees (H.ext q) ψ := ⟨h.1, h.2, h.mult.span (A := Cyc R q) (fun w => (1 : Cyc R q) ⊗ₜ[R] w) (TensorProduct.tmul_zero ..)⟩

theorem comm (ok : H.Ok 1) (ch : (p : R) = 0) (κ : X.KroneckerData R) (x) : mulCls H ψ (·.toAdd.val) (X.zeta S (kernel κ n n) (fun _ => 1) H.low x) =
    X.zeta S (kernel κ n n) (fun _ => 1) H.low (mulCls H ψ (·.toAdd.val) x) + X.zeta S (kernel κ n n) (fun z => (ψ z).toAdd.val) H.low x := by
  have _n : NeZero n := ⟨ok.pos⟩
  have U := hom_up (q := p) ok
  have h' := h.ext (q := p)
  obtain ⟨κ', e⟩ := exists_isKroneckerKernelImage κ ok.nil (algebraMap R (Cyc R p))
  let t : _ →* Cyc R p := MonoidAlgebra.of R _
  have o : X.IsOrd S (H.ext p).low := .sys _ _ (X.isSupp_allow ok.lev)
  have tw := LinearMap.congr_fun (X.zeta_twist ((ord_low U.tgt).std κ' (la := 1) (cls_map h.cls fun _ => 1)) o o (χ := t.comp ψ) (cls_map h.cls t) (h'.isMap t)) (RankOneChains.up p H x)
  rw [one_mul] at tw
  change X.zeta S _ (fun x => t (ψ x)) _ (mulCls _ ψ t _) = mulCls _ ψ t (X.zeta S _ (fun _ => 1) _ _) at tw
  have z (u : _ → R) (x) : X.zeta S (kernel κ' n n) (fun x => algebraMap R _ (u (ψ x))) _ (RankOneChains.up p H x) = RankOneChains.up p H (X.zeta S (kernel κ n n) (fun x => u (ψ x)) _ x) :=
    U.low.zeta e ok.lev le_rfl (cls_map h.cls u) x
  have z₁ := z fun _ => 1
  have z₂ (a) := z (if · = a then 1 else 0)
  simp only [apply_ite (algebraMap R _), map_one, map_zero] at z₁ z₂
  have m (a x) : mulCls (H.ext p) ψ (if · = a then 1 else 0) (RankOneChains.up p H x) = RankOneChains.up p H (mulCls H ψ (if · = a then 1 else 0) x) := by
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f m =>
      have c := RankOneChains.isChange_up (q := p) H
      rw [h.of _ m, RankOneChains.up, c.of m, h'.of _ (c.sub s f m), c.of (h.mem (if · = a then 1 else 0) m)]
      exact congrArg _ (funext fun _ => by simp [apply_ite (H.upW p)])
  obtain ⟨D, d⟩ : ∃ D : (H.ext p).low.Ch →+ H.low.Ch, ∀ a x, D (t a • RankOneChains.up p H x) = (a.toAdd.val : R) • x := by
    obtain ⟨F, e⟩ := (RankOneChains.baseChange_up (q := p) H).2 (TensorProduct R (Cyc R p) H.low.Ch) ⟨⟨(1 ⊗ₜ ·), TensorProduct.tmul_add _⟩, fun r x => by simp only [algebraMap_smul, TensorProduct.tmul_smul]⟩
    refine ⟨(TensorProduct.lift ((MonoidAlgebra.basis (Multiplicative (ZMod p)) R).constr R fun a => (a.toAdd.val : R) • (.id : Module.End R H.low.Ch))).toAddMonoidHom.comp F.toAddMonoidHom, fun a x => ?_⟩
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, e, LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.lift.tmul]
    exact LinearMap.congr_fun ((MonoidAlgebra.basis _ R).constr_basis R _ a) x
  have add (a b : ZMod p) : ((a + b).val : R) = a.val + b.val := by rw [← Nat.cast_add, ← Nat.div_add_mod (a.val + b.val) p, ZMod.val_add]; simp [ch]
  replace tw := congrArg D tw
  simp only [h'.expand t, LinearMap.sum_apply, LinearMap.smul_apply, z₁, m, map_sum, map_smul] at tw
  simp only [h'.zeta t U.tgt, z₂, Finset.smul_sum, smul_smul, ← map_mul, map_sum, d, toAdd_mul, add, add_smul, Finset.sum_add_distrib] at tw
  have one : mulCls H ψ (fun _ => 1) = .id := Sys.hom_ext fun s _ f m => by simp [h.of _ m]
  conv_rhs => rhs; rw [← LinearMap.id_apply (R := R) x, ← one, h.expand]
  rw [h.expand (·.toAdd.val)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  simp only [h.zeta (·.toAdd.val) ok, ← tw, one_smul]
  simp only [h.zeta (fun _ => 1) ok, one_smul, Finset.smul_sum]
end Sees

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
