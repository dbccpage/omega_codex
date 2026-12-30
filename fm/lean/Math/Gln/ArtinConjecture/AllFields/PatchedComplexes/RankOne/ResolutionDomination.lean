import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.Flatness
import Gln.ArtinConjecture.AllFields.PatchedComplexes.RankOne.BarDomination
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Operators
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneChains.Units
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Pat.RankOne₂
open Ch ArtinAllFields.Cx Zeta Zeta.RankOneChains
variable {p q r : ℕ} [hp : Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)}
  {u : Fin (r + 1) → Kˣ} {τ : Fin (r + 1) → Chr q K} {ψ : Fin (r + 1) → Chr p K} (B : IsBasis S u 0 τ ψ) {j : CyclicTimesLatticeGroup q r →* Kˣ} (hj : ∀ g, j g = wd u g)
include X B hj

theorem lattice (fin : S.Finite) : Function.Injective j ∧ j.range ≤ S.unit K ∧ ¬ p ∣ j.range.relIndex (S.unit K) := by
  obtain rfl := B.card
  have re : IsRetr p S (τ 0) := ⟨B.pow, B.smooth 0, _, B.root, by simp [B.dual]⟩
  have := neZero re
  have un (a) := sUnit_princ.1 (B.unit a)
  have du (a b) : onK S (τ a) (u b) = _ := B.dual a b
  have dv : p ∣ q := by obtain ⟨e, rfl⟩ := B.pow; simp
  have D := isDual fin re (u := (u ·.succ)) (t := fun a => (ZMod.castHom dv (ZMod p)).toAddMonoidHom.toMultiplicative.comp (onK S (τ a.succ)))
    (fun a => ⟨un _, by simp [du, a.succ_ne_zero.symm]⟩) fun a b => by simp [du, -ZMod.castHom_apply]
  have z (g) : (onK S (τ 0) (j g)).toAdd = g.toAdd.1 := by simp [hj, wd, du, (Fin.succ_ne_zero _).symm]
  have le : j.range ≤ S.unit K := by rintro _ ⟨g, rfl⟩; rw [hj]; exact mul_mem (pow_mem (un _) _) (prod_mem fun _ _ => zpow_mem (un _) _)
  refine ⟨(injective_iff_map_eq_one j).2 fun g e => ?_, le, fun d => D.index ((ZMod.natCast_eq_zero_iff _ _).2 (d.trans ?_))⟩
  · have : g.toAdd.1 = 0 := by rw [← z, e, map_one]; rfl
    refine Multiplicative.toAdd.injective (Prod.ext this (funext fun a => D.free a _ ?_))
    rw [hj, wd, this, ZMod.val_zero, pow_zero, one_mul, Fintype.prod_eq_mul_prod_compl a, mul_eq_one_iff_eq_inv] at e
    rw [e]
    exact inv_mem (prod_mem fun b m => zpow_mem (Subgroup.subset_closure (by exact ⟨b, by simpa using m, rfl⟩)) _)
  have : S.unit K = S.unit K ⊓ (onK S (τ 0)).ker ⊔ j.range := le_antisymm (fun x m =>
    (Subgroup.mem_sup (s := S.unit K ⊓ (onK S (τ 0)).ker) (t := j.range)).2 ⟨x / j (.ofAdd ((onK S (τ 0) x).toAdd, 0)), ⟨(S.unit K).div_mem m (le ⟨_, rfl⟩), (map_div (onK S (τ 0)) _ _).trans
      (div_eq_one.2 (z (.ofAdd ((onK S (τ 0) x).toAdd, 0))).symm)⟩, _, ⟨_, rfl⟩, div_mul_cancel _ _⟩) (sup_le inf_le_left le)
  conv_lhs => rw [this, Subgroup.relIndex_sup_right]
  exact Subgroup.relIndex_dvd_of_le_left _ ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun a =>
    ⟨.ofAdd (0, Pi.single a 1), by simp [hj, wd, Pi.single_apply]⟩))

theorem dom_one {χ : (Af K)ˣ →* Rˣ} (ok : Ok p S χ) {f : MonoidAlgebra ℤ (CyclicTimesLatticeGroup q r) →+* R} (hf : ∀ g, f (.of ℤ _ g) = χ (part S (princ (j g))))
    {P : CyclicPatchedModules.Cx (MonoidAlgebra ℤ (CyclicTimesLatticeGroup q r))} {ε : P.X 0 →ₗ[MonoidAlgebra ℤ (CyclicTimesLatticeGroup q r)] _ ⧸ groupRingAugmentationIdeal (CyclicTimesLatticeGroup q r)} (res : IsRes P ε)
    {Ψ} (e : Ψ = X.one S χ) (h : IsDifferentialGraded R (Sys.Ch Ψ)) : Dom ((OperatorCalculus.tens f).cx.obj P) h.cx := by
  subst e
  obtain ⟨inj, le, ix⟩ := lattice X B hj ok.lev.finite
  rw [Subgroup.relIndex, MonoidHom.subgroupOf_range_eq_of_le j le] at ix
  have : (j.codRestrict _ fun x => le ⟨x, rfl⟩).range.FiniteIndex := ⟨fun z => ix (by rw [z]; simp)⟩
  let sc : S.unit K →* GeneralLinearOver K 1 := (Matrix.GeneralLinearGroup.scalar _).comp (Subgroup.subtype _)
  have det (x) : (sc x).det = x.1 := by simp [sc]
  have mem (γ : GeneralLinearOver K 1) : X.emb γ ∈ latOne p S ↔ γ.det ∈ S.unit K := by rw [RankOneChains.mem_latOne X ok.lev, X.cls_emb, sUnit_princ]
  let _ := MulAction.compHom (SubspaceFlagVertex K 1) sc
  have := finite_pic X S
  refine dom_of_gen (fun g (v : SubspaceFlagVertex K 1) e => Subtype.ext ?_) default h f res (j.codRestrict _ fun x => le ⟨x, rfl⟩) (fun _ _ e => inj congr(($e).1)) ?_
    ((Units.coeHom R).comp (χ.comp ((part S).comp (princ.comp (Subgroup.subtype _))))) hf (fun c : Pic X S => gen X S χ c.out)
    (fun c => ⟨Sys.of_nil, fun g s => ?_, fun s => Sys.of_mem (by omega), d_gen X ok _⟩)
    (fun N m => gen_ind X ok (fun a c s => N.smul_mem a (m c s)) fun _ _ => add_mem) fun W _ _ η nil inv => ?_
  · rw [← det, mul_eq_right.1 (show sc g * v.g = v.g from congrArg Vx.g e), map_one]; rfl
  · simpa using (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 ix))).map (algebraMap ℤ_[p] R)
  · have co (a b : GA K 1) : a * b = b * a := Units.ext (Matrix.ext fun i j => by simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm])
    have := gen_move X ok (γ := sc g) (ℓ := c.out) (ℓ' := c.out) (by rw [co, mul_inv_cancel_right, mem, det]; exact g.2) s
    rwa [det] at this
  obtain ⟨F, e⟩ := gen_lift X ok (fun c s => (LinearMap.toSpanSingleton R W (η c s)).toAddMonoidHom) (fun c => by ext; simp [nil]) fun γ m c s a => by
    obtain ⟨g, rfl⟩ : ∃ g, sc g = γ := ⟨⟨_, (mem γ).1 m⟩, by ext i j; simp [sc, Subsingleton.elim i 0, Subsingleton.elim j 0]⟩
    rw [det, mul_comm]; exact (mul_smul _ _ _).trans (congrArg (a • ·) (inv g c s))
  exact ⟨⟨F, fun a => gen_ind X ok (fun b c s => by simp [smul_smul, e]) (by simp +contextual)⟩, fun c s => by simpa using e c s 1⟩

end ArtinAllFields.Pat.RankOne₂
