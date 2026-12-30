import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteStageFaces
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx Sh
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
open Function
variable {𝓟 : Oper n R X S → Oper n R X S → Prop}

theorem inv_wild {z} (h : z ∈ wildUnits p K) : z⁻¹ ∈ wildUnits p K := ⟨by rw [map_inv, h.1, inv_one], by simpa [IsSUnit] using h.2⟩

theorem htpy_conj {L L' : Type} [AddCommGroup L] [Module R L] [DifferentialGrading L] [AddCommGroup L'] [Module R L'] [DifferentialGrading L'] {u : L →ₗ[R] L'} {v : L' →ₗ[R] L} (hu : IsHom 0 u) (hv : IsHom 0 v)
    (a : ∀ x, v (u x) = x) (b : ∀ x, u (v x) = x) {f' : Module.End R L'} (hf : IsHom 0 f') : ∃ f : Module.End R L, IsHom 0 f ∧ ∀ {P Q : Module.End R L} {P' Q' : Module.End R L'},
      Htpy R 0 P' (Q' ∘ₗ f') → (∀ x, u (P x) = P' (u x)) → (∀ x, u (Q x) = Q' (u x)) → Htpy R 0 P (Q ∘ₗ f) :=
  ⟨v ∘ₗ f' ∘ₗ u, hv.comp (hf.comp hu), fun H c e => ((H.right hu).left hv).congr fun x => LeftInverse.injective a (by simp [b, c, e])⟩

section
open Op.DualOperator Lc
variable (lev : IsLev p S) (nil : IsNilpotent (p : R)) (h : ∀ ω : (Af K)ˣ →* Rˣ, IsLocallyConstant ω → Factors ω 𝓟) {χ : (Af K)ˣ →* Rˣ} (c : IsClassFn S χ)
  (ω : (Af K)ˣ →* Rˣ) (lc : IsLocallyConstant ω)
include h lc

include c in
theorem factors_twist : Factors ω fun P Q => 𝓟 (Oper.twistBy χ P) (Oper.twistBy χ Q) := fun A W _ _ _ _ φ π cen => by
  obtain ⟨ψ, c', e⟩ : ∃ ψ : (Af K)ˣ →* Aˣ, IsClassFn S ψ ∧ ∀ x, φ (χ x) = ψ x :=
    ⟨(Units.map φ.toMonoidHom).comp χ, ⟨c.1.comp (Units.map φ.toMonoidHom), fun _ _ => congrArg (Units.map _) (c.2 _ _), fun _ _ k => congrArg (Units.map _) (c.3 _ _ k)⟩, fun _ => rfl⟩
  have t := tw_tsub X π (tw_tsub X π c').symm.cls
  obtain ⟨f', hf, H⟩ := h (.mk' (fun z => ω z * χ (part S z ^ n)) (by simp only [MonoidHom.map_mul, mul_pow, mul_inv, mul_mul_mul_comm, implies_true]))
    (lc.mul (c.1.comp_continuous ((continuous_part S).pow n))) A W φ (tsub X S ψ⁻¹ π) (by
    rintro _ ⟨_, ⟨z, k, rfl⟩, rfl⟩ f m a
    have := cen _ ⟨_, ⟨z, k, rfl⟩, rfl⟩ _ (mem_tsub.1 m) a
    refine MulAction.injective (ψ⁻¹ (X.cls (part S a)))⁻¹ (.trans ?_ this)
    simp only [Prod.map, id, MonoidHom.mk'_apply, Units.val_mul, RingHom.map_mul, e, Units.smul_def, smul_smul]
    congr 1
    simp [cls_part, cls_nat, det_diag, part_part]; ring)
  obtain ⟨f, hf, k⟩ := htpy_conj ((t.sys ∅).isHom X.valid_sys X.valid_sys) ((t.symm.sys ∅).isHom X.valid_sys X.valid_sys) (map_twistFun_inv_map_twistFun X.valid_sys (t.sys ∅) (t.symm.sys ∅))
    (map_twistFun_inv_map_twistFun (χ := ψ⁻¹⁻¹) X.valid_sys (t.symm.sys ∅) (t.sys ∅)) hf
  have pu (P : Oper n R X S) : (Oper.twistBy χ P).push φ S = Oper.twistBy ψ (P.push φ S) :=
    Oper.push_eq φ le_rfl _ ((Oper.over_iff_chainMap_over φ _).1 (((Oper.over_iff_chainMap_over φ P).2 (P.ov_ch_push_ch φ le_rfl)).twistBy c c' e))
  exact ⟨f, hf, fun P Q m => k (H _ _ m) (by rw [pu]; exact lin_back (χ := ψ) _ empty_supp t.symm) (by rw [pu]; exact lin_back (χ := ψ) _ empty_supp t.symm)⟩

include lev nil
theorem factors_flip : Factors ω fun P Q => 𝓟 P.flip Q.flip := fun A W _ _ _ _ φ π cen => by
  have nil' : IsNilpotent (p : A) := by simpa using nil.map φ
  have t := tw_tsub X (fn rfl π) (isClassFn_epsPow X lev nil' (1 - n))
  obtain ⟨f', hf, H⟩ := h (.mk' (fun z => ω z⁻¹ * eps p .univ R ((part S z⁻¹ ^ n) ^ (1 - n : ℤ))) (by simp only [MonoidHom.map_mul, mul_pow, mul_zpow, mul_inv, mul_mul_mul_comm, implies_true]))
    ((lc.mul ((eps_smooth .univ nil).comp_continuous (((continuous_part S).pow n).zpow (1 - n)))).comp_continuous continuous_inv) A W φ (tsub X S (ep p K A (1 - n)) (fn rfl π)) (by
    rintro _ ⟨_, ⟨z, k, rfl⟩, rfl⟩
    have ep (x : (Af K)ˣ) : φ (eps p .univ R x) = eps p .univ A x := EndMap.map_padic nil' φ _
    exact hasCen cen _ ⟨_, ⟨_, ⟨z⁻¹, inv_wild k, rfl⟩, rfl⟩, by simp only [flipCen, Prod.map, id, inv_inv, MonoidHom.mk'_apply, Units.val_mul, RingHom.map_mul, ep]⟩)
  obtain ⟨f, hf, k⟩ := htpy_conj ((t.sys ∅).isHom X.valid_sys X.valid_sys) ((t.symm.sys ∅).isHom X.valid_sys X.valid_sys) (map_twistFun_inv_map_twistFun X.valid_sys (t.sys ∅) (t.symm.sys ∅))
    (map_twistFun_inv_map_twistFun (χ := _⁻¹) X.valid_sys (t.symm.sys ∅) (t.sys ∅)) hf
  have e := sys_low (X := X) (S := S) π
  obtain ⟨f, hf, l⟩ := htpy_conj (isHom_D e X.valid_sys) (isHom_D (sys_symm e) X.valid_sys) (D_D e) (D_D (sys_symm e)) hf
  have pu (P : Oper n R X S) (x) : D rfl (Face.low X S π) _ ((P.push φ S).lin π ∅ x) = (Oper.twistBy (ep p K A (1 - n)) (P.flip.push φ S)).lin (fn rfl π) ∅ (D rfl _ _ x) := by
    rw [← (P.push φ S).flip_flip lev nil', ← P.push_flip lev nil φ lev le_rfl, Oper.flip_eq (Oper.push ..), lin_low]; exact D_D (sys_symm e) _
  exact ⟨f, hf, fun P Q m => l (k (H _ _ m) (lin_twist _ empty_supp t) (lin_twist _ empty_supp t)) (pu P) (pu Q)⟩

include c in
theorem factors_move : ∀ s, Factors ω fun P Q => 𝓟 (move s χ P) (move s χ Q)
  | false => factors_twist h c ω lc
  | true => factors_flip (𝓟 := fun P Q => 𝓟 (Oper.twistBy χ P) (Oper.twistBy χ Q)) lev nil (factors_twist h c) ω lc
end

open CategoryTheory PatchedKunneth.Row
section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A] {φ : R →+* A} {V : Rep.{0} R (GA K n)} {V' : Rep.{0} A (GA K n)} (w : Semi φ V V')

theorem mem_id {f} : f ∈ indSub (idRel n R S) V ↔ (∀ b g, V.ρ (part S b) (f (g * b)) = f g) ∧ (∀ᶠ x in nhds 1, ∀ g, f (x * g) = f g) :=
  ⟨fun m => ⟨fun b g => by simpa using m.1 (b, _, 1) ⟨rfl, rfl⟩ g, m.2.1⟩, fun m => ⟨fun b k g => by rw [← k.1, k.2, one_smul, m.1], m.2, {1}, isCompact_singleton,
    fun g k => (k (g⁻¹, part S g⁻¹, 1) ⟨rfl, rfl⟩ (mul_inv_cancel g)).elim⟩⟩

theorem id_map (f) (m : f ∈ indSub (idRel n R S) V) : w.f ∘ f ∈ indSub (idRel n A S) V' :=
  mem_id.2 ⟨fun b g => (w.eqv ..).symm.trans (congrArg w.f ((mem_id.1 m).1 b g)), m.2.1.mono fun _ k g => congrArg w.f (k g)⟩

theorem id_iff (inj : Function.Injective w.f) (f) : w.f ∘ f ∈ indSub (idRel n A S) V' ↔ f ∈ indSub (idRel n R S) V := by
  simp only [mem_id, Function.comp_apply, ← w.eqv, inj.eq_iff]

variable (X S) in
theorem id_change : IsChange w.f (sysOf X S (idRel n R S) V ∅) (sysOf X S (idRel n A S) V' ∅) := Face.isChange_sys _ (id_map w) ∅
end

theorem Factors.tot {ω} (h : Factors ω 𝓟) (V : RepCochainComplex R (GA K n)) (cen : ∀ k, ∀ z ∈ wildUnits p K, ∀ v, (V.X k).ρ (part S (X.nat (Cx.diag fun _ => z))) v = (ω z).val • v) :
    ∃ f, ∀ P Q, 𝓟 P Q → Nonempty (Homotopy ((totMap (P.nat (idRel n R S) ∅)).app V) (f ≫ (totMap (Q.nat (idRel n R S) ∅)).app V)) := by
  obtain ⟨V₀, j, q, U, qj, ju, qu, sep⟩ := exists_prod V
  obtain ⟨A, _, _, φ, t, V', w, bij, wU⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (φ : R →+* A) (t : A) (V' : Rep.{0} A (GA K n)) (w : Semi φ V₀ V'),
    Bijective w.f ∧ ∀ x, w.f (U.f x) = t • w.f x := ⟨Polynomial R, inferInstance, inferInstance, _, _, exists_poly U⟩
  obtain ⟨f, hf, H⟩ := h A V' φ (indSub (idRel n A S) V') (by
    rintro _ ⟨_, ⟨z, k, rfl⟩, rfl⟩ f m a
    have : ∀ v, V'.ρ (part S (X.nat (Cx.diag fun _ => z))) v = φ (ω z).val • v := bij.2.forall.2 fun v => by
      rw [← w.eqv, ← w.f.map_smulₛₗ]; exact congrArg _ (sep _ _ fun a => by rw [(q a).eqv, cen a z k, LinearMap.map_smul])
    rw [← (mem_id.1 m).1 (part S (X.nat (Cx.diag fun _ => z))) a, part_part, Set.inter_self, this]; rfl)
  obtain ⟨Y, -, op⟩ := exists_chains X S (idRel n R S) V
  have cj (a) := id_change X S (j a)
  have cq (a) := id_change X S (q a)
  have cd (a) := id_change X S (semi (V.d a (a + 1)))
  have cU := id_change X S U
  have cw := id_change X S w
  have bw := (sys_bij (X := X) (S := S) bij (id_iff (S := S) w bij.1) ∅ ∅).1
  obtain ⟨Δ, hi, hp⟩ := exists_diag (M := fun a => (sysOf X S (idRel n R S) (V.X a) ∅).Ch) (δ := fun a => change (V.d a (a + 1)).hom.toLinearMap _ _) (t := t)
    X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (fun a => change (j a).f _ (sysOf X S (idRel n R S) V₀ ∅)) (fun a => change (q a).f _ _) (change U.f _ _) _ bw
    (fun a => (cj a).isHom X.valid_sys X.valid_sys) (fun a => (cq a).isHom X.valid_sys X.valid_sys) (cw.isHom X.valid_sys X.valid_sys)
    (fun a x => (change_sq (t := 1) (cj a) (cq a) isChange_id isChange_id (by simp [qj]) x).trans (by rw [change_id, one_smul]; rfl))
    (fun a x => (change_sq (t := 1) (cd a) (cj _) (cj a) cU (fun x => (ju a x).trans (one_smul ..).symm) x).trans (one_smul ..))
    (fun a x => (change_sq (t := 1) cU (cq _) (cq a) (cd a) (fun x => (qu a x).trans (one_smul ..).symm) x).trans (one_smul ..))
    fun x => (change_sq cU cw isChange_id cw wU x).trans (by rw [change_id]; rfl)
  obtain ⟨F, l⟩ := (Y ∅).exists_lies (Y ∅) (Δ.cut Δ f) (fun a => (Δ.hp a).comp (hf.comp (Δ.hi a))) rfl (Δ.cut_δ Δ f)
  have e (P : Oper n R X S) (a) : ∀ y, P.lin _ ∅ (Δ.p a y) = Δ.p a ((P.push φ S).lin _ ∅ y) := bw.2.forall.2 fun y => by
    rw [lin_change P supp_empty supp_empty cw, hp, hp, ← lin_change P supp_empty supp_empty (cq a), push_self]
  exact ⟨F, fun P Q m => Δ.htpy Δ (op supp_empty P) (l.comp (op supp_empty Q)) (H P Q m) rfl (fun a x => by rw [← e, Δ.pi]) fun a x => e Q a _⟩

end ArtinAllFields.EF.Rat.CompressionRigidity
