import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InfiniteOuterImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.TwistKillsPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.FrattiniSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TorsionInMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleEquations.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.PowersAndConjugators.Main

noncomputable section
namespace ProPGrothendieck.SO.M
open ProPGrothendieck.SO.C ProPGrothendieck.SO.U Multiplicative
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {M : MarkedGroupWithDouble p}
theorem eq_of_pow_eq_pow_markedGroup {a b : M.Q} {m : ℕ} (m0 : m ≠ 0) (e : a ^ m = b ^ m) : a = b := by
  have : MeasureValuedCocycles.Pf M.Q := {}
  obtain ⟨S, -⟩ := to_S M.pro M.mk' M.u M.lop
  have cz := fun d => CuspidalExtension.finiteOrderExponent_CZ_holds p _ _ _ S d (by have := M.mk'.2.1; omega)
  have ij : ∀ {s t : Multiplicative ℤ_[p]}, s ^ m = t ^ m → s = t := fun {s t} h => by
    have : (m : ℤ_[p]) * s.toAdd = m * t.toAdd := by simpa [toAdd_pow] using congrArg toAdd h
    exact toAdd.injective (mul_left_cancel₀ (Nat.cast_ne_zero.2 m0) this)
  have tf : ∀ c : M.Q, c ^ m = 1 → c = 1 := fun c h => by_contra fun n => by
    obtain ⟨x, xi, xc, -⟩ := cz c n
    obtain ⟨t, rfl⟩ := (xc c).1 (Commute.refl c)
    rw [← map_pow] at h
    exact n (by rw [ij (s := t) (t := 1) (by rw [one_pow]; exact xi (h.trans (map_one x).symm)), map_one])
  by_cases h : a ^ m = 1
  · rw [tf a h, tf b (e ▸ h)]
  obtain ⟨x, xi, xc, -⟩ := cz _ h
  obtain ⟨s, rfl⟩ := (xc a).1 ((Commute.refl a).pow_right m)
  obtain ⟨t, rfl⟩ := (xc b).1 (e ▸ (Commute.refl b).pow_right m)
  rw [← map_pow, ← map_pow] at e
  rw [ij (xi e)]
theorem a3_id {k : MulAut M.Q} {O : Subgroup M.Q} (o : IsOpen (O : Set M.Q)) (h : ∀ y ∈ O, k y = y) : k = 1 := MulEquiv.ext fun q => by
  have := O.quotient_finite_of_isOpen o
  obtain ⟨m, m0, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := O) Subgroup.index_ne_zero_of_finite q
  exact eq_of_pow_eq_pow_markedGroup (Nat.pos_iff_ne_zero.1 m0) (by rw [← map_pow, h _ w]; rfl)
theorem a3_rk {k : MulAut M.Q} {φ : MulAut M.Y.Q} (h : M.IsDoubleOfAut k 1 φ) (y : M.Y.Q) : M.r (φ y) = k (M.r y) := by
  obtain ⟨cφ, τ, s, b, rfl, e1, e2⟩ := h
  obtain ⟨-, -, hi, hi', hr, ri, ri', ho, rel, up, -⟩ := M.dbl
  obtain ⟨h1, -, h3⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.cusp_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) M.Y.odd M.Q _ _ _ _ _ M.pro M.mk'
  have cy : ∀ c, ∀ w ∈ Cyc (M.x c), k w = τ c * w * (τ c)⁻¹ := fun c => Subgroup.topologicalClosure_minimal (t := k.toMonoidHom.eqLocus (MulAut.conj (τ c)).toMonoidHom) _
    (Subgroup.zpowers_le.2 (show k (M.x c) = τ c * M.x c * (τ c)⁻¹ by simpa [(M.lop c).2] using b.2 c)) (isClosed_eq b.1 (show Continuous fun z => τ c * z * (τ c)⁻¹ by fun_prop))
  have rt : ∀ c, M.r (M.t c) ∈ Cyc (M.x c) := fun c => (h3 c c _ (M.x c) (h1 c).1 (self_mem_cyc₆ _) (by
    have := congrArg M.r (rel c)
    simp only [map_mul, map_inv, ri, ri'] at this
    rw [← this]; exact self_mem_cyc₆ _)).2
  exact DFunLike.congr_fun ((up M.Q M.pro k.toMonoidHom k.toMonoidHom (fun c => k (M.r (M.t c))) b.1 b.1 (by simp [ho]) (fun c => by
    have := congrArg (fun z => k (M.r z)) (rel c)
    simpa only [map_mul, map_inv, ri, ri'] using this : ∀ c, k (M.x c) = k (M.r (M.t c)) * k (M.x c) * (k (M.r (M.t c)))⁻¹)).unique (y₁ := M.r.comp φ.toMonoidHom) (y₂ := k.toMonoidHom.comp M.r)
    ⟨hr.comp cφ, fun z => by simp [(e1 z).1, ri], fun z => by simp [(e1 z).2, ri, ri'], fun c => by simp [e2 c, ri, ri', cy c _ (rt c)]⟩
    ⟨b.1.comp hr, fun z => by simp [ri], fun z => by simp [ri'], fun c => rfl⟩) y
theorem additiveForm_comp_retraction {A : Type} [AddGroup A] [TopologicalSpace A] {O : Subgroup M.Q} {f : M.Q → A} (h : IsZeroExtendedHom O f) : IsZeroExtendedHom (O.comap M.r) (f ∘ M.r) :=
  ⟨h.1.comp M.dbl.2.2.2.2.1, fun _ m => h.2.1 _ m, fun x a y b => by simpa using h.2.2 _ a _ b⟩
theorem a3_fin {O : Subgroup M.Q} (o : IsOpen (O : Set M.Q)) : Finite {f : M.Q → ZMod p // IsZeroExtendedHom O f} := by
  obtain ⟨g, x, -, s, -⟩ := exists_surface_generators_dual_basis M.Y (U := O.comap M.r) (o.preimage M.dbl.2.2.2.2.1)
  exact .of_injective (fun f i => f.1 (M.r (x i))) fun f f' e => Subtype.ext (funext fun q => by
    simpa [M.dbl.2.2.2.2.2.1 q] using congrFun (zmod_form_ext_of_generators s (additiveForm_comp_retraction f.2) (additiveForm_comp_retraction f'.2) fun i => congrFun e i) (M.i q))
theorem a3_fr {O K : Subgroup M.Q} (o : IsOpen (O : Set M.Q)) (c : IsClosed (K : Set M.Q)) (le : K ≤ O) (h : ∀ f : M.Q → ZMod p, IsZeroExtendedHom O f → (∀ y ∈ K, f y = 0) → f = 0) : K = O := by
  by_contra n
  obtain ⟨y, yO, yK⟩ : ∃ y ∈ O, y ∉ K := by
    by_contra! a
    exact n (le_antisymm le a)
  obtain ⟨N, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := {z | y * z ∉ K}) (c.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using yK)
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  have := N.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, he⟩ := M.pro N.toSubgroup N.isOpen' inferInstance
  obtain ⟨e', -, he'⟩ := (Nat.dvd_prime_pow Fact.out).1 (he ▸ Subgroup.relIndex_dvd_index_of_normal N.toSubgroup O)
  have pn : IsPGroup p (O ⧸ N.toSubgroup.subgroupOf O) := IsPGroup.of_card (n := e') he'
  have ne : (K.subgroupOf O).map (QuotientGroup.mk' (N.toSubgroup.subgroupOf O)) ≠ ⊤ := fun e => by
    obtain ⟨x, hx, e'⟩ := e.ge (Subgroup.mem_top (QuotientGroup.mk' (N.toSubgroup.subgroupOf O) ⟨y, yO⟩))
    exact sub (QuotientGroup.eq.1 e'.symm : (⟨y, yO⟩ : O)⁻¹ * x ∈ N.toSubgroup.subgroupOf O) (by simpa using Subgroup.mem_subgroupOf.1 hx)
  obtain ⟨f, sf, kf⟩ := exists_surjective_zmod_le_ker_of_isPGroup pn ne
  have oN : IsOpen (N.toSubgroup.subgroupOf O : Set O) := N.isOpen'.preimage continuous_subtype_val
  have := QuotientGroup.discreteTopology oN
  obtain ⟨F, hF, eF⟩ := IR.exists_extension_of_additive_on_open o (fun z : O => (f (QuotientGroup.mk' _ z)).toAdd) ((continuous_of_discreteTopology (f := fun z : O ⧸ N.toSubgroup.subgroupOf O => (f z).toAdd)).comp QuotientGroup.continuous_mk) (by simp)
  have z0 := h F hF fun z m => (eF ⟨z, le m⟩).trans (congrArg toAdd (kf ⟨⟨z, le m⟩, m, rfl⟩ : f _ = 1))
  obtain ⟨z, hz⟩ := sf (ofAdd 1)
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective _ z
  exact one_ne_zero (α := ZMod p) ((congrArg toAdd hz).symm.trans ((eF z).symm.trans (congrFun z0 z)))
theorem additiveForm_conj_eq {A Q : Type} [AddCommGroup A] [TopologicalSpace A] [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {f : Q → A} (h : IsZeroExtendedHom O f) {q y} (a : q ∈ O) (b : y ∈ O) : f (q * y * q⁻¹) = f y := by
  have := h.2.2 _ (mul_mem (mul_mem a b) (inv_mem a)) _ a
  rw [inv_mul_cancel_right, h.2.2 _ a _ b] at this
  exact add_right_cancel (this.symm.trans (add_comm _ _))
end ProPGrothendieck.SO.M
