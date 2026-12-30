import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.TransportAlongIsomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.KernelOfCharacter

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q]
theorem exists_iterate_cupForm_comp_eq_pow_mul (S : ProPSurfaceGroup p g 0 Q) (σ : Q ≃ₜ* Q) (u : ℤ_[p]) (h : S.HasCuspExponent σ u) (r : ℕ) :
    ∃ τ : Q ≃ₜ* Q, (∀ x, τ x = σ^[r] x) ∧ ∀ l m : Q →ₜ* Multiplicative ℤ_[p], S.om (l ∘ τ) (m ∘ τ) = u ^ r * S.om l m := by
  induction r with
  | zero => exact ⟨ContinuousMulEquiv.refl Q, fun _ => rfl, fun l m => by rw [pow_zero, one_mul]; rfl⟩
  | succ r ih =>
    obtain ⟨τ, h1, h2⟩ := ih
    refine ⟨σ.trans τ, fun x => h1 _, fun l m => ?_⟩
    let j : Q →ₜ* Q := ⟨τ.toMulEquiv.toMonoidHom, τ.continuous_toFun⟩
    rw [pow_succ', mul_assoc, ← h2]
    exact h.2 (l.comp j) (m.comp j) (fun i => i.elim0) (fun i => i.elim0)
variable [Pf Q]
theorem exists_padic_lift_character_zmod (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g 0 Q) (l : Q →* Multiplicative (ZMod p)) (h1 : IsLocallyConstant l) :
    ∃ e : Q →ₜ* Multiplicative ℤ_[p], ∀ x, PadicInt.toZMod (toAdd (e x)) = toAdd (l x) := by
  choose s hs using ZMod.ringHom_surjective (PadicInt.toZMod (p := p))
  obtain ⟨e, h5, h6⟩ := exists_padic_character_eq_on_generators hK S (fun i => s (toAdd (l (S.a i)))) fun i => s (toAdd (l (S.b i)))
  let f : Q →* Multiplicative (ZMod p) :=
    { toFun := fun q => ofAdd (PadicInt.toZMod (toAdd (e q)))
      map_one' := by simp
      map_mul' := fun x y => by simp }
  have hf : Continuous f := continuous_ofAdd.comp (isLocallyConstant_padicInt_toZMod₃.continuous.comp (continuous_toAdd.comp e.continuous_toFun))
  have := continuous_hom_ext_of_topological_generators (hK.1 p g 0 Q S) f l hf h1.continuous (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simp [f, h5, hs]
    · simp [f, h6, hs]
    · exact i.elim0)
  exact ⟨e, fun x => by rw [← this]; rfl⟩
theorem pairing_exists_cupForm_eq_one (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p (g + 1) 0 Q) : ∃ l m : Q →ₜ* Multiplicative ℤ_[p], S.om l m = 1 := by
  obtain ⟨l, h, -⟩ := exists_padic_character_eq_on_generators hK S 1 0
  obtain ⟨m, hm⟩ := exists_cupForm_eq_eval hK S (S.a 0)
  exact ⟨l, m, by rw [hm, h]; rfl⟩
end

theorem cuspidalExtensionLemma_of_cupFormIndex : SurfaceGroupBasicProperties → OpenSubgroupCupFormIndex → ClosedSurfaceMapHasExponent → PrimitiveClassStandardisation → CuspidalExtensionLemma := by
  intro hK hO hM hS p _ g Q _ _ _ S σ u q hσ hq hf
  have hp : p.Prime := Fact.out
  obtain ⟨V, hV⟩ : ∃ V : OpenNormalSubgroup Q, QuotientGroup.mk' V.toSubgroup q ≠ QuotientGroup.mk' V.toSubgroup 1 := by
    by_contra h
    push Not at h
    exact hq (eq_of_forall_openNormal_quotient_eq h)
  rw [map_one] at hV
  have hc := isLocallyConstant_quotient_mk_openNormalSubgroup V
  generalize QuotientGroup.mk' V.toSubgroup = φ at hV hc
  obtain ⟨r, hr, hφ⟩ := hK.2.2.2.2.2.2 p _ 0 Q S σ _ φ hc
  obtain ⟨τ, h1, h2⟩ := exists_iterate_cupForm_comp_eq_pow_mul S σ u hσ r
  have h3 : ∀ x, φ (τ x) = φ x := fun x => by rw [h1, hφ]
  have h4 : τ q = q := by rw [h1]; exact Function.iterate_fixed hf r
  let O : OpenSubgroup Q := ⟨(Subgroup.zpowers (φ q)).comap φ, hc _⟩
  have hm : ∀ x, x ∈ O ↔ φ x ∈ Subgroup.zpowers (φ q) := fun _ => Iff.rfl
  have h5 : ∀ x, τ x ∈ O ↔ x ∈ O := fun x => by rw [hm, hm, h3]
  let ρ : O ≃ₜ* O :=
    { toFun := fun x => ⟨τ x, (h5 _).2 x.2⟩
      invFun := fun x => ⟨τ.symm x, (h5 _).1 (by rw [τ.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (τ.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul τ x.1 y.1)
      continuous_toFun := (τ.continuous_toFun.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (τ.continuous_invFun.comp continuous_subtype_val).subtype_mk _ }
  haveI hP : Pf O := ((hK.2.2.2.1 p Q S.pro O.toSubgroup).2 O.isClosed).1
  obtain ⟨h, T, hT⟩ := hO p g Q S O
  let x : O := ⟨q, Subgroup.mem_zpowers _⟩
  let j : O →ₜ* Q := ⟨O.toSubgroup.subtype, continuous_subtype_val⟩
  obtain ⟨c, c1, c2, c3⟩ := exists_character_zmod_trivial_on_proper_closed hK T.pro (φ.comp j.toMonoidHom).ker
    ((hc.comp_continuous j.continuous_toFun).isClosed_fiber 1) (fun h => hV (show x ∈ (φ.comp j.toMonoidHom).ker from h ▸ Subgroup.mem_top _))
  have hx : c x ≠ 1 := fun h => c3 (by
    ext1 y
    obtain ⟨n, hn⟩ := (hm y).1 y.2
    have := c2 ((x ^ n)⁻¹ * y) (by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, inv_mul_eq_one]
      exact hn)
    simpa [h] using this)
  obtain ⟨e, he⟩ := exists_padic_lift_character_zmod hK T c c1
  obtain ⟨T', t1, t2⟩ := (hS p h O T).1 x e (by
    by_contra hn
    have : toAdd (e x) ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [PadicInt.ker_toZMod]; exact hn
    rw [RingHom.mem_ker, he] at this
    exact hx this)
  let ρ' : O →ₜ* O := ⟨ρ.toMulEquiv.toMonoidHom, ρ.continuous_toFun⟩
  let τ' : Q →ₜ* Q := ⟨τ.toMulEquiv.toMonoidHom, τ.continuous_toFun⟩
  obtain ⟨v, hv⟩ := hM p h O T' ρ'
  obtain ⟨l, m, hl⟩ := pairing_exists_cupForm_eq_one hK S
  have k1 : T'.om ((l.comp τ').comp j) ((m.comp τ').comp j) = v * T'.om (l.comp j) (m.comp j) :=
    hv.2 (l.comp j) (m.comp j) (fun i => i.elim0) (fun i => i.elim0)
  have k2 : T.om ((l.comp τ').comp j) ((m.comp τ').comp j) = _ * S.om (l ∘ τ) (m ∘ τ) := hT (l.comp τ') (m.comp τ')
  have k3 : T.om (l.comp j) (m.comp j) = _ := hT l m
  obtain ⟨n, hn⟩ := S.pro O
  rw [t2, t2, k2, k3, h2, hl, mul_one, mul_one, mul_comm, hn] at k1
  have k4 := mul_right_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero n hp.ne_zero)) k1
  refine ⟨h, r, O, inferInstance, inferInstance, hP, T', ρ, x, hr, ?_, Subtype.ext h4, t1⟩
  rw [Units.val_pow_eq_pow_val, k4]
  exact hv
end ProPGrothendieck.CuspidalExtension
