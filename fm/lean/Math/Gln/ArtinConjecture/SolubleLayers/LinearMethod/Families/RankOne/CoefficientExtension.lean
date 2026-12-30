import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.RankOneDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.LinearFormExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.HalvesCoefficientChange
namespace ArtinSoluble.L.Fam
open Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 𝒞' : Coef p} {ν : Ch K} {V : Values B .one} {π : ℕ → Z.Form}

variable (𝒞) in
theorem Coef.exists_big (E : PField p) [FiniteDimensional ℚ_[p] E] : ∃ 𝒞', 𝒞 ≤ 𝒞' ∧ CharacterCase.Big E 𝒞'.WW := by
  obtain ⟨ϖ, e, le, H⟩ := C.Crit.exists_basis E
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ϖ)
  refine ⟨𝒞 ⊔ ⟨.adjoin ℚ_[p] {ϖ}⟩, le_sup_left, fun c => ?_⟩
  obtain ⟨z, l⟩ := Ultra.exists_hasLim (a := fun m => (c m).1) (.of_forall fun m => (c m).2.2)
  refine ⟨⟨z, (mem_ultralimitRing _).2 ⟨_, fun m => Br_le_Br_of_le le_sup_right ?_, l⟩⟩, l⟩
  obtain ⟨w, e⟩ := H (c m)
  exact e ▸ sum_mem fun i _ => mul_mem (Wr_le_unramifiedCompositumRing (w i).2) (pow_mem (Oc_le_Br ⟨ϖ, ⟨IntermediateField.mem_adjoin_simple_self _ _, le⟩, rfl⟩) _)

theorem Coef.mem_Wi_of_mem_Br {x} (h : x ∈ 𝒞.Br) : x ∈ C.Rec.CompletedUnramifiedIntegers p 𝒞.E := by
  refine ⟨closure_mono (Subring.closure_mono ?_) (𝒞.Br_eq_br_Oc.le h), 𝒞.exists_dv_Br.choose_spec.le _ h⟩
  rintro z (m | ⟨m, cop, e⟩)
  · obtain ⟨a, -, rfl⟩ := (𝒞.mem_integersInComplexPadic z).1 m
    exact .inl ⟨(IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp 𝒞.E.val, a, rfl⟩
  · exact .inr ⟨m.totient, Nat.totient_pos.2 (Nat.pos_of_ne_zero fun e => (Fact.out : p.Prime).ne_one (by simpa [e] using cop)),
      (pow_eq_pow_of_modEq (Nat.ModEq.pow_totient cop.symm) e).trans (pow_one _)⟩

variable (B 𝒞) in
theorem Coef.exists_mix : ∃ (_ : Algebra ℤ_[p] 𝒞.WW) (_ : C.Mix.Coef p 𝒞.WW) (Z : Z.Coeffs B.toZ), C.Mix.Inside 𝒞.WW Z := by
  obtain ⟨Y⟩ := Z.nonempty_coeffs B.toZ
  let _ := ((Z.ofZp p).codRestrict 𝒞.WW fun a => 𝒞.mem_ultralimitRing.2 ⟨fun _ => algebraMap ℚ_[p] ℂ_[p] a, fun _ =>
    Oc_le_Br ((𝒞.mem_integersInComplexPadic _).2 ⟨algebraMap ℚ_[p] _ a, (norm_algebraMap' (PadicAlgCl p) (a : ℚ_[p])).trans_le a.2, rfl⟩), .const _⟩).toAlgebra
  exact ⟨‹_›, ⟨inferInstance, fun a => 𝒞.exists_dv_WW.choose_spec.le _ a.2,
    fun a n => not_le.1 fun h => n (isUnit_of_dvd_one (𝒞.ultralimitRing_dvd_iff.2 (norm_one.trans_le h))), fun _ => rfl⟩, Y,
    C.Crit.inside 𝒞.E Y fun b => (𝒞.mem_ultralimitRing.1 b.2).elim fun a h => ⟨fun m => ⟨_, mem_Wi_of_mem_Br (h.1 m)⟩, h.2⟩⟩

theorem Xi₁.exists_spec (X : Xi₁ B K S 𝒞 ν) (h : 𝒞 ≤ 𝒞') :
    ∃ X' : Xi₁ B K S 𝒞' ν, X'.val = (edge B K S).spec (Coef.inclusionUltralimitRing h) ∘ X.val := by
  have hS : IsLevel K.toSubgroup S := Fact.out
  have (𝒞 : Coef p) : CA.IsCNL 𝒞.WW := {}
  choose H hH using fun v => CharacterCase.HalfMap.exists_spec (X.H v) (Coef.inclusionUltralimitRing h)
  refine ⟨⟨X.Fr, X.D, (Coef.inclusionUltralimitRing h).comp X.j, fun a => by rw [RingHom.comp_apply, Coef.coe_inclusionUltralimitRing, X.coe_j], H, X.ω, X.branch, X.unr, X.sgn, X.ω_eq, X.ν_eq,
    X.ι, X.e, Iwasawa.mapCoeff _ (Coef.inclusionUltralimitRing h) ∘ X.Δ, X.isGal.imp fun w k => ⟨k.1, CharacterCase.HalfMap.isGal_map hS X.unr X.ω_eq k.2 _⟩⟩, funext fun t => ?_⟩
  simp only [Function.comp_apply, Xi₁.val]
  unfold Xi₁.cond
  simp only [hH]
  exact CharacterCase.HalfMap.app_spec (edge B K S) (Coef.inclusionUltralimitRing h) X.Δ _ _

theorem Coef.exists_retract (h : 𝒞 ≤ 𝒞') : ∃ r, Retract.IsResidualRetraction (inclusionUltralimitRing h) r := by
  obtain ⟨ι, _, s, gen⟩ := 𝒞'.exists_gens
  have lim (w : ℕ → Z.WittSubring p) : ∃ z : 𝒞.WW, Ultra.HasLim (fun n => (w n).1) z.1 :=
    (Ultra.exists_hasLim (.of_forall fun n => 𝒞.exists_dv_Br.choose_spec.le _ (Wr_le_unramifiedCompositumRing (w n).2))).elim fun z k => ⟨⟨z, 𝒞.mem_ultralimitRing.2 ⟨_, fun n => Wr_le_unramifiedCompositumRing (w n).2, k⟩⟩, k⟩
  refine Retract.exists_is (fun a b e => by simpa using congrArg Subtype.val e) (fun i => ⟨_, 𝒞'.mem_ultralimitRing.2 ⟨_, fun _ => Oc_le_Br (s i).2, .const _⟩⟩)
    (fun x => ?_) fun x => ?_ <;> obtain ⟨a, m, l⟩ := 𝒞'.mem_ultralimitRing.1 x.2
  · choose w e using fun n => gen _ (m n)
    choose z k using fun i => lim (w · i)
    exact ⟨z, Subtype.ext (by simpa using ((Ultra.HasLim.sum .univ fun i _ => (k i).mul (.const (s i).1)).congr (.of_forall e)).unique l)⟩
  obtain ⟨ϖ, d⟩ := 𝒞'.exists_dv_Br
  choose w _ e using fun n => C.Crit.exists_digit 𝒞.E (d.le _ (m n))
  obtain ⟨z, k⟩ := lim w
  refine ⟨z, 𝒞'.exists_dv_WW.choose_spec.nonunit ?_⟩
  rw [AddSubgroupClass.coe_sub, coe_inclusionUltralimitRing]
  exact ((l.sub k).norm_le (.of_forall fun n => d.norm_dvd (a := ⟨ϖ, d.mem⟩) (b := ⟨_, sub_mem (m n) (Wr_le_unramifiedCompositumRing (w n).2)⟩)
    (by_contra fun c => d.nonunit (e n) (d.unit c)))).trans_lt d.lt

theorem Coef.descend_unit {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {x y : E.𝔸 𝒞.WW} (le : 𝒞 ≤ 𝒞')
    (e : (Iwasawa 𝒞'.WW G)ˣ) (h : E.spec (inclusionUltralimitRing le) x = algebraMap _ _ e.1 * E.spec (inclusionUltralimitRing le) y) :
    ∃ e : (Iwasawa 𝒞.WW G)ˣ, x = algebraMap _ _ e.1 * y :=
  (exists_retract le).elim fun _ R => (R.descend_unit e (h.trans (mul_comm _ _))).imp fun _ k => k.trans (mul_comm _ _)

theorem Agree₁.descend' {G A A' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [PComplete p A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A'] [PComplete p A'] {E : Edge p G} {f : A →+* A'} [IsLocalHom f] {r}
    {Θ Ξ : Bool → E.𝔸 A} (h : Agree₁ E (E.spec f ∘ Θ) (E.spec f ∘ Ξ)) (R : Retract.IsResidualRetraction f r) :
    (∀ t, Associated (Θ t) (Ξ t)) ∧ ((∀ t, (Ξ t).Primitive) → Agree₁ E Θ Ξ) := by
  obtain ⟨b', e', one, h⟩ := h
  simp only [Function.comp_apply] at h
  have one' (t) : b' t * b' (!t) = 1 := by cases t; exacts [(mul_comm _ _).trans one, one]
  have oneD (t) := congrArg (E.ofD A') (one' t)
  simp only [RingHom.map_mul, RingHom.map_one] at oneD
  choose b e o u k using fun t => R.descend (x := Θ t) (y := Ξ t) (h (!t)).1 (.of_mul_eq_one_right _ (one' t)) (e' t) (by
    rw [(h t).2]; linear_combination E.spec f (Ξ t) * algebraMap _ _ (e' t).1 * oneD t)
  refine ⟨fun t => (associated_mul_unit_right _ _ ((u t).map (E.ofD A))).trans (by
    rw [k]; exact associated_mul_unit_left _ _ ((e t).isUnit.map _)), fun pr => ?_⟩
  obtain ⟨n, N⟩ := R.descend_unit (x := Θ true * Θ false) (y := Ξ true * Ξ false) (e' true * e' false) (by
    simp only [RingHom.map_mul, Units.val_mul, (h _).2]
    have : E.ofD A' (b' true) * E.ofD A' (b' false) = 1 := oneD true
    linear_combination E.spec f (Ξ true) * algebraMap _ _ (e' true).1 * E.spec f (Ξ false) * algebraMap _ _ (e' false).1 * this)
  obtain ⟨c, hc⟩ := (u true).exists_right_inv
  have cD := congrArg (E.ofD A) hc
  have eD := congrArg (algebraMap _ (E.𝔸 A)) (e true).mul_inv
  rw [RingHom.map_mul, RingHom.map_one] at cD eD
  refine ⟨fun t => bif t then c else b true, fun t => bif t then e true else n * (e true)⁻¹, (mul_comm _ _).trans hc,
    Bool.forall_bool.2 ⟨⟨o true, (mul_cancel_left_mem_nonZeroDivisors (E.mem_nonZeroDivisors (pr true))).1 ?_⟩, (o true).of_mul_eq_one hc, ?_⟩⟩ <;>
    simp only [cond_true, cond_false, Units.val_mul, RingHom.map_mul]
  · linear_combination algebraMap _ _ (e true)⁻¹.1 * (E.ofD A (b true) * N - Θ false * k true) - Ξ true * Θ false * eD
  · linear_combination E.ofD A c * k true - Θ true * cD

theorem Agree₁.descend {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {Θ Ξ : Bool → E.𝔸 𝒞.WW} (le : 𝒞 ≤ 𝒞')
    (h : Agree₁ E (E.spec (Coef.inclusionUltralimitRing le) ∘ Θ) (E.spec (Coef.inclusionUltralimitRing le) ∘ Ξ)) :
    (∀ t, Associated (Θ t) (Ξ t)) ∧ ((∀ t, (Ξ t).Primitive) → Agree₁ E Θ Ξ) :=
  (Coef.exists_retract le).elim fun _ R => h.descend' R

end ArtinSoluble.L.Fam
