import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Domain
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.Normality.FlatAscent
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
open IsLocalRing
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L
open Iwasawa

theorem Bdry.normalMod {R D : Type} [CommRing R] [IsNoetherianRing R] [CommRing D] [IsDomain D] [IsIntegrallyClosed D] {I : Ideal R} {T : R}
    (f : R →+* D) (hf : Function.Surjective f) (hI : I ≤ RingHom.ker f) (hT : f T ≠ 0) :
    CA.NormalMod ((RingHom.ker f).map (algebraMap R (Bdry I T))) := by
  have le := powers_le_nonZeroDivisors_of_noZeroDivisors hT
  have := IsLocalization.isDomain_localization le
  have := isIntegrallyClosed_of_isLocalization (Localization.Away (f T)) _ le
  obtain ⟨F, hF⟩ : ∃ F : Bdry I T →+* Localization.Away (f T), ∀ a, F (algebraMap R _ a) = algebraMap D _ (f a) :=
    ⟨_, lift_algebraMap ⊥ ((algebraMap D _).comp f) (Ideal.map_le_iff_le_comap.2 fun a h => by simp [RingHom.mem_ker.1 (hI h)])
      (IsLocalization.Away.algebraMap_isUnit _)⟩
  have h1 : (RingHom.ker f).map (algebraMap R _) ≤ RingHom.ker F := Ideal.map_le_iff_le_comap.2 fun a h => by simp [hF, RingHom.mem_ker.1 h]
  rw [h1.antisymm fun x hx => ?_]
  · refine CA.normalMod_ker fun y => ?_
    obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (f T) y
    obtain ⟨a, rfl⟩ := hf a
    exact ⟨algebraMap R _ a * inv I T ^ n, by rw [map_mul, hF, ← h, ← hF, mul_assoc, ← map_pow, ← map_mul, pow_mul_inv_pow, map_one, mul_one]⟩
  obtain ⟨a, i, h⟩ := approx_one x
  have h := Ideal.map_mono hI h
  have := sub_mem hx (h1 h)
  rw [sub_sub_cancel, Ideal.mul_unit_mem_iff_mem _ (isUnit_inv.pow i), RingHom.mem_ker, hF,
    map_eq_zero_iff _ (IsLocalization.injective (Localization.Away (f T)) le)] at this
  exact (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ this))).1 h

namespace Edge
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (E : Edge p G)

theorem isIntegrallyClosed_of_field (k : Type) [Field k] [CharP k p] : IsIntegrallyClosed (E.𝔸 k) := by
  obtain ⟨H, hc, hH⟩ : ∃ H : Subgroup G, IsClosed (H : Set G) ∧ ∀ g, g ∈ H ↔ IsOfFinOrder (g : G ⧸ E.D₀) :=
    ⟨(CommGroup.torsion (G ⧸ E.D₀)).comap (QuotientGroup.mk' _),
      (Set.Finite.isClosed (IsFiniteZpModule.finite_torsion (p := p) (G := G ⧸ E.D₀))).preimage QuotientGroup.continuous_mk, fun _ => .rfl⟩
  have : IsFiniteZpModule p H := .subgroup _ hc
  have : IsMulTorsionFree (G ⧸ H) := .of_not_isOfFinOrder <| QuotientGroup.mk_surjective.forall.2 fun g h e => h <| by
    obtain ⟨n, n0, e⟩ := e.exists_pow_eq_one
    rw [← QuotientGroup.mk_pow] at e
    rw [QuotientGroup.eq_one_iff, hH] at e ⊢
    exact .of_pow e n0.ne'
  let i : H →ₜ* G := ⟨H.subtype, continuous_subtype_val⟩
  let q : G →ₜ* G ⧸ H := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
  obtain ⟨_, _, _, -, -, h'⟩ := exists_slices (p := p) i Subtype.val_injective
  obtain ⟨e, he, -⟩ := h' k
  obtain ⟨n, ⟨c⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G := H)
  obtain ⟨n', ⟨c'⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G := G ⧸ H)
  have : IsIntegrallyClosed (Iwasawa k (G ⧸ H)) := .of_equiv (coords k c').symm.toRingEquiv
  have h1 : RingHom.ker (push k q).toRingHom = augIdeal k (H : Set G) :=
    (ker_push (p := p) q).trans (congrArg _ (Set.ext QuotientGroup.eq_one_iff))
  have h3 := Bdry.normalMod (I := E.I k) (T := E.T k) (push k q).toRingHom (push_surjective (p := p) QuotientGroup.mk_surjective)
    (h1 ▸ E.I_le (by simp [maximalIdeal_eq_bot]) fun d a b => of_sub_one_mem_augIdeal ((hH d).2
      (((QuotientGroup.eq_one_iff (N := E.D₀) d).2 ⟨a, b⟩).symm ▸ .one))) fun h => by
      have : Iwasawa.of k (q E.γ) = 1 := by simpa [T, sub_eq_zero] using h
      obtain ⟨n, n0, e⟩ := ((hH _).1 ((QuotientGroup.eq_one_iff E.γ).1 ((map_eq_one_iff _ (of_injective (p := p))).1 this))).exists_pow_eq_one
      have : E.ℓ (E.γ ^ n) = 1 := ((QuotientGroup.eq_one_iff (E.γ ^ n)).1 e).2
      simpa [n0.ne', E.ℓ_γ] using congrArg Multiplicative.toAdd this
  have h4 : augIdeal k (H : Set G) ≤ (E.I k).radical := augIdeal_le.2 fun g hg => by
    obtain ⟨m, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) ((hH g).1 hg)
    have e := (QuotientGroup.eq_one_iff (g ^ p ^ m)).1 e
    have : CharP (Iwasawa k G) p := charP_of_injective_algebraMap (algebraMap k _).injective p
    exact ⟨p ^ m, by rw [sub_pow_char_pow, one_pow, ← map_pow]; exact E.of_sub_one_mem_I k e.1 e.2⟩
  have h5 : (maximalIdeal (Iwasawa k H)).map (push k i).toRingHom = augIdeal k (H : Set G) := by
    rw [maximalIdeal_eq (p := p), adicIdeal, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq, augIdeal, augIdeal, Ideal.map_span, Set.image_image]
    congr 1; ext x
    exact ⟨fun ⟨d, _, e⟩ => ⟨i d, d.2, by simpa using e⟩, fun ⟨d, h, e⟩ => ⟨⟨d, h⟩, trivial, by simpa using! e⟩⟩
  let _ := (push k i).toRingHom.toAlgebra
  have := Bdry.flat_of_pi (e.toLinearEquiv (R := Iwasawa k H) fun a x => funext (he a x))
  have := Module.Flat.trans (Iwasawa k H) (Iwasawa k G) (E.𝔸 k)
  have h2 : (maximalIdeal (Iwasawa k H)).map (algebraMap _ (E.𝔸 k)) = (augIdeal k (H : Set G)).map (algebraMap _ _) := by
    rw [IsScalarTower.algebraMap_eq (Iwasawa k H) (Iwasawa k G), ← Ideal.map_map]; exact congrArg _ h5
  refine CA.isIntegrallyClosed_of_fibre (v := (0 : k)) (by simp [maximalIdeal_eq_bot]) (coords k c).toRingEquiv ?_ (by rwa [h2, ← h1])
  exact h2.trans_le ((Ideal.map_mono h4).trans ((Ideal.map_radical_le _).trans
    ((Ideal.isRadical_jacobson _).radical_le_iff.2 (IsAdicComplete.le_jacobson_bot (E.𝕀 k)))))

variable (A Λ : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]

theorem map_max_le : (maximalIdeal A).map (algebraMap A _) ≤ E.𝕀 A := Ideal.map_le_iff_le_comap.2 fun a h => by
  rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A (Iwasawa A G)]; exact Ideal.mem_map_of_mem _ (E.algebraMap_mem_I h)

theorem isIntegrallyClosed_of_regular {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] {v : V} (hv : maximalIdeal V = .span {v})
    {n : ℕ} (e : A ≃+* MvPowerSeries (Fin n) V) : IsIntegrallyClosed (E.𝔸 A) := by
  have := charP_residueField A (Fact.out : p.Prime)
  have := E.isIntegrallyClosed_of_field (ResidueField A)
  refine CA.isIntegrallyClosed_of_fibre hv e ((E.map_max_le A).trans (IsAdicComplete.le_jacobson_bot _)) ?_
  rw [← ker_residue, ← E.ker_spec_of_surjective _ residue_surjective]
  exact CA.normalMod_ker (E.spec_surjective _ residue_surjective)

theorem span_eq_top_aux {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B'] [Algebra A Λ] [Module.Finite A Λ] (f : A →+* B) (g : Λ →+* B')
    (e : ∀ a, algebraMap B B' (f a) = g (algebraMap A Λ a)) (I : Ideal B) (J : Ideal B') [IsAdicComplete I B] [IsHausdorff J B']
    (hI : (maximalIdeal A).map f ≤ I) (hJ : I.map (algebraMap B B') ≤ J) (h : ∀ x, ∃ b, x - algebraMap B B' b ∈ (maximalIdeal Λ).map g) :
    Submodule.span B (Set.range g) = ⊤ ∧ Module.Finite B B' := by
  have : IsHausdorff I B' := .of_map hJ
  have fg : (Submodule.span B (Set.range g)).FG := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := Λ)
    let L : Λ →ₛₗ[f] B' := ⟨⟨g, map_add g⟩, by simp [Algebra.smul_def, e]⟩
    refine Submodule.fg_def.2 ⟨_, s.finite_toSet.image g, (Submodule.span_mono (Set.image_subset_range _ _)).antisymm (Submodule.span_le.2 ?_)⟩
    rintro _ ⟨a, rfl⟩
    exact Submodule.image_span_subset_span L s ⟨a, hs ▸ trivial, rfl⟩
  suffices k : _ from ⟨k, ⟨k ▸ fg⟩⟩
  refine CA.eq_top_of_complete I fg (eq_top_iff.2 fun x _ => ?_)
  let W := Submodule.span B (Set.range g) ⊔ I • ⊤
  let N : Ideal B' := ⟨⟨⟨{y | ∀ x, x * y ∈ W}, fun a b x => mul_add x _ _ ▸ add_mem (a x) (b x)⟩, by simp⟩,
    fun c y a x => mul_assoc x c y ▸ a _⟩
  obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal Λ) (J := N.comap g) (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨l, hP⟩ => (eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) P ?_)).ge
    refine (le_maximalIdeal (hP.comap (algebraMap A Λ)).ne_top).antisymm' (fun a ha => l fun x => ?_) ▸ maximalIdeal.isMaximal A
    rw [← e, mul_comm, ← Algebra.smul_def]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul (hI (Ideal.mem_map_of_mem _ ha)) trivial)) (Ideal.fg_of_isNoetherianRing _)
  induction n with
  | zero => simpa only [map_one, mul_one] using hn (x := 1) (by simp) x
  | succ n ih =>
    refine ih fun a ha x => ?_
    obtain ⟨b, hb⟩ := h x
    rw [← Ideal.map_le_iff_le_comap, pow_succ', Ideal.map_mul] at hn
    have := hn (Ideal.mul_mem_mul hb (Ideal.mem_map_of_mem g ha)) 1
    rw [one_mul, sub_mul, ← Algebra.smul_def] at this
    exact (W.sub_mem_iff_left (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)))).1 this

variable [IsAdicComplete (maximalIdeal Λ) Λ] [IsAdicComplete (maximalIdeal A) A]

theorem isPrime_map (P : Ideal Λ) [P.IsPrime] : (P.map (algebraMap Λ (E.𝔸 Λ))).IsPrime := by
  obtain ⟨S, _, _, _, _, _, π, _, g, -, hg, e⟩ := exists_image p (Ideal.Quotient.mk P)
  have := hg.isDomain
  rw [← P.mk_ker, e, RingHom.ker_comp_of_injective π hg, ← E.ker_spec]
  exact RingHom.ker_isPrime _

instance faithfulSMul : FaithfulSMul Λ (E.𝔸 Λ) :=
  have : Module.FaithfullyFlat Λ (E.𝔸 Λ) := ⟨fun m h => by
    rw [eq_maximalIdeal h, Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]; exact (E.isPrime_map Λ _).ne_top⟩
  inferInstance

variable [IsDomain Λ] [IsIntegrallyClosed Λ] [CharZero Λ]

open Polynomial in
theorem isIntegrallyClosed_aux {B B' : Type} [CommRing B] [CommRing B'] [IsDomain B] [IsDomain B'] [IsIntegrallyClosed B] [Algebra B B']
    [FaithfulSMul B B'] [IsDomain A] [IsIntegrallyClosed A] [Algebra A Λ] [Module.Finite A Λ] [FaithfulSMul A Λ] [Algebra Λ B']
    [Module.Flat Λ B'] [FaithfulSMul Λ B'] (f : A →+* B) (hf : Function.Injective f)
    (e : ∀ a, algebraMap B B' (f a) = algebraMap Λ B' (algebraMap A Λ a))
    (h : Submodule.span B (Set.range (algebraMap Λ B')) = ⊤ ∧ Module.Finite B B')
    (hP : ∀ P : Ideal Λ, P.IsPrime → (P.map (algebraMap Λ B')).IsRadical) : IsIntegrallyClosed B' := by
  have := h.2
  have := (algebraMap A Λ).charZero
  obtain ⟨θ, F, h1, h2, h3⟩ := CA.exists_generic_generator A Λ
  have ev (Q : A[X]) := map_aeval_eq_aeval_map (φ := f) (ψ := algebraMap Λ B') (RingHom.ext e) Q θ
  have : CharZero B := (f.charZero_iff hf).1 ‹_›
  refine (isIntegrallyClosed_iff (FractionRing B')).2 fun hz => CA.mem_range_of_flat hP hz h2 ?_
  rw [ev, ← derivative_map]
  refine CA.derivative_mul_mem (by rw [← ev, h1, map_zero]) h.1 (Set.forall_mem_range.2 fun b => ?_) hz
  obtain ⟨c, c0, Q, k⟩ := h3 b
  exact ⟨f c, (map_ne_zero_iff f hf).2 c0, Q.map f, by rw [← ev, k, Algebra.smul_def, Algebra.smul_def, e, map_mul]⟩

theorem isIntegrallyClosed_of_finite [IsDomain A] [IsIntegrallyClosed A] [IsIntegrallyClosed (E.𝔸 A)] (f : A →+* Λ) [IsLocalHom f]
    (hf : f.Finite) (hi : Function.Injective f) (hs : Function.Surjective ((residue Λ).comp f)) : IsIntegrallyClosed (E.𝔸 Λ) := by
  have := charP_residueField Λ (Fact.out : p.Prime)
  have h1 (x : E.𝔸 Λ) : ∃ b, x - E.spec f b ∈ (maximalIdeal Λ).map (algebraMap Λ _) :=
    (E.spec_surjective _ hs (E.spec (residue Λ) x)).imp fun b h => by
      rw [← ker_residue, ← E.ker_spec, RingHom.sub_mem_ker_iff, ← h]; exact (map_map f E.isHom_id E.isHom_id _ E.isHom_id b).symm
  have h2 : Function.Injective (E.spec f) := (injective_iff_map_eq_zero _).2 fun x h =>
    E.eq_zero_of_spec (fun _ : Unit => f) (fun a h => (map_eq_zero_iff f hi).1 (h ())) fun _ => h
  let _ := f.toAlgebra
  have : Module.Finite A Λ := hf
  have := (faithfulSMul_iff_algebraMap_injective A Λ).2 hi
  let _ := (E.spec f).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (E.𝔸 A) (E.𝔸 Λ)).2 h2
  exact isIntegrallyClosed_aux A Λ _ (FaithfulSMul.algebraMap_injective A (E.𝔸 A)) (E.spec_algebraMap f)
    (span_eq_top_aux A Λ _ _ (E.spec_algebraMap f) (E.𝕀 A) (E.𝕀 Λ) (E.map_max_le A)
      (Ideal.map_le_iff_le_comap.2 fun _ h => (E.extends_spec f).mem h) h1) fun P _ => (E.isPrime_map Λ P).isRadical

theorem isIntegrallyClosed [PerfectField (ResidueField Λ)] : IsIntegrallyClosed (E.𝔸 Λ) := by
  have := charP_residueField Λ (Fact.out : p.Prime)
  obtain ⟨V, _, _, n, f, hf, hi, hv, hs, -⟩ := CA.cohen p Λ
  have := hf.to_isIntegral.isLocalHom hi
  have : PComplete p (MvPowerSeries (Fin n) V) :=
    .of_mem (maximalIdeal _) fun h => PComplete.mem_maximalIdeal p Λ (by simpa using h.map f)
  have := E.isIntegrallyClosed_of_regular (MvPowerSeries (Fin n) V) hv (.refl _)
  exact E.isIntegrallyClosed_of_finite _ Λ f hf hi hs

end Edge
end ArtinSoluble.L
