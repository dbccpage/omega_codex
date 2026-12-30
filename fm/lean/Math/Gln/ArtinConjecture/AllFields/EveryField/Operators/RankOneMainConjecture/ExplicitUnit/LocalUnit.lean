import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.Main
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues
open scoped Classical PowerSeries
open Filter Topology IsLocalRing Function
open ArtinSoluble (PComplete IsFiniteZpModule Iwasawa)
open ArtinSoluble.CA (IsCNL)
open ArtinSoluble.L ArtinSoluble.L.Loc
open ArtinSoluble.L.Vec hiding far
open MC (Ints 𝕆 onePow)
open scoped MC MC.Det
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {M : Model 𝔈 K} {s : Bool} {V : Vectors M .one} {G H Λ Λ' I I' A A' : Type}
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]
  [CommRing Λ'] [IsCNL Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] [CommRing I] [IsCNL I] [PComplete p I] [CommRing I'] [IsCNL I'] [PComplete p I'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A']
  {E : Edge p G} {E' : Edge p H} {S : Vec.Site K E} {S' : Vec.Site K E'} {q : I →+* A} {q' : I' →+* A'} {i : Z2 p →+* I} {i' : Z2 p →+* I'} {ε η : Kˣ → I} {ε' η' : Kˣ → I'}
  {D : E.𝔸 Λ →+* A} {D' : E'.𝔸 Λ' →+* A} {u u' : A}

scoped instance instIsCNLSubtypePadicAlgClMemSubringZ2 : IsCNL (Z2 p) := {}
open scoped ArtinSoluble.L.Vec.CoefficientExtension₂ in
scoped instance instIsLocalHomSubtypePadicAlgClMemSubringZ2RingHomAlgebraMap_artinConjecture : IsLocalHom (algebraMap (Z2 p) Λ) := inferInstance

def onU {A : Type} [Zero A] (η : Kˣ → A) (g : GL (Fin 1) K) : A := if g ∈ cpt K 1 then η g.det⁻¹ else 0

theorem mem_cpt {g : GL (Fin 1) K} : g ∈ cpt K 1 ↔ ‖g.det.1‖ = 1 := and_iff_right_of_imp fun h a b => by
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, ← Matrix.det_fin_one g.1]; exact h.le

theorem map_onUnits {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') {η : Kˣ → A} {η' : Kˣ → A'} (e : ∀ z : Kˣ, ‖z.1‖ = 1 → f (η z) = η' z) (g) : f (onU η g) = onU η' g := by
  unfold onU; split_ifs with h
  exacts [e _ (by rw [Units.val_inv_eq_inv_val, norm_inv, h.2, inv_one]), f.map_zero]

theorem support_onUnits_subset {A : Type} [Zero A] (η : Kˣ → A) : support (onU η) ⊆ cpt K 1 := fun _ h => (ite_ne_right_iff.1 h).1

variable (M Λ) in
include M in
theorem referenceFunction_eq_of_weight_zero {w : Fin 1 → ℤ} (e : w 0 = 0) : An.ref (K := K) Λ w = onU 1 := funext fun g => by
  unfold onU; split_ifs with h
  · refine .trans ?_ (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := Λ) (Subsingleton.strictAnti w)).one
    have : g ∈ An.iwahoriSubgroup₈ K 1 := Subgroup.subset_closure ⟨h, fun _ _ l => (l.ne (Subsingleton.elim ..)).elim⟩
    simp [An.ref, this, e, An.cycPow]
  exact notMem_support.1 fun m => h (An.ContinuationRules.support_reference_subset m)

variable (M Λ) in
theorem cen_one : An.ContinuationRules.Cen M (onU (1 : Kˣ → Λ)) := referenceFunction_eq_of_weight_zero M Λ (w := 0) rfl ▸ An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := Λ) (Subsingleton.strictAnti _)

variable (M Λ) in
def ind : lat K Λ .one := ⟨onU 1, by
  have h := (An.reference_mem_lat_and_hasNebentypus (F := M) (𝒱 := .one)).1
  rw [referenceFunction_eq_of_weight_zero M _ rfl] at h
  rw [← funext (map_onUnits (K := K) (algebraMap (Z2 p) Λ) (η := 1) (η' := 1) fun _ _ => map_one _)]
  refine (Submodule.span_le (p := ((lat K Λ .one).restrictScalars (Z2 p)).comap ((Algebra.linearMap (Z2 p) Λ).compLeft _))).2 ?_ h
  rintro _ ⟨f, m, rfl⟩; exact Submodule.subset_span ⟨f, m, rfl⟩⟩

theorem map_a {φ} (k : E.IsHom E' φ) (e : ∀ z : Kˣ, ‖z.1‖ = 1 → φ (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (α) :
    Edge.map k j (V.a S Λ s (ind M Λ) α) = V.a S' Λ' s (ind M Λ') α := V.map S S' k e j hj s _ _ (map_onUnits j fun _ _ => j.map_one) α

theorem map_mu {φ} (k : E.IsHom E' φ) (e : ∀ z : Kˣ, ‖z.1‖ = 1 → φ (S.π z) = S'.π z) (j : Λ →+* Λ') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (α) :
    Edge.map k j (mu M s S Λ (algebraMap Λ _ ∘ onU 1) α) = mu M s S' Λ' (algebraMap Λ' _ ∘ onU 1) α := by
  rw [An.map_mu k e j hj (An.MeasureScalarRules.cont_algebraMap (cen_one M Λ).cont) ((support_comp_subset (map_zero _) _).trans (support_onUnits_subset _))]
  congr 1; ext g
  simp only [Function.comp, onU]; split_ifs <;> simp only [Pi.one_apply, map_one, map_zero]

variable (s V S Λ) in
theorem exists_ratio : ∃ l, IsUnit l ∧ ∀ α, l * mu M s S Λ (algebraMap Λ _ ∘ onU 1) α = V.a S Λ s (ind M Λ) α := by
  obtain ⟨l, u, h⟩ := An.exists_unit (Λ := Z2 p) s S V 1
  have n := (An.reference_mem_lat_and_hasNebentypus (F := M) (𝒱 := .one)).2
  rw [referenceFunction_eq_of_weight_zero M _ rfl] at n
  refine ⟨_, u.map (E.spec (algebraMap _ Λ)), fun α => ?_⟩
  rw [← map_a (S := S) E.isHom_id (fun _ _ => rfl) (algebraMap (Z2 p) Λ) fun _ => rfl, ← map_mu (S := S) E.isHom_id (fun _ _ => rfl) (algebraMap (Z2 p) Λ) fun _ => rfl, ← h _ n, map_mul]; rfl

variable (S q i ε D) in
structure At : Prop where
  le : E.𝕀 Λ ≤ (maximalIdeal A).comap D
  ex : ∃ f : Iwasawa Λ G →+* I, IsLocalHom f ∧ (∀ a, D (algebraMap _ _ a) = q (f a)) ∧ (∀ z, f (algebraMap Λ _ (algebraMap _ Λ z)) = i z) ∧ ∀ z : Kˣ, ‖z.1‖ = 1 → f (ArtinSoluble.Iwasawa.of Λ (S.π z)) = ε z

theorem At.map (h : At S q i ε D) (Ψ : I →+* I') [IsLocalHom Ψ] (Φ : A →+* A') [IsLocalHom Φ] (sq : Φ.comp q = q'.comp Ψ) (hi : ∀ z, Ψ (i z) = i' z) (e : ∀ z : Kˣ, ‖z.1‖ = 1 → Ψ (ε z) = ε' z) :
    At S q' i' ε' (Φ.comp D) :=
  let ⟨f, _, a, b, c⟩ := h.ex
  ⟨fun _ m => map_nonunit Φ _ (h.le m), Ψ.comp f, inferInstance, fun x => (congrArg Φ (a x)).trans (RingHom.congr_fun sq _), fun z => (congrArg Ψ (b z)).trans (hi z),
    fun z n => (congrArg Ψ (c z n)).trans (e z n)⟩

variable (s V) in
theorem At.agree (h : At S q i ε D) (h' : At S' q i ε D') (α) :
    D (V.a S Λ s (ind M Λ) α) = D' (V.a S' Λ' s (ind M Λ') α) ∧ ∀ U ⊆ cpt K 1, D (meas M s S Λ α U) = D' (meas M s S' Λ' α U) := by
  obtain ⟨G₀, _, _, _, E₀, S₀, un⟩ := Vec.exists_isUniv K
  obtain ⟨φ, k, e⟩ := un.exists_hom S
  obtain ⟨φ', k', e'⟩ := un.exists_hom S'
  obtain ⟨f, _, a, b, c⟩ := h.ex
  obtain ⟨f', _, a', b', c'⟩ := h'.ex
  have x : f.comp ((ArtinSoluble.Iwasawa.push Λ φ).toRingHom.comp (ArtinSoluble.Iwasawa.mapCoeff G₀ (algebraMap (Z2 p) Λ))) =
      f'.comp ((ArtinSoluble.Iwasawa.push Λ' φ').toRingHom.comp (ArtinSoluble.Iwasawa.mapCoeff G₀ (algebraMap (Z2 p) Λ'))) := by
    refine MC.Det.hom_ext (p := p) (fun g => by simpa using map_nonunit f _ (MC.Det.of_sub (p := p) (φ g))) (by simp [b, b']) fun g => ?_
    obtain ⟨z, n, rfl⟩ := un.exists_unit g
    simp [e z n, e' z n, c z n, c' z n]
  have y := RingHom.congr_fun <| Bdry.hom_ext (F := D.comp (Edge.map k (algebraMap (Z2 p) Λ))) (F' := D'.comp (Edge.map k' (algebraMap (Z2 p) Λ'))) (maximalIdeal _)
    (fun a m => h.le ((Edge.extends_map (h := k) (f := algebraMap (Z2 p) Λ)).mem (Ideal.mem_map_of_mem _ m))) fun r => by
      simp only [RingHom.comp_apply, Edge.map_algebraMap, a, a']; exact congrArg q (RingHom.congr_fun x r)
  simp only [RingHom.comp_apply] at y
  refine ⟨?_, fun U le => ?_⟩
  · rw [← map_a k e (algebraMap (Z2 p) Λ) fun _ => rfl, y, map_a k' e' _ fun _ => rfl]
  rw [← meas_map M s S₀ (Z2 p) S k (algebraMap _ Λ) e (fun _ => rfl) fun g m => e _ (le m).2, y, meas_map M s S₀ (Z2 p) S' k' _ e' (fun _ => rfl) fun g m => e' _ (le m).2]

variable (s V q i ε η u) in
structure IsExplicitLocalUnit : Prop where
  unit : IsUnit u
  cont : IsCont (maximalIdeal A) (onU (q ∘ η))
  ex : ∃ (G Λ : Type) (_ : CommGroup G) (_ : TopologicalSpace G) (_ : IsFiniteZpModule p G) (_ : CommRing Λ) (_ : IsCNL Λ) (_ : PComplete p Λ) (_ : Algebra (Z2 p) Λ) (E : Edge p G)
    (S : Vec.Site K E) (D D' : E.𝔸 Λ →+* A), At S q i ε D ∧ At S q i (η * ε) D' ∧
    ∀ α, u * adic (maximalIdeal A) (fun U => D (meas M s S Λ α U)) (onU (q ∘ η)) = D' (V.a S Λ s (ind M Λ) α)

namespace IsExplicitLocalUnit
variable (h : IsExplicitLocalUnit s V q i ε η u)
include h

theorem eq (a : At S q i ε D) (b : At S' q i (η * ε) D') (α) : u * adic (maximalIdeal A) (fun U => D (meas M s S Λ α U)) (onU (q ∘ η)) = D' (V.a S' Λ' s (ind M Λ') α) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a', b', e⟩ := h.ex
  rw [(b.agree s V b' α).1, ← e]
  exact congrArg _ (adic_congr h.cont fun U t => (a.agree s V a' α).2 U (t.3.trans (support_onUnits_subset _)))

theorem unique (k : IsExplicitLocalUnit s V q i ε η u') : u = u' := by
  obtain ⟨_, Λ, _, _, _, _, _, _, _, _, S, _, D', a, b, e⟩ := h.ex
  obtain ⟨α, un⟩ := (V.isVectors S Λ).unit s (ind M Λ) 1 ((congrArg IsUnit (cen_one M Λ).one).mpr isUnit_one)
  exact (isUnit_of_dvd_unit (Dvd.intro_left _ (e α)) (un.map D')).mul_right_cancel ((e α).trans (k.eq a b α).symm)

theorem map (Ψ : I →+* I') [IsLocalHom Ψ] (Φ : A →+* A') [IsLocalHom Φ] (sq : Φ.comp q = q'.comp Ψ) (hi : ∀ z, Ψ (i z) = i' z) (hε : ∀ z : Kˣ, ‖z.1‖ = 1 → Ψ (ε z) = ε' z)
    (hη : ∀ z : Kˣ, ‖z.1‖ = 1 → Ψ (η z) = η' z) : IsExplicitLocalUnit s V q' i' ε' η' (Φ u) := by
  obtain ⟨G, Λ, _, _, _, _, _, _, _, E, S, D, D', a, b, e⟩ := h.ex
  have f := funext (map_onUnits Φ (η := q ∘ η) (η' := q' ∘ η') fun z n => (RingHom.congr_fun sq _).trans (congrArg q' (hη z n)))
  refine ⟨h.unit.map Φ, f ▸ h.cont.map Φ (map_nonunit Φ), G, Λ, _, _, ‹_›, _, ‹_›, ‹_›, _, E, S, _, _, a.map Ψ Φ sq hi hε,
    b.map Ψ Φ sq hi fun z n => (Ψ.map_mul ..).trans (congrArg₂ _ (hη z n) (hε z n)), fun α => ?_⟩
  rw [RingHom.comp_apply, ← e, map_mul, map_adic (J := maximalIdeal A') (An.ContinuationRules.dist_map ((isMeas M s 1 S Λ).dist α) D) h.cont Φ (map_nonunit Φ), f]; rfl
end IsExplicitLocalUnit

theorem at_twist (le : E.𝕀 Λ ≤ (maximalIdeal A).comap D) (f : Iwasawa Λ G →+* I) [IsLocalHom f] (a : ∀ a, D (algebraMap _ _ a) = q (f a)) (b : ∀ z, f (algebraMap Λ _ (algebraMap _ Λ z)) = i z)
    (c : ∀ z, f (ArtinSoluble.Iwasawa.of Λ (S.π z)) = ε z) (ψ : G →* Λˣ) (sm) (d : ∀ z, f (algebraMap Λ _ (ψ (S.π z))) = η z) : At S q i ε D ∧ At S q i (η * ε) (D.comp (E.twist ψ sm)) := by
  have : IsLocalHom (Edge.twist₀ (p := p) ψ sm) := MC.Det.isLocal (p := p) (fun g u => sm g (by simpa using u.map (ArtinSoluble.Iwasawa.aug Λ G))) (by simp)
  exact ⟨⟨le, f, ‹_›, a, b, fun z _ => c z⟩, fun _ m => le ((E.extends_twist ψ sm).mem m), f.comp (Edge.twist₀ (p := p) ψ sm), inferInstance,
    fun x => by rw [RingHom.comp_apply, Edge.twist_algebraMap, a]; rfl, by simp [b], fun z _ => by simp [Algebra.smul_def, c, d]⟩

variable (S) in
theorem twf_onU_one_eq (ψ : G →* Λˣ) : An.ContinuationRules.twistByDetCharacter S (onU 1) ψ = onU fun z => (ψ (S.π z)).1 := funext fun g => by simp [An.ContinuationRules.twistByDetCharacter, onU]

theorem map_vec (le : E.𝕀 Λ ≤ (maximalIdeal A).comap D) {f : Kˣ → Λ} (c : IsCont (maximalIdeal Λ) (onU f)) {η : Kˣ → A} (e : ∀ z, D (algebraMap (Iwasawa Λ G) _ (algebraMap Λ _ (f z))) = η z) (α) :
    D (mu M s S Λ (algebraMap Λ _ ∘ onU f) α) = adic (maximalIdeal A) (fun U => D (meas M s S Λ α U)) (onU η) :=
  (map_adic ((isMeas M s 1 S Λ).dist α) (An.MeasureScalarRules.cont_algebraMap c) D le).trans <| congrArg _ <| funext <|
    map_onUnits (D.comp (algebraMap Λ _)) fun z _ => by rw [← e, ← IsScalarTower.algebraMap_apply]; rfl

end ArtinAllFields.EF.Op.EulerCycleRatio.KernelInterpolation.RankOneShellValues
