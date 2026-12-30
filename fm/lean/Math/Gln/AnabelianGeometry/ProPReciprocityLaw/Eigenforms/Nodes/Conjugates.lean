import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Restriction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Nodes.Sums

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
open Filter Topology Module Matrix AnabelianReciprocityLaw ProP.Count

variable {p : ℕ} [Fact p.Prime] {τ : Automorphism p} {w n : ℕ}

theorem apply_padic_of_isometry (hτ : Isometry τ) (c : ℚ_[p]) : τ c = c :=
  congrFun ((Padic.denseRange_ratCast p).equalizer (hτ.continuous.comp (continuous_algebraMap ℚ_[p] _))
    (continuous_algebraMap ℚ_[p] _) (funext fun q => by simp only [Function.comp_apply, map_ratCast])) c

theorem exists_extension (hτ : Isometry τ) : ∃ u : ℂ_[p] ≃+* ℂ_[p], Continuous u ∧ Continuous u.symm ∧
    ∀ z, u (algebraMap (PadicAlgCl p) _ z) = algebraMap (PadicAlgCl p) _ (τ z) :=
  ⟨UniformSpace.Completion.mapRingEquiv τ hτ.continuous (hτ.right_inv τ.apply_symm_apply).continuous,
    UniformSpace.Completion.continuous_map, UniformSpace.Completion.continuous_map,
    UniformSpace.Completion.map_coe hτ.uniformContinuous⟩

section groups
variable {P : Type} [Group P] [TopologicalSpace P] {t : Character p P}

theorem map_mem_crossedHoms {t' : Character p P} (hτ : Continuous τ) (h : ∀ y, τ (t y) = t' y)
    {c : P → PadicAlgCl p} (hc : c ∈ crossedHoms t) : (fun y => τ (c y)) ∈ crossedHoms t' :=
  ⟨hτ.comp hc.1, fun x y => by simp only [hc.2 x y, map_add, map_mul, h]⟩

def ClassHasWeight (t : Character p P) (a : Fin n → ℂ_[p]) (y : Fin n → P) (w : ℕ) (σ : Automorphism p)
    (κ : MulAut P) : Prop :=
  ∀ s : ℂ_[p] ≃+* ℂ_[p], Isometry s → (∀ z, s (algebraMap (PadicAlgCl p) _ z) = algebraMap (PadicAlgCl p) _ (σ z)) →
    ∀ f : cohomology t, ∑ i, s (a i) * algebraMap (PadicAlgCl p) _ ((pullback t t κ f).1 (y i)) =
      algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter (PadicAlgCl p) p σ : ℤ_[p]ˣ) : ℤ_[p]) ^ w *
        ∑ i, a i * algebraMap (PadicAlgCl p) _ (f.1 (y i))

theorem hasWeight_of_cycle [FiniteDimensional (PadicAlgCl p) (cohomology t)] {r : ℕ}
    (b : Basis (Fin r) (PadicAlgCl p) (Member t)) {a : Fin n → ℂ_[p]} {y : Fin n → P} {Φ : Automorphism p → MulAut P}
    {f₀ : cohomology t} (ne : ∑ i, a i * algebraMap (PadicAlgCl p) _ (f₀.1 (y i)) ≠ 0)
    (h : ∀ᶠ σ in localGalois p, ClassHasWeight t a y w σ (Φ σ)) :
    HasWeight (fun σ => LinearMap.toMatrix b b (memberAction t (Φ σ))) w := by
  obtain ⟨d, hd⟩ := exists_predual b
  have expand (c : Fin n → ℂ_[p]) (f : cohomology t) : ∑ i, c i * algebraMap (PadicAlgCl p) _ (f.1 (y i)) =
      ∑ j, algebraMap (PadicAlgCl p) _ (b j f) * ∑ i, c i * algebraMap (PadicAlgCl p) _ ((d j).1 (y i)) := by
    have value (z : P) : f.1 z = ∑ j, (d j).1 z * b j f := by
      simpa only [hd, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, memberClass_apply] using
        (LinearMap.congr_fun (b.sum_repr (memberClass t z)) f).symm
    simp only [value, map_sum, map_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring)
  refine ⟨fun j => ∑ i, a i * algebraMap (PadicAlgCl p) _ ((d j).1 (y i)), fun zero => ne ((expand _ _).trans
    (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (congrFun zero j))), ?_⟩
  filter_upwards [h, eventually_all.2 fun j => eventually_all.2 fun i => eventually_localGalois_apply ((d j).1 (y i))]
    with σ weight fixes s isometry above
  refine funext fun j => Eq.trans ?_ (weight s isometry above (d j))
  rw [expand]
  simp only [mulVec, dotProduct, map_apply, LinearMap.toMatrix_apply, hd, memberAction_apply, Function.comp_apply,
    map_sum, map_mul, above, fixes]

end groups

variable {K : Type} [Field K] {X : Extension K} {ι : AlgebraicClosure K →+* PadicAlgCl p} {A V : Subgroup X.Δ}

theorem IsPiece.exists_cycle (piece : IsPiece X ι A) {t : Character p A} (ht : IsOpen (t.ker : Set A)) (t1 : t ≠ 1)
    (hτ : Isometry τ) (hw : w ≤ 1) : ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (y : Fin n → A) (f : cohomology t),
      ∑ i, a i * algebraMap (PadicAlgCl p) _ (f.1 (y i)) ≠ 0 ∧
      HasLifts X ι A fun σ κ => FixesCharacter t κ → ClassHasWeight t a y w (τ * σ.toRingEquiv * τ⁻¹) κ := by
  have := piece.compactSpace
  obtain ⟨u, continuous, continuous', hu⟩ := exists_extension hτ
  obtain ⟨t', ht'⟩ : ∃ t' : Character p A, ∀ y, τ.symm (t y) = t' y :=
    ⟨(Units.map τ.symm.toMonoidHom).comp t, fun _ => rfl⟩
  have ker : t'.ker = t.ker := Subgroup.ext fun y => by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← Units.val_eq_one, ← ht', τ.symm.map_eq_one_iff, Units.val_eq_one]
  obtain ⟨n, a, y, one, ⟨c, hc, ne⟩, lifts⟩ := piece.weights t' (ker ▸ ht)
    (fun eq => t1 (MonoidHom.ker_eq_top_iff.1 (by rw [← ker, eq, MonoidHom.ker_one]))) w hw
  replace one (i) : t (y i) = 1 := ker.le (one i)
  obtain ⟨_, _, _, -, span, -⟩ := piece.irreducible
  obtain ⟨d, hd, ne⟩ := span.exists_crossedHom (ker ▸ ht) hc ne
  refine ⟨n, fun i => u (a i), y,
    cohomologyClass ht ⟨_, map_mem_crossedHoms hτ.continuous (fun y => by rw [← ht', τ.apply_symm_apply]) hd⟩, ?_,
    fun U hU => (lifts U hU).mono fun σ ⟨e, he, κ, acts, weight⟩ =>
      ⟨e, he, κ, acts, fun fixes s isometry above f => ?_⟩⟩
  · simpa only [cohomologyClass_apply ht _ (one _), map_sum, map_mul, hu] using (map_ne_zero u).2 ne
  obtain ⟨c, rfl⟩ := cohomologyClass_surjective ht t1 f
  obtain ⟨s', hs'⟩ : ∃ s' : ℂ_[p] →+* ℂ_[p], ⇑s' = fun z => u.symm (s (u z)) := ⟨(u⁻¹ * s * u).toRingHom, rfl⟩
  have above' (z) : s' (algebraMap (PadicAlgCl p) _ z) = algebraMap (PadicAlgCl p) _ (σ z) := by
    rw [hs', u.symm_apply_eq, hu, hu, above]
    exact congrArg (fun z => algebraMap (PadicAlgCl p) ℂ_[p] (τ (σ z))) (τ.symm_apply_apply z)
  have padic (z : ℚ_[p]) : u (algebraMap _ _ z) = algebraMap _ _ z := by
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), hu, apply_padic_of_isometry hτ]
  have := congrArg u (weight s' (hs' ▸ continuous'.comp (isometry.continuous.comp continuous)) above' _
    (isCocycle_iff.2 (map_mem_crossedHoms (τ := τ.symm) (hτ.right_inv τ.apply_symm_apply).continuous ht' c.2)))
  rw [map_mul (cyclotomicCharacter _ p), map_mul (cyclotomicCharacter _ p), map_inv, mul_inv_cancel_comm]
  simpa only [map_sum, map_mul, map_pow, hs', hu, padic, RingEquiv.apply_symm_apply, fixes.coe_pullback,
    Function.comp_apply, cohomologyClass_apply ht _ (one _),
    cohomologyClass_apply ht _ ((fixes.apply_eq _).trans (one _))] using this

theorem IsPiece.hasWeight (piece : IsPiece X ι A) (le : A ≤ V) {Ψ : Automorphism p → MulAut X.Δ} {t : Character p V}
    [FiniteDimensional (PadicAlgCl p) (cohomology t)] (induces : (Marking.id X).Induces ι (localGalois p) Ψ)
    (hV : IsOpen (V : Set X.Δ)) (ht : IsOpen (t.ker : Set V)) (t1 : t.comp (Subgroup.inclusion le) ≠ 1)
    (onto : Function.Surjective (restriction le t)) {r : ℕ} (b : Basis (Fin r) (PadicAlgCl p) (Member t))
    (hτ : Isometry τ) (hw : w ≤ 1) : HasWeight (shift τ 1 (memberMatrix b Ψ)) w := by
  obtain ⟨n, a, y, f, ne, lifts⟩ := piece.exists_cycle (isOpen_ker_restrict le ht) t1 hτ hw
  obtain ⟨f, rfl⟩ := onto f
  have near : ∀ᶠ σ in localGalois p,
      ClassHasWeight t a (fun i => Subgroup.inclusion le (y i)) w (τ * σ * τ⁻¹) (restrictAut V (Ψ σ)) :=
    eventually_map.2 <| (lifts.eventually le induces hV ht).mono fun σ ⟨κ, weight, h⟩ s isometry above f => by
      have := weight h.fixes s isometry above (restriction le t f)
      rwa [← h.apply] at this
  refine hasWeight_of_cycle b (y := fun i => Subgroup.inclusion le (y i)) (f₀ := f)
    (Φ := fun σ => restrictAut V (Ψ ((τ ^ 1)⁻¹ * σ * τ ^ 1))) ne ?_
  filter_upwards [(tendsto_localGalois_conj (apply_padic_of_isometry hτ)).eventually near] with σ h
  simpa [mul_assoc] using h

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Nodes
