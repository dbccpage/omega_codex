import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Remainder

noncomputable section

namespace ArtinSoluble

open IsLocalRing

variable {p : ℕ} {ι A B C G H : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

namespace Iwasawa

open scoped Remainder

namespace Kernel

theorem exact_of_residual {R P P₀ M : Type} [CommRing R] (I : Ideal R) [I.IsMaximal] [AddCommGroup P] [Module R P]
    [AddCommGroup P₀] [Module R P₀] [AddCommGroup M] [Module R M] [Module.Projective R P] [Module.Projective R P₀]
    [IsAdicComplete I M] (D : P →ₗ[R] P₀) (h : ∀ x, D x ∈ I • (⊤ : Submodule R P₀) → x ∈ LinearMap.ker D ⊔ I • ⊤)
    (f : P →ₗ[R] M) (hf : ∀ x, D x = 0 → f x = 0) : ∃ g, f = g ∘ₗ D := by
  refine RemainderLinear.exact (I := I) (LinearMap.ker D).subtype D (fun x => x.2) (fun f hf => ?_) f
    (LinearMap.ext fun x => hf x x.2)
  let _ := Ideal.Quotient.field I
  have h0 : I • (⊤ : Submodule R P) ≤ LinearMap.ker f := Submodule.smul_le.2 fun r hr x _ => by
    simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 hr]
  have hs : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  let D' := (Submodule.mapQ _ _ D (Submodule.smul_top_le_comap_smul_top I D)).extendScalarsOfSurjective hs
  obtain ⟨g, hg⟩ : (Submodule.liftQ _ f h0).extendScalarsOfSurjective hs ∈ LinearMap.range D'.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨x⟩ hx
    exact sup_le (fun y hy => LinearMap.congr_fun hf ⟨y, hy⟩) h0 (h x ((Submodule.Quotient.mk_eq_zero _).1 hx))
  exact ⟨g.restrictScalars R ∘ₗ Submodule.mkQ _, LinearMap.ext fun x => (LinearMap.congr_fun hg (Submodule.Quotient.mk x)).symm⟩

theorem exact_mod_p (hp : p.Prime) [PComplete p A] {P P₀ : Type} [AddCommGroup P] [AddCommGroup P₀] [Module.Free ℤ P]
    [Module.Free ℤ P₀] (D : P →+ P₀) (h : ∀ x y, D x = (p : ℤ) • y → ∃ z, D (x - (p : ℤ) • z) = 0)
    (f : P →+ A) (hf : ∀ x, D x = 0 → f x = 0) : ∃ g : P₀ →+ A, ∀ x, f x = g (D x) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsAdicComplete (Ideal.span {(p : ℤ)}) A := by
    rw [← IsAdicComplete.map_algebraMap_iff (S := A), Ideal.map_span]; simpa using PComplete.out
  obtain ⟨g, hg⟩ := exact_of_residual (Ideal.span {(p : ℤ)}) D.toIntLinearMap (fun x hx => by
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨y, -, hy⟩ := hx
    obtain ⟨z, hz⟩ := h x y hy.symm
    exact Submodule.mem_sup.2 ⟨_, hz, (p : ℤ) • z, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial,
      sub_add_cancel _ _⟩) f.toIntLinearMap hf
  exact ⟨g.toAddMonoidHom, LinearMap.congr_fun hg⟩

variable [IsFiniteZpModule p G]

variable (A) in
def int (φ : LocallyConstant G ℤ) : Iwasawa A G →ₗ[A] A where
  toFun x := integral x φ
  map_add' x y := by obtain ⟨U, h⟩ := Integral.exists_inv φ; simp only [integral_eq h, map_add]
  map_smul' a x := integral_map (AddMonoidHom.mulLeft a) (by simp) φ

theorem int_apply (φ : LocallyConstant G ℤ) (x : Iwasawa A G) : int A φ x = integral x φ := rfl

theorem int_of_mul (φ : LocallyConstant G ℤ) (g : G) (x : Iwasawa A G) :
    int A φ (of A g * x) = int A (Integral.shift φ g) x := by
  obtain ⟨U, h⟩ := Integral.exists_inv φ
  rw [int_apply, int_apply, integral_mul h, proj_of, Integral.lev_single', mul_one]
  exact congrArg _ (LocallyConstant.ext fun k => h (_ * k) (g * k) (by simp))

variable (A G) in
def piEquiv : Iwasawa A G ≃ₗ[A] (Module.Free.ChooseBasisIndex ℤ (LocallyConstant G ℤ) → A) :=
  .ofBijective (LinearMap.pi fun i => int A (Module.Free.chooseBasis ℤ (LocallyConstant G ℤ) i))
    ((((Module.Free.chooseBasis ℤ (LocallyConstant G ℤ)).constr (M' := A) ℤ).symm.bijective.comp
      (addMonoidHomLequivInt ℤ).bijective).comp integral_bijective)

theorem piEquiv_mapCoeff (f : A →+* B) (x : Iwasawa A G) (i) : piEquiv B G (mapCoeff G f x) i = f (piEquiv A G x i) :=
  integral_map f.toAddMonoidHom (by simp) _

theorem mem_augIdeal (t : Finset G) [PComplete p A] {x : Iwasawa A G}
    (h : ∀ φ, (∀ g ∈ t, Integral.shift φ g = φ) → integral x φ = 0) : x ∈ augIdeal A (t : Set G) := by
  classical
  let D : LocallyConstant G ℤ →+ (t → LocallyConstant G ℤ) :=
    AddMonoidHom.mk' (fun φ g => Integral.shift φ g - φ) fun φ ψ => by
      ext g k; exact add_sub_add_comm (φ (g * k)) (ψ (g * k)) (φ k) (ψ k)
  obtain ⟨μ, hμ⟩ := exact_mod_p (IsFiniteZpModule.prime G) D (fun φ y e => ⟨φ.map (· / (p : ℤ)), by
    ext g k
    have e : φ (g * k) - φ k = p * y g k := congrArg (fun f => f g k) e
    change φ (g * k) - p * (φ (g * k) / p) - (φ k - p * (φ k / p)) = 0
    rw [← Int.emod_def, ← Int.emod_def, sub_eq_zero, sub_eq_iff_eq_add'.1 e]; simp⟩) (integral x)
    fun φ e => h φ fun g hg => sub_eq_zero.1 (congrFun e ⟨g, hg⟩)
  choose y hy using fun g : t => integral_bijective.2 (μ.comp (AddMonoidHom.single (fun _ : t => LocallyConstant G ℤ) g))
  have : x = ∑ g : t, (of A g.1 - 1) * y g := integral_bijective.1 <| AddMonoidHom.ext fun φ => by
    rw [hμ, ← int_apply, map_sum, ← Finset.univ_sum_single (D φ), map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [sub_mul, one_mul, map_sub, int_of_mul, int_apply, int_apply, ← map_sub, hy]; rfl
  rw [this]
  exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨g, g.2, rfl⟩)

end Kernel

open Kernel

theorem of_sub_one_mem_augIdeal {s : Set G} {g : G} (h : g ∈ s) : of A g - 1 ∈ augIdeal A s := Ideal.subset_span ⟨g, h, rfl⟩

theorem augIdeal_le {s : Set G} {I : Ideal (Iwasawa A G)} : augIdeal A s ≤ I ↔ ∀ g ∈ s, of A g - 1 ∈ I :=
  Ideal.span_le.trans Set.image_subset_iff

theorem mem_augIdeal_iff [IsFiniteZpModule p G] [PComplete p A] {s : Set G} {x : Iwasawa A G} :
    x ∈ augIdeal A s ↔ ∀ U : OpenSubgroup G, s ⊆ U → proj U x = 0 := by
  refine ⟨fun h U hU => (augIdeal_le (I := RingHom.ker (proj U))).2 (fun g hg => ?_) h, fun h => ?_⟩
  · rw [RingHom.mem_ker, map_sub, proj_of, (QuotientGroup.eq_one_iff g).2 (hU hg), map_one, MonoidAlgebra.one_def, sub_self]
  obtain ⟨t, hts, hs⟩ := IsFiniteZpModule.exists_finset s
  refine Ideal.span_mono (Set.image_mono hts) (mem_augIdeal t fun φ hφ => ?_)
  obtain ⟨V, hV⟩ := Integral.exists_inv φ
  let N : Subgroup G :=
    { carrier := {g | ∀ k, φ (g * k) = φ k}
      mul_mem' := fun ha hb k => by rw [mul_assoc, ha, hb]
      one_mem' := by simp
      inv_mem' := fun ha k => by rw [← ha, mul_inv_cancel_left] }
  let U : OpenSubgroup G := ⟨N, Subgroup.isOpen_of_openSubgroup N (U := V) fun g hg k => hV _ _ (by simpa using hg)⟩
  have hU : Integral.Inv U φ := fun a b e => by simpa using (QuotientGroup.eq.1 e a).symm
  rw [integral_eq hU, h U (hs.trans (Subgroup.topologicalClosure_minimal _ (t := N)
    ((Subgroup.closure_le _).2 fun g hg k => DFunLike.congr_fun (hφ g hg) k) U.isClosed)), map_zero]

theorem ker_push [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] (φ : G →ₜ* H) :
    RingHom.ker (push A φ) = augIdeal A {g | φ g = 1} :=
  Ideal.ext fun x => (push_eq_zero_iff φ x).trans mem_augIdeal_iff.symm

theorem ker_proj [IsFiniteZpModule p G] [PComplete p A] (U : OpenSubgroup G) :
    RingHom.ker (proj (A := A) U) = augIdeal A (U : Set G) := Ideal.ext fun x => by
  rw [mem_augIdeal_iff, RingHom.mem_ker]
  exact ⟨fun h V hV => by rw [← transition_proj (show U ≤ V from hV), h, map_zero], fun h => h U le_rfl⟩

theorem ker_aug [IsFiniteZpModule p G] [PComplete p A] : RingHom.ker (aug A G) = augIdeal A (Set.univ : Set G) := by
  refine le_antisymm (fun x (hx : aug A G x = 0) => mem_augIdeal_iff.2 fun U hU => ?_) (augIdeal_le.2 (by simp))
  have : proj U x = MonoidAlgebra.single 1 (aug A G x) := by
    rw [aug_eq U]
    induction proj U x using Level.induction with
    | single g a => rw [evalLevel_single, (QuotientGroup.eq_one_iff g).2 (hU trivial)]; simp
    | add x y hx hy => rw [map_add, MonoidAlgebra.single_add, ← hx, ← hy]
  simp [this, hx]

theorem augIdeal_topologicalClosure [IsFiniteZpModule p G] [PComplete p A] (s : Set G) :
    augIdeal A ((Subgroup.closure s).topologicalClosure : Set G) = augIdeal A s := Ideal.ext fun x => by
  rw [mem_augIdeal_iff, mem_augIdeal_iff]
  exact forall_congr' fun U => imp_congr_left
    ⟨fun h g hg => h (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hg)),
      fun h => Subgroup.topologicalClosure_minimal _ (t := U.toSubgroup) ((Subgroup.closure_le _).2 h) U.isClosed⟩

theorem augIdeal_fg [IsFiniteZpModule p G] [PComplete p A] (s : Set G) : (augIdeal A s).FG := by
  obtain ⟨t, hts, hs⟩ := IsFiniteZpModule.exists_finset s
  have : augIdeal A s = augIdeal A (t : Set G) := le_antisymm
    ((Ideal.span_mono (Set.image_mono hs)).trans (augIdeal_topologicalClosure _).le) (Ideal.span_mono (Set.image_mono hts))
  rw [this]
  exact Submodule.fg_span (t.finite_toSet.image _)

theorem push_surjective [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] {φ : G →ₜ* H} (h : Function.Surjective φ) :
    Function.Surjective (push A φ) := fun y => by
  obtain ⟨μ, hμ⟩ := exact_mod_p (IsFiniteZpModule.prime G) (LocallyConstant.comapAddMonoidHom (Z := ℤ) φ.toContinuousMap)
    (fun ψ z e => ⟨ψ.map (· / (p : ℤ)), by
      ext k
      have e : ψ (φ k) = p * z k := DFunLike.congr_fun e k
      change ψ (φ k) - p * (ψ (φ k) / p) = 0
      rw [← Int.emod_def, e]; simp⟩) (integral y)
    fun ψ e => by rw [show ψ = 0 from LocallyConstant.ext (h.forall.2 fun k => DFunLike.congr_fun e k), map_zero]
  obtain ⟨x, rfl⟩ := integral_bijective.2 μ
  refine ⟨x, integral_bijective.1 (AddMonoidHom.ext fun ψ => ?_)⟩
  obtain ⟨V, hV⟩ := Integral.exists_inv ψ
  obtain ⟨U, hU⟩ := exists_level φ V
  have hI : Integral.Inv U (LocallyConstant.comapAddMonoidHom φ.toContinuousMap ψ) := fun a b e =>
    hV (φ a) (φ b) (QuotientGroup.eq.2 (by simpa using hU _ (QuotientGroup.eq.1 e)))
  rw [hμ, integral_eq hV, integral_eq hI, proj_push φ U V hU]
  induction proj U x using Level.induction with
  | single g a => rw [levelMap_single, Integral.lev_single hV, Integral.lev_single hI]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem mapCoeff_surjective [IsFiniteZpModule p G] {f : A →+* B} (hf : Function.Surjective f) :
    Function.Surjective (mapCoeff G f) := fun y => by
  choose s hs using hf
  exact ⟨(piEquiv A G).symm fun i => s (piEquiv B G y i), (piEquiv B G).injective (funext fun i => by
    simp [piEquiv_mapCoeff, hs])⟩

theorem ker_mapCoeff [IsFiniteZpModule p G] (f : A →+* B) (hf : (RingHom.ker f).FG) :
    RingHom.ker (mapCoeff G f) = (RingHom.ker f).map (algebraMap A _) := by
  refine le_antisymm (fun x (hx : mapCoeff G f x = 0) => ?_) (Ideal.map_le_iff_le_comap.2 fun a (ha : f a = 0) => by simp [ha])
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hf
  have : ∀ i, ∃ c : Fin n → A, ∑ j, c j • a j = piEquiv A G x i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (by rw [ha, RingHom.mem_ker, ← piEquiv_mapCoeff, hx]; simp)
  choose c hc using this
  have : x = ∑ j, a j • (piEquiv A G).symm fun i => c i j := (piEquiv A G).injective (funext fun i => by
    simp [← hc, mul_comm])
  rw [this]
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (ha ▸ Submodule.subset_span ⟨j, rfl⟩))

instance instFlat [IsFiniteZpModule p G] [PComplete p A] [IsNoetherianRing A] : Module.Flat A (Iwasawa A G) := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} h => ?_
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (LinearMap.ker (Fintype.linearCombination A f)))
  have : ∀ i, ∃ c : Fin n → A, ∑ j, c j • a j = fun k => piEquiv A G (x k) i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun A).1 (by
      simpa [ha, Fintype.linearCombination_apply, mul_comm] using congrArg (piEquiv A G · i) h)
  choose c hc using this
  refine ⟨n, fun k j => a j k, fun j => (piEquiv A G).symm fun i => c i j,
    fun k => (piEquiv A G).injective (funext fun i => ?_), fun j => ?_⟩
  · simpa [mul_comm] using (congrFun (hc i) k).symm
  · simpa [Fintype.linearCombination_apply, mul_comm] using ha.le (Submodule.subset_span ⟨j, rfl⟩)

end Iwasawa
end ArtinSoluble
