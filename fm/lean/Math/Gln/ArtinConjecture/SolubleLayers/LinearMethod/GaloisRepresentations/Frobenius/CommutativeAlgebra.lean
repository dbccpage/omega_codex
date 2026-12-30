import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.ArithmeticReduction
noncomputable section
namespace ArtinSoluble.L.Rep.Frob
open IsLocalRing Iwasawa Polynomial R.Divides
variable {p : ℕ} {A G H : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [T1Space H] [IsMulTorsionFree H]

open TensorProduct in
theorem descend {O P : Type} [CommRing O] [CommRing P] [Algebra A O] [Module.Flat A O] (x : Ideal O) [x.IsPrime] (f : A →+* P)
    (μ : P →+ A) (hμ : ∀ a z, μ (f a * z) = a * μ z) (I : Ideal (Iwasawa A G)) (z : Iwasawa P G)
    (h : ∀ (C : Type) [CommRing C] [Algebra A C] (i : O →ₐ[A] C) (j : Iwasawa P G →+* C), (∀ t ∉ x, IsUnit (i t)) →
      (∀ a, j (algebraMap P _ (f a)) = algebraMap A C a) → (∀ a ∈ I, j (mapCoeff G f a) = 0) → j z = 0) :
    ∃ t, algebraMap A O t ∉ x ∧ algebraMap A _ t * mapAdd G μ z ∈ I := by
  let _ := f.toAlgebra
  obtain ⟨T, _, _, j, hj⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra A T) (j : Iwasawa P G →ₐ[A] T),
    ∀ z, j z = 0 ↔ z ∈ I.map (mapCoeff G f) := ⟨_, _, _, Ideal.Quotient.mkₐ A _, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
  have h0 := h (Localization.AtPrime x ⊗[A] T) (Algebra.TensorProduct.includeLeft.comp (IsScalarTower.toAlgHom A O _))
    (Algebra.TensorProduct.includeRight.comp j).toRingHom
    (fun t ht => (IsLocalization.map_units (M := x.primeCompl) _ ⟨t, ht⟩).map Algebra.TensorProduct.includeLeftRingHom)
    (Algebra.TensorProduct.includeRight.comp j).commutes (fun a ha => by simp [(hj _).2 (Ideal.mem_map_of_mem _ ha)])
  obtain ⟨t, ht, hx⟩ : ∃ t : A, t • j z = 0 ∧ algebraMap A O t ∉ x := by
    by_contra! hn
    let l := LinearMap.toSpanSingleton A T (j z)
    obtain ⟨c, hc⟩ := (Module.Flat.lTensor_exact (Localization.AtPrime x) l.exact_subtype_ker_map (1 ⊗ₜ 1)).1 (by simpa [l] using h0)
    have key (c) : TensorProduct.rid A _ (l.ker.subtype.lTensor _ c) ∈ maximalIdeal (Localization.AtPrime x) := by
      induction c with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | tmul a t =>
        rw [LinearMap.lTensor_tmul, rid_tmul, Algebra.smul_def, IsScalarTower.algebraMap_apply A O]
        exact Ideal.mul_mem_right _ _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ x _).2 (hn t t.2))
    simpa [hc] using key c
  refine ⟨t, hx, ?_⟩
  rw [← map_smul, hj, Algebra.smul_def] at ht
  rw [← mapAdd_mapCoeff_mul f μ hμ, mapCoeff_algebraMap]
  let _ := (mapCoeff G f).toAlgebra
  exact linear_mem_of_mem_map ⟨(mapAdd G μ).toAddHom, mapAdd_mapCoeff_mul f μ hμ⟩ ht

theorem exists_levelHom {O C : Type} [CommRing O] [CommRing C] [Algebra A O] [Algebra A C] (i : O →ₐ[A] C) {U : OpenSubgroup G}
    (χ : G →* C) (h : ∀ g ∈ U, χ g = 1) :
    ∃ f : Level O U →ₐ[A] C, (∀ a, f (algebraMap _ _ a) = i a) ∧ ∀ g, f (proj U (of _ g)) = χ g := by
  have e := evalLevel_single i.toRingHom χ.toHomUnits U fun g hg => Units.ext (h g hg)
  exact ⟨⟨_, fun a => (e 1 _).trans (by simp)⟩, fun a => (e 1 _).trans (by simp), fun g => (e g 1).trans (by simp)⟩

theorem mapCoeff_aeval {B : Type} [CommRing B] (f : A →+* B) (g : G) (P : A[X]) :
    mapCoeff G f (aeval (of A g) P) = aeval (of B g) (P.map f) := by
  induction P using Polynomial.induction_on' <;> simp_all

theorem dvd_of_forall_points [Fact p.Prime] {B Γ : Type} [CommRing B] [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [IsMulTorsionFree Γ]
    [IsNoetherianRing A] [IsLocalRing A] [PComplete p A] [IsDomain A] [IsAdicComplete (maximalIdeal A) A]
    [IsNoetherianRing B] [IsLocalRing B] [CharP B p] [IsDomain B] [IsAdicComplete (maximalIdeal B) B]
    {r : A →+* B} (hr : Function.Surjective r) {u : A} (hu : RingHom.ker r = Ideal.span {u}) (hu0 : u ≠ 0) {π : G →ₜ* Γ}
    (hπ : Function.Surjective π) {θ : Iwasawa A G} (hθ : Iwasawa.IsPrimitive θ) {z : Iwasawa (Iwasawa A Γ) G}
    (h : ∀ y : Ideal (Iwasawa B Γ), y.IsPrime → y.height ≤ 1 → push B π (mapCoeff G r θ) ∈ y →
      ∀ (m : ℕ) (U : OpenSubgroup G) (I : Ideal (Iwasawa (Iwasawa A Γ) G)), shear A π θ ∈ I →
      algebraMap (Iwasawa A Γ) _ (algebraMap A _ u ^ m) ∈ I → (∀ g ∈ U, of _ g - 1 ∈ I) →
      ∃ t, mapCoeff Γ r t ∉ y ∧ algebraMap _ _ t * z ∈ I) : shear A π θ ∣ z := by
  rw [← mapCoeff_id (shear A π θ)]
  refine dvd_of_approx (C := Iwasawa A Γ) hr hu hu0 hπ (fun c h => h .id) bot_ne_top hθ fun y x hy hx h1 _ hxy => ?_
  simp only [Approx, Algebra.algebraMap_self, mapCoeff_id]
  by_cases e : mapCoeff G r θ ∈ x
  · refine ⟨1, by rw [map_one]; exact x.one_notMem, fun m U _ => ⟨proj U z, by simp, ?_⟩⟩
    obtain ⟨t, ht, k⟩ := h y hy h1 (hxy e) m U (.comap (proj U) (.span {proj U (shear A π θ), algebraMap (Iwasawa A Γ) _ (algebraMap A _ u ^ m)}))
      (Ideal.subset_span (.inl rfl)) (Ideal.subset_span (.inr (AlgHom.commutes _ _)))
      fun g hg => Ideal.ker_le_comap _ ((ker_proj (p := p) U).ge (of_sub_one_mem_augIdeal hg))
    rw [Ideal.mem_comap, map_mul, AlgHom.commutes] at k
    exact ⟨t, ht, by rwa [map_one, map_one, one_mul]⟩
  · exact ⟨θ, e, fun m U _ => ⟨proj U z, by simp, 1, Ideal.one_notMem _,
      Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (.inl rfl)))⟩⟩

def modOut (φ : G) : G →ₜ* G ⧸ (Subgroup.closure {φ}).topologicalClosure := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩

local instance instIsClosedCoeSubgroupTopologicalClosure (N : Subgroup G) : IsClosed (N.topologicalClosure : Set G) := N.isClosed_topologicalClosure

variable [IsLocalRing A] {φ g : G} {z : Iwasawa A G} {P Q : A[X]}

variable (A) in
def wall (φ : G) : Ideal (Iwasawa A G) := (nilradical _).comap ((mapCoeff _ (residue A)).comp (push A (modOut φ)).toRingHom)

theorem notMem_wall : z ∉ wall A φ ↔ Iwasawa.IsPrimitive (push A (modOut φ) z) := .rfl

variable [PComplete p A]

include p in
theorem isPrimitive_euler (hg : ¬ IsOfFinOrder g) (h : P.coeff 0 = 1) : Iwasawa.IsPrimitive (aeval (of A g) P) :=
  isPrimitive_aeval (p := p) hg fun e => by simpa [h] using congrArg (coeff · 0) e

instance : (wall A φ).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 (notMem_wall.2 (.of_isUnit (p := p) (by simp))), fun {x y} => ?_⟩
  contrapose!
  simp only [notMem_wall, map_mul]
  exact (isPrimitive_mul (p := p)).2

theorem aeval_notMem_wall (l : G →ₜ* H) (hφ : l φ = 1) (hg : l g ≠ 1) (h : P.coeff 0 = 1) : aeval (of A g) P ∉ wall A φ := by
  rw [notMem_wall, ← aeval_algHom_apply, push_of]
  refine isPrimitive_euler (fun h => not_isOfFinOrder_of_isMulTorsionFree hg ?_) h
  exact (QuotientGroup.lift _ l.toMonoidHom (Subgroup.topologicalClosure_minimal _ (by simpa using hφ)
    (isClosed_singleton.preimage l.continuous))).isOfFinOrder h

theorem notMem_wall_of_dvd {k : Type} [Field k] [CharP k p] (f : k →+* ResidueField A) {ξ : Iwasawa k G}
    (hξ : ξ ∉ (Ideal.span {of k φ - 1}).radical) (h : mapCoeff G (residue A) z ∣ mapCoeff G f ξ) : z ∉ wall A φ := by
  refine notMem_wall.2 fun ⟨n, hn⟩ => hξ ⟨n, ?_⟩
  have := pow_dvd_pow_of_dvd (_root_.map_dvd (push _ (modOut φ)) h) n
  rw [push_mapCoeff, hn, zero_dvd_iff, push_mapCoeff, ← map_pow, map_eq_zero_iff _ (mapCoeff_injective f.injective), ← map_pow,
    ← RingHom.mem_ker, ker_push (p := p), show {g | modOut φ g = 1} = (Subgroup.closure {φ}).topologicalClosure from
      Set.ext QuotientGroup.eq_one_iff, augIdeal_topologicalClosure] at this
  simpa [augIdeal] using this

theorem dvd_of_notMem_wall [IsAdicComplete (maximalIdeal A) A] (hz : z ∉ wall A φ) (h : aeval (of A φ) P ∣ aeval (of A φ) Q * z) :
    aeval (of A φ) P ∣ aeval (of A φ) Q := by
  let F := ((push (Iwasawa A G) (modOut φ)).restrictScalars A).comp (shear A (.id G))
  have h1 : modOut φ φ = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure rfl))
  have hF (P : A[X]) : F (aeval (of A φ) P) = algebraMap _ _ (aeval (of A φ) P) := by
    rw [← aeval_algHom_apply, ← aeval_algebraMap_apply]; simp [F, h1]
  obtain ⟨U, g, hu⟩ : ∃ U g, IsUnit ((proj U (F z)).coeff g) := by
    by_contra! hn
    refine notMem_wall.1 hz ⟨1, ext_coeff fun U g => ?_⟩
    rw [pow_one, ← mapCoeff_aug_shear (.id G) z, push_mapCoeff, coeff_proj_mapCoeff, coeff_proj_mapCoeff]
    exact (residue_eq_zero_iff _).2 (mt (Iwasawa.isUnit_iff _).2 (hn U g))
  obtain ⟨c, hc⟩ := _root_.map_dvd F h
  rw [map_mul, hF, hF] at hc
  rw [← hu.dvd_mul_right, ← coeff_proj_algebraMap_mul, hc, coeff_proj_algebraMap_mul]
  exact dvd_mul_right _ _

theorem le_line [Fact p.Prime] [CharP A p] [IsNoetherianRing A] [IsDomain A] [IsMulTorsionFree G] (l : G →ₜ* H) (hφ : l φ = 1)
    {y : Ideal (Iwasawa A G)} [hy : y.IsPrime] (h1 : y.height ≤ 1) (h0 : aeval (of A φ) P ≠ 0) (h : aeval (of A φ) P ∈ y) :
    y ≤ (maximalIdeal A).map (algebraMap _ _) ⊔ augIdeal A {d | l d = 1} := by
  let N := l.toMonoidHom.ker
  have hN : IsClosed (N : Set G) := isClosed_singleton.preimage l.continuous
  have := IsFiniteZpModule.subgroup N hN
  have : IsMulTorsionFree (G ⧸ N) := (QuotientGroup.kerLift_injective l.toMonoidHom).isMulTorsionFree
  obtain ⟨n, ⟨b⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (G ⧸ N)
  let q := (b : G ⧸ N →ₜ* Multiplicative (Fin n → ℤ_[p])).comp ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  choose g hg using show Function.Surjective q from b.surjective.comp QuotientGroup.mk_surjective
  obtain ⟨s, hs⟩ := IsFiniteZpModule.exists_lift (p := p) fun i => g (.ofAdd (Pi.single i 1))
  have hqs : q.comp s = .id _ := IsFiniteZpModule.pi_ext fun i => (congrArg q (hs i)).trans (hg _)
  obtain ⟨e, he⟩ := IsFiniteZpModule.exists_split q s (DFunLike.congr_fun hqs) N fun g =>
    ((map_eq_one_iff b b.injective).trans (QuotientGroup.eq_one_iff g)).symm
  let Φ := (prodEquiv A N _).symm.trans (pushEquiv A e.symm)
  obtain ⟨j, hj, hp⟩ : ∃ j : Iwasawa A N →ₐ[A] Iwasawa A G, (∀ g, j (of A g) = of A g.1) ∧ ∀ y : Ideal _, y.IsPrime → (y.map j).IsPrime := by
    refine ⟨Φ.toAlgHom.comp (IsScalarTower.toAlgHom A _ _), fun g => ?_, fun y hy => ?_⟩
    · change pushEquiv A e.symm ((prodEquiv A N _).symm (algebraMap _ _ (of A g))) = _
      rw [← prodEquiv_push_inl, AlgEquiv.symm_apply_apply]; simp [he]
    · have : PComplete p (Iwasawa A N ⧸ y) := .of_isNilpotent (by
        rw [← map_natCast (Ideal.Quotient.mk y), CharP.cast_eq_zero, map_zero]; exact .zero)
      have := RingHom.ker_isPrime (mapCoeff (Multiplicative (Fin n → ℤ_[p])) (Ideal.Quotient.mk y))
      rw [ker_mapCoeff _ (IsNoetherian.noetherian _), Ideal.mk_ker] at this
      have : (Ideal.map Φ.toRingEquiv.toRingHom (y.map (algebraMap _ _))).IsPrime := Ideal.map_isPrime_of_equiv Φ
      rwa [Ideal.map_map] at this
  have := hp (y.comap j) inferInstance
  have hm : aeval (of A φ) P ∈ (y.comap j).map j := by
    rw [← hj ⟨φ, hφ⟩, aeval_algHom_apply] at h ⊢; exact Ideal.mem_map_of_mem _ h
  have e : (y.comap j).map j = y := Ideal.map_comap_le.eq_of_not_lt fun hlt => by
    have a := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have b := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨_, hm, h0⟩))
    exact absurd (((add_le_add (le_add_self.trans b) le_rfl).trans a).trans h1) (by decide)
  rw [← e, Ideal.map_le_iff_le_comap]
  refine (le_maximalIdeal (Ideal.comap_ne_top _ hy.ne_top)).trans ?_
  rw [maximalIdeal_eq]
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_sup_left ?_) (augIdeal_le.2 fun g _ => Ideal.mem_sup_right ?_)
  · rw [j.commutes]; exact Ideal.mem_map_of_mem _ ha
  · rw [map_sub, hj, map_one]; exact of_sub_one_mem_augIdeal g.2

end ArtinSoluble.L.Rep.Frob
