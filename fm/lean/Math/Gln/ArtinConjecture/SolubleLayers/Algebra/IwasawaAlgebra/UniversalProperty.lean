import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Kernel
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness

noncomputable section

namespace ArtinSoluble

open IsLocalRing

variable {p : ℕ} {ι A B C G H : Type} [CommRing A] [CommRing B] [CommRing C] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]


theorem PComplete.of_mem_radical (J : Ideal A) [IsAdicComplete J A] (h : (p : A) ∈ J.radical) : PComplete p A :=
  ⟨Iwasawa.Adic.isAdicComplete_of_le_radical (I := J) ((Ideal.span_singleton_le_iff_mem _).2 h) (Submodule.fg_span_singleton _)⟩
theorem PComplete.of_mem (J : Ideal A) [IsAdicComplete J A] (h : (p : A) ∈ J) : PComplete p A :=
  .of_mem_radical J (Ideal.le_radical h)
theorem PComplete.of_isNilpotent (h : IsNilpotent (p : A)) : PComplete p A := .of_mem_radical ⊥ h
instance (priority := 100) PComplete.of_charP [CharP A p] : PComplete p A := .of_isNilpotent (by simp)
instance (priority := 90) PComplete.of_residueField [IsLocalRing A] [CharP (ResidueField A) p]
    [IsAdicComplete (maximalIdeal A) A] : PComplete p A :=
  .of_mem (maximalIdeal A) ((residue_eq_zero_iff _).1 (by simp))
instance PComplete.padicInt [Fact p.Prime] : PComplete p ℤ_[p] := .of_mem (maximalIdeal _) PadicInt.p_nonunit
variable (p A) in
theorem PComplete.mem_maximalIdeal [IsLocalRing A] [PComplete p A] : (p : A) ∈ maximalIdeal A :=
  have := PComplete.out (p := p) (A := A)
  (jacobson_eq_maximalIdeal ⊥ bot_ne_top).le (IsAdicComplete.le_jacobson_bot (.span {(p : A)}) (Ideal.mem_span_singleton_self _))

namespace Iwasawa

theorem of_sub_one_mem_adicIdeal (J : Ideal A) (g : G) : of A g - 1 ∈ adicIdeal G J :=
  Ideal.mem_sup_right (of_sub_one_mem_augIdeal trivial)

variable (G) in
theorem natCast_mem_adicIdeal {J : Ideal A} (hp : (p : A) ∈ J) : (p : Iwasawa A G) ∈ adicIdeal G J :=
  Ideal.mem_sup_left (by simpa using Ideal.mem_map_of_mem (algebraMap A (Iwasawa A G)) hp)

theorem mem_adicIdeal [IsFiniteZpModule p G] [PComplete p A] (J : Ideal A) (x : Iwasawa A G) :
    x ∈ adicIdeal G J ↔ aug A G x ∈ J := by
  refine ⟨fun h => (show adicIdeal G J ≤ J.comap (aug A G) from sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => by simpa)
    (augIdeal_le.2 (by simp))) h, fun h => ?_⟩
  exact Submodule.mem_sup.2 ⟨_, Ideal.mem_map_of_mem _ h, x - algebraMap A _ (aug A G x), by simp [← ker_aug], add_sub_cancel _ _⟩

variable (G) in
theorem adicCont_univChar [IsFiniteZpModule p G] (J : Ideal A) (hp : (p : A) ∈ J) :
    AdicCont (adicIdeal G J) (univChar A G) :=
  .of_sub_one_mem (natCast_mem_adicIdeal G hp) (of_sub_one_mem_adicIdeal J)

theorem coeff_mem_of_mem_map {U : OpenSubgroup G} {J : Ideal A} {y : Level A U} (h : y ∈ J.map (algebraMap A _)) (g) :
    y.coeff g ∈ J := by
  have : y ∈ J • (⊤ : Submodule A (Level A U)) := by rwa [Ideal.smul_top_eq_map]
  refine Submodule.smul_induction_on this (fun a ha z _ => ?_) fun a b ha hb => ?_
  · simpa using J.mul_mem_right _ ha
  · simpa using J.add_mem ha hb

theorem mem_sup_of_coeff_mem [IsFiniteZpModule p G] [PComplete p A] {U : OpenSubgroup G} {J : Ideal A} {x : Iwasawa A G}
    (h : ∀ g, (proj U x).coeff g ∈ J) : x ∈ J.map (algebraMap A _) ⊔ augIdeal A (U : Set G) := by
  classical
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  refine Submodule.mem_sup.2 ⟨∑ g, algebraMap A _ ((proj U x).coeff g) * of A g.out,
    Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (h g)), _, ?_, add_sub_cancel _ _⟩
  rw [← ker_proj, RingHom.mem_ker, map_sub, sub_eq_zero]
  ext g; simp

theorem exists_pow_le [IsFiniteZpModule p G] {J : Ideal A} (hp : (p : A) ∈ J) (U : OpenSubgroup G) :
    ∃ k : ℕ, (adicIdeal G J ^ k).map (proj (A := A) U).toRingHom ≤ J.map (algebraMap A _) := by
  let I : Ideal (Level A U) := .span (Set.range fun g => MonoidAlgebra.of A _ g - 1)
  obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := I) (J := J.map (algebraMap A _))
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun g => by
      obtain ⟨n, hn⟩ := IsFiniteZpModule.isPGroup U g
      refine sub_one_mem_radical_of_pow (n := n) (IsFiniteZpModule.prime G) ?_ ?_
      · rw [← map_natCast (algebraMap A (Level A U))]; exact Ideal.mem_map_of_mem _ hp
      · rw [← map_pow, hn, map_one, sub_self]; exact zero_mem _)) (Submodule.fg_span (Set.finite_range _))
  have : (adicIdeal G J).map (proj (A := A) U).toRingHom ≤ J.map (algebraMap A _) ⊔ I :=
    Ideal.map_le_iff_le_comap.2 (sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
      (augIdeal_le.2 fun g _ => Ideal.mem_sup_right (Ideal.subset_span ⟨g, by simp⟩)))
  refine ⟨1 + k, ?_⟩
  rw [Ideal.map_pow]
  exact (Ideal.pow_right_mono this _).trans (Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le (pow_one _).le hk))

open Kernel in
variable (G) in
theorem isAdicComplete [IsFiniteZpModule p G] (J : Ideal A) [IsAdicComplete J A] (hp : (p : A) ∈ J) :
    IsAdicComplete (adicIdeal G J) (Iwasawa A G) := by
  have := PComplete.of_mem J hp
  have h1 : ∀ φ : LocallyConstant G ℤ, ∃ k : ℕ, ∀ n : ℕ, ∀ x ∈ adicIdeal G J ^ (k * n), int A φ x ∈ J ^ n := fun φ => by
    obtain ⟨U, hU⟩ := Integral.exists_inv φ
    obtain ⟨k, hk⟩ := exists_pow_le hp U
    refine ⟨k, fun n x hx => ?_⟩
    rw [int_apply, integral_eq hU, Integral.lev_apply]
    refine Ideal.sum_mem _ fun g _ => Ideal.mul_mem_left _ _ (coeff_mem_of_mem_map ?_ g)
    rw [Ideal.map_pow]
    exact pow_le_comap hk n (by rwa [← pow_mul])
  refine Adic.isAdicComplete_of (fun x hx => integral_bijective.1 (AddMonoidHom.ext fun φ => ?_)) fun f hf => ?_
  · obtain ⟨k, hk⟩ := h1 φ
    rw [integral_zero]
    exact Adic.eq_zero J fun n => hk n x (hx _)
  have h2 : ∀ φ, ∃ a, ∀ n : ℕ, ∀ᶠ m in Filter.atTop, integral (f m) φ - a ∈ J ^ n := fun φ => by
    obtain ⟨k, hk⟩ := h1 φ
    obtain ⟨a, ha⟩ := Adic.exists_lim J (fun n => int A φ (f (k * n))) fun m n h => by
      rw [← map_sub]; exact hk _ _ (hf _ _ (Nat.mul_le_mul_left k h))
    refine ⟨a, fun n => Filter.eventually_atTop.2 ⟨k * n, fun m hm => ?_⟩⟩
    have := sub_mem (ha n) (hk n _ (hf _ _ hm))
    rwa [map_sub, sub_sub_sub_cancel_left] at this
  choose μ hμ using h2
  obtain ⟨L, hL⟩ := integral_bijective.2 (AddMonoidHom.mk' μ fun φ ψ => sub_eq_zero.1 (Adic.eq_zero J fun n => by
    obtain ⟨m, a, b, c⟩ := ((hμ φ n).and ((hμ ψ n).and (hμ (φ + ψ) n))).exists
    convert sub_mem (add_mem a b) c using 1
    rw [map_add]; ring))
  refine ⟨L, fun n => ?_⟩
  obtain ⟨U, hU⟩ := adicCont_univChar G J hp n
  obtain ⟨m, hm, hnm⟩ := ((Filter.eventually_all.2 fun g => hμ (Integral.ind U g) n).and (Filter.eventually_ge_atTop n)).exists
  rw [← sub_add_sub_cancel _ (f m)]
  have hle : (J ^ n).map (algebraMap A _) ⊔ augIdeal A (U : Set G) ≤ adicIdeal G J ^ n :=
    sup_le ((Ideal.map_pow ..).le.trans (Ideal.pow_right_mono le_sup_left n)) (augIdeal_le.2 hU)
  refine add_mem (hf _ _ hnm) (hle (mem_sup_of_coeff_mem fun g => ?_))
  rw [← integral_ind, ← int_apply, map_sub, int_apply, int_apply, hL]
  exact hm g

variable (p A G) in
abbrev pIdeal : Ideal (Iwasawa A G) := adicIdeal G (.span {(p : A)})

instance isAdicComplete_pIdeal [IsFiniteZpModule p G] [PComplete p A] : IsAdicComplete (pIdeal p A G) (Iwasawa A G) :=
  have := PComplete.out (p := p) (A := A)
  isAdicComplete G _ (Ideal.mem_span_singleton_self _)

theorem natCast_mem_pIdeal : (p : Iwasawa A G) ∈ pIdeal p A G := natCast_mem_adicIdeal G (Ideal.mem_span_singleton_self _)

instance instPComplete [IsFiniteZpModule p G] [PComplete p A] : PComplete p (Iwasawa A G) := .of_mem (pIdeal p A G) natCast_mem_pIdeal

theorem isUnit_iff [IsFiniteZpModule p G] [PComplete p A] (x : Iwasawa A G) : IsUnit x ↔ IsUnit (aug A G x) := by
  refine ⟨fun h => h.map _, fun ⟨u, hu⟩ => isUnit_of_mul_isUnit_left (y := algebraMap A _ (u⁻¹).1) ?_⟩
  exact Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot (pIdeal p A G)
    ((mem_adicIdeal _ _).2 (by simp [← hu])))

instance instIsLocalRing [IsFiniteZpModule p G] [PComplete p A] [IsLocalRing A] : IsLocalRing (Iwasawa A G) :=
  .of_isUnit_or_isUnit_one_sub_self fun x => by
    rw [isUnit_iff, isUnit_iff, map_sub, map_one]; exact isUnit_or_isUnit_one_sub_self _

theorem maximalIdeal_eq [IsFiniteZpModule p G] [PComplete p A] [IsLocalRing A] :
    maximalIdeal (Iwasawa A G) = adicIdeal G (maximalIdeal A) :=
  Ideal.ext fun x => (isUnit_iff x).not.trans (mem_adicIdeal (maximalIdeal A) x).symm

instance instIsAdicComplete [IsFiniteZpModule p G] [PComplete p A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] :
    IsAdicComplete (maximalIdeal (Iwasawa A G)) (Iwasawa A G) := by
  rw [maximalIdeal_eq]; exact isAdicComplete G _ (PComplete.mem_maximalIdeal p A)

instance instCharPResidueField [IsFiniteZpModule p G] [PComplete p A] [IsLocalRing A] :
    CharP (ResidueField (Iwasawa A G)) p :=
  (CharP.charP_iff_prime_eq_zero (IsFiniteZpModule.prime G)).2
    ((map_natCast _ p).symm.trans ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p (Iwasawa A G))))

instance isLocalHom_aug [IsFiniteZpModule p G] [PComplete p A] : IsLocalHom (aug A G) := ⟨fun x => (isUnit_iff x).2⟩
instance isLocalHom_push [IsFiniteZpModule p G] [PComplete p A] (φ : G →ₜ* H) : IsLocalHom (push A φ) :=
  ⟨fun x h => (isUnit_iff x).2 (aug_push φ x ▸ h.map (aug A H))⟩
instance isLocalHom_mapCoeff [IsFiniteZpModule p G] [PComplete p A] (f : A →+* B) [IsLocalHom f] :
    IsLocalHom (mapCoeff G f) :=
  ⟨fun x h => (isUnit_iff x).2 (isUnit_of_map_unit f _ (aug_mapCoeff f x ▸ h.map (aug B G)))⟩

theorem ringHom_ext [IsFiniteZpModule p G] [PComplete p A] (J : Ideal B) [IsHausdorff J B] {F F' : Iwasawa A G →+* B}
    (hc : AdicCont J ((Units.map F.toMonoidHom).comp (univChar A G)))
    (hA : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a)) (hG : ∀ g, F (of A g) = F' (of A g)) : F = F' :=
  RingHom.ext fun x => eq_of_forall_mk_eq J fun n => by
    obtain ⟨U, hU⟩ := hc n
    obtain ⟨y, (hy : F y = F' y), e⟩ := exists_proj_eq U (F.eqLocus F') hA hG (proj U x)
    have h : x - y ∈ augIdeal A (U : Set G) := by rw [← ker_proj, RingHom.mem_ker, map_sub, e, sub_self]
    have h1 : F (x - y) ∈ J ^ n := (augIdeal_le (I := (J ^ n).comap F)).2 (by simpa using hU) h
    have h2 : F' (x - y) ∈ J ^ n := (augIdeal_le (I := (J ^ n).comap F')).2 (by simpa [hG] using hU) h
    exact Ideal.Quotient.eq.2 (by simpa [hy] using sub_mem h1 h2)

theorem ringHom_ext' [IsFiniteZpModule p G] [PComplete p A] (J : Ideal B) [IsHausdorff J B] {F F' : Iwasawa A G →+* B}
    (hp : (p : B) ∈ J) (hc : ∀ g, F (of A g) - 1 ∈ J)
    (hA : ∀ a, F (algebraMap A _ a) = F' (algebraMap A _ a)) (hG : ∀ g, F (of A g) = F' (of A g)) : F = F' :=
  ringHom_ext J (.of_sub_one_mem hp hc) hA hG

theorem exists_ringHom [IsFiniteZpModule p G] (f : A →+* B) (J : Ideal B) [IsAdicComplete J B] (hp : (p : B) ∈ J) (χ : G →* B)
    (h : ∀ g, χ g - 1 ∈ J) : ∃ F : Iwasawa A G →+* B, (∀ a, F (algebraMap A _ a) = f a) ∧ ∀ g, F (of A g) = χ g :=
  have hχ : AdicCont J χ.toHomUnits := .of_sub_one_mem hp h
  ⟨eval f J _ hχ, by simp, by simp⟩

theorem eq_id [IsFiniteZpModule p G] [PComplete p A] {F : Iwasawa A G →+* Iwasawa A G}
    (hA : ∀ a, F (algebraMap A _ a) = algebraMap A _ a) (hG : ∀ g, F (of A g) = of A g) : F = RingHom.id _ :=
  ringHom_ext' (pIdeal p A G) natCast_mem_pIdeal (fun g => by rw [hG]; exact of_sub_one_mem_adicIdeal _ g) hA hG

theorem exists_twist [IsFiniteZpModule p G] (J : Ideal A) [IsAdicComplete J A] (hp : (p : A) ∈ J) (χ : G →* Aˣ)
    (hχ : AdicCont J χ) :
    ∃ e : Iwasawa A G ≃ₐ[A] Iwasawa A G, ∀ g, e (of A g) = algebraMap A _ (χ g : A) * of A g := by
  have := PComplete.of_mem J hp
  have := isAdicComplete G J hp
  have key : ∀ χ : G →* Aˣ, AdicCont J χ → ∃ F : Iwasawa A G →+* Iwasawa A G, (∀ a, F (algebraMap A _ a) = algebraMap A _ a) ∧
      ∀ g, F (of A g) = algebraMap A _ (χ g : A) * of A g := fun χ hχ =>
    ⟨eval (algebraMap A _) (adicIdeal G J) _ ((hχ.map (J' := adicIdeal G J) (algebraMap A _) le_sup_left).mul
      (adicCont_univChar G J hp)), eval_algebraMap _ _ _ _, eval_of _ _ _ _⟩
  obtain ⟨F, hA, hG⟩ := key χ hχ
  obtain ⟨F', hA', hG'⟩ := key χ⁻¹ hχ.inv
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom F F' (eq_id (by simp [hA, hA']) fun g => ?_)
    (eq_id (by simp [hA, hA']) fun g => ?_)) hA, hG⟩
  all_goals
    simp only [RingHom.comp_apply, hA, hA', hG, hG', map_mul]
    rw [← mul_assoc, ← map_mul]; simp

def twist [IsFiniteZpModule p G] (J : Ideal A) [IsAdicComplete J A] (hp : (p : A) ∈ J) (χ : G →* Aˣ) (hχ : AdicCont J χ) :
    Iwasawa A G ≃ₐ[A] Iwasawa A G := (exists_twist J hp χ hχ).choose

@[simp] theorem twist_of [IsFiniteZpModule p G] (J : Ideal A) [IsAdicComplete J A] (hp : (p : A) ∈ J) (χ : G →* Aˣ)
    (hχ : AdicCont J χ) (g : G) : twist J hp χ hχ (of A g) = algebraMap A _ (χ g : A) * of A g :=
  (exists_twist J hp χ hχ).choose_spec g

variable (A G H) in
theorem exists_prodEquiv [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] :
    ∃ e : Iwasawa A (G × H) ≃ₐ[A] Iwasawa (Iwasawa A G) H,
      ∀ g, e (of A g) = algebraMap (Iwasawa A G) _ (of A g.1) * of (Iwasawa A G) g.2 := by
  have := isAdicComplete H (pIdeal p A G) natCast_mem_pIdeal
  have hp := natCast_mem_adicIdeal H (natCast_mem_pIdeal (p := p) (A := A) (G := G))
  obtain ⟨F, hA, hG⟩ := exists_ringHom (G := G × H) (algebraMap A _) _ hp
    (((algebraMap (Iwasawa A G) _).toMonoidHom.comp (of A)).coprod (of (Iwasawa A G))) (by simp [mem_adicIdeal])
  obtain ⟨F', hA', hG'⟩ := exists_ringHom (push A (ContinuousMonoidHom.inl G H)).toRingHom (pIdeal p A (G × H))
    natCast_mem_pIdeal ((of A).comp (MonoidHom.inr G H)) fun g => of_sub_one_mem_adicIdeal _ _
  have h : algebraMap (Iwasawa A G) _ = F.comp (push A (ContinuousMonoidHom.inl G H)).toRingHom :=
    ringHom_ext' _ hp (by simp [mem_adicIdeal]) (by simp [hA, ← IsScalarTower.algebraMap_apply]) (by simp [hG])
  refine ⟨AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom F F' (eq_id (fun a => ?_) (by simp [hG, hG']))
    (eq_id (fun a => ?_) fun g => ?_)) hA, hG⟩
  · rw [RingHom.comp_apply, hA', h]; rfl
  · rw [RingHom.comp_apply, hA, algebraMap_apply (A := Iwasawa A G), hA']; simp
  · have : of A g = of A (g.1, 1) * of A (1, g.2) := by rw [← map_mul]; simp
    rw [RingHom.comp_apply, hG, this]; simp [hA', hG']

variable (A G H) in
def prodEquiv [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] : Iwasawa A (G × H) ≃ₐ[A] Iwasawa (Iwasawa A G) H :=
  (exists_prodEquiv A G H).choose

@[simp] theorem prodEquiv_of [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] (g : G × H) :
    prodEquiv A G H (of A g) = algebraMap (Iwasawa A G) _ (of A g.1) * of (Iwasawa A G) g.2 :=
  (exists_prodEquiv A G H).choose_spec g


theorem prodEquiv_push_inl [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] (x : Iwasawa A G) :
    prodEquiv A G H (push A (ContinuousMonoidHom.inl G H) x) = algebraMap (Iwasawa A G) _ x := by
  have := isAdicComplete H (pIdeal p A G) natCast_mem_pIdeal
  have hp := natCast_mem_adicIdeal H (natCast_mem_pIdeal (p := p) (A := A) (G := G))
  have h : algebraMap (Iwasawa A G) _ = ((prodEquiv A G H).toAlgHom.comp (push A (ContinuousMonoidHom.inl G H))).toRingHom :=
    ringHom_ext' _ hp (by simp [mem_adicIdeal]) (by simp [← IsScalarTower.algebraMap_apply]) (by simp)
  rw [h]; rfl

theorem prodEquiv_mapCoeff [IsFiniteZpModule p G] [IsFiniteZpModule p H] [PComplete p A] [PComplete p B] (f : A →+* B)
    (x : Iwasawa A (G × H)) :
    prodEquiv B G H (mapCoeff _ f x) = mapCoeff H (mapCoeff G f) (prodEquiv A G H x) := by
  have := isAdicComplete H (pIdeal p B G) natCast_mem_pIdeal
  have hp := natCast_mem_adicIdeal H (natCast_mem_pIdeal (p := p) (A := B) (G := G))
  have h : (prodEquiv B G H).toAlgHom.toRingHom.comp (mapCoeff _ f) =
      (mapCoeff H (mapCoeff G f)).comp (prodEquiv A G H).toAlgHom.toRingHom :=
    ringHom_ext' _ hp (by simp [mem_adicIdeal])
      (by simp [algebraMap_apply (R := A) (A := Iwasawa A G), algebraMap_apply (R := B) (A := Iwasawa B G)]) (by simp)
  exact DFunLike.congr_fun h x

end Iwasawa
end ArtinSoluble
