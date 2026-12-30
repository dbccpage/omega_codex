import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.AlgebraicPoints
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (IntegerSubring₂)
open scoped ArtinAllFields.EF.MC.ThinLocus
variable {p n : ℕ} [Fact p.Prime] {O A C σ : Type} [CommRing O] [IsScal p O] [CommRing A]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [Algebra O C] {E : PField p}

variable (C E) in
def emb : IntegerSubring₂ E →+* C := (algebraMap (PadicAlgCl p) C).comp (IntegerSubring₂ E).subtype
theorem emb_inj : Injective (emb C E) := (algebraMap (PadicAlgCl p) C).injective.comp Subtype.val_injective

theorem exists_field [Algebra ℤ_[p] A] [fin : Module.Finite ℤ_[p] A] [IsLocalRing A] (ψ : A →ₐ[ℤ_[p]] PadicAlgCl p) (t : Fin n → A) :
    ∃ (E : PField p) (_ : FiniteDimensional ℚ_[p] E) (f : A →+* IntegerSubring₂ E), IsLocalHom f ∧ (∀ a, (f a).1 = ψ a) ∧ ∀ j, ∃ s, s ^ 2 = f (t j) := by
  have le (a) : ‖ψ a‖ ≤ 1 := EveryFieldAutomorphy.DomainFamilyAlgebra.integral_iff.1 ((IsIntegral.of_finite ℤ_[p] a).map ψ)
  choose s hs using fun j => IsAlgClosed.exists_pow_nat_eq (ψ (t j)) two_pos
  obtain ⟨u, hu⟩ := fin.1
  obtain ⟨E, fd, sub⟩ : ∃ E : PField p, FiniteDimensional ℚ_[p] E ∧ ψ '' u ∪ .range s ⊆ E :=
    ⟨_, IntermediateField.finiteDimensional_adjoin (S := ψ '' u ∪ .range s) fun _ _ => Algebra.IsIntegral.isIntegral _, IntermediateField.subset_adjoin _ _⟩
  have mem (a) : ψ a ∈ E := (Submodule.span_le (p := Subalgebra.toSubmodule ((E.toSubalgebra.restrictScalars ℤ_[p]).comap ψ))).2
    (fun a m => sub (.inl ⟨a, m, rfl⟩)) (hu.ge (Submodule.mem_top (x := a)))
  let f := ψ.toRingHom.codRestrict (IntegerSubring₂ E) fun a => ⟨mem a, le a⟩
  have e : f.comp (algebraMap ℤ_[p] A) = EveryFieldAutomorphy.DomainFamilyAlgebra.zp E := RingHom.ext fun a => Subtype.ext (ψ.commutes a)
  exact ⟨E, fd, f, TripodSolutions.EqualComponents.local_of_finite (e ▸ EveryFieldAutomorphy.DomainFamilyAlgebra.finite_padicInt_integers E).of_comp_finite, fun _ => rfl, fun j =>
    ⟨⟨s j, sub (.inr ⟨j, rfl⟩), (sq_le_one_iff₀ (norm_nonneg _)).1 (by rw [← norm_pow, hs]; exact le _)⟩, Subtype.ext (hs j)⟩⟩

theorem exists_small {X : Set (IntegerSubring₂ E)} (c : X.Countable) : ∃ x ∈ maximalIdeal _, x ∉ X := by
  obtain ⟨x, o, m⟩ := (((c.image Subtype.val).preimage (algebraMap ℚ_[p] (PadicAlgCl p)).injective).dense_compl ℚ_[p]).exists_mem_open
    (Metric.isOpen_ball (x := 0)) (Metric.nonempty_ball.2 one_pos)
  have l : ‖algebraMap ℚ_[p] (PadicAlgCl p) x‖ < 1 := (norm_algebraMap' _ x).trans_lt (mem_ball_zero_iff.1 m)
  exact ⟨⟨_, E.algebraMap_mem x, l.le⟩, IntegerSubring₂.not_isUnit.2 l, fun h => o ⟨_, h, rfl⟩⟩

variable (bd : ∀ a, ‖algebraMap O C a‖ ≤ 1)
include bd

theorem algebraMap_padicIntHom_eq_algebraMap (a) : algebraMap O C (padicIntHom p O a) = algebraMap (PadicAlgCl p) C (algebraMap ℤ_[p] _ a) := by
  have lt : ‖(p : C)‖ < 1 := by rw [← map_natCast (algebraMap (PadicAlgCl p) C), norm_algebraMap']; exact EveryFieldAutomorphy.DomainFamilyAlgebra.norm_p
  have k (f : ℤ_[p] →+* C) (h : ∀ a, ‖f a‖ ≤ 1) : Tendsto (fun n => (a.appr n : C)) atTop (nhds (f a)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt))
    obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n a)
    rw [norm_sub_rev, ← map_natCast f, ← map_sub, e, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (h c)
  exact tendsto_nhds_unique (k ((algebraMap O C).comp (padicIntHom p O)) fun _ => bd _)
    (k ((algebraMap (PadicAlgCl p) C).comp (algebraMap ℤ_[p] _)) fun a => ((norm_algebraMap' C _).trans (EveryFieldAutomorphy.DomainFamilyAlgebra.norm_algebraMap_padicInt₈ a)).trans_le a.2)

theorem norm_le {x : C} (h : IsIntegral O x) : ‖x‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := C))).mem_of_integral
    (h.map_of_comp_eq ((algebraMap O C).codRestrict (NormedField.valuation (K := C)).integer bd) (.id C) rfl)

theorem int_of_le {x : PadicAlgCl p} (h : ‖x‖ ≤ 1) : ((algebraMap O C).comp (padicIntHom p O)).IsIntegralElem (algebraMap _ C x) := by
  rw [show (algebraMap O C).comp (padicIntHom p O) = (algebraMap (PadicAlgCl p) C).comp (algebraMap ℤ_[p] _) from RingHom.ext (algebraMap_padicIntHom_eq_algebraMap bd)]
  exact RingHom.IsIntegralElem.map (EveryFieldAutomorphy.DomainFamilyAlgebra.integral_iff.2 h) _

variable {z : Ser O σ →ₐ[O] C} {I₀ : Ideal (Ser ℤ_[p] σ)} {I : Ideal (Ser O σ)} {Φ : ∀ (B : Type) [CommRing B], (σ → B) → Prop}

theorem isAlg_of (_ : Module.Finite O z.range) (h : ∀ i, z (Ser.X O i) ∈ Set.range (algebraMap (PadicAlgCl p) C)) : IsAlg (RingHom.ker z) := (isAlg_ker z).2 fun i => by
  have : ‖z (Ser.X O i)‖ ≤ 1 := norm_le bd ((IsIntegral.of_finite O (z.rangeRestrict (Ser.X O i))).map z.range.val)
  obtain ⟨x, e⟩ := h i
  rw [← e] at this ⊢
  exact int_of_le bd ((norm_algebraMap' C x).ge.trans this)

theorem exists_finiteDimensional_field_of_definition (c : Cuts I Φ) (c₀ : Cuts I₀ Φ) (le : I ≤ RingHom.ker z) (h : IsAlg (RingHom.ker z)) (t : Fin n → σ) :
    ∃ (E : PField p) (_ : FiniteDimensional ℚ_[p] E) (a : σ → IntegerSubring₂ E), (∀ i, a i ∈ maximalIdeal _) ∧ Φ _ a ∧ (∀ i, z (Ser.X O i) = emb C E (a i)) ∧ ∀ j, ∃ s, s ^ 2 = a (t j) := by
  have q := RingHom.ker_isPrime z
  have l := c.le_comap c₀ q le
  obtain ⟨A, _, _, _, _, f, s, k⟩ := exists_quot ℤ_[p] (q.comap (inc O)) (c₀.quot (q.comap _) l)
  have := finite_of_int s fun i => (intMod_ker f).1 ((h i).mono k.ge)
  obtain ⟨φ, (hφ : ∀ x, φ (f x) = z (inc O x))⟩ := MC.ThinLocus.exists_factor (π := f.toRingHom) s (z.toRingHom.comp (inc O)) k.le
  have co (a) : φ (algebraMap ℤ_[p] A a) = algebraMap (PadicAlgCl p) C (algebraMap ℤ_[p] _ a) := by rw [← f.commutes, hφ, inc_alg, z.commutes, algebraMap_padicIntHom_eq_algebraMap bd]
  obtain ⟨ψ, hψ⟩ := factor_inj _ (algebraMap (PadicAlgCl p) C).injective φ fun a => minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _
    (minpoly.irreducible ((IsIntegral.of_finite ℤ_[p] a).map_of_comp_eq (algebraMap ℤ_[p] (PadicAlgCl p)) φ (RingHom.ext fun a => (co a).symm))))
  obtain ⟨E, fd, g, _, e, sq⟩ := exists_field (p := p) ⟨ψ, fun a => (algebraMap (PadicAlgCl p) C).injective ((hψ _).trans (co a))⟩ fun j => f (Ser.X _ (t j))
  have := IsLocalHom.of_surjective f.toRingHom s
  refine ⟨E, fd, _, fun i => map_nonunit (g.comp f.toRingHom) _ (Ser.X_mem i), (c₀.iff _).1 fun x m => (congrArg g (k.ge (l m))).trans g.map_zero, fun i => ?_, sq⟩
  rw [← inc_X, ← hφ, ← hψ]
  exact congrArg (algebraMap _ C) (e _).symm

variable (E) in
theorem exists_ring [FiniteDimensional ℚ_[p] E] (R : Subalgebra O C) (_ : Module.Finite O R) : ∃ Λ ≥ R, Module.Finite O Λ ∧ ∀ a, emb C E a ∈ Λ := by
  let := (EveryFieldAutomorphy.DomainFamilyAlgebra.zp E).toAlgebra
  obtain ⟨s, hs⟩ := (EveryFieldAutomorphy.DomainFamilyAlgebra.finite_padicInt_integers E).1
  have := Algebra.finite_adjoin_of_finite_of_isIntegral (R := O) (s.finite_toSet.image (emb C E)) (Set.forall_mem_image.2 fun a _ => (int_of_le bd a.2.2).of_comp)
  refine ⟨R ⊔ Algebra.adjoin O (emb C E '' s), le_sup_left, Subalgebra.finite_sup _ _, fun a => ?_⟩
  induction hs.ge (Submodule.mem_top (x := a)) using Submodule.span_induction with
  | mem x m => exact Algebra.mem_sup_right (Algebra.subset_adjoin ⟨x, m, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ h =>
    rw [Algebra.smul_def, map_mul, show emb C E (algebraMap _ _ c) = _ from (algebraMap_padicIntHom_eq_algebraMap bd c).symm]
    exact mul_mem (Subalgebra.algebraMap_mem _ _) h

theorem exists_line [FiniteDimensional ℚ_[p] E] (c : Cuts I Φ) (fin : Module.Finite O z.range) {a d : σ → IntegerSubring₂ E} (e : ∀ i, z (Ser.X O i) = emb C E (a i))
    (H : ∀ (B : Type) [CommRing B] [IsLocalRing B] (j : IntegerSubring₂ E →+* B) [IsLocalHom j] (x), Φ B fun i => j (a i + x * d i))
    {X : Set (Ser O σ)} (cX : X.Countable) (ne : ∀ g ∈ X, z g ≠ 0) {P : IntegerSubring₂ E → Prop} (ev : ∀ᶠ x in cofinite, P x) :
    ∃ x, P x ∧ ∃ y : Ser O σ →ₐ[O] C, Module.Finite O y.range ∧ I ≤ RingHom.ker y ∧ (∀ g ∈ X, y g ≠ 0) ∧ ∀ i, y (Ser.X O i) = emb C E (a i + x * d i) := by
  obtain ⟨Λ, _, _, _, fi, v, inj, j, hj, f, rfl⟩ : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsDomain Λ) (_ : Algebra O Λ) (_ : Module.Finite O Λ) (v : Λ →ₐ[O] C), Injective v ∧
      ∃ j : IntegerSubring₂ E →+* Λ, (∀ a, v (j a) = emb C E a) ∧ ∃ f, v.comp f = z := by
    obtain ⟨Λ, le, fi, m⟩ := exists_ring E bd _ fin
    exact ⟨Λ, inferInstance, inferInstance, inferInstance, fi, Λ.val, Subtype.val_injective, (emb C E).codRestrict Λ m, fun _ => rfl, z.codRestrict Λ fun x => le ⟨x, rfl⟩, rfl⟩
  have r := RingHom.finite_algebraMap.2 fi
  have := isCNL_of_finite_of_isDomain _ r
  have := TripodSolutions.EqualComponents.local_of_finite r
  rw [← f.comp_algebraMap] at r
  have : IsLocalHom f := ⟨(TripodSolutions.EqualComponents.local_of_finite r.of_comp_finite).1⟩
  have : IsLocalHom j := ⟨fun x u => by_contra fun n => by
    obtain ⟨y, e⟩ := u.exists_right_inv
    have : ‖emb C E x‖ < 1 := (norm_algebraMap' C x.1).trans_lt (IntegerSubring₂.not_isUnit.1 n)
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) this (norm_le bd ((IsIntegral.of_finite O y).map v))
    rw [← hj, ← norm_mul, ← map_mul, e] at this
    simp at this⟩
  have sm := MC.ThinLocus.Cut.X_mem f
  have ji : Injective j := fun x y e => emb_inj (C := C) (by rw [← hj, e, hj])
  have fl (g) (m : g ∈ X) := finite_line sm (fun i => j (d i)) (r := g) (by
    rw [← Ser.hom_ext f _ fun i => (Ser.ev_X sm i).symm]; exact fun e => ne g m (by simp [e]))
  obtain ⟨x, m, o⟩ := exists_small ((eventually_cofinite.1 ev).countable.union ((cX.biUnion fun g m => (fl g m).countable).preimage ji))
  have s (i) := add_mem (sm i) (Ideal.mul_mem_right (j (d i)) _ (map_nonunit j x m))
  let y := Ser.ev O fun i => f (Ser.X O i) + j x * j (d i)
  have hy (i) : y (Ser.X O i) = j (a i + x * d i) := by rw [Ser.ev_X s, map_add, map_mul, show f (Ser.X O i) = j (a i) from inj ((e i).trans (hj _).symm)]
  have : IsLocalHom y.toRingHom := ⟨(local_ev s).1⟩
  refine ⟨x, not_not.1 fun h => o (.inl h), v.comp y, ?_, fun r k => ?_, fun g k z => o (.inr (Set.mem_biUnion k ⟨map_nonunit j x m, (map_eq_zero_iff v inj).1 z⟩)),
    fun i => by rw [← hj, ← hy]; rfl⟩
  · have : Module.Finite O v.range := .of_surjective v.rangeRestrict.toLinearMap v.rangeRestrict_surjective
    exact .of_injective (Subalgebra.inclusion (AlgHom.range_comp_le_range y v)).toLinearMap (Subalgebra.inclusion_injective (AlgHom.range_comp_le_range y v))
  · exact (congrArg v ((c.iff y.toRingHom).2 ((congrArg (Φ Λ) (funext hy)).mpr (H Λ j x)) k)).trans (map_zero v)

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
