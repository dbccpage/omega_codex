import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies.IntegralExtensions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
variable {p : ℕ} [Fact p.Prime] {E : PField p} {n : ℕ} {G : Type} [Group G] [TopologicalSpace G]

section
variable (E) [FiniteDimensional ℚ_[p] E]
instance : CA.IsCNL (IntegerSubring₂ E) := CA.isCNL_of_finite_of_isLocalRing _ (DomainFamilyAlgebra.finite_padicInt_integers E)
instance : IsDiscreteValuationRing (IntegerSubring₂ E) := by
  refine ((IsDiscreteValuationRing.TFAE (IntegerSubring₂ E) fun h => DomainFamilyAlgebra.p_nonunit E (isUnit_iff_exists_inv.2 (h.mul_inv_cancel (NeZero.ne _)))).out 1 2).2 ?_
  infer_instance
instance : Finite (IsLocalRing.ResidueField (IntegerSubring₂ E)) := DomainFamilyAlgebra.finite_res _ (DomainFamilyAlgebra.finite_padicInt_integers E)
end

theorem IntegerSubring₂.not_isUnit {a : IntegerSubring₂ E} : ¬ IsUnit a ↔ ‖a.1‖ < 1 := DomainFamilyAlgebra.not_isUnit

theorem Dom.p_nonunit (B : Dom E) : ¬ IsUnit (p : B) := by rw [← map_natCast (algebraMap (IntegerSubring₂ E) B), isUnit_map_iff]; exact DomainFamilyAlgebra.p_nonunit E

theorem IntegerSubring₂.injective [FiniteDimensional ℚ_[p] E] {A : Type} [CommRing A] [IsDomain A] (f : IntegerSubring₂ E →+* A) (h : (p : A) ≠ 0) : Function.Injective f :=
  (RingHom.injective_iff_ker_eq_bot f).2 <| by_contra fun n => h <| by
    simpa using (IsLocalRing.eq_maximalIdeal ((RingHom.ker_isPrime f).isMaximal n)).ge (DomainFamilyAlgebra.p_nonunit E)

open Polynomial in
theorem Dom.norm_lt (B : Dom E) (f : B →ₐ[IntegerSubring₂ E] PadicAlgCl p) {a} (h : ¬ IsUnit a) : ‖f a‖ < 1 := lt_of_not_ge fun l => by
  obtain ⟨q, m, z⟩ := DomainFamilyAlgebra.integral E (x := (f a)⁻¹) (by simpa using inv_le_one_of_one_le₀ l)
  have := invertibleOfNonzero (inv_ne_zero (norm_pos_iff.1 (one_pos.trans_le l)))
  rw [← eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, ← aeval_def, aeval_algHom_apply] at z
  refine (IsUnit.map f ?_).ne_zero z
  rw [← X_mul_divX_add q.reverse]
  simpa [m.leadingCoeff, add_comm] using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (a * -aeval a q.reverse.divX) (mul_mem_nonunits_left h)

def Dom.ptOf (B : Dom E) (f : B →ₐ[IntegerSubring₂ E] PadicAlgCl p) : B.Pt := ⟨f, f.commutes, fun a => le_of_not_gt fun (l : 1 < ‖f a‖) => by
  obtain ⟨j, h⟩ := (((tendsto_pow_atTop_atTop_of_one_lt l).atTop_mul_const (norm_pos_iff.2 (NeZero.ne (p : PadicAlgCl p)))).eventually_ge_atTop 1).exists
  exact h.not_gt (by simpa using B.norm_lt f (a := a ^ j * p) (mul_mem_nonunits_right B.p_nonunit)), fun _ => B.norm_lt f⟩

theorem Dom.dense (B : Dom E) : B.Dense fun _ => True := fun a h => by_contra fun a0 => by
  have := B.fd
  obtain ⟨P, ⟨hP, n⟩, max⟩ := set_has_maximal_iff_noetherian.2 (inferInstanceAs (IsNoetherianRing B)) {P : Ideal B | P.IsPrime ∧ (p : B) * a ∉ P}
    ⟨⊥, Ideal.isPrime_bot, by simp [a0, NeZero.ne p]⟩
  have s := Ideal.Quotient.mk_surjective (I := P)
  have := CA.isCNL_of_surjective_of_nontrivial _ s
  have := IsLocalHom.of_surjective _ s
  have := DomainFamilyAlgebra.finite_res _ (.of_surjective _ s)
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (B ⧸ P)) := RingHom.isLocalHom_comp (Ideal.Quotient.mk P) (algebraMap (IntegerSubring₂ E) B)
  have ne := mt Ideal.Quotient.eq_zero_iff_mem.1 n
  have inj := IntegerSubring₂.injective (algebraMap (IntegerSubring₂ E) (B ⧸ P)) fun z => ne (by simp [z])
  have : Module.Finite (IntegerSubring₂ E) (B ⧸ P) := DomainFamilyAlgebra.finite_of_le <| DomainFamilyAlgebra.le_radical ne (fun Q q z => by_contra fun m => max (Q.comap (Ideal.Quotient.mk P)) ⟨inferInstance, m⟩ <|
    Ideal.mk_ker.symm.trans_lt ((Ideal.orderEmbeddingOfSurjective _ s).strictMono z.bot_lt)) (mt (Ideal.map_eq_bot_iff_of_injective inj).1 (IsDiscreteValuationRing.not_a_field _))
  obtain ⟨g, e⟩ := DomainFamilyAlgebra.exists_extend inj (algebraMap _ (PadicAlgCl p))
  have k : RingHom.ker g = ⊥ := Ideal.eq_bot_of_comap_eq_bot (R := IntegerSubring₂ E) (eq_bot_iff.2 fun x m => Subtype.ext ((e x).symm.trans m))
  have z : Ideal.Quotient.mk P a = 0 := k.le (h (B.ptOf ⟨g.comp (Ideal.Quotient.mk P), e⟩) trivial)
  exact ne (by simp [z])

theorem Dom.Pt.finite {B : Dom E} (b : B.Pt) : ∃ E' ≥ E, FiniteDimensional ℚ_[p] E' ∧ ∀ a, b.f a ∈ E' := by
  have := B.fd
  let f : B →ₐ[IntegerSubring₂ E] PadicAlgCl p := ⟨b.f, b.lin⟩
  have key (A : Type) [CommRing A] [Nontrivial A] [Algebra (IntegerSubring₂ E) A] (g : B →ₐ[IntegerSubring₂ E] A) (s : Function.Surjective g) (int : (algebraMap (IntegerSubring₂ E) A).IsIntegral) :
      Module.Finite (IntegerSubring₂ E) A := by
    have := CA.isCNL_of_surjective_of_nontrivial g.toRingHom s
    have := IsLocalHom.of_surjective g.toRingHom s
    have := DomainFamilyAlgebra.finite_res _ (.of_surjective g.toRingHom s)
    have : IsLocalHom (algebraMap (IntegerSubring₂ E) A) := g.comp_algebraMap ▸ RingHom.isLocalHom_comp g.toRingHom _
    exact DomainFamilyAlgebra.finite_of_le (CA.radical_map_maximalIdeal int).ge
  obtain ⟨s, e⟩ := (Module.Finite.iff_fg (N := f.range.toSubmodule)).1 <| key f.range f.rangeRestrict f.rangeRestrict_surjective <| by
    rintro ⟨_, a, rfl⟩; exact (isIntegral_algHom_iff f.range.val Subtype.val_injective).1 (DomainFamilyAlgebra.integral E (b.le a))
  obtain ⟨E', le, fd, m⟩ := DomainFamilyAlgebra.exists_fld (n := 0) (fun (a : s) _ _ => a.1) E
  exact ⟨E', le, fd, fun a => Submodule.span_induction (p := fun x _ => x ∈ E') (fun x h => m ⟨x, h⟩ 0 0) (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun (c : IntegerSubring₂ E) _ _ h => mul_mem (le c.2.1) h) (e.ge ⟨a, rfl⟩)⟩

theorem Dom.exists_pt (B : Dom E) (f : B →+* PadicAlgCl p) (h : ∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = a) : ∃ b : B.Pt, b.f = f := ⟨B.ptOf ⟨f, h⟩, rfl⟩

theorem Dom.Pt.cont {B : Dom E} (b : B.Pt) {T : Type} [TopologicalSpace T] {x : T → B} (h : IsCont B x) : Continuous fun t => b.f (x t) := Metric.continuous_iff'.2 fun t ε pos => by
  let I : Ideal B := ⟨⟨⟨{a | ‖b.f a‖ < ε}, fun x y => by simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x.out y.out)⟩, by simpa⟩,
    fun c a m => by simpa using (mul_le_of_le_one_left (norm_nonneg (b.f a)) (b.le c)).trans_lt m⟩
  obtain ⟨j, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := IsLocalRing.maximalIdeal B) (J := I)
    (fun a m => (exists_pow_lt_of_lt_one pos (b.lt a m)).imp fun j h => show ‖_‖ < ε by simpa) (IsNoetherian.noetherian _)
  exact (isCont_self_iff.1 h j t).mono fun s m => by rw [dist_eq_norm, ← map_sub]; exact le m

theorem IsLift.map {R R' : Type} [CommRing R] [CommRing R'] [CA.IsCNL R] [CA.IsCNL R'] {x : G → Mat n R} (h : IsLift x)
    (f : R →+* R') (hf : IsLocalHom f) : IsLift fun g => (x g).map f := 
  ⟨fun _ _ => by rw [h.mul, Matrix.map_mul], DomainFamilyAlgebra.isCont_map h.cont f, fun g => DomainFamilyAlgebra.res_map f (h.res g)⟩
theorem IsLift.pt {B : Dom E} {x : G → Mat n B} (h : IsLift x) (b : B.Pt) : IsLiftQ fun g => (x g).map b.f := 
  ⟨fun _ _ => by rw [h.mul, Matrix.map_mul], continuous_matrix fun i k => b.cont (DomainFamilyAlgebra.isCont_mat.1 h.cont i k), fun g i k => by rw [DomainFamilyAlgebra.map_sub_one]; exact b.lt _ (h.res g i k)⟩

variable (p) in
theorem DomainFamilyAlgebra.exists_cofinal : ∃ (ι : Type) (_ : Countable ι) (K : ι → PField p), (∀ y, FiniteDimensional ℚ_[p] (K y)) ∧ ∀ E : PField p, FiniteDimensional ℚ_[p] E → ∃ y, E ≤ K y := by
  let j : Qb →ₐ[ℚ] PadicAlgCl p := IsAlgClosed.lift
  refine ⟨Qb, Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp)), fun y => .adjoin _ {j y},
    fun _ => IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), fun E _ => ?_⟩
  obtain ⟨y, rfl⟩ := LarsenPink.cofinal j.toRingHom E
  exact ⟨y, le_rfl⟩

theorem IsLiftQ.finite [IsTopologicalGroup G] [CompactSpace G] {x : G → Mat n (PadicAlgCl p)} (h : IsLiftQ x) :
    ∃ E : PField p, FiniteDimensional ℚ_[p] E ∧ ∀ g i k, x g i k ∈ E := by
  obtain ⟨ι, _, K, fd, cof⟩ := DomainFamilyAlgebra.exists_cofinal p
  obtain ⟨y, g₀, m⟩ := nonempty_interior_of_iUnion_of_closed (f := fun y => {g | ∀ i k, x g i k ∈ K y}) (fun y => by
    simp only [Set.setOf_forall]
    have : FiniteDimensional ℚ_[p] (K y).toSubmodule := fd y
    exact isClosed_iInter fun i => isClosed_iInter fun k => (K y).toSubmodule.closed_of_finiteDimensional.preimage (h.cont.matrix_elem i k)) <| Set.iUnion_eq_univ_iff.2 fun g => by
      obtain ⟨E, -, fd, m⟩ := DomainFamilyAlgebra.exists_fld (fun _ : Unit => x g) ⊥
      exact (cof E fd).imp fun _ le i k => le (m () i k)
  obtain ⟨T, hT⟩ := compact_covered_by_mul_left_translates isCompact_univ ⟨g₀, m⟩
  obtain ⟨E, le, fd, m⟩ := DomainFamilyAlgebra.exists_fld (fun t : T => x t.1⁻¹) (K y)
  refine ⟨E, fd, fun g i k => ?_⟩
  obtain ⟨t, a, b⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ g))
  rw [← inv_mul_cancel_left t g, h.mul, Matrix.mul_apply]; exact sum_mem fun j _ => mul_mem (m ⟨t, a⟩ i j) (le (b j k))

theorem IsLiftQ.int [FiniteDimensional ℚ_[p] E] {x : G → Mat n (PadicAlgCl p)} (h : IsLiftQ x) (hE : ∀ g i k, x g i k ∈ E) :
    ∃ r : G → Mat n (IntegerSubring₂ E), IsLift r ∧ ∀ g, (r g).map Subtype.val = x g := by
  obtain ⟨r, c, e⟩ := DomainFamilyAlgebra.exists_continuous_integral_lift (E := E) h.cont fun g i k => ⟨hE g i k, DomainFamilyAlgebra.norm_le (h.res g) i k⟩
  have e' : ∀ g, (r g).map (IntegerSubring₂ E).subtype = x g := e
  exact ⟨r, ⟨fun _ _ => Matrix.map_injective (IntegerSubring₂ E).subtype_injective (by simp only [Matrix.map_mul, e', h.mul]), c, fun g => DomainFamilyAlgebra.isResiduallyTrivial_of_norm_lt_one (e g) (h.res g)⟩, e⟩

theorem DomainFamilyAlgebra.exists_smul_mem {R K : Type} [CommRing R] [Field K] (f : R →+* K) {s : Set (Mat n R)} (h : Submodule.span K ((·.map f) '' s) = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∀ m, d • m ∈ Submodule.span R s := by
  let b₀ := Module.Basis.ofSpan h.ge
  let e (R : Type) [CommRing R] := Matrix.stdBasis R (Fin (n + 1)) (Fin (n + 1))
  let b := b₀.reindex (b₀.indexEquiv (e K))
  choose v m q using fun i => Module.Basis.ofSpan_subset h.ge (a := b i) ⟨_, (b₀.reindex_apply _ i).symm⟩
  refine ⟨((e R).toMatrix v).det, fun z => ((e K).isUnit_det b).ne_zero ?_, fun x => ?_⟩
  · rw [← f.map_zero, ← z, f.map_det, Module.Basis.det_apply]; congr 1 <;> first | exact Matrix.ext fun i j => (congrArg (fun x => (e K).repr x i) (q j)).symm | exact Subsingleton.elim _ _ | (ext i j; simp [Module.Basis.toMatrix_apply, ← q, e, Matrix.stdBasis]; rfl)
  convert Submodule.sum_mem (.span R s) fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (((e R).toMatrix v).cramer ((e R).repr x) i) (Submodule.subset_span (m i)) using 1
  refine (e R).ext_elem fun i => ?_
  simpa [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm, -Matrix.mulVec_cramer] using (congrFun (((e R).toMatrix v).mulVec_cramer ((e R).repr x)) i).symm

theorem exists_index {s : Set (Mat n (IntegerSubring₂ E))} (h : Submodule.span (PadicAlgCl p) ((·.map Subtype.val) '' s) = ⊤) :
    ∃ ν : ℕ, ∀ m, (p : IntegerSubring₂ E) ^ ν • m ∈ Submodule.span (IntegerSubring₂ E) s := by
  obtain ⟨d, d0, m⟩ := DomainFamilyAlgebra.exists_smul_mem (IntegerSubring₂ E).subtype h
  obtain ⟨ν, l⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (Subtype.coe_ne_coe.2 d0)) (DomainFamilyAlgebra.norm_p (p := p))
  obtain ⟨c, e⟩ : d ∣ (p : IntegerSubring₂ E) ^ ν := DomainFamilyAlgebra.dvd_iff.2 (by simpa using l.le)
  exact ⟨ν, fun x => by rw [e, mul_smul]; exact m _⟩

end ArtinAllFields.EF.EveryFieldAutomorphy
