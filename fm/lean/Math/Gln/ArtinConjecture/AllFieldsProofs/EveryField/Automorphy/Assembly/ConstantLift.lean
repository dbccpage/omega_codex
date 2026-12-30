import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Assembly.Statements
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.SupportsClosed
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.LimitDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.FrameLiftP
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An ArtinSoluble.L Filter Topology

variable {p : ℕ} [Fact p.Prime]

section ints
variable (E : PField p) [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem mem_ints_iff_norm_le_one {x : PadicAlgCl p} : x ∈ IntegerSubring₂ E ↔ x ∈ E ∧ ‖x‖ ≤ 1 := Iff.rfl

theorem isCompact_integers_padicAlgCl : IsCompact (IntegerSubring₂ E : Set (PadicAlgCl p)) := by
  have : ProperSpace E := FiniteDimensional.proper ℚ_[p] E
  convert (isCompact_closedBall (0 : E) 1).image continuous_subtype_val using 1
  ext x
  constructor
  · intro h
    obtain ⟨hE, hn⟩ := (mem_ints_iff_norm_le_one E).1 h
    exact ⟨⟨x, hE⟩, by rw [mem_closedBall_iff_norm, sub_zero]; exact hn, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [mem_closedBall_iff_norm, sub_zero] at hy
    exact (mem_ints_iff_norm_le_one E).2 ⟨y.2, hy⟩

theorem exists_unif : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ (n : ℕ) (a : IntegerSubring₂ E),
    a ∈ IsLocalRing.maximalIdeal (IntegerSubring₂ E) ^ n → ‖(a : PadicAlgCl p)‖ ≤ r ^ n := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E)
  refine ⟨‖(ϖ : PadicAlgCl p)‖, norm_nonneg _, IntegerSubring₂.not_isUnit.1 hϖ.not_isUnit, fun n a ha => ?_⟩
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) ((mem_ints_iff_norm_le_one E).1 c.2).2

variable {E}

theorem exists_lim (a : ℕ → IntegerSubring₂ E) :
    ∃ x ∈ (IntegerSubring₂ E : Set (PadicAlgCl p)), Tendsto (fun m => (a m : PadicAlgCl p)) (ArtinSoluble.NatHyperfilter : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, hx, h⟩ := (isCompact_integers_padicAlgCl E).ultrafilter_le_nhds (ArtinSoluble.NatHyperfilter.map fun m => (a m : PadicAlgCl p))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' fun m => (a m).2)))
  exact ⟨x, hx, by rw [Ultrafilter.coe_map] at h; exact h⟩

def ulim (a : ℕ → IntegerSubring₂ E) : IntegerSubring₂ E := ⟨(exists_lim a).choose, (exists_lim a).choose_spec.1⟩

theorem tendsto_ultralimit_ints (a : ℕ → IntegerSubring₂ E) :
    Tendsto (fun m => (a m : PadicAlgCl p)) (ArtinSoluble.NatHyperfilter : Filter ℕ) (𝓝 (ulim a : PadicAlgCl p)) :=
  (exists_lim a).choose_spec.2

theorem ultralimit_eq_of_tendsto₃ {a : ℕ → IntegerSubring₂ E} {x : IntegerSubring₂ E}
    (h : Tendsto (fun m => (a m : PadicAlgCl p)) (ArtinSoluble.NatHyperfilter : Filter ℕ) (𝓝 (x : PadicAlgCl p))) : ulim a = x :=
  Subtype.ext (tendsto_nhds_unique (tendsto_ultralimit_ints a) h)

def ultralimitHom₂ : (ℕ → IntegerSubring₂ E) →+* IntegerSubring₂ E where
  toFun := ulim
  map_one' := ultralimit_eq_of_tendsto₃ (by simp)
  map_mul' a b := ultralimit_eq_of_tendsto₃ (by simpa using (tendsto_ultralimit_ints a).mul (tendsto_ultralimit_ints b))
  map_zero' := ultralimit_eq_of_tendsto₃ (by simp)
  map_add' a b := ultralimit_eq_of_tendsto₃ (by simpa using (tendsto_ultralimit_ints a).add (tendsto_ultralimit_ints b))

theorem ultralimitHom₂_apply (a : ℕ → IntegerSubring₂ E) : ultralimitHom₂ a = ulim a := rfl

theorem ultralimit_eq_zero_of_mem_pow_maximalIdeal {a : ℕ → IntegerSubring₂ E} (h : ∀ n : ℕ, ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), a m ∈ IsLocalRing.maximalIdeal (IntegerSubring₂ E) ^ n) :
    ulim a = 0 := by
  obtain ⟨r, r0, r1, hr⟩ := exists_unif E
  have key : ∀ n : ℕ, ‖(ulim a : PadicAlgCl p)‖ ≤ r ^ n := fun n =>
    le_of_tendsto (tendsto_ultralimit_ints a).norm ((h n).mono fun m hm => hr n _ hm)
  have z : ‖(ulim a : PadicAlgCl p)‖ ≤ 0 := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1) key
  exact Subtype.ext (norm_le_zero_iff.1 z)

def ell : ArtinSoluble.UltraRing (IntegerSubring₂ E) →+* IntegerSubring₂ E :=
  Ideal.Quotient.lift (ArtinSoluble.UltraRing.null (IntegerSubring₂ E)) ultralimitHom₂ fun _ ha =>
    ultralimit_eq_zero_of_mem_pow_maximalIdeal (ArtinSoluble.UltraRing.mk_eq_zero.1 (Ideal.Quotient.eq_zero_iff_mem.2 ha))

theorem ell_mk (a : ℕ → IntegerSubring₂ E) : ell (ArtinSoluble.UltraRing.mk a) = ulim a := rfl

theorem ell_const (x : IntegerSubring₂ E) : ell (ArtinSoluble.UltraRing.mk fun _ => x) = x :=
  ultralimit_eq_of_tendsto₃ tendsto_const_nhds

instance : IsLocalHom (ell (E := E)) := ⟨fun z hz => by
  obtain ⟨a, rfl⟩ := ArtinSoluble.UltraRing.mk_surjective z
  rw [ArtinSoluble.UltraRing.isUnit_mk]
  rw [ell_mk] at hz
  have n1 : ¬ ‖(ulim a : PadicAlgCl p)‖ < 1 := fun h => IntegerSubring₂.not_isUnit.2 h hz
  obtain ⟨r, -, r1, hr⟩ := exists_unif E
  have ev : ∀ᶠ m in (ArtinSoluble.NatHyperfilter : Filter ℕ), r < ‖(a m : PadicAlgCl p)‖ :=
    (tendsto_ultralimit_ints a).norm.eventually (lt_mem_nhds (lt_of_lt_of_le r1 (not_lt.1 n1)))
  refine ev.mono fun m hm => ?_
  by_contra hu
  have hm' := hr 1 (a m) (by rw [pow_one]; exact (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hu))
  rw [pow_one] at hm'
  exact absurd hm' (not_le.2 hm)⟩

def ultraLimitPoint : ArtinAllFields.Pat.OO (IntegerSubring₂ E) →+* PadicAlgCl p := (IntegerSubring₂ E).subtype.comp (ell.comp (ArtinSoluble.UltraRing.map ell))

theorem ultraLimitPoint_const (x : IntegerSubring₂ E) : ultraLimitPoint (ArtinAllFields.Pat.ultraLimitHom (IntegerSubring₂ E) fun _ => x) = x := by
  show ((ell (ArtinSoluble.UltraRing.map ell (ArtinSoluble.UltraRing.mk fun _ => ArtinSoluble.UltraRing.mk fun _ => x)) : IntegerSubring₂ E) : PadicAlgCl p) = x
  rw [ArtinSoluble.UltraRing.map_mk]
  simp only [ell_const]

variable (E)
def integersDomain : Dom E where
  R := IntegerSubring₂ E
  fd := ‹_›

def integersInclusionPoint : (integersDomain E).Pt where
  f := (IntegerSubring₂ E).subtype
  lin _ := rfl
  le a := ((mem_ints_iff_norm_le_one E).1 a.2).2
  lt _ h := IntegerSubring₂.not_isUnit.1 h
end ints


section conj
theorem exists_conj (k : Type) [Field k] [NumberField k] :
    ∃ F : PField p, FiniteDimensional ℚ_[p] F ∧ ∀ (σ : k →ₐ[ℚ] PadicAlgCl p) (a : k), σ a ∈ F := by
  let b := Module.finBasis ℚ k
  let s : Set (PadicAlgCl p) := ⋃ i, (minpoly ℚ (b i)).rootSet (PadicAlgCl p)
  have hint : ∀ i, IsIntegral ℚ (b i) := fun i => IsIntegral.of_finite ℚ (b i)
  have fs : s.Finite := Set.finite_iUnion fun i => Polynomial.rootSet_finite _ _
  have : Finite s := fs.to_subtype
  have is : ∀ x ∈ s, IsIntegral ℚ_[p] x := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    rw [Polynomial.mem_rootSet] at hi
    exact IsIntegral.tower_top (A := ℚ_[p]) ⟨minpoly ℚ (b i), minpoly.monic (hint i), by rw [← Polynomial.aeval_def]; exact hi.2⟩
  refine ⟨IntermediateField.adjoin ℚ_[p] s, IntermediateField.finiteDimensional_adjoin is, fun σ a => ?_⟩
  have hb : ∀ i, σ (b i) ∈ IntermediateField.adjoin ℚ_[p] s := fun i =>
    IntermediateField.subset_adjoin ℚ_[p] s (Set.mem_iUnion.2 ⟨i, (Polynomial.mem_rootSet).2
      ⟨minpoly.ne_zero (hint i), by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩⟩)
  rw [← b.sum_repr a, map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, eq_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (hb i)
end conj

section spec
variable {D : Setting p} {𝔫 : Sh.Num D.K} (V : Block D 𝔫) {S : D.K.Lev} {δ : Chars D (PadicAlgCl p)}
  {ρ : D.K.G → Matrix (Fin D.N) (Fin D.N) (PadicAlgCl p)} {η : RankInduction₂.TamePrime D.K → Fin D.N → PadicAlgCl p}
  (L0 : V.Lift S δ ρ η) (E : PField p) [FiniteDimensional ℚ_[p] E] (hE : ∀ a, L0.b.f a ∈ E)

def toO : L0.B →+* IntegerSubring₂ E := L0.b.f.codRestrict (IntegerSubring₂ E) fun a => (mem_ints_iff_norm_le_one E).2 ⟨hE a, L0.b.le a⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem coe_toIntegers₄ (a : L0.B) : (toO V L0 E hE a : PadicAlgCl p) = L0.b.f a := rfl

instance toO_local : IsLocalHom (toO V L0 E hE) where
  map_nonunit a ha := by
    by_contra hn
    have h1 : ‖((toO V L0 E hE a : IntegerSubring₂ E) : PadicAlgCl p)‖ < 1 := by rw [coe_toIntegers₄]; exact L0.b.lt a hn
    exact (IntegerSubring₂.not_isUnit (a := toO V L0 E hE a)).2 h1 ha

omit [FiniteDimensional ℚ_[p] E] in
theorem small_map : (L0.y.map (toO V L0 E hE)).Small := by
  refine ⟨fun i h hu => L0.small.δ i h ((toO_local V L0 E hE).map_nonunit _ ?_), fun v i hu => L0.small.η v i ((toO_local V L0 E hE).map_nonunit _ hu)⟩
  rw [map_sub, map_one]
  exact hu

def specLift : V.Lift S δ ρ η where
  E := E
  B := integersDomain E
  alg := ((toO V L0 E hE).comp (algebraMap ℤ_[p] L0.B)).toAlgebra
  b := integersInclusionPoint E
  f := ultraLimitPoint
  f_eq := ultraLimitPoint_const
  j u := (toO V L0 E hE).comp (L0.j u)
  j_eq u a := L0.j_eq u a
  y := L0.y.map (toO V L0 E hE)
  small := small_map V L0 E hE
  δ_eq v g i := L0.δ_eq v g i
  tame v v' hv i := L0.tame v v' hv i

theorem specLift_const (hc : ∀ (σ : Sh.FieldType₂ 𝔫.fld →ₐ[ℚ] PadicAlgCl p) (a : Sh.FieldType₂ 𝔫.fld), σ a ∈ E) :
    IsConst V (specLift V L0 E hE) :=
  ⟨Function.bijective_id, hc⟩
end spec

end ArtinAllFieldsProofs.EfAuto.FrameLiftP

namespace ArtinAllFieldsProofs.EfAuto
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An FrameLiftP

theorem frameLift_holds : FrameLift := fun p _ D 𝔫 V S deep 𝒱' δ x _ _ _ hΨ => by
  obtain ⟨L0, -⟩ := id hΨ
  obtain ⟨E₀, -, fd₀, hE₀⟩ := L0.b.finite
  obtain ⟨F, fdF, hF⟩ := exists_conj (p := p) (Sh.FieldType₂ 𝔫.fld)
  have : FiniteDimensional ℚ_[p] (E₀ ⊔ F : ArtinSoluble.L.PField p) := IntermediateField.finiteDimensional_sup E₀ F
  have hE : ∀ a, L0.b.f a ∈ (E₀ ⊔ F : ArtinSoluble.L.PField p) := fun a => le_sup_left (a := E₀) (hE₀ a)
  exact ⟨specLift V L0 (E₀ ⊔ F) hE, specLift_const V L0 (E₀ ⊔ F) hE fun σ a => le_sup_right (a := E₀) (hF σ a),
    (Block.Ψ_iff V deep (specLift V L0 (E₀ ⊔ F) hE) 𝒱').1 hΨ⟩

end ArtinAllFieldsProofs.EfAuto
