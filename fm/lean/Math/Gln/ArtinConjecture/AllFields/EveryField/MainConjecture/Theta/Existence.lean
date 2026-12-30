import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ThetaDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Theta
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.CyclotomicTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Stage
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Choices
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.L.Op (Witt)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫)

variable (p) in
theorem exists_wittExtensionIntegers_witt : ∃ _ : Ints p (Witt p), Fits p (Witt p) ∧ IsScal p (Witt p) := by
  have mem (a : L.Blk.Unr p) : algebraMap (PadicAlgCl p) ℂ_[p] a.1 ∈ Witt p := by
    refine Algebra.adjoin_le (S := ⟨((Witt p).comap (algebraMap (PadicAlgCl p) ℂ_[p])).toSubsemiring, fun z => (algebraMap (L.Loc.Z2 p) (Witt p) (L.Vec.toUnramifiedQuadraticIntegers z)).2⟩) ?_ a.2
    rintro x ⟨n, l, e⟩
    obtain rfl | z := eq_or_ne x 0; · exact zero_mem _
    obtain ⟨k, h⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne (p ^ n))
    rw [h, pow_succ, mul_eq_right₀ z] at e
    exact Subring.le_topologicalClosure (R := ℂ_[p]) _ (Subring.subset_closure ⟨k,
      fun d => (Fact.out : p.Prime).not_dvd_one ((Nat.dvd_add_right d).1 (h ▸ dvd_pow_self p l.ne')), by rw [← map_pow, e, map_one]⟩)
  have : IsAlgClosed (IsLocalRing.ResidueField (Witt p)) := inferInstanceAs (IsAlgClosed (IsLocalRing.ResidueField (Z.WittSubring p)))
  exact ⟨⟨(Witt p).subtype, ((algebraMap _ ℂ_[p]).comp (L.Blk.Unr p).subtype).codRestrict _ mem, Op.WittRing.isPoint, Subtype.val_injective, inferInstance, fun _ => rfl⟩,
    @Fits.mk _ _ _ _ _ (_) _ fun _ => rfl, { p_mem := PComplete.mem_maximalIdeal p _ }⟩

variable (B) in
theorem exists_globalChoices (s) {j l : ℕ} (h : j.Prime ∧ l.Prime) (ne : [p, j, l].Nodup) : ∃ 𝔨 : GlobalChoices₂ B, 𝔨.s = s ∧ 𝔨.j = j ∧ 𝔨.l = l :=
  let ⟨𝔰⟩ := L.Fam.nonempty_source B
  ⟨⟨𝔰.𝔈, 𝔰.Q, 𝔰.σ_eq, RingHom.congr_fun 𝔰.ι_eq, s, j, l, h, ne⟩, rfl, rfl, rfl⟩

theorem Th.exists_along (𝔰 : L.Fam.Source B) (K : IntermediateField ℚ Qb) [NumberField K] {M} (e : M = LimitField.ofField p K) [B.Over M.toSubgroup] [Algebra B.F₀ K]
    [IsScalarTower B.F₀ K Qb] : ∃ X : L.Op.Frame 𝔰.Q K fun v : B.PrimesAboveP M => v.K, X.Along fun v => toAbsoluteGalois p v.emb := by
  have mem (g) : g ∈ M.toSubgroup ↔ toAbsoluteGalois p g ∈ K.fixingSubgroup := by rw [e]; rfl
  refine L.Op.exists_along 𝔰 (fun v => v.emb_mem) (fun v s => ?_) fun x => ⟨B.pr M (ofAbsGaloisRat p x), ?_, fun v ⟨s, h, m, q⟩ => ?_⟩
  · rw [B.fixingSubgroup_fld]; exact .symm ((mem (v.emb⁻¹ * B.dec₀ s * v.emb)).trans (by rw [map_mul, map_mul, map_inv]; rfl))
  · obtain ⟨_, ⟨s, rfl⟩, h, m, q⟩ := (CompatibilityTheory.DoubleCoset.eq B.dec₀.toMonoidHom.range M.toSubgroup _ _).1 (B.pr M (ofAbsGaloisRat p x)).prime_of_embedding_eq
    exact ⟨s, _, (mem h).1 m, by simpa using congrArg (toAbsoluteGalois p) q⟩
  · refine v.prime_of_embedding_eq.symm.trans ((CompatibilityTheory.DoubleCoset.eq B.dec₀.toMonoidHom.range M.toSubgroup _ _).2 ⟨B.dec₀ s, ⟨s, rfl⟩, _, (mem _).2 ?_, (mul_inv_cancel_left _ _).symm⟩)
    rwa [map_mul, map_inv, map_mul, toAbsGaloisRat_ofAbsGaloisRat, q, inv_mul_cancel_left]

instance [o : B.Over F.G] : Nonempty (FieldChoices 𝔨 𝔫) := by
  have le : B.F₀ ≤ 𝔫.fld := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup 𝔫.fld]
    refine (IntermediateField.le_iff_le _ _).2 fun g m => ?_
    rw [← toAbsGaloisRat_ofAbsGaloisRat (p := p) g] at m ⊢
    exact o.le_E₀ (𝔫.eq.ge m)
  let : Algebra B.F₀ 𝔫.fld := (IntermediateField.inclusion le).toAlgebra
  have : IsScalarTower B.F₀ 𝔫.fld Qb := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s⟩ := L.Fam.nonempty_source B
  obtain ⟨𝔭, par⟩ := L.Op.exists_periods 𝔨.Q
  obtain ⟨X, al⟩ := Th.exists_along ⟨𝔨.𝔈, 𝔨.Q, RingHom.ext 𝔨.j_eq, 𝔨.σ_eq, 𝔭, fun K _ _ => (L.Loc.nonempty_model _ K).some, s.𝒱, s.basic,
    fun _ _ _ _ => (L.Vec.nonempty_vectors B.seven_le _ _).some, s.one, par⟩ 𝔫.fld 𝔫.eq
  obtain ⟨𝔰, -, a, b, c, -⟩ := Op.exists_stage (F := fun v : B.PrimesAboveP F.K => (L.Loc.nonempty_model 𝔨.𝔈 v.K).some) 𝔭 X (𝔭.isEis 𝔨.s) 𝔨.prime.1 fun e => by simpa [e] using 𝔨.ne
  exact ⟨fun _ => rfl, _, 𝔰, by rw [a]; exact al, c, b, ⟨{w | ∃ q ∈ [p, 𝔨.j, 𝔨.l], w.char = .const q}, ⟨by simp [IsStable],
    ([p, 𝔨.j, 𝔨.l].finite_toSet.image Filter.Germ.const).subset (Set.image_subset_iff.2 fun _ ⟨q, m, e⟩ => ⟨q, m, e.symm⟩)⟩, fun _ m => ⟨p, by simp, m⟩⟩, fun _ => .rfl⟩

theorem Th.exists_bd {Λ A A' : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A] [CommRing A'] [Algebra Λ A'] {K : L.PField p}
    [FiniteDimensional ℚ_[p] K] (f : A →+* A') (k : ∀ s, f (algebraMap Λ _ s) = algebraMap _ _ s) (b : Op.Bd Λ A K) : ∃ c : Op.Bd Λ A' K, ∀ u, (c.char u).1 = f (b.char u).1 :=
  ⟨{ b with φ := f.comp b.φ, φ_eq := fun x => by rw [RingHom.comp_apply, b.φ_eq, k], nil := b.nil.imp fun _ h _ m => (congrArg f (h m)).trans f.map_zero }, fun _ => rfl⟩

namespace FieldChoices
theorem nonempty_cyc (A : Type) [CommRing A] [Algebra (Witt p) A] (h : IsNilpotent (p : A)) : Nonempty (𝔬.Cyc A) := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  obtain ⟨e, z⟩ : IsNilpotent (p : LaurentRing₃ A) := (congrArg IsNilpotent (map_natCast (HahnSeries.C (Γ := ℤ) (R := A)) p)).mp (h.map _)
  have := (PComplete.of_isNilpotent ⟨e, z⟩).out
  obtain ⟨f, k⟩ : ∃ f : 𝕆 (Witt p) →+* LaurentRing₃ A, ∀ s, f (𝕆.of _ s) = algebraMap _ _ s :=
    L.Bdry.exists_lift (Ideal.span {(p : LaurentRing₃ A)}) (algebraMap (PowerSeries (Witt p)) (LaurentRing₃ A)) (by simp [Op.WittRing.max_eq, Ideal.map_span])
      (show IsUnit (HahnSeries.ofPowerSeries ℤ A (PowerSeries.X.map (algebraMap (Witt p) A))) from .of_mul_eq_one (.single (-1) 1) (by simp))
  obtain ⟨f, k⟩ : ∃ f : Op.EulerCycleRatio.LaurentQuotientRing (Witt p) e →+* LaurentRing₃ A, ∀ s : PowerSeries (Witt p), f (algebraMap _ _ s) = algebraMap _ _ s :=
    ⟨Ideal.Quotient.lift _ f (show _ ≤ RingHom.ker f by simp [Op.WittRing.max_eq, Ideal.span_singleton_pow, Ideal.map_span, z]), k⟩
  obtain ⟨τ, std⟩ := Op.EulerCycleRatio.KernelInterpolation.exists_std 𝔬.𝔰 (Witt p) e
  choose b hb using fun v => Th.exists_bd f k (τ.𝔟 v)
  obtain ⟨ψ, q⟩ : ∃ ψ : _ →* (LaurentRing₃ A)ˣ, ∀ a, (ψ a).1 = f (τ.ψ a).1 := ⟨(Units.map f.toMonoidHom).comp τ.ψ, fun _ => rfl⟩
  refine ⟨⟨b, ψ, fun v u h => Units.ext ?_⟩, fun a => (q a).trans ?_⟩
  · rw [q, hb, τ.unit v u h]
  · rw [std a, k, Op.EulerCycleRatio.cyclotomicTwistIdele, MonoidHom.comp_apply, MonoidHom.comp_apply]

theorem wild_le {q} (h : q ∈ [p, 𝔨.j, 𝔨.l]) (pr : q.Prime) : ArtinAllFields.Cx.wild q 𝔫.K ⊆ 𝔫.lev 𝔬.X 0 := fun w m => by
  have := Fact.mk pr
  obtain ⟨P, rfl⟩ := Sh.FieldType₂.under_surjective 𝔫.fld w
  obtain rfl := (Sh.FieldType₂.under_wild _ P).1 m
  exact ⟨_, Finset.mem_coe.2 (𝔬.X.prime_mem_primes.2 ((𝔬.mem_X (.ofQ p P)).2 ⟨_, h, Place.char_ofSeq _⟩)), 𝔫.gen_const P 0⟩

theorem wild_lt : ArtinAllFields.Cx.wild (p * 𝔨.j) 𝔫.K ⊂ 𝔫.lev 𝔬.X 0 := by
  obtain ⟨P, e⟩ := QPlace.exists_char_eq 𝔨.prime.2
  have := Fact.mk 𝔨.prime.1; have := Fact.mk 𝔨.prime.2
  rw [Op.MayerVietoris₅.wild_mul]
  refine ⟨Set.union_subset (𝔬.wild_le (by simp) Fact.out) (𝔬.wild_le (by simp) Fact.out), fun h => ?_⟩
  have := h (𝔬.wild_le (by simp) 𝔨.prime.2 ((Sh.FieldType₂.under_wild 𝔫.fld P).2 e))
  rw [Set.mem_union, Sh.FieldType₂.under_wild, Sh.FieldType₂.under_wild, e] at this
  rcases this with e | e <;> simpa [e] using 𝔨.ne

theorem isGlobal {A : Type} [CommRing A] [Algebra (Witt p) A] (h : IsNilpotent (p : A)) (τ : 𝔬.Cyc A) {M : Set (ArtinAllFields.Cx.Pl 𝔫.K)} (fin : M.Finite)
    (le : 𝔫.lev 𝔬.X 0 ⊆ M) : letI := 𝔬.alg; τ.1.IsGlobal M := by
  let := 𝔬.alg; have := Fact.mk B.seven_le
  have one {x} (h : ArtinAllFields.Cx.eps p .univ ℤ_[p] x = 1) : τ.1.ψ x = 1 := Units.ext (by simp only [τ.2 x, h, map_one, Units.val_one])
  have tc := 𝔬.𝔰.X.totallyComplex
  have m : 𝔬.𝔰.IsModulus M := ⟨fin, by rw [𝔬.j_eq]; exact 𝔬.wild_lt.trans_subset le⟩
  refine ⟨m, fun u => one ?_, ?_, fun u h => one (by apply ArtinAllFields.Cx.eps_unit (h := (Op.EulerCycleRatio.KernelInterpolation.lev_of m).2) (u := h) (tc := tc))⟩
  · simp [ArtinAllFields.Cx.Lc.part_univ, ArtinAllFields.Cx.eps, ArtinAllFields.Cx.EpsilonCharacter.isEps.princ]
  · rw [show τ.1.tame = _ from funext fun x => τ.2 _]; exact (Op.EulerCycleRatio.KernelInterpolation.eps_tame 𝔬.𝔰).comp fun u => algebraMap _ (LaurentRing₃ A) (onePow (Witt p) (unitLog₂ u)).1

end ArtinAllFields.EF.MC.FieldChoices
