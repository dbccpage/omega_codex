import Gln.Functoriality.SmallRank.Statements.SerreConjecture.PrimeFieldTame
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoBigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.OpenLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.FieldTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.PrimeFieldLargePrimes
import Gln.Functoriality.SmallRank.Statements.SerreConjecture.WeightTwoLargePrimes
section
open NumberField IsDedekindDomain Filter Topology Complex
open NumberField.InfinitePlace.Completion
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.H
open OpenLevelForms

section hol
open Lo AutomorphicRepresentationsGL.Loc GT
theorem hol' (M : GT.Main) {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {φ : GT.G F → ℂ}
    (c : GT.IsCusp φ) (w : InfinitePlace F) (hw : w.IsReal) (hW : IsLowestWeightTwoAt φ w hw) :
    TotallyRealEllipticStatement.HolWeightTwoAt φ w hw := by
  obtain ⟨s, wt, z⟩ := hW
  refine ⟨s, wt, fun g => ?_⟩
  have a (h) : av (jw w hw) 0 h φ = 0 := by
    by_contra ne
    obtain ⟨s', z'⟩ := av_smoothAt_and_casimir_eq_zero s z 0 h
    rcases (M F (.inl inferInstance)).2.2.1 _ w hw 0 0 (isCusp_av c (realPlace_embeddings_continuous_and_commute.1 ⟨w, hw⟩) 0 h ne) s' (av_mul_rot 0 h)
      (fun g => by rw [z', zero_mul]) with ⟨x, p, q⟩ | ⟨k, p, q, -⟩
    · have : x = 0 := by exact_mod_cast q.symm
      linarith
    · simp at q; omega
  let f : S := ⟨fun x => φ (g * jw w hw x), sm s g⟩
  have zf : f ∈ Z 0 := fun h x => by
    simpa only [av, f, map_mul, mul_assoc, MonoidHom.id_apply, Pi.zero_apply] using congrFun (a h) (g * jw w hw x)
  have wf := W_L (W_of (f := f) (m := 2) fun θ x => by
    simpa only [f, map_mul, mul_assoc] using wt θ (g * jw w hw x))
  have := congrFun (congrArg Subtype.val (Z_wt (Z_L zf) (by simpa using wf))) 1
  rw [lie_one, lie_one]
  exact this
end hol

section centre
variable {F : Type} [Field F] [NumberField F]

def infinitePlaceIdele : (∀ w : InfinitePlace F, (w.Completion)ˣ) →* (GT.Ad F)ˣ where
  toFun a := ⟨(fun w => (a w).val, 1), (fun w => (a w)⁻¹.val, 1),
    Prod.ext (funext fun w => (a w).mul_inv) (mul_one _), Prod.ext (funext fun w => (a w).inv_mul) (mul_one _)⟩
  map_one' := Units.ext rfl
  map_mul' a b := Units.ext (Prod.ext rfl (mul_one _).symm)

theorem diag_mul {A : Type} [CommRing A] (a b : Aˣ) : GT.diag (a * b) (a * b) = GT.diag a a * GT.diag b b :=
  Units.ext (by simp [GT.diag])

theorem diag_one {A : Type} [CommRing A] : GT.diag (1 : Aˣ) 1 = 1 :=
  Units.ext (by simp [GT.diag, Matrix.one_fin_two])

theorem diag_comm {A : Type} [CommRing A] (a : Aˣ) (g : GL (Fin 2) A) : GT.diag a a * g = g * GT.diag a a :=
  Units.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GT.diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])

open scoped Classical in
theorem jInf_diag (w : InfinitePlace F) (e : w.Completion ≃+* ℝ) (a : (w.Completion)ˣ) :
    GT.jInf w e (GT.diag (Units.map (e : w.Completion →* ℝ) a) (Units.map (e : w.Completion →* ℝ) a)) =
      GT.diag (infinitePlaceIdele (Pi.mulSingle w a)) (infinitePlaceIdele (Pi.mulSingle w a)) := by
  refine Units.ext (Matrix.ext fun i j => Prod.ext (funext fun u => ?_) ?_)
  · by_cases h : u = w
    · subst h
      fin_cases i <;> fin_cases j <;> simp [GT.jInf, GT.emb, GT.diag, infinitePlaceIdele] <;>
        (show (1 : u.Completion) + (Pi.single u (e.symm (e a)) u - Pi.single u (e.symm 1) u) = a; simp)
    · fin_cases i <;> fin_cases j <;> simp [GT.jInf, GT.emb, GT.diag, infinitePlaceIdele, h] <;>
        (show (1 : u.Completion) + (Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm (e a)) u -
          Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm 1) u) = 1; simp [Pi.single_eq_of_ne h])
  · fin_cases i <;> fin_cases j <;> simp [GT.jInf, GT.emb, GT.diag, infinitePlaceIdele] <;>
      (show (1 : FiniteAdeleRing (𝓞 F) F) + (0 - 0) = 1; simp)

open scoped Classical in
theorem cen_of [IsTotallyReal F] {φ : GT.G F → ℂ}
    (hs : ∀ (w : InfinitePlace F) (hw : w.IsReal) (t : ℝˣ) g,
      φ (g * GT.jInf w (ringEquivRealOfIsReal hw) (GT.diag t t)) = φ g)
    (z : (GT.Ad F)ˣ) (hz : z.val.2 = 1) (g : GT.G F) : φ (GT.diag z z * g) = φ g := by
  let H : Submonoid (GT.Ad F)ˣ :=
    { carrier := {u | ∀ g, φ (g * GT.diag u u) = φ g}
      one_mem' := fun g => by simp [diag_one]
      mul_mem' := fun {a b} ha hb g => by rw [diag_mul, ← mul_assoc, hb, ha] }
  let a : ∀ w : InfinitePlace F, (w.Completion)ˣ := fun w =>
    Units.map (((Pi.evalRingHom _ w).comp (RingHom.fst _ _) : GT.Ad F →+* w.Completion) : GT.Ad F →* w.Completion) z
  have e : z = infinitePlaceIdele a := Units.ext (Prod.ext (funext fun w => rfl) hz)
  have m : z ∈ H := by
    rw [e, ← Finset.univ_prod_mulSingle a, map_prod]
    refine Submonoid.prod_mem _ fun w _ g => ?_
    have hw := IsTotallyReal.isReal w
    rw [← jInf_diag w (ringEquivRealOfIsReal hw) (a w)]
    exact hs w hw _ g
  rw [diag_comm]
  exact m g
end centre

section galois
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {p : ℕ}

theorem odd_of [Fact p.Prime] (g : AlgebraicClosure F ≃ₐ[F] L) {r : Gal(L/F) →* GL (Fin 2) (ZMod p)} (h : SerreModularityOrdinary.OddDet r) :
    TotOdd (pb g r) := fun φ c hc => by
  refine h (φ.comp (g.symm : L →+* AlgebraicClosure F)) (cg g c) (RingHom.ext fun x => ?_)
  have := DFunLike.congr_fun hc (g.symm x)
  simpa [cg_apply] using this

theorem tame_of [Fact p.Prime] (g : AlgebraicClosure F ≃ₐ[F] L) {r : Gal(L/F) →* GL (Fin 2) (ZMod p)}
    {v : HeightOneSpectrum (𝓞 F)}
    (h : (∀ (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver v.asIdeal],
        Nat.Coprime (Nat.card ((P.inertia Gal(L/F)).map r)) p) ∨
      (Ideal.absNorm v.asIdeal : ZMod p) = 1 ∨ (Ideal.absNorm v.asIdeal : ZMod p) = -1) :
    TameAt (pb g r) v := by
  rcases h with h | h
  · refine .inl ⟨ordCompl[p] (Nat.card (GL (Fin 2) (ZMod p))),
      Nat.not_dvd_ordCompl Fact.out Nat.card_pos.ne', fun P hP hl σ hσ => ?_⟩
    have : (tI g P).IsPrime := Ideal.comap_isPrime _ _
    have := tI_liesOver g hl
    have hc := h (tI g P)
    have m : r (cg g σ) ∈ ((tI g P).inertia Gal(L/F)).map r :=
      ⟨cg g σ, fun y => cg_smul_sub_mem_tI g hσ y, rfl⟩
    have d2 : Nat.card (((tI g P).inertia Gal(L/F)).map r) ∣ ordCompl[p] (Nat.card (GL (Fin 2) (ZMod p))) := by
      have := Subgroup.card_subgroup_dvd_card (((tI g P).inertia Gal(L/F)).map r)
      rw [← Nat.ordProj_mul_ordCompl_eq_self (Nat.card (GL (Fin 2) (ZMod p))) p] at this
      exact (Nat.Coprime.pow_right _ hc).dvd_of_dvd_mul_left this
    exact orderOf_dvd_iff_pow_eq_one.1 ((Subgroup.orderOf_dvd_natCard _ m).trans d2)
  · refine .inr ?_
    show (Ideal.absNorm v.asIdeal : ZMod p) ^ 2 = 1
    rcases h with h | h <;> simp [h]
end galois

theorem serreAny_transfer (hG : GT.Main) (h : TotallyRealModularity.SerreAny) : SerreModularityOrdinary.SerreAny := by
  intro F L _ _ _ _ _ _ p _ h7 r big odd tame ι
  let g : AlgebraicClosure F ≃ₐ[F] L := IsAlgClosure.equiv F (AlgebraicClosure F) L
  obtain ⟨φ, ⟨c, w, o⟩, ev⟩ := h F p (pb g r) ι h7 ⟨isOpen_ker_pb g big.1, fun s hs => mem_range_pb_of_mem_range g r (big.2 s hs)⟩
    (odd_of g odd) (fun v hv => tame_of g (tame v hv))
  have hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v := ev.mono fun v ⟨c, h, _⟩ => h.1
  refine ⟨φ, ⟨c, fun z hz g => cen_of (fun u hu' => (w u hu').2) z hz g, level_open c.cont o hu,
    fun u hu' => hol' hG c u hu' (w u hu').1⟩, ev.mono fun v ⟨a, he, hc⟩ => ⟨a, he.1, he.2, fun Φ => ?_⟩⟩
  have h1 := hc (frT g.symm Φ)
  have e1 : pb g r (frT g.symm Φ).σ = r Φ.σ := by
    show r (cg g (cg g.symm Φ.σ)) = _
    rw [cg_symm']
  rw [e1] at h1
  exact ⟨(((r (Φ.σ : Gal(L/F))).val.trace.val : ℕ) : ℤ), by simp, by simpa using h1⟩
end TotallyRealModularity.H
end
end
section
open NumberField IsDedekindDomain Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.H
open OpenLevelForms

theorem cyclo_big {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsAlgClosure F L]
    {p : ℕ} [Fact p.Prime] (h : SerreModularityOrdinary.CycloBig F L p) : 8 < Module.finrank F (CyclotomicField p F) := by
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F L := IsAlgClosure.isAlgebraic
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have : IsCyclotomicExtension {p} F (IntermediateField.adjoin F {ζ : L | ζ ^ p = 1}) := by
    have e : {ζ : L | ζ ^ p = 1} = {b : L | ∃ n : ℕ, n ∈ ({p} : Set ℕ) ∧ n ≠ 0 ∧ b ^ n = 1} := by
      ext x; simp [hp]
    rw [e]
    exact IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot {p} F L
      (fun n hn hn0 => by
        obtain rfl : n = p := hn
        exact HasEnoughRootsOfUnity.exists_primitiveRoot L n)
  have e := (IsCyclotomicExtension.algEquiv {p} F (IntermediateField.adjoin F {ζ : L | ζ ^ p = 1})
    (CyclotomicField p F))
  rw [← e.toLinearEquiv.finrank_eq]
  exact h

theorem serreAll_transfer (hG : GT.Main) (h : TotallyRealModularity.SerreAll) : SerreModularityOrdinary.SerreAll := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  intro F L _ _ _ _ _ _ p _ hC hz r big odd ι
  let g : AlgebraicClosure F ≃ₐ[F] L := IsAlgClosure.equiv F (AlgebraicClosure F) L
  obtain ⟨φ, ⟨c, w, o⟩, ev⟩ := h F p (pb g r) ι hC (cyclo_big (L := L) hz)
    ⟨isOpen_ker_pb g big.1, fun s hs => mem_range_pb_of_mem_range g r (big.2 s hs)⟩ (odd_of g odd)
  have hu : ∀ᶠ v in cofinite, TotallyRealEllipticStatement.UnramifiedAt φ v := ev.mono fun v ⟨c, h, _⟩ => h.1
  refine ⟨φ, ⟨c, fun z hz g => cen_of (fun u hu' => (w u hu').2) z hz g, level_open c.cont o hu,
    fun u hu' => hol' hG c u hu' (w u hu').1⟩, ev.mono fun v ⟨a, he, hc⟩ => ⟨a, he.1, he.2, fun Φ => ?_⟩⟩
  have h1 := hc (frT g.symm Φ)
  have e1 : pb g r (frT g.symm Φ).σ = r Φ.σ := by
    show r (cg g (cg g.symm Φ.σ)) = _
    rw [cg_symm']
  rw [e1] at h1
  exact ⟨(((r (Φ.σ : Gal(L/F))).val.trace.val : ℕ) : ℤ), by simp, by simpa using h1⟩
end TotallyRealModularity.H
end
end
