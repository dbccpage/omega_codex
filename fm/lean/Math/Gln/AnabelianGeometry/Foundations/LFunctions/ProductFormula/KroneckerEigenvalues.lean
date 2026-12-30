import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Invariants
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlacesOfBoundedDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusOnCocycles.Roots
import Gln.AnabelianGeometry.Foundations.LFunctions.Duality.Part02
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.KroneckerEigenvalues
open HE HR LocalFrobenius ComapCoprimePartFixed LogarithmicDerivative
variable {l p d : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H : Subgroup (GK K)} {s : ClosureValuationSubring K}
theorem lo (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : IsOpenGaloisSubgroup₂ H) (hs : s ≠ ⊤) : fr p H s ∈ H ∧ Fr p (fr p H s) s (dg p H s) := by
  obtain ⟨_, _⟩ := InertiaSubgroupAtPlace.charP_cl hB
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have := Fact.mk hp
  have := PadicSections.G.finite_residueField_below hK s hs
  exact (InertiaSubgroupAtPlace.frobeniusDegree_spec H s (InertiaSubgroupAtPlace.ex_fr H h s)).2
theorem dif (hB : IsFunctionFieldCharPrimeToEll l p ka K) {g g' : GK K} {n} (h : Fr p g s n) (h' : Fr p g' s n) : InertAt (g * g'⁻¹) s := by
  obtain ⟨_, _⟩ := InertiaSubgroupAtPlace.charP_cl hB
  have := Fact.mk hB.1
  have := FrobeniusCongruenceExponent.cg_div (p := p) h.2 h'.2 le_rfl
  rw [Nat.sub_self] at this
  exact FrobeniusCongruenceExponent.cg_zero_iff.1 this
theorem inertAt_inv₄ (hB : IsFunctionFieldCharPrimeToEll l p ka K) {g : GK K} (h : InertAt g s) : InertAt g⁻¹ s := by
  obtain ⟨_, _⟩ := InertiaSubgroupAtPlace.charP_cl hB
  have := Fact.mk hB.1
  exact (InertiaSubgroupAtPlace.inS (p := p) s).inv_mem h
theorem fin (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : IsOpenGaloisSubgroup₂ H) (Z : ValuationSubringSet K) (n : ℕ) : {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out < n}.Finite := by
  obtain ⟨_, _⟩ := InertiaSubgroupAtPlace.charP_cl hB
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have := Fact.mk hp
  exact ((Set.finite_lt_nat n).biUnion fun k _ => ValuationActionOrbits.fin_orbits (p := p) hK H h k).subset fun o ho => Set.mem_biUnion ho.2 ⟨ho.1.1, rfl⟩
theorem ld_pp_sr_psm (B : Multiset (PadicAlgClosure₃ l)) : IsNegLogDerivative (pp B) (sr 1 (psm B)) := by
  induction B using Multiset.induction_on with
  | empty =>
    convert isNegLogDerivative_one
    · simp [pp]
    · ext; simp [sr, psm]
  | cons a B ih =>
    convert (isNegLogDerivative_expand_linear 1 le_rfl a).mul ih using 1
    · simp [pp]
    · ext j; simp only [sr, psm, map_add, PowerSeries.coeff_mk, Multiset.map_cons, Multiset.sum_cons]; split_ifs <;> ring
theorem p2 : P2 := by
  intro l p _ ka K _ _ _ hB H Z d f hH hf B B' h
  refine ⟨(ld_pp_sr_psm B').1, fun n => ?_⟩
  have F := fin hB hH Z n
  show _ ∣ _ * (∏ᶠ o ∈ {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out < n}, _) - _
  rw [finprod_mem_eq_finite_toFinset_prod _ F]
  refine ((ld_pp_sr_psm B).mul (isNegLogDerivative_prod _ _ _ fun o ho => isNegLogDerivative_expand_charpolyRev _ (lo hB hH (F.mem_toFinset.1 ho).1.1).2.1 _)).uq (ld_pp_sr_psm B') n fun j hj h1 => ?_
  have j0 : j ≠ 0 := by omega
  simp only [map_add, map_sum, sr, PowerSeries.coeff_mk, j0, ne_eq, not_false_iff, and_true, one_dvd, if_true, Nat.cast_one, one_mul, Nat.div_one]
  have := h.2 j h1
  have e : ∀ o : PlaceOrbitQuotient H, (IsPlaceOff Z o.out ∧ dg p H o.out ∣ j) ↔ o ∈ F.toFinset.filter fun o => dg p H o.out ∣ j := fun o => by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨fun h => ⟨⟨h.1, (Nat.le_of_dvd h1 h.2).trans_lt hj⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  simp only [sn, e] at this
  rw [finsum_mem_finset_eq_sum, Finset.sum_filter] at this
  rw [← eq_sub_iff_add_eq', ← this]
  refine Finset.sum_congr rfl fun o ho => ?_
  rw [AveragedTraces.hpow hf.1 (H.inv_mem (lo hB hH (F.mem_toFinset.1 ho).1.1).1)]
theorem r1 (hB : IsFunctionFieldCharPrimeToEll l p ka K) {r} (hr : Nat.card ka = p ^ r) : 1 ≤ r := by
  have := hB.2.2.1
  have : 1 < Nat.card ka := Finite.one_lt_card
  rcases r with _ | r
  · simp [hr] at this
  · omega
theorem d1 (hB : IsFunctionFieldCharPrimeToEll l p ka K) (x : P ka K) : 1 ≤ x.deg := by
  have := hB.2.2.1
  exact ((FunctionFieldLFunctionRoots.base_holds ka K hB.2.2.2.2).2.2.2.2.2.2.1 x).1
theorem p0 : P0 := by
  intro l p _ ka K _ _ _ hB r hr
  obtain ⟨_, _⟩ := InertiaSubgroupAtPlace.charP_cl hB
  have ⟨hp, _, _, _, hK⟩ := hB
  have := Fact.mk hp
  choose u hu using fun x : P ka K => RankOneTwistsMain.up1 x.1
  have ut : ∀ x, u x ≠ ⊤ := fun x => RankOneTwistsMain.nt (hu x ▸ x.2.2)
  have bo : ∀ s : ClosureValuationSubring K, below (mk ⊤ s).out = below s := fun s => by
    obtain ⟨g, -, e⟩ := (mk_eq (mk ⊤ s)).1 rfl
    rw [← e, below_act]
  refine ⟨Equiv.ofBijective (fun x => ⟨mk ⊤ (u x), IntegralDerivations.out_ne (ut x)⟩) ⟨fun x y e => Subtype.ext ?_, fun o => ?_⟩, fun x => ⟨(bo _).trans (hu x), fun s hs => ?_⟩⟩
  · rw [← hu, ← hu, ← bo, ← bo (u y)]; exact congrArg (fun o => below o.1.out) e
  · obtain ⟨x, hx⟩ := FinitelyManyRamifiedPlaces.exists_place_eq_below (ka := ka) o.2
    obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj _ _ ((hu x).trans hx)
    exact ⟨x, Subtype.ext ((mk_eq _).2 ⟨g, trivial, hg⟩)⟩
  have st : s ≠ ⊤ := RankOneTwistsMain.nt (hs ▸ x.2.2)
  have := PadicSections.G.finite_residueField_below hK s st
  have c : Nat.card (IsLocalRing.ResidueField (below s)) = p ^ (r * x.deg) := by
    rw [hs, pow_mul, ← hr]; exact ((FunctionFieldLFunctionRoots.base_holds ka K hK).2.2.2.2.2.2.1 x).2
  have e : ∀ g, FrobAt g s ↔ Fr p g s (r * x.deg) := fun g => by
    unfold FrobAt Fr; rw [c]; exact (and_iff_right (Nat.mul_pos (r1 hB hr) (d1 hB x))).symm
  refine ⟨InfinitelyManyPlacesLemmas.conj _ _ (hs.trans ((bo _).trans (hu x)).symm), le_antisymm ?_ ?_, e⟩
  · obtain ⟨g, hg⟩ := exists_frobenius_algClosure_pow_card s 1
    rw [pow_one] at hg
    exact InertiaSubgroupAtPlace.frobeniusDegree_le ⊤ s trivial ((e g).1 hg)
  · have := ValuationActionOrbits.res_le (lo (H := ⊤) hB isOpen_univ st).2
    rwa [c, Nat.pow_le_pow_iff_right hp.one_lt] at this
theorem cpc {ι R : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (A B B' : Matrix ι ι R) (h : B' * B = 1) : (B * A * B').charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]
theorem auxCountIdentity (hB : IsFunctionFieldCharPrimeToEll l p ka K) {R : Type} [CommRing R] {f : MatrixValuedFunction (GK K) R d} (hf : IsMultiplicativeOn₄ ⊤ f) {x : P ka K} (h : ∀ s, below s = x.1 → ∀ i, InertAt i s → f i = 1)
    {g g' : GK K} (a : FunctionFieldLFunctionRoots.IsFrobeniusOverPlace x g) (a' : FunctionFieldLFunctionRoots.IsFrobeniusOverPlace x g') : (f g⁻¹).charpoly = (f g'⁻¹).charpoly := by
  have ⟨hp, _, _, _, hK⟩ := hB
  have := Fintype.ofFinite ka
  obtain ⟨r, -, hr⟩ := FiniteField.card ka p
  obtain ⟨b, hb⟩ := p0 l p ka K hB r (Nat.card_eq_fintype_card.trans hr)
  obtain ⟨s, e, a⟩ := a
  obtain ⟨s', e', a'⟩ := a'
  obtain ⟨c, rfl⟩ := InfinitelyManyPlacesLemmas.conj _ _ (e.trans e'.symm)
  have := h _ e' _ (dif hB (fr_conj p c ((((hb x).2 _ e).2.2 _).1 a)) ((((hb x).2 _ e').2.2 _).1 a'))
  have m := fun a b => hf.2 a trivial b trivial
  rw [show g'⁻¹ = c * g⁻¹ * c⁻¹ * (c * g * c⁻¹ * g'⁻¹) by group, m, this, mul_one, m, m, cpc _ _ _ (by rw [← m, inv_mul_cancel, hf.1])]
theorem nz {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι (PadicAlgClosure₃ l)} (h : IsUnit A) : 0 ∉ A.charpoly.roots := fun e =>
  ((Matrix.isUnit_iff_isUnit_det A).1 h).ne_zero (by rw [Matrix.det_eq_prod_roots_charpoly]; exact Multiset.prod_eq_zero e)
theorem hu {R G : Type} [Group G] [CommRing R] {H : Subgroup G} {f : MatrixValuedFunction G R d} (hf : IsMultiplicativeOn₄ H f) {g} (hg : g ∈ H) : IsUnit (f g) :=
  IsUnit.of_mul_eq_one (f g⁻¹) (by rw [← hf.2 _ hg _ (H.inv_mem hg), mul_inv_cancel, hf.1])
theorem kr {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι (PadicAlgClosure₃ l)} {B : Matrix κ κ (PadicAlgClosure₃ l)} (h : IsUnit A) (h' : IsUnit B) :
    (A ⊗ₖ B).charpoly.roots = A.charpoly.roots.bind fun y => B.charpoly.roots.map (y * ·) := by
  refine MultisetOfRthRoots.inj (nz (Matrix.IsUnit.kronecker h h')) (fun e => ?_) fun n hn => ?_
  · simp only [Multiset.mem_bind, Multiset.mem_map, mul_eq_zero] at e
    obtain ⟨a, ha, b, hb, rfl | rfl⟩ := e
    exacts [nz h ha, nz h' hb]
  have e : ∀ n : ℕ, (A ⊗ₖ B) ^ n = (A ^ n) ⊗ₖ (B ^ n) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, Matrix.mul_kronecker_mul]
  unfold psm
  rw [← TracePowRoots.trace_pow_roots _ n hn, e, Matrix.trace_kronecker, TracePowRoots.trace_pow_roots _ n hn, TracePowRoots.trace_pow_roots _ n hn]
  simp [Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.KroneckerEigenvalues
