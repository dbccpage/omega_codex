import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.BrauerDataLemmas
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l}

namespace GaloisDescentBrauerData
variable (b : GaloisDescentBrauerData l n L Lp ι r μ)

def Φ (i : b.I) : G → ℂ := th ι (hf n) r * subgroupExtendByZero₃ fun g : Gal (b.E i) => ((b.c i g : ℂˣ) : ℂ)
def Ψ (i : b.I) : G → ℂ := induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i))

lemma Gal_le (i : b.I) : Gal (b.E i) ≤ Gal L := Gal_anti (b.le i)

lemma res_cls (rep : IsRep (Gal L) r) (i : b.I) :
    ∀ u ∈ Gal (b.E i), ∀ g, restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i) (u⁻¹ * g * u) = restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i) g := fun u hu g => by
  by_cases hg : g ∈ Gal (b.E i)
  · have h2 : u⁻¹ * g * u ∈ Gal (b.E i) := mul_mem (mul_mem (inv_mem hu) hg) hu
    rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem h2]
    simp only [inv_one, one_mul, mul_one, Φ, Pi.mul_apply]
    rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ h2, th_conj rep _ (b.Gal_le i hu) (b.Gal_le i hg)]
    congr 2
    have e : (⟨u⁻¹ * g * u, h2⟩ : Gal (b.E i)) = ((⟨u, hu⟩ : Gal (b.E i))⁻¹ * ⟨g, hg⟩) * ⟨u, hu⟩ := rfl
    rw [e, map_mul, map_mul, map_inv, mul_comm (b.c i ⟨u, hu⟩)⁻¹, inv_mul_cancel_right]
  · have h2 : u⁻¹ * g * u ∉ Gal (b.E i) := fun e => hg (by
      have := mul_mem (mul_mem hu e) (inv_mem hu)
      simpa [mul_assoc] using this)
    rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem h2]

lemma term (rep : IsRep (Gal L) r) (i : b.I) (g x : Gal L) :
    restrictConjCharacter (Gal (b.E i)) 1 (b.Φ i) ((x⁻¹ * g * x : Gal L) : G) =
      th ι (hf n) r g * DworkFamily.BrauerGaloisStep.tt (b.H i) (b.χ i) (b.q g) (b.q x) := by
  have eq : b.q (x⁻¹ * g * x) = (b.q x)⁻¹ * b.q g * b.q x := by simp
  by_cases m : ((x⁻¹ * g * x : Gal L) : G) ∈ Gal (b.E i)
  · have m' := (b.sub i _).1 m
    rw [eq] at m'
    rw [restrictConjCharacter_of_mem m, DworkFamily.BrauerGaloisStep.tt, dif_pos m']
    simp only [inv_one, one_mul, mul_one, Φ, Pi.mul_apply]
    rw [subgroupExtendByZero_of_mem₂ _ m, b.cc i ⟨_, m⟩ (x⁻¹ * g * x) ⟨_, m'⟩ rfl eq]
    congr 1
    exact th_conj rep _ x.2 g.2
  · have m' : (b.q x)⁻¹ * b.q g * b.q x ∉ b.H i := fun a => m ((b.sub i _).2 (eq ▸ a))
    rw [restrictConjCharacter_of_not_mem m, DworkFamily.BrauerGaloisStep.tt, dif_neg m', mul_zero]

lemma psi_eq (rep : IsRep (Gal L) r) (i : b.I) (g : Gal L) :
    b.Ψ i g = th ι (hf n) r g * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) := by
  have := fin_q (q := b.q) (H := b.H i) (E := b.E i) (b.sub i)
  rw [Ψ, induceCharacter, subgroupExtendByZero_of_mem₂ _ g.2, ← sum_tt b.sur (b.sub i), mul_finsum]
  exact finsum_congr fun x => b.term rep i g x.out

lemma finiteLevel_brauerCharacter [NumberField (Lp ⊔ L : Fld)] (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := b.Gal_le i g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma match_brauerSummand [NumberField (Lp ⊔ L : Fld)] (hA : MtA) (hI : MtI) (rep : IsRep (Gal L) r) (i : b.I) : MatchesAlmostEverywhere₂ (b.A i) (b.Ψ i) := by
  have u : (b.f i).Unitary := (b.au i).conjSelfDual₂.1
  have m1 := matches_of_attached b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (b.finiteLevel_brauerCharacter i) (b.art i)).2.2
  have e : twI (b.η i) {cf (b.f i) b.pos} = {cf ((b.f i).tw (b.η i)) b.pos} := by simp [twI]
  rw [e] at m2
  exact hI _ _ (b.le i) (b.A i) _ (b.Φ i) (b.res_cls rep i) m2 (b.un i) (b.wai i)

def θ₁ : G → ℂ := ∑ i, (b.m i).toNat • b.Ψ i
def θ₂ : G → ℂ := ∑ i, (-b.m i).toNat • b.Ψ i

lemma m_sub (i : b.I) : ((b.m i).toNat : ℂ) - ((-b.m i).toNat : ℂ) = (b.m i : ℂ) := by
  have := Int.toNat_sub_toNat_neg (b.m i)
  exact_mod_cast this

lemma th_diff (rep : IsRep (Gal L) r) (g : G) (hg : g ∈ Gal L) : th ι (hf n) r g = b.θ₁ g - b.θ₂ g := by
  have e : b.θ₁ g - b.θ₂ g = ∑ i, (b.m i : ℂ) * b.Ψ i g := by
    simp only [θ₁, θ₂, Finset.sum_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul, ← Finset.sum_sub_distrib, ← sub_mul, m_sub]
  rw [e]
  have e2 : ∀ i, (b.m i : ℂ) * b.Ψ i g = th ι (hf n) r g * ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q ⟨g, hg⟩)) := fun i => by
    have := b.psi_eq rep i ⟨g, hg⟩
    simp only at this
    rw [this]; ring
  simp only [e2, ← Finset.mul_sum, b.bra, mul_one]

lemma sum_mul_innerProduct_eq_one : ∑ i, ∑ j, (b.m i : ℂ) * b.m j * b.ip i j = 1 := by
  have := Fintype.ofFinite b.Γ
  have c0 : (Fintype.card b.Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ γ : b.Γ, (∑ i, (b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) *
      (∑ j, (b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) = 1 := fun γ => by rw [b.bra, b.bra, one_mul]
  have e : ∀ i j, (b.m i : ℂ) * b.m j * b.ip i j = (Fintype.card b.Γ : ℂ)⁻¹ * ∑ γ : b.Γ,
      ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) * ((b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) := fun i j => by
    have t : ∑ γ : b.Γ, ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) * ((b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) =
        (b.m i : ℂ) * b.m j * ∑ γ : b.Γ, SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun γ _ => by ring
    rw [ip, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, t]
    ring
  simp only [e, ← Finset.mul_sum]
  have t2 : ∑ i, ∑ j, ∑ γ : b.Γ, ((b.m i : ℂ) * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) γ) *
      ((b.m j : ℂ) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) γ⁻¹) = Fintype.card b.Γ := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun γ _ => (Finset.sum_mul_sum _ _ _ _).symm]
    simp only [key]
    simp
  rw [t2, inv_mul_cancel₀ c0]

lemma innerProduct_relation_of_eq (hp : ∀ i j, (ipI (b.A i) (b.A j) : ℂ) = b.ip i j) :
    ipI b.X b.X + ipI b.Y b.Y + 0 = ipI b.X b.Y + ipI b.Y b.X + 1 := by
  have e : ∀ p q : b.I → ℕ, ((ipI (∑ i, p i • b.A i) (∑ j, q j • b.A j) : ℕ) : ℂ) =
      ∑ i, ∑ j, (p i : ℂ) * q j * b.ip i j := fun p q => by
    rw [isobaricInner_sum_nsmul]
    push_cast
    simp only [hp]
  have c : ((ipI b.X b.X + ipI b.Y b.Y + 0 : ℕ) : ℂ) = ((ipI b.X b.Y + ipI b.Y b.X + 1 : ℕ) : ℂ) := by
    push_cast
    simp only [X, Y, e]
    have x := b.sum_mul_innerProduct_eq_one
    simp only [← b.m_sub] at x
    have y : ∑ i, ∑ j, (((b.m i).toNat : ℂ) - ((-b.m i).toNat : ℂ)) * (((b.m j).toNat : ℂ) - ((-b.m j).toNat : ℂ)) * b.ip i j =
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j + ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j -
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j - ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [y] at x
    linear_combination x
  exact_mod_cast c

end GaloisDescentBrauerData
end DworkFamily.X.AttachedPairOverSubgroup
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

lemma th_pol (h : GaloisDescentHypotheses l n L Lp ι r μ π') {c g : G} (hc : GreenbergWilesCohomology.Conj c) (hg : g ∈ Gal L) :
    th ι (hf n) r g⁻¹ = th ι (hf n) r (c * g * c⁻¹) := by
  have p := h.pol c (conj_mem hc) (h.fd.1.cx c hc) g hg
  obtain ⟨k, hk⟩ := h.odd
  have e1 : hf n = (k : ℤ) := by
    show (((n - 1) / 2 : ℕ) : ℤ) = k
    congr 1
    omega
  have e2 : n - 1 = 2 * k := by omega
  have e3 : eps l (c * g * c⁻¹) = eps l g := by
    rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, eps_inv, mul_comm (eps l c), mul_assoc, mul_inv_cancel₀ (BrauerGaloisStep.eps_ne c), mul_one]
  rw [th, th, e1, e3, ← p, e2, eps_inv, zpow_natCast, zpow_natCast]
  congr 1
  have E := pow_ne_zero k (BrauerGaloisStep.eps_ne (l := l) g)
  rw [two_mul, pow_add, inv_pow]
  field_simp

lemma conjSelfDual_of_match (hA : MtA) (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : GaloisDescentHypotheses l n L Lp ι r μ π') {π : Cusp L (Fin n)} (hn : 0 < n) (u : π.Unitary) (m : MatchesAlmostEverywhere₂ {cf π hn} (th ι (hf n) r)) : IsUnitaryConjSelfDual π := by
  obtain ⟨cm, -⟩ := fc L h.fd
  refine ⟨u, cm, ?_⟩
  obtain ⟨c, hc⟩ := ex_conj
  set σ := (IsCMField.complexConj L).toRingEquiv with hσ
  obtain ⟨-, -, -, -, -, du, -, -, -, cj, -⟩ := hA L {cf π hn} 0 (th ι (hf n) r) 0 m
  have mc := cj c σ fun a => cc_eq hc a
  have md : MatchesAlmostEverywhere₂ (dualI {cf π hn}) fun g => th ι (hf n) r (c * g * c⁻¹) :=
    SolubleTowers.InductionMatching.matchesAlmostEverywhere_congr du fun g hg => (th_pol h hc hg).symm
  obtain ⟨-, -, uq, -⟩ := hA L _ _ _ 0 mc
  have e := uq md
  simp only [BaseChangeAndInduction.cjI, dualI, Multiset.map_singleton, Multiset.singleton_inj] at e
  have := congrArg (fun x : CF L => x.1) e
  simpa [cf] using this

lemma ex_pi (hA : MtA) (hI : MtI) (pr : MackeyPoleCountRegular) (h : GaloisDescentHypotheses l n L Lp ι r μ π') (b : GaloisDescentBrauerData l n L Lp ι r μ) :
    ∃ π : Cusp L (Fin n), b.X = b.Y + {cf π b.pos} := by
  have rep := h.rep
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.match_brauerSummand hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.match_brauerSummand hA hI rep) _
  have rX := (hA L b.X 0 b.θ₁ 0 mX).2.1
  have rY := (hA L b.Y 0 b.θ₂ 0 mY).2.1
  have t : th ι (hf n) r 1 = n := by
    simp [th, gen_one' rep, LocalLiftingRing.B.eps_one]
  have d := b.th_diff rep 1 (one_mem _)
  have c : (rank b.X : ℂ) - rank b.Y = n := by rw [rX, rY, ← d, t]
  obtain ⟨ρ, e | e⟩ := CMBaseChange.exists_eq_add_singleton_of_innerProduct b.X b.Y 0 1 (b.innerProduct_relation_of_eq (pr l n L Lp ι r μ π' h b)) (by norm_num)
  · have e' : rank b.X = rank b.Y + ρ.rk := by rw [e, rank_add]; simp [rank]
    have hr : ρ.rk = n := by
      rw [e'] at c
      push_cast at c
      have : (ρ.rk : ℂ) = n := by linear_combination c
      exact_mod_cast this
    rcases ρ with ⟨⟨m, f⟩, hm⟩
    have hr' : m = n := hr
    subst hr'
    exact ⟨f, e⟩
  · exfalso
    have e' : rank b.Y = rank b.X + ρ.rk := by rw [e, rank_add]; simp [rank]
    rw [e'] at c
    push_cast at c
    have : ((ρ.rk + n : ℕ) : ℂ) = 0 := by push_cast; linear_combination -c
    have h0 : ρ.rk + n = 0 := Nat.cast_eq_zero.1 this
    have h1 := b.pos
    omega

lemma inf_mu {K : Fld} [NumberField K] {π : Cusp K (Fin n)} (a : InfMu ι μ π) (ψ : Qb →+* ℂ) :
    π.inf (rsC K ψ) = (μ (ι.symm.toRingHom.comp ψ)).map fun a : ℤ => ((n : ℂ) - 1) / 2 - (a : ℂ) := by
  have e : ι.toRingHom.comp (ι.symm.toRingHom.comp ψ) = ψ := RingHom.ext fun x => by simp
  have := a (ι.symm.toRingHom.comp ψ)
  rwa [e] at this

lemma ex_psi {K : Fld} [NumberField K] (τ : K →+* ℂ) : ∃ ψ : Qb →+* ℂ, rsC K ψ = τ := by
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
  exact ⟨ψ, RingHom.ext fun x => by simpa using hψ x⟩

lemma ex_s (ψ ψ' : Qb →+* ℂ) : ∃ s : G, ∀ x, ψ (s x) = ψ' x := by
  have hr : ∀ x, ∃ y, ψ y = ψ' x := fun x => by
    have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hs : ((minpoly ℚ x).map (algebraMap ℚ Qb)).Splits := IsAlgClosed.splits _
    have h0 : (minpoly ℚ x).map (algebraMap ℚ Qb) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hx)
    have e : ψ.comp (algebraMap ℚ Qb) = ψ'.comp (algebraMap ℚ Qb) := Subsingleton.elim _ _
    have root : (((minpoly ℚ x).map (algebraMap ℚ Qb)).map ψ).IsRoot (ψ' x) := by
      rw [Polynomial.map_map, e, ← Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map_apply,
        Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]
    exact hs.mem_range_of_isRoot h0 root
  choose t ht using hr
  let s₀ : Qb →+* Qb :=
    { toFun := t
      map_one' := ψ.injective (by rw [ht]; simp)
      map_mul' := fun a b => ψ.injective (by simp [ht])
      map_zero' := ψ.injective (by rw [ht]; simp)
      map_add' := fun a b => ψ.injective (by simp [ht]) }
  let s₁ : Qb →ₐ[ℚ] Qb := s₀.toRatAlgHom
  exact ⟨AlgEquiv.ofBijective s₁ (Algebra.IsAlgebraic.algHom_bijective s₁), ht⟩

lemma nrm (h : GaloisDescentHypotheses l n L Lp ι r μ π') {g x : G} (hg : g ∈ Gal L) (hx : x ∈ Gal (Lp ⊔ L : Fld)) :
    g * x * g⁻¹ ∈ Gal (Lp ⊔ L : Fld) :=
  mem_Gal_sup.2 ⟨h.gal.2 g (Gal_anti inf_le_left hg) x (mem_Gal_sup.1 hx).1,
    mul_mem (mul_mem hg (mem_Gal_sup.1 hx).2) (inv_mem hg)⟩

lemma stab (h : GaloisDescentHypotheses l n L Lp ι r μ π') {s : G} (hs : s ∈ Gal L) {a : Qb} (ha : a ∈ (Lp ⊔ L : Fld)) :
    s a ∈ (Lp ⊔ L : Fld) := by
  have e : IntermediateField.fixedField (Gal (Lp ⊔ L : Fld)) = (Lp ⊔ L : Fld) :=
    InfiniteGalois.fixedField_fixingSubgroup _
  rw [← e]
  refine (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => ?_
  have m := mem_Gal.1 (nrm h (inv_mem hs) hf) a ha
  have e2 : ∀ y, s (s⁻¹ y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  rw [inv_inv, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at m
  have := congrArg s m
  rwa [e2] at this

lemma conj_eq_self_of_mem_gal (hA : MtA) (h : GaloisDescentHypotheses l n L Lp ι r μ π') (pos : 0 < n) {s : G} (hs : s ∈ Gal L)
    (σ : (Lp ⊔ L : Fld) ≃+* (Lp ⊔ L : Fld)) (hσ : ∀ a, (σ a : Qb) = s a) : π'.cj σ = π' := by
  have rep := h.rep
  have m := matches_of_attached pos h.au.conjSelfDual₂.1 h.au.att
  obtain ⟨-, -, -, -, -, -, -, -, -, cj, -⟩ := hA _ {cf π' pos} 0 (th ι (hf n) r) 0 m
  have hLL : Gal (Lp ⊔ L : Fld) ≤ Gal L := Gal_anti le_sup_right
  have md : MatchesAlmostEverywhere₂ (BaseChangeAndInduction.cjI σ {cf π' pos}) (th ι (hf n) r) := SolubleTowers.InductionMatching.matchesAlmostEverywhere_congr (cj s σ hσ) fun g hg => by
    have := th_conj rep (hf n) (ι := ι) (inv_mem hs) (hLL hg)
    rw [inv_inv] at this
    exact this.symm
  obtain ⟨-, -, uq, -⟩ := hA _ _ _ _ 0 md
  have e := uq m
  simp only [BaseChangeAndInduction.cjI, Multiset.map_singleton, Multiset.singleton_inj] at e
  have := congrArg (fun x : CF (Lp ⊔ L : Fld) => x.1) e
  simpa [cf] using this

lemma inf_inv (wo : T.WtOps) (hA : MtA) (h : GaloisDescentHypotheses l n L Lp ι r μ π') (pos : 0 < n) {ψ ψ' : Qb →+* ℂ}
    (e : rsC L ψ = rsC L ψ') : π'.inf (rsC (Lp ⊔ L : Fld) ψ') = π'.inf (rsC (Lp ⊔ L : Fld) ψ) := by
  obtain ⟨s, hs⟩ := ex_s ψ ψ'
  have sL : s ∈ Gal L := mem_Gal.2 fun a ha => ψ.injective (by
    rw [hs]
    exact (RingHom.congr_fun e ⟨a, ha⟩).symm)
  have e1 : ∀ y, s (s⁻¹ y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  have e2 : ∀ y, s⁻¹ (s y) = y := fun y => by
    rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
  let σ : (Lp ⊔ L : Fld) ≃+* (Lp ⊔ L : Fld) :=
    { toFun := fun a => ⟨s a, stab h sL a.2⟩
      invFun := fun a => ⟨s⁻¹ a, stab h (inv_mem sL) a.2⟩
      left_inv := fun a => Subtype.ext (e2 _)
      right_inv := fun a => Subtype.ext (e1 _)
      map_mul' := fun a b => Subtype.ext (map_mul s _ _)
      map_add' := fun a b => Subtype.ext (map_add s _ _) }
  have c := conj_eq_self_of_mem_gal hA h pos sL σ fun _ => rfl
  obtain ⟨w, -⟩ := wo (Lp ⊔ L : Fld) n π'
  have w0 := (w (rsC _ ψ)).2.2.2.2.2 σ
  rw [c] at w0
  have e' : (rsC (Lp ⊔ L : Fld) ψ).comp σ.toRingHom = rsC _ ψ' := RingHom.ext fun a => hs a
  rw [e'] at w0
  rw [(w _).1, (w _).1, w0]

lemma inf_of (wo : T.WtOps) (hA : MtA) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : GaloisDescentHypotheses l n L Lp ι r μ π') (b : GaloisDescentBrauerData l n L Lp ι r μ) {π : Cusp L (Fin n)} (hX : b.X = b.Y + {cf π b.pos})
    (ψ : Qb →+* ℂ) : π.inf (rsC L ψ) = π'.inf (rsC (Lp ⊔ L : Fld) ψ) := by
  obtain ⟨cm, -⟩ := fc L h.fd
  have ai : ∀ i, ∃ d : ℕ, isobaricInfinitesimalCharacter (b.A i) (rsC L ψ) = d • π'.inf (rsC (Lp ⊔ L : Fld) ψ) := fun i => by
    obtain ⟨ci, -⟩ := fc (b.E i) (b.fd i)
    have fu := (b.au i).conjSelfDual₂.1
    have T := tw _ n (b.f i) (b.c i) (b.η i) b.pos fu (b.finiteLevel_brauerCharacter i) (b.art i)
    have un : AutomorphicTensorProduct.Unit {cf ((b.f i).tw (b.η i)) b.pos} := fun x m => by
      rw [Multiset.mem_singleton.1 m]; exact T.1
    rw [inf L (b.E i) (b.le i) (b.A i) _ (b.un i) un (b.wai i) (rsC L ψ)]
    refine ⟨_, (Finset.sum_congr rfl fun φ' hφ' => ?_).trans (Finset.sum_const _)⟩
    have : isobaricInfinitesimalCharacter {cf ((b.f i).tw (b.η i)) b.pos} φ' = ((b.f i).tw (b.η i)).inf φ' := by simp [isobaricInfinitesimalCharacter]
    rw [this, T.2.1 φ']
    obtain ⟨ψ', rfl⟩ := ex_psi φ'
    have eL : rsC L ψ = rsC L ψ' := (Finset.mem_filter.1 hφ').2.symm.trans (RingHom.ext fun x => rfl)
    rw [inf_mu (b.au i).inf ψ', ← inf_mu h.au.inf ψ', inf_inv wo hA h b.pos eL]
  choose d hd using ai
  generalize hM : π'.inf (rsC (Lp ⊔ L : Fld) ψ) = M at hd ⊢
  have eX : isobaricInfinitesimalCharacter b.X (rsC L ψ) = (∑ i, (b.m i).toNat * d i) • M := by
    rw [GaloisDescentBrauerData.X, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have eY : isobaricInfinitesimalCharacter b.Y (rsC L ψ) = (∑ i, (-b.m i).toNat * d i) • M := by
    rw [GaloisDescentBrauerData.Y, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have e : isobaricInfinitesimalCharacter b.X (rsC L ψ) = isobaricInfinitesimalCharacter b.Y (rsC L ψ) + π.inf (rsC L ψ) := by
    have e1 : isobaricInfinitesimalCharacter b.X (rsC L ψ) = infinityTypeAddHom (rsC L ψ) (b.Y + {cf π b.pos}) := by rw [← hX]; rfl
    rw [e1, map_add]
    have e2 : infinityTypeAddHom (rsC L ψ) {cf π b.pos} = π.inf (rsC L ψ) := by
      show BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf π b.pos} : Isob L) (rsC L ψ) = _
      simp [isobaricInfinitesimalCharacter]
    rw [e2]; rfl
  rw [eX, eY] at e
  set a := ∑ i, (b.m i).toNat * d i
  set a' := ∑ i, (-b.m i).toNat * d i
  have cS : Multiset.card M = n := by
    obtain ⟨w, -⟩ := wo (Lp ⊔ L : Fld) n π'
    obtain ⟨w1, w2, -⟩ := w (rsC (Lp ⊔ L : Fld) ψ)
    rw [← hM, w1, pz, Multiset.card_map, w2]
  have cT : Multiset.card (π.inf (rsC L ψ)) = n := by
    obtain ⟨w, -⟩ := wo L n π
    obtain ⟨w1, w2, -⟩ := w (rsC L ψ)
    rw [w1, pz, Multiset.card_map, w2]
  have c := congrArg Multiset.card e
  simp only [Multiset.card_add, Multiset.card_nsmul, cS, cT] at c
  have a1 : a = a' + 1 := Nat.eq_of_mul_eq_mul_right b.pos (by rw [c]; ring)
  rw [a1, add_nsmul, one_nsmul] at e
  exact (add_left_cancel e).symm

lemma mem_X {b : GaloisDescentBrauerData l n L Lp ι r μ} {a : CF L} (m : a ∈ b.X) : ∃ i, a ∈ b.A i := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 m
  exact ⟨i, Multiset.mem_of_mem_nsmul hi⟩

theorem main (wo : T.WtOps) (hA : MtA) (hI : MtI) (pr : MackeyPoleCountRegular) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar) (lo : K.Lo)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : GaloisDescentHypotheses l n L Lp ι r μ π') (b : GaloisDescentBrauerData l n L Lp ι r μ) : ∃ π : Cusp L (Fin n), IsAutomorphicOfWeight l n L ι r μ π := by
  have rep := h.rep
  obtain ⟨π, hX⟩ := ex_pi hA hI pr h b
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.match_brauerSummand hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.match_brauerSummand hA hI rep) _
  have mem : cf π b.pos ∈ b.X := by rw [hX]; simp
  have u : π.Unitary := mX.1 _ mem
  have m3 : MatchesAlmostEverywhere₂ (b.Y + {cf π b.pos}) (b.θ₂ + (b.θ₁ - b.θ₂)) := by
    rw [← hX, add_sub_cancel]; exact mX
  have m4 := SolubleTowers.InductionMatching.matchesAlmostEverywhere_of_add mY m3
  have m5 : MatchesAlmostEverywhere₂ {cf π b.pos} (th ι (hf n) r) := SolubleTowers.InductionMatching.matchesAlmostEverywhere_congr m4 fun g hg => b.th_diff rep g hg
  have conjSelfDual₂ := conjSelfDual_of_match hA fc h b.pos u m5
  obtain ⟨B₀, hB₀⟩ := h.unr
  have lo1 := fun P => lo n L π P b.pos h.fd u
  obtain ⟨B₁, hB₁⟩ := (lo1 ⊥).2.2.1
  have att : IsAttachedIntegerExponent π ι (hf n) r := attached_of_matches b.pos rep hB₀ hB₁ m5
  have ip := inf_of wo hA tw inf fc h b hX
  have ra : π.IsRegularAlgebraic := (wo L n π).2.2.2.1.2 fun τ => by
    obtain ⟨ψ, rfl⟩ := ex_psi τ
    obtain ⟨M, nd, e⟩ := (wo (Lp ⊔ L : Fld) n π').2.2.2.1.1 h.au.ra (rsC _ ψ)
    exact ⟨M, nd, (ip ψ).trans e⟩
  exact ⟨π, ⟨conjSelfDual₂, ra, fun j => (ip _).trans (h.au.inf j), att⟩⟩

end DworkFamily.X.AttachedPairOverSubgroup
end
end
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.X.AttachedPairOverSubgroup
open AutomorphicRepresentationsGL hiding WBC
open LocalLiftingRing (HodgeTateWeightFamily)
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {μ : HodgeTateWeightFamily l} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

theorem ex_i (nd : NilpotentDescentRegular) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : GaloisDescentHypotheses l n L Lp ι r μ π') (pos : 0 < n)
    {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (χ : H →* ℂˣ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)) (c : Gal E →* ℂˣ) (η : Hecke E) (A : Isob L),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ Fd E ∧ IsAutomorphicOfWeight l n E ι r μ f ∧
      (∀ (g : Gal E) (g' : Gal L) (x : H), (g : G) = g' → q g' = x → c g = χ x) ∧ AutomorphicRepresentationsGL.IsArt c η ∧ AutomorphicTensorProduct.Unit A ∧
      IsWeakAutomorphicInduction le {cf (f.tw η) pos} A := by
  let Hh : Subgroup G := (H.comap q).map (Gal L).subtype
  have memH : ∀ g : Gal L, (g : G) ∈ Hh ↔ q g ∈ H := fun g => by
    constructor
    · rintro ⟨y, hy, e⟩
      have : y = g := Subtype.ext e
      exact this ▸ hy
    · exact fun m => ⟨g, m, rfl⟩
  have hHL : Hh ≤ Gal L := fun g ⟨y, _, e⟩ => e ▸ y.2
  have hLL : Gal (Lp ⊔ L : Fld) ≤ Gal L := Gal_anti le_sup_right
  have hN : Gal (Lp ⊔ L : Fld) ≤ Hh := fun g hg => by
    have e : q ⟨g, hLL hg⟩ = 1 := (ker _).2 hg
    exact (memH ⟨g, hLL hg⟩).2 (e ▸ one_mem _)
  let E : Fld := IntermediateField.fixedField Hh
  have eE : Gal E = Hh := gal_fix hN
  have le : L ≤ E := le_of_Gal (by rw [eE]; exact hHL)
  have le2 : E ≤ Lp ⊔ L := le_of_Gal (by rw [eE]; exact hN)
  have fE : FiniteDimensional ℚ E := fd_le le2
  have nf : NumberField E := { to_finiteDimensional := fE }
  have sub : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H := fun g => by rw [eE]; exact memH g
  have hEL : Gal E ≤ Gal L := Gal_anti le
  let φ : Gal E →* H := MonoidHom.mk' (fun g => ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩) fun a b => by
    apply Subtype.ext
    show q (⟨a, hEL a.2⟩ * ⟨b, hEL b.2⟩) = q _ * q _
    rw [map_mul]
  have hφ : Function.Surjective φ := fun x => by
    obtain ⟨z, hz⟩ := sur x
    exact ⟨⟨z, (sub z).2 (hz ▸ x.2)⟩, Subtype.ext hz⟩
  have hK : (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E) = φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    constructor
    · exact fun m => Subtype.ext ((ker _).2 m)
    · exact fun m => (ker ⟨g, hEL g.2⟩).1 (congrArg Subtype.val m)
  have cond : ∃ _ : ((Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)).Normal,
      Group.IsNilpotent (Gal E ⧸ (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal E)) := by
    rw [hK]
    exact ⟨inferInstance, Group.nilpotent_of_surjective
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.surjective⟩
  obtain ⟨f, au, -⟩ := nd l n L Lp E ι r μ π' h.odd h.one h.fd h.tr h.gal h.ram h.rep h.pol h.irr h.unr le le2 cond h.au
  let c : Gal E →* ℂˣ := χ.comp φ
  have fl : SolubleTowers.HasFiniteLevel₅ c := ⟨Lp ⊔ L, inferInstance, fun g hg => by
    have : φ g = 1 := Subtype.ext ((ker _).2 hg)
    show χ (φ g) = 1
    rw [this, map_one]⟩
  obtain ⟨η, art, -⟩ := (ar E).1 c fl
  obtain ⟨cmL, -⟩ := fc L h.fd
  have fdE : Fd E := BrauerDescentConjugateFields.fd_mid h.fd h.tr h.gal le le2
  obtain ⟨cmE, -⟩ := fc E fdE
  have T := tw E n f c η pos au.conjSelfDual₂.1 fl art
  obtain ⟨A, uA, W⟩ := ai L E le (.inr cmL) (.inr cmE) {cf (f.tw η) pos} (fun x m => by
    rw [Multiset.mem_singleton.1 m]; exact T.1)
  refine ⟨E, nf, le, f, c, η, A, sub, fdE, au, fun g g' x e e' => ?_, art, uA, W⟩
  show χ (φ g) = χ x
  congr 1
  apply Subtype.ext
  show q ⟨g, hEL g.2⟩ = x
  rw [← e']
  exact congrArg q (Subtype.ext e)

theorem nonempty_galoisDescentBrauerData (nd : NilpotentDescentRegular) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : GaloisDescentHypotheses l n L Lp ι r μ π') :
    Nonempty (GaloisDescentBrauerData l n L Lp ι r μ) := by
  have pos : 0 < n := by have := h.one; omega
  let N := (Gal (Lp ⊔ L : Fld)).subgroupOf (Gal L)
  have hN : N.Normal := ⟨fun x hx g => by
    have hx' : (x : G) ∈ Gal (Lp ⊔ L : Fld) := hx
    have hk : (g : G) ∈ Gal (kp L) := Gal_anti inf_le_left g.2
    exact mem_Gal_sup.2 ⟨h.gal.2 _ hk _ (mem_Gal_sup.1 hx').1, ((g * x * g⁻¹ : Gal L)).2⟩⟩
  have fin : Finite (Gal L ⧸ N) := gal_finite (Gal L) (Lp ⊔ L)
  obtain ⟨I, ft, m, H, χ, nil, bra⟩ := CMBaseChange.brauer_induction_nilpotent (Gal L ⧸ N)
  let q : Gal L →* (Gal L ⧸ N) := QuotientGroup.mk' N
  have sur : Function.Surjective q := QuotientGroup.mk'_surjective N
  have ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L) := fun g => by
    rw [show q g = QuotientGroup.mk g from rfl, QuotientGroup.eq_one_iff]; exact Subgroup.mem_subgroupOf
  have ex := fun i => ex_i nd ar ai tw fc h pos q sur ker (H i) (χ i) (nil i)
  choose E nf le f c η A sub fd au cc art un wai using ex
  exact ⟨{ pos := pos, Γ := Gal L ⧸ N, q := q, sur := sur, ker := ker, I := I, m := m, H := H, χ := χ, nil := nil, bra := bra,
           E := E, le := le, sub := sub, fd := fd, f := f, au := au, c := c, cc := cc, η := η, art := art, A := A, un := un, wai := wai }⟩
end DworkFamily.X.AttachedPairOverSubgroup
end
end
