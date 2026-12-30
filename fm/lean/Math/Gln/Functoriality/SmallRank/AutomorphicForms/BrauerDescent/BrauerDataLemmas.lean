import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.AttachedRepresentationMatching
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ArtinRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.Parts.Part01
section

open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.F.PrimeRankBrauerDescent
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

namespace PrimeRankBrauerData
variable (b : PrimeRankBrauerData l n L Lp ι r)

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
      th ι (hf n) r g * tt (b.H i) (b.χ i) (b.q g) (b.q x) := by
  have eq : b.q (x⁻¹ * g * x) = (b.q x)⁻¹ * b.q g * b.q x := by simp
  by_cases m : ((x⁻¹ * g * x : Gal L) : G) ∈ Gal (b.E i)
  · have m' := (b.sub i _).1 m
    rw [eq] at m'
    rw [restrictConjCharacter_of_mem m, tt, dif_pos m']
    simp only [inv_one, one_mul, mul_one, Φ, Pi.mul_apply]
    rw [subgroupExtendByZero_of_mem₂ _ m, b.cc i ⟨_, m⟩ (x⁻¹ * g * x) ⟨_, m'⟩ rfl eq]
    congr 1
    exact th_conj rep _ x.2 g.2
  · have m' : (b.q x)⁻¹ * b.q g * b.q x ∉ b.H i := fun a => m ((b.sub i _).2 (eq ▸ a))
    rw [restrictConjCharacter_of_not_mem m, tt, dif_neg m', mul_zero]

lemma psi_eq (rep : IsRep (Gal L) r) (i : b.I) (g : Gal L) :
    b.Ψ i g = th ι (hf n) r g * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) := by
  have := fin_q (q := b.q) (H := b.H i) (E := b.E i) (b.sub i)
  rw [Ψ, induceCharacter, subgroupExtendByZero_of_mem₂ _ g.2, ← sum_tt b.sur (b.sub i), mul_finsum]
  exact finsum_congr fun x => b.term rep i g x.out

lemma brauerChar_finiteLevel [NumberField (Lp ⊔ L : Fld)] (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := b.Gal_le i g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma brauerTerm_matches [NumberField (Lp ⊔ L : Fld)] (hA : MtA) (hI : MtI) (rep : IsRep (Gal L) r) (i : b.I) : MatchesAlmostEverywhere₂ (b.A i) (b.Ψ i) := by
  have u : (b.f i).Unitary := (b.au i).w0.1.1
  have m1 := matches_of_attached b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (b.brauerChar_finiteLevel i) (b.art i)).2.2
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

lemma brauer_sum_coeff_mul_inner_eq_one : ∑ i, ∑ j, (b.m i : ℂ) * b.m j * b.ip i j = 1 := by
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

lemma brauer_isobaricInner_relation (hp : ∀ i j, (ipI (b.A i) (b.A j) : ℂ) = b.ip i j) :
    ipI b.X b.X + ipI b.Y b.Y + 0 = ipI b.X b.Y + ipI b.Y b.X + 1 := by
  have e : ∀ p q : b.I → ℕ, ((ipI (∑ i, p i • b.A i) (∑ j, q j • b.A j) : ℕ) : ℂ) =
      ∑ i, ∑ j, (p i : ℂ) * q j * b.ip i j := fun p q => by
    rw [isobaricInner_sum_nsmul]
    push_cast
    simp only [hp]
  have c : ((ipI b.X b.X + ipI b.Y b.Y + 0 : ℕ) : ℂ) = ((ipI b.X b.Y + ipI b.Y b.X + 1 : ℕ) : ℂ) := by
    push_cast
    simp only [X, Y, e]
    have x := b.brauer_sum_coeff_mul_inner_eq_one
    simp only [← b.m_sub] at x
    have y : ∑ i, ∑ j, (((b.m i).toNat : ℂ) - ((-b.m i).toNat : ℂ)) * (((b.m j).toNat : ℂ) - ((-b.m j).toNat : ℂ)) * b.ip i j =
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j + ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j -
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j - ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [y] at x
    linear_combination x
  exact_mod_cast c

end PrimeRankBrauerData
end DworkFamily.F.PrimeRankBrauerDescent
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
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

lemma conj_mem {K : Fld} {c : G} (hc : GreenbergWilesCohomology.Conj c) : c ∈ Gal (kp K) :=
  mem_Gal.2 fun x hx => (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 hx).2 c
    (Subgroup.subset_closure hc)

lemma cc_eq {k : Fld} [NumberField k] [IsCMField k] {c : G} (h : GreenbergWilesCohomology.Conj c) (a : k) :
    (IsCMField.complexConj k a : Qb) = c a := by
  obtain ⟨φ, h⟩ := h
  exact φ.injective (by
    rw [h]; exact IsCMField.complexEmbedding_complexConj _ (φ.comp (algebraMap _ Qb)) a)

lemma ex_conj : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  let φ : Qb →+* ℂ := (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := Qb)).toRingHom
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

lemma unr_off (h : Hy l n L Lp ι r D π') : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram L P r := by
  obtain ⟨-, B, hB⟩ := h.au.att
  obtain ⟨m, m0, hm⟩ := CharactersWithLocalConditions.ram_finite (Lp ⊔ L : Fld)
  refine ⟨B ∪ m.primeFactors, fun P hP o g hg => ?_⟩
  have o1 : Off B P := fun p q => o p (Finset.mem_union_left _ q)
  have o3 : Off m.primeFactors P := fun p q => o p (Finset.mem_union_right _ q)
  have := (hB P hP o1).2.1
  exact this g ⟨hg.1, hm _ (LocalLanglandsCorrespondence.ml.off_ne m0 hP o3) hg.1⟩

lemma th_pol (h : Hy l n L Lp ι r D π') {c g : G} (hc : GreenbergWilesCohomology.Conj c) (hg : g ∈ Gal L) :
    th ι (hf n) r g⁻¹ = th ι (hf n) r (c * g * c⁻¹) := by
  have p := h.pol c (conj_mem hc) (h.fd.1.cx c hc) g hg
  obtain ⟨k, hk⟩ := h.odd
  have e1 : hf n = (k : ℤ) := by
    show (((n - 1) / 2 : ℕ) : ℤ) = k
    congr 1
    omega
  have e2 : n - 1 = 2 * k := by omega
  have e3 : eps l (c * g * c⁻¹) = eps l g := by
    rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, eps_inv, mul_comm (eps l c), mul_assoc, mul_inv_cancel₀ (eps_ne c), mul_one]
  rw [th, th, e1, e3, ← p, e2, eps_inv, zpow_natCast, zpow_natCast]
  congr 1
  have E := pow_ne_zero k (eps_ne (l := l) g)
  rw [two_mul, pow_add, inv_pow]
  field_simp

lemma conjSelfDual_of_descentHypotheses (hA : MtA) (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : Hy l n L Lp ι r D π') {π : Cusp L (Fin n)} (hn : 0 < n) (u : π.Unitary) (m : MatchesAlmostEverywhere₂ {cf π hn} (th ι (hf n) r)) : IsUnitaryConjSelfDual π := by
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

lemma rank_add {k : Fld} [NumberField k] (A B : Isob k) : rank (A + B) = rank A + rank B := by simp [rank]

lemma ex_pi (hA : MtA) (hI : MtI) (pr : Pair) (h : Hy l n L Lp ι r D π') (b : Br l n L Lp ι r D) :
    ∃ π : Cusp L (Fin n), b.X = b.Y + {cf π b.pos} := by
  have rep := h.rep
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.matches_brauerTerm hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.matches_brauerTerm hA hI rep) _
  have rX := (hA L b.X 0 b.θ₁ 0 mX).2.1
  have rY := (hA L b.Y 0 b.θ₂ 0 mY).2.1
  have t : th ι (hf n) r 1 = n := by
    simp [th, gen_one' rep, LocalLiftingRing.B.eps_one]
  have d := b.th_diff rep 1 (one_mem _)
  have c : (rank b.X : ℂ) - rank b.Y = n := by rw [rX, rY, ← d, t]
  obtain ⟨ρ, e | e⟩ := CMBaseChange.exists_eq_add_singleton_of_innerProduct b.X b.Y 0 1 (b.isobaricInner_brauer_relation (pr l n L Lp ι r D π' h b)) (by norm_num)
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

lemma ap_of (wo : T.WtOps) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar) (lo : K.Lo) (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : Hy l n L Lp ι r D π') (b : Br l n L Lp ι r D) {π : Cusp L (Fin n)} (hX : b.X = b.Y + {cf π b.pos}) : HasArithmeticProgressionWeights π 1 := by
  intro φ
  obtain ⟨cm, -⟩ := fc L h.fd
  have ai : ∀ i, ∃ d : ℕ, isobaricInfinitesimalCharacter (b.A i) φ = d • apM n 1 := fun i => by
    obtain ⟨ci, -⟩ := fc (b.E i) (b.au i).rg.fd
    have fu := (b.au i).w0.1.1
    have ap : HasArithmeticProgressionWeights (b.f i) 1 := ((lo n _ (b.f i) ⊥ b.pos (b.au i).rg.fd fu).1.1 (b.au i).w0).2
    have T := tw _ n (b.f i) (b.c i) (b.η i) b.pos fu (b.finiteLevel_brauerChar i) (b.art i)
    have un : AutomorphicTensorProduct.Unit {cf ((b.f i).tw (b.η i)) b.pos} := fun x m => by
      rw [Multiset.mem_singleton.1 m]; exact T.1
    rw [inf L (b.E i) (b.le i) (b.A i) _ (b.un i) un (b.wai i) φ]
    refine ⟨_, (Finset.sum_congr rfl fun φ' _ => ?_).trans (Finset.sum_const _)⟩
    have : isobaricInfinitesimalCharacter {cf ((b.f i).tw (b.η i)) b.pos} φ' = ((b.f i).tw (b.η i)).inf φ' := by simp [isobaricInfinitesimalCharacter]
    rw [this, T.2.1 φ', ap φ']
  choose d hd using ai
  have eX : isobaricInfinitesimalCharacter b.X φ = (∑ i, (b.m i).toNat * d i) • apM n 1 := by
    rw [Br.X, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have eY : isobaricInfinitesimalCharacter b.Y φ = (∑ i, (-b.m i).toNat * d i) • apM n 1 := by
    rw [Br.Y, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have e : isobaricInfinitesimalCharacter b.X φ = isobaricInfinitesimalCharacter b.Y φ + π.inf φ := by
    have e1 : isobaricInfinitesimalCharacter b.X φ = infinityTypeAddHom φ (b.Y + {cf π b.pos}) := by rw [← hX]; rfl
    rw [e1, map_add]
    have e2 : infinityTypeAddHom φ {cf π b.pos} = π.inf φ := by
      show BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf π b.pos} : Isob L) φ = _
      simp [isobaricInfinitesimalCharacter]
    rw [e2]; rfl
  rw [eX, eY] at e
  set a := ∑ i, (b.m i).toNat * d i
  set a' := ∑ i, (-b.m i).toNat * d i
  have cS : Multiset.card (apM n 1) = n := by simp [apM]
  have cT : Multiset.card (π.inf φ) = n := by
    obtain ⟨w, -⟩ := wo L n π
    obtain ⟨w1, w2, -⟩ := w φ
    rw [w1, pz, Multiset.card_map, w2]
  have c := congrArg Multiset.card e
  simp only [Multiset.card_add, Multiset.card_nsmul, cS, cT] at c
  have a1 : a = a' + 1 := Nat.eq_of_mul_eq_mul_right b.pos (by rw [c]; ring)
  rw [a1, add_nsmul, one_nsmul] at e
  exact (add_left_cancel e).symm

lemma mem_X {b : Br l n L Lp ι r D} {a : CF L} (m : a ∈ b.X) : ∃ i, a ∈ b.A i := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 m
  exact ⟨i, Multiset.mem_of_mem_nsmul hi⟩

lemma Gal_E (b : Br l n L Lp ι r D) (i : b.I) : Gal (Lp ⊔ L : Fld) ≤ Gal (b.E i) := fun g hg => by
  have hL : g ∈ Gal L := Gal_anti le_sup_right hg
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  exact (b.sub i ⟨g, hL⟩).2 (e ▸ one_mem _)

theorem main (wo : T.WtOps) (hA : MtA) (hI : MtI) (pr : Pair) (su : SuP) (sc : SplitInductionSupercuspidal) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar) (lo : K.Lo)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : Hy l n L Lp ι r D π') (b : Br l n L Lp ι r D) : ∃ π : Cusp L (Fin n), AutOver l n L ι r D π := by
  have rep := h.rep
  obtain ⟨π, hX⟩ := ex_pi hA hI pr h b
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.matches_brauerTerm hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.matches_brauerTerm hA hI rep) _
  have mem : cf π b.pos ∈ b.X := by rw [hX]; simp
  have u : π.Unitary := mX.1 _ mem
  have m3 : MatchesAlmostEverywhere₂ (b.Y + {cf π b.pos}) (b.θ₂ + (b.θ₁ - b.θ₂)) := by
    rw [← hX, add_sub_cancel]; exact mX
  have m4 := SolubleTowers.InductionMatching.matchesAlmostEverywhere_of_add mY m3
  have m5 : MatchesAlmostEverywhere₂ {cf π b.pos} (th ι (hf n) r) := SolubleTowers.InductionMatching.matchesAlmostEverywhere_congr m4 fun g hg => b.th_diff rep g hg
  have conjSelfDual₂ := conjSelfDual_of_descentHypotheses hA fc h b.pos u m5
  obtain ⟨B₀, hB₀⟩ := unr_off h
  have lo1 := fun P => lo n L π P b.pos h.fd u
  obtain ⟨B₁, hB₁⟩ := (lo1 ⊥).2.2.1
  have att : IsAttachedIntegerExponent π ι (hf n) r := attached_of_matches b.pos rep hB₀ hB₁ m5
  have ap := ap_of wo tw inf lo fc h b hX
  have sp : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → Unram L P r → Sph π P :=
    su l n L Lp ι r D π' h b π conjSelfDual₂ att hX
  refine ⟨π, ⟨h.odd, h.one, h.fd, conjSelfDual₂, (lo1 ⊥).2.1 1 one_pos h.odd ap, fun P hP => ?_⟩,
    (lo1 ⊥).1.2 ⟨conjSelfDual₂, ap⟩, att, fun P hPD => ?_, sp⟩
  · rcases h.unr P hP with s | ⟨a1, a2⟩
    · exact .inl s
    · by_cases s : Spl L P
      · exact .inl s
      · exact .inr (sp P hP (fun m => s (h.dv.spl P m)) a1 a2)
  · obtain ⟨i, hi⟩ := mem_X mem
    obtain ⟨cm, -⟩ := fc L h.fd
    obtain ⟨ci, -⟩ := fc (b.E i) (b.au i).rg.fd
    have fu := (b.au i).w0.1.1
    have T := tw _ n (b.f i) (b.c i) (b.η i) b.pos fu (b.finiteLevel_brauerChar i) (b.art i)
    refine sc L (b.E i) (b.le i) (cf ((b.f i).tw (b.η i)) b.pos) (b.A i) P (h.dv.max P hPD) T.1 (b.un i) (b.wai i)
      (fun g hg => ?_) _ hi rfl
    have hk : g ∈ Gal (kp L) := Gal_anti inf_le_left hg
    have hD := h.dv.inv P hPD g hk
    exact ⟨fun x hx => Gal_E b i (mem_Gal_sup.2 ⟨h.spl _ hD ⟨hx.1, Gal_anti inf_le_left hx.2⟩, hx.2⟩),
      T.2.2 _ ((b.au i).sc _ hD)⟩

end DworkFamily.BrauerGaloisStep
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
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

lemma le_of_Gal {k k' : Fld} (h : Gal k' ≤ Gal k) : k ≤ k' := by
  have e : IntermediateField.fixedField (Gal k') = k' :=
    InfiniteGalois.fixedField_fixingSubgroup k'
  intro x hx
  rw [← e]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun f hf => mem_Gal.1 (h hf) x hx

lemma gal_fix {H : Subgroup G} {N : Fld} [FiniteDimensional ℚ N] (h : Gal N ≤ H) :
    Gal (IntermediateField.fixedField H) = H := by
  have ho : IsOpen (H : Set G) := Subgroup.isOpen_mono h (IntermediateField.fixingSubgroup_isOpen N)
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩

lemma fd_le {K K' : Fld} (h : K ≤ K') [FiniteDimensional ℚ K'] : FiniteDimensional ℚ K :=
  Module.Finite.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion h).injective

lemma gal_finite (B : Subgroup G) (N : Fld) [FiniteDimensional ℚ N] :
    Finite (B ⧸ (Gal N).subgroupOf B) := by
  have : Finite (G ⧸ Gal N) :=
    Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen N)
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  infer_instance

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

theorem ex_i (nd : NilpotentDescent) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : Hy l n L Lp ι r D π') (pos : 0 < n)
    {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (χ : H →* ℂˣ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)) (c : Gal E →* ℂˣ) (η : Hecke E) (A : Isob L),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ AutOver l n E ι r D f ∧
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
  obtain ⟨f, au, -⟩ := nd l n L Lp E ι r D π' h.odd h.one h.fd h.tr h.gal h.ram h.rep h.pol h.irr h.unr h.dv h.two
    h.spl le le2 cond h.au
  let c : Gal E →* ℂˣ := χ.comp φ
  have fl : SolubleTowers.HasFiniteLevel₅ c := ⟨Lp ⊔ L, inferInstance, fun g hg => by
    have : φ g = 1 := Subtype.ext ((ker _).2 hg)
    show χ (φ g) = 1
    rw [this, map_one]⟩
  obtain ⟨η, art, -⟩ := (ar E).1 c fl
  obtain ⟨cmL, -⟩ := fc L h.fd
  obtain ⟨cmE, -⟩ := fc E au.rg.fd
  have T := tw E n f c η pos au.w0.1.1 fl art
  obtain ⟨A, uA, W⟩ := ai L E le (.inr cmL) (.inr cmE) {cf (f.tw η) pos} (fun x m => by
    rw [Multiset.mem_singleton.1 m]; exact T.1)
  refine ⟨E, nf, le, f, c, η, A, sub, au, fun g g' x e e' => ?_, art, uA, W⟩
  show χ (φ g) = χ x
  congr 1
  apply Subtype.ext
  show q ⟨g, hEL g.2⟩ = x
  rw [← e']
  exact congrArg q (Subtype.ext e)

theorem nonempty_brauerData (nd : NilpotentDescent) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : Hy l n L Lp ι r D π') :
    Nonempty (Br l n L Lp ι r D) := by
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
  choose E nf le f c η A sub au cc art un wai using ex
  exact ⟨{ pos := pos, Γ := Gal L ⧸ N, q := q, sur := sur, ker := ker, I := I, m := m, H := H, χ := χ, nil := nil, bra := bra,
           E := E, le := le, sub := sub, f := f, au := au, c := c, cc := cc, η := η, art := art, A := A, un := un, wai := wai }⟩
end DworkFamily.BrauerGaloisStep

namespace DworkFamily
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

theorem desc (nd : NilpotentDescent) (wo : T.WtOps) (hA : MtA) (hI : BrauerGaloisStep.MtI) (pr : BrauerGaloisStep.Pair) (su : BrauerGaloisStep.SuP) (sc : BrauerGaloisStep.SplitInductionSupercuspidal) (tw : BrauerGaloisStep.FiniteLevelCharacterTwist)
    (inf : InducedInfinitesimalChar) (lo : K.Lo) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) : Desc := by
  intro l n _ L Lp _ _ ι r D π' odd one fd tr gal ram rep pol irr unr dv two spl au
  have h : BrauerGaloisStep.Hy l n L Lp ι r D π' := ⟨odd, one, fd, tr, gal, ram, rep, pol, irr, unr, dv, two, spl, au⟩
  obtain ⟨b⟩ := BrauerGaloisStep.nonempty_brauerData nd ar ai tw fc h
  exact BrauerGaloisStep.main wo hA hI pr su sc tw inf lo fc h b
end DworkFamily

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
namespace DworkFamily.F.PrimeRankBrauerDescent
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

lemma th_pol (h : PrimeRankDescentHypotheses l n L Lp ι r π') {c g : G} (hc : GreenbergWilesCohomology.Conj c) (hg : g ∈ Gal L) :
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

lemma conjSelfDual_of_primeRankDescentHypotheses (hA : MtA) (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : PrimeRankDescentHypotheses l n L Lp ι r π') {π : Cusp L (Fin n)} (hn : 0 < n) (u : π.Unitary) (m : MatchesAlmostEverywhere₂ {cf π hn} (th ι (hf n) r)) : IsUnitaryConjSelfDual π := by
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

lemma ex_pi (hA : MtA) (hI : MtI) (pr : MackeyPoleCount) (h : PrimeRankDescentHypotheses l n L Lp ι r π') (b : PrimeRankBrauerData l n L Lp ι r) :
    ∃ π : Cusp L (Fin n), b.X = b.Y + {cf π b.pos} := by
  have rep := h.rep
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.brauerTerm_matches hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.brauerTerm_matches hA hI rep) _
  have rX := (hA L b.X 0 b.θ₁ 0 mX).2.1
  have rY := (hA L b.Y 0 b.θ₂ 0 mY).2.1
  have t : th ι (hf n) r 1 = n := by
    simp [th, gen_one' rep, LocalLiftingRing.B.eps_one]
  have d := b.th_diff rep 1 (one_mem _)
  have c : (rank b.X : ℂ) - rank b.Y = n := by rw [rX, rY, ← d, t]
  obtain ⟨ρ, e | e⟩ := CMBaseChange.exists_eq_add_singleton_of_innerProduct b.X b.Y 0 1 (b.brauer_isobaricInner_relation (pr l n L Lp ι r π' h b)) (by norm_num)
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

lemma ap_of (wo : T.WtOps) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar) (lo : K.Lo) (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : PrimeRankDescentHypotheses l n L Lp ι r π') (b : PrimeRankBrauerData l n L Lp ι r) {π : Cusp L (Fin n)} (hX : b.X = b.Y + {cf π b.pos}) : HasArithmeticProgressionWeights π 1 := by
  intro φ
  obtain ⟨cm, -⟩ := fc L h.fd
  have ai : ∀ i, ∃ d : ℕ, isobaricInfinitesimalCharacter (b.A i) φ = d • apM n 1 := fun i => by
    obtain ⟨ci, -⟩ := fc (b.E i) (b.fd i)
    have fu := (b.au i).w0.1.1
    have ap : HasArithmeticProgressionWeights (b.f i) 1 := ((lo n _ (b.f i) ⊥ b.pos (b.fd i) fu).1.1 (b.au i).w0).2
    have T := tw _ n (b.f i) (b.c i) (b.η i) b.pos fu (b.brauerChar_finiteLevel i) (b.art i)
    have un : AutomorphicTensorProduct.Unit {cf ((b.f i).tw (b.η i)) b.pos} := fun x m => by
      rw [Multiset.mem_singleton.1 m]; exact T.1
    rw [inf L (b.E i) (b.le i) (b.A i) _ (b.un i) un (b.wai i) φ]
    refine ⟨_, (Finset.sum_congr rfl fun φ' _ => ?_).trans (Finset.sum_const _)⟩
    have : isobaricInfinitesimalCharacter {cf ((b.f i).tw (b.η i)) b.pos} φ' = ((b.f i).tw (b.η i)).inf φ' := by simp [isobaricInfinitesimalCharacter]
    rw [this, T.2.1 φ', ap φ']
  choose d hd using ai
  have eX : isobaricInfinitesimalCharacter b.X φ = (∑ i, (b.m i).toNat * d i) • apM n 1 := by
    rw [PrimeRankBrauerData.X, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have eY : isobaricInfinitesimalCharacter b.Y φ = (∑ i, (-b.m i).toNat * d i) • apM n 1 := by
    rw [PrimeRankBrauerData.Y, inf_comb, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hd, smul_smul]
  have e : isobaricInfinitesimalCharacter b.X φ = isobaricInfinitesimalCharacter b.Y φ + π.inf φ := by
    have e1 : isobaricInfinitesimalCharacter b.X φ = infinityTypeAddHom φ (b.Y + {cf π b.pos}) := by rw [← hX]; rfl
    rw [e1, map_add]
    have e2 : infinityTypeAddHom φ {cf π b.pos} = π.inf φ := by
      show BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf π b.pos} : Isob L) φ = _
      simp [isobaricInfinitesimalCharacter]
    rw [e2]; rfl
  rw [eX, eY] at e
  set a := ∑ i, (b.m i).toNat * d i
  set a' := ∑ i, (-b.m i).toNat * d i
  have cS : Multiset.card (apM n 1) = n := by simp [apM]
  have cT : Multiset.card (π.inf φ) = n := by
    obtain ⟨w, -⟩ := wo L n π
    obtain ⟨w1, w2, -⟩ := w φ
    rw [w1, pz, Multiset.card_map, w2]
  have c := congrArg Multiset.card e
  simp only [Multiset.card_add, Multiset.card_nsmul, cS, cT] at c
  have a1 : a = a' + 1 := Nat.eq_of_mul_eq_mul_right b.pos (by rw [c]; ring)
  rw [a1, add_nsmul, one_nsmul] at e
  exact (add_left_cancel e).symm

lemma mem_X {b : PrimeRankBrauerData l n L Lp ι r} {a : CF L} (m : a ∈ b.X) : ∃ i, a ∈ b.A i := by
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 m
  exact ⟨i, Multiset.mem_of_mem_nsmul hi⟩

theorem main (wo : T.WtOps) (hA : MtA) (hI : MtI) (pr : MackeyPoleCount) (tw : FiniteLevelCharacterTwist) (inf : InducedInfinitesimalChar) (lo : K.Lo)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K)
    (h : PrimeRankDescentHypotheses l n L Lp ι r π') (b : PrimeRankBrauerData l n L Lp ι r) : ∃ π : Cusp L (Fin n), IsAutomorphicWithoutDivisionPlaces l n L ι r π := by
  have rep := h.rep
  obtain ⟨π, hX⟩ := ex_pi hA hI pr h b
  have mX : MatchesAlmostEverywhere₂ b.X b.θ₁ := matches_sum_nsmul (b.brauerTerm_matches hA hI rep) _
  have mY : MatchesAlmostEverywhere₂ b.Y b.θ₂ := matches_sum_nsmul (b.brauerTerm_matches hA hI rep) _
  have mem : cf π b.pos ∈ b.X := by rw [hX]; simp
  have u : π.Unitary := mX.1 _ mem
  have m3 : MatchesAlmostEverywhere₂ (b.Y + {cf π b.pos}) (b.θ₂ + (b.θ₁ - b.θ₂)) := by
    rw [← hX, add_sub_cancel]; exact mX
  have m4 := SolubleTowers.InductionMatching.matchesAlmostEverywhere_of_add mY m3
  have m5 : MatchesAlmostEverywhere₂ {cf π b.pos} (th ι (hf n) r) := SolubleTowers.InductionMatching.matchesAlmostEverywhere_congr m4 fun g hg => b.th_diff rep g hg
  have conjSelfDual₂ := conjSelfDual_of_primeRankDescentHypotheses hA fc h b.pos u m5
  obtain ⟨B₀, hB₀⟩ := h.unr
  have lo1 := fun P => lo n L π P b.pos h.fd u
  obtain ⟨B₁, hB₁⟩ := (lo1 ⊥).2.2.1
  have att : IsAttachedIntegerExponent π ι (hf n) r := attached_of_matches b.pos rep hB₀ hB₁ m5
  have ap := ap_of wo tw inf lo fc h b hX
  exact ⟨π, ⟨conjSelfDual₂, (lo1 ⊥).2.1 1 one_pos h.odd ap, (lo1 ⊥).1.2 ⟨conjSelfDual₂, ap⟩, att⟩⟩

end DworkFamily.F.PrimeRankBrauerDescent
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
namespace DworkFamily.F.PrimeRankBrauerDescent
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open DworkFamily.BrauerGaloisStep

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

theorem ex_i (nd : NilpotentAutomorphicDescent) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : PrimeRankDescentHypotheses l n L Lp ι r π') (pos : 0 < n)
    {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (χ : H →* ℂˣ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)) (c : Gal E →* ℂˣ) (η : Hecke E) (A : Isob L),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ Fd E ∧ IsAutomorphicWithoutDivisionPlaces l n E ι r f ∧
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
  obtain ⟨f, au, -⟩ := nd l n L Lp E ι r π' h.odd h.one h.fd h.tr h.gal h.ram h.rep h.pol h.irr h.unr le le2 cond h.au
  let c : Gal E →* ℂˣ := χ.comp φ
  have fl : SolubleTowers.HasFiniteLevel₅ c := ⟨Lp ⊔ L, inferInstance, fun g hg => by
    have : φ g = 1 := Subtype.ext ((ker _).2 hg)
    show χ (φ g) = 1
    rw [this, map_one]⟩
  obtain ⟨η, art, -⟩ := (ar E).1 c fl
  obtain ⟨cmL, -⟩ := fc L h.fd
  have fdE : Fd E := BrauerDescentConjugateFields.fd_mid h.fd h.tr h.gal le le2
  obtain ⟨cmE, -⟩ := fc E fdE
  have T := tw E n f c η pos au.w0.1.1 fl art
  obtain ⟨A, uA, W⟩ := ai L E le (.inr cmL) (.inr cmE) {cf (f.tw η) pos} (fun x m => by
    rw [Multiset.mem_singleton.1 m]; exact T.1)
  refine ⟨E, nf, le, f, c, η, A, sub, fdE, au, fun g g' x e e' => ?_, art, uA, W⟩
  show χ (φ g) = χ x
  congr 1
  apply Subtype.ext
  show q ⟨g, hEL g.2⟩ = x
  rw [← e']
  exact congrArg q (Subtype.ext e)

theorem nonempty_primeRankBrauerData (nd : NilpotentAutomorphicDescent) (ar : SolubleTowers.ArtinReciprocityForCharacters) (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (tw : FiniteLevelCharacterTwist)
    (fc : ∀ (K : Fld) [NumberField K], Fd K → ∃ _ : IsCMField K, AutomorphicTensorProduct.IsUnramifiedCMField K) (h : PrimeRankDescentHypotheses l n L Lp ι r π') :
    Nonempty (PrimeRankBrauerData l n L Lp ι r) := by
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
end DworkFamily.F.PrimeRankBrauerDescent
end
end
