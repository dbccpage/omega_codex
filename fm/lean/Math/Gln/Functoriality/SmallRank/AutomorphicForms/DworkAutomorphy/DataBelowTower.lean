import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.PolarisationOfTwists
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystemTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CyclotomicCyclicStep
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

lemma ex_over {l : ℕ} (lp : l.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P := by
  have pr : (Ideal.span {(l : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast lp.ne_zero)).2 (Nat.prime_iff_prime_int.1 lp)
  obtain ⟨Q, -, qp, qc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(l : ℤ)}) (⊥ : Ideal Zb) (by
    intro x hx
    have : (x : Zb) = 0 := by simpa using hx
    have x0 : x = 0 := by exact_mod_cast this
    simp [x0])
  have lQ : (l : Zb) ∈ Q := by
    have : (l : ℤ) ∈ Q.comap (algebraMap ℤ Zb) := qc ▸ Ideal.subset_span rfl
    simpa using this
  have mx : (Ideal.span {(l : ℤ)}).IsMaximal := pr.isMaximal (by
    simpa using (by exact_mod_cast lp.ne_zero : (l : ℤ) ≠ 0))
  exact ⟨Q, CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap Q (qc ▸ mx), lQ⟩

lemma c1_one {q : ℕ} [Fact q.Prime] {θ : G → (Ol q)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have := congrArg (fun X : GL (Fin 1) (Ol q) => X.val 0 0) h
  simp [TensorProductLifting.dg] at this
  exact this

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

def chi (ψl : G → (Ol l)ˣ) (η' : G → (kl l)ˣ) : G → (Ol l)ˣ := fun g => (ψl g)⁻¹ * CharacterTwistImage.teichmullerUnitLift l (η' g)

structure B0 (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ)
    (L : Fld) [NumberField L] (c : Qb) (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ)
    (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (m : ℕ) (c₁ τ₁ : Zb)
    (B : Finset ℕ) : Prop where
  sw : ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c D r ψp ψl
  rs : ResOut N L D p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η'
  m0 : 0 < m
  ml : ¬ l ∣ m
  hc : (c₁ : Qb) = c * (m : Qb) ^ N
  hτ : (τ₁ : Qb) = τ * m
  lB : l ∈ B
  pB : p ∈ B
  DegreeMemBadSet : N ∈ B
  NotOffOfMem : ∀ P ∈ D, ¬ Off B P
  off : ∀ P : Ideal Zb, P.IsMaximal → Off B P → c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P ∧ Unram L P (c1 ψp) ∧ Unram L P (c1 ψl) ∧
    (∀ φ, IsFrob L P φ → ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)) ∧
    ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), CharacterTwistImage.teichmullerUnitLift l (η' g) = 1

namespace B0
variable (b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B)
include b

lemma fL : Fd (Lp ⊔ L) := hg.fd_tr b.sw.fd b.rs.tr
lemma lp : l.Prime := Fact.out
lemma N0 : 0 < N := b.sw.prime.pos

lemma τne : τ ^ N ≠ c := by
  obtain ⟨P, hP, hl⟩ := ex_over b.lp
  exact sub_ne_zero.1 (b.rs.good P hP hl).2.1

variable {k : Fld} (fk : Fd k) (lk : Lp ⊔ L ≤ k)
include fk lk
lemma fd : FiniteDimensional ℚ k := fk.1.fd
lemma k0 : K0 N n u ≤ k := b.sw.k0.trans (le_sup_right.trans lk)
lemma const_mem_plusField : c ∈ kp k := mh1.maximalReal_mono (le_sup_right.trans lk) b.sw.const_mem_plusField
lemma τkp : τ ∈ kp k := hf.totallyReal_le_maximalRealSubfield b.rs.tr (le_sup_left.trans lk) b.rs.mem
lemma ck : c ∈ k := (inf_le_left : kp k ≤ k) (b.const_mem_plusField fk lk)
lemma τk : τ ∈ k := (inf_le_left : kp k ≤ k) (b.τkp fk lk)
lemma z0 : (0 : Qb) ^ N ≠ c := by
  rw [zero_pow b.N0.ne']
  exact b.sw.c0.symm

lemma rl : IsRep (Gal k) (Fl.R c τ) := Fl.rep k c τ (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (b.τk fk lk) b.sw.c0 b.τne
lemma r0 : IsRep (Gal k) (Fl.R c 0) :=
  Fl.rep k c 0 (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
lemma rp : IsRep (Gal k) (Fp.R c τ) := Fp.rep k c τ (b.fd fk lk) (b.k0 fk lk) (b.ck fk lk) (b.τk fk lk) b.sw.c0 b.τne

lemma isCharacter_inv₃ : TensorProductLifting.IsCh (Gal k) fun g => (ψl g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk))))
lemma chp : TensorProductLifting.IsCh (Gal k) fun g => (ψp g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrp.mono (Gal_anti (le_sup_right.trans lk))))
lemma isConjDualFiniteOrderChar_teichmuller_belowTower : IsConjDualFiniteOrderChar k fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) := CharacterTwistImage.isConjDualFiniteOrderChar_mono b.fL fk lk (CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdL)
lemma chη : TensorProductLifting.IsCh (Gal k) fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) :=
  CharacterTwistImage.isCh_of_isHom_of_sm (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk).hom (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk).sm
lemma isCharacter_chi_belowTower : TensorProductLifting.IsCh (Gal k) (chi ψl η') := WeilDeligneTheory.A.isWeilCharacter_mul (b.isCharacter_inv₃ fk lk) (b.chη fk lk)

lemma rVl : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rl fk lk) (b.isCharacter_inv₃ fk lk)
lemma rW : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_inv₃ fk lk)
lemma rR : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_chi_belowTower fk lk)
lemma rVp : IsRep (Gal k) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rp fk lk) (b.chp fk lk)

lemma out_L {s : G} (hs : s ∈ Gal (kp k)) (sn : s ∉ Gal k) : s ∈ Gal (kp L) ∧ s ∉ Gal L :=
  ⟨Gal_anti (mh1.maximalReal_mono (le_sup_right.trans lk)) hs, fun z => sn (BrauerDescentCMFields.cm_key b.sw.fd fk (le_sup_right.trans lk) ⟨hs, z⟩)⟩

lemma polarised_twist_at_l : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :=
  pol_psi Fl b.sw.par b.sw.prime fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (b.τkp fk lk) b.sw.c0 b.τne
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
lemma polarised_twist_at_p : Pol (kp k) k (eps p) (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) :=
  pol_psi Fp b.sw.par b.sw.prime fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (b.τkp fk lk) b.sw.c0 b.τne
    (hf.isCharacter_of_isRep₂ (b.sw.ψrp.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.psiConjugateDual s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
lemma polarised_twisted_fermatFibre : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := pol_psi Fl (τ := 0) b.sw.par b.sw.prime fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
  have := CharacterTwistImage.pol_tw (b.isConjDualFiniteOrderChar_teichmuller_belowTower fk lk) h
  rwa [CharacterTwistImage.tw_tw] at this

end B0
end ClearedFamilyPolarisation

open AutomorphicRepresentationsGL (Cusp)
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

lemma not_mem_mul {P : Ideal Zb} [P.IsPrime] {y w : Zb} {x : Qb} (hx : UnitAt P x) (e : (y : Qb) = x * (w : Qb))
    (hw : w ∉ P) : y ∉ P := fun m => by
  obtain ⟨x0, -, a, b, bP, e2⟩ := hx
  have e2' : x⁻¹ * algebraMap Zb Qb b = algebraMap Zb Qb a := e2
  have e' : algebraMap Zb Qb y = x * algebraMap Zb Qb w := e
  have : y * a = b * w := by
    apply RingOfIntegers.coe_injective (K := Qb)
    show algebraMap Zb Qb (y * a) = algebraMap Zb Qb (b * w)
    rw [map_mul, map_mul, ← e2', e']
    field_simp
  have h : b * w ∈ P := this ▸ P.mul_mem_right a m
  exact (Ideal.IsPrime.mem_or_mem inferInstance h).elim bP hw

lemma not_mem_nat {P : Ideal Zb} (hP : P.IsMaximal) {l m : ℕ} (lp : l.Prime) (hl : (l : Zb) ∈ P) (hm : ¬ l ∣ m) :
    (m : Zb) ∉ P := fun z => by
  have c : IsCoprime (l : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd lp).2 hm)
  obtain ⟨a, b, e⟩ := c.map (Int.castRingHom Zb)
  have : (1 : Zb) ∈ P := by
    rw [← e]
    exact P.add_mem (P.mul_mem_left _ (by simpa using hl)) (P.mul_mem_left _ (by simpa using z))
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)

namespace B0
variable (b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B)
include b

lemma modulus_cast_ne_zero_belowTower : (m : Qb) ≠ 0 := by exact_mod_cast b.m0.ne'
lemma c₁ne : (c₁ : Qb) ≠ 0 := by
  rw [b.hc]
  exact mul_ne_zero b.sw.c0 (pow_ne_zero _ b.modulus_cast_ne_zero_belowTower)
lemma e₁ : (((τ₁ ^ N - c₁ : Zb)) : Qb) = (τ ^ N - c) * (((m : Zb) ^ N : Zb) : Qb) := by
  show algebraMap Zb Qb _ = _ * algebraMap Zb Qb _
  have h1 : algebraMap Zb Qb τ₁ = τ * m := b.hτ
  have h2 : algebraMap Zb Qb c₁ = c * (m : Qb) ^ N := b.hc
  simp only [map_sub, map_pow, map_natCast, h1, h2]
  ring
lemma τ₁ne : (τ₁ : Qb) ^ N ≠ (c₁ : Qb) := by
  intro z
  have : (((τ₁ ^ N - c₁ : Zb)) : Qb) = 0 := by
    show algebraMap Zb Qb _ = 0
    rw [map_sub, map_pow]
    exact sub_eq_zero.2 z
  rw [b.e₁] at this
  rcases mul_eq_zero.1 this with h | h
  · exact b.τne (sub_eq_zero.1 h)
  · have : (m : Qb) ^ N = 0 := by simpa using h
    exact pow_ne_zero _ b.modulus_cast_ne_zero_belowTower this

lemma atl {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P := by
  have mP := not_mem_nat hP b.lp hl b.ml
  have wP : (m : Zb) ^ N ∉ P := fun z => mP (hP.isPrime.mem_of_pow_mem _ z)
  have := hP.isPrime
  refine ⟨not_mem_mul (b.sw.cl P hP hl) ?_ wP, not_mem_mul (b.rs.good P hP hl).2 b.e₁ wP⟩
  show _ = c * algebraMap Zb Qb _
  rw [map_pow, map_natCast]
  exact b.hc

lemma neg_c {P : Ideal Zb} (h : c₁ ∉ P) : (0 : Zb) ^ N - c₁ ∉ P := by
  rw [zero_pow b.N0.ne', zero_sub]
  exact fun z => h (by simpa using P.neg_mem z)
lemma hz : (((0 : Zb)) : Qb) = 0 * (m : Qb) := by simp

end B0

structure Top (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ)
    (L : Fld) [NumberField L] (c : Qb) (D : Set (Ideal Zb)) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ)
    (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (m : ℕ) (c₁ τ₁ : Zb)
    (B : Finset ℕ) (K : Fld) : Prop where
  b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B
  twr : FieldTower₃ (Lp ⊔ L) K
  fd : Fd K
  kD : ∀ P ∈ D, Spl K P ∧ loc K P = loc (Lp ⊔ L) P
  kO : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl K P ∧ loc K P = loc (Lp ⊔ L) P
  kU : ∀ P ∈ RemainingBadPlaces l D B, Spl K P ∧ loc K P ≤ Gal (cyc (l * p * N)) ∧
    (∀ g ∈ loc K P, red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) g = 1) ∧ ∀ x ∈ Ine P ⊓ Gal K,
      IsNilpotent ((gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) x).val - 1) ∧
      IsNilpotent ((gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) x).val - 1)

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma lk : Lp ⊔ L ≤ K := mh1.le_of_fieldTower₃ t.twr
lemma baseField_le_towerField : L ≤ K := le_sup_right.trans t.lk
lemma fK : FiniteDimensional ℚ K := t.fd.1.fd
lemma dvK : IsSplitPlaceSetAwayFromEll l K D := CharacterTwistImage.divisionPlaces_of_le t.b.sw.fd t.fd t.baseField_le_towerField t.b.sw.dvl
lemma dvP : IsSplitPlaceSetAwayFromEll p K D := CharacterTwistImage.divisionPlaces_of_le t.b.sw.fd t.fd t.baseField_le_towerField t.b.sw.dgp.1
lemma two : Two D ∅ := t.b.sw.dgp.2.1

lemma loD {P : Ideal Zb} (hP : P ∈ D) : loc L P ≤ loc (Lp ⊔ L) P := fun g hg => by
  have h1 : g ∈ loc (kp L) P := ⟨hg.1, Gal_anti inf_le_left hg.2⟩
  exact ⟨hg.1, Gal_sup Lp L ▸ ⟨t.b.rs.splD P hP h1, hg.2⟩⟩
lemma decomposition_le_gal {P : Ideal Zb} (hP : P ∈ D) : loc L P ≤ Gal K := fun g hg => by
  have := t.loD hP hg
  rw [← (t.kD P hP).2] at this
  exact this.2

lemma decl {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : Dec P ≤ Gal K := fun g hg => by
  have h0 := t.b.sw.lsplit P hP hl hg
  have h1 : g ∈ Gal Lp := t.b.rs.splL P hP hl ⟨hg, Gal_anti inf_le_left h0⟩
  have : g ∈ loc (Lp ⊔ L) P := ⟨hg, Gal_sup Lp L ▸ ⟨h1, h0⟩⟩
  rw [← (t.kO P hP hl).2] at this
  exact this.2

lemma omD {P : Ideal Zb} (hP : P.IsMaximal) (h : P ∈ D ∨ (l : Zb) ∈ P) {g : G} (hg : g ∈ loc (Lp ⊔ L) P) :
    CharacterTwistImage.teichmullerUnitLift l (η' g) = 1 := by
  rw [t.b.rs.trivL P hP h g hg, map_one]

lemma twistChar_eq_one_on_inertia {P : Ideal Zb} (hP : P ∈ D) {g : G} (hg : g ∈ Ine P ⊓ Gal K) : chi ψl η' g = 1 := by
  have h1 := c1_one ((t.b.sw.ψD P hP).2 g ⟨hg.1, Gal_anti t.baseField_le_towerField hg.2⟩)
  have h2 := t.omD (t.dvK.max P hP) (.inl hP) (g := g) ⟨Ine_le_Dec P hg.1, Gal_anti t.lk hg.2⟩
  simp [chi, h1, h2]

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

namespace B0
variable (b : B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B)
include b

lemma o_l {P : Ideal Zb} (o : Off B P) : (l : Zb) ∉ P := o l b.lB b.lp
lemma o_p {P : Ideal Zb} (o : Off B P) : (p : Zb) ∉ P := o p b.pB Fact.out
lemma o_N {P : Ideal Zb} (o : Off B P) : (N : Zb) ∉ P := o N b.DegreeMemBadSet b.sw.prime

lemma uVl {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := fun g hg => by
  obtain ⟨h0, h1, -, u2, -⟩ := b.off P hP o
  have fk := b.fL
  have e : (ψl g)⁻¹ = 1 := by rw [c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), inv_one]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (b.τk fk le_rfl) b.m0 b.hc b.hτ hP (b.o_l o) (b.o_N o) h0 h1 g hg

lemma uVp {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) := fun g hg => by
  obtain ⟨h0, h1, u2, -⟩ := b.off P hP o
  have fk := b.fL
  have e : (ψp g)⁻¹ = 1 := by rw [c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), inv_one]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fp (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (b.τk fk le_rfl) b.m0 b.hc b.hτ hP (b.o_p o) (b.o_N o) h0 h1 g hg

lemma uR {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := fun g hg => by
  obtain ⟨h0, -, -, u2, -, u3⟩ := b.off P hP o
  have fk := b.fL
  have e : chi ψl η' g = 1 := by simp [chi, c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), u3 g hg]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (τ := 0) (τ₁ := 0) (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (zero_mem _) b.m0 b.hc b.hz hP (b.o_l o) (b.o_N o) h0 (b.neg_c h0) g hg

end B0

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma exW : ∃ W : Rep n (Ol l), Iso (Gal (Lp ⊔ L)) W (Fl.R c 0) ∧
    ∀ g ∈ Gal (Lp ⊔ L) ⊓ Gal (cyc N), ∀ a b, a ≠ b → (W g).val a b = 0 := by
  have fk := t.b.fL
  have := mt1.nf fk
  obtain ⟨P₀, h0, -⟩ := id t.two
  have hP := t.dvK.max P₀ h0
  have := hP.isPrime
  have := hP
  have fd := t.b.fd fk le_rfl
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob (Lp ⊔ L) P₀
  have od : orderOf (GaloisComparison.qq (Lp ⊔ L) P₀ : ZMod N) = n := by
    rw [mh1.residueCard_eq_of_split₂ le_sup_right hP (fun g hg => (t.loD h0 hg).2)]
    exact (t.b.sw.tyW P₀ h0).2.2.2.2.2.choose_spec.2.2.1
  exact fermatFibre_conj_diagonal_on_cyclotomic Fl t.b.sw.par t.b.sw.prime fd (t.b.k0 fk le_rfl) (t.b.ck fk le_rfl) t.b.sw.c0 (t.b.sw.dN P₀ h0) hφ od

lemma loc_le_gal_cyclotomic_of_remainingBadPlaces {P : Ideal Zb} (hU : P ∈ RemainingBadPlaces l D B) : loc K P ≤ Gal (cyc N) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 ((t.kU P hU).2.1 hg) z (by rw [mul_comm, pow_mul, hz, one_pow])
lemma localGroup_le_cyclotomic {P : Ideal Zb} (hU : P ∈ RemainingBadPlaces l D B) : loc K P ≤ Gal (cyc l) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 ((t.kU P hU).2.1 hg) z (by rw [mul_assoc, pow_mul, hz, one_pow])
lemma decomposition_le_gal_cyclotomic {P : Ideal Zb} (hU : P ∈ RemainingBadPlaces l D B) : loc K P ≤ Gal (cyc p) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => mem_Gal_cyc.1 ((t.kU P hU).2.1 hg) z (by
    rw [show l * p * N = p * (l * N) by ring, pow_mul, hz, one_pow])

lemma uR {P : Ideal Zb} (hP : P.IsMaximal) (nD : P ∉ D) (nl : (l : Zb) ∉ P) :
    Unram K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := fun x hx => by
  by_cases o : Off B P
  · exact t.b.uR hP o x ⟨hx.1, Gal_anti t.lk hx.2⟩
  · have hU : P ∈ RemainingBadPlaces l D B := ⟨hP, o, nD, nl⟩
    obtain ⟨W, iW, dW⟩ := t.exW
    have xl : x ∈ loc K P := ⟨Ine_le_Dec P hx.1, hx.2⟩
    have xL : x ∈ Gal (Lp ⊔ L) := Gal_anti t.lk hx.2
    refine one_of_diag (CharacterTwistImage.iso_tw (chi ψl η') iW) xL (fun a b h => ?_) ((t.kU P hU).2.2.2 x hx).2
    rw [CharacterTwistImage.tw_val, Matrix.smul_apply, dW x ⟨xL, t.loc_le_gal_cyclotomic_of_remainingBadPlaces hU xl⟩ a b h, smul_zero]

variable (hLw : LocalLiftingRing.Laws PadicHodge.D) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
include hLw hP hl

lemma NP : (N : Zb) ∉ P := not_mem_nat hP t.b.lp hl t.b.sw.lN
lemma tK : LocalLiftingRing.At l K P := ⟨t.fK, hP, hl⟩
lemma localCondition_at_prime_belowTower : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hl⟩

lemma boxτ : TameTaylorWilesSystems.Box n (N - 2) K P (Fl.R c τ) := by
  have a := t.b.atl hP hl
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  exact box_sc Fl hLw (b.fd fd lk) (b.k0 fd lk) (b.ck fd lk) (b.τk fd lk) b.m0 b.hc b.hτ hP hl (t.NP hLw hP hl) a.1 a.2
    (b.rl fd lk) (Fl.rep K c₁ τ₁ (b.fd fd lk) (b.k0 fd lk) (mem_c (b.ck fd lk) b.hc) (mem_t (b.τk fd lk) b.hτ) b.c₁ne b.τ₁ne)

lemma box0 : TameTaylorWilesSystems.Box n (N - 2) K P (Fl.R c 0) := by
  have a := t.b.atl hP hl
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  exact box_sc Fl (τ := 0) (τ₁ := 0) hLw (b.fd fd lk) (b.k0 fd lk) (b.ck fd lk) (zero_mem _) b.m0 b.hc b.hz hP hl (t.NP hLw hP hl) a.1
    (b.neg_c a.1) (b.r0 fd lk) (Fl.rep K c₁ _ (b.fd fd lk) (b.k0 fd lk) (mem_c (b.ck fd lk) b.hc) (zero_mem _) b.c₁ne (by
      show (algebraMap Zb Qb 0) ^ N ≠ _
      rw [map_zero, zero_pow b.N0.ne']
      exact b.c₁ne.symm))

lemma isoRed : Iso (loc K P) (red (Fl.R c τ)) (red (Fl.R c 0)) := by
  obtain ⟨X, hX⟩ := t.b.rs.isoL
  refine iso_symm ⟨X, fun g hg => ?_⟩
  have gL : g ∈ loc (Lp ⊔ L) P := ⟨hg.1, Gal_anti t.lk hg.2⟩
  rw [hX g gL.2, CharacterTwistImage.tw_one (t.b.rs.trivL P hP (.inr hl) g gL)]

lemma dη : PadicHodge.D.dR n l K P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n) := by
  have b := t.b
  have r0 : IsRep (Gal L) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep L c 0 inferInstance b.sw.k0 ((inf_le_left : kp L ≤ L) b.sw.const_mem_plusField) (zero_mem _) b.sw.c0
      (by rw [zero_pow b.N0.ne']; exact b.sw.c0.symm)) (WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ b.sw.ψrl))
  exact (hLw.res n l L K P _ _ (t.localCondition_at_prime_belowTower hLw hP hl) (t.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti t.baseField_le_towerField)) (r0.mono loc_le)
    ((b.rW t.fd t.lk).mono loc_le) ⟨1, fun g _ => by simp⟩).2 _ (b.sw.wtW P hP hl)

lemma crisψ (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris 1 l K P (c1 fun g => (ψl g)⁻¹) := by
  have b := t.b
  have i1 : IsRep (loc K P) (c1 ψl) := hu.isRep_mono loc_le (b.sw.ψrl.mono (Gal_anti t.baseField_le_towerField))
  have c := (hLw.res 1 l L K P (c1 ψl) (c1 ψl) (t.localCondition_at_prime_belowTower hLw hP hl) (t.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti t.baseField_le_towerField))
    (b.sw.ψrl.mono loc_le) i1 ⟨1, fun g _ => by simp⟩).1 (b.sw.ψl1 P hP hl)
  exact cris_inv hS (t.tK hLw hP hl) i1 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv₃ t.fd t.lk))) c

lemma box_twisted_dworkFibre (hS : PolarisedDeformation.K.Sim) (hw : ∀ (R R' : Rep n (Ol l)) (μ : HodgeTateWeightFamily l), LocalLiftingRing.At l K P → Dec P ≤ Gal K → IsRep (loc K P) R →
      IsRep (loc K P) R' → Iso (loc K P) (red R) (red R') → TameTaylorWilesSystems.Box n (N - 2) K P R → TameTaylorWilesSystems.Box n (N - 2) K P R' →
      PadicHodge.D.dR n l K P R' μ → PadicHodge.D.dR n l K P R μ) :
    TameTaylorWilesSystems.Box n (n - 1) K P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := by
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  have B0' := t.box0 (n := n) hLw hP hl
  have Bτ := t.boxτ hLw hP hl
  obtain ⟨c0, M, d0, -⟩ := id B0'
  have i1 := (b.rl fd lk).mono (loc_le (P := P))
  have i0 := (b.r0 fd lk).mono (loc_le (P := P))
  have d1 := hw _ _ M (t.tK hLw hP hl) (t.decl hP hl) i1 i0 (t.isoRed hLw hP hl) Bτ B0' d0
  exact box_tw hS hLw (t.tK hLw hP hl) i1 i0 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv₃ fd lk))) Bτ.1 (t.crisψ hLw hP hl hS) d1 d0
    (t.dη hLw hP hl) ((b.rVl fd lk).mono loc_le) ((b.rW fd lk).mono loc_le)

lemma crystalline_and_deRham_twisted_fermatFibre (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris n l K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
    PadicHodge.D.dR n l K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (eta l n) := by
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  have t' := t.tK hLw hP hl
  have iw := (b.rW fd lk).mono (loc_le (P := P))
  have h := hLw.res n l K K P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) t' t' le_rfl iw
    ((b.rR fd lk).mono loc_le) ⟨1, fun g hg => by
      have e := CharacterTwistImage.tw_congr (H := loc K P) (Fl.R c 0) (a := chi ψl η') (b := fun g => (ψl g)⁻¹) (fun g hg => by
        simp [chi, t.omD hP (.inr hl) (g := g) ⟨hg.1, Gal_anti lk hg.2⟩]) g hg
      simp [gen, e]⟩
  exact ⟨h.1 (cris_tw hS t' ((b.r0 fd lk).mono loc_le) (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv₃ fd lk)))
    (t.box0 hLw hP hl).1 (t.crisψ hLw hP hl hS)), h.2 _ (t.dη hLw hP hl)⟩

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

lemma coe_mul' {q : ℕ} [Fact q.Prime] (x y : (Ol q)ˣ) :
    (((x * y : (Ol q)ˣ) : Ol q) : Ql q) = ((x : Ol q) : Ql q) * ((y : Ol q) : Ql q) := by
  rw [Units.val_mul]
  exact map_mul (algebraMap (Ol q) (Ql q)) _ _
lemma coe_inv' {q : ℕ} [Fact q.Prime] (x : (Ol q)ˣ) : (((x⁻¹ : (Ol q)ˣ) : Ol q) : Ql q) * ((x : Ol q) : Ql q) = 1 := by
  rw [← coe_mul', inv_mul_cancel]
  exact map_one (algebraMap (Ol q) (Ql q))

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma char_mul_conj_eq_cyclotomic_pow {s : G} (hs : s ∈ Gal (kp K)) (sn : s ∉ Gal K) {g : G} (hg : g ∈ Gal K) :
    ((chi ψl η' g : Ol l) : Ql l) * ((chi ψl η' (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1) := by
  have b := t.b
  obtain ⟨o1, o2⟩ := b.out_L t.fd t.lk hs sn
  have H := b.sw.ψcd s o1 o2 g (Gal_anti t.baseField_le_towerField hg)
  have cd := (b.isConjDualFiniteOrderChar_teichmuller_belowTower t.fd t.lk).cd s hs sn g hg
  have e : chi ψl η' g * chi ψl η' (s * g * s⁻¹) = (ψl g * ψl (s * g * s⁻¹))⁻¹ := by
    simp only [chi]
    rw [mul_mul_mul_comm, mul_comm (CharacterTwistImage.teichmullerUnitLift l (η' g)), cd, mul_one, mul_inv]
  rw [← coe_mul', e]
  have h := coe_inv' (ψl g * ψl (s * g * s⁻¹))
  rw [coe_mul'  (ψl g)] at h
  generalize ((((ψl g * ψl (s * g * s⁻¹))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = y at h ⊢
  generalize ((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l) = a at h H
  linear_combination (-y) * H + (eps l g ^ (N - n - 1)) * h

theorem known [NumberField K] (hSeed : T.FermatFibreInducedAutomorphy) (hBig : T.InducedRepIrreducibleAdequate) (hTy : PolarisedDeformation.K.TypeIrreducibleModEll) (hLw : LocalLiftingRing.Laws PadicHodge.D) (hS : PolarisedDeformation.K.Sim)
    (big : 2 * n + 1 < l) :
    ∃ π' : Cusp K (Fin n), Known K ιl π' (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) D ∧ Big K (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) ∧
      (∀ P ∈ D, DivAt True K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) ∧
      (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) N) ∧ ∀ P ∈ D, ∃ X, IsPotentiallyPrincipalSeries π' P X := by
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  have sw := b.sw
  have tyD : ∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) N := fun P hP =>
    CharacterTwistImage.galoisType_twist_of_split_extension t.baseField_le_towerField (t.decomposition_le_gal hP) (fun g hg => t.twistChar_eq_one_on_inertia hP hg) (sw.tyW P hP)
  have rχ : IsRep (Gal K) (c1 (chi ψl η')) := hf.rep_of (b.isCharacter_chi_belowTower fd lk)
  have rR := b.rR fd lk
  obtain ⟨π', w0, att, sph, sc, pot⟩ := hSeed N n u l jl ιl Jl Fl K c (chi ψl η') D sw.par sw.prime sw.lN fd (b.k0 fd lk)
    (b.const_mem_plusField fd lk) sw.c0 t.dvK t.two tyD rχ (fun s hs sn g hg => t.char_mul_conj_eq_cyclotomic_pow hs sn hg)
    (fun P hP hl => ⟨t.decl hP hl, t.crystalline_and_deRham_twisted_fermatFibre hLw hP hl hS⟩) (fun P hP nD nl => t.uR hP nD nl)
  obtain ⟨P₀, h0, -⟩ := id t.two
  have bg := hBig N n u l jl ιl Jl Fl K c (chi ψl η') D sw.par sw.prime sw.l1N big fd (b.k0 fd lk) (b.const_mem_plusField fd lk) sw.c0
    t.dvK ⟨P₀, h0⟩ tyD rχ fun P hP hl => t.decl hP hl
  refine ⟨π', ⟨sw.par.np.odd_of_ne_two sw.par.n2, sw.par.np.one_lt, fd, w0, att, t.dvK,
    fun P hP hl => (t.kO P hP hl).1, sph, sc, bg.1, b.polarised_twisted_fermatFibre fd lk, fun P hP nD nl => t.uR hP nD nl⟩, bg, fun P hP => ?_, tyD, pot⟩
  obtain ⟨pe, J, el, mx, nl, ϑ, tm, cp, od, inT⟩ := tyD P hP
  have lN : ¬ l ∣ N := sw.lN
  obtain ⟨-, k', Sh, -, qk, tors⟩ := (hTy l n N K ιl _ P ϑ t.fK mx (rR.mono loc_le) tm cp od inT).2 lN
  have hq : GaloisComparison.qq K P = GaloisComparison.qq L P := mh1.residueCard_eq_of_split₂ t.baseField_le_towerField mx (t.decomposition_le_gal hP)
  refine ⟨k', Sh, fun _ => ?_, N, lN, fun g hg => ?_⟩
  · rw [qk, hq]
    exact sw.lD P hP
  · have := tors g ⟨hg.1, Gal_anti Sh.1 hg.2⟩
    exact ⟨this, this⟩

lemma dvU : IsSplitPlaceSetAwayFromEll l K (RemainingBadPlaces l D B) := by
  refine ⟨fun P h => h.1, fun P h => (t.kU P h).1, fun P h => h.2.2.2, ⟨B, fun P h => h.2.1⟩, fun P h g hg => ?_⟩
  refine ⟨LocalLiftingRing.smul_max g h.1, fun o => h.2.1 fun p hp pp z => o p hp pp (mh1.nat_mem_smul.2 z), fun z => h.2.2.1 ?_,
    fun z => h.2.2.2 (mh1.nat_mem_smul.1 z)⟩
  have := t.dvK.inv _ z g⁻¹ (inv_mem hg)
  rwa [inv_smul_smul] at this

theorem exists_badPlaceData (hJU : T.UnipotentJordanForm) (hFl : PolarisedDeformation.K.Fl) (nl : n < l)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
    ∃ Y : TameTypeData l n, Y.Ok K D (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) ∧ Y.U K = RemainingBadPlaces l D B ∧
      (∀ P : Ideal Zb, P.IsMaximal → Y.S K true P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) ∧
      ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (Y.τ P)).val := by
  have lp : l.Prime := Fact.out
  have dU := t.dvU
  obtain ⟨T, rT, tT, cT⟩ := mh1.reps_of hFl t.fd.1.tr.1 (S := RemainingBadPlaces l D B) (B := B) fun P h => ⟨h.1, h.2.1⟩
  have place : ∀ P, ∃ (s : ℕ) (nf : Fin s → ℕ) (τ' : G) (cc : Fin s → Ql l), P ∈ RemainingBadPlaces l D B → TameTaylorWilesSystems.GeneratesProLInertia l K P τ' ∧
      ∑ j, nf j = n ∧ (∀ j, 0 < nf j) ∧ Function.Injective cc ∧ (∀ j, cc j ^ TameTaylorWilesSystems.residueFieldCard₃ K P = cc j ∧ ‖cc j - 1‖ < 1) ∧
      TameTaylorWilesSystems.JordanTypeEquations nf (fun _ => 1) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) τ').val ∧
      TameTaylorWilesSystems.Exact nf (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) τ').val := fun P => by
    by_cases h : P ∈ RemainingBadPlaces l D B
    · obtain ⟨τ', hτ⟩ := TameTaylorWilesSystems.TameRingComponents.exists_inertia_generator (l := l) (k := K) (P := P) ⟨t.fK, h.1, h.2.2.2⟩
      obtain ⟨s, nf, pos, sum, ty, ex⟩ := hJU l n _ ((t.kU P h).2.2.2 τ' hτ.1).1
      have hs : s ≤ l := by
        have : ∑ _j : Fin s, 1 ≤ ∑ j, nf j := Finset.sum_le_sum fun j _ => pos j
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
        omega
      obtain ⟨cc, ci, cr⟩ := mt1.roots (l := l) s hs
      have hq := th3.q_mod t.fK h.1 h.2.2.2 (t.localGroup_le_cyclotomic h)
      have h1 : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 := by
        have : TameTaylorWilesSystems.residueFieldCard₃ K P % l = 1 % l := hq
        rwa [Nat.mod_eq_of_lt lp.one_lt] at this
      refine ⟨s, nf, τ', cc, fun _ => ⟨hτ, sum, pos, ci, fun j => ⟨?_, (cr j).2⟩, ty, ex⟩⟩
      rw [pow_eq_pow_mod _ (cr j).1, h1, pow_one]
    · exact ⟨0, 0, 1, 0, fun z => (h z).elim⟩
  choose s nf τ' cc hY using place
  have hU : (⟨T, s, nf, τ', cc⟩ : TameTypeData l n).U K = RemainingBadPlaces l D B := by
    ext P
    constructor
    · intro h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out h
      exact dU.inv Q (tT Q hQ) g hg
    · exact cT P
  refine ⟨⟨T, s, nf, τ', cc⟩, ⟨rT, hU.symm ▸ dU, hU.symm ▸ ?_, fun P hP => t.localGroup_le_cyclotomic (tT P hP), fun P hP => (t.kU P (tT P hP)).2.2.1,
    fun P hP => (hY P (tT P hP)).2.1, fun P hP => (hY P (tT P hP)).2.2.1, fun P hP => (hY P (tT P hP)).1,
    fun P hP => (hY P (tT P hP)).2.2.2.1, fun P hP => (hY P (tT P hP)).2.2.2.2.1⟩, hU,
    fun P hP => ⟨box P hP, fun h => ?_⟩, fun P hP => (hY P (tT P hP)).2.2.2.2.2.2⟩
  · exact Set.disjoint_left.2 fun P h z => z.2.2.1 h
  · exact (hY P (tT P h)).2.2.2.2.2.1

lemma iso_red_twisted_dworkFibre_fermatFibre : Iso (Gal K) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := iso_mono (Gal_anti t.lk) t.b.rs.isoL
  have h2 := iso_symm (CharacterTwistImage.iso_tw (fun g => CharacterTwistImage.residueUnit₃ l (ψl g)⁻¹) h)
  rw [CharacterTwistImage.red_tw, CharacterTwistImage.red_tw]
  rw [CharacterTwistImage.tw_tw] at h2
  convert h2 using 2
  funext g
  simp only [chi, map_mul, CharacterTwistImage.residueUnit_teichmullerUnitLift]
  exact mul_comm _ _

def L2h (a C : ℕ) : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
  (π' : Cusp K (Fin a)) (R' : Rep a (Ol l)) (D : Set (Ideal Zb)) (Y : TameTypeData l a), Known K ι π' R' D → Two D ∅ → Lrg C l K →
  Y.Ok K D (red R') → Big K (red R') → (∀ P ∈ D, DivAt True K P R' R') →
  ∀ (b : Bool) R, Tgt K R R' (D ∪ Y.U K) → (∀ P : Ideal Zb, P.IsMaximal → Y.S K b P R) →
    (b → ∀ P ∈ Y.T, TameTaylorWilesSystems.Exact (Y.n P) (gen R (Y.τ P)).val) → ∃ π, Out ι π' π R D (Y.U K) ∅ ∧ Y.Lev ι b π

theorem lift [NumberField K] (hJU : T.UnipotentJordanForm) (hSeed : T.FermatFibreInducedAutomorphy) (hBig : T.InducedRepIrreducibleAdequate) (hTy : PolarisedDeformation.K.TypeIrreducibleModEll) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hS : PolarisedDeformation.K.Sim) (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) {C₂ : ℕ} (h2 : L2h n C₂) (hC : C₂ < l) (big : 2 * n + 1 < l)
    (box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
    ∃ π π' : Cusp K (Fin n), W0 π ∧ IsAttachedIntegerExponent π ιl (hf n) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) ∧ W0 π' ∧
      IsAttachedIntegerExponent π' ιl (hf n) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧ (∀ P ∈ D, IsSupercuspidalAt₂ π' P) ∧
      (∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) N) ∧
      (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ RemainingBadPlaces l D B → Sph π P) ∧ (∀ P ∈ D, IsUnramifiedTwistAt π π' P) ∧
      (∀ P ∈ RemainingBadPlaces l D B, HasIwahoriFixedVector π P) ∧ (∀ P ∈ D, ∃ X, IsPotentiallyPrincipalSeries π' P X) ∧ (∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P) ∧
      Irr (Gal K ⊓ Gal (cyc l)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have b := t.b
  have fd := t.fd
  have lk := t.lk
  have n0 := b.sw.par.np.pos
  obtain ⟨π', kn, bg, dv, ty, pot⟩ := t.known hSeed hBig hTy hLw hS big
  obtain ⟨Y, ok, eU, hSY, ex⟩ := t.exists_badPlaceData hJU hFl (by omega) box
  have tgt : Tgt K (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (D ∪ Y.U K) := by
    refine ⟨b.rVl fd lk, b.polarised_twist_at_l fd lk, t.iso_red_twisted_dworkFibre_fermatFibre, fun P hP h hl => ?_⟩
    rw [eU] at h
    have o : Off B P := by
      by_contra o
      exact h (.inr ⟨hP, o, fun z => h (.inl z), hl⟩)
    exact fun g hg => b.uVl hP o g ⟨hg.1, Gal_anti lk hg.2⟩
  obtain ⟨π, ⟨w0, att, sph, ut⟩, lev⟩ := h2 l K ιl π' _ D Y kn t.two ⟨hC, fun P hP hl => t.decl hP hl⟩ ok bg dv true _ tgt hSY
    (fun _ => ex)
  rw [eU] at sph
  refine ⟨π, π', w0, att, kn.w0, kn.att, kn.sc, ty, sph, fun P hP => ut P hP (Set.notMem_empty _), fun P hP => ?_,
    pot, kn.sph, kn.irr⟩
  have hO : ¬ GreenbergWilesCohomology.Out (kp K) Y.T P := by
    have : P ∈ Y.U K := eU ▸ hP
    exact this
  obtain ⟨Q, hQ, g, hg, rfl⟩ := mh1.not_out hO
  have pf : HasParahoricFixedVector π Q (Y.n Q) := lev Q hQ
  have iw := (hLo n K π Q n0 fd w0.1.1).2.2.2.2.2.1 _ _ pf
  exact ((hLo n K π Q n0 fd w0.1.1).2.2.2.2.2.2.2.2.2.2 g hg w0.1).2.2.2.1 iw

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

lemma frob_gen {k k' : Fld} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] (le : k ≤ k') {Q : Type} [Group Q] {R : G → Q}
    (hR : IsHom (Gal k) R) {P : Ideal Zb} [P.IsMaximal] {f : ℕ} (hq : GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f)
    (u : ∀ g ∈ Ine P ⊓ Gal k, R g = 1) {φ ψ : G} (hφ : IsFrob k' P φ) (hψ : IsFrob k P ψ) : R φ⁻¹ = R ψ⁻¹ ^ f := by
  have h1 := WeilDeligneTheory.frob_dec hψ (WeilDeligneTheory.weilGroup_le_of_le le (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ))
  rw [WeilDeligneTheory.deg_sub le hq (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, mul_one, zpow_natCast] at h1
  have := hR _ (pow_mem hψ.1 f) _ (WeilDeligneTheory.mem_gal_of_mem_localInertiaGroup h1)
  rw [mul_inv_cancel_left, u _ h1, mul_one, hR.pow hψ.1] at this
  rw [hR.inv (Gal_anti le hφ.1), hR.inv hψ.1, this, inv_pow]

variable {n : ℕ}

lemma trace_frob_pow_compatible {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {K M : Fld} [NumberField K] [FiniteDimensional ℚ M] {π : Cusp K (Fin n)}
    {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol p)} {V : Rep n (Ol l)} {P : Ideal Zb} (hP : P.IsMaximal)
    (le : K ≤ M) (hR : IsRep (Gal K) R) (hV : IsRep (Gal K) V) (fr : UnramifiedWithFrobeniusCharpoly ιp K P R (hp π e P hP))
    (fv : UnramifiedWithFrobeniusCharpoly ιl K P V (hp π e P hP)) {φ : G} (hφ : IsFrob M P φ) (k : ℕ) :
    ιp ((gen R φ⁻¹).val ^ k).trace = ιl ((gen V φ⁻¹).val ^ k).trace := by
  have := hP
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob K P
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
  have e1 := frob_gen le hR.1.gen hq (fun g hg => by simp [gen, fr.1 g hg]) hφ hψ
  have e2 := frob_gen le hV.1.gen hq (fun g hg => by simp [gen, fv.1 g hg]) hφ hψ
  have c1 : (gen R ψ⁻¹).val.charpoly.map ιp.toRingHom = AutomorphicRepresentationsGL.polyOf (ka.tF π e P) := by
    rw [fr.2 ψ hψ]; exact ka.hp_eq π e hP
  have c2 : (gen V ψ⁻¹).val.charpoly.map ιl.toRingHom = AutomorphicRepresentationsGL.polyOf (ka.tF π e P) := by
    rw [fv.2 ψ hψ]; exact ka.hp_eq π e hP
  rw [e1, e2, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul]
  exact (ka.trace_pow_eq_sum_of_charpoly ιp.toRingHom c1 _).trans (ka.trace_pow_eq_sum_of_charpoly ιl.toRingHom c2 _).symm

def cu {q : ℕ} [Fact q.Prime] (ι : Ql q ≃+* ℂ) : (Ol q)ˣ →* ℂˣ :=
  Units.map (ι.toRingHom.comp (algebraMap (Ol q) (Ql q))).toMonoidHom
lemma coe_complexUnit_eq {q : ℕ} [Fact q.Prime] (ι : Ql q ≃+* ℂ) (x : (Ol q)ˣ) : ((cu ι x : ℂˣ) : ℂ) = ι ((x : Ol q) : Ql q) := rfl

lemma residueCard_modEq_one_of_le_gal_cyclotomic {N : ℕ} (hN : N.Prime) {M : Fld} [FiniteDimensional ℚ M] {P : Ideal Zb} [P.IsMaximal] (NP : (N : Zb) ∉ P)
    (le : Gal M ≤ Gal (cyc N)) {φ : G} (hφ : IsFrob M P φ) : GaloisComparison.qq M P ≡ 1 [MOD N] := by
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim hN
  have h1 : φ ζ = ζ := mem_Gal_cyc.1 (le hφ.1) ζ hζ.pow_eq_one
  have h2 := FrobeniusMonomialShape.frob_root NP hφ hζ.pow_eq_one
  rw [h1] at h2
  have q1 : 1 ≤ GaloisComparison.qq M P := (WeilDeligneTheory.one_lt_residueCard₁₃ M P).le
  have z0 : ζ ≠ 0 := hζ.ne_zero hN.ne_zero
  have e : ζ ^ (GaloisComparison.qq M P - 1) = 1 := by
    apply mul_right_cancel₀ z0
    rw [one_mul, ← pow_succ, Nat.sub_add_cancel q1]
    exact h2.symm
  exact ((Nat.modEq_iff_dvd' q1).2 ((hζ.pow_eq_one_iff_dvd _).1 e)).symm

end ClearedFamilyPolarisation

namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

lemma irr_iso {F : Type} [Field F] {m : ℕ} {H : Subgroup G} {r r' : Rep m F} (iso : Iso H r r') (i : Irr H r) : Irr H r' := by
  obtain ⟨X, hX⟩ := iso
  intro V hV
  have e1 : ∀ w : Fin m → F, X.val *ᵥ (X⁻¹.val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel]
    simp
  rcases i (V.comap (Matrix.mulVecLin X.val)) (fun h hh v hv => by
    have hv' : X.val *ᵥ v ∈ V := hv
    have := hV h hh _ hv'
    rw [hX h hh] at this
    show X.val *ᵥ ((r h).val *ᵥ v) ∈ V
    have e2 : (X * r h * X⁻¹).val *ᵥ (X.val *ᵥ v) = X.val *ᵥ ((r h).val *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
      simp
    exact e2 ▸ this) with e | e
  · left
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    have : X⁻¹.val *ᵥ w ∈ V.comap (Matrix.mulVecLin X.val) := by
      show X.val *ᵥ (X⁻¹.val *ᵥ w) ∈ V
      rw [e1]; exact hw
    rw [e] at this
    have z := (Submodule.mem_bot _).1 this
    rw [← e1 w, z, Matrix.mulVec_zero]
  · right
    refine (Submodule.eq_top_iff').2 fun w => ?_
    have : X⁻¹.val *ᵥ w ∈ V.comap (Matrix.mulVecLin X.val) := e ▸ Submodule.mem_top
    have h2 : X.val *ᵥ (X⁻¹.val *ᵥ w) ∈ V := this
    rwa [e1] at h2

lemma relIndex_of {n : ℕ} {H₁ H₂ : Subgroup G} {σ : Fin n → G} (hσ : ∀ i, σ i ∈ H₂)
    (h : ∀ g ∈ H₂, ∃! j, (σ j)⁻¹ * g ∈ H₁) : H₁.relIndex H₂ = n := by
  have bij : Function.Bijective fun j : Fin n => (QuotientGroup.mk (⟨σ j, hσ j⟩ : H₂) : H₂ ⧸ H₁.subgroupOf H₂) := by
    constructor
    · intro i j e
      have m : (σ i)⁻¹ * σ j ∈ H₁ := by
        have := QuotientGroup.eq.1 e
        simpa [Subgroup.mem_subgroupOf] using this
      have a := (h _ (hσ j)).unique m (by rw [inv_mul_cancel]; exact H₁.one_mem)
      exact a
    · intro q
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, hj, -⟩ := h g hg
      refine ⟨j, QuotientGroup.eq.2 ?_⟩
      simpa [Subgroup.mem_subgroupOf] using hj
  have := Nat.card_congr (Equiv.ofBijective _ bij)
  rw [Nat.card_fin] at this
  exact this.symm

lemma comm_cyc {N : ℕ} (hN : N.Prime) {s g : G} : s * g * s⁻¹ * g⁻¹ ∈ Gal (cyc N) := by
  obtain ⟨a, ha⟩ := SolubleExtensionTower.exists_actsOnRootsOfUnityByPow_of_prime hN s
  obtain ⟨b, hb⟩ := SolubleExtensionTower.exists_actsOnRootsOfUnityByPow_of_prime hN g
  have e : ∀ z : Qb, z ^ N = 1 → (s * g) z = (g * s) z := fun z hz => by
    show s (g z) = g (s z)
    rw [hb z hz, map_pow, ha z hz, map_pow, hb z hz, ← pow_mul, ← pow_mul, mul_comm]
  refine mem_Gal_cyc.2 fun z hz => ?_
  have hy : ((g * s)⁻¹ z) ^ N = 1 := by
    rw [← map_pow, hz, map_one]
  have := e _ hy
  have e2 : s * g * s⁻¹ * g⁻¹ = (s * g) * (g * s)⁻¹ := by group
  rw [e2]
  show (s * g) ((g * s)⁻¹ z) = z
  rw [this]
  show (g * s) ((g * s)⁻¹ z) = z
  simp

lemma conj_mem_gal_cyclotomic {N : ℕ} (g h : G) (hh : h ∈ Gal (cyc N)) : g * h * g⁻¹ ∈ Gal (cyc N) := by
  refine mem_Gal_cyc.2 fun z hz => ?_
  have hy : (g⁻¹ z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  show g (h (g⁻¹ z)) = z
  rw [mem_Gal_cyc.1 hh _ hy]
  show (g * g⁻¹) z = z
  simp

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma fM : Fd (K ⊔ cyc N) := CyclotomicCyclicStep.fd_M t.b.sw.par t.b.sw.prime t.fd (t.b.k0 t.fd t.lk)
lemma lM : Lp ⊔ L ≤ K ⊔ cyc N := t.lk.trans le_sup_left

lemma tr_M {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) {φ : G} (hφ : IsFrob (K ⊔ cyc N) P φ) {k : ℕ} (k0 : 0 < k) :
    ιp (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) (φ⁻¹ ^ k)).val.trace =
      ιl (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (φ⁻¹ ^ k)).val.trace := by
  have b := t.b
  have fM := t.fM
  have lM := t.lM
  have := hP
  have fd := b.fd fM lM
  obtain ⟨h0, h1, uP, uL, cmp, -⟩ := b.off P hP o
  have hq : GaloisComparison.qq (K ⊔ cyc N) P ≡ 1 [MOD N] := residueCard_modEq_one_of_le_gal_cyclotomic b.sw.prime (b.o_N o) Gal_sup_le_right hφ
  have hr : GaloisComparison.qq (K ⊔ cyc N) P ^ k ≡ 1 [MOD N] := by simpa using hq.pow k
  have tl := tr_sc Fl fd (b.k0 fM lM) (b.ck fM lM) (b.τk fM lM) b.m0 b.hc b.hτ hP (b.o_l o) (b.o_N o) h0 h1 hφ k0 hr
  have tp := tr_sc Fp fd (b.k0 fM lM) (b.ck fM lM) (b.τk fM lM) b.m0 b.hc b.hτ hP (b.o_p o) (b.o_N o) h0 h1 hφ k0 hr
  rw [gen_tw_tr, gen_tw_tr, tl, tp]
  have leLM : L ≤ K ⊔ cyc N := le_sup_right.trans lM
  obtain ⟨ψ₀, hψ⟩ := WeilDeligneTheory.ex_frob L P
  obtain ⟨f, -, hqf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ leLM P
  have homl : IsHom (Gal L) ψl := (hf.isCharacter_of_isRep₂ b.sw.ψrl).1
  have homp : IsHom (Gal L) ψp := (hf.isCharacter_of_isRep₂ b.sw.ψrp).1
  have el := frob_gen leLM homl hqf (fun g hg => c1_one (uL g hg)) hφ hψ
  have ep := frob_gen leLM homp hqf (fun g hg => c1_one (uP g hg)) hφ hψ
  have A : cu ιp (ψp ψ₀⁻¹) = cu ιl (ψl ψ₀⁻¹) := Units.ext (cmp ψ₀ hψ)
  have mφ : φ⁻¹ ∈ Gal L := Gal_anti leLM (inv_mem hφ.1)
  have B' : cu ιp (ψp (φ⁻¹ ^ k))⁻¹ = cu ιl (ψl (φ⁻¹ ^ k))⁻¹ := by
    rw [homp.pow mφ, homl.pow mφ, ep, el, map_inv, map_inv, map_pow, map_pow, map_pow, map_pow, A]
  have B2 := congrArg (fun x : ℂˣ => (x : ℂ)) B'
  simp only [coe_complexUnit_eq] at B2
  rw [map_mul, map_mul, B2, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg, map_one, map_one, b.sw.comp]

theorem charpoly_eq_on_gal_sup_cyclotomic [NumberField K] {π : Cusp K (Fin n)} {R : Rep n (Ol p)} (aR : IsAttachedIntegerExponent π ιp (hf n) R)
    (aV : IsAttachedIntegerExponent π ιl (hf n) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
    ∀ g ∈ Gal (K ⊔ cyc N), (gen R g).val.charpoly =
      (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val.charpoly := fun g hg => by
  have b := t.b
  have fM := t.fM
  have lM := t.lM
  have fd := b.fd fM lM
  have rVp := b.rVp t.fd t.lk
  obtain ⟨rR, BR, hBR⟩ := aR
  obtain ⟨rV, BV, hBV⟩ := aV
  have cR : ContinuousOn (fun g : G => (gen R g).val) (Gal (K ⊔ cyc N) : Set G) := (rR.mono (Gal_anti le_sup_left)).2
  have cV : ContinuousOn (fun g : G => (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val) (Gal (K ⊔ cyc N) : Set G) :=
    (rVp.mono (Gal_anti le_sup_left)).2
  refine ka.charpoly_eq_of_trace_pow_eq₂ ιp.toRingHom fun k => ?_
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.dense_frob ka.cheb fd (f := fun g => ((gen R g).val ^ k).trace)
    (f' := fun g => ((gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val ^ k).trace)
    (((continuous_pow k).matrix_trace).comp_continuousOn cR) (((continuous_pow k).matrix_trace).comp_continuousOn cV)
    ⟨B ∪ BR ∪ BV, fun P hP o φ hφ => ?_⟩ hg
  have oB : Off B P := fun q hq => o q (Finset.mem_union_left _ (Finset.mem_union_left _ hq))
  have oR : Off BR P := fun q hq => o q (Finset.mem_union_left _ (Finset.mem_union_right _ hq))
  have oV : Off BV P := fun q hq => o q (Finset.mem_union_right _ hq)
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · simp
  have e1 := trace_frob_pow_compatible hP (le_sup_left : K ≤ K ⊔ cyc N) rR rV (hBR P hP oR).2 (hBV P hP oV).2 hφ k
  have e2 := t.tr_M hP oB hφ k0
  have mφ : φ⁻¹ ∈ Gal K := Gal_anti le_sup_left (inv_mem hφ.1)
  have p1 : (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) φ⁻¹).val ^ k =
      (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (φ⁻¹ ^ k)).val := by
    rw [rV.1.gen.pow mφ, Units.val_pow_eq_pow_val]
  have p2 : (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) φ⁻¹).val ^ k =
      (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) (φ⁻¹ ^ k)).val := by
    rw [rVp.1.gen.pow mφ, Units.val_pow_eq_pow_val]
  apply ιp.injective
  show ιp _ = ιp _
  rw [e1, p1, p2, e2]

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ}

lemma cuspidal_condition_of_odd_rank (hLo : PolarisedDeformation.K.Lo) {K : Fld} [NumberField K] {ρ : Cusp K (Fin n)} (fd : Fd K) (od : Odd n) (one : 1 < n)
    (w0 : W0 ρ) (gd : Gd ρ) : Rg ρ := by
  have lo := hLo n K ρ ⊤ (by omega) fd w0.1.1
  exact ⟨od, one, fd, w0.1, lo.2.1 1 one_pos od (lo.1.1 w0).2, gd⟩

namespace Top
variable {K : Fld} (t : Top ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K)
include t

lemma reduction_twist_irreducible : Irr (Gal K ⊓ Gal (cyc p)) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) := by
  have b := t.b
  have ir := (b.sw.im K t.baseField_le_towerField t.fK fun P hP => t.decomposition_le_gal hP).2
  have i0 : Irr (Gal K ⊓ Gal (cyc p)) (red (TensorProductLifting.tw r ψp)) := by
    rw [CharacterTwistImage.red_tw]
    exact CharacterTwistImage.irr_tw _ ir
  have i1 := CharacterTwistImage.irr_tw (fun g => CharacterTwistImage.residueUnit₃ p (ψp g)⁻¹) (CharacterTwistImage.irr_tw η i0)
  have i2 := irr_iso (CharacterTwistImage.iso_tw (fun g => CharacterTwistImage.residueUnit₃ p (ψp g)⁻¹)
    (iso_mono (inf_le_left.trans (Gal_anti t.lk)) b.rs.isoP)) i1
  rw [CharacterTwistImage.red_tw]
  exact i2

theorem padic [NumberField K] (hCl : T.Cliff) (hAt : PolarisedDeformation.K.At) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hLo : PolarisedDeformation.K.Lo) (hGt : PolarisedDeformation.K.InertialTypeCompatibility)
    {π π' : Cusp K (Fin n)} (w0 : W0 π) (aV : IsAttachedIntegerExponent π ιl (hf n) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) (w0' : W0 π')
    (a' : IsAttachedIntegerExponent π' ιl (hf n) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) (sc' : ∀ P ∈ D, IsSupercuspidalAt₂ π' P)
    (ty : ∀ P ∈ D, TyG ιl K P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) N)
    (sph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ RemainingBadPlaces l D B → Sph π P) (ut : ∀ P ∈ D, IsUnramifiedTwistAt π π' P)
    (pot : ∀ P ∈ D, ∃ X, IsPotentiallyPrincipalSeries π' P X) (sph' : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph π' P)
    (ir' : Irr (Gal K ⊓ Gal (cyc l)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')))) :
    Rg π ∧ (∀ P ∈ D, HasLargePrimeOrderType π p P) ∧ IsAttachedIntegerExponent π ιp (hf n) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) := by
  have b := t.b
  have sw := b.sw
  have fd := t.fd
  have lk := t.lk
  have par := sw.par
  have n0 := par.np.pos
  have od := par.np.odd_of_ne_two par.n2
  have one := par.np.one_lt
  have rg' : Rg π' := cuspidal_condition_of_odd_rank hLo fd od one w0' fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (t.dvK.spl P h)
    · exact .inr (sph' P hP h)
  have rg : Rg π := cuspidal_condition_of_odd_rank hLo fd od one w0 fun P hP => by
    by_cases h : P ∈ D
    · exact .inl (t.dvK.spl P h)
    · by_cases h' : P ∈ RemainingBadPlaces l D B
      · exact .inl (t.kU P h').1
      · exact .inr (sph P hP h h')
  have ss' : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) :=
    CharacterTwistImage.semis_of_irr (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left ir'))
  have ty1' : ∀ P ∈ D, HasLargePrimeOrderType π' p P := fun P hP => by
    obtain ⟨pe, J, el, mx, nl, ϑ, tm, cp, oq, inT⟩ := ty P hP
    obtain ⟨P', h', -, far⟩ := mh1.two_far t.two mx
    have gt := (hGt l n K ιl π' _ P P' rg' a' (t.dvK.spl _ h') (sc' _ h') (t.dvK.ne _ h') far ss' mx nl).1
    obtain ⟨X, hX⟩ := pot P hP
    exact ⟨N, ϑ, pe, J, fun e => sw.pN (e ▸ dvd_refl _), tm, cp, oq, (gt X hX).2 _ inT⟩
  have ty1 : ∀ P ∈ D, HasLargePrimeOrderType π p P := fun P hP => CharacterTwistImage.type_of_unramified_twist hLo n0 fd w0'.1.1 w0.1.1 (ut P hP) (ty1' P hP)
  obtain ⟨R, aR, iR⟩ := CharacterTwistImage.exists_attached_irreducible_of_type hG hLo ιp rg ty1 t.dvP t.two
  have cpM := t.charpoly_eq_on_gal_sup_cyclotomic aR aV
  obtain ⟨P₁, h₁, -⟩ := id t.two
  have cmp := (hG p n K ιp π P₁ rg (t.dvP.spl _ h₁) (mm1.lo_sc hLo rg (ty1 _ h₁)) (t.dvP.ne _ h₁)).1 R aR
    (CharacterTwistImage.semis_of_irr iR)
  have mx := t.dvK.max P₁ h₁
  have := mx
  have := t.fK
  have := mx.isPrime
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P₁
  obtain ⟨σ, hσ⟩ := FrobeniusMonomialShape.exists_sig (u := u) sw.prime n0 (sw.dN P₁ h₁) hφ par.ord
    (ty P₁ h₁).2.2.2.2.2.choose_spec.2.2.1
  have k0 := b.k0 fd lk
  have idx : (Gal (K ⊔ cyc N)).relIndex (Gal K) = n :=
    relIndex_of (fun i => (hσ i).1) (CyclotomicCyclicStep.cos_M par sw.prime k0 hσ)
  have gal : GalOver (kp K) (K ⊔ cyc N) := ⟨inf_le_left.trans le_sup_left, fun g hg h hh =>
    mem_Gal_sup.2 ⟨mh1.conj_mem_gal_of_cm_kp fd.1 hg (Gal_sup_le_left hh), conj_mem_gal_cyclotomic g h (Gal_sup_le_right hh)⟩⟩
  have cm : ∀ s ∈ Gal (kp K), ∀ g ∈ Gal K, s * g * s⁻¹ * g⁻¹ ∈ Gal (K ⊔ cyc N) := fun s hs g hg =>
    mem_Gal_sup.2 ⟨(Gal K).mul_mem (mh1.conj_mem_gal_of_cm_kp fd.1 hs hg) ((Gal K).inv_mem hg), comm_cyc sw.prime⟩
  obtain ⟨c', hc⟩ := hu.conj_ex
  have rVp := b.rVp fd lk
  have cl := hCl p n (n - 1) K (K ⊔ cyc N) R _ par.np par.n2 gal le_sup_left idx cm ⟨c', hu.conj_mem hc, fd.1.cx c' hc⟩ aR.1 rVp
    iR (CharacterTwistImage.semis_of_irr (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left t.reduction_twist_irreducible))) cmp.1 (b.polarised_twist_at_p fd lk) cpM
  exact ⟨rg, ty1, (hAt p n K ιp π (hf n) R n0 w0.1.1 aR).2.2.2.2.1 _ rVp cl
    ⟨B, fun P hP o g hg => b.uVp hP o g ⟨hg.1, Gal_anti lk hg.2⟩⟩⟩

end Top
end ClearedFamilyPolarisation
end DworkFamily
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
open PolarisedDeformation
namespace ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {D : Set (Ideal Zb)} {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {m : ℕ} {c₁ τ₁ : Zb}

theorem b0_ex (S : ChangeOfPrimeHypotheses N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c D r ψp ψl)
    (Rs : ResOut N L D p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η') (m0 : 0 < m) (ml : ¬ l ∣ m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) :
    ∃ B, B0 ιp ιl Fp Fl C L c D r ψp ψl Lp τ η η' m c₁ τ₁ B := by
  have mne : (m : Qb) ≠ 0 := by exact_mod_cast m0.ne'
  have hc' : algebraMap Zb Qb c₁ = c * (m : Qb) ^ N := hc
  have hτ' : algebraMap Zb Qb τ₁ = τ * m := hτ
  have z1 : c₁ ≠ 0 := fun e => by
    rw [e, map_zero] at hc'
    exact mul_ne_zero S.c0 (pow_ne_zero _ mne) hc'.symm
  have τne : τ ^ N ≠ c := by
    obtain ⟨P, hP, hl⟩ := ex_over (Fact.out : l.Prime)
    exact sub_ne_zero.1 (Rs.good P hP hl).2.1
  have z2 : τ₁ ^ N - c₁ ≠ 0 := fun e => by
    have h := congrArg (algebraMap Zb Qb) e
    rw [map_sub, map_pow, hτ', hc', map_zero, mul_pow, ← sub_mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact τne (sub_eq_zero.1 h)
    · exact pow_ne_zero _ mne h
  obtain ⟨B₁, h₁⟩ := good_off N z1 z2
  obtain ⟨B₂, h₂⟩ := S.ψcmp
  obtain ⟨M, fM, hM⟩ := (CharacterTwistImage.cd_teichmullerUnitLift Rs.cdL).sm
  obtain ⟨B₃, h₃⟩ := CharacterTwistImage.ram_B fM
  obtain ⟨B₄, h₄⟩ := S.dvl.fin
  refine ⟨B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ {l, p, N}, S, Rs, m0, ml, hc, hτ, by simp, by simp, by simp, fun P hP o => ?_, fun P hP o => ?_⟩
  · exact h₄ P hP fun q hq => o q (by simp [hq])
  · have o1 : Off B₁ P := fun q hq => o q (by simp [hq])
    have o2 : Off B₂ P := fun q hq => o q (by simp [hq])
    have o3 : Off B₃ P := fun q hq => o q (by simp [hq])
    have pP : (p : Zb) ∉ P := o p (by simp) Fact.out
    have lP : (l : Zb) ∉ P := o l (by simp) Fact.out
    obtain ⟨a1, a2⟩ := h₁ P hP o1
    obtain ⟨a3, a4, a5⟩ := h₂ P hP o2 pP lP
    exact ⟨a1, a2, a3, a4, a5, fun g hg => hM g hg.2 (h₃ P hP o3 hg.1)⟩

end ClearedFamilyPolarisation
namespace T
open ClearedFamilyPolarisation

theorem dworkFibreAutomorphicOverTower_of_laws (hJU : UnipotentJordanForm) (hQU : GrothendieckQuasiUnipotence) (hSeed : FermatFibreInducedAutomorphy) (hBig : InducedRepIrreducibleAdequate) (hFW : CrystallineLiftWeightsConstant) (hCl : Cliff) (hL2 : PolarisedDeformation.L2)
    (hFl : PolarisedDeformation.K.Fl) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) (hGt : PolarisedDeformation.K.InertialTypeCompatibility) (hG : PolarisedDeformation.K.GaloisCompatibilityAwayFromEll) (hTy : PolarisedDeformation.K.TypeIrreducibleModEll)
    (hS : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D) : DworkFibreAutomorphicOverTower := by
  intro N n
  obtain ⟨C₂, h₂⟩ := hL2 n
  obtain ⟨C₁, h₁⟩ := hFW n (N - 2)
  refine ⟨C₂ + C₁ + 2 * n + 1, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c D r ψp ψl Lp τ η η' S l1 Rs
  have lp : l.Prime := Fact.out
  have pp : p.Prime := Fact.out
  have lC := S.lC
  have N0 := S.prime.pos
  obtain ⟨m, c₁, τ₁, m0, ml, hc, hτ⟩ := scale_ex lp N N0 (c := c) (τ := τ) (fun P hP hl => (S.cl P hP hl).2.1)
    (fun P hP hl => (Rs.good P hP hl).1)
  obtain ⟨B, b⟩ := b0_ex S Rs m0 ml hc hτ
  have fL := b.fL
  obtain ⟨K, tw, fK, kD, kO, kU⟩ := top_ex (n := n) (L' := Lp ⊔ L) (Vl := TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)
    (R' := TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (D := D) (B := B) hQU hFl fL (b.rVl fL le_rfl) (b.rR fL le_rfl) b.lB
    (fun P hP => ⟨S.dvl.max P hP, b.NotOffOfMem P hP, S.dvl.ne P hP⟩)
    (fun P hP g hg => S.dvl.inv P hP g (Gal_anti (mh1.maximalReal_mono le_sup_right) hg)) (q := l * p * N)
    (Nat.mul_pos (Nat.mul_pos lp.pos pp.pos) N0)
  have t : Top ιp ιl Fp Fl (C₂ + C₁ + 2 * n + 1) L c D r ψp ψl Lp τ η η' m c₁ τ₁ B K := ⟨b, tw, fK, kD, kO, kU⟩
  have nf : NumberField K := mt1.nf fK
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) K P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) :=
    fun P hP hl => t.box_twisted_dworkFibre hLw hP hl hS fun R R' μ => h₁ l K P R R' μ (by omega)
  have h2 : Top.L2h n C₂ := fun l _ K _ ι π' R' D Y a b c d e f => (h₂ l K ι π' R' D Y a b c d e f).1
  obtain ⟨π, π', w0, aV, w0', a', sc', ty, sph, ut, iw, pot, sph', ir'⟩ :=
    t.lift hJU hSeed hBig hTy hLw hS hFl hLo h2 (by omega) (by omega) box
  obtain ⟨rg, ty1, att⟩ := t.padic hCl hAt hG hLo hGt w0 aV w0' a' sc' ty sph ut pot sph' ir'
  have dU := t.dvU
  have inU : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → P ∈ RemainingBadPlaces l D B := fun P hP h =>
    ⟨hP, fun o => o p b.pB pp h, fun z => t.dvP.ne P z h, fun z =>
      not_mem_nat hP lp z (fun d => S.pl ((Nat.prime_dvd_prime_iff_eq lp pp).1 d).symm) h⟩
  refine ⟨K, nf, π, {P | P ∈ RemainingBadPlaces l D B ∧ (p : Zb) ∉ P}, t.twr, fun P hP g hg => ?_, rg, w0, att, ty1,
    fun P hP => mm1.lo_sc hLo rg (ty1 P hP), ⟨fun P h => h.1.1, fun P h => (t.kU P h.1).1, fun P h => h.2,
      ⟨B, fun P h => h.1.2.1⟩, fun P h g hg => ⟨dU.inv P h.1 g hg, fun z => h.2 (mh1.nat_mem_smul.1 z)⟩⟩,
    Set.disjoint_left.2 fun P h z => z.1.2.2.1 h, fun P h => ⟨iw P h.1, t.decomposition_le_gal_cyclotomic h.1⟩,
    fun P hP h => ⟨(t.kU P (inU P hP h)).1, iw P (inU P hP h)⟩, fun P hP nD nU nP => sph P hP nD fun z => nU ⟨z, nP⟩⟩
  have : g ∈ loc K P := by rw [(t.kD P hP).2]; exact hg
  exact this.2

end T
end DworkFamily

end
end
