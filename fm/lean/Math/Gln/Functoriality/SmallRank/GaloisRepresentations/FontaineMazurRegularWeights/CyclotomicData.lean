import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.Hypotheses
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.PrimeSwitchCompositumData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}

structure B1 (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (C : ℕ)
    (L : Fld) [NumberField L] (c : Qb) (r : Rep n (Ol p)) (ψp : G → (Ol p)ˣ)
    (ψl : G → (Ol l)ˣ) (Lp : Fld) (τ : Qb) (η : G → (kl p)ˣ) (η' : G → (kl l)ˣ) (D₀ : Set (Ideal Zb)) (e m : ℕ)
    (c₁ τ₁ : Zb) (B : Finset ℕ) (μ : HodgeTateWeightFamily p) : Prop where
  sw : PrimeSwitchDataRegular N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ
  rs : ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η'
  bo : BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η'
  m0 : 0 < m
  ml : ¬ l ∣ m
  hc : (c₁ : Qb) = c * (m : Qb) ^ N
  hτ : (τ₁ : Qb) = τ * m
  lB : l ∈ B
  pB : p ∈ B
  PrimeDivisorsMemRegular : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ B
  off : ∀ P : Ideal Zb, P.IsMaximal → Off B P → c₁ ∉ P ∧ τ₁ ^ N - c₁ ∉ P ∧ Unram L P (c1 ψp) ∧ Unram L P (c1 ψl) ∧
    (∀ φ, IsFrob L P φ → ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)) ∧
    ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), CharacterTwistImage.teichmullerUnitLift l (η' g) = 1
  off2 : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram L P r ∧ ∀ g ∈ Ine P ⊓ Gal (Lp ⊔ L), CharacterTwistImage.teichmullerUnitLift p (η g) = 1

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ)
include b

lemma fL : Fd (Lp ⊔ L) := hg.fd_tr b.sw.fd b.rs.tr
lemma lp : l.Prime := Fact.out
lemma N0 : 0 < N := (by have := b.sw.par.three; omega)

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

lemma isCharacter_inv_cyclotomicDataChar : TensorProductLifting.IsCh (Gal k) fun g => (ψl g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk))))
lemma chp : TensorProductLifting.IsCh (Gal k) fun g => (ψp g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrp.mono (Gal_anti (le_sup_right.trans lk))))
lemma isConjDualFiniteOrderChar_teichmullerLift : IsConjDualFiniteOrderChar k fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) := CharacterTwistImage.isConjDualFiniteOrderChar_mono b.fL fk lk (CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdL)
lemma chη : TensorProductLifting.IsCh (Gal k) fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) :=
  CharacterTwistImage.isCh_of_isHom_of_sm (b.isConjDualFiniteOrderChar_teichmullerLift fk lk).hom (b.isConjDualFiniteOrderChar_teichmullerLift fk lk).sm
lemma isCharacter_gal_chi : TensorProductLifting.IsCh (Gal k) (chi ψl η') := WeilDeligneTheory.A.isWeilCharacter_mul (b.isCharacter_inv_cyclotomicDataChar fk lk) (b.chη fk lk)

lemma rVl : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rl fk lk) (b.isCharacter_inv_cyclotomicDataChar fk lk)
lemma rW : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_inv_cyclotomicDataChar fk lk)
lemma rR : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_gal_chi fk lk)
lemma rVp : IsRep (Gal k) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rp fk lk) (b.chp fk lk)

lemma out_L {s : G} (hs : s ∈ Gal (kp k)) (sn : s ∉ Gal k) : s ∈ Gal (kp L) ∧ s ∉ Gal L :=
  ⟨Gal_anti (mh1.maximalReal_mono (le_sup_right.trans lk)) hs, fun z => sn (BrauerDescentCMFields.cm_key b.sw.fd fk (le_sup_right.trans lk) ⟨hs, z⟩)⟩

lemma polarised_twist_at_l : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :=
  pol_psi' Fl b.sw.par fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (b.τkp fk lk) b.sw.c0 b.τne
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
lemma polarised_twist_at_p : Pol (kp k) k (eps p) (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) :=
  pol_psi' Fp b.sw.par fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (b.τkp fk lk) b.sw.c0 b.τne
    (hf.isCharacter_of_isRep₂ (b.sw.ψrp.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.psiConjugateDual s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
lemma polarised_twisted_fermat_fibre_regular : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := pol_psi' Fl (τ := 0) b.sw.par fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
  have := CharacterTwistImage.pol_tw (b.isConjDualFiniteOrderChar_teichmullerLift fk lk) h
  rwa [CharacterTwistImage.tw_tw] at this

end B1

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ)
include b

lemma cast_ne_zero_in_algClosure : (m : Qb) ≠ 0 := by exact_mod_cast b.m0.ne'
lemma c₁ne : (c₁ : Qb) ≠ 0 := by
  rw [b.hc]
  exact mul_ne_zero b.sw.c0 (pow_ne_zero _ b.cast_ne_zero_in_algClosure)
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
    exact pow_ne_zero _ b.cast_ne_zero_in_algClosure this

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

lemma fK : FiniteDimensional ℚ (Lp ⊔ L : Fld) := b.fL.1.fd
lemma decl {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : Dec P ≤ Gal (Lp ⊔ L) := fun g hg => by
  have h0 := b.sw.lsplit P hP hl hg
  exact mem_Gal_sup.2 ⟨b.rs.splL P hP hl ⟨hg, Gal_anti (inf_le_left : kp L ≤ L) h0⟩, h0⟩
lemma omD {P : Ideal Zb} (hP : P.IsMaximal) (h : (l : Zb) ∈ P) {g : G} (hg : g ∈ loc (Lp ⊔ L) P) :
    CharacterTwistImage.teichmullerUnitLift l (η' g) = 1 := by
  rw [b.rs.trivL P hP (.inr h) g hg, map_one]

lemma o_l {P : Ideal Zb} (o : Off B P) : (l : Zb) ∉ P := o l b.lB b.lp
lemma o_p {P : Ideal Zb} (o : Off B P) : (p : Zb) ∉ P := o p b.pB Fact.out
lemma o_N {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : (N : Zb) ∉ P := fun z => by
  obtain ⟨q, hq, hqP⟩ := CyclotomicCyclicStep.prime_in hP
  by_cases d : q ∣ N
  · exact o q (b.PrimeDivisorsMemRegular q hq d) hq hqP
  · exact not_mem_nat hP hq hqP d z

lemma uVl {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := fun g hg => by
  obtain ⟨h0, h1, -, u2, -⟩ := b.off P hP o
  have fk := b.fL
  have e : (ψl g)⁻¹ = 1 := by rw [c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), inv_one]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (b.τk fk le_rfl) b.m0 b.hc b.hτ hP (b.o_l o) (b.o_N hP o) h0 h1 g hg

lemma uVp {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) := fun g hg => by
  obtain ⟨h0, h1, u2, -⟩ := b.off P hP o
  have fk := b.fL
  have e : (ψp g)⁻¹ = 1 := by rw [c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), inv_one]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fp (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (b.τk fk le_rfl) b.m0 b.hc b.hτ hP (b.o_p o) (b.o_N hP o) h0 h1 g hg

lemma uR {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) : Unram (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := fun g hg => by
  obtain ⟨h0, -, -, u2, -, u3⟩ := b.off P hP o
  have fk := b.fL
  have e : chi ψl η' g = 1 := by simp [chi, c1_one (u2 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩), u3 g hg]
  rw [CharacterTwistImage.tw_one e]
  exact unr_sc Fl (τ := 0) (τ₁ := 0) (b.fd fk le_rfl) (b.k0 fk le_rfl) (b.ck fk le_rfl) (zero_mem _) b.m0 b.hc b.hz hP (b.o_l o) (b.o_N hP o) h0 (b.neg_c h0) g hg


variable (hLw : LocalLiftingRing.Laws PadicHodge.D) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
include hLw hP hl

lemma NP : (N : Zb) ∉ P := not_mem_nat hP b.lp hl b.sw.lN
lemma tK : LocalLiftingRing.At l (Lp ⊔ L) P := ⟨b.fK, hP, hl⟩
lemma place_condition_over_prime : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hl⟩

lemma boxτ : TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P (Fl.R c τ) := by
  have a := b.atl hP hl
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  exact box_sc Fl hLw (b.fd fd lk) (b.k0 fd lk) (b.ck fd lk) (b.τk fd lk) b.m0 b.hc b.hτ hP hl (b.NP hLw hP hl) a.1 a.2
    (b.rl fd lk) (Fl.rep (Lp ⊔ L) c₁ τ₁ (b.fd fd lk) (b.k0 fd lk) (mem_c (b.ck fd lk) b.hc) (mem_t (b.τk fd lk) b.hτ) b.c₁ne b.τ₁ne)

lemma box0 : TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P (Fl.R c 0) := by
  have a := b.atl hP hl
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  exact box_sc Fl (τ := 0) (τ₁ := 0) hLw (b.fd fd lk) (b.k0 fd lk) (b.ck fd lk) (zero_mem _) b.m0 b.hc b.hz hP hl (b.NP hLw hP hl) a.1
    (b.neg_c a.1) (b.r0 fd lk) (Fl.rep (Lp ⊔ L) c₁ _ (b.fd fd lk) (b.k0 fd lk) (mem_c (b.ck fd lk) b.hc) (zero_mem _) b.c₁ne (by
      show (algebraMap Zb Qb 0) ^ N ≠ _
      rw [map_zero, zero_pow b.N0.ne']
      exact b.c₁ne.symm))

lemma isoRed : Iso (loc (Lp ⊔ L) P) (red (Fl.R c τ)) (red (Fl.R c 0)) := by
  obtain ⟨X, hX⟩ := b.rs.isoL
  refine iso_symm ⟨X, fun g hg => ?_⟩
  have gL : g ∈ loc (Lp ⊔ L) P := ⟨hg.1, Gal_anti (le_rfl : Lp ⊔ L ≤ Lp ⊔ L) hg.2⟩
  rw [hX g gL.2, CharacterTwistImage.tw_one (b.rs.trivL P hP (.inr hl) g gL)]

lemma dη : PadicHodge.D.dR n l (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n) := by
  have r0 : IsRep (Gal L) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) :=
    AutomorphicRepresentationsGL.rep_tw (Fl.rep L c 0 inferInstance b.sw.k0 ((inf_le_left : kp L ≤ L) b.sw.const_mem_plusField) (zero_mem _) b.sw.c0
      (by rw [zero_pow b.N0.ne']; exact b.sw.c0.symm)) (WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ b.sw.ψrl))
  exact (hLw.res n l L (Lp ⊔ L) P _ _ (b.place_condition_over_prime hLw hP hl) (b.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti (le_sup_right : L ≤ Lp ⊔ L))) (r0.mono loc_le)
    ((b.rW b.fL (le_rfl : Lp ⊔ L ≤ Lp ⊔ L)).mono loc_le) ⟨1, fun g _ => by simp⟩).2 _ (b.sw.wtW P hP hl)

lemma crisψ (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris 1 l (Lp ⊔ L) P (c1 fun g => (ψl g)⁻¹) := by
  have i1 : IsRep (loc (Lp ⊔ L) P) (c1 ψl) := hu.isRep_mono loc_le (b.sw.ψrl.mono (Gal_anti (le_sup_right : L ≤ Lp ⊔ L)))
  have c := (hLw.res 1 l L (Lp ⊔ L) P (c1 ψl) (c1 ψl) (b.place_condition_over_prime hLw hP hl) (b.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti (le_sup_right : L ≤ Lp ⊔ L)))
    (b.sw.ψrl.mono loc_le) i1 ⟨1, fun g _ => by simp⟩).1 (b.sw.ψl1 P hP hl)
  exact cris_inv hS (b.tK hLw hP hl) i1 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv_cyclotomicDataChar b.fL (le_rfl : Lp ⊔ L ≤ Lp ⊔ L)))) c

lemma box_twisted_family_fibre_regular (hS : PolarisedDeformation.K.Sim) (hw : ∀ (R R' : Rep n (Ol l)) (μ : HodgeTateWeightFamily l), LocalLiftingRing.At l (Lp ⊔ L) P → Dec P ≤ Gal (Lp ⊔ L) → IsRep (loc (Lp ⊔ L) P) R →
      IsRep (loc (Lp ⊔ L) P) R' → Iso (loc (Lp ⊔ L) P) (red R) (red R') → TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P R → TameTaylorWilesSystems.Box n (N - 2) (Lp ⊔ L) P R' →
      PadicHodge.D.dR n l (Lp ⊔ L) P R' μ → PadicHodge.D.dR n l (Lp ⊔ L) P R μ) :
    TameTaylorWilesSystems.Box n (n - 1) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := by
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  have B0' := b.box0 (n := n) hLw hP hl
  have Bτ := b.boxτ hLw hP hl
  obtain ⟨c0, M, d0, -⟩ := id B0'
  have i1 := (b.rl fd lk).mono (loc_le (P := P))
  have i0 := (b.r0 fd lk).mono (loc_le (P := P))
  have d1 := hw _ _ M (b.tK hLw hP hl) (b.decl hP hl) i1 i0 (b.isoRed hLw hP hl) Bτ B0' d0
  exact box_tw hS hLw (b.tK hLw hP hl) i1 i0 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv_cyclotomicDataChar fd lk))) Bτ.1 (b.crisψ hLw hP hl hS) d1 d0
    (b.dη hLw hP hl) ((b.rVl fd lk).mono loc_le) ((b.rW fd lk).mono loc_le)

lemma crystalline_twisted_fermat_fibre_regular (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris n l (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
    PadicHodge.D.dR n l (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) (eta l n) := by
  have fd := b.fL
  have lk : Lp ⊔ L ≤ Lp ⊔ L := le_rfl
  have t' := b.tK hLw hP hl
  have iw := (b.rW fd lk).mono (loc_le (P := P))
  have h := hLw.res n l (Lp ⊔ L) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) t' t' le_rfl iw
    ((b.rR fd lk).mono loc_le) ⟨1, fun g hg => by
      have e := CharacterTwistImage.tw_congr (H := loc (Lp ⊔ L) P) (Fl.R c 0) (a := chi ψl η') (b := fun g => (ψl g)⁻¹) (fun g hg => by
        simp [chi, b.omD hP hl (g := g) ⟨hg.1, Gal_anti lk hg.2⟩]) g hg
      simp [gen, e]⟩
  exact ⟨h.1 (cris_tw hS t' ((b.r0 fd lk).mono loc_le) (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv_cyclotomicDataChar fd lk)))
    (b.box0 hLw hP hl).1 (b.crisψ hLw hP hl hS)), h.2 _ (b.dη hLw hP hl)⟩

end B1
end DworkFamily.X.PrimeSwitchCompositumData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.X.PrimeSwitchCompositumData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

lemma big_iso {l m : ℕ} [Fact l.Prime] {K : Fld} {r r₂ : Rep m (kl l)} (i : Iso (Gal K) r r₂) (b : Big K r) : Big K r₂ := by
  refine ⟨irr_iso (iso_mono inf_le_left i) b.1, ?_, b.2.2⟩
  obtain ⟨X, hX⟩ := i
  have e : r₂ '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G) =
      (fun g => X * g * X⁻¹) '' (r '' ((Gal K ⊓ Gal (cyc l) : Subgroup G) : Set G)) := by
    rw [Set.image_image]
    exact Set.image_congr fun g hg => hX g hg.1
  rw [e]
  exact TameTaylorWilesSystems.Ad.adequate_conj _ X b.2.1

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ)
include b

lemma residual_iso_twisted_fibres_regular : Iso (Gal (Lp ⊔ L)) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := b.rs.isoL
  have h2 := iso_symm (CharacterTwistImage.iso_tw (fun g => CharacterTwistImage.residueUnit₃ l (ψl g)⁻¹) h)
  rw [CharacterTwistImage.red_tw, CharacterTwistImage.red_tw]
  rw [CharacterTwistImage.tw_tw] at h2
  convert h2 using 2
  funext g
  simp only [chi, map_mul, CharacterTwistImage.residueUnit_teichmullerUnitLift]
  exact mul_comm _ _

lemma redR : red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) = TensorProductLifting.tw (red (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹)) η' := by
  rw [CharacterTwistImage.red_tw, CharacterTwistImage.red_tw, CharacterTwistImage.tw_tw]
  congr 1
  funext g
  simp only [chi, map_mul, CharacterTwistImage.residueUnit_teichmullerUnitLift]

lemma big_residual_twisted_fermat_fibre_regular : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  rw [b.redR]; exact b.bo.bigW
lemma big_residual_twisted_family_fibre_regular : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) := big_iso (iso_symm b.residual_iso_twisted_fibres_regular) b.big_residual_twisted_fermat_fibre_regular

lemma reduction_twist_teichmuller : red (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) = TensorProductLifting.tw (red r) η := by
  rw [CharacterTwistImage.red_tw]
  congr 1
  funext g
  simp only [CharacterTwistImage.residueUnit_teichmullerUnitLift]

lemma bigr : Big (Lp ⊔ L) (red (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g))) := by
  rw [b.reduction_twist_teichmuller]; exact b.bo.bigr
lemma iV : Iso (Gal (Lp ⊔ L)) (red (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g))) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) :=
  CharacterTwistImage.red_iso b.rs.isoP
lemma big_image_twisted_fibre_mod_p : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) := big_iso b.iV b.bigr

lemma char_mul_conj_eq_cyclotomic_pow {s : G} (hs : s ∈ Gal (kp (Lp ⊔ L))) (sn : s ∉ Gal (Lp ⊔ L)) {g : G} (hg : g ∈ Gal (Lp ⊔ L)) :
    ((chi ψl η' g : Ol l) : Ql l) * ((chi ψl η' (s * g * s⁻¹) : Ol l) : Ql l) = eps l g ^ (N - n - 1) := by
  obtain ⟨o1, o2⟩ := b.out_L b.fL le_rfl hs sn
  have H := b.sw.ψcd s o1 o2 g (Gal_anti le_sup_right hg)
  have cd := (b.isConjDualFiniteOrderChar_teichmullerLift b.fL le_rfl).cd s hs sn g hg
  have e : chi ψl η' g * chi ψl η' (s * g * s⁻¹) = (ψl g * ψl (s * g * s⁻¹))⁻¹ := by
    simp only [chi]
    rw [mul_mul_mul_comm, mul_comm (CharacterTwistImage.teichmullerUnitLift l (η' g)), cd, mul_one, mul_inv]
  rw [← coe_mul', e]
  have h := coe_inv' (ψl g * ψl (s * g * s⁻¹))
  rw [coe_mul' (ψl g)] at h
  generalize ((((ψl g * ψl (s * g * s⁻¹))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = y at h ⊢
  generalize ((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l) = a at h H
  linear_combination (-y) * H + (eps l g ^ (N - n - 1)) * h

lemma ex_g : ∃ g ∈ Gal (Lp ⊔ L), g ∉ Gal (cyc N) := by
  by_contra! H
  have sw := b.sw
  have par := sw.par
  have hN := RootOfUnityExponent.one_lt par
  have lL : Gal (Lp ⊔ L) ≤ Gal L := Gal_anti le_sup_right
  have fdL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨P₀, h₀, -⟩ := sw.two0
  obtain ⟨-, -, -, hP₀, -, ϑ₀, T₀, tc₀, hto₀, -⟩ := sw.tyW P₀ h₀
  have := hP₀.isPrime
  have := hP₀
  have heP : (e : Zb) ∉ P₀ := fun h => sw.ep.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc₀ (ha.prime_dvd_residue_card fdL hP₀ sw.ep h))
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P₀
  obtain ⟨σ, hσ⟩ := RootOfUnityExponent.ex_sig par sw.k0 hφ.1 (RootOfUnityExponent.frob_ne par sw.ep sw.eN heP hφ hto₀)
  have hσK : ∀ i, σ i ∈ Gal L := fun i => (hσ i).1
  have cL : c ∈ L := (inf_le_left : kp L ≤ L) sw.const_mem_plusField
  obtain ⟨θ, -, -, -, -, hθ, -, hind⟩ := Fl.fer L c fdL sw.k0 cL sw.c0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have : NumberField (L ⊔ cyc N : Fld) := hu.nf (RootOfUnityExponent.fd_M par hN sw.fd sw.k0)
  have Nr : da.Nor L (L ⊔ cyc N) := fun g hg h hh =>
    mem_Gal_sup.2 ⟨mul_mem (mul_mem hg (Gal_sup_le_left hh)) (inv_mem hg), conj_mem_gal_cyclotomic g h (Gal_sup_le_right hh)⟩
  have ir : Irr (Gal (Lp ⊔ L)) (gen (Fl.R c 0)) := by
    have i1 := b.big_residual_twisted_fermat_fibre_regular.1
    rw [CharacterTwistImage.red_tw] at i1
    have i2 := CharacterTwistImage.irr_tw (fun g => (CharacterTwistImage.residueUnit₃ l (chi ψl η' g))⁻¹) i1
    rw [CharacterTwistImage.tw_inv] at i2
    exact TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left i2)
  have r0 := b.r0 b.fL le_rfl
  refine no_comm par.np.one_lt r0.1.gen ir fun g hg x hx => ?_
  have inM : ∀ {g}, g ∈ Gal (Lp ⊔ L) → g ∈ Gal (L ⊔ cyc N) := fun hg => mem_Gal_sup.2 ⟨lL hg, H _ hg⟩
  have dg := fun {g} (hg : g ∈ Gal (Lp ⊔ L)) =>
    da.ind_diag Nr le_sup_left hσK (RootOfUnityExponent.cos_M par hN sw.k0 hσ) hI (inM hg)
  have cW : Commute (gen W0 g) (gen W0 x) := by
    apply Units.ext
    show (gen W0 g).val * (gen W0 x).val = (gen W0 x).val * (gen W0 g).val
    rw [dg hg, dg hx, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have e1 : ∀ {g}, g ∈ Gal (Lp ⊔ L) → gen (Fl.R c 0) g = gn X * gen W0 g * (gn X)⁻¹ := fun {g} hg => by
    simp only [gen, gn, hX g (lL hg), map_mul, map_inv]
  rw [e1 hg, e1 hx]
  exact ((Commute.conj_iff _).2 cW).units_val

lemma sig : ∃ σ : Fin n → G, (∀ i, σ i ∈ Gal (Lp ⊔ L) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) ∧ σ ⟨0, b.sw.par.np.pos⟩ = 1 := by
  obtain ⟨g, hg, hn⟩ := b.ex_g
  exact sig_ex b.sw.par (b.k0 b.fL le_rfl) hg hn

lemma split_or_inertia_le_gal_cyclotomic₂ {σ : Fin n → G} (hσ : ∀ i, σ i ∈ Gal (Lp ⊔ L) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) (hσ0 : σ ⟨0, b.sw.par.np.pos⟩ = 1)
    [NumberField (Lp ⊔ L : Fld)] (P : Ideal Zb) (hP : P.IsMaximal) :
    Spl (Lp ⊔ L) P ∨ Ine P ⊓ Gal (Lp ⊔ L) ≤ Gal ((Lp ⊔ L) ⊔ cyc N) := by
  have sw := b.sw
  by_cases hD : P ∈ D₀
  · exact .inl (mh1.spl_mono sw.fd.1 b.fL.1 le_sup_right (sw.dv0.spl P hD))
  refine .inr fun g hg => ?_
  by_cases hl : (l : Zb) ∈ P
  · exact mem_Gal_sup.2 ⟨hg.2, RootOfUnityExponent.inertia_le_gal_cyclotomic hP (RootOfUnityExponent.one_lt sw.par) (RootOfUnityExponent.nat_notin hP hl sw.lN) hg.1⟩
  · exact ram_M Fl sw.par b.fL (b.k0 b.fL le_rfl) (b.ck b.fL le_rfl) sw.c0 (hf.rep_of (b.isCharacter_inv_cyclotomicDataChar b.fL le_rfl)) hσ hσ0 hg.2
      (sw.unrW P hP hD hl g ⟨hg.1, Gal_anti le_sup_right hg.2⟩)

theorem seed [NumberField (Lp ⊔ L : Fld)] (S : da.Sp) (hD : BaseChangeAndInduction.Desc) (hAt : PolarisedDeformation.K.At) (hCh : PolarisedDeformation.K.Ch) (hLo : PolarisedDeformation.K.Lo)
    (hL : PadicHodge.T.HodgeTateDeRhamProperties l) (hT : PadicHodge.T.Trans l) (hLw : LocalLiftingRing.Laws PadicHodge.D) (hS : PolarisedDeformation.K.Sim) :
    ∃ π : Cusp (Lp ⊔ L : Fld) (Fin n), W0 π ∧ IsAttachedIntegerExponent π ιl (hf n) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P := by
  obtain ⟨σ, hσ, hσ0⟩ := b.sig
  have sw := b.sw
  have fL := b.fL
  exact zeroFibre_twist_automorphic_induction S hD hAt hCh hLo hL hT Fl sw.par sw.lN fL (b.k0 fL le_rfl) (b.const_mem_plusField fL le_rfl) sw.c0
    (hf.rep_of (b.isCharacter_gal_chi fL le_rfl)) (fun s hs sn g hg => b.char_mul_conj_eq_cyclotomic_pow hs sn hg) (fun P hP hl => b.crystalline_twisted_fermat_fibre_regular hLw hP hl hS)
    hσ hσ0 (fun P hP => b.split_or_inertia_le_gal_cyclotomic₂ hσ hσ0 P hP) ⟨B, fun P hP o => b.uR hP o⟩
    (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left b.big_residual_twisted_fermat_fibre_regular.1))

lemma fM : Fd ((Lp ⊔ L) ⊔ cyc N) := RootOfUnityExponent.fd_M b.sw.par (RootOfUnityExponent.one_lt b.sw.par) b.fL (b.k0 b.fL le_rfl)
lemma lM : Lp ⊔ L ≤ (Lp ⊔ L) ⊔ cyc N := le_sup_left


lemma tr_M {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) {φ : G} (hφ : IsFrob ((Lp ⊔ L) ⊔ cyc N) P φ) {k : ℕ} (k0 : 0 < k) :
    ιp (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) (φ⁻¹ ^ k)).val.trace =
      ιl (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (φ⁻¹ ^ k)).val.trace := by
  have fM := b.fM
  have lM := b.lM
  have := hP
  have fd := b.fd fM lM
  obtain ⟨h0, h1, uP, uL, cmp, -⟩ := b.off P hP o
  have hq : GaloisComparison.qq ((Lp ⊔ L) ⊔ cyc N) P ≡ 1 [MOD N] := qq_modEq_one_of_isFrob (RootOfUnityExponent.one_lt b.sw.par) (b.o_N hP o) Gal_sup_le_right hφ
  have hr : GaloisComparison.qq ((Lp ⊔ L) ⊔ cyc N) P ^ k ≡ 1 [MOD N] := by simpa using hq.pow k
  have tl := tr_sc Fl fd (b.k0 fM lM) (b.ck fM lM) (b.τk fM lM) b.m0 b.hc b.hτ hP (b.o_l o) (b.o_N hP o) h0 h1 hφ k0 hr
  have tp := tr_sc Fp fd (b.k0 fM lM) (b.ck fM lM) (b.τk fM lM) b.m0 b.hc b.hτ hP (b.o_p o) (b.o_N hP o) h0 h1 hφ k0 hr
  rw [gen_tw_tr, gen_tw_tr, tl, tp]
  have leLM : L ≤ (Lp ⊔ L) ⊔ cyc N := le_sup_right.trans lM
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

theorem charpoly_eq_over_cyclotomic_regular [NumberField (Lp ⊔ L : Fld)] {π : Cusp (Lp ⊔ L : Fld) (Fin n)} {R : Rep n (Ol p)} (aR : IsAttachedIntegerExponent π ιp (hf n) R)
    (aV : IsAttachedIntegerExponent π ιl (hf n) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
    ∀ g ∈ Gal ((Lp ⊔ L) ⊔ cyc N), (gen R g).val.charpoly =
      (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val.charpoly := fun g hg => by
  have fM := b.fM
  have lM := b.lM
  have fd := b.fd fM lM
  have rVp := b.rVp b.fL le_rfl
  obtain ⟨rR, BR, hBR⟩ := aR
  obtain ⟨rV, BV, hBV⟩ := aV
  have cR : ContinuousOn (fun g : G => (gen R g).val) (Gal ((Lp ⊔ L) ⊔ cyc N) : Set G) := (rR.mono (Gal_anti le_sup_left)).2
  have cV : ContinuousOn (fun g : G => (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) g).val) (Gal ((Lp ⊔ L) ⊔ cyc N) : Set G) :=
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
  have e1 := trace_frob_pow_compatible hP (le_sup_left : (Lp ⊔ L) ≤ (Lp ⊔ L) ⊔ cyc N) rR rV (hBR P hP oR).2 (hBV P hP oV).2 hφ k
  have e2 := b.tr_M hP oB hφ k0
  have mφ : φ⁻¹ ∈ Gal (Lp ⊔ L) := Gal_anti le_sup_left (inv_mem hφ.1)
  have p1 : (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) φ⁻¹).val ^ k =
      (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (φ⁻¹ ^ k)).val := by
    rw [rV.1.gen.pow mφ, Units.val_pow_eq_pow_val]
  have p2 : (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) φ⁻¹).val ^ k =
      (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) (φ⁻¹ ^ k)).val := by
    rw [rVp.1.gen.pow mφ, Units.val_pow_eq_pow_val]
  apply ιp.injective
  show ιp _ = ιp _
  rw [e1, p1, p2, e2]


end B1
end DworkFamily.X.PrimeSwitchCompositumData
end
end
