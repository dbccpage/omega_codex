import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualMatchingAllRanks.Hypotheses
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.JacobiAndGaussSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.CyclotomicData
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.AttachedBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclotomicTower
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.IsobaricSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.CyclotomicCyclicStep DworkFamily.F.RootOfUnityExponent DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {l N n u e : ℕ} [Fact l.Prime] {K : Fld}

lemma one_lt (par : IsDworkParameterAnyRank N n u) : 1 < N := by have := par.three; omega

lemma ex_i (par : IsDworkParameterAnyRank N n u) (hK0 : K0 N n u ≤ K) {g : G} (hg : g ∈ Gal K) :
    ∃ i : Fin n, ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  obtain ⟨a, ⟨j, hj, e⟩, ha⟩ := DworkFamily.DworkGeometryAllRanks.k0a N n u par g (Gal_anti hK0 hg)
  exact ⟨⟨j, hj⟩, e ▸ ha⟩

lemma n_lt (par : IsDworkParameterAnyRank N n u) : n + 1 ≤ N := by
  have hN := one_lt par
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  have hu : IsUnit (u : ZMod N) := by
    have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
    exact (isUnit_pow_iff par.np.ne_zero).1 (h5 ▸ isUnit_one)
  obtain ⟨v, hv⟩ := hu
  have h1 : orderOf v = n := by rw [← orderOf_units, hv, par.ord]
  have h2 : orderOf v ∣ Nat.card (ZMod N)ˣ := orderOf_dvd_natCard v
  have h3 : Nat.card (ZMod N)ˣ = N.totient := by rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have h4 := Nat.le_of_dvd (Nat.totient_pos.2 (zero_lt_one.trans hN)) (h3 ▸ h2)
  have h5 := Nat.totient_lt N hN
  omega

lemma cos_M (par : IsDworkParameterAnyRank N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) :
    ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) := by
  intro g hg
  have hc : ∀ j, (σ j)⁻¹ * g ∈ Gal (K ⊔ cyc N) → (σ j)⁻¹ * g ∈ Gal (cyc N) := fun j h => Gal_sup_le_right h
  obtain ⟨i, hi⟩ := ex_i par hK0 hg
  refine ⟨i, ?_, fun j hj => ?_⟩
  · refine mem_Gal_sup.2 ⟨mul_mem (inv_mem (hσ i).1) hg, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  · have h1 : (σ i)⁻¹ * g ∈ Gal (cyc N) := mem_Gal_cyc.2 fun z hz => by
      rw [AlgEquiv.mul_apply, hi z hz, ← (hσ i).2 z hz, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have h2 := mul_mem h1 (inv_mem (hc j hj))
    have : (σ i)⁻¹ * σ j ∈ Gal (cyc N) := by simpa [mul_assoc] using h2
    exact (sig_inj hN par.ord (fun i => (hσ i).2) this).symm

lemma key_fd (par : IsDworkParameterAnyRank N n u) (hN : 1 < N) (hK0 : K0 N n u ≤ K) {g : G}
    (hg : g ∈ Gal (kp (K ⊔ cyc N))) (hgK : g ∈ Gal K) : g ∈ Gal (K ⊔ cyc N) := by
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have ζ0 : ζ ≠ 0 := hζ.ne_zero (zero_lt_one.trans hN).ne'
  have hζM : ζ ∈ (K ⊔ cyc N : Fld) :=
    (le_sup_right : cyc N ≤ K ⊔ cyc N) (IntermediateField.subset_adjoin _ _ hζ.pow_eq_one)
  have hy : ζ + ζ⁻¹ ∈ kp (K ⊔ cyc N) := hf.mem_maximalRealSubfield_iff₂.2 ⟨add_mem hζM (inv_mem hζM), fun c hc => by
    rw [map_add, map_inv₀, SolubleExtensionTower.conj_root hc (zero_lt_one.trans hN) hζ.pow_eq_one, inv_inv, add_comm]⟩
  have fix := mem_Gal.1 hg _ hy
  rw [map_add, map_inv₀] at fix
  set w := g ζ with hw
  have w0 : w ≠ 0 := by simpa [hw] using ζ0
  have e : (w - ζ) * (w - ζ⁻¹) = 0 := by
    field_simp at fix ⊢
    linear_combination fix
  obtain ⟨i, hi⟩ := ex_i par hK0 hgK
  have hiζ := hi ζ hζ.pow_eq_one
  set a : ZMod N := (u : ZMod N) ^ i.val with ha
  have h3 : 3 ≤ N := par.three
  rcases mul_eq_zero.1 e with h | h
  · have h1 : ζ ^ a.val = ζ ^ 1 := by rw [← hiζ, pow_one, ← hw]; exact sub_eq_zero.1 h
    have h2 : a.val = 1 := hζ.pow_inj (ZMod.val_lt _) (by omega) h1
    refine mem_Gal_sup.2 ⟨hgK, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [hi z hz, h2, pow_one]
  · exfalso
    have h1 : ζ ^ (a.val + 1) = 1 := by
      rw [pow_succ, ← hiζ, ← hw, sub_eq_zero.1 h, inv_mul_cancel₀ ζ0]
    have h2 : ((a.val + 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hζ.dvd_of_pow_eq_one _ h1)
    have h3' : a = -1 := by
      have : a + 1 = 0 := by simpa using h2
      exact eq_neg_of_add_eq_zero_left this
    exact par.neg ⟨i.val, i.2, h3'.symm.trans ha⟩

theorem fd_M (par : IsDworkParameterAnyRank N n u) (hN : 1 < N) (hK : Fd K) (hK0 : K0 N n u ≤ K) : Fd (K ⊔ cyc N) := by
  have fK := hK.1.fd
  have fC : FiniteDimensional ℚ (cyc N) := M.MonodromyTraceIdentity.fd_cyc (zero_lt_one.trans hN)
  have kL : Gal (kp (K ⊔ cyc N)) ≤ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono le_sup_left)
  have key := fun g hg hgK => key_fd (g := g) par hN hK0 hg hgK
  refine ⟨⟨hf.totallyReal_maximalRealSubfield₂ _, inf_le_left, inferInstance, fun g hg h hh gn hn => ?_, fun c hc m => ?_,
    fun P _ g hg => ?_⟩, ?_, ?_⟩
  · exact key _ (mul_mem hg hh) (hK.1.two g (kL hg) h (kL hh) (fun z => gn (key g hg z))
      (fun z => hn (key h hh z)))
  · exact hK.1.cx c hc (Gal_anti le_sup_left m)
  · exact key g hg.2 (hK.1.unr P ‹_› ⟨hg.1, kL hg.2⟩)
  · obtain ⟨E, a, b, c⟩ := hK.2.1
    exact ⟨E, a, b.trans le_sup_left, c⟩
  · obtain ⟨m, x, a, b, c⟩ := hK.2.2
    exact ⟨m, x, a, (le_sup_left : K ≤ K ⊔ cyc N) b, c⟩

theorem acts_through_neg_memPowersMod {L : Fld} (fL : Fd L) (hp : IsDworkParameterAnyRank N n u) (hK : K0 N n u ≤ L) :
    ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ a, MemPowersMod N n u a ∧ ActsOnRootsOfUnityByPow N s (-a) := by
  intro s hs hs'
  have hN := one_lt hp
  have N0 : NeZero N := ⟨by omega⟩
  obtain ⟨c, hc⟩ := hu.conj_ex
  have sc : s * c ∈ Gal L := fL.1.two s hs c (hu.conj_mem hc) hs' (fL.1.cx c hc)
  obtain ⟨b, hA, hb⟩ := DworkFamily.DworkGeometryAllRanks.k0a N n u hp _ (Gal_anti hK sc)
  refine ⟨b, hA, fun z hz => ?_⟩
  have e1 : s z⁻¹ = z ^ b.val := by
    rw [← hb z hz, AlgEquiv.mul_apply, SolubleExtensionTower.conj_root hc (by omega) hz]
  have z0 : z ≠ 0 := fun e => by
    rw [e, zero_pow (by omega)] at hz
    exact zero_ne_one hz
  have e2 : z ^ (b.val + (-b).val) = 1 := by
    have : N ∣ b.val + (-b).val := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; simp)
    obtain ⟨m, hm⟩ := this
    rw [hm, pow_mul, hz, one_pow]
  rw [map_inv₀] at e1
  rw [pow_add] at e2
  rw [← e1] at e2
  have sz : s z ≠ 0 := (_root_.map_ne_zero _).2 z0
  field_simp at e2
  exact e2.symm

lemma pol_psi' {q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j} (F : Fam N n u q j J) {c τ : Qb} (par : IsDworkParameterAnyRank N n u)
    {K : Fld} (fK : Fd K) (k0 : K0 N n u ≤ K) (cK : c ∈ kp K)
    (τK : τ ∈ kp K) (c0 : c ≠ 0) (τN : τ ^ N ≠ c) {ψ : G → (Ol q)ˣ} (hψ : IsHom (Gal K) ψ)
    (cd : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
      eps q g ^ (N - n - 1) * (((ψ g : Ol q) : Ql q) * ((ψ (s * g * s⁻¹) : Ol q) : Ql q)) = 1) :
    Pol (kp K) K (eps q) (gen (TensorProductLifting.tw (F.R c τ) fun g => (ψ g)⁻¹)) := by
  intro s hs sn g hg
  have Pl := F.pol K c τ fK.1.fd k0 fK.1 cK τK c0 τN (acts_through_neg_memPowersMod fK par k0) s hs sn g hg
  have H := cd s hs sn g hg
  have hnN := n_lt par
  have n0 := par.np.pos
  have e : N - 2 = (n - 1) + (N - n - 1) := by omega
  rw [e, pow_add] at Pl
  rw [gen_tw_tr, gen_tw_tr]
  rw [CharacterTwistImage.hom_inv hψ hg, inv_inv]
  have hb : ((ψ (s * g * s⁻¹) : Ol q) : Ql q) * ((((ψ (s * g * s⁻¹))⁻¹ : (Ol q)ˣ) : Ol q) : Ql q) = 1 := by
    have h := congrArg (algebraMap (Ol q) (Ql q)) (Units.mul_inv (ψ (s * g * s⁻¹)))
    rw [map_mul, map_one] at h
    exact h
  generalize (gen (F.R c τ) (s * g * s⁻¹)).val.trace = T at Pl ⊢
  generalize (gen (F.R c τ) g⁻¹).val.trace = T' at Pl ⊢
  generalize ((ψ g : Ol q) : Ql q) = a at H ⊢
  generalize ((ψ (s * g * s⁻¹) : Ol q) : Ql q) = b at H hb
  generalize ((((ψ (s * g * s⁻¹))⁻¹ : (Ol q)ˣ) : Ol q) : Ql q) = ib at hb ⊢
  generalize eps q g ^ (n - 1) = E1 at Pl ⊢
  generalize eps q g ^ (N - n - 1) = E2 at Pl H
  linear_combination a * Pl - (E1 * T * ib) * H + (E1 * T * E2 * a) * hb

end DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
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
  sw : PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ
  rs : ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η'
  bo : BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η'
  m0 : 0 < m
  ml : ¬ l ∣ m
  hc : (c₁ : Qb) = c * (m : Qb) ^ N
  hτ : (τ₁ : Qb) = τ * m
  lB : l ∈ B
  pB : p ∈ B
  PrimeDivisorsMemAllRanks : ∀ q : ℕ, q.Prime → q ∣ N → q ∈ B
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

lemma isCharacter_inv_towerChar : TensorProductLifting.IsCh (Gal k) fun g => (ψl g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk))))
lemma chp : TensorProductLifting.IsCh (Gal k) fun g => (ψp g)⁻¹ :=
  WeilDeligneTheory.A.isWeilCharacter_inv (hf.isCharacter_of_isRep₂ (b.sw.ψrp.mono (Gal_anti (le_sup_right.trans lk))))
lemma isConjDualFiniteOrderChar_teichmuller₂ : IsConjDualFiniteOrderChar k fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) := CharacterTwistImage.isConjDualFiniteOrderChar_mono b.fL fk lk (CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdL)
lemma chη : TensorProductLifting.IsCh (Gal k) fun g => CharacterTwistImage.teichmullerUnitLift l (η' g) :=
  CharacterTwistImage.isCh_of_isHom_of_sm (b.isConjDualFiniteOrderChar_teichmuller₂ fk lk).hom (b.isConjDualFiniteOrderChar_teichmuller₂ fk lk).sm
lemma isCharacter_chi₃ : TensorProductLifting.IsCh (Gal k) (chi ψl η') := WeilDeligneTheory.A.isWeilCharacter_mul (b.isCharacter_inv_towerChar fk lk) (b.chη fk lk)

lemma rVl : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.rl fk lk) (b.isCharacter_inv_towerChar fk lk)
lemma rW : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_inv_towerChar fk lk)
lemma rR : IsRep (Gal k) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) := AutomorphicRepresentationsGL.rep_tw (b.r0 fk lk) (b.isCharacter_chi₃ fk lk)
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
lemma polarised_twisted_fermat_fibre : Pol (kp k) k (eps l) (gen (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  have h := pol_psi' Fl (τ := 0) b.sw.par fk (b.k0 fk lk) (b.const_mem_plusField fk lk) (zero_mem _) b.sw.c0 (b.z0 fk lk)
    (hf.isCharacter_of_isRep₂ (b.sw.ψrl.mono (Gal_anti (le_sup_right.trans lk)))).1
    fun s hs sn g hg => b.sw.ψcd s (b.out_L fk lk hs sn).1 (b.out_L fk lk hs sn).2 g (Gal_anti (le_sup_right.trans lk) hg)
  have := CharacterTwistImage.pol_tw (b.isConjDualFiniteOrderChar_teichmuller₂ fk lk) h
  rwa [CharacterTwistImage.tw_tw] at this

end B1

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ)
include b

lemma cast_ne_zero_algClosure : (m : Qb) ≠ 0 := by exact_mod_cast b.m0.ne'
lemma c₁ne : (c₁ : Qb) ≠ 0 := by
  rw [b.hc]
  exact mul_ne_zero b.sw.c0 (pow_ne_zero _ b.cast_ne_zero_algClosure)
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
    exact pow_ne_zero _ b.cast_ne_zero_algClosure this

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
  · exact o q (b.PrimeDivisorsMemAllRanks q hq d) hq hqP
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
lemma place_condition_at_prime : LocalLiftingRing.At l L P := ⟨inferInstance, hP, hl⟩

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
  exact (hLw.res n l L (Lp ⊔ L) P _ _ (b.place_condition_at_prime hLw hP hl) (b.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti (le_sup_right : L ≤ Lp ⊔ L))) (r0.mono loc_le)
    ((b.rW b.fL (le_rfl : Lp ⊔ L ≤ Lp ⊔ L)).mono loc_le) ⟨1, fun g _ => by simp⟩).2 _ (b.sw.wtW P hP hl)

lemma crisψ (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris 1 l (Lp ⊔ L) P (c1 fun g => (ψl g)⁻¹) := by
  have i1 : IsRep (loc (Lp ⊔ L) P) (c1 ψl) := hu.isRep_mono loc_le (b.sw.ψrl.mono (Gal_anti (le_sup_right : L ≤ Lp ⊔ L)))
  have c := (hLw.res 1 l L (Lp ⊔ L) P (c1 ψl) (c1 ψl) (b.place_condition_at_prime hLw hP hl) (b.tK hLw hP hl) (inf_le_inf_left _ (Gal_anti (le_sup_right : L ≤ Lp ⊔ L)))
    (b.sw.ψrl.mono loc_le) i1 ⟨1, fun g _ => by simp⟩).1 (b.sw.ψl1 P hP hl)
  exact cris_inv hS (b.tK hLw hP hl) i1 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv_towerChar b.fL (le_rfl : Lp ⊔ L ≤ Lp ⊔ L)))) c

lemma box_twisted_family_fibre (hS : PolarisedDeformation.K.Sim) (hw : ∀ (R R' : Rep n (Ol l)) (μ : HodgeTateWeightFamily l), LocalLiftingRing.At l (Lp ⊔ L) P → Dec P ≤ Gal (Lp ⊔ L) → IsRep (loc (Lp ⊔ L) P) R →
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
  exact box_tw hS hLw (b.tK hLw hP hl) i1 i0 (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv_towerChar fd lk))) Bτ.1 (b.crisψ hLw hP hl hS) d1 d0
    (b.dη hLw hP hl) ((b.rVl fd lk).mono loc_le) ((b.rW fd lk).mono loc_le)

lemma crystalline_twisted_fermat_fibre (hS : PolarisedDeformation.K.Sim) : PadicHodge.D.cris n l (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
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
  exact ⟨h.1 (cris_tw hS t' ((b.r0 fd lk).mono loc_le) (hu.isRep_mono loc_le (hf.rep_of (b.isCharacter_inv_towerChar fd lk)))
    (b.box0 hLw hP hl).1 (b.crisψ hLw hP hl hS)), h.2 _ (b.dη hLw hP hl)⟩

end B1
end DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section ind
variable {l N n u e : ℕ} [Fact l.Prime] {L K' : Fld}

lemma castHom_eq_of_Om (he : e.Prime) (heN : e ∣ N) (hN : 1 < N) {g : G} {a : ZMod N} {b : ZMod e} (ha : ActsOnRootsOfUnityByPow N g a)
    (hb : ActsOnRootsOfUnityByPow e g b) : ZMod.castHom heN (ZMod e) a = b := by
  have : NeZero N := ⟨by omega⟩
  have : Fact e.Prime := ⟨he⟩
  obtain ⟨ζ, hζ⟩ := RootOfUnityExponent.ex_prim he.one_lt
  have h1 : ζ ^ N = 1 := by
    obtain ⟨m, rfl⟩ := heN
    rw [pow_mul, hζ.pow_eq_one, one_pow]
  have h2 : ζ ^ a.val = ζ ^ b.val := by rw [← ha ζ h1, hb ζ hζ.pow_eq_one]
  have h3 : a.val ≡ b.val [MOD e] := by
    rw [pow_eq_pow_mod a.val hζ.pow_eq_one, pow_eq_pow_mod b.val hζ.pow_eq_one] at h2
    exact hζ.pow_inj (Nat.mod_lt _ he.pos) (Nat.mod_lt _ he.pos) h2
  have h4 : ((a.val : ℕ) : ZMod e) = ((b.val : ℕ) : ZMod e) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h3
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, h4, ZMod.natCast_zmod_val]

lemma ex_sig (par : IsDworkParameterAnyRank N n u) (hK0 : K0 N n u ≤ L) (he : e.Prime) (heN : e ∣ N) {g₀ : G} (h₀ : g₀ ∈ Gal L) {b : ZMod e}
    (hb : ActsOnRootsOfUnityByPow e g₀ b) (hord : orderOf b = n) :
    ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal L ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) := by
  have hN := one_lt par
  have n1 := par.np.one_lt
  obtain ⟨i₀, hi₀⟩ := ex_i par hK0 h₀
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  have hc := castHom_eq_of_Om he heN hN hi₀ hb
  have cop : Nat.Coprime i₀.val n := by
    set d := Nat.gcd i₀.val n with hd
    have dn : d ∣ n := Nat.gcd_dvd_right _ _
    have di : d ∣ i₀.val := Nat.gcd_dvd_left _ _
    have d0 : 0 < d := Nat.gcd_pos_of_pos_right _ par.np.pos
    obtain ⟨m, hm⟩ := dn
    obtain ⟨t, ht⟩ := di
    have e1 : ((u : ZMod N) ^ i₀.val) ^ m = 1 := by
      rw [ht, ← pow_mul, show d * t * m = (d * m) * t by ring, ← hm, pow_mul, h5, one_pow]
    have e2 : b ^ m = 1 := by
      rw [← hc, ← map_pow, e1, map_one]
    have e3 : n ∣ m := hord ▸ orderOf_dvd_of_pow_eq_one e2
    have m0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; have := par.np.pos; omega
      · exact h
    have e4 := Nat.le_of_dvd m0 e3
    have : d = 1 := by
      have : d * m ≤ 1 * m := by rw [← hm, one_mul]; exact e4
      have := Nat.le_of_mul_le_mul_right this m0
      omega
    exact this
  obtain ⟨k, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop n1
  have e1 : ((u : ZMod N) ^ i₀.val) ^ k = u := by
    rw [← pow_mul, ← pow_mod_orderOf, par.ord, hk.2, pow_one]
  refine ⟨fun j => (g₀ ^ k) ^ j.val, fun j => ⟨pow_mem (pow_mem h₀ k) _, ?_⟩⟩
  have := om_pow_of_one_lt hN (om_pow_of_one_lt hN hi₀ k) j.val
  rwa [e1] at this

lemma ind_surj (par : IsDworkParameterAnyRank N n u) (hK0 : K0 N n u ≤ L) (le : Gal K' ≤ Gal L) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal L ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) {θ : G → (Ol l)ˣ} {W : Rep n (Ol l)}
    (hI : TensorProductLifting.IsInd L (L ⊔ cyc N) σ θ W) (irr : Irr (Gal K') (gen W)) (i : Fin n) :
    ∃ g ∈ Gal K', ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  have hN := one_lt par
  have N0 : NeZero N := ⟨by omega⟩
  set S : Set (Fin n) := {i | ∃ g ∈ Gal K', ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val)} with hS
  have h5 : (u : ZMod N) ^ n = 1 := par.ord ▸ pow_orderOf_eq_one _
  let i0 : Fin n := ⟨0, par.np.pos⟩
  have s0 : i0 ∈ S := ⟨1, one_mem _, by simpa [i0] using RootOfUnityExponent.actsByPow_one_of_mem_gal_cyclotomic hN (one_mem _)⟩
  let V : Submodule (Ql l) (Fin n → Ql l) :=
    { carrier := {v | ∀ j, j ∉ S → v j = 0}
      add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
      zero_mem' := fun j _ => rfl
      smul_mem' := fun c x hx j hj => by simp [hx j hj] }
  have inv : ∀ h ∈ Gal K', ∀ v ∈ V, (gen W h).val *ᵥ v ∈ V := fun h hh v hv j hj => by
    show ((gen W h).val *ᵥ v) j = 0
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ S
    · have e0 : ((gen W h).val j k) = 0 := by
        have e1 : (gen W h).val j k = algebraMap (Ol l) (Ql l) ((W h).val j k) := rfl
        rw [e1, hI h (le hh) j k, if_neg, map_zero]
        intro hm
        apply hj
        obtain ⟨g, hg, hgk⟩ := hk
        obtain ⟨m, hm'⟩ := ex_i par (hK0.trans (le_refl _)) (le hh)
        have hc : (σ j)⁻¹ * h * σ k ∈ Gal (cyc N) := Gal_sup_le_right hm
        have e2 := RootOfUnityExponent.actsByPow_one_of_mem_gal_cyclotomic hN hc
        have e3 : (u : ZMod N) ^ j.val = (u : ZMod N) ^ m.val * (u : ZMod N) ^ k.val := by
          have o1 : ActsOnRootsOfUnityByPow N (h * σ k) ((u : ZMod N) ^ m.val * (u : ZMod N) ^ k.val) :=
            CyclotomicCyclicStep.actsOnRootsOfUnityByPow_mul₂ (by omega) hm' (hσ k).2
          have o2 : ActsOnRootsOfUnityByPow N (σ j * ((σ j)⁻¹ * h * σ k)) ((u : ZMod N) ^ j.val * 1) :=
            CyclotomicCyclicStep.actsOnRootsOfUnityByPow_mul₂ (by omega) (hσ j).2 e2
          have e4 : σ j * ((σ j)⁻¹ * h * σ k) = h * σ k := by group
          rw [e4, mul_one] at o2
          exact RootOfUnityExponent.actsOnRootsOfUnityByPow_unique_of_one_lt hN o2 o1
        refine ⟨h * g, mul_mem hh hg, ?_⟩
        rw [e3]
        have h1 : ActsOnRootsOfUnityByPow N h ((u : ZMod N) ^ m.val) := hm'
        exact CyclotomicCyclicStep.actsOnRootsOfUnityByPow_mul₂ (by omega) h1 hgk
      rw [e0, zero_mul]
    · rw [hv k hk, mul_zero]
  rcases irr V inv with h | h
  · exfalso
    have : (Pi.single i0 1 : Fin n → Ql l) ∈ V := fun j hj => by
      have : j ≠ i0 := fun e => hj (e ▸ s0)
      simp [this]
    rw [h, Submodule.mem_bot] at this
    have := congrFun this i0
    simp at this
  · have : (Pi.single i 1 : Fin n → Ql l) ∈ V := h ▸ Submodule.mem_top
    by_contra hi
    have := this i hi
    simp at this

end ind

theorem ram_M {l N n u : ℕ} [Fact l.Prime] {K : Fld} {jl : Qb →+* Ql l} {Jl : Jac l jl} [NumberField K]
    (Fl : Fam N n u l jl Jl) {c : Qb} {χ : G → (Ol l)ˣ} (par : IsDworkParameterAnyRank N n u) (fd : Fd K)
    (hK0 : K0 N n u ≤ K) (hcK : c ∈ K) (hc0 : c ≠ 0) (hχ : IsRep (Gal K) (c1 χ)) {σ : Fin n → G}
    (hσ : ∀ i, σ i ∈ Gal K ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) (hσ0 : σ ⟨0, par.np.pos⟩ = 1) {g : G} (hg : g ∈ Gal K)
    (e1 : TensorProductLifting.tw (Fl.R c 0) χ g = 1) : g ∈ Gal (K ⊔ cyc N) := by
  have hN := one_lt par
  have fdK : FiniteDimensional ℚ K := inferInstance
  have hσK : ∀ i, σ i ∈ Gal K := fun i => (hσ i).1
  obtain ⟨θ, b, e, hb, -, hθ, hform, hind⟩ := Fl.fer K c fdK hK0 hcK hc0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have fM : Fd (K ⊔ cyc N) := fd_M par hN fd hK0
  have : NumberField (K ⊔ cyc N : Fld) := hu.nf fM
  have hMK : Gal (K ⊔ cyc N) ≤ Gal K := Gal_sup_le_left
  have hϕ : IsRep (Gal (K ⊔ cyc N)) (c1 fun g => θ g * χ g) := CyclotomicCyclicStep.rep_mul hMK hθ hχ
  have hχh := hi.c1_hom hχ
  have cos := cos_M par hN hK0 hσ
  obtain ⟨W₁, I1, hW₁⟩ := hi.ind_ex hσK cos hϕ
  have iso : Iso (Gal K) W₁ (TensorProductLifting.tw (Fl.R c 0) χ) := CyclotomicCyclicStep.iso_tw hχh hMK hσK hI I1 hX
  exact (CyclotomicCyclicStep.one_ind par.np.pos hσ0 I1 hg (CyclotomicCyclicStep.one_iso iso hg e1)).1

lemma trace_pow_frobenius_inv_compatible {n p l : ℕ} [Fact p.Prime] [Fact l.Prime] {K M : Fld} [NumberField K] [FiniteDimensional ℚ M] {π : Cusp K (Fin n)}
    {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol p)} {V : Rep n (Ol l)} {P : Ideal Zb} (hP : P.IsMaximal)
    (le : K ≤ M) (hR : IsRep (Gal K) R) (hV : IsRep (Gal K) V) (fr : UnramifiedWithFrobeniusCharpoly ιp K P R (AutomorphyLifting.E.hp π e P hP))
    (fv : UnramifiedWithFrobeniusCharpoly ιl K P V (AutomorphyLifting.E.hp π e P hP)) {φ : G} (hφ : IsFrob M P φ) (k : ℕ) :
    ιp ((gen R φ⁻¹).val ^ k).trace = ιl ((gen V φ⁻¹).val ^ k).trace := by
  have := hP
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob K P
  obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le P
  have e1 := frob_gen le hR.1.gen hq (fun g hg => by simp [gen, fr.1 g hg]) hφ hψ
  have e2 := frob_gen le hV.1.gen hq (fun g hg => by simp [gen, fv.1 g hg]) hφ hψ
  have c1 : (gen R ψ⁻¹).val.charpoly.map ιp.toRingHom = AutomorphicRepresentationsGL.polyOf (AutomorphyLifting.E.HalfExponentBaseChange.tF π e P) := by
    rw [fr.2 ψ hψ]; exact AutomorphyLifting.E.HalfExponentBaseChange.hp_eq π e hP
  have c2 : (gen V ψ⁻¹).val.charpoly.map ιl.toRingHom = AutomorphicRepresentationsGL.polyOf (AutomorphyLifting.E.HalfExponentBaseChange.tF π e P) := by
    rw [fv.2 ψ hψ]; exact AutomorphyLifting.E.HalfExponentBaseChange.hp_eq π e hP
  rw [e1, e2, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul]
  exact (ka.trace_pow_eq_sum_of_charpoly ιp.toRingHom c1 _).trans (ka.trace_pow_eq_sum_of_charpoly ιl.toRingHom c2 _).symm

end DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation DworkFamily

def CyclotomicPrimeCyclicTower : Prop := ∀ (N n u : ℕ) (K : Fld), IsDworkParameterAnyRank N n u → Fd K → K0 N n u ≤ K →
  (∀ P : Ideal Zb, P.IsMaximal → Spl K P ∨ Ine P ⊓ Gal K ≤ Gal (K ⊔ cyc N)) →
  FieldTower₃ K (K ⊔ cyc N) ∧ PolarisedDeformation.da.Nor K (K ⊔ cyc N)

def ChE : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ) (e : ℤ)
  (θ : G → (Ol l)ˣ) (w : (Qb →+* Ql l) → ℤ), Fd K → IsRep (Gal K) (c1 θ) →
  (∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K,
    eps l g ^ e * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.dR 1 l K P (c1 θ) fun j => {w j}) →
  ∃ χ : Cusp K (Fin 1), IsUnitaryConjSelfDual χ ∧ AutomorphyLifting.E.IsAttachedHalfExponent χ ι e (c1 θ) ∧
    (∀ j : Qb →+* Ql l, χ.inf (rsC K (ι.toRingHom.comp j)) = {(e : ℂ) / 2 - (w j : ℂ)}) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l K P (c1 θ) → Sph χ P

def AutomorphicInductionAlongTower : Prop := ∀ (l m : ℕ) [Fact l.Prime] (K M : Fld) [NumberField K] [NumberField M] (ι : Ql l ≃+* ℂ)
  (e : ℤ) (θ : G → (Ol l)ˣ) (σ : Fin m → G) (χ : Cusp M (Fin 1)) (W : Rep m (Ol l)),
  0 < m → Fd K → FieldTower₃ K M → PolarisedDeformation.da.Nor K M → (∀ j, σ j ∈ Gal K) → (∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) →
  IsHom (Gal M) θ → IsUnitaryConjSelfDual χ → AutomorphyLifting.E.IsAttachedHalfExponent χ ι e (c1 θ) → TensorProductLifting.IsInd K M σ θ W → IsRep (Gal K) W →
  (∀ φ : Qb →+* ℂ, (∑ j, χ.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))).Nodup) →
  ∃ π : Cusp K (Fin m), π.Unitary ∧ IsUnitaryConjSelfDual π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ι e W ∧
    (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = ∑ j, χ.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))) ∧
    ∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal K ≤ Gal M → (∀ g ∈ Gal K, Sph χ (g • P)) → Sph π P

end DworkFamily.AutomorphicInductionAllRanks
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks.IsobaricFrobeniusEigenvalues₂
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.da
variable {K K' : Fld} [NumberField K] [NumberField K'] {l c : ℕ} [Fact l.Prime]

def scaledIsobaricFrobeniusEigenvalues (A : Isob K) (e : ℤ) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (satI A (pt K P hP).v).map fun α => AutomorphyLifting.E.HalfExponentBaseChange.sq K P e * α else 0

variable {σ : Fin c → G} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}

theorem frE (S : Sp) {h : K ≤ K'} (N : Nor K K') (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K')
    (I : TensorProductLifting.IsInd K K' σ θ W) (r : IsRep (Gal K) W) {χ : Cusp K' (Fin 1)} {ι : Ql l ≃+* ℂ} {e : ℤ}
    (hχ : AutomorphyLifting.E.IsAttachedHalfExponent χ ι e (c1 θ))
    {B : Isob K} (ai : IsWeakAutomorphicInduction h {cf χ one_pos} B) (bc : WBC h B (∑ j, cjI (rs K' (σ j)⁻¹) {cf χ one_pos})) :
    AutomorphicRepresentationsGL.HasFr K ι (gen W) (scaledIsobaricFrobeniusEigenvalues B e) := by
  obtain ⟨-, -, f⟩ := AutomorphyLifting.E.HalfExponentBaseChange.isAttachedHalfExponent_iff.1 hχ
  have D := fun g hg => ind_diag N h h1 h2 I (g := g) hg
  have c1v : ∀ g, (gen (c1 θ) g).val = Matrix.diagonal fun _ => ((θ g : Ol l) : Ql l) := fun g => by
    ext i j; rw [Subsingleton.elim i j, Matrix.diagonal_apply_eq]; exact congrArg Subtype.val (Matrix.diagonal_apply_eq _ _)
  have f1 : AutomorphicRepresentationsGL.HasFr K' ι (gen W) fun P => ∑ i, AutomorphyLifting.E.HalfExponentBaseChange.tF χ e ((σ i)⁻¹ • P) := by
    refine (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun i => AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.smul f (σ i)⁻¹).mono fun P hP H => ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
    · rw [D g hg.2, Units.val_one, ← Matrix.diagonal_one]
      congr 1; funext i
      have := congrArg (fun x => x.val 0 0) ((H i (by simp)).1 ((σ i)⁻¹ * g * σ i) (Subgroup.mem_inf.2
        ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.2 (by simpa [mul_assoc] using hg.1), by simpa using N _ (inv_mem (h1 i)) _ hg.2⟩))
      simpa [c1v] using this
    · rw [D _ (inv_mem hφ.1), Matrix.charpoly_diagonal, Polynomial.map_prod, AutomorphicRepresentationsGL.polyOf, multiset_map_finset_sum₂₃, Multiset.prod_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      have := hP
      have := (H i (by simp)).2 ((σ i)⁻¹ * φ * σ i) ((N.tr (inv_mem (h1 i))).frob.2 (by simpa [mul_assoc] using hφ))
      rw [c1v, Matrix.charpoly_diagonal] at this
      simpa [mul_assoc, AutomorphicRepresentationsGL.polyOf] using this
  obtain ⟨t, f2, -⟩ := AutomorphicRepresentationsGL.exists_fr WeilDeligneTheory.weil inferInstance ι (AutomorphicRepresentationsGL.isRep_genericFibre r).1 ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f1 (AutomorphicRepresentationsGL.ae_Ine_le_gal inferInstance)).mono
    fun P _ e g hg => e.1.1 g ⟨hg.1, e.2 hg.1⟩)
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps c l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre r) f2
  have f3 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps c l K' ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre (r.mono (Gal_anti h))) f1).2.2.1 _ (F.2.2.2.1 K' h inferInstance)
  refine F.2.1 _ ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f2 f3) ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance bc).and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun i =>
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj S.glob {cf χ one_pos} (rs K' (σ i)⁻¹))).smul (σ i)⁻¹))).and
    (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance ((ai.and (BaseChangeAndInduction.ae_card S.glob B)).and ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1
      (BaseChangeAndInduction.ae_card S.glob {cf χ one_pos})))) |>.mono fun P hP ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ => AutomorphicRepresentationsGL.psum_inj fun m => ?_)
  obtain ⟨⟨a5, a6⟩, a7⟩ := a5 hP
  by_cases hm : AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P ∣ m
  · obtain ⟨k, rfl⟩ := hm
    have : (t P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) = (scaledIsobaricFrobeniusEigenvalues B e P).map (· ^ AutomorphicRepresentationsGL.relativeResidueDegree₂ K K' P) := by
      have a3 : satI _ (pt K' P hP).v = (satI B (und h (pt K' P hP).v)).map (· ^ fd h (pt K' P hP).v) := a3 hP
      rw [ka.under_place_point, ka.fd_pt] at a3
      have := hP
      obtain ⟨f, -, hq⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
      have e1 : ∀ α : ℂ, (AutomorphyLifting.E.HalfExponentBaseChange.sq K P e * α) ^ f = AutomorphyLifting.E.HalfExponentBaseChange.sq K' P e * α ^ f := fun α => by
        rw [mul_pow, AutomorphyLifting.E.HalfExponentBaseChange.sq_pow hq hP]
      rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.relativeResidueDegree_eq_of_pow hq] at a2 a3 ⊢
      rw [← a2, scaledIsobaricFrobeniusEigenvalues, dif_pos hP, Multiset.map_map, show ((· ^ f) ∘ fun α : ℂ => AutomorphyLifting.E.HalfExponentBaseChange.sq K P e * α) =
        (fun α : ℂ => AutomorphyLifting.E.HalfExponentBaseChange.sq K' P e * α) ∘ (· ^ f) from funext e1, ← Multiset.map_map, ← a3, satake_isobaric_sum₂, multiset_map_finset_sum₂₃]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hQ := WeilDeligneTheory.smul_max hP (σ i)⁻¹
      have a4 : satI _ (AutomorphicTensorProduct.below _ (pt K' _ hQ).v) = satI _ (pt K' _ hQ).v := a4 i (by simp) hQ
      rw [below_restrictAut_smul_place N (inv_mem (h1 i)) P hP, ka.satake_isobaric_singleton] at a4
      rw [AutomorphyLifting.E.HalfExponentBaseChange.tF, dif_pos hQ, AutomorphyLifting.E.HalfExponentBaseChange.sq, AutomorphyLifting.E.HalfExponentBaseChange.sq, (N.tr (inv_mem (h1 i))).qq, ← a4]
    simpa only [pow_mul, Multiset.map_map, Function.comp_def] using
      congrArg (fun s : Multiset ℂ => (s.map (· ^ k)).sum) this
  · have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K P
    rw [← ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ), ← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre r).1.pow (inv_mem hφ.1), scaledIsobaricFrobeniusEigenvalues, dif_pos hP,
      (BaseChangeAndInduction.eulerPolynomial_eq_finprod_iff_satake_eq_nthRoots a6.2 fun w hw => (a7 w hw).2).1 a5]
    simp only [Multiset.map_map, Function.comp_def, mul_pow, multiset_map_finset_sum₂₃]
    rw [Multiset.sum_sum, Finset.sum_eq_zero fun w hw => ?_, Matrix.trace, Finset.sum_eq_zero fun i _ => ?_, map_zero]
    · refine (congrArg Subtype.val (I _ (pow_mem (inv_mem hφ.1) m) i i)).trans ?_
      rw [if_neg]; · rfl
      exact fun q => hm (frob_dvd h hP hφ (by simpa [mul_assoc] using inv_mem (N _ (h1 i) _ q)))
    · rw [Multiset.sum_map_mul_left, Multiset.map_bind, Multiset.sum_bind, Multiset.sum_eq_zero, mul_zero]
      refine Multiset.forall_mem_map_iff.2 fun a ha => roots_zero (BaseChangeAndInduction.fd_pos h w) ?_ ((a7 w hw).2 a ha)
      rwa [fd_eq N h hP (BaseChangeAndInduction.mem_placesOver₆.1 hw)]

end DworkFamily.AutomorphicInductionAllRanks.IsobaricFrobeniusEigenvalues₂
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ)
include b

lemma residual_iso_twisted_fibres : Iso (Gal (Lp ⊔ L)) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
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

lemma big_residual_twisted_fermat_fibre : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c 0) (chi ψl η'))) := by
  rw [b.redR]; exact b.bo.bigW
lemma big_residual_twisted_family_fibre : Big (Lp ⊔ L) (red (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) := big_iso (iso_symm b.residual_iso_twisted_fibres) b.big_residual_twisted_fermat_fibre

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
  have cd := (b.isConjDualFiniteOrderChar_teichmuller₂ b.fL le_rfl).cd s hs sn g hg
  have e : chi ψl η' g * chi ψl η' (s * g * s⁻¹) = (ψl g * ψl (s * g * s⁻¹))⁻¹ := by
    simp only [chi]
    rw [mul_mul_mul_comm, mul_comm (CharacterTwistImage.teichmullerUnitLift l (η' g)), cd, mul_one, mul_inv]
  rw [← coe_mul', e]
  have h := coe_inv' (ψl g * ψl (s * g * s⁻¹))
  rw [coe_mul' (ψl g)] at h
  generalize ((((ψl g * ψl (s * g * s⁻¹))⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = y at h ⊢
  generalize ((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l) = a at h H
  linear_combination (-y) * H + (eps l g ^ (N - n - 1)) * h

lemma surj (i : Fin n) : ∃ g ∈ Gal (Lp ⊔ L), ActsOnRootsOfUnityByPow N g ((u : ZMod N) ^ i.val) := by
  have sw := b.sw
  have par := sw.par
  have hN := one_lt par
  have lL : Gal (Lp ⊔ L) ≤ Gal L := Gal_anti le_sup_right
  have fdL : FiniteDimensional ℚ L := inferInstance
  obtain ⟨P₀, h₀, -⟩ := sw.two0
  obtain ⟨-, -, -, hP₀, -, ϑ₀, T₀, tc₀, hto₀, -⟩ := sw.tyW P₀ h₀
  have := hP₀.isPrime
  have := hP₀
  have heP : (e : Zb) ∉ P₀ := fun h => sw.ep.one_lt.ne' (Nat.Coprime.eq_one_of_dvd tc₀ (ha.prime_dvd_residue_card fdL hP₀ sw.ep h))
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob L P₀
  have oe : ActsOnRootsOfUnityByPow e φ (GaloisComparison.qq L P₀ : ZMod e) := FrobeniusMonomialShape.actsOnRootsOfUnityByPow_of_natCast rfl fun z hz => FrobeniusMonomialShape.frob_root heP hφ hz
  obtain ⟨σ, hσ⟩ := ex_sig par sw.k0 sw.ep sw.eN hφ.1 oe hto₀
  have cL : c ∈ L := (inf_le_left : kp L ≤ L) sw.const_mem_plusField
  obtain ⟨θ, -, -, -, -, hθ, -, hind⟩ := Fl.fer L c fdL sw.k0 cL sw.c0
  obtain ⟨W0, hI, X, hX⟩ := hind σ hσ
  have ir : Irr (Gal (Lp ⊔ L)) (gen (Fl.R c 0)) := by
    have i1 := b.big_residual_twisted_fermat_fibre.1
    rw [CharacterTwistImage.red_tw] at i1
    have i2 := CharacterTwistImage.irr_tw (fun g => (CharacterTwistImage.residueUnit₃ l (chi ψl η' g))⁻¹) i1
    rw [CharacterTwistImage.tw_inv] at i2
    exact TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left i2)
  exact ind_surj par sw.k0 lL hσ hI (irr_iso (iso_gen (iso_mono lL (iso_symm ⟨X, hX⟩))) ir) i

lemma sig : ∃ σ : Fin n → G, (∀ i, σ i ∈ Gal (Lp ⊔ L) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) ∧ σ ⟨0, b.sw.par.np.pos⟩ = 1 := by
  have hN := one_lt b.sw.par
  choose f hf hf' using fun i : Fin n => b.surj i
  refine ⟨fun i => if i.val = 0 then 1 else f i, fun i => ?_, by simp⟩
  by_cases h : i.val = 0
  · simp only [h, if_true, pow_zero]
    exact ⟨one_mem _, RootOfUnityExponent.actsByPow_one_of_mem_gal_cyclotomic hN (one_mem _)⟩
  · simp only [h, if_false]
    exact ⟨hf i, hf' i⟩

lemma split_or_inertia_le_gal_cyclotomic_tower {σ : Fin n → G} (hσ : ∀ i, σ i ∈ Gal (Lp ⊔ L) ∧ ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val)) (hσ0 : σ ⟨0, b.sw.par.np.pos⟩ = 1)
    [NumberField (Lp ⊔ L : Fld)] (P : Ideal Zb) (hP : P.IsMaximal) :
    Spl (Lp ⊔ L) P ∨ Ine P ⊓ Gal (Lp ⊔ L) ≤ Gal ((Lp ⊔ L) ⊔ cyc N) := by
  have sw := b.sw
  by_cases hD : P ∈ D₀
  · exact .inl (mh1.spl_mono sw.fd.1 b.fL.1 le_sup_right (sw.dv0.spl P hD))
  refine .inr fun g hg => ?_
  by_cases hl : (l : Zb) ∈ P
  · exact mem_Gal_sup.2 ⟨hg.2, RootOfUnityExponent.inertia_le_gal_cyclotomic hP (one_lt sw.par) (RootOfUnityExponent.nat_notin hP hl sw.lN) hg.1⟩
  · exact ram_M Fl sw.par b.fL (b.k0 b.fL le_rfl) (b.ck b.fL le_rfl) sw.c0 (hf.rep_of (b.isCharacter_inv_towerChar b.fL le_rfl)) hσ hσ0 hg.2
      (sw.unrW P hP hD hl g ⟨hg.1, Gal_anti le_sup_right hg.2⟩)

theorem seed [NumberField (Lp ⊔ L : Fld)] (hS : SeedX) (hLw : LocalLiftingRing.Laws PadicHodge.D) (hSim : PolarisedDeformation.K.Sim) :
    ∃ π : Cusp (Lp ⊔ L : Fld) (Fin n), W0 π ∧ AutomorphyLifting.E.IsAttachedHalfExponent π ιl (AutomorphyLifting.E.hf n) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π P := by
  obtain ⟨σ, hσ, hσ0⟩ := b.sig
  have sw := b.sw
  have fL := b.fL
  exact hS N n u l jl ιl Jl Fl (Lp ⊔ L) c (chi ψl η') σ sw.par sw.lN fL (b.k0 fL le_rfl) (b.const_mem_plusField fL le_rfl) sw.c0
    (hf.rep_of (b.isCharacter_chi₃ fL le_rfl)) (fun s hs sn g hg => b.char_mul_conj_eq_cyclotomic_pow hs sn hg) (fun P hP hl => b.crystalline_twisted_fermat_fibre hLw hP hl hSim)
    hσ (fun i hi => (congrArg σ (Fin.ext hi)).trans hσ0) (fun P hP => b.split_or_inertia_le_gal_cyclotomic_tower hσ hσ0 P hP) ⟨B, fun P hP o => b.uR hP o⟩
    (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left b.big_residual_twisted_fermat_fibre.1))

lemma fM : Fd ((Lp ⊔ L) ⊔ cyc N) := fd_M b.sw.par (one_lt b.sw.par) b.fL (b.k0 b.fL le_rfl)
lemma lM : Lp ⊔ L ≤ (Lp ⊔ L) ⊔ cyc N := le_sup_left

lemma tr_M {P : Ideal Zb} (hP : P.IsMaximal) (o : Off B P) {φ : G} (hφ : IsFrob ((Lp ⊔ L) ⊔ cyc N) P φ) {k : ℕ} (k0 : 0 < k) :
    ιp (gen (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) (φ⁻¹ ^ k)).val.trace =
      ιl (gen (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (φ⁻¹ ^ k)).val.trace := by
  have fM := b.fM
  have lM := b.lM
  have := hP
  have fd := b.fd fM lM
  obtain ⟨h0, h1, uP, uL, cmp, -⟩ := b.off P hP o
  have hq : GaloisComparison.qq ((Lp ⊔ L) ⊔ cyc N) P ≡ 1 [MOD N] := qq_modEq_one_of_isFrob (one_lt b.sw.par) (b.o_N hP o) Gal_sup_le_right hφ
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

theorem charpoly_eq_over_cyclotomic [NumberField (Lp ⊔ L : Fld)] {π : Cusp (Lp ⊔ L : Fld) (Fin n)} {R : Rep n (Ol p)} (aR : AutomorphyLifting.E.IsAttachedHalfExponent π ιp (AutomorphyLifting.E.hf n) R)
    (aV : AutomorphyLifting.E.IsAttachedHalfExponent π ιl (AutomorphyLifting.E.hf n) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹)) :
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
  have e1 := trace_pow_frobenius_inv_compatible hP (le_sup_left : (Lp ⊔ L) ≤ (Lp ⊔ L) ⊔ cyc N) rR rV (hBR P hP oR).2 (hBV P hP oV).2 hφ k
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
end DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem exists_twist_infinityType_eq_tower {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hL : PadicHodge.T.HodgeTateDeRhamProperties l)
    (hT : PadicHodge.T.Trans l) (fK : Fd K) (hn : 0 < n) {π : Cusp K (Fin n)} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {χ : G → (Ol l)ˣ}
    (cπ : IsUnitaryConjSelfDual π) (ra : π.IsRegularAlgebraic) (rχ : IsRep (Gal K) (c1 χ)) (sχ : Sm (Gal K) χ)
    (dχ : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, χ (s * g * s⁻¹) * χ g = 1) (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R) :
    ∃ π₁ : Cusp K (Fin n), IsUnitaryConjSelfDual π₁ ∧ π₁.IsRegularAlgebraic ∧ (∀ τ, π₁.inf τ = π.inf τ) ∧ AutomorphyLifting.E.IsAttachedHalfExponent π₁ ι (AutomorphyLifting.E.hf n) (TensorProductLifting.tw R χ) := by
  obtain ⟨χ', cχ, aχ, iχ, lχ, -⟩ := hCh l K ι 0 χ 0 fK rχ (fun s hs hs' g hg' => by
    have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (dχ s hs hs' g hg')
    simp only [Units.val_mul, Units.val_one] at this
    simp only [mul_zero, zpow_zero, one_mul]
    rw [mul_comm]
    simpa using this) fun P hP hl => deRham_weight_zero_of_smooth hL hT hP hl rχ sχ
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ'
  have inf0 : ∀ τ, κ.cusp.inf τ = {0} := fun τ => by
    obtain ⟨j, rfl⟩ := emb_of ι τ
    simpa using iχ j
  have aE : AutomorphyLifting.E.IsAttachedHalfExponent κ.cusp ι 0 (c1 χ) := ((hAt l 1 K ι κ.cusp 0 (c1 χ)).1 0 (by simp)).2 aχ
  have tw := ((hAt l n K ι π (AutomorphyLifting.E.hf n) R).2 hn cπ.1 a).2.1 κ 0 χ aE
  rw [add_zero] at tw
  obtain ⟨w, ww⟩ := ra
  refine ⟨π.tw κ, conjSelfDual_twist_heckeChar cπ cχ, ⟨w, weight_twist_heckeChar fK ww inf0⟩, fun τ => ?_, tw⟩
  obtain ⟨_, -⟩ := fd_cm K fK
  rw [da.inf_tw, inf0]
  simp only [multisetSumset, Multiset.map_singleton, add_zero]
  exact (Multiset.bind_singleton _ fun a => a).trans (Multiset.map_id' _)

lemma coe_inj {l : ℕ} [Fact l.Prime] {a b : (Ol l)ˣ} (h : ((a : Ol l) : Ql l) = ((b : Ol l) : Ql l)) : a = b :=
  Units.ext (Subtype.ext h)

lemma charpoly_smul_eq_of_sq_eq_one {l n : ℕ} [Fact l.Prime] {A B : Matrix (Fin n) (Fin n) (Ql l)} {c : Ql l} (hc : c * c = 1) (ι : Ql l ≃+* ℂ)
    (h : A.charpoly = (c • B).charpoly) : (c • A).charpoly = B.charpoly := by
  refine ka.charpoly_eq_of_trace_pow_eq₂ ι.toRingHom fun k => ?_
  have e1 : (A ^ k).trace = ((c • B) ^ k).trace := by
    apply ι.toRingHom.injective
    obtain ⟨M, c1⟩ : ∃ M, A.charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.polyOf M := ⟨_, by
      have := ka.charpoly_eq_poly_of_roots (A.map ι.toRingHom)
      rwa [Matrix.charpoly_map] at this⟩
    have c2 : (c • B).charpoly.map ι.toRingHom = AutomorphicRepresentationsGL.polyOf M := h ▸ c1
    exact (ka.trace_pow_eq_sum_of_charpoly ι.toRingHom c1 k).trans (ka.trace_pow_eq_sum_of_charpoly ι.toRingHom c2 k).symm
  rw [_root_.smul_pow, Matrix.trace_smul, e1, _root_.smul_pow, Matrix.trace_smul, smul_smul, ← mul_pow, hc, one_pow, one_smul]

theorem twistM_of (clif : DworkFamily.ResidualMatchingAllRanks.CliffordCentralExtension) (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p)
    (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : TwistM := by
  intro l n _ K M _ ι π R V n0 fK gal le fM cm cπ ra aR sR pR rV ae irM pV cp
  obtain ⟨c', hc'⟩ := hu.conj_ex
  obtain ⟨η, hη, η1, η2, hcp⟩ := clif l n (n - 1) K M V R n0 gal le fM cm ⟨c', hu.conj_mem hc', fK.1.cx c' hc'⟩ rV aR.1
    irM sR pV pR fun g hg => (cp g hg).symm
  have hMK : Gal M ≤ Gal K := Gal_anti le
  have pm : ∀ g ∈ Gal K, η g = 1 ∨ η g = -1 := fun g hg => by
    have h := η2 g hg
    rw [sq, ← Units.val_inj, Units.val_mul, Units.val_one] at h
    rcases mul_self_eq_one_iff.1 h with e | e
    · exact .inl (Units.ext e)
    · exact .inr (Units.ext (by simpa using e))
  let θ : G → (Ol l)ˣ := fun g => if η g = 1 then 1 else -1
  have val : ∀ g ∈ Gal K, ((θ g : Ol l) : Ql l) = (η g : Ql l) := fun g hg => by
    rcases pm g hg with e | e
    · simp [θ, e]
    · have : (-1 : (Ql l)ˣ) ≠ 1 := fun z => by
        have h2 : ((-1 : (Ql l)ˣ) : Ql l) = 1 := by rw [z]; rfl
        have h3 : (2 : Ql l) = 0 := by
          have : (-1 : Ql l) = 1 := by simpa using h2
          linear_combination -this
        exact two_ne_zero h3
      simp [θ, e, this]
  have hom : IsHom (Gal K) θ := fun a ha b hb => coe_inj (by
    rw [val _ (mul_mem ha hb), hη a ha b hb, Units.val_mul]
    have := val a ha
    have := val b hb
    simp only [Units.val_mul]
    push_cast
    rw [val a ha, val b hb])
  have sm : Sm (Gal K) θ := ⟨M, fM, fun g hg hgM => coe_inj (by
    rw [val g hg, η1 g hgM]
    rfl)⟩
  have ch := CharacterTwistImage.isCh_of_isHom_of_sm hom sm
  have dχ : ∀ s ∈ Gal (kp K), s ∉ Gal K → ∀ g ∈ Gal K, θ (s * g * s⁻¹) * θ g = 1 := fun s hs _ g hg => by
    have hy : s * g * s⁻¹ ∈ Gal K := mh1.conj_mem_gal_of_cm_kp fK.1 hs hg
    have hcm := cm s hs g hg
    have e : η (s * g * s⁻¹) = η g := by
      have h1 := hη _ (hMK hcm) g hg
      rw [η1 _ hcm, one_mul, inv_mul_cancel_right] at h1
      exact h1
    refine coe_inj ?_
    simp only [Units.val_mul, Units.val_one]
    push_cast
    rw [val _ hy, val g hg, e, ← Units.val_mul, ← sq, η2 g hg]
    rfl
  obtain ⟨π', c₁, ra₁, i₁, a₁⟩ := exists_twist_infinityType_eq_tower hAt hCh (hL l) (hT l) fK n0 cπ ra (hf.rep_of ch) sm dχ aR
  refine ⟨π', c₁, ra₁, i₁, ?_⟩
  obtain ⟨-, B₁, h⟩ := a₁
  obtain ⟨B₂, hB₂⟩ := ae
  refine ⟨rV, B₁ ∪ B₂, fun P hP o => ?_⟩
  have o1 : Off B₁ P := fun q hq => o q (Finset.mem_union_left _ hq)
  have o2 : Off B₂ P := fun q hq => o q (Finset.mem_union_right _ hq)
  obtain ⟨sp, -, fr⟩ := h P hP o1
  refine ⟨sp, hB₂ P hP o2, fun φ hφ => ?_⟩
  have mφ : φ⁻¹ ∈ Gal K := inv_mem hφ.1
  rw [← fr φ hφ, AutomorphicRepresentationsGL.gen_tw, val _ mφ]
  congr 1
  refine (charpoly_smul_eq_of_sq_eq_one ?_ ι (hcp _ mφ)).symm
  have := congrArg (fun x : (Ql l)ˣ => (x : Ql l)) (η2 _ mφ)
  simpa [sq] using this

end DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FiniteOrderTwist
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {C : ℕ} {L : Fld} [NumberField L] {c : Qb}
  {r : Rep n (Ol p)} {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {Lp : Fld} {τ : Qb}
  {η : G → (kl p)ˣ} {η' : G → (kl l)ˣ} {D₀ : Set (Ideal Zb)} {e m : ℕ} {c₁ τ₁ : Zb} {B : Finset ℕ} {μ : HodgeTateWeightFamily p}

theorem b1_ex (S : PrimeSwitchInput N n u p l jp jl ιp ιl Jp Jl Fp Fl C L c r ψp ψl D₀ e μ)
    (Rs : ResOut N L ∅ p l c Fp.R Fl.R (red (TensorProductLifting.tw r ψp)) Lp τ η η')
    (Bo : BigOut p l (Lp ⊔ L) r (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) η η') (m0 : 0 < m) (ml : ¬ l ∣ m)
    (hc : (c₁ : Qb) = c * (m : Qb) ^ N) (hτ : (τ₁ : Qb) = τ * m) :
    ∃ B, B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ := by
  have mne : (m : Qb) ≠ 0 := by exact_mod_cast m0.ne'
  have N0 : N ≠ 0 := by have := S.par.three; omega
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
  obtain ⟨M', fM', hM'⟩ := (CharacterTwistImage.cd_teichmullerUnitLift Rs.cdP).sm
  obtain ⟨B₄, h₄⟩ := CharacterTwistImage.ram_B fM'
  obtain ⟨B₅, h₅⟩ := S.unrAe
  refine ⟨B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ {l, p} ∪ N.primeFactors, S, Rs, Bo, m0, ml, hc, hτ, by simp, by simp,
    fun q hq d => Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, d, N0⟩), fun P hP o => ?_, fun P hP o => ?_⟩
  · have o1 : Off B₁ P := fun q hq => o q (by simp [hq])
    have o2 : Off B₂ P := fun q hq => o q (by simp [hq])
    have o3 : Off B₃ P := fun q hq => o q (by simp [hq])
    have pP : (p : Zb) ∉ P := o p (by simp) Fact.out
    have lP : (l : Zb) ∉ P := o l (by simp) Fact.out
    obtain ⟨a1, a2⟩ := h₁ P hP o1
    obtain ⟨a3, a4, a5⟩ := h₂ P hP o2 pP lP
    exact ⟨a1, a2, a3, a4, a5, fun g hg => hM g hg.2 (h₃ P hP o3 hg.1)⟩
  · have o4 : Off B₄ P := fun q hq => o q (by simp [hq])
    have o5 : Off B₅ P := fun q hq => o q (by simp [hq])
    exact ⟨h₅ P hP o5, fun g hg => hM' g hg.2 (h₄ P hP o4 hg.1)⟩

namespace B1
variable (b : B1 ιp ιl Fp Fl C L c r ψp ψl Lp τ η η' D₀ e m c₁ τ₁ B μ)
include b

lemma cdE : IsConjDualFiniteOrderChar (Lp ⊔ L) fun g => CharacterTwistImage.teichmullerUnitLift p (η g) := CharacterTwistImage.cd_teichmullerUnitLift b.rs.cdP

lemma rT : IsRep (Gal (Lp ⊔ L)) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) :=
  AutomorphicRepresentationsGL.rep_tw (b.sw.rep.mono (Gal_anti le_sup_right)) (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar b.cdE)

lemma polarised_teichmuller_twist₂ : Pol (kp (Lp ⊔ L)) (Lp ⊔ L) (eps p) (gen (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g))) :=
  CharacterTwistImage.pol_tw b.cdE (BrauerDescentCMFields.pol_mono b.sw.fd b.fL le_sup_right b.sw.pol)

lemma aeT : AutomorphyLifting.UnrAe (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) := ⟨B, fun P hP o g hg => by
  obtain ⟨u1, u2⟩ := b.off2 P hP o
  rw [CharacterTwistImage.tw_one (u2 g hg)]
  exact u1 g ⟨hg.1, Gal_anti le_sup_right hg.2⟩⟩

lemma pcT (hLw : LocalLiftingRing.Laws PadicHodge.D) (hS : PolarisedDeformation.K.Sim) (hL : PadicHodge.T.HodgeTateDeRhamProperties p) (hT : PadicHodge.T.Trans p) [NumberField (Lp ⊔ L : Fld)]
    {P : Ideal Zb} (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) :
    PadicHodge.D.IsPotentiallyCrystalline₂ (Lp ⊔ L) P (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) ∧
      PadicHodge.D.dR n p (Lp ⊔ L) P (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) μ := by
  have sw := b.sw
  obtain ⟨⟨k', le, fk', cr⟩, dr⟩ := sw.pcr P hP hp
  obtain ⟨N₀, f₀, h₀⟩ := b.cdE.sm
  haveI := f₀
  haveI := fk'
  have fKK : FiniteDimensional ℚ (Lp ⊔ L : Fld) := inferInstance
  set k₂ : Fld := k' ⊔ ((Lp ⊔ L) ⊔ N₀) with hk₂
  have f₂ : FiniteDimensional ℚ k₂ := inferInstance
  have l1 : k' ≤ k₂ := le_sup_left
  have l2 : Lp ⊔ L ≤ k₂ := le_sup_left.trans le_sup_right
  have l3 : N₀ ≤ k₂ := le_sup_right.trans le_sup_right
  have rT := b.rT
  refine ⟨⟨k₂, l2, f₂, ?_⟩, ?_⟩
  · refine (hLw.res n p k' k₂ P r _ ⟨fk', hP, hp⟩ ⟨f₂, hP, hp⟩ (inf_le_inf_left _ (Gal_anti l1))
      ((sw.rep.mono (Gal_anti le)).mono loc_le) ((rT.mono (Gal_anti l2)).mono loc_le) ⟨1, fun h hh => ?_⟩).1 cr
    rw [CharacterTwistImage.gen_tw_one (h₀ h (Gal_anti l2 hh.2) (Gal_anti l3 hh.2))]
    simp
  · have tK : LocalLiftingRing.At p (Lp ⊔ L) P := ⟨fKK, hP, hp⟩
    have i1 : IsRep (loc (Lp ⊔ L) P) r := (sw.rep.mono (Gal_anti le_sup_right)).mono loc_le
    have rc : IsRep (Gal (Lp ⊔ L)) (c1 fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) := hf.rep_of (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar b.cdE)
    have d1 := (hLw.res n p L (Lp ⊔ L) P r r ⟨inferInstance, hP, hp⟩ tK (inf_le_inf_left _ (Gal_anti le_sup_right))
      (sw.rep.mono loc_le) i1 ⟨1, fun g _ => by simp⟩).2 _ dr
    have d2 := deRham_weight_zero_of_smooth hL hT hP hp rc b.cdE.sm
    have d3 := deRham_twist_weights_sum hS tK i1 (hu.isRep_mono loc_le rc) d1 d2
    have e0 : (fun j => multisetSumset (μ j) ({0} : Multiset ℤ)) = μ := by
      funext j
      simp only [multisetSumset, Multiset.map_singleton, add_zero]
      exact (Multiset.bind_singleton _ fun a => a).trans (Multiset.map_id' _)
    rwa [e0] at d3

end B1
end DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction

namespace DworkFamily.FontaineMazurAllRanks
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.F.CyclotomicInductionSwitch DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction DworkFamily.ClearedFamilyPolarisation
set_option backward.isDefEq.respectTransparency false

theorem primeSwitch_of_clifford {X : ∀ (N n p : ℕ) [Fact p.Prime], Fld → Rep n (Ol p) → (G → (kl p)ˣ) → Prop}
    (twist : ∀ (N n p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (ι : Ql p ≃+* ℂ) (π : Cusp K (Fin n))
      (R V r : Rep n (Ol p)) (η : G → (kl p)ˣ), X N n p K r η → Iso (Gal K) (TensorProductLifting.tw (red r) η) (red V) → 0 < n → Fd K →
      GalOver (kp K) (K ⊔ cyc N) → FiniteDimensional ℚ (K ⊔ cyc N : Fld) →
      (∀ s ∈ Gal (kp K), ∀ g ∈ Gal K, s * g * s⁻¹ * g⁻¹ ∈ Gal (K ⊔ cyc N)) → IsUnitaryConjSelfDual π → π.IsRegularAlgebraic →
      AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) R → AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal K) (gen R) → Pol (kp K) K (eps p) (gen R) → IsRep (Gal K) V →
      AutomorphyLifting.UnrAe K V → Irr (Gal K) (gen V) → Pol (kp K) K (eps p) (gen V) →
      (∀ g ∈ Gal (K ⊔ cyc N), (gen R g).val.charpoly = (gen V g).val.charpoly) →
      ∃ π' : Cusp K (Fin n), IsUnitaryConjSelfDual π' ∧ π'.IsRegularAlgebraic ∧ (∀ τ, π'.inf τ = π.inf τ) ∧ AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf n) V)
    (liftM : AutomorphyLifting.X.LiftM) (liftB : AutomorphyLifting.E.LiftB) (gal0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (seed : SeedX) (fw : DworkFamily.T.CrystallineLiftWeightsConstant)
    (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : PrimeSwitchWithHyp X := by
  intro n hn3
  obtain ⟨Cp, hM⟩ := liftM n
  refine ⟨Cp, fun N => ?_⟩
  obtain ⟨C₂, h₂⟩ := liftB n
  obtain ⟨C₁, h₁⟩ := fw n (N - 2)
  refine ⟨C₂ + C₁, ?_⟩
  intro u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c r ψp ψl Lp τ η η' D₀ e μ cp sw Rs Bo dg hX
  have lp : l.Prime := Fact.out
  have lC := sw.lC
  have par := sw.par
  have hN := one_lt par
  obtain ⟨m, c₁, τ₁, m0, ml, hc, hτ⟩ := scale_ex lp N (by omega) (c := c) (τ := τ)
    (fun P hP hl => (sw.cl P hP hl).2.1) (fun P hP hl => (Rs.good P hP hl).1)
  obtain ⟨B, b⟩ := b1_ex sw Rs Bo m0 ml hc hτ
  have fL := b.fL
  have nf : NumberField (Lp ⊔ L : Fld) := hu.nf fL
  refine ⟨nf, ?_⟩
  have one := par.np.one_lt
  have n0 := par.np.pos
  obtain ⟨π₀, w₀, a₀, s₀⟩ := b.seed seed hLw hSim
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box n (n - 1) (Lp ⊔ L) P (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) :=
    fun P hP hl => b.box_twisted_family_fibre hLw hP hl hSim fun R R' μ => h₁ l (Lp ⊔ L) P R R' μ (by omega)
  have lf : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw (Fl.R c τ) fun g => (ψl g)⁻¹) (TensorProductLifting.tw (Fl.R c 0) (chi ψl η')) :=
    ⟨b.rVl fL le_rfl, b.polarised_twist_at_l fL le_rfl, b.residual_iso_twisted_fibres, ⟨B, fun P hP o => b.uVl hP o⟩, b.big_residual_twisted_family_fibre⟩
  obtain ⟨π₁, w₁, a₁⟩ := h₂ l (Lp ⊔ L) ιl π₀ _ _ one fL ⟨by omega, fun P hP hl => b.decl hP hl⟩ w₀ s₀ a₀ lf box
  have ra : π₁.IsRegularAlgebraic := ⟨0, w₁.2⟩
  obtain ⟨⟨R, aR, sR⟩, cmpR⟩ := gal0 p n (Lp ⊔ L) ιp π₁ n0 fL w₁.1 ra
  have cmp := cmpR R aR sR
  have cpM := b.charpoly_eq_over_cyclotomic aR a₁
  have gal : GalOver (kp (Lp ⊔ L)) ((Lp ⊔ L) ⊔ cyc N) := ⟨inf_le_left.trans le_sup_left, fun g hg h hh =>
    mem_Gal_sup.2 ⟨mh1.conj_mem_gal_of_cm_kp fL.1 hg (Gal_sup_le_left hh), conj_mem_gal_cyclotomic g h (Gal_sup_le_right hh)⟩⟩
  have cm : ∀ s ∈ Gal (kp (Lp ⊔ L)), ∀ g ∈ Gal (Lp ⊔ L), s * g * s⁻¹ * g⁻¹ ∈ Gal ((Lp ⊔ L) ⊔ cyc N) := fun s hs g hg =>
    mem_Gal_sup.2 ⟨(Gal (Lp ⊔ L)).mul_mem (mh1.conj_mem_gal_of_cm_kp fL.1 hs hg) ((Gal (Lp ⊔ L)).inv_mem hg), comm_cyc' hN⟩
  have rVp := b.rVp fL le_rfl
  have iV : Iso (Gal (Lp ⊔ L)) (TensorProductLifting.tw (red r) η) (red (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹)) := b.reduction_twist_teichmuller ▸ b.iV
  obtain ⟨π₃, c₃, ra₃, i₃, aV⟩ := twist N n p (Lp ⊔ L) ιp π₁ R _ r η hX iV n0 fL gal b.fM.1.fd cm w₁.1 ra aR sR
    cmp.1 rVp ⟨B, fun P hP o => b.uVp hP o⟩ (TensorProductLifting.irr_gen (mm1.irr_mono inf_le_left b.big_image_twisted_fibre_mod_p.1)) (b.polarised_twist_at_p fL le_rfl) cpM
  have lf2 : AutomorphyLifting.IsPolarisedLift (Lp ⊔ L) (TensorProductLifting.tw r fun g => CharacterTwistImage.teichmullerUnitLift p (η g)) (TensorProductLifting.tw (Fp.R c τ) fun g => (ψp g)⁻¹) :=
    ⟨b.rT, b.polarised_teichmuller_twist₂, b.iV, b.aeT, b.bigr⟩
  have dg' : n * n < (Gal (cyc p)).relIndex (Gal (Lp ⊔ L : Fld)) := by
    have := Nat.zero_le (n * n)
    omega
  obtain ⟨π₂, c₂, ra₂, i₂, a₂⟩ := hM p (Lp ⊔ L) ιp π₃ _ _ μ cp one fL dg' c₃ ra₃ aV lf2
    fun P hP hp => have h := b.pcT hLw hSim (hL p) (hT p) hP hp; ⟨h.1, h.2, fun j _ => sw.reg j⟩
  have cdχ := CharacterTwistImage.isConjDualFiniteOrderChar_inv b.cdE
  obtain ⟨π, cπ, rπ, iπ, a⟩ := exists_twist_infinityType_eq_tower hAt hCh (hL p) (hT p) fL n0 c₂ ra₂ (hf.rep_of (CharacterTwistImage.isChar_of_isConjDualFiniteOrderChar cdχ)) cdχ.sm cdχ.cd a₂
  rw [CharacterTwistImage.tw_inv] at a
  refine ⟨π, ⟨cπ, rπ, fun j => ?_, a⟩⟩
  have ej : ιp.symm.toRingHom.comp (ιp.toRingHom.comp j) = j := RingHom.ext fun x => by simp
  rw [iπ, i₂, ej]

theorem primeSwitchAllRanks_of_lifting (liftM : AutomorphyLifting.X.LiftM) (liftB : AutomorphyLifting.E.LiftB) (gal0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (twist : TwistX) (seed : SeedX) (fw : DworkFamily.T.CrystallineLiftWeightsConstant)
    (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : PrimeSwitchAllRanks := by
  have H : PrimeSwitchWithHyp fun _ _ _ _ _ _ _ => True :=
    primeSwitch_of_clifford (fun N n p _ K _ ι π R V r η _ _ n0 fK gal fM cm c ra a s pR rV ae ir pV cp =>
      twist p n K (K ⊔ cyc N) ι π R V n0 fK gal le_sup_left fM cm c ra a s pR rV ae ir pV cp)
      liftM liftB gal0 seed fw hAt hCh hSim hLw hL hT
  intro n hn
  obtain ⟨Cp, h⟩ := H n hn
  refine ⟨Cp, fun N => ?_⟩
  obtain ⟨C, h'⟩ := h N
  exact ⟨C, fun u p l _ _ jp jl ιp ιl Jp Jl Fp Fl L _ c r ψp ψl Lp τ η η' D₀ e μ cp sw Rs Bo dg =>
    h' u p l jp jl ιp ιl Jp Jl Fp Fl L c r ψp ψl Lp τ η η' D₀ e μ cp sw Rs Bo dg trivial⟩

theorem primeSwitchIrreducibleOnCyclotomic_of_clifford (clif : DworkFamily.ResidualMatchingAllRanks.CliffordCentralExtension) (liftM : AutomorphyLifting.X.LiftM) (liftB : AutomorphyLifting.E.LiftB) (gal0 : AutomorphyLifting.E.GaloisRepresentationExistsEveryRank) (seed : SeedX)
    (fw : DworkFamily.T.CrystallineLiftWeightsConstant) (hAt : AutomorphyLifting.E.At) (hCh : PolarisedDeformation.K.Ch) (hSim : PolarisedDeformation.K.Sim) (hLw : LocalLiftingRing.Laws PadicHodge.D)
    (hL : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.HodgeTateDeRhamProperties p) (hT : ∀ (p : ℕ) [Fact p.Prime], PadicHodge.T.Trans p) : PrimeSwitchIrreducibleOnCyclotomic :=
  primeSwitch_of_clifford (fun N n p _ K _ ι π R V r η hX iV n0 fK gal fM cm c ra a s pR rV ae ir pV cp =>
    twistM_of clif hAt hCh hL hT p n K (K ⊔ cyc N) ι π R V n0 fK gal le_sup_left fM cm c ra a s pR rV ae
      (TensorProductLifting.irr_gen (irr_iso (iso_mono Gal_sup_le_left iV) hX)) pV cp)
    liftM liftB gal0 seed fw hAt hCh hSim hLw hL hT

end DworkFamily.FontaineMazurAllRanks

end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.AutomorphicInductionAllRanks.AutomorphicInductionTower
open PolarisedDeformation PolarisedDeformation.ke

theorem tower_sup_of_solvableStep {L₀ E : Fld} (h0 : Fd L₀) (hE : ∀ c, GreenbergWilesCohomology.Conj c → c ∈ Gal E)
    (ram : ∀ P : Ideal Zb, P.IsMaximal → Spl L₀ P ∨ Ine P ⊓ Gal L₀ ≤ Gal (L₀ ⊔ E)) :
    ∀ (N : ℕ) (F L : Fld), ((Gal E).subgroupOf (Gal F)).index = N → SolStep F E → F ≤ L →
      FieldTower₃ L₀ L → FieldTower₃ L₀ (L ⊔ E) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro F L hN S hFL tL
  obtain ⟨le, fd, nm, sol⟩ := S
  have := fd
  have := nm
  have := sol
  have := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional E
  have fL : Fd L := (fieldTower_isUnramifiedCMField_and_le tL h0).1
  by_cases c : Nontrivial (Gal F ⧸ (Gal E).subgroupOf (Gal F))
  swap
  · have : (Gal E).subgroupOf (Gal F) = ⊤ := by simpa [QuotientGroup.nontrivial_iff] using c
    have eF : E ≤ F := fun a ha => mem_of_fixed fun g hg =>
      mem_Gal.1 (Subgroup.subgroupOf_eq_top.1 this hg) a ha
    rw [sup_eq_left.2 (eF.trans hFL)]
    exact tL
  obtain ⟨d, f, s, hd, hs⟩ := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.ex_zmod (Γ := Gal F ⧸ (Gal E).subgroupOf (Gal F))
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective s
  let x := f.comp (QuotientGroup.mk' ((Gal E).subgroupOf (Gal F)))
  let H : Subgroup G := x.ker.map (Gal F).subtype
  have l1 : Gal E ≤ H := fun g hg => ⟨⟨g, Gal_anti le hg⟩, by
    show f _ = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff (N := (Gal E).subgroupOf (Gal F)) _).2 hg,
      map_one], rfl⟩
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono l1 (isOpen_Gal E)
  let k : Fld := IntermediateField.fixedField H
  have e : Gal k = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have l2 : Gal k ≤ Gal F := e ▸ Subgroup.map_subtype_le _
  have a1 : F ≤ k := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (l2 hg) a ha
  have a2 : k ≤ E := fun a ha => mem_of_fixed fun g hg => mem_Gal.1 (e ▸ l1 hg) a ha
  have mk : ∀ g : Gal F, x g = 1 ↔ (g : G) ∈ Gal k := fun g => by
    rw [e]; exact ⟨fun h => ⟨g, h, rfl⟩, fun ⟨y, h, e⟩ => Subtype.ext e ▸ h⟩
  have : Fact d.Prime := ⟨hd⟩
  have fk : FiniteDimensional ℚ k := FiniteDimensional.of_injective
    (IntermediateField.inclusion a2).toLinearMap (IntermediateField.inclusion_injective a2)
  have tL' : FieldTower₃ L₀ (L ⊔ k) := by
    let ξ : G → Multiplicative (ZMod d) := WeilDeligneTheory.R.ext1 (H := Gal F) fun g => x g
    have hξ : ∀ g (hg : g ∈ Gal F), ξ g = x ⟨g, hg⟩ := fun g hg => WeilDeligneTheory.R.ext1_mem _ hg
    have hGL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
    by_cases triv : ∀ g ∈ Gal L, ξ g = 1
    · have : k ≤ L := fun a ha => mem_of_fixed fun g hg =>
        mem_Gal.1 ((mk ⟨g, hGL hg⟩).1 ((hξ g (hGL hg)).symm.trans (triv g hg))) a ha
      rw [sup_eq_left.2 this]
      exact tL
    push Not at triv
    obtain ⟨g, hg, hne⟩ := triv
    have ha : Multiplicative.toAdd (ξ g) ≠ 0 := fun h => hne (toAdd_eq_zero.1 h)
    have hom : IsHom (Gal L) ξ := fun a ha' b hb => by
      rw [hξ a (hGL ha'), hξ b (hGL hb), hξ _ (mul_mem (hGL ha') (hGL hb)), ← map_mul]
      rfl
    refine tL.tail ⟨d, fL, fd_sup_real fL fk (fun c hc => Gal_anti a2 (hE c hc)), hd, le_sup_left,
      ⟨ξ, hom, fun y hy => ?_, g ^ (Multiplicative.toAdd (ξ g))⁻¹.val, pow_mem hg _, ?_⟩,
      fun P hP => ?_⟩
    · rw [mem_Gal_sup, hξ y (hGL hy), mk]
      exact ⟨fun h => ⟨hy, h⟩, fun h => h.2⟩
    · rw [hom_pow hom hg, ← ofAdd_toAdd (ξ g), ← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul,
        ZMod.natCast_zmod_val, inv_mul_cancel₀ ha]
    · rcases ram P hP with h | h
      · exact Or.inl (spl_of_tower tL fL h)
      · exact Or.inr fun y hy => mem_Gal_sup.2 ⟨hy.2, Gal_anti a2 (Gal_sup_le_right
          (h ⟨hy.1, Gal_anti (fieldTower_isUnramifiedCMField_and_le tL h0).2 hy.2⟩))⟩
  have lt : ((Gal E).subgroupOf (Gal k)).index < N := by
    rw [← hN]
    have m := Subgroup.relIndex_mul_relIndex (Gal E) (Gal k) (Gal F) (Gal_anti a2) l2
    have i0 : (Gal E).relIndex (Gal F) ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have i1 : (Gal k).relIndex (Gal F) ≠ 1 := fun h => by
      have := (mk s).2 (Subgroup.relIndex_eq_one.1 h s.2)
      exact one_ne_zero (α := ZMod d) (hs.symm.trans this)
    show (Gal E).relIndex (Gal k) < (Gal E).relIndex (Gal F)
    rw [← m] at i0 ⊢
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul i0))
      (Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨right_ne_zero_of_mul i0, i1⟩)
  have sk : SolStep k E := by
    obtain ⟨m, hm⟩ := sol
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective _), Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk'] at hm
    exact WeilDeligneTheory.B.Sol.step ⟨fd, ⟨a2, fun g hg a ha => nm.conj_mem ⟨a, Gal_anti le ha⟩ ha ⟨g, l2 hg⟩⟩, m,
      fun g hg => hm (map_derivedSeries_le_derivedSeries (Subgroup.inclusion l2) m ⟨g, hg, rfl⟩)⟩
  have := ih _ lt k (L ⊔ k) rfl sk le_sup_right tL'
  rwa [sup_assoc, sup_eq_right.2 a2] at this


section
open DworkFamily DworkFamily.F DworkFamily.CyclotomicCyclicStep DworkFamily.F.RootOfUnityExponent DworkFamily.F.CyclotomicInductionSwitch DworkFamily.ClearedFamilyPolarisation DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction
set_option backward.isDefEq.respectTransparency false
variable {N n u : ℕ} {K : Fld}

lemma comm_root (hN : 1 < N) (g h : G) {z : Qb} (hz : z ^ N = 1) : g (h z) = h (g z) := by
  obtain ⟨a, ha⟩ := ex_om' hN g
  obtain ⟨b, hb⟩ := ex_om' hN h
  rw [hb z hz, ha z hz, map_pow, map_pow, ha z hz, hb z hz, ← pow_mul, ← pow_mul, mul_comm]

lemma root_map (g : G) {z : Qb} (hz : z ^ N = 1) : (g z) ^ N = 1 := by
  rw [← map_pow, hz, map_one]

lemma comm_cyc (hN : 1 < N) (g h : G) : g * h * (h * g)⁻¹ ∈ Gal (cyc N) := by
  refine mem_Gal_cyc.2 fun z hz => ?_
  have hw : (((h * g)⁻¹ : G) z) ^ N = 1 := root_map _ hz
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, comm_root hN g h hw, ← AlgEquiv.mul_apply h g,
    ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

lemma sol_E (hN : 1 < N) {E : Fld} (hE : E ≤ cyc N) : SolStep ⊥ E := by
  have fC : FiniteDimensional ℚ (cyc N) := M.MonodromyTraceIdentity.fd_cyc (zero_lt_one.trans hN)
  have hc : ∀ g h : G, g * h * (h * g)⁻¹ ∈ Gal E := fun g h => Gal_anti hE (comm_cyc hN g h)
  have nm : ((Gal E).subgroupOf (Gal ⊥)).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    have := mul_mem (hc g x) hx
    simpa [mul_assoc] using this⟩
  refine ⟨bot_le, FiniteDimensional.of_injective (IntermediateField.inclusion hE).toLinearMap
    (IntermediateField.inclusion_injective hE), nm, Group.isSolvable_of_comm fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have := hc (b : G)⁻¹ (a : G)⁻¹
  simpa [mul_assoc] using this

lemma sup_realSubfield_cyclotomic_eq (par : IsDworkParameterAnyRank N n u) (hK0 : K0 N n u ≤ K) : K ⊔ kp (cyc N) = K ⊔ cyc N := by
  have hN := one_lt par
  refine le_antisymm (sup_le_sup_left inf_le_left _) (DworkFamily.BrauerDescentConjugateFields.le_of_Gal fun g hg => ?_)
  have hgK : g ∈ Gal K := Gal_sup_le_left hg
  have hgE : g ∈ Gal (kp (cyc N)) := Gal_sup_le_right hg
  have : NeZero N := ⟨(zero_lt_one.trans hN).ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have ζ0 : ζ ≠ 0 := hζ.ne_zero (zero_lt_one.trans hN).ne'
  have hζM : ζ ∈ cyc N := IntermediateField.subset_adjoin _ _ hζ.pow_eq_one
  have hy : ζ + ζ⁻¹ ∈ kp (cyc N) := hf.mem_maximalRealSubfield_iff₂.2 ⟨add_mem hζM (inv_mem hζM), fun c hc => by
    rw [map_add, map_inv₀, SolubleExtensionTower.conj_root hc (zero_lt_one.trans hN) hζ.pow_eq_one, inv_inv, add_comm]⟩
  have fix := mem_Gal.1 hgE _ hy
  rw [map_add, map_inv₀] at fix
  set w := g ζ with hw
  have w0 : w ≠ 0 := by simpa [hw] using ζ0
  have e : (w - ζ) * (w - ζ⁻¹) = 0 := by
    field_simp at fix ⊢
    linear_combination fix
  obtain ⟨i, hi⟩ := ex_i par hK0 hgK
  have hiζ := hi ζ hζ.pow_eq_one
  set a : ZMod N := (u : ZMod N) ^ i.val with ha
  have h3 : 3 ≤ N := par.three
  rcases mul_eq_zero.1 e with h | h
  · have h1 : ζ ^ a.val = ζ ^ 1 := by rw [← hiζ, pow_one, ← hw]; exact sub_eq_zero.1 h
    have h2 : a.val = 1 := hζ.pow_inj (ZMod.val_lt _) (by omega) h1
    refine mem_Gal_sup.2 ⟨hgK, mem_Gal_cyc.2 fun z hz => ?_⟩
    rw [hi z hz, h2, pow_one]
  · exfalso
    have h1 : ζ ^ (a.val + 1) = 1 := by
      rw [pow_succ, ← hiζ, ← hw, sub_eq_zero.1 h, inv_mul_cancel₀ ζ0]
    have h2 : ((a.val + 1 : ℕ) : ZMod N) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hζ.dvd_of_pow_eq_one _ h1)
    have h3' : a = -1 := by
      have : a + 1 = 0 := by simpa using h2
      exact eq_neg_of_add_eq_zero_left this
    exact par.neg ⟨i.val, i.2, h3'.symm.trans ha⟩

lemma normal_sup_cyclotomic : PolarisedDeformation.da.Nor K (K ⊔ cyc N) := fun g hg h hh => by
  refine mem_Gal_sup.2 ⟨mul_mem (mul_mem hg (Gal_sup_le_left hh)) (inv_mem hg),
    mem_Gal_cyc.2 fun z hz => ?_⟩
  have hw : ((g⁻¹ : G) z) ^ N = 1 := root_map _ hz
  have hc : h ((g⁻¹ : G) z) = (g⁻¹ : G) z := mem_Gal_cyc.1 (Gal_sup_le_right hh) _ hw
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

end
end DworkFamily.AutomorphicInductionAllRanks.AutomorphicInductionTower

namespace DworkFamily.AutomorphicInductionAllRanks
open PolarisedDeformation

theorem cyclotomicPrimeCyclicTower_holds : CyclotomicPrimeCyclicTower := by
  intro N n u K par hK hK0 hram
  have hN := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.one_lt par
  have e := AutomorphicInductionTower.sup_realSubfield_cyclotomic_eq par hK0
  refine ⟨?_, AutomorphicInductionTower.normal_sup_cyclotomic⟩
  have t := AutomorphicInductionTower.tower_sup_of_solvableStep (E := kp (cyc N)) hK (fun c hc => hu.conj_mem hc)
    (fun P hP => e ▸ hram P hP) _ ⊥ K rfl (AutomorphicInductionTower.sol_E hN inf_le_left) bot_le .refl
  rwa [e] at t

end DworkFamily.AutomorphicInductionAllRanks

end
end
