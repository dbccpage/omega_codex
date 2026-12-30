import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section

open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers

variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

def th (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) : G → ℂ := fun g => ι ((gen R g).val.trace * eps l g ^ e)

lemma eps_ne (g : G) : eps l g ≠ 0 := fun h => by
  have := LocalLiftingRing.B.eps_mul (l := l) g g⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, h, zero_mul] at this
  exact one_ne_zero this

lemma eps_inv (g : G) : eps l g⁻¹ = (eps l g)⁻¹ := by
  have := LocalLiftingRing.B.eps_mul (l := l) g g⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma eps_W (P : Ideal Zb) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ WW K P) :
    eps l g = (GaloisComparison.qq K P : Ql l) ^ deg K P g := by
  have q0 : (GaloisComparison.qq K P : Ql l) ≠ 0 := by
    have := (weil.phi (PolarisedDeformation.pt K P hP)).2.2.1
    exact Nat.cast_ne_zero.2 (by have : 1 < GaloisComparison.qq K P := this; omega)
  induction hg using Subgroup.closure_induction with
  | mem x hx => rw [LocalLiftingRing.B.eps_frob hP hl hx, WeilDeligneTheory.deg_frob hx, zpow_one]
  | one => rw [LocalLiftingRing.B.eps_one, LocalLanglandsCorrespondence.pg.deg1 P hP, zpow_zero]
  | mul x y hx hy a b =>
    have e : deg K P (x * y) = deg K P x + deg K P y := weil.mul (PolarisedDeformation.pt K P hP) _ hx _ hy
    rw [LocalLiftingRing.B.eps_mul, a, b, e]
    exact (zpow_add₀ q0 _ _).symm
  | inv x hx a => rw [eps_inv, a, SolubleTowers.InductionMatching.deg_inv P hP hx, zpow_neg]

lemma gen_mul' {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    (gen R (a * b)).val = (gen R a).val * (gen R b).val := by
  have := h.1 a ha b hb
  simp only [gen, this, map_mul, Units.val_mul]

def rho (ι : Ql l ≃+* ℂ) (R : Rep n (Ol l)) (x : Pt) (h : IsRep (Gal x.k) R) : x.W →* WeilDeligneTheory.Mat n ℂ where
  toFun g := ι.toRingHom.mapMatrix (gen R g).val
  map_one' := by
    have e := gen_mul' h (one_mem _) (one_mem _)
    rw [mul_one] at e
    have e' : gen R 1 * gen R 1 = gen R 1 * 1 := Units.ext (by
      simp only [Units.val_mul, Units.val_one, mul_one]; exact e.symm)
    have : gen R 1 = 1 := mul_left_cancel e'
    simp [this]
  map_mul' a b := by
    have ha : (a : G) ∈ Gal x.k := ((weil.le x).2 a.2).2
    have hb : (b : G) ∈ Gal x.k := ((weil.le x).2 b.2).2
    rw [Subgroup.coe_mul, gen_mul' h ha hb, map_mul]

lemma rho_one {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {x : Pt} (h : IsRep (Gal x.k) R) (hu : Unram x.k x.P R)
    (g : x.W) (hg : (g : G) ∈ LocalInertiaGroup x.k x.P) : rho ι R x h g = 1 := by
  show ι.toRingHom.mapMatrix (gen R g).val = 1
  have : R g = 1 := hu g hg
  simp [gen, this]

lemma charpoly_phi₂ {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {x : Pt} (h : IsRep (Gal x.k) R) :
    (((rho ι R x h).toHomUnits ⟨_, (weil.phi x).1⟩ : GL (Fin n) ℂ)).val.charpoly =
      (gen R (Phi x.k x.P)).val.charpoly.map ι.toRingHom := by
  show (ι.toRingHom.mapMatrix (gen R (Phi x.k x.P)).val).charpoly = _
  rw [RingHom.mapMatrix_apply, Matrix.charpoly_map]

lemma th_W (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) (h : IsRep (Gal K) R) (P : Ideal Zb) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) (hu : Unram K P R) {M : Multiset ℂ}
    (hc : (gen R (Phi K P)).val.charpoly.map ι.toRingHom = GaloisRepresentationBasics.pol M) {g : G} (hg : g ∈ WW K P) :
    th ι e R g = (M.map (· ^ (-deg K P g))).sum * (GaloisComparison.qq K P : ℂ) ^ (e * deg K P g) := by
  let x := PolarisedDeformation.pt K P hP
  have h1 := GaloisRepresentationBasics.rho_eq (x := x) (rho ι R x h) (rho_one h hu) ⟨g, hg⟩
  have h2 := GaloisRepresentationBasics.tr_zpow (charpoly_phi₂ (ι := ι) (x := x) h |>.trans hc) (-deg K P g)
  have h3 : (rho ι R x h ⟨g, hg⟩).trace = ι (gen R g).val.trace := by
    show (ι.toRingHom.mapMatrix (gen R g).val).trace = _
    simp [Matrix.trace, map_sum]
  have h4 : ι (gen R g).val.trace = (M.map (· ^ (-deg K P g))).sum := by
    rw [← h3, h1]
    exact h2
  rw [th, map_mul, h4, eps_W P hP hl hg, ← zpow_mul, map_zpow₀, map_natCast, mul_comm (deg K P g) e]

variable {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)}

lemma isobaricSatake_cuspForm (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) : satI {cf π hn} v = sat (π.loc v) := by
  simp [satI]

lemma hp_pol (π : Cusp K (Fin n)) (P : Ideal Zb) (hP : P.IsMaximal) :
    hp π e P hP = GaloisRepresentationBasics.pol ((sat (π.loc (PolarisedDeformation.pt K P hP).v)).map ((GaloisComparison.qq K P : ℂ) ^ e * ·)) := by
  simp [hp, GaloisRepresentationBasics.pol, Multiset.map_map, Function.comp_def]

lemma q0 (P : Ideal Zb) (hP : P.IsMaximal) : (GaloisComparison.qq K P : ℂ) ≠ 0 := by
  have := (weil.phi (PolarisedDeformation.pt K P hP)).2.2.1
  exact Nat.cast_ne_zero.2 (by have : 1 < GaloisComparison.qq K P := this; omega)

lemma sum_scale (S : Multiset ℂ) (c : ℂ) (hc : c ≠ 0) (e d : ℤ) :
    ((S.map (c ^ e * ·)).map (· ^ (-d))).sum * c ^ (e * d) = (S.map (· ^ (-d))).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_right]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp_apply]
  rw [mul_zpow, ← zpow_mul, mul_comm (c ^ (e * -d)), mul_assoc, ← zpow_add₀ hc]
  simp [mul_neg]

theorem matches_of_attached {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (a : IsAttachedIntegerExponent π ι e R) :
    MatchesAlmostEverywhere₂ {cf π hn} (th ι e R) := by
  obtain ⟨rep, B, hB⟩ := a
  refine ⟨fun x m => by rw [Multiset.mem_singleton.1 m]; exact u, insert l B, fun P hP o g hg => ?_⟩
  have oB : Off B P := fun p m => o p (Finset.mem_insert_of_mem m)
  have hl : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) Fact.out
  obtain ⟨-, unr, fr⟩ := hB P hP oB
  have : P.IsMaximal := hP
  have hφ : IsFrob K P (Classical.epsilon (IsFrob K P)) := Classical.epsilon_spec (exists_frob K P)
  have hc := fr _ hφ
  rw [hp_pol] at hc
  rw [th_W ι e R rep P hP hl unr hc hg, sum_scale _ _ (q0 (K := K) P hP), isobaricSatake_cuspForm]

theorem attached_of_matches {π : Cusp K (Fin n)} (hn : 0 < n) (rep : IsRep (Gal K) R) {B₀ B₁ : Finset ℕ}
    (unr : ∀ P : Ideal Zb, P.IsMaximal → Off B₀ P → Unram K P R)
    (sph : ∀ P : Ideal Zb, P.IsMaximal → Off B₁ P → Sph π P) (m : MatchesAlmostEverywhere₂ {cf π hn} (th ι e R)) : IsAttachedIntegerExponent π ι e R := by
  obtain ⟨-, Bm, hm⟩ := m
  refine ⟨rep, insert l (B₀ ∪ B₁ ∪ Bm), fun P hP o => ?_⟩
  have o0 : Off B₀ P := fun p m => o p (by simp [m])
  have o1 : Off B₁ P := fun p m => o p (by simp [m])
  have o2 : Off Bm P := fun p m => o p (by simp [m])
  have hl : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) Fact.out
  have hu := unr P hP o0
  refine ⟨sph P hP o1, hu, fun φ hφ => ?_⟩
  let x := PolarisedDeformation.pt K P hP
  have spl : (gen R (Phi K P)).val.charpoly.map ι.toRingHom = GaloisRepresentationBasics.pol ((gen R (Phi K P)).val.charpoly.map ι.toRingHom).roots := by
    have mon : ((gen R (Phi K P)).val.charpoly.map ι.toRingHom).Monic :=
      (Matrix.charpoly_monic _).map _
    exact (IsAlgClosed.splits _).eq_prod_roots_of_monic mon
  set M := ((gen R (Phi K P)).val.charpoly.map ι.toRingHom).roots with hM
  have key : M = (sat (π.loc (PolarisedDeformation.pt K P hP).v)).map ((GaloisComparison.qq K P : ℂ) ^ e * ·) := by
    refine psum_inj fun j => ?_
    obtain ⟨g, hg, d⟩ := SolubleTowers.InductionMatching.ex_deg (k := K) P hP (-(j : ℤ))
    have a1 := th_W ι e R rep P hP hl hu spl hg
    have a2 := hm P hP o2 g hg
    have a0 := sum_scale (sat (π.loc (PolarisedDeformation.pt K P hP).v)) _ (q0 (K := K) P hP) e (deg K P g)
    rw [a2, isobaricSatake_cuspForm, ← a0] at a1
    have a3 := mul_right_cancel₀ (zpow_ne_zero _ (q0 (K := K) P hP)) a1
    rw [d, neg_neg] at a3
    simpa only [zpow_natCast] using a3.symm
  rw [hp_pol, ← key, ← spl]
  have hd : deg x.k x.P φ⁻¹ = -1 := by
    have : deg K P φ⁻¹ = -1 := by rw [SolubleTowers.InductionMatching.deg_inv (k := K) P hP (mem_weilGroup_of_isFrob hφ), deg_frob hφ]
    exact this
  have h1 := GaloisRepresentationBasics.rho_eq (x := x) (rho ι R x rep) (rho_one rep hu) ⟨φ⁻¹, inv_mem (mem_weilGroup_of_isFrob hφ)⟩
  rw [hd, neg_neg, zpow_one] at h1
  have h2 : ((ι.toRingHom.mapMatrix (gen R φ⁻¹).val).charpoly) =
      (((rho ι R x rep).toHomUnits ⟨_, (weil.phi x).1⟩ : GL (Fin n) ℂ)).val.charpoly := congrArg _ h1
  rw [charpoly_phi₂, RingHom.mapMatrix_apply, Matrix.charpoly_map] at h2
  exact h2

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

section isob
variable {k : Fld} [NumberField k]
def ipL (B : Isob k) : Isob k →+ ℕ where
  toFun A := ipI A B
  map_zero' := by simp [ipI]
  map_add' A A' := by simp [ipI]
def ipR (A : Isob k) : Isob k →+ ℕ where
  toFun B := ipI A B
  map_zero' := by simp [ipI]
  map_add' B B' := by simp [ipI, Multiset.count_add, Multiset.sum_map_add]
def infinityTypeAddHom (φ : k →+* ℂ) : Isob k →+ Multiset ℂ where
  toFun A := isobaricInfinitesimalCharacter A φ
  map_zero' := by simp [isobaricInfinitesimalCharacter]
  map_add' A A' := by simp [isobaricInfinitesimalCharacter, Multiset.bind_add, Multiset.add_bind]

variable {I : Type} [Fintype I]
lemma isobaricInner_sum_nsmul (A : I → Isob k) (p q : I → ℕ) :
    ipI (∑ i, p i • A i) (∑ j, q j • A j) = ∑ i, ∑ j, p i * q j * ipI (A i) (A j) := by
  have e1 : ipI (∑ i, p i • A i) (∑ j, q j • A j) = ipL (∑ j, q j • A j) (∑ i, p i • A i) := rfl
  rw [e1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul]
  have e2 : ipL (∑ j, q j • A j) (A i) = ipR (A i) (∑ j, q j • A j) := rfl
  rw [e2, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_nsmul, smul_eq_mul]
  show p i * (q j * ipI (A i) (A j)) = _
  ring

lemma inf_comb (A : I → Isob k) (p : I → ℕ) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter (∑ i, p i • A i) φ = ∑ i, p i • isobaricInfinitesimalCharacter (A i) φ := by
  have e1 : isobaricInfinitesimalCharacter (∑ i, p i • A i) φ = infinityTypeAddHom φ (∑ i, p i • A i) := rfl
  rw [e1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul]
  rfl

lemma matches_nsmul {A : Isob k} {θ : G → ℂ} (c : ℕ) (h : MatchesAlmostEverywhere₂ A θ) : MatchesAlmostEverywhere₂ (c • A) (c • θ) := by
  induction c with
  | zero => simpa using SolubleTowers.InductionMatching.matchesAlmostEverywhere_zero
  | succ c ih =>
    rw [succ_nsmul, succ_nsmul]
    exact SolubleTowers.InductionMatching.matchesAlmostEverywhere_add ih h

lemma matches_sum_nsmul {A : I → Isob k} {Ψ : I → G → ℂ} (h : ∀ i, MatchesAlmostEverywhere₂ (A i) (Ψ i)) (p : I → ℕ) :
    MatchesAlmostEverywhere₂ (∑ i, p i • A i) (∑ i, p i • Ψ i) := by
  have : ∀ s : Finset I, MatchesAlmostEverywhere₂ (∑ i ∈ s, p i • A i) (∑ i ∈ s, p i • Ψ i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using SolubleTowers.InductionMatching.matchesAlmostEverywhere_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact SolubleTowers.InductionMatching.matchesAlmostEverywhere_add (matches_nsmul _ (h a)) ih
  exact this _
end isob

section ind
variable {Γ : Type} [Group Γ] {L : Fld} {E : Fld} {q : Gal L →* Γ} {H : Subgroup Γ}

def tt (H : Subgroup Γ) (χ : H →* ℂˣ) (γ y : Γ) : ℂ :=
  if h : y⁻¹ * γ * y ∈ H then (χ ⟨_, h⟩ : ℂ) else 0

lemma tt_mul (χ : H →* ℂˣ) (γ y : Γ) {h : Γ} (hh : h ∈ H) : tt H χ γ (y * h) = tt H χ γ y := by
  have e : (y * h)⁻¹ * γ * (y * h) = h⁻¹ * (y⁻¹ * γ * y) * h := by group
  by_cases m : y⁻¹ * γ * y ∈ H
  · have m' : (y * h)⁻¹ * γ * (y * h) ∈ H := e ▸ H.mul_mem (H.mul_mem (H.inv_mem hh) m) hh
    rw [tt, tt, dif_pos m, dif_pos m']
    have : (⟨_, m'⟩ : H) = (⟨h, hh⟩ : H)⁻¹ * ⟨_, m⟩ * ⟨h, hh⟩ := Subtype.ext e
    rw [this, map_mul, map_mul, map_inv]
    congr 1
    rw [mul_comm (χ ⟨h, hh⟩)⁻¹, inv_mul_cancel_right]
  · have m' : (y * h)⁻¹ * γ * (y * h) ∉ H := fun a => m (by
      have : y⁻¹ * γ * y = h * ((y * h)⁻¹ * γ * (y * h)) * h⁻¹ := by group
      rw [this]; exact H.mul_mem (H.mul_mem hh a) (H.inv_mem hh))
    rw [tt, tt, dif_neg m, dif_neg m']

lemma ind_tt (χ : H →* ℂˣ) (γ : Γ) : SymmetricPowerDeduction.indChar H χ γ = ∑ᶠ x : Γ ⧸ H, tt H χ γ x.out := rfl

variable [Finite Γ]

lemma F_inj (hE : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) :
    Function.Injective fun x : Gal L ⧸ (Gal E).subgroupOf (Gal L) => (QuotientGroup.mk (q x.out) : Γ ⧸ H) := by
  intro x y e
  have e' := QuotientGroup.eq.1 e
  rw [← map_inv, ← map_mul, ← hE] at e'
  have : (x.out⁻¹ * y.out) ∈ (Gal E).subgroupOf (Gal L) := e'
  rw [← x.out_eq', ← y.out_eq']
  exact QuotientGroup.eq.2 this

lemma fin_q (hE : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) : Finite (Gal L ⧸ (Gal E).subgroupOf (Gal L)) :=
  Finite.of_injective _ (F_inj hE)

lemma sum_tt (hs : Function.Surjective q) (hE : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) (χ : H →* ℂˣ) (γ : Γ) :
    ∑ᶠ x : Gal L ⧸ (Gal E).subgroupOf (Gal L), tt H χ γ (q x.out) = SymmetricPowerDeduction.indChar H χ γ := by
  let F : Gal L ⧸ (Gal E).subgroupOf (Gal L) → Γ ⧸ H := fun x => QuotientGroup.mk (q x.out)
  have hF : Function.Bijective F := by
    constructor
    · exact F_inj hE
    · intro y
      obtain ⟨z, hz⟩ := hs y.out
      refine ⟨QuotientGroup.mk z, ?_⟩
      have a : ((QuotientGroup.mk z : Gal L ⧸ (Gal E).subgroupOf (Gal L)).out)⁻¹ * z ∈ (Gal E).subgroupOf (Gal L) :=
        QuotientGroup.eq.1 (Quotient.out_eq' _)
      have b := (hE _).1 (Subgroup.mem_subgroupOf.1 a)
      rw [map_mul, map_inv] at b
      rw [← y.out_eq', ← hz]
      exact QuotientGroup.eq.2 b
  rw [ind_tt, ← finsum_comp F hF]
  refine finsum_congr fun x => ?_
  have : ((F x).out)⁻¹ * q x.out ∈ H := QuotientGroup.eq.1 (Quotient.out_eq' _)
  have e : (F x).out * (((F x).out)⁻¹ * q x.out) = q x.out := by group
  have t := tt_mul χ γ (F x).out this
  rwa [e] at t
end ind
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

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}
  {D : Set (Ideal Zb)}

lemma gen_one' {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) : (gen R 1).val = 1 := by
  have e := gen_mul' h (one_mem _) (one_mem _)
  rw [mul_one] at e
  have e' : gen R 1 * gen R 1 = gen R 1 * 1 := Units.ext (by
    simp only [Units.val_mul, Units.val_one, mul_one]; exact e.symm)
  have : gen R 1 = 1 := mul_left_cancel e'
  simp [this]

lemma th_conj {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) (e : ℤ) {u g : G} (hu : u ∈ H) (hg : g ∈ H) :
    th ι e R (u⁻¹ * g * u) = th ι e R g := by
  have h1 : (gen R (u⁻¹ * g * u)).val = (gen R u⁻¹).val * (gen R g).val * (gen R u).val := by
    rw [gen_mul' h (H.mul_mem (H.inv_mem hu) hg) hu, gen_mul' h (H.inv_mem hu) hg]
  have h2 : (gen R u).val * (gen R u⁻¹).val = 1 := by
    rw [← gen_mul' h hu (H.inv_mem hu), mul_inv_cancel, gen_one' h]
  have h3 : (gen R (u⁻¹ * g * u)).val.trace = (gen R g).val.trace := by
    rw [h1, Matrix.trace_mul_comm, ← mul_assoc, h2, one_mul]
  have h4 : eps l (u⁻¹ * g * u) = eps l g := by
    rw [LocalLiftingRing.B.eps_mul, LocalLiftingRing.B.eps_mul, eps_inv, mul_comm (eps l u)⁻¹, mul_assoc, inv_mul_cancel₀ (eps_ne u), mul_one]
  rw [th, th, h3, h4]

namespace Br
variable (b : Br l n L Lp ι r D)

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

lemma finiteLevel_brauerChar [NumberField (Lp ⊔ L : Fld)] (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := b.Gal_le i g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma matches_brauerTerm [NumberField (Lp ⊔ L : Fld)] (hA : MtA) (hI : MtI) (rep : IsRep (Gal L) r) (i : b.I) : MatchesAlmostEverywhere₂ (b.A i) (b.Ψ i) := by
  have u : (b.f i).Unitary := (b.au i).w0.1.1
  have m1 := matches_of_attached b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (b.finiteLevel_brauerChar i) (b.art i)).2.2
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

lemma sum_brauerCoeff_mul_inner_eq_one : ∑ i, ∑ j, (b.m i : ℂ) * b.m j * b.ip i j = 1 := by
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

lemma isobaricInner_brauer_relation (hp : ∀ i j, (ipI (b.A i) (b.A j) : ℂ) = b.ip i j) :
    ipI b.X b.X + ipI b.Y b.Y + 0 = ipI b.X b.Y + ipI b.Y b.X + 1 := by
  have e : ∀ p q : b.I → ℕ, ((ipI (∑ i, p i • b.A i) (∑ j, q j • b.A j) : ℕ) : ℂ) =
      ∑ i, ∑ j, (p i : ℂ) * q j * b.ip i j := fun p q => by
    rw [isobaricInner_sum_nsmul]
    push_cast
    simp only [hp]
  have c : ((ipI b.X b.X + ipI b.Y b.Y + 0 : ℕ) : ℂ) = ((ipI b.X b.Y + ipI b.Y b.X + 1 : ℕ) : ℂ) := by
    push_cast
    simp only [X, Y, e]
    have x := b.sum_brauerCoeff_mul_inner_eq_one
    simp only [← b.m_sub] at x
    have y : ∑ i, ∑ j, (((b.m i).toNat : ℂ) - ((-b.m i).toNat : ℂ)) * (((b.m j).toNat : ℂ) - ((-b.m j).toNat : ℂ)) * b.ip i j =
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j + ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j -
        ∑ i, ∑ j, ((b.m i).toNat : ℂ) * ((-b.m j).toNat : ℂ) * b.ip i j - ∑ i, ∑ j, ((-b.m i).toNat : ℂ) * ((b.m j).toNat : ℂ) * b.ip i j := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [y] at x
    linear_combination x
  exact_mod_cast c

end Br
end DworkFamily.BrauerGaloisStep
end
end
