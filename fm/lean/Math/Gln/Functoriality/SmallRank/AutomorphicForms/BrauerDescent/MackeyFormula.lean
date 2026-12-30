import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.GaloisBrauerInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.BrauerDescent.GaloisStepData
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.GaloisStepData
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
section

open scoped Classical

noncomputable section
namespace DworkFamily.BrauerCharacterPairing

section
variable {Γ : Type} [Group Γ] {H K : Subgroup Γ}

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

def MackeySubgroup (H K : Subgroup Γ) (x : Γ) : Subgroup Γ := H ⊓ K.map (MulAut.conj x).toMonoidHom

lemma mem_mackeySubgroup {x t : Γ} : t ∈ MackeySubgroup H K x ↔ t ∈ H ∧ x⁻¹ * t * x ∈ K := by
  rw [MackeySubgroup, Subgroup.mem_inf]
  refine and_congr_right fun _ => ⟨?_, fun m => ⟨_, m, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
  rintro ⟨u, hu, rfl⟩
  simpa [MulAut.conj_apply, mul_assoc] using hu

def ch1 (χ : H →* ℂˣ) (x : Γ) : MackeySubgroup H K x →* ℂˣ :=
  χ.comp (Subgroup.inclusion inf_le_left)

def ch2 (χ' : K →* ℂˣ) (x : Γ) : MackeySubgroup H K x →* ℂˣ where
  toFun t := χ' ⟨x⁻¹ * t * x, (mem_mackeySubgroup.1 t.2).2⟩
  map_one' := by
    have : (⟨x⁻¹ * ((1 : MackeySubgroup H K x) : Γ) * x, (mem_mackeySubgroup.1 (1 : MackeySubgroup H K x).2).2⟩ : K) = 1 := Subtype.ext (by simp)
    rw [this, map_one]
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    group

def psi (χ : H →* ℂˣ) (χ' : K →* ℂˣ) (x : Γ) : MackeySubgroup H K x →* ℂˣ := ch1 χ x * (ch2 χ' x)⁻¹

lemma tt_psi (χ : H →* ℂˣ) (χ' : K →* ℂˣ) (x γ y : Γ) :
    tt (MackeySubgroup H K x) (psi χ χ' x) γ y = tt H χ γ y * tt K χ' γ⁻¹ (y * x) := by
  have e : (y * x)⁻¹ * γ⁻¹ * (y * x) = (x⁻¹ * (y⁻¹ * γ * y) * x)⁻¹ := by group
  by_cases m1 : y⁻¹ * γ * y ∈ H
  · by_cases m2 : x⁻¹ * (y⁻¹ * γ * y) * x ∈ K
    · have m : y⁻¹ * γ * y ∈ MackeySubgroup H K x := mem_mackeySubgroup.2 ⟨m1, m2⟩
      have m' : (y * x)⁻¹ * γ⁻¹ * (y * x) ∈ K := e ▸ K.inv_mem m2
      rw [tt, tt, tt, dif_pos m, dif_pos m1, dif_pos m']
      have e2 : (⟨_, m'⟩ : K) = (⟨_, m2⟩ : K)⁻¹ := Subtype.ext e
      rw [e2, map_inv]
      rfl
    · have m : y⁻¹ * γ * y ∉ MackeySubgroup H K x := fun a => m2 (mem_mackeySubgroup.1 a).2
      have m' : (y * x)⁻¹ * γ⁻¹ * (y * x) ∉ K := fun a => m2 (by
        have := K.inv_mem a
        rwa [e, inv_inv] at this)
      rw [tt, tt, tt, dif_neg m, dif_neg m', mul_zero]
  · have m : y⁻¹ * γ * y ∉ MackeySubgroup H K x := fun a => m1 (mem_mackeySubgroup.1 a).1
    rw [tt, tt, dif_neg m, dif_neg m1, zero_mul]

variable [Fintype Γ]

lemma card_ind (χ : H →* ℂˣ) (γ : Γ) :
    (Fintype.card H : ℂ) * SymmetricPowerDeduction.indChar H χ γ = ∑ y : Γ, tt H χ γ y := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := H)
  have : Fintype (Γ ⧸ H) := Fintype.ofFinite _
  have h1 : ∑ y : Γ, tt H χ γ y = ∑ p : (Γ ⧸ H) × H, tt H χ γ p.1.out := by
    refine Fintype.sum_equiv e _ _ fun y => ?_
    have e1 : (e y).1 = (QuotientGroup.mk y : Γ ⧸ H) := rfl
    rw [e1]
    have a : ((QuotientGroup.mk y : Γ ⧸ H).out)⁻¹ * y ∈ H := QuotientGroup.eq.1 (Quotient.out_eq' _)
    have b := tt_mul χ γ (QuotientGroup.mk y : Γ ⧸ H).out a
    rwa [mul_inv_cancel_left] at b
  rw [h1, Fintype.sum_prod_type, ind_tt, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Finset.sum_const, Finset.card_univ]

lemma mackey_fun (χ : H →* ℂˣ) (χ' : K →* ℂˣ) (γ : Γ) :
    (Fintype.card H : ℂ) * Fintype.card K * (SymmetricPowerDeduction.indChar H χ γ * SymmetricPowerDeduction.indChar K χ' γ⁻¹) =
      ∑ x : Γ, (Fintype.card (MackeySubgroup H K x) : ℂ) * SymmetricPowerDeduction.indChar (MackeySubgroup H K x) (psi χ χ' x) γ := by
  have h1 : ∀ x, (Fintype.card (MackeySubgroup H K x) : ℂ) * SymmetricPowerDeduction.indChar (MackeySubgroup H K x) (psi χ χ' x) γ =
      ∑ y : Γ, tt H χ γ y * tt K χ' γ⁻¹ (y * x) := fun x => by
    rw [card_ind]
    exact Finset.sum_congr rfl fun y _ => tt_psi χ χ' x γ y
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y, ∑ x : Γ, tt H χ γ y * tt K χ' γ⁻¹ (y * x) = tt H χ γ y * ∑ z : Γ, tt K χ' γ⁻¹ z := fun y => by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => rfl
  simp only [h2]
  rw [← Finset.sum_mul, ← card_ind, ← card_ind]
  ring

lemma sum_sub {M : Subgroup Γ} (ψ : M →* ℂˣ) (y : Γ) : ∑ γ : Γ, tt M ψ γ y = ∑ t : M, (ψ t : ℂ) := by
  have h1 : ∑ γ : Γ, tt M ψ γ y = ∑ t : Γ, tt M ψ t 1 := by
    refine Fintype.sum_equiv (MulAut.conj y⁻¹).toEquiv _ _ fun γ => ?_
    have e : (MulAut.conj y⁻¹).toEquiv γ = y⁻¹ * γ * y := by simp [MulAut.conj_apply]
    rw [e]
    simp only [tt, inv_one, one_mul, mul_one]
  rw [h1]
  have h2 : ∑ t : Γ, tt M ψ t 1 = ∑ t ∈ Finset.univ.filter (· ∈ M), tt M ψ t 1 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht => ?_).symm
    have : t ∉ M := fun m => ht (by simp [m])
    have m' : (1 : Γ)⁻¹ * t * 1 ∉ M := by simp [this]
    rw [tt, dif_neg m']
  rw [h2, Finset.sum_subtype (p := (· ∈ M)) _ (fun t => by simp)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have m' : (1 : Γ)⁻¹ * (t : Γ) * 1 ∈ M := by simpa using t.2
  rw [tt, dif_pos m']
  congr 2
  exact Subtype.ext (by simp)

lemma orth {M : Subgroup Γ} (ψ : M →* ℂˣ) : ∑ t : M, (ψ t : ℂ) = if ψ = 1 then (Fintype.card M : ℂ) else 0 := by
  have := sum_hom_units ((Units.coeHom ℂ).comp ψ)
  have e : ((Units.coeHom ℂ).comp ψ = 1) ↔ ψ = 1 := by
    constructor
    · intro h
      ext t
      exact DFunLike.congr_fun h t
    · rintro rfl
      ext t
      simp
  simp only [MonoidHom.comp_apply, Units.coeHom_apply] at this
  rw [this]
  simp only [e]
  split_ifs <;> simp

lemma mackey_inner_indChar_eq_sum_card (χ : H →* ℂˣ) (χ' : K →* ℂˣ) :
    (Fintype.card H : ℂ) * Fintype.card K * ((Fintype.card Γ : ℂ)⁻¹ * ∑ γ : Γ, SymmetricPowerDeduction.indChar H χ γ * SymmetricPowerDeduction.indChar K χ' γ⁻¹) =
      ∑ x : Γ, if psi χ χ' x = 1 then (Fintype.card (MackeySubgroup H K x) : ℂ) else 0 := by
  have c0 : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 : (Fintype.card H : ℂ) * Fintype.card K * ∑ γ : Γ, SymmetricPowerDeduction.indChar H χ γ * SymmetricPowerDeduction.indChar K χ' γ⁻¹ =
      ∑ x : Γ, ∑ y : Γ, ∑ γ : Γ, tt (MackeySubgroup H K x) (psi χ χ' x) γ y := by
    rw [Finset.mul_sum]
    simp only [mackey_fun, card_ind]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  rw [mul_left_comm, h1]
  simp only [sum_sub, orth, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_cancel_left₀ c0]
end
end DworkFamily.BrauerCharacterPairing
end
end
section

open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.BrauerCharacterPairing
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

lemma isobaricSatake_cuspForm_eq (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) : satI {cf π hn} v = sat (π.loc v) := by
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

theorem attached_implies_matches {π : Cusp K (Fin n)} (hn : 0 < n) (u : π.Unitary) (a : IsAttachedIntegerExponent π ι e R) :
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
  rw [th_W ι e R rep P hP hl unr hc hg, sum_scale _ _ (q0 (K := K) P hP), isobaricSatake_cuspForm_eq]

theorem matches_implies_attached {π : Cusp K (Fin n)} (hn : 0 < n) (rep : IsRep (Gal K) R) {B₀ B₁ : Finset ℕ}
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
    rw [a2, isobaricSatake_cuspForm_eq, ← a0] at a1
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

end DworkFamily.BrauerCharacterPairing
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
namespace DworkFamily.BrauerCharacterPairing
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching

variable {k K : Fld} [NumberField k] [NumberField K]

def HasWeilPowerSums (K : Fld) [NumberField K] (S : AutomorphicTensorProduct.Pl K → Multiset ℂ) (θ : G → ℂ) : Prop :=
  ∃ B : Finset ℕ, ∀ P hP, Off B P → 0 ∉ S (PolarisedDeformation.pt K P hP).v ∧
    ∀ g ∈ WW K P, θ g = ((S (PolarisedDeformation.pt K P hP).v).map (· ^ (-deg K P g))).sum

theorem ind_gen (h : k ≤ K) {S : AutomorphicTensorProduct.Pl K → Multiset ℂ} {θ : G → ℂ}
    (hφ : ∀ u ∈ Gal K, ∀ g, restrictConjCharacter (Gal K) 1 θ (u⁻¹ * g * u) = restrictConjCharacter (Gal K) 1 θ g) (m : HasWeilPowerSums K S θ) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧
      eulerPolynomial₂ t = ∏ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, Polynomial.expand ℂ (AutomorphicTensorProduct.fd h w) (eulerPolynomial₂ (S w)) ∧
      ∀ g ∈ WW k P, induceCharacter (Gal k) (Gal K) (restrictConjCharacter (Gal K) 1 θ) g = (t.map (· ^ (-deg k P g))).sum := by
  obtain ⟨Bm, hBm⟩ := m
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite K
  refine ⟨Bm ∪ n.primeFactors, fun P hP o => ?_⟩
  have o1 : Off Bm P := fun p m => o p (Finset.mem_union_left _ m)
  have o3 : Off n.primeFactors P := fun p m => o p (Finset.mem_union_right _ m)
  choose s hs using exists_s h P hP
  have data : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = Polynomial.expand ℂ (AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (S w)) ∧ ∀ g ∈ WW k P,
        induceCharacter (WW k (s w • P)) (WW K (s w • P)) (restrictConjCharacter (Gal K) 1 θ) (s w * g * (s w)⁻¹) = (t.map (· ^ (-deg k P g))).sum := fun w hw => by
    obtain ⟨hsk, hsu⟩ := hs w hw
    have hQ := WeilDeligneTheory.max_smul (s w) hP
    have hyv : (PolarisedDeformation.pt K (s w • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext hsu
    have oQ1 : Off Bm (s w • P) := AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o1
    obtain ⟨z0, hBm'⟩ := hBm _ hQ oQ1
    rw [hyv] at z0 hBm'
    obtain ⟨f, f0, hq', hind⟩ := ind_term (x := PolarisedDeformation.pt k (s w • P) hQ) (y := PolarisedDeformation.pt K (s w • P) hQ) ⟨h, rfl⟩
      (fun a ha => hn _ (LocalLanglandsCorrespondence.ml.off_ne n0 hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o3)) (Subgroup.mem_inf.1 ha).1)
      (restrictConjCharacter (Gal K) 1 θ) (fun d => ((S w).map (· ^ (-d))).sum)
      (fun a ha g => hφ a (W_le (k := K) _ hQ ha) g)
      (fun a ha => by
        have ak : a ∈ Gal K := W_le (k := K) _ hQ ha
        rw [restrictConjCharacter_of_mem ak]
        simp only [inv_one, one_mul, mul_one]
        exact hBm' a ha)
      (fun a ha => restrictConjCharacter_of_not_mem ha)
    have hfd : AutomorphicTensorProduct.fd h w = f := by
      have p1 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k (s w • P) hQ)
      have p2 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K (s w • P) hQ)
      rw [← hyv, AutomorphicTensorProduct.fd, PolarisedDeformation.ka.under_place_point h _ hQ]
      have := Nat.log_pow p1.2.2.1 f
      rw [← hq', p1.2.2.2, p2.2.2.2] at this
      exact this
    obtain ⟨t, t0, te, tsum⟩ := roots_S (S w) (fun a m e => z0 (e ▸ m)) f f0
    refine ⟨t, t0, by rw [hfd, te], fun g hg => ?_⟩
    have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) hsk
    have hg' : s w * g * (s w)⁻¹ ∈ (PolarisedDeformation.pt k (s w • P) hQ).W := hc.1.2 (by
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; exact hg)
    have hdg : deg k (s w • P) (s w * g * (s w)⁻¹) = deg k P g := by
      refine hc.2.trans ?_
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; rfl
    have hdg' : deg (PolarisedDeformation.pt k (s w • P) hQ).k (PolarisedDeformation.pt k (s w • P) hQ).P (s w * g * (s w)⁻¹) = deg k P g := hdg
    refine (hind _ hg').trans ?_
    rw [hdg', tsum]
  choose! t ht using data
  refine ⟨∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, t w, fun h0 => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨w, hw, e⟩ := Multiset.mem_sum.1 h0
    exact (ht w hw).1 e
  · rw [LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum]
    exact Finset.prod_congr rfl fun w hw => (ht w hw).2.1
  · have gk := W_le P hP hg
    rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ gk, LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
    refine (decomp_f h P hP s hs _ hφ hg).trans (Finset.sum_congr rfl fun w hw => (ht w hw).2.2 g hg)

theorem ms_tens_mul_of_mt (I : In) {A B : Isob K} {θ θ' : G → ℂ} (a : MatchesAlmostEverywhere₂ A θ) (b : MatchesAlmostEverywhere₂ B θ') :
    HasWeilPowerSums K (fun w => tens (satI A w) (satI B w)) (θ * θ') := by
  obtain ⟨-, Ba, ha⟩ := a
  obtain ⟨-, Bb, hb⟩ := b
  obtain ⟨Ca, hCa⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I A)
  obtain ⟨Cb, hCb⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I B)
  refine ⟨Ba ∪ Bb ∪ (Ca ∪ Cb), fun P hP o => ⟨fun m => ?_, fun g hg => ?_⟩⟩
  · exact BaseChangeAndInduction.SupportCharacterSeparation.tens_ne (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I (hCa P hP fun p m => o p (by simp [m])))
      (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I (hCb P hP fun p m => o p (by simp [m]))) 0 m rfl
  · rw [Pi.mul_apply, ha P hP (fun p m => o p (by simp [m])) g hg, hb P hP (fun p m => o p (by simp [m])) g hg,
      LocalLanglandsCorrespondence.t3s.sum_zpow_tensor]

lemma multisetMatch_congr {S : AutomorphicTensorProduct.Pl K → Multiset ℂ} {θ θ' : G → ℂ} (m : HasWeilPowerSums K S θ) (e : ∀ g ∈ Gal K, θ' g = θ g) : HasWeilPowerSums K S θ' := by
  obtain ⟨B, hB⟩ := m
  exact ⟨B, fun P hP o => ⟨(hB P hP o).1, fun g hg => (e g (W_le P hP hg)).trans ((hB P hP o).2 g hg)⟩⟩

theorem pair_eulerFactor_induced_match (I : In) (p : BaseChangeAndInduction.UnitaryCuspFormPair k) {θa θb τ : G → ℂ} (ma : MatchesAlmostEverywhere₂ {p.a} θa) (mb : MatchesAlmostEverywhere₂ {p.b} θb)
    (hτ : ∀ g ∈ Gal p.K, τ g = θa g * θb g)
    (hφ : ∀ u ∈ Gal p.K, ∀ g, restrictConjCharacter (Gal p.K) 1 τ (u⁻¹ * g * u) = restrictConjCharacter (Gal p.K) 1 τ g) :
    ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧ eulerPolynomial₂ t = p.eul (PolarisedDeformation.pt k P hP).v ∧
      ∀ g ∈ WW k P, induceCharacter (Gal k) (Gal p.K) (restrictConjCharacter (Gal p.K) 1 τ) g = (t.map (· ^ (-deg k P g))).sum := by
  have m := multisetMatch_congr (ms_tens_mul_of_mt I ma mb) hτ
  obtain ⟨B, hB⟩ := ind_gen p.le hφ m
  refine ⟨B, fun P hP o => ?_⟩
  obtain ⟨t, t0, te, tg⟩ := hB P hP o
  refine ⟨t, t0, ?_, tg⟩
  rw [te, BaseChangeAndInduction.UnitaryCuspFormPair.eul]
  simp [satI]

lemma placeUnder_refl (h : k ≤ k) (w : AutomorphicTensorProduct.Pl k) : und h w = w := by
  have e := PolarisedDeformation.ka.under_place_point h (ptV k w).P (ptV k w).max
  rw [PolarisedDeformation.ka.place_point_of_place] at e
  exact e

lemma fd_refl (h : k ≤ k) (w : AutomorphicTensorProduct.Pl k) : AutomorphicTensorProduct.fd h w = 1 := by
  rw [AutomorphicTensorProduct.fd, placeUnder_refl]
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  have hb : 1 < Ideal.absNorm w.asIdeal := by omega
  simpa using Nat.log_pow hb 1

lemma placesOver_refl (h : k ≤ k) (v : AutomorphicTensorProduct.Pl k) : BaseChangeAndInduction.ov h v = {v} := by
  ext w
  rw [BaseChangeAndInduction.mem_placesOver₆, placeUnder_refl, Finset.mem_singleton]

lemma eulerPoly_add₂ (s t : Multiset ℂ) : eulerPolynomial₂ (s + t) = eulerPolynomial₂ s * eulerPolynomial₂ t := by simp [eulerPolynomial₂, Multiset.map_add]

lemma tens_add_left (s s' t : Multiset ℂ) : tens (s + s') t = tens s t + tens s' t := by simp [tens, Multiset.add_bind]

lemma tens_add_right (s t t' : Multiset ℂ) : tens s (t + t') = tens s t + tens s t' := by
  simp [tens, Multiset.map_add, Multiset.bind_add]

lemma eul_bind_r {β : Type} (s : Multiset ℂ) (B : Multiset β) (g : β → Multiset ℂ) :
    eulerPolynomial₂ (tens s (B.bind g)) = (B.map fun y => eulerPolynomial₂ (tens s (g y))).prod := by
  induction B using Multiset.induction_on with
  | empty => simp [tens, eulerPolynomial₂]
  | cons b B ih => rw [Multiset.cons_bind, tens_add_right, eulerPoly_add₂, ih, Multiset.map_cons, Multiset.prod_cons]

lemma eul_bind {α β : Type} (A : Multiset α) (B : Multiset β) (f : α → Multiset ℂ) (g : β → Multiset ℂ) :
    eulerPolynomial₂ (tens (A.bind f) (B.bind g)) = (A.map fun x => (B.map fun y => eulerPolynomial₂ (tens (f x) (g y))).prod).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [tens, eulerPolynomial₂]
  | cons a A ih => rw [Multiset.cons_bind, tens_add_left, eulerPoly_add₂, ih, Multiset.map_cons, Multiset.prod_cons, eul_bind_r]

lemma prod_toType {α : Type} (A : Multiset α) (F : α → Polynomial ℂ) : ∏ u : A.ToType, F u.1 = (A.map F).prod := by
  have := congrArg (fun m => (m.map F).prod) (Multiset.map_univ_coe A)
  simp only [Multiset.map_map, Function.comp_def] at this
  exact this

def pr0 (x y : CF k) (ux : x.f.Unitary) (uy : y.f.Unitary) : BaseChangeAndInduction.UnitaryCuspFormPair k := ⟨k, le_rfl, x, y, ux, uy⟩

lemma eulerFactor_pair_eq_eulerPoly_tens (x y : CF k) (ux : x.f.Unitary) (uy : y.f.Unitary) (v : AutomorphicTensorProduct.Pl k) :
    (pr0 x y ux uy).eul v = eulerPolynomial₂ (tens (sat (x.f.loc v)) (sat (y.f.loc v))) := by
  show ∏ w ∈ BaseChangeAndInduction.ov (le_refl k) v, _ = _
  rw [placesOver_refl, Finset.prod_singleton, fd_refl, Polynomial.expand_one]
  rfl

lemma eul_all (A B : Isob k) (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (v : AutomorphicTensorProduct.Pl k) :
    ∏ u : A.ToType × B.ToType, (pr0 u.1.1 u.2.1 (uA _ (Multiset.coe_mem)) (uB _ (Multiset.coe_mem))).eul v =
      eulerPolynomial₂ (tens (satI A v) (satI B v)) := by
  simp only [eulerFactor_pair_eq_eulerPoly_tens]
  rw [satI, satI, eul_bind, Fintype.prod_prod_type, ← prod_toType]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← prod_toType]
end DworkFamily.BrauerCharacterPairing
end
end
section

open NumberField Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace DworkFamily.BrauerCharacterPairing
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching

variable {l n : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

lemma gen_tw_val (ρ : Rep n (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.tw ρ θ) g).val = (((θ g : Ol l) : Ql l)) • (gen ρ g).val := by
  ext i j
  simp only [gen, TensorProductLifting.tw, Matrix.GeneralLinearGroup.map_apply, Units.val_mul, Matrix.mul_apply, TensorProductLifting.diagonalCharacters_val₂,
    Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma tw_val' (ρ : Rep n (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (TensorProductLifting.tw ρ θ g).val = ((θ g : Ol l)) • (ρ g).val := by
  ext i j
  simp only [TensorProductLifting.tw, Units.val_mul, Matrix.mul_apply, TensorProductLifting.diagonalCharacters_val₂, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma unit_of (ι : Ql l ≃+* ℂ) (z : ℂˣ) {N : ℕ} (N0 : N ≠ 0) (hz : z ^ N = 1) :
    ∃ u : (Ol l)ˣ, ((u : Ol l) : Ql l) = ι.symm z := by
  set x : Ql l := ι.symm z with hx
  have xN : x ^ N = 1 := by
    have : ((z : ℂ)) ^ N = 1 := by rw [← Units.val_pow_eq_pow_val, hz, Units.val_one]
    rw [hx, ← map_pow, this, map_one]
  have x0 : x ≠ 0 := fun e => by
    rw [e, zero_pow N0] at xN
    exact zero_ne_one xN
  have v1 : (Valued.v : Valuation (Ql l) NNReal) x = 1 := by
    have : ((Valued.v : Valuation (Ql l) NNReal) x) ^ N = 1 := by rw [← map_pow, xN, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le N0).1 this
  have m1 : x ∈ Ol l := (Valuation.mem_valuationSubring_iff _ _).2 v1.le
  have m2 : x⁻¹ ∈ Ol l := (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, v1, inv_one])
  exact ⟨⟨⟨x, m1⟩, ⟨x⁻¹, m2⟩, Subtype.ext (mul_inv_cancel₀ x0), Subtype.ext (inv_mul_cancel₀ x0)⟩, rfl⟩

lemma schur {H : Subgroup G} (pos : 0 < n) {ρ : Rep n (Ql l)} (irr : Irr H ρ) (X : Matrix (Fin n) (Fin n) (Ql l))
    (c : ∀ h ∈ H, X * (ρ h).val = (ρ h).val * X) : ∃ μ : Ql l, X = μ • 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, pos⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  let V := Module.End.eigenspace (Matrix.toLin' X) μ
  have hV : ∀ v, v ∈ V ↔ X.mulVec v = μ • v := fun v => by
    rw [Module.End.mem_eigenspace_iff]; rfl
  have inv : ∀ h ∈ H, ∀ v ∈ V, (ρ h).val.mulVec v ∈ V := fun h hh v hv => by
    rw [hV] at hv ⊢
    rw [Matrix.mulVec_mulVec, c h hh, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
  rcases irr V inv with e | e
  · exact (hμ (by simpa [V] using e)).elim
  · refine ⟨μ, ?_⟩
    ext i j
    have hj : Pi.single j 1 ∈ V := e ▸ Submodule.mem_top
    have := congrFun ((hV _).1 hj) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem twist_one {E Lq : Fld} [NumberField E] [NumberField Lq] (at' : K.At) (pos : 0 < n) {f : Cusp E (Fin n)}
    (u : f.Unitary) {e : ℤ} (a : IsAttachedIntegerExponent f ι e r) (irr : Irr (Gal Lq) (gen r)) (hle : Gal Lq ≤ Gal E) (ψ : Gal E →* ℂˣ)
    (tr : ∀ g : Gal E, (g : G) ∈ Gal Lq → ψ g = 1)
    (m : MatchesAlmostEverywhere₂ {cf f pos} (th ι e r * subgroupExtendByZero₃ fun g : Gal E => ((ψ g : ℂˣ) : ℂ))) : ψ = 1 := by
  have fin : Finite (Gal E ⧸ (Gal Lq).subgroupOf (Gal E)) := by
    have : Finite (G ⧸ Gal Lq) :=
      Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen Lq)
    have : (Gal Lq).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  have fi : ((Gal Lq).subgroupOf (Gal E)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hk : (Gal Lq).subgroupOf (Gal E) ≤ ψ.ker := fun g hg => tr g hg
  have fk : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hk
  have N0 : ψ.ker.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hN : ∀ g, (ψ g) ^ ψ.ker.index = 1 := fun g => by
    rw [← map_pow]
    exact Subgroup.pow_index_mem ψ.ker g
  obtain ⟨θ, hθ⟩ : ∃ θ : G → (Ol l)ˣ, ∀ g : Gal E, ((θ g : Ol l) : Ql l) = ι.symm (ψ g) := by
    choose w hw using fun g : Gal E => unit_of ι (ψ g) N0 (hN g)
    exact ⟨fun g => if h : g ∈ Gal E then w ⟨g, h⟩ else 1, fun g => by
      dsimp only
      rw [dif_pos g.2]; exact hw g⟩
  have θ1 : ∀ g : Gal E, (g : G) ∈ Gal Lq → θ g = 1 := fun g hg => by
    apply Units.ext
    apply Subtype.ext
    rw [hθ, tr g hg]
    simp
  have θm : ∀ a ∈ Gal E, ∀ b ∈ Gal E, θ (a * b) = θ a * θ b := fun a ha b hb => by
    apply Units.ext
    apply Subtype.ext
    have := hθ (⟨a, ha⟩ * ⟨b, hb⟩)
    rw [map_mul, Units.val_mul, map_mul] at this
    have ea := hθ ⟨a, ha⟩
    have eb := hθ ⟨b, hb⟩
    simp only [Units.val_mul, MulMemClass.coe_mul] at this ⊢
    rw [this, ea, eb]
  obtain ⟨rep, B, hB⟩ := id a
  let R' : Rep n (Ol l) := TensorProductLifting.tw r θ
  have cc : ContinuousOn (fun g : G => (((θ g : Ol l) : Ql l))) (Gal E : Set G) := fun g hg => by
    have hO : IsOpen ((Gal Lq : Subgroup G) : Set G) := IntermediateField.fixingSubgroup_isOpen Lq
    have hU : IsOpen ((fun y => g⁻¹ * y) ⁻¹' ((Gal Lq : Subgroup G) : Set G)) :=
      hO.preimage (continuous_const.mul continuous_id)
    have hg' : g ∈ (fun y => g⁻¹ * y) ⁻¹' ((Gal Lq : Subgroup G) : Set G) := by
      show g⁻¹ * g ∈ Gal Lq
      rw [inv_mul_cancel]; exact one_mem _
    have ev : ∀ᶠ y in 𝓝[(Gal E : Set G)] g, (((θ y : Ol l) : Ql l)) = (((θ g : Ol l) : Ql l)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hg'), self_mem_nhdsWithin] with y hy hyE
      have e1 : y = g * (g⁻¹ * y) := by group
      have m1 : g⁻¹ * y ∈ Gal E := mul_mem (inv_mem hg) hyE
      have e2 := θm g hg _ m1
      rw [← e1, θ1 ⟨_, m1⟩ hy, mul_one] at e2
      rw [e2]
    exact (continuousWithinAt_const (b := (((θ g : Ol l) : Ql l)))).congr_of_eventuallyEq ev (by rfl)
  have rep' : IsRep (Gal E) R' := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · apply Units.ext
      show (TensorProductLifting.tw r θ (a * b)).val = (TensorProductLifting.tw r θ a).val * (TensorProductLifting.tw r θ b).val
      rw [tw_val', tw_val', tw_val', θm a ha b hb, rep.1 a ha b hb, Units.val_mul, Units.val_mul, smul_mul_smul_comm]
    · have e0 : (fun g => ((gen R' g).val : Matrix (Fin n) (Fin n) (Ql l))) =
          fun g => (((θ g : Ol l) : Ql l)) • (gen r g).val := funext fun g => gen_tw_val r θ g
      rw [e0]
      exact cc.smul rep.2
  obtain ⟨nr, nr0, hnr⟩ := CharactersWithLocalConditions.ram_finite Lq
  have thv : ∀ g ∈ Gal E, th ι e R' g = (th ι e r * subgroupExtendByZero₃ fun g : Gal E => ((ψ g : ℂˣ) : ℂ)) g := fun g hg => by
    rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, th, th, gen_tw_val, Matrix.trace_smul, hθ ⟨g, hg⟩, smul_eq_mul, mul_assoc, map_mul,
      RingEquiv.apply_symm_apply, mul_comm]
  have m' : MatchesAlmostEverywhere₂ {cf f pos} (th ι e R') := matchesAlmostEverywhere_congr m thv
  have a' : IsAttachedIntegerExponent f ι e R' := matches_implies_attached pos rep' (B₀ := B ∪ nr.primeFactors) (B₁ := B)
    (fun P hP o g hg => by
      obtain ⟨-, un, -⟩ := hB P hP fun p m => o p (by simp [m])
      have hI : g ∈ Gal Lq := hnr P (LocalLanglandsCorrespondence.ml.off_ne nr0 hP fun p m => o p (by simp [m])) (Subgroup.mem_inf.1 hg).1
      apply Units.ext
      show (TensorProductLifting.tw r θ g).val = 1
      rw [tw_val', θ1 ⟨g, hle hI⟩ hI, un g hg]
      simp)
    (fun P hP o => (hB P hP o).1) m'
  obtain ⟨-, -, -, c4, -⟩ := at' l n E ι f e r pos u a
  have irrE : Irr (Gal E) (gen r) := fun V hV => irr V fun h hh => hV h (hle hh)
  obtain ⟨X, hX⟩ := (c4 R' a').2.1 irrE
  have gv : ∀ h ∈ Gal E, (gen R' h).val = X.val * (gen r h).val * (X⁻¹).val := fun h hh => by
    rw [hX h hh]; rfl
  have hXX : X.val * (X⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXX' : (X⁻¹).val * X.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨μ, hμ⟩ := schur pos irr X.val fun h hh => by
    have h1 := gv h (hle hh)
    rw [gen_tw_val, θ1 ⟨h, hle hh⟩ hh] at h1
    simp only [Units.val_one, OneMemClass.coe_one, one_smul] at h1
    calc X.val * (gen r h).val = X.val * (gen r h).val * ((X⁻¹).val * X.val) := by rw [hXX', mul_one]
      _ = (X.val * (gen r h).val * (X⁻¹).val) * X.val := by simp only [mul_assoc]
      _ = _ := by rw [← h1]
  ext g
  have h1 := gv g g.2
  have cm : X.val * (gen r g).val = (gen r g).val * X.val := by
    rw [hμ]
    simp [Matrix.smul_mul, Matrix.mul_smul]
  rw [gen_tw_val, cm, mul_assoc, hXX, mul_one] at h1
  have h3 := congrArg (· * ((gen r g)⁻¹).val) h1
  simp only [Matrix.smul_mul] at h3
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h3
  have h4 := congrFun (congrFun h3 ⟨0, pos⟩) ⟨0, pos⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
  rw [hθ] at h4
  have h5 := congrArg ι h4
  simpa using h5
end DworkFamily.BrauerCharacterPairing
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
namespace DworkFamily.BrauerCharacterPairing
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching
open DworkFamily (NilpotentDescent AutOver)
open DworkFamily.BrauerGaloisStep (Hy Br)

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

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] [NumberField (Lp ⊔ L : Fld)] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {D : Set (Ideal Zb)} {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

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

def th2 (ι : Ql l ≃+* ℂ) (e : ℤ) (R : Rep n (Ol l)) : G → ℂ := fun g => th ι e R g * th ι e R g⁻¹

lemma traceChar_conj_invariant {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) (e : ℤ) {u g : G} (hu : u ∈ H) (hg : g ∈ H) :
    th2 ι e R (u⁻¹ * g * u) = th2 ι e R g := by
  have : (u⁻¹ * g * u)⁻¹ = u⁻¹ * g⁻¹ * u := by group
  rw [th2, th2, this, th_conj h e hu hg, th_conj h e hu (H.inv_mem hg)]

section ind
variable {Γ : Type} [Group Γ] {E : Fld} {q : Gal L →* Γ} {H : Subgroup Γ}

lemma F_inj (hE : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) :
    Function.Injective fun x : Gal L ⧸ (Gal E).subgroupOf (Gal L) => (QuotientGroup.mk (q x.out) : Γ ⧸ H) := by
  intro x y e
  have e' := QuotientGroup.eq.1 e
  rw [← map_inv, ← map_mul, ← hE] at e'
  have : (x.out⁻¹ * y.out) ∈ (Gal E).subgroupOf (Gal L) := e'
  rw [← x.out_eq', ← y.out_eq']
  exact QuotientGroup.eq.2 this

variable [Finite Γ]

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

def tc (τ : G → ℂ) (c : Gal E →* ℂˣ) : G → ℂ := τ * subgroupExtendByZero₃ fun g : Gal E => ((c g : ℂˣ) : ℂ)

lemma res_cls' (hEL : Gal E ≤ Gal L) (τ : G → ℂ) (τc : ∀ u ∈ Gal L, ∀ g ∈ Gal L, τ (u⁻¹ * g * u) = τ g) (c : Gal E →* ℂˣ) :
    ∀ u ∈ Gal E, ∀ g, restrictConjCharacter (Gal E) 1 (tc τ c) (u⁻¹ * g * u) = restrictConjCharacter (Gal E) 1 (tc τ c) g := fun u hu g => by
  by_cases hg : g ∈ Gal E
  · have h2 : u⁻¹ * g * u ∈ Gal E := mul_mem (mul_mem (inv_mem hu) hg) hu
    rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem h2]
    simp only [inv_one, one_mul, mul_one, tc, Pi.mul_apply]
    rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ h2, τc _ (hEL hu) _ (hEL hg)]
    congr 2
    have e : (⟨u⁻¹ * g * u, h2⟩ : Gal E) = ((⟨u, hu⟩ : Gal E)⁻¹ * ⟨g, hg⟩) * ⟨u, hu⟩ := rfl
    rw [e, map_mul, map_mul, map_inv, mul_comm (c ⟨u, hu⟩)⁻¹, inv_mul_cancel_right]
  · have h2 : u⁻¹ * g * u ∉ Gal E := fun e => hg (by
      have := mul_mem (mul_mem hu e) (inv_mem hu)
      simpa [mul_assoc] using this)
    rw [restrictConjCharacter_of_not_mem hg, restrictConjCharacter_of_not_mem h2]

lemma ind_fun (sur : Function.Surjective q) (hE : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) (χ : H →* ℂˣ) (c : Gal E →* ℂˣ)
    (cc : ∀ (g : Gal E) (g' : Gal L) (x : H), (g : G) = g' → q g' = x → c g = χ x) (τ : G → ℂ)
    (τc : ∀ u ∈ Gal L, ∀ g ∈ Gal L, τ (u⁻¹ * g * u) = τ g) (g : Gal L) :
    induceCharacter (Gal L) (Gal E) (restrictConjCharacter (Gal E) 1 (tc τ c)) g = τ g * SymmetricPowerDeduction.indChar H χ (q g) := by
  have := fin_q (q := q) (H := H) (E := E) hE
  rw [induceCharacter, subgroupExtendByZero_of_mem₂ _ g.2, ← sum_tt sur hE, mul_finsum]
  refine finsum_congr fun x => ?_
  generalize (x.out : Gal L) = y
  have eq : q (y⁻¹ * g * y) = (q y)⁻¹ * q g * q y := by simp
  by_cases m : ((y⁻¹ * g * y : Gal L) : G) ∈ Gal E
  · have m' := (hE _).1 m
    rw [eq] at m'
    rw [restrictConjCharacter_of_mem m, tt, dif_pos m']
    simp only [inv_one, one_mul, mul_one, tc, Pi.mul_apply]
    rw [subgroupExtendByZero_of_mem₂ _ m, cc ⟨_, m⟩ (y⁻¹ * g * y) ⟨_, m'⟩ rfl eq]
    congr 1
    exact τc _ y.2 _ g.2
  · have m' : (q y)⁻¹ * q g * q y ∉ H := fun a => m ((hE _).2 (eq ▸ a))
    rw [restrictConjCharacter_of_not_mem m, tt, dif_neg m', mul_zero]
end ind

theorem ex_E (nd : NilpotentDescent) (h : Hy l n L Lp ι r D π') {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ Gal (Lp ⊔ L : Fld) ≤ Gal E ∧ AutOver l n E ι r D f := by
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
  exact ⟨E, nf, le, f, sub, by rw [eE]; exact hN, au⟩

theorem ex_c (ar : SolubleTowers.ArtinReciprocityForCharacters) {E : Fld} [NumberField E] {Γ : Type} [Group Γ] (q : Gal L →* Γ) (hEL : Gal E ≤ Gal L)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) {H : Subgroup Γ} (sub : ∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H)
    (ψ : H →* ℂˣ) : ∃ (c : Gal E →* ℂˣ) (η : Hecke E),
      (∀ (g : Gal E) (g' : Gal L) (x : H), (g : G) = g' → q g' = x → c g = ψ x) ∧ AutomorphicRepresentationsGL.IsArt c η ∧ HasFiniteLevel₅ c ∧
      ∀ g : Gal E, (g : G) ∈ Gal (Lp ⊔ L) → c g = 1 := by
  let φ : Gal E →* H := MonoidHom.mk' (fun g => ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩) fun a b => by
    apply Subtype.ext
    show q (⟨a, hEL a.2⟩ * ⟨b, hEL b.2⟩) = q _ * q _
    rw [map_mul]
  let c : Gal E →* ℂˣ := ψ.comp φ
  have c1 : ∀ g : Gal E, (g : G) ∈ Gal (Lp ⊔ L) → c g = 1 := fun g hg => by
    have : φ g = 1 := Subtype.ext ((ker _).2 hg)
    show ψ (φ g) = 1
    rw [this, map_one]
  have fl : HasFiniteLevel₅ c := ⟨Lp ⊔ L, inferInstance, c1⟩
  obtain ⟨η, art, -⟩ := (ar E).1 c fl
  refine ⟨c, η, fun g g' x e e' => ?_, art, fl, c1⟩
  show ψ (φ g) = ψ x
  congr 1
  apply Subtype.ext
  show q ⟨g, hEL g.2⟩ = x
  rw [← e']
  exact congrArg q (Subtype.ext e)

theorem pair_x (nd : NilpotentDescent) (at' : K.At) (I : In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : MtA) (h : Hy l n L Lp ι r D π') (pos : 0 < n)
    {Γ : Type} [Group Γ] [Finite Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) (ψ : H →* ℂˣ) :
    ∃ p : BaseChangeAndInduction.UnitaryCuspFormPair L, (p.Pole ↔ ψ = 1) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧
      eulerPolynomial₂ t = p.eul (PolarisedDeformation.pt L P hP).v ∧ ∀ g : Gal L, (g : G) ∈ WW L P →
        th2 ι (hf n) r g * SymmetricPowerDeduction.indChar H ψ (q g) = (t.map (· ^ (-deg L P g))).sum := by
  obtain ⟨E, nf, le, f, sub, hLE, au⟩ := ex_E nd h q sur ker H nil
  have hEL : Gal E ≤ Gal L := Gal_anti le
  obtain ⟨c, η, cc, art, fl, c1⟩ := ex_c (Lp := Lp) ar q hEL ker sub ψ
  have u : f.Unitary := au.w0.1.1
  have m1 := attached_implies_matches pos u au.att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA E {cf f pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw c η fl art).2.2
  have e1 : twI η {cf f pos} = {cf (f.tw η) pos} := by simp [twI]
  rw [e1] at m2
  have e2 : dualI {cf f pos} = {cf f.dual pos} := by simp [dualI]
  have m3 := matchesAlmostEverywhere_dual I m1
  rw [e2] at m3
  let p : BaseChangeAndInduction.UnitaryCuspFormPair L := ⟨E, le, cf (f.tw η) pos, cf f.dual pos, m2.1 _ (Multiset.mem_singleton_self _),
    m3.1 _ (Multiset.mem_singleton_self _)⟩
  have rep : IsRep (Gal L) r := h.rep
  have τc : ∀ u ∈ Gal L, ∀ g ∈ Gal L, th2 ι (hf n) r (u⁻¹ * g * u) = th2 ι (hf n) r g :=
    fun u hu g hg => traceChar_conj_invariant rep _ hu hg
  refine ⟨p, ⟨fun hp => ?_, fun h1 => ?_⟩, ?_⟩
  ·
    have hp' : dualI {cf (f.tw η) pos} = {cf f.dual pos} := hp
    have m4 := matchesAlmostEverywhere_dual I m2
    rw [hp'] at m4
    have m5 := matchesAlmostEverywhere_dual I m4
    have e3 : dualI {cf f.dual pos} = {cf f pos} := by
      simp only [dualI, Multiset.map_singleton]
      exact congrArg (fun π => ({cf π pos} : Isob E)) f.dual_dual
    rw [e3] at m5
    simp only [inv_inv] at m5
    have one := twist_one at' pos u au.att h.irr hLE c c1 m5
    ext x
    obtain ⟨z, hz⟩ := sur x
    have := cc ⟨z, (sub z).2 (hz ▸ x.2)⟩ z x rfl hz
    rw [one] at this
    rw [← this]
    rfl
  ·
    have c0 : ∀ g : Gal E, c g = 1 := fun g => by
      have := cc g ⟨g, hEL g.2⟩ ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩ rfl rfl
      rw [this, h1]
      rfl
    have m4 : MatchesAlmostEverywhere₂ {cf (f.tw η) pos} (th ι (hf n) r) := matchesAlmostEverywhere_congr m2 fun g hg => by
      rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, c0 ⟨g, hg⟩]
      simp
    have e3 : ({cf (f.tw η) pos} : Isob E) = {cf f pos} := eq_of_matchesAlmostEverywhere I m4 m1
    show dualI {cf (f.tw η) pos} = {cf f.dual pos}
    rw [e3, e2]
  · obtain ⟨B, hB⟩ := pair_eulerFactor_induced_match I p (τ := tc (th2 ι (hf n) r) c) m2 m3
      (fun g hg => by
        simp only [tc, th2, Pi.mul_apply]
        ring)
      (res_cls' hEL _ τc c)
    refine ⟨B, fun P hP o => ?_⟩
    obtain ⟨t, t0, te, tg⟩ := hB P hP o
    refine ⟨t, t0, te, fun g hg => ?_⟩
    rw [← tg _ hg]
    exact (ind_fun sur sub ψ c cc _ τc g).symm
end DworkFamily.BrauerCharacterPairing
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
namespace DworkFamily.BrauerCharacterPairing
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.InductionMatching
open DworkFamily (NilpotentDescent AutOver)
open DworkFamily.BrauerGaloisStep (Hy Br)

section comb
lemma card_rep {X : Type} [Fintype X] (Q : X → Prop) (N : ℕ) :
    (Finset.univ.filter fun z : X × Fin N => Q z.1).card = (Finset.univ.filter Q).card * N := by
  have : (Finset.univ.filter fun z : X × Fin N => Q z.1) = (Finset.univ.filter Q) ×ˢ Finset.univ := by
    ext z
    simp
  rw [this, Finset.card_product]
  simp

lemma card_sig {Γ : Type} [Fintype Γ] (m : Γ → ℕ) (R : Γ → Prop) :
    (Finset.univ.filter fun z : (Σ x, Fin (m x)) => R z.1).card = ∑ x, if R x then m x else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

lemma sum_toType {α : Type} (A : Multiset α) (F : α → ℕ) : ∑ u : A.ToType, F u.1 = (A.map F).sum := by
  have := congrArg (fun m => (m.map F).sum) (Multiset.map_univ_coe A)
  simp only [Multiset.map_map, Function.comp_def] at this
  exact this

lemma count_sum {α : Type} (B : Multiset α) (y : α) : (B.map fun z => if z = y then 1 else 0).sum = B.count y := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases e : a = y
    · simp [e, add_comm]
    · simp [e, Ne.symm e]

lemma card_pairs {α : Type} (A B : Multiset α) (F : α → α) :
    (Finset.univ.filter fun z : A.ToType × B.ToType => z.2.1 = F z.1.1).card = (A.map fun x => B.count (F x)).sum := by
  rw [Finset.card_filter, Fintype.sum_prod_type, ← sum_toType]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← count_sum, ← sum_toType]

lemma eulerPoly_nsmul (N : ℕ) (s : Multiset ℂ) : eulerPolynomial₂ (N • s) = eulerPolynomial₂ s ^ N := by
  simp [eulerPolynomial₂, Multiset.map_nsmul, Multiset.prod_nsmul]

lemma psum_nsmul (N : ℕ) (s : Multiset ℂ) (F : ℂ → ℂ) : ((N • s).map F).sum = N * (s.map F).sum := by
  simp [Multiset.map_nsmul, Multiset.sum_nsmul]
end comb

def dl {k : Fld} [NumberField k] (x : CF k) : CF k := cf x.f.dual x.2

lemma cuspForm_dual_dual {k : Fld} [NumberField k] (x : CF k) : dl (dl x) = x := by
  obtain ⟨⟨m, π⟩, h⟩ := x
  exact congrArg (fun π' => (cf π' h : CF k)) π.dual_dual

lemma cuspForm_dual_injective {k : Fld} [NumberField k] : Function.Injective (dl (k := k)) := fun x y e => by
  rw [← cuspForm_dual_dual x, ← cuspForm_dual_dual y, e]

lemma pair_pole_iff_eq_dual {k : Fld} [NumberField k] (x y : CF k) (ux : x.f.Unitary) (uy : y.f.Unitary) :
    (pr0 x y ux uy).Pole ↔ y = dl x := by
  show dualI {x} = {y} ↔ _
  have : dualI {x} = {dl x} := by simp [dualI, dl]
  rw [this, Multiset.singleton_inj, eq_comm]

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ}
  {r : Rep n (Ol l)} {D : Set (Ideal Zb)}

def Psi (b : Br l n L Lp ι r D) (i : b.I) : G → ℂ :=
  induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (tc (th ι (hf n) r) (b.c i)))

lemma finiteLevel_brauerData_char [NumberField (Lp ⊔ L : Fld)] (b : Br l n L Lp ι r D) (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := Gal_anti (b.le i) g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma matches_brauerData_term [NumberField (Lp ⊔ L : Fld)] (b : Br l n L Lp ι r D) (hA : MtA) (hI : DworkFamily.BrauerGaloisStep.MtI) (rep : IsRep (Gal L) r) (i : b.I) :
    MatchesAlmostEverywhere₂ (b.A i) (Psi b i) := by
  have u : (b.f i).Unitary := (b.au i).w0.1.1
  have m1 := attached_implies_matches b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (finiteLevel_brauerData_char b i) (b.art i)).2.2
  have e : twI (b.η i) {cf (b.f i) b.pos} = {cf ((b.f i).tw (b.η i)) b.pos} := by simp [twI]
  rw [e] at m2
  exact hI _ _ (b.le i) (b.A i) _ (tc (th ι (hf n) r) (b.c i))
    (res_cls' (Gal_anti (b.le i)) _ (fun u hu g hg => th_conj rep _ hu hg) _) m2 (b.un i) (b.wai i)

lemma psi_eq (b : Br l n L Lp ι r D) (rep : IsRep (Gal L) r) (i : b.I) (g : Gal L) :
    Psi b i g = th ι (hf n) r g * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) :=
  ind_fun b.sur (b.sub i) (b.χ i) (b.c i) (b.cc i) _ (fun u hu g hg => th_conj rep _ hu hg) g

lemma nil_x {Γ : Type} [Group Γ] {H K : Subgroup Γ} (nil : Group.IsNilpotent H) (x : Γ) : Group.IsNilpotent (MackeySubgroup H K x) :=
  haveI := nil
  Group.nilpotent_of_surjective (Subgroup.subgroupOfEquivOfLe (inf_le_left : MackeySubgroup H K x ≤ H)).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe (inf_le_left : MackeySubgroup H K x ≤ H)).surjective

lemma eul_eq {Γ : Type} [Group Γ] [Fintype Γ] (q : Gal L →* Γ) {H K : Subgroup Γ}
    (χ : H →* ℂˣ) (χ' : K →* ℂˣ) (I : In) {A B : Isob L} {θ θ' : G → ℂ} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B)
    (a : MatchesAlmostEverywhere₂ A θ) (b : MatchesAlmostEverywhere₂ B θ') (Q : Γ → BaseChangeAndInduction.UnitaryCuspFormPair L) (τ : G → ℂ)
    (hl : ∀ g : Gal L, θ g * θ' g = τ g * (SymmetricPowerDeduction.indChar H χ (q g) * SymmetricPowerDeduction.indChar K χ' (q g)⁻¹))
    (hr : ∀ x, ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧
      eulerPolynomial₂ t = (Q x).eul (PolarisedDeformation.pt L P hP).v ∧ ∀ g : Gal L, (g : G) ∈ WW L P →
        τ g * SymmetricPowerDeduction.indChar (MackeySubgroup H K x) (psi χ χ' x) (q g) = (t.map (· ^ (-deg L P g))).sum) :
    ∀ᶠ v in cofinite,
      ∏ z : (A.ToType × B.ToType) × Fin (Fintype.card H * Fintype.card K),
        (pr0 z.1.1.1 z.1.2.1 (uA _ Multiset.coe_mem) (uB _ Multiset.coe_mem)).eul v =
      ∏ z : (Σ x : Γ, Fin (Fintype.card (MackeySubgroup H K x))), (Q z.1).eul v := by
  choose Bx hBx using hr
  obtain ⟨B0, hB0⟩ := ms_tens_mul_of_mt I a b
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := B0 ∪ Finset.univ.biUnion Bx) fun P hP o => ?_
  have o0 : Off B0 P := fun p m => o p (Finset.mem_union_left _ m)
  have ox : ∀ x, Off (Bx x) P := fun x p m => o p (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_univ _, m⟩))
  choose t t0 te tg using fun x => hBx x P hP (ox x)
  set v := (PolarisedDeformation.pt L P hP).v with hv
  set s := tens (satI A v) (satI B v) with hs
  have key : (Fintype.card H * Fintype.card K) • s = ∑ x : Γ, Fintype.card (MackeySubgroup H K x) • t x := by
    refine SolubleTowers.InductionMatching.sat_eq (k := L) P hP fun g hg => ?_
    have gk := W_le P hP hg
    rw [psum_nsmul, LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
    simp only [psum_nsmul]
    rw [← (hB0 P hP o0).2 g hg]
    have e1 := hl ⟨g, gk⟩
    have e2 := mackey_fun χ χ' (q ⟨g, gk⟩)
    have e3 : ∀ x, ((Fintype.card (MackeySubgroup H K x) : ℕ) : ℂ) * ((t x).map (· ^ (-deg L P g))).sum =
        τ g * ((Fintype.card (MackeySubgroup H K x) : ℂ) * SymmetricPowerDeduction.indChar (MackeySubgroup H K x) (psi χ χ' x) (q ⟨g, gk⟩)) := fun x => by
      rw [← tg x ⟨g, gk⟩ hg]
      ring
    simp only [e3]
    rw [← Finset.mul_sum, ← e2, Pi.mul_apply]
    have e4 : θ g * θ' g = τ g * (SymmetricPowerDeduction.indChar H χ (q ⟨g, gk⟩) * SymmetricPowerDeduction.indChar K χ' (q ⟨g, gk⟩)⁻¹) := e1
    rw [e4]
    push_cast
    ring
  rw [Fintype.prod_prod_type, Fintype.prod_sigma]
  have h1 : ∀ u : A.ToType × B.ToType, ∏ _z : Fin (Fintype.card H * Fintype.card K),
      (pr0 u.1.1 u.2.1 (uA _ Multiset.coe_mem) (uB _ Multiset.coe_mem)).eul v =
      (pr0 u.1.1 u.2.1 (uA _ Multiset.coe_mem) (uB _ Multiset.coe_mem)).eul v ^ (Fintype.card H * Fintype.card K) := fun u => by
    simp
  have h2 : ∀ x : Γ, ∏ _z : Fin (Fintype.card (MackeySubgroup H K x)), (Q x).eul v = eulerPolynomial₂ (Fintype.card (MackeySubgroup H K x) • t x) := fun x => by
    rw [eulerPoly_nsmul, te x]
    simp
  simp only [h1, h2]
  rw [Finset.prod_pow, eul_all, ← LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum, ← key, eulerPoly_nsmul]
end DworkFamily.BrauerCharacterPairing

namespace DworkFamily.BrauerGaloisStep
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers DworkFamily.BrauerCharacterPairing

theorem pair (nd : DworkFamily.NilpotentDescent) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (at' : K.At) (I : AutomorphicTensorProduct.In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : SolubleTowers.MtA) (hI : MtI) : Pair := by
  intro l n _ L Lp _ _ ι r D π' h b i j
  have : Fintype b.Γ := Fintype.ofFinite _
  have rep : IsRep (Gal L) r := h.rep
  have ex := fun x : b.Γ => pair_x nd at' I ar hA h b.pos b.q b.sur b.ker (MackeySubgroup (b.H i) (b.H j) x) (nil_x (b.nil i) x)
    (psi (b.χ i) (b.χ j) x)
  choose Q hQ hE using ex
  have uA : AutomorphicTensorProduct.Unit (b.A i) := b.un i
  have uB : AutomorphicTensorProduct.Unit (dualI (b.A j)) := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (b.un j)
  have mA := matches_brauerData_term b hA hI rep i
  have mB := SolubleTowers.InductionMatching.matchesAlmostEverywhere_dual I (matches_brauerData_term b hA hI rep j)
  have hl : ∀ g : Gal L, Psi b i g * (fun g => Psi b j g⁻¹) (g : G) = th2 ι (hf n) r g *
      (SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) (b.q g)⁻¹) := fun g => by
    have e1 := psi_eq b rep i g
    have e2 := psi_eq b rep j g⁻¹
    rw [map_inv] at e2
    show Psi b i g * Psi b j ((g⁻¹ : Gal L) : G) = _
    rw [e1, e2, th2]
    show _ = th ι (hf n) r g * th ι (hf n) r ((g⁻¹ : Gal L) : G) * _
    ring
  have E := eul_eq b.q (b.χ i) (b.χ j) I uA uB mA mB Q (th2 ι (hf n) r) hl hE
  have C := px L _ _ (fun z : ((b.A i).ToType × (dualI (b.A j)).ToType) × Fin (Fintype.card (b.H i) * Fintype.card (b.H j)) =>
    pr0 z.1.1.1 z.1.2.1 (uA _ Multiset.coe_mem) (uB _ Multiset.coe_mem))
    (fun z : (Σ x : b.Γ, Fin (Fintype.card (MackeySubgroup (b.H i) (b.H j) x))) => Q z.1) E
  simp only [pair_pole_iff_eq_dual, hQ] at C
  rw [card_rep (fun u : (b.A i).ToType × (dualI (b.A j)).ToType => u.2.1 = dl u.1.1), card_pairs] at C
  have cr := card_sig (fun x => Fintype.card (MackeySubgroup (b.H i) (b.H j) x)) (fun x => psi (b.χ i) (b.χ j) x = 1)
  replace C : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum * (Fintype.card (b.H i) * Fintype.card (b.H j)) =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then Fintype.card (MackeySubgroup (b.H i) (b.H j) x) else 0 := C.trans (by convert cr)
  have e0 : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum = ipI (b.A i) (b.A j) := by
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    exact Multiset.count_map_eq_count' _ _ cuspForm_dual_injective x
  rw [e0] at C
  have M := mackey_inner_indChar_eq_sum_card (b.χ i) (b.χ j)
  have C' := congrArg (Nat.cast : ℕ → ℂ) C
  push_cast at C'
  have N0 : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  apply mul_left_cancel₀ N0
  have M' : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) * b.ip i j =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then (Fintype.card (MackeySubgroup (b.H i) (b.H j) x) : ℂ) else 0 := by
    rw [Br.ip, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
    exact M
  rw [M', mul_comm, C']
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
namespace DworkFamily.F.PrimeRankBrauerDescent
open AutomorphicRepresentationsGL hiding WBC
open PolarisedDeformation WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open SolubleTowers.InductionMatching DworkFamily.BrauerCharacterPairing
open scoped Topology

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

theorem twist_one {E Lq : Fld} [NumberField E] [NumberField Lq] (pos : 0 < n) {f : Cusp E (Fin n)}
    (u : f.Unitary) {e : ℤ} (a : IsAttachedIntegerExponent f ι e r) (irr : Irr (Gal Lq) (gen r)) (hle : Gal Lq ≤ Gal E) (ψ : Gal E →* ℂˣ)
    (tr : ∀ g : Gal E, (g : G) ∈ Gal Lq → ψ g = 1)
    (m : MatchesAlmostEverywhere₂ {cf f pos} (th ι e r * subgroupExtendByZero₃ fun g : Gal E => ((ψ g : ℂˣ) : ℂ))) : ψ = 1 := by
  have fin : Finite (Gal E ⧸ (Gal Lq).subgroupOf (Gal E)) := by
    have : Finite (G ⧸ Gal Lq) :=
      Subgroup.quotient_finite_of_isOpen _ (IntermediateField.fixingSubgroup_isOpen Lq)
    have : (Gal Lq).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  have fi : ((Gal Lq).subgroupOf (Gal E)).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hk : (Gal Lq).subgroupOf (Gal E) ≤ ψ.ker := fun g hg => tr g hg
  have fk : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hk
  have N0 : ψ.ker.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hN : ∀ g, (ψ g) ^ ψ.ker.index = 1 := fun g => by
    rw [← map_pow]
    exact Subgroup.pow_index_mem ψ.ker g
  obtain ⟨θ, hθ⟩ : ∃ θ : G → (Ol l)ˣ, ∀ g : Gal E, ((θ g : Ol l) : Ql l) = ι.symm (ψ g) := by
    choose w hw using fun g : Gal E => unit_of ι (ψ g) N0 (hN g)
    exact ⟨fun g => if h : g ∈ Gal E then w ⟨g, h⟩ else 1, fun g => by
      dsimp only
      rw [dif_pos g.2]; exact hw g⟩
  have θ1 : ∀ g : Gal E, (g : G) ∈ Gal Lq → θ g = 1 := fun g hg => by
    apply Units.ext
    apply Subtype.ext
    rw [hθ, tr g hg]
    simp
  have θm : ∀ a ∈ Gal E, ∀ b ∈ Gal E, θ (a * b) = θ a * θ b := fun a ha b hb => by
    apply Units.ext
    apply Subtype.ext
    have := hθ (⟨a, ha⟩ * ⟨b, hb⟩)
    rw [map_mul, Units.val_mul, map_mul] at this
    have ea := hθ ⟨a, ha⟩
    have eb := hθ ⟨b, hb⟩
    simp only [Units.val_mul, MulMemClass.coe_mul] at this ⊢
    rw [this, ea, eb]
  obtain ⟨rep, B, hB⟩ := id a
  let R' : Rep n (Ol l) := TensorProductLifting.tw r θ
  have cc : ContinuousOn (fun g : G => (((θ g : Ol l) : Ql l))) (Gal E : Set G) := fun g hg => by
    have hO : IsOpen ((Gal Lq : Subgroup G) : Set G) := IntermediateField.fixingSubgroup_isOpen Lq
    have hU : IsOpen ((fun y => g⁻¹ * y) ⁻¹' ((Gal Lq : Subgroup G) : Set G)) :=
      hO.preimage (continuous_const.mul continuous_id)
    have hg' : g ∈ (fun y => g⁻¹ * y) ⁻¹' ((Gal Lq : Subgroup G) : Set G) := by
      show g⁻¹ * g ∈ Gal Lq
      rw [inv_mul_cancel]; exact one_mem _
    have ev : ∀ᶠ y in 𝓝[(Gal E : Set G)] g, (((θ y : Ol l) : Ql l)) = (((θ g : Ol l) : Ql l)) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hg'), self_mem_nhdsWithin] with y hy hyE
      have e1 : y = g * (g⁻¹ * y) := by group
      have m1 : g⁻¹ * y ∈ Gal E := mul_mem (inv_mem hg) hyE
      have e2 := θm g hg _ m1
      rw [← e1, θ1 ⟨_, m1⟩ hy, mul_one] at e2
      rw [e2]
    exact (continuousWithinAt_const (b := (((θ g : Ol l) : Ql l)))).congr_of_eventuallyEq ev (by rfl)
  have rep' : IsRep (Gal E) R' := by
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · apply Units.ext
      show (TensorProductLifting.tw r θ (a * b)).val = (TensorProductLifting.tw r θ a).val * (TensorProductLifting.tw r θ b).val
      rw [tw_val', tw_val', tw_val', θm a ha b hb, rep.1 a ha b hb, Units.val_mul, Units.val_mul, smul_mul_smul_comm]
    · have e0 : (fun g => ((gen R' g).val : Matrix (Fin n) (Fin n) (Ql l))) =
          fun g => (((θ g : Ol l) : Ql l)) • (gen r g).val := funext fun g => gen_tw_val r θ g
      rw [e0]
      exact cc.smul rep.2
  obtain ⟨nr, nr0, hnr⟩ := CharactersWithLocalConditions.ram_finite Lq
  have thv : ∀ g ∈ Gal E, th ι e R' g = (th ι e r * subgroupExtendByZero₃ fun g : Gal E => ((ψ g : ℂˣ) : ℂ)) g := fun g hg => by
    rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, th, th, gen_tw_val, Matrix.trace_smul, hθ ⟨g, hg⟩, smul_eq_mul, mul_assoc, map_mul,
      RingEquiv.apply_symm_apply, mul_comm]
  have m' : MatchesAlmostEverywhere₂ {cf f pos} (th ι e R') := matchesAlmostEverywhere_congr m thv
  have a' : IsAttachedIntegerExponent f ι e R' := matches_implies_attached pos rep' (B₀ := B ∪ nr.primeFactors) (B₁ := B)
    (fun P hP o g hg => by
      obtain ⟨-, un, -⟩ := hB P hP fun p m => o p (by simp [m])
      have hI : g ∈ Gal Lq := hnr P (LocalLanglandsCorrespondence.ml.off_ne nr0 hP fun p m => o p (by simp [m])) (Subgroup.mem_inf.1 hg).1
      apply Units.ext
      show (TensorProductLifting.tw r θ g).val = 1
      rw [tw_val', θ1 ⟨g, hle hI⟩ hI, un g hg]
      simp)
    (fun P hP o => (hB P hP o).1) m'
  have irrE : Irr (Gal E) (gen r) := fun V hV => irr V fun h hh => hV h (hle hh)
  obtain ⟨X, hX⟩ := (ka.uniq pos a R' a').2.1 irrE
  have gv : ∀ h ∈ Gal E, (gen R' h).val = X.val * (gen r h).val * (X⁻¹).val := fun h hh => by
    rw [hX h hh]; rfl
  have hXX : X.val * (X⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hXX' : (X⁻¹).val * X.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨μ, hμ⟩ := schur pos irr X.val fun h hh => by
    have h1 := gv h (hle hh)
    rw [gen_tw_val, θ1 ⟨h, hle hh⟩ hh] at h1
    simp only [Units.val_one, OneMemClass.coe_one, one_smul] at h1
    calc X.val * (gen r h).val = X.val * (gen r h).val * ((X⁻¹).val * X.val) := by rw [hXX', mul_one]
      _ = (X.val * (gen r h).val * (X⁻¹).val) * X.val := by simp only [mul_assoc]
      _ = _ := by rw [← h1]
  ext g
  have h1 := gv g g.2
  have cm : X.val * (gen r g).val = (gen r g).val * X.val := by
    rw [hμ]
    simp [Matrix.smul_mul, Matrix.mul_smul]
  rw [gen_tw_val, cm, mul_assoc, hXX, mul_one] at h1
  have h3 := congrArg (· * ((gen r g)⁻¹).val) h1
  simp only [Matrix.smul_mul] at h3
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one] at h3
  have h4 := congrFun (congrFun h3 ⟨0, pos⟩) ⟨0, pos⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h4
  rw [hθ] at h4
  have h5 := congrArg ι h4
  simpa using h5

variable [NumberField (Lp ⊔ L : Fld)] {π' : Cusp (Lp ⊔ L : Fld) (Fin n)}

theorem ex_E (nd : NilpotentAutomorphicDescent) (h : PrimeRankDescentHypotheses l n L Lp ι r π') {Γ : Type} [Group Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) :
    ∃ (E : Fld) (_ : NumberField E) (le : L ≤ E) (f : Cusp E (Fin n)),
      (∀ g : Gal L, (g : G) ∈ Gal E ↔ q g ∈ H) ∧ Gal (Lp ⊔ L : Fld) ≤ Gal E ∧ IsAutomorphicWithoutDivisionPlaces l n E ι r f := by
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
  exact ⟨E, nf, le, f, sub, by rw [eE]; exact hN, au⟩

theorem pair_x (nd : NilpotentAutomorphicDescent) (I : In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : MtA) (h : PrimeRankDescentHypotheses l n L Lp ι r π') (pos : 0 < n)
    {Γ : Type} [Group Γ] [Finite Γ] (q : Gal L →* Γ) (sur : Function.Surjective q)
    (ker : ∀ g : Gal L, q g = 1 ↔ (g : G) ∈ Gal (Lp ⊔ L)) (H : Subgroup Γ) (nil : Group.IsNilpotent H) (ψ : H →* ℂˣ) :
    ∃ p : BaseChangeAndInduction.UnitaryCuspFormPair L, (p.Pole ↔ ψ = 1) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → ∃ t : Multiset ℂ, 0 ∉ t ∧
      eulerPolynomial₂ t = p.eul (PolarisedDeformation.pt L P hP).v ∧ ∀ g : Gal L, (g : G) ∈ WW L P →
        th2 ι (hf n) r g * SymmetricPowerDeduction.indChar H ψ (q g) = (t.map (· ^ (-deg L P g))).sum := by
  obtain ⟨E, nf, le, f, sub, hLE, au⟩ := ex_E nd h q sur ker H nil
  have hEL : Gal E ≤ Gal L := Gal_anti le
  obtain ⟨c, η, cc, art, fl, c1⟩ := DworkFamily.BrauerCharacterPairing.ex_c (Lp := Lp) ar q hEL ker sub ψ
  have u : f.Unitary := au.w0.1.1
  have m1 := attached_implies_matches pos u au.att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA E {cf f pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw c η fl art).2.2
  have e1 : twI η {cf f pos} = {cf (f.tw η) pos} := by simp [twI]
  rw [e1] at m2
  have e2 : dualI {cf f pos} = {cf f.dual pos} := by simp [dualI]
  have m3 := matchesAlmostEverywhere_dual I m1
  rw [e2] at m3
  let p : BaseChangeAndInduction.UnitaryCuspFormPair L := ⟨E, le, cf (f.tw η) pos, cf f.dual pos, m2.1 _ (Multiset.mem_singleton_self _),
    m3.1 _ (Multiset.mem_singleton_self _)⟩
  have rep : IsRep (Gal L) r := h.rep
  have τc : ∀ u ∈ Gal L, ∀ g ∈ Gal L, th2 ι (hf n) r (u⁻¹ * g * u) = th2 ι (hf n) r g :=
    fun u hu g hg => traceChar_conj_invariant rep _ hu hg
  refine ⟨p, ⟨fun hp => ?_, fun h1 => ?_⟩, ?_⟩
  ·
    have hp' : dualI {cf (f.tw η) pos} = {cf f.dual pos} := hp
    have m4 := matchesAlmostEverywhere_dual I m2
    rw [hp'] at m4
    have m5 := matchesAlmostEverywhere_dual I m4
    have e3 : dualI {cf f.dual pos} = {cf f pos} := by
      simp only [dualI, Multiset.map_singleton]
      exact congrArg (fun π => ({cf π pos} : Isob E)) f.dual_dual
    rw [e3] at m5
    simp only [inv_inv] at m5
    have one := twist_one pos u au.att h.irr hLE c c1 m5
    ext x
    obtain ⟨z, hz⟩ := sur x
    have := cc ⟨z, (sub z).2 (hz ▸ x.2)⟩ z x rfl hz
    rw [one] at this
    rw [← this]
    rfl
  ·
    have c0 : ∀ g : Gal E, c g = 1 := fun g => by
      have := cc g ⟨g, hEL g.2⟩ ⟨q ⟨g, hEL g.2⟩, (sub _).1 g.2⟩ rfl rfl
      rw [this, h1]
      rfl
    have m4 : MatchesAlmostEverywhere₂ {cf (f.tw η) pos} (th ι (hf n) r) := matchesAlmostEverywhere_congr m2 fun g hg => by
      rw [Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ hg, c0 ⟨g, hg⟩]
      simp
    have e3 : ({cf (f.tw η) pos} : Isob E) = {cf f pos} := eq_of_matchesAlmostEverywhere I m4 m1
    show dualI {cf (f.tw η) pos} = {cf f.dual pos}
    rw [e3, e2]
  · obtain ⟨B, hB⟩ := pair_eulerFactor_induced_match I p (τ := tc (th2 ι (hf n) r) c) m2 m3
      (fun g hg => by
        simp only [tc, th2, Pi.mul_apply]
        ring)
      (res_cls' hEL _ τc c)
    refine ⟨B, fun P hP o => ?_⟩
    obtain ⟨t, t0, te, tg⟩ := hB P hP o
    refine ⟨t, t0, te, fun g hg => ?_⟩
    rw [← tg _ hg]
    exact (ind_fun sur sub ψ c cc _ τc g).symm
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
open SolubleTowers.InductionMatching DworkFamily.BrauerCharacterPairing

variable {l n : ℕ} [Fact l.Prime] {L Lp : Fld} [NumberField L] {ι : Ql l ≃+* ℂ} {r : Rep n (Ol l)}

def Psi (b : PrimeRankBrauerData l n L Lp ι r) (i : b.I) : G → ℂ :=
  induceCharacter (Gal L) (Gal (b.E i)) (restrictConjCharacter (Gal (b.E i)) 1 (tc (th ι (hf n) r) (b.c i)))

lemma finiteLevel_primeRankBrauerData_char [NumberField (Lp ⊔ L : Fld)] (b : PrimeRankBrauerData l n L Lp ι r) (i : b.I) : HasFiniteLevel₅ (b.c i) := by
  refine ⟨Lp ⊔ L, inferInstance, fun g hg => ?_⟩
  have hL : (g : G) ∈ Gal L := Gal_anti (b.le i) g.2
  have e : b.q ⟨g, hL⟩ = 1 := (b.ker _).2 hg
  have : ((1 : b.H i) : b.Γ) = b.q ⟨g, hL⟩ := e.symm
  rw [b.cc i g ⟨g, hL⟩ 1 rfl this.symm, map_one]

lemma matches_primeRankBrauerData_term [NumberField (Lp ⊔ L : Fld)] (b : PrimeRankBrauerData l n L Lp ι r) (hA : MtA) (hI : DworkFamily.BrauerGaloisStep.MtI) (rep : IsRep (Gal L) r) (i : b.I) :
    MatchesAlmostEverywhere₂ (b.A i) (Psi b i) := by
  have u : (b.f i).Unitary := (b.au i).w0.1.1
  have m1 := attached_implies_matches b.pos u (b.au i).att
  obtain ⟨-, -, -, -, -, -, -, -, tw, -⟩ := hA (b.E i) {cf (b.f i) b.pos} 0 (th ι (hf n) r) 0 m1
  have m2 := (tw (b.c i) (b.η i) (finiteLevel_primeRankBrauerData_char b i) (b.art i)).2.2
  have e : twI (b.η i) {cf (b.f i) b.pos} = {cf ((b.f i).tw (b.η i)) b.pos} := by simp [twI]
  rw [e] at m2
  exact hI _ _ (b.le i) (b.A i) _ (tc (th ι (hf n) r) (b.c i))
    (res_cls' (Gal_anti (b.le i)) _ (fun u hu g hg => th_conj rep _ hu hg) _) m2 (b.un i) (b.wai i)

lemma psi_eq (b : PrimeRankBrauerData l n L Lp ι r) (rep : IsRep (Gal L) r) (i : b.I) (g : Gal L) :
    Psi b i g = th ι (hf n) r g * SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) :=
  ind_fun b.sur (b.sub i) (b.χ i) (b.c i) (b.cc i) _ (fun u hu g hg => th_conj rep _ hu hg) g

theorem pair (nd : NilpotentAutomorphicDescent) (px : BaseChangeAndInduction.PoleOrderAtOneComparison) (I : AutomorphicTensorProduct.In) (ar : SolubleTowers.ArtinReciprocityForCharacters) (hA : SolubleTowers.MtA) (hI : DworkFamily.BrauerGaloisStep.MtI) : MackeyPoleCount := by
  intro l n _ L Lp _ _ ι r π' h b i j
  have : Fintype b.Γ := Fintype.ofFinite _
  have rep : IsRep (Gal L) r := h.rep
  have ex := fun x : b.Γ => pair_x nd I ar hA h b.pos b.q b.sur b.ker (MackeySubgroup (b.H i) (b.H j) x) (nil_x (b.nil i) x)
    (psi (b.χ i) (b.χ j) x)
  choose Q hQ hE using ex
  have uA : AutomorphicTensorProduct.Unit (b.A i) := b.un i
  have uB : AutomorphicTensorProduct.Unit (dualI (b.A j)) := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (b.un j)
  have mA := matches_primeRankBrauerData_term b hA hI rep i
  have mB := SolubleTowers.InductionMatching.matchesAlmostEverywhere_dual I (matches_primeRankBrauerData_term b hA hI rep j)
  have hl : ∀ g : Gal L, Psi b i g * (fun g => Psi b j g⁻¹) (g : G) = th2 ι (hf n) r g *
      (SymmetricPowerDeduction.indChar (b.H i) (b.χ i) (b.q g) * SymmetricPowerDeduction.indChar (b.H j) (b.χ j) (b.q g)⁻¹) := fun g => by
    have e1 := psi_eq b rep i g
    have e2 := psi_eq b rep j g⁻¹
    rw [map_inv] at e2
    show Psi b i g * Psi b j ((g⁻¹ : Gal L) : G) = _
    rw [e1, e2, th2]
    show _ = th ι (hf n) r g * th ι (hf n) r ((g⁻¹ : Gal L) : G) * _
    ring
  have E := eul_eq b.q (b.χ i) (b.χ j) I uA uB mA mB Q (th2 ι (hf n) r) hl hE
  have C := px L _ _ (fun z : ((b.A i).ToType × (dualI (b.A j)).ToType) × Fin (Fintype.card (b.H i) * Fintype.card (b.H j)) =>
    pr0 z.1.1.1 z.1.2.1 (uA _ Multiset.coe_mem) (uB _ Multiset.coe_mem))
    (fun z : (Σ x : b.Γ, Fin (Fintype.card (MackeySubgroup (b.H i) (b.H j) x))) => Q z.1) E
  simp only [pair_pole_iff_eq_dual, hQ] at C
  rw [card_rep (fun u : (b.A i).ToType × (dualI (b.A j)).ToType => u.2.1 = dl u.1.1), card_pairs] at C
  have cr := card_sig (fun x => Fintype.card (MackeySubgroup (b.H i) (b.H j) x)) (fun x => psi (b.χ i) (b.χ j) x = 1)
  replace C : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum * (Fintype.card (b.H i) * Fintype.card (b.H j)) =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then Fintype.card (MackeySubgroup (b.H i) (b.H j) x) else 0 := C.trans (by convert cr)
  have e0 : ((b.A i).map fun x => (dualI (b.A j)).count (dl x)).sum = ipI (b.A i) (b.A j) := by
    refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
    exact Multiset.count_map_eq_count' _ _ cuspForm_dual_injective x
  rw [e0] at C
  have M := mackey_inner_indChar_eq_sum_card (b.χ i) (b.χ j)
  have C' := congrArg (Nat.cast : ℕ → ℂ) C
  push_cast at C'
  have N0 : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  apply mul_left_cancel₀ N0
  have M' : (Fintype.card (b.H i) : ℂ) * Fintype.card (b.H j) * b.ip i j =
      ∑ x : b.Γ, if psi (b.χ i) (b.χ j) x = 1 then (Fintype.card (MackeySubgroup (b.H i) (b.H j) x) : ℂ) else 0 := by
    rw [PrimeRankBrauerData.ip, Nat.card_eq_fintype_card, finsum_eq_sum_of_fintype]
    exact M
  rw [M', mul_comm, C']
end DworkFamily.F.PrimeRankBrauerDescent
end
end
