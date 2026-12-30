import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.FrobeniusMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem gal_of_sol {k K : Fld} (h : SolStep k K) : GalOver k K := by
  obtain ⟨l, -, n, -⟩ := h
  exact ⟨l, fun g hg a ha => by
    have := n.conj_mem ⟨a, Gal_anti l ha⟩ ha ⟨g, hg⟩
    exact this⟩
theorem gal_sup (L L' : Fld) : Gal (L ⊔ L') = Gal L ⊓ Gal L' := IntermediateField.fixingSubgroup_sup
theorem base (c : Cfg) : c.sys.Base := by
  have hk := c.C.eta.choose_spec.1
  obtain ⟨ξ, hξ, hs⟩ := c.C.hom
  have := Fact.mk c.pp
  have ap : ∀ a : Multiplicative (ZMod c.p), a ^ c.p = 1 := fun a => by
    show Multiplicative.ofAdd (c.p • Multiplicative.toAdd a) = 1
    simp
  have g : GalOver c.F c.M := gal_of_sol c.sol
  refine ⟨c.pp, ?_, ?_, ?_, ?_, ?_, fun w w' h e => h e.symm⟩
  · ext a
    show ((c.C.eta.choose a ^ c.p : ℂˣ) : ℂ) = 1
    rw [← map_pow, (hk _).2 ((hξ _).1 (by rw [map_pow, ap])), Units.val_one]
  · intro h
    have e : ξ ⟨c.s, c.C.mem⟩ = 1 := (hξ _).2 ((hk _).1 (DFunLike.congr_fun h _))
    rw [hs] at e
    have : (1 : ZMod c.p) = 0 := Multiplicative.ofAdd.injective e
    exact one_ne_zero this
  · intro a ha
    exact (hk _).2 (Gal_anti c.le ha)
  · exact ⟨c.M, c.sol.2.1, g, rfl⟩
  · rintro _ ⟨L, fL, gL, rfl⟩
    have := finiteIndex_gal_of_finiteDimensional L
    refine ⟨⟨fun a ha b => gL.2 b b.2 a ha⟩, inferInstance, ?_⟩
    rintro _ ⟨L', fL', gL', rfl⟩
    refine ⟨L ⊔ L', inferInstance, ⟨gL.1.trans le_sup_left, fun a ha b hb => ?_⟩, ?_⟩
    · rw [gal_sup] at hb ⊢
      exact ⟨gL.2 a ha b hb.1, gL'.2 a ha b hb.2⟩
    · ext a
      simp [RelativeGaloisSubgroup, gal_sup, Subgroup.mem_subgroupOf]
theorem res (hA : MtA) (c : Cfg) : c.sys.Res := by
  rintro y θ θ' ⟨u, Y, b, m⟩ h
  refine ⟨u, Y, b, (hA _ Y Y _ _ m).1 fun g hg => ?_⟩
  have hF : g ∈ Gal c.F := Gal_anti c.C.le hg
  have := h ⟨g, hF⟩ ((c.C.eta.choose_spec.1 _).2 hg)
  rw [show g = ((⟨g, hF⟩ : Gal c.F) : G) from rfl, extendByZero_coe₂, extendByZero_coe₂, this]
section coc
variable {Γ X : Type} [Group Γ] [MulAction Γ X]
theorem cocycle_one_eq_one (e : Coc Γ X) (x : X) : e.1 1 x = 1 := by
  have := e.cocycle_mul₂ 1 1 x
  simpa using this
theorem cocycle_smul_eq_cocycle_conj (e : Coc Γ X) (x₁ : X) (a i : Γ) (hi : i • a • x₁ = a • x₁) : e.1 i (a • x₁) = e.1 (a⁻¹ * i * a) x₁ := by
  have h1 : e.1 (a⁻¹ * i * a) x₁ = e.1 a⁻¹ (a • x₁) * e.1 i (a • x₁) * e.1 a x₁ := by
    rw [e.cocycle_mul₂, e.cocycle_mul₂, hi]
  have h2 : e.1 a⁻¹ (a • x₁) * e.1 a x₁ = 1 := by
    rw [← e.cocycle_mul₂, inv_mul_cancel, cocycle_one_eq_one]
  rw [h1, mul_right_comm, h2, one_mul]
theorem cyc_const {A : Type} (z : X → A) (g : Γ) (h : ∀ x, z (g • x) = z x) (n : ℤ) (x : X) : z (g ^ n • x) = z x := by
  have p : ∀ (m : ℕ) x, z (g ^ m • x) = z x := fun m => by
    induction m with
    | zero => simp
    | succ m ih => intro x; rw [pow_succ', mul_smul, h, ih]
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact p m x
  · have := p m (g ^ (-(m : ℤ)) • x)
    rw [← this, ← zpow_natCast, smul_smul, ← zpow_add]; simp
end coc
section loc
variable {F K : Fld} [NumberField F] [NumberField K] {X : Type} [MulAction (Gal F) X]
theorem dec_zpow (w : PrimeWithFrobenius F) {N : Fld} (fN : FiniteDimensional ℚ N) (hI : Ine w.P ⊓ Gal F ≤ Gal N) {d : G}
    (hd : d ∈ Dec w.P ⊓ Gal F) : ∃ n : ℤ, ((w.g : G) ^ n)⁻¹ * d ∈ Gal N := by
  obtain ⟨a, ha, e⟩ := WeilDeligneTheory.weil.dense (PolarisedDeformation.pt F w.P w.hP) N fN d hd
  refine ⟨-deg F w.P a, ?_⟩
  have m := mul_mem (hI (W_dec w ha)) e
  simpa [mul_assoc] using m
theorem act_zpow {M : Fld} (fM : FiniteDimensional ℚ M) (fix : ∀ a : Gal F, (a : G) ∈ Gal M → ∀ x : X, a • x = x)
    (w : PrimeWithFrobenius F) (hI : Ine w.P ⊓ Gal F ≤ Gal M) (u : Gal F) (hu : (u : G) • w.P = w.P) : ∃ n : ℤ, ∀ y : X, u • y = w.g ^ n • y := by
  obtain ⟨n, h⟩ := dec_zpow w fM hI (d := u) ⟨hu, u.2⟩
  refine ⟨n, fun y => ?_⟩
  have : ((w.g ^ n)⁻¹ * u) • y = y := fix _ (by simpa using h) y
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this
variable (hFK : F ≤ K) (x₁ : X) (hK : ∀ h : Gal F, (h : G) ∈ Gal K ↔ h • x₁ = x₁)
include hFK hK
theorem rel {Q Q' P P' : Ideal Zb} (hQ : Q.IsMaximal) (hQ' : Q'.IsMaximal) (e : (PolarisedDeformation.pt K Q hQ).v = (PolarisedDeformation.pt K Q' hQ').v)
    (a b : Gal F) (h1 : (a : G) • Q = P) (h2 : (b : G) • Q' = P') : ∃ u : Gal F, (u : G) • P = P' ∧ u • a • x₁ = b • x₁ := by
  have un : Q.under (𝓞 K) = Q'.under (𝓞 K) := congrArg (·.asIdeal) e
  have := hQ.isPrime
  have := hQ'.isPrime
  obtain ⟨s, hs, eQ⟩ := trans_primes K Q Q' un
  let S : Gal F := ⟨s, Gal_anti hFK hs⟩
  refine ⟨b * S * a⁻¹, ?_, ?_⟩
  · rw [← h1, ← h2, eQ]
    simp [mul_smul, S]
  · have : S • x₁ = x₁ := (hK S).1 hs
    simp [mul_smul, this]
theorem frob_deg {M : Fld} (fix : ∀ a : Gal F, (a : G) ∈ Gal M → ∀ x : X, a • x = x) (w : PrimeWithFrobenius F) (hI : Ine w.P ⊓ Gal F ≤ Gal M)
    (a : Gal F) (pos : 0 < MulAction.period w.g (a • x₁)) :
    ((a⁻¹ * w.g ^ MulAction.period w.g (a • x₁) * a : Gal F) : G) ∈ WW K ((a : G)⁻¹ • w.P) ∧
      deg K ((a : G)⁻¹ • w.P) ((a⁻¹ * w.g ^ MulAction.period w.g (a • x₁) * a : Gal F) : G) = -1 := by
  set f := MulAction.period w.g (a • x₁) with hf
  set Q := (a : G)⁻¹ • w.P with hQd
  have hQ : Q.IsMaximal := WeilDeligneTheory.smul_max w.hP _
  obtain ⟨eW, f', f0, -, hd, -⟩ := WeilDeligneTheory.weil.sub (PolarisedDeformation.pt F Q hQ) (PolarisedDeformation.pt K Q hQ) ⟨hFK, rfl⟩
  have eW' : WW K Q = WW F Q ⊓ Gal K := eW
  have hd' : ∀ g ∈ WW K Q, deg F Q g = f' * deg K Q g := hd
  have cj : ∀ g : G, (g ∈ WW F Q ↔ (a : G) * g * (a : G)⁻¹ ∈ WW F w.P) ∧ deg F Q g = deg F w.P ((a : G) * g * (a : G)⁻¹) := fun g => by
    have := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt F w.P w.hP) (a : G)⁻¹ g (inv_mem a.2)
    simp only [inv_inv] at this
    exact this
  let h : Gal F := a⁻¹ * w.g ^ f * a
  have hG : (h : G) ∈ Gal K := (hK h).2 (by
    simp only [h, mul_smul]
    rw [hf, MulAction.pow_period_smul]; simp)
  have ah : (a : G) * (h : G) * (a : G)⁻¹ = (w.g : G) ^ f := by
    simp [h, mul_assoc]
  have hW : (h : G) ∈ WW F Q := (cj _).1.2 (by rw [ah]; exact pow_mem w.mem f)
  have hW' : (h : G) ∈ WW K Q := eW' ▸ ⟨hW, hG⟩
  have dF : deg F Q h = -(f : ℤ) := by
    rw [(cj _).2, ah, ← zpow_natCast, deg_zpow _ w.hP w.mem, w.dg]; ring
  have e1 := hd' _ hW'
  rw [dF] at e1
  obtain ⟨p1, p2, -⟩ := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K Q hQ)
  have p1' : Phi K Q ∈ WW K Q := p1
  have p2' : deg K Q (Phi K Q) = -1 := p2
  have pW : Phi K Q ∈ WW F Q := (eW' ▸ p1' : _ ∈ WW F Q ⊓ Gal K).1
  have pG : Phi K Q ∈ Gal K := (eW' ▸ p1' : _ ∈ WW F Q ⊓ Gal K).2
  let φ : Gal F := ⟨Phi K Q, Gal_anti hFK pG⟩
  have φx : φ • x₁ = x₁ := (hK φ).1 pG
  let b : Gal F := a * φ * a⁻¹
  have bW : (b : G) ∈ WW F w.P := (cj _).1.1 pW
  have bd : deg F w.P b = -(f' : ℤ) := by
    have := (cj (Phi K Q)).2
    rw [hd' _ p1', p2'] at this
    have e : deg F w.P b = deg F w.P ((a : G) * Phi K Q * (a : G)⁻¹) := rfl
    rw [e, ← this]; ring
  have bx : b • a • x₁ = a • x₁ := by simp [b, mul_smul, φx]
  have d := W_dec w bW
  rw [bd, neg_neg, zpow_natCast] at d
  have d' : ((((w.g ^ f')⁻¹ * b : Gal F)) : G) ∈ LocalInertiaGroup F w.P := by simpa using d
  have tr : ((w.g ^ f')⁻¹ * b) • a • x₁ = a • x₁ := fix _ (hI d') _
  rw [mul_smul, bx, inv_smul_eq_iff] at tr
  have dv : f ∣ f' := MulAction.pow_smul_eq_iff_period_dvd.1 tr.symm
  have l1 : (f : ℤ) ≤ f' := by exact_mod_cast Nat.le_of_dvd f0 dv
  have l2 : (f' : ℤ) ∣ f := ⟨-deg K Q h, by linarith⟩
  have l3 : f' ∣ f := by exact_mod_cast l2
  have l4 : f' = f := Nat.dvd_antisymm l3 dv
  refine ⟨hW', ?_⟩
  rw [l4] at e1
  have : (f : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
  have e2 : (f : ℤ) * (deg K Q h + 1) = 0 := by linarith
  have := (mul_eq_zero.1 e2).resolve_left this
  linarith
theorem conj_mem_inertia_of_stabilizes {P : Ideal Zb} (a i : Gal F) (hi : (i : G) ∈ Ine P) (hx : i • a • x₁ = a • x₁) :
    ((a⁻¹ * i * a : Gal F) : G) ∈ LocalInertiaGroup K ((a : G)⁻¹ • P) := by
  refine ⟨?_, (hK _).2 (by simp [mul_smul, hx])⟩
  show ((a⁻¹ * i * a : Gal F) : G) ∈ Ine ((a : G)⁻¹ • P)
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff]
  simpa [mul_assoc] using hi
end loc
end SolubleTowers.FrobeniusMatching
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.FrobeniusMatching
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem norm_mod {K : Fld} [NumberField K] {U : Ideal Zb} (hU : U.IsMaximal) (l : ℕ) (hl : 0 < l)
    (o : ∀ p ∈ l.primeFactors, (p : Zb) ∉ U) (h : Dec U ⊓ Gal K ≤ Gal (cyc l)) :
    l ∣ Ideal.absNorm (PolarisedDeformation.pt K U hU).v.asIdeal - 1 := by
  haveI := hU
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K U
  obtain ⟨p, hp, hpU⟩ := ex_p hU
  have cop : l.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 fun d =>
    o p (Nat.mem_primeFactors.2 ⟨hp, d, hl.ne'⟩) hpU).symm
  have : NeZero (l : Qb) := ⟨by exact_mod_cast hl.ne'⟩
  have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have h1 := LocalLiftingRing.B.pow_fix hU hp hpU cop hz.pow_eq_one hφ.2
  have h2 : φ z = z := mem_Gal_cyc.1 (h (LocalLiftingRing.B.frob_loc inferInstance hU hφ)) z hz.pow_eq_one
  have e : Nat.card (𝓞 K ⧸ U.under (𝓞 K)) = Ideal.absNorm (PolarisedDeformation.pt K U hU).v.asIdeal := (Ideal.absNorm_apply _).symm
  rw [h2, e] at h1
  have hq : 1 ≤ Ideal.absNorm (PolarisedDeformation.pt K U hU).v.asIdeal :=
    Nat.pos_of_ne_zero fun e => (PolarisedDeformation.pt K U hU).v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  refine hz.dvd_of_pow_eq_one _ ?_
  refine mul_right_cancel₀ (hz.ne_zero hl.ne') ?_
  rw [← pow_succ, Nat.sub_add_cancel hq, one_mul]
  exact h1.symm
theorem nat_mem {P P' : Ideal Zb} {v : G} (e : v • P = P') {p : ℕ} (h : (p : Zb) ∈ P) : (p : Zb) ∈ P' := by
  rw [← e]
  have := Ideal.smul_mem_pointwise_smul v (p : Zb) P h
  have e2 : v • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb v) p
  rwa [e2] at this
section
variable {F M : Fld} [NumberField F] [NumberField M] {X : Type} [MulAction (Gal F) X]
theorem ex_K (fix : ∀ a : Gal F, (a : G) ∈ Gal M → ∀ x : X, a • x = x) (gM : F ≤ M) (x₁ : X) :
    ∃ K : Fld, FiniteDimensional ℚ K ∧ F ≤ K ∧ ∀ h : Gal F, (h : G) ∈ Gal K ↔ h • x₁ = x₁ := by
  obtain ⟨K, fK, e⟩ := fld_of_sub ((MulAction.stabilizer (Gal F) x₁).map (Gal F).subtype) (N := M) inferInstance
    fun g hg => ⟨⟨g, Gal_anti gM hg⟩, fix _ hg x₁, rfl⟩
  have l1 : Gal K ≤ Gal F := e.trans_le (Subgroup.map_subtype_le _)
  refine ⟨K, fK, fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (l1 hg) x hx, fun h => ?_⟩
  rw [e]
  simp
variable {K : Fld} [NumberField K] (hFK : F ≤ K) (x₁ : X) (hK : ∀ h : Gal F, (h : G) ∈ Gal K ↔ h • x₁ = x₁)
include hFK hK
theorem good {t : X → Gal F} (ht : ∀ x, t x • x₁ = x) (pos : ∀ (g : Gal F) (x : X), 0 < MulAction.period g x)
    (fix : ∀ a : Gal F, (a : G) ∈ Gal M → ∀ x : X, a • x = x) (w : PrimeWithFrobenius F) (hI : Ine w.P ⊓ Gal F ≤ Gal M)
    (χ' : Gal K →* ℂˣ) (e : Coc (Gal F) X) (he : ∀ (h : Gal F) (m : (h : G) ∈ Gal K), e.1 h x₁ = χ' ⟨h, m⟩) (z : X → ℂˣ)
    (hw : ∀ x, ∀ g : Gal K, (g : G) ∈ WW K ((t x : G)⁻¹ • w.P) → χ' g = z x ^ (-deg K ((t x : G)⁻¹ • w.P) g)) :
    (∀ i : Gal F, (i : G) ∈ Ine w.P → ∀ x, e.1 i x = 1) ∧ ∀ x, e.1 (w.g ^ MulAction.period w.g x) x = z x := by
  constructor
  · intro i hi x
    have hgi : (i : G) ∈ Gal M := hI ⟨hi, i.2⟩
    have hx := fix i hgi (t x • x₁)
    have c := cocycle_smul_eq_cocycle_conj e x₁ (t x) i hx
    rw [ht] at c
    have m := conj_mem_inertia_of_stabilizes hFK x₁ hK (t x) i hi hx
    have mG : (((t x)⁻¹ * i * t x : Gal F) : G) ∈ Gal K := m.2
    have hQ : ((t x : G)⁻¹ • w.P).IsMaximal := WeilDeligneTheory.smul_max w.hP _
    have k : χ' ⟨_, mG⟩ = z x ^ (-deg K ((t x : G)⁻¹ • w.P) (((t x)⁻¹ * i * t x : Gal F) : G)) :=
      hw x ⟨_, mG⟩ (II_le_WW_of_isMaximal (F := K) ((t x : G)⁻¹ • w.P) hQ m)
    have d : deg K ((t x : G)⁻¹ • w.P) (((t x)⁻¹ * i * t x : Gal F) : G) = 0 := deg_eq_zero_of_mem_inertia (F := K) ((t x : G)⁻¹ • w.P) hQ m
    rw [d, neg_zero, zpow_zero] at k
    exact c.trans ((he _ mG).trans k)
  · intro x
    obtain ⟨m1, m2⟩ := frob_deg hFK x₁ hK fix w hI (t x) (pos _ _)
    rw [ht] at m1 m2
    have c := cocycle_smul_eq_cocycle_conj e x₁ (t x) (w.g ^ MulAction.period w.g x) (by rw [ht]; exact MulAction.pow_period_smul _ _)
    rw [ht] at c
    have m3 : ((t x)⁻¹ * w.g ^ MulAction.period w.g x * t x : Gal F).1 ∈ Gal K :=
      (hK _).2 (by simp only [mul_smul, ht, MulAction.pow_period_smul, inv_smul_eq_iff])
    have k : χ' ⟨_, m3⟩ = z x ^ (-deg K ((t x : G)⁻¹ • w.P) (((t x)⁻¹ * w.g ^ MulAction.period w.g x * t x : Gal F) : G)) :=
      hw x ⟨_, m3⟩ m1
    rw [m2, neg_neg, zpow_one] at k
    exact c.trans ((he _ m3).trans k)
end
section
variable {F M L : Fld} [NumberField F] [NumberField M] {X : Type} [MulAction (Gal F) X] [Finite X]
theorem mkG (hX : GaloisCharactersWithGivenValues) (hE : Eig) (fL : FiniteDimensional ℚ L) (gM : GalOver F M) (gL : GalOver F L)
    (fix : ∀ a : Gal F, (a : G) ∈ Gal M → ∀ x : X, a • x = x) (tr : Trs X (⊤ : Subgroup (Gal F))) (w w₀ : PrimeWithFrobenius F)
    (z z₀ : X → ℂˣ) (l : ℕ) (i1 : Ine w.P ⊓ Gal F ≤ Gal M) (i2 : Ine w₀.P ⊓ Gal F ≤ Gal M)
    (ne : w.v ≠ w₀.v ∨ (w = w₀ ∧ z = z₀)) (f1 : ∀ x, IsOfFinOrder (z x) ∧ z (w.g • x) = z x)
    (f2 : ∀ x, IsOfFinOrder (z₀ x) ∧ z₀ (w₀.g • x) = z₀ x) (l0 : 0 < l) :
    ∃ e : Coc (Gal F) X, (∃ L' : Fld, FiniteDimensional ℚ L' ∧ GalOver F L' ∧ e.Kill (RelativeGaloisSubgroup F L')) ∧
      (∀ i : Gal F, (i : G) ∈ Ine w.P → ∀ x, e.1 i x = 1) ∧ (∀ i : Gal F, (i : G) ∈ Ine w₀.P → ∀ x, e.1 i x = 1) ∧
      (∀ x, e.1 (w.g ^ MulAction.period w.g x) x = z x) ∧ (∀ x, e.1 (w₀.g ^ MulAction.period w₀.g x) x = z₀ x) ∧
      ∃ i ∈ RelativeGaloisSubgroup F L ⊓ RelativeGaloisSubgroup F M, ∃ x₀, orderOf (e.1 i x₀) = l ∧ ∀ x ≠ x₀, e.1 i x = 1 := by
  obtain ⟨⟨x₁⟩, trs⟩ := id tr
  have ext : ∀ x : X, ∃ a : Gal F, a • x₁ = x := fun x => by
    obtain ⟨h, -, e⟩ := trs x₁ x
    exact ⟨h, e⟩
  choose t ht using ext
  obtain ⟨K, fK, hFK, hK⟩ := ex_K fix gM.1 x₁
  have : NumberField K := { to_finiteDimensional := fK }
  have pos : ∀ (g : Gal F) (x : X), 0 < MulAction.period g x := fun g x => ((hE.2 (Gal F) X 1 g).2.1 x).1
  have fc := fd_cyc l0
  obtain ⟨L', hle, fL', nL'⟩ := exists_finite_normal_extension_ge (F ⊔ L ⊔ M ⊔ cyc l) inferInstance
  have lF : F ≤ L' := (le_sup_left.trans (le_sup_left.trans le_sup_left)).trans hle
  have lL : L ≤ L' := (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans hle
  have lM : M ≤ L' := (le_sup_right.trans le_sup_left).trans hle
  have lc : cyc l ≤ L' := le_sup_right.trans hle
  have gL' : GalOver F L' := ⟨lF, fun a _ b hb => normal_conj nL' a hb⟩
  obtain ⟨p, hp, hpw⟩ := ex_p w.hP
  obtain ⟨p₀, hp₀, hpw₀⟩ := ex_p w₀.hP
  obtain ⟨U, hU, oU, iU, φ, fφ, eφ⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ F L' fL' gL' 1 (one_mem _) (insert p (insert p₀ l.primeFactors))
    (fun q hq => by
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hp
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact hp₀
      exact Nat.prime_of_mem_primeFactors hq)
  have φL : φ ∈ Gal L' := by simpa using eφ
  have φW : φ ∈ WW F U := Subgroup.subset_closure fφ
  have φd : deg F U φ = 1 := ((WeilDeligneTheory.weil.ker (PolarisedDeformation.pt F U hU) φ φW).2).2 fφ
  let wU : PrimeWithFrobenius F := ⟨U, hU, ⟨φ⁻¹, inv_mem (W_le U hU φW)⟩, inv_mem φW, by
    have := deg_zpow (F := F) U hU φW (-1)
    simpa [φd] using this⟩
  have decU : Dec U ⊓ Gal F ≤ Gal L' := fun d hd => by
    obtain ⟨n, h⟩ := dec_zpow wU fL' iU hd
    have m := mul_mem (zpow_mem (inv_mem φL) n) h
    simpa [wU] using m
  have dv := norm_mod (K := K) hU l l0 (fun q hq => oU q (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq)))
    (fun d hd => Gal_anti lc (decU ⟨hd.1, Gal_anti hFK hd.2⟩))
  obtain ⟨q, hq⟩ : ∃ q : ∀ P : Ideal Zb, P.IsMaximal → X → AutomorphicTensorProduct.Pl K,
    ∀ P hP x, q P hP x = (PolarisedDeformation.pt K ((t x : G)⁻¹ • P) (WeilDeligneTheory.smul_max hP _)).v := ⟨_, fun _ _ _ => rfl⟩
  have same : ∀ {P P' : Ideal Zb} {hP : P.IsMaximal} {hP' : P'.IsMaximal} (x x' : X), q P hP x = q P' hP' x' →
      ∃ v : Gal F, (v : G) • P = P' ∧ v • x = x' := fun {P P' hP hP'} x x' e => by
    rw [hq, hq] at e
    have := rel hFK x₁ hK _ _ e (t x) (t x') (smul_inv_smul _ _) (smul_inv_smul _ _)
    rwa [ht, ht] at this
  have sameU : ∀ {P : Ideal Zb} {hP : P.IsMaximal} (x : X), q P hP x = (PolarisedDeformation.pt K U hU).v →
      ∃ v : Gal F, (v : G) • P = U ∧ v • x = x₁ := fun {P hP} x e => by
    rw [hq] at e
    have := rel hFK x₁ hK _ _ e (t x) 1 (smul_inv_smul _ _) (one_smul _ _)
    rwa [ht, one_smul] at this
  have nU : ∀ {P : Ideal Zb} (v : G), (p : Zb) ∈ P ∨ (p₀ : Zb) ∈ P → v • P ≠ U := fun {P} v h e => by
    rcases h with h | h
    · exact oU p (Finset.mem_insert_self _ _) (nat_mem e h)
    · exact oU p₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (nat_mem e h)
  have nwU : ∀ x x', q w.P w.hP x ≠ q U hU x' := fun x x' e => by
    obtain ⟨v, ev, -⟩ := same x x' e
    exact nU _ (.inl hpw) ev
  have nw₀U : ∀ x x', q w₀.P w₀.hP x ≠ q U hU x' := fun x x' e => by
    obtain ⟨v, ev, -⟩ := same x x' e
    exact nU _ (.inr hpw₀) ev
  have cyc1 : ∀ (w' : PrimeWithFrobenius F) (z' : X → ℂˣ), Ine w'.P ⊓ Gal F ≤ Gal M → (∀ x, z' (w'.g • x) = z' x) → ∀ x x',
      q w'.P w'.hP x = q w'.P w'.hP x' → z' x' = z' x := fun w' z' i h x x' e => by
    obtain ⟨v, ev, ex⟩ := same x x' e
    obtain ⟨n, hn⟩ := act_zpow (X := X) inferInstance fix w' i v ev
    rw [← ex, hn]
    exact cyc_const z' w'.g h n x
  obtain ⟨zt, zt1, zt2, zt3, ztf⟩ : ∃ zt : AutomorphicTensorProduct.Pl K → ℂˣ, (∀ x, zt (q w.P w.hP x) = z x) ∧ (∀ x, zt (q w₀.P w₀.hP x) = z₀ x) ∧
      (∀ x, zt (q U hU x) = 1) ∧ ∀ v, IsOfFinOrder (zt v) := by
    refine ⟨fun v => if h : ∃ x, q w.P w.hP x = v then z h.choose else if h : ∃ x, q w₀.P w₀.hP x = v then z₀ h.choose else 1,
      ?_, ?_, ?_, ?_⟩
    · intro x
      have h : ∃ x', q w.P w.hP x' = q w.P w.hP x := ⟨x, rfl⟩
      dsimp only
      rw [dif_pos h]
      exact cyc1 w z i1 (fun x => (f1 x).2) x h.choose h.choose_spec.symm
    · intro x
      rcases ne with ne | ⟨e1, e2⟩
      · have n1 : ¬ ∃ x', q w.P w.hP x' = q w₀.P w₀.hP x := fun ⟨x', e⟩ => by
          obtain ⟨v, ev, -⟩ := same x' x e
          exact ne (IsDedekindDomain.HeightOneSpectrum.ext (Same.under ⟨v, v.2, ev.symm⟩))
        have h : ∃ x', q w₀.P w₀.hP x' = q w₀.P w₀.hP x := ⟨x, rfl⟩
        dsimp only
        rw [dif_neg n1, dif_pos h]
        exact cyc1 w₀ z₀ i2 (fun x => (f2 x).2) x h.choose h.choose_spec.symm
      · have e3 : q w.P w.hP x = q w₀.P w₀.hP x := by rw [e1]
        have h : ∃ x', q w.P w.hP x' = q w₀.P w₀.hP x := ⟨x, e3⟩
        dsimp only
        rw [dif_pos h, ← e2]
        exact cyc1 w z i1 (fun x => (f1 x).2) x h.choose (e3.trans h.choose_spec.symm)
    · intro x
      have n1 : ¬ ∃ x', q w.P w.hP x' = q U hU x := fun ⟨x', e⟩ => nwU _ _ e
      have n2 : ¬ ∃ x', q w₀.P w₀.hP x' = q U hU x := fun ⟨x', e⟩ => nw₀U _ _ e
      dsimp only
      rw [dif_neg n1, dif_neg n2]
    · intro v
      dsimp only
      split_ifs with a b
      · exact (f1 _).1
      · exact (f2 _).1
      · exact isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, by simp⟩
  have hS : (Set.range (q w.P w.hP) ∪ Set.range (q w₀.P w₀.hP) ∪ (q U hU '' {x | x ≠ x₁})).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.toFinite _)
  have mT1 : ∀ x, q w.P w.hP x ∈ hS.toFinset := fun x => hS.mem_toFinset.2 (.inl (.inl ⟨x, rfl⟩))
  have mT2 : ∀ x, q w₀.P w₀.hP x ∈ hS.toFinset := fun x => hS.mem_toFinset.2 (.inl (.inr ⟨x, rfl⟩))
  have mT3 : ∀ x, x ≠ x₁ → q U hU x ∈ hS.toFinset := fun x h => hS.mem_toFinset.2 (.inr ⟨x, h, rfl⟩)
  have uT : (PolarisedDeformation.pt K U hU).v ∉ hS.toFinset := fun m => by
    rcases hS.mem_toFinset.1 m with (⟨x, e⟩ | ⟨x, e⟩) | ⟨x, hx, e⟩
    · obtain ⟨v, ev, -⟩ := sameU x e
      exact nU _ (.inl hpw) ev
    · obtain ⟨v, ev, -⟩ := sameU x e
      exact nU _ (.inr hpw₀) ev
    · obtain ⟨v, ev, ex⟩ := sameU x e
      have : (v : G) ∈ Gal M := Gal_anti lM (decU ⟨ev, v.2⟩)
      exact hx ((fix v this x).symm.trans ex)
  obtain ⟨χ', fl, -, c1, c2⟩ := hX K hS.toFinset zt (PolarisedDeformation.pt K U hU).v l (fun v _ => ztf v) uT l0 dv
  let ψ : MulAction.stabilizer (Gal F) x₁ →* ℂˣ :=
    χ'.comp (MonoidHom.mk' (fun h => (⟨h.1.1, (hK h.1).2 h.2⟩ : Gal K)) fun a b => rfl)
  obtain ⟨e, e1, e2⟩ := (hE.2 (Gal F) X 1 1).2.2.2.2.2.2 x₁ ψ tr
  have he : ∀ (h : Gal F) (m : (h : G) ∈ Gal K), e.1 h x₁ = χ' ⟨h, m⟩ := fun h m => e1 ⟨h, (hK h).1 m⟩
  obtain ⟨N₀, fN₀, hN₀⟩ := fl
  obtain ⟨L₂, hle₂, fL₂, nL₂⟩ := exists_finite_normal_extension_ge (F ⊔ M ⊔ N₀) inferInstance
  have lF₂ : F ≤ L₂ := (le_sup_left.trans le_sup_left).trans hle₂
  have lM₂ : M ≤ L₂ := (le_sup_right.trans le_sup_left).trans hle₂
  have lN₂ : N₀ ≤ L₂ := le_sup_right.trans hle₂
  have gL₂ : GalOver F L₂ := ⟨lF₂, fun a _ b hb => normal_conj nL₂ a hb⟩
  have kill : e.Kill (RelativeGaloisSubgroup F L₂) := e2 _ ⟨fun a ha b => gL₂.2 b b.2 a ha⟩ fun n hn => by
    have hm : (n : G) ∈ Gal M := Gal_anti lM₂ hn
    have st : n ∈ MulAction.stabilizer (Gal F) x₁ := fix n hm x₁
    exact ⟨st, hN₀ ⟨n, (hK n).2 st⟩ (Gal_anti lN₂ hn)⟩
  have g1 := good hFK x₁ hK ht pos fix w i1 χ' e he z fun x g hg => by
    have := c1 _ (WeilDeligneTheory.smul_max w.hP _) (by rw [← hq _ w.hP x]; exact mT1 x) g hg
    rwa [← hq _ w.hP x, zt1] at this
  have g2 := good hFK x₁ hK ht pos fix w₀ i2 χ' e he z₀ fun x g hg => by
    have := c1 _ (WeilDeligneTheory.smul_max w₀.hP _) (by rw [← hq _ w₀.hP x]; exact mT2 x) g hg
    rwa [← hq _ w₀.hP x, zt2] at this
  obtain ⟨i, ii, oi⟩ := c2 U hU rfl
  let iF : Gal F := ⟨i, Gal_anti hFK i.2⟩
  have iL : (iF : G) ∈ Gal L' := iU ⟨ii, iF.2⟩
  refine ⟨e, ⟨L₂, fL₂, gL₂, kill⟩, g1.1, g2.1, g1.2, g2.2, iF, ⟨Gal_anti lL iL, Gal_anti lM iL⟩, x₁, ?_, fun x hx => ?_⟩
  · rw [he iF i.2]
    exact oi
  · have fx := fix iF (Gal_anti lM iL) (t x • x₁)
    have c := cocycle_smul_eq_cocycle_conj e x₁ (t x) iF fx
    rw [ht] at c
    have m := conj_mem_inertia_of_stabilizes hFK x₁ hK (t x) iF ii fx
    have mG : (((t x)⁻¹ * iF * t x : Gal F) : G) ∈ Gal K := m.2
    have hQ : ((t x : G)⁻¹ • U).IsMaximal := WeilDeligneTheory.smul_max hU _
    have k := c1 _ hQ (by rw [← hq _ hU x]; exact mT3 x hx) ⟨_, mG⟩ (II_le_WW_of_isMaximal (F := K) ((t x : G)⁻¹ • U) hQ m)
    rw [← hq _ hU x, zt3, one_zpow] at k
    exact c.trans ((he _ mG).trans k)
end
theorem mk (hX : GaloisCharactersWithGivenValues) (hE : Eig) (c : Cfg) : c.sys.MarkedCharactersExist := by
  intro X _ fX fix tr N hN w w₀ z z₀ l h1 h2 h3 h4 h5 l0
  obtain ⟨L, fL, gL, rfl⟩ := hN
  have i1 : ∀ w' : PrimeWithFrobenius c.F, c.sys.In w' ≤ c.sys.A → Ine w'.P ⊓ Gal c.F ≤ Gal c.M := fun w' h g hg =>
    h (show (⟨g, hg.2⟩ : Gal c.F) ∈ (Ine w'.P).subgroupOf _ from hg.1)
  obtain ⟨e, ⟨L₂, f₂, g₂, k⟩, k1, k2, v1, v2, r⟩ := mkG (M := c.M) hX hE fL (gal_of_sol c.sol) gL
    (fun a ha x => fix a ha x) tr w w₀ z z₀ l (i1 w h1) (i1 w₀ h2) h3 h4 h5 l0
  have kl : ∀ w' : PrimeWithFrobenius c.F, c.sys.In w' ≤ c.sys.A → (∀ i : Gal c.F, (i : G) ∈ Ine w'.P → ∀ x, e.1 i x = 1) → e.Kill (c.sys.In w') :=
    fun w' h k n hn x => ⟨fix n (h hn) x, k n hn x⟩
  exact ⟨e, ⟨fX, fix, _, ⟨L₂, f₂, g₂, rfl⟩, k⟩, ⟨h1, kl w h1 k1⟩, ⟨h2, kl w₀ h2 k2⟩, v1, v2, r⟩
end SolubleTowers.FrobeniusMatching
end
end
section
noncomputable section
namespace SolubleTowers
theorem axB (hX : GaloisCharactersWithGivenValues) (hE : Eig) (hA : MtA) : AxB := fun c => ⟨FrobeniusMatching.base c, FrobeniusMatching.res hA c, FrobeniusMatching.mk hX hE c⟩
theorem mtE : MtE := FrobeniusMatching.mtE
end SolubleTowers
end
end
