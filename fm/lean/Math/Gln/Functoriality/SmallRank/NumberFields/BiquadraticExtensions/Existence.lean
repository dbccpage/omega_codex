import Gln.Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.CMFields.QuadraticSteps
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.V4
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

theorem ex_q (T n : ℕ) (hT : 0 < T) : ∃ q t : ℕ, n < q ∧ q.Prime ∧ q + 1 = 4 * t ∧ T ∣ t ∧ 0 < t ∧ q % 8 = 7 := by
  have : NeZero (8 * T) := ⟨by omega⟩
  obtain ⟨q, hn, hp, e⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 8 * T) (a := -1) (isUnit_one.neg) n
  have h0 : ((q + 1 : ℕ) : ZMod (8 * T)) = 0 := by rw [Nat.cast_add, e]; simp
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h0
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  refine ⟨q, 2 * T * m, hn, hp, by rw [hm]; ring, ⟨2 * m, by ring⟩, by positivity, ?_⟩
  have : q + 1 = 8 * (T * m) := by rw [hm]; ring
  omega

theorem ex_P {q : ℕ} (hp : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have hm : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible)
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

variable {t q T : ℕ} {X : Zb} {P : Ideal Zb} {g : G}

theorem one_notMem [P.IsMaximal] : (1 : Zb) ∉ P := fun h =>
  Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).2 h)

theorem nat_dvd_mem {a b : ℕ} (h : a ∣ b) (ha : (a : Zb) ∈ P) : (b : Zb) ∈ P := by
  obtain ⟨c, rfl⟩ := h
  push_cast; exact P.mul_mem_right _ ha

theorem q_notMem [P.IsMaximal] (hq : q + 1 = 4 * t) (hT : T ∣ t) (hP : (T : Zb) ∈ P) : (q : Zb) ∉ P := fun h => by
  have ht := nat_dvd_mem hT hP
  have e : (q : Zb) + 1 = 4 * t := by exact_mod_cast hq
  exact one_notMem (P := P) (by
    have : (1 : Zb) = 4 * t - q := by linear_combination e
    rw [this]; exact P.sub_mem (P.mul_mem_left _ ht) h)

theorem two_notMem [P.IsMaximal] {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) (h1 : (a : Zb) ∈ P) :
    (b : Zb) ∉ P := fun h2 => by
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes ha hb).2 hab)
  have e' : (u : Zb) * a + v * b = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact one_notMem (P := P) (e' ▸ P.add_mem (P.mul_mem_left _ h1) (P.mul_mem_left _ h2))

theorem ne_half (hX : X ^ 2 - X + (t : Zb) = 0) : 1 - X ≠ X := fun e => by
  have : ((4 * t : ℕ) : Zb) = ((1 : ℕ) : Zb) := by
    push_cast
    linear_combination 4 * hX - (1 - 2 * X) * e
  have := Nat.cast_injective this
  omega

section
variable {k k' : Fld} [NumberField k] [NumberField k']

theorem natCast_mem_of_mem_under (h : k ≤ k') {w : AutomorphicTensorProduct.Pl k'} {T : ℕ} (hT : (T : 𝓞 k) ∈ (AutomorphicTensorProduct.und h w).asIdeal) : (T : 𝓞 k') ∈ w.asIdeal := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have e := (AutomorphicTensorProduct.placeBelow_eq_iff₃ h w (AutomorphicTensorProduct.und h w)).1 rfl
  rw [← e, Ideal.mem_comap, map_natCast] at hT
  exact hT

theorem spl_of (h : k ≤ k') (hG : Gal k ⊓ Gal (RootQuadraticField X) ≤ Gal k') (hX : X ^ 2 - X + (t : Zb) = 0) (hT : T ∣ t) (v : AutomorphicTensorProduct.Pl k)
    (hv : (T : 𝓞 k) ∈ v.asIdeal) : AutomorphicTensorProduct.SplitIn h v := by
  refine (BaseChangeAndInduction.Q.splitIn_iff h v).2 fun P hP e g hg => hG ⟨hg.2, mem_gal_rootQuadraticField_iff.2 (dec_fix hX (nat_dvd_mem hT ?_) hg.1)⟩
  rw [← e] at hv
  exact (nat_mem_under k P T).1 hv

theorem not_unr {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) (hG : Gal k' ≤ Gal (RootQuadraticField X)) [P.IsMaximal]
    (h1 : g ∈ Ine P) (h2 : g ∈ Gal k) (h3 : g ∉ Gal (RootQuadraticField X)) : ¬ η.Unr (placeUnderMaximalIdeal₃ k P) := fun h =>
  h3 (hG (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C.le ((unr_iff C _).1 h) rfl ⟨h1, h2⟩))

theorem unr_of {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' 2 s σ η) (hG : Gal k ⊓ Gal (RootQuadraticField X) ≤ Gal k')
    (hX : X ^ 2 - X + (t : Zb) = 0) (hq : q + 1 = 4 * t) (v : AutomorphicTensorProduct.Pl k)
    (hv : ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 k) = v.asIdeal → (q : Zb) ∉ P) : η.Unr v :=
  (unr_iff C v).2 (unrIn_of C.le v fun P hP e g hg => hG ⟨hg.2, mem_gal_rootQuadraticField_iff.2 (inertia_smul_root_eq hX hq (hv P hP e) hg.1)⟩)

theorem moves [IsCMField k] {Fp : Fld} (h : Plus Fp k) {c : G} (hc : IsCx c) (hX : X ^ 2 - X + (t : Zb) = 0) (ht : 0 < t)
    (hk : (X : Qb) ∈ k) (hg : g ∈ Gal Fp) (hn : g ∉ Gal k) : g • X ≠ X := fun e => by
  have a := mem_Gal.1 (P.two h hc hg hn) _ hk
  have b : (g * c) • X = X := NumberField.RingOfIntegers.ext a
  rw [mul_smul, complexConj_smul_root hX ht hc, smul_sub, smul_one, e] at b
  exact ne_half hX b
end

end TotallyRealFunctoriality.V4
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.V4
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

variable {t q : ℕ} {X : Zb}

theorem sq_y (hX : X ^ 2 - X + (t : Zb) = 0) (hq : q + 1 = 4 * t) : (2 * (X : Qb) - 1) ^ 2 = -(q : Qb) := by
  have hx : (X : Qb) ^ 2 - X + (t : Qb) = 0 := by simpa using congrArg (fun y : Zb => (y : Qb)) hX
  have e : (q : Qb) + 1 = 4 * t := by exact_mod_cast hq
  linear_combination 4 * hx + e

theorem not_sq {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) : ¬ IsSquare (a * b) := by
  rintro ⟨r, hr⟩
  have sf : Squarefree (a * b) :=
    (Nat.squarefree_mul ((Nat.coprime_primes ha hb).2 hab)).2 ⟨ha.prime.squarefree, hb.prime.squarefree⟩
  have : r = 1 := Nat.isUnit_iff.1 (sf r (hr ▸ dvd_rfl))
  subst this
  have : a ∣ 1 := ⟨b, by rw [hr]⟩
  exact ha.one_lt.ne' (Nat.dvd_one.1 this)

theorem eta_sq {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
    (C : CycExt k k' 2 s σ η) (a) : η.χ a ^ 2 = 1 :=
  Units.ext (by simpa using BaseChangeAndInduction.TwistActionPoleCount.eta_pow AutomorphicTensorProduct.places C Nat.prime_two a)

theorem complexConj_notMem_gal_rootQuadraticField {c : G} (hc : IsCx c) (hX : X ^ 2 - X + (t : Zb) = 0) (ht : 0 < t) : c ∉ Gal (RootQuadraticField X) := fun m =>
  ne_half hX ((complexConj_smul_root hX ht hc).symm.trans (mem_gal_rootQuadraticField_iff.1 m))

theorem build (F : Fld) [NumberField F] (B : Finset (AutomorphicTensorProduct.Pl F)) (hF : IsTotallyRealOrCM₂ F) (T : ℕ)
    (hTA : ∀ P : Ideal Zb, P.IsMaximal → (T : Zb) ∉ P → Ine P ≤ Gal F)
    (hTB : ∀ v ∈ B, (T : 𝓞 F) ∈ v.asIdeal) {q₁ t₁ q₂ t₂ : ℕ} {X₁ X₂ : Zb}
    (h₁ : X₁ ^ 2 - X₁ + (t₁ : Zb) = 0) (h₂ : X₂ ^ 2 - X₂ + (t₂ : Zb) = 0) (e₁ : q₁ + 1 = 4 * t₁) (e₂ : q₂ + 1 = 4 * t₂)
    (p₁ : q₁.Prime) (p₂ : q₂.Prime) (d₁ : T ∣ t₁) (d₂ : T ∣ t₂) (z₁ : 0 < t₁) (z₂ : 0 < t₂) (m₁ : q₁ % 8 = 7)
    (hne : q₁ ≠ q₂) : ∃ Q : QuadraticTowerSquare F, Q.Spl B ∧ Pair B Q.χ₁ Q.χ₂ := by
  obtain ⟨P₁, hP₁, a₁⟩ := ex_P p₁
  obtain ⟨P₂, hP₂, a₂⟩ := ex_P p₂
  have b₁ : (T : Zb) ∉ P₁ := fun h => q_notMem e₁ d₁ h a₁
  have b₂ : (T : Zb) ∉ P₂ := fun h => q_notMem e₂ d₂ h a₂
  obtain ⟨g₁, i₁, n₁⟩ := exists_mem_Ine_not_mem_Gal_Qf h₁ e₁ p₁ a₁
  obtain ⟨g₂, i₂, n₂⟩ := exists_mem_Ine_not_mem_Gal_Qf h₂ e₂ p₂ a₂
  have f₁ : g₁ ∈ Gal F := hTA P₁ hP₁ b₁ i₁
  have f₂ : g₂ ∈ Gal F := hTA P₂ hP₂ b₂ i₂
  have r₂ : g₂ ∈ Gal (RootQuadraticField X₁) := mem_gal_rootQuadraticField_iff.2 (inertia_smul_root_eq h₁ e₁ (two_notMem p₂ p₁ hne.symm a₂) i₂)
  obtain ⟨E, hE⟩ : ∃ E : Fld, E = F ⊔ RootQuadraticField X₁ := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Fld, L = F ⊔ RootQuadraticField X₂ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fld, k = E ⊔ RootQuadraticField X₂ := ⟨_, rfl⟩
  have fE : FiniteDimensional ℚ E := hE ▸ inferInstance
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have fk : FiniteDimensional ℚ k := hk ▸ inferInstance
  have nE := nf E
  have nL := nf L
  have nk := nf k
  have lE : F ≤ E := hE ▸ le_sup_left
  have lL : F ≤ L := hL ▸ le_sup_left
  have lk : E ≤ k := hk ▸ le_sup_left
  have GE : Gal E = Gal F ⊓ Gal (RootQuadraticField X₁) := by rw [hE, Gal_sup]
  have G₂ : Gal L = Gal F ⊓ Gal (RootQuadraticField X₂) := by rw [hL, Gal_sup]
  have Gk : Gal k = Gal E ⊓ Gal (RootQuadraticField X₂) := by rw [hk, Gal_sup]
  have i1 : (Gal E).relIndex (Gal F) = 2 := by
    rw [GE, Subgroup.inf_relIndex_left]; exact relIndex_gal_rootQuadraticField_eq_two h₁ f₁ n₁
  have i2 : (Gal L).relIndex (Gal F) = 2 := by
    rw [G₂, Subgroup.inf_relIndex_left]; exact relIndex_gal_rootQuadraticField_eq_two h₂ f₂ n₂
  obtain ⟨s₁, σ₁, χ₁, C₁⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) lE i1
  obtain ⟨s', σ', χ₂, C'⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) lL i2
  have hkL : Gal k = Gal L ⊓ Gal E := by
    rw [Gk, G₂, GE]; ext g; simp only [Subgroup.mem_inf]; tauto
  obtain ⟨τ, C₂⟩ := exists_cycExt_two_of_disjoint (L := k) C' C₁ hkL lk (t := g₂) (by rw [GE]; exact ⟨f₂, r₂⟩)
    (fun m => n₂ (by rw [G₂] at m; exact m.2))
  obtain ⟨c, hc⟩ := exists_complexConjugation₂
  have gE : Good E := hE ▸ (good_F F hF).sup (good_Q h₁ z₁)
  have gk : Good k := hk ▸ gE.sup (good_Q h₂ z₂)
  have GE₁ : Gal E ≤ Gal (RootQuadraticField X₁) := by rw [GE]; exact inf_le_right
  have cE : IsCMField E := cm_of_good E gE hc fun m => complexConj_notMem_gal_rootQuadraticField hc h₁ z₁ (GE₁ m)
  have ck : IsCMField k := cm_of_good k gk hc fun m => complexConj_notMem_gal_rootQuadraticField hc h₂ z₂ (by rw [Gk] at m; exact m.2)
  have x₁ : (X₁ : Qb) ∈ k := lk (hE ▸ (le_sup_right : RootQuadraticField X₁ ≤ F ⊔ RootQuadraticField X₁) root_mem_rootQuadraticField)
  have x₂ : (X₂ : Qb) ∈ k := hk ▸ (le_sup_right : RootQuadraticField X₂ ≤ E ⊔ RootQuadraticField X₂) root_mem_rootQuadraticField
  obtain ⟨Fp, hFp⟩ := ex_plus (k := k) inferInstance (Or.inr ck)
  have unr : AutomorphicTensorProduct.IsUnramifiedCMField k := (BaseChangeAndInduction.Q.unramifiedCM_iff_inertia_le hFp).2 fun P hP g hg => by
    by_contra gk
    by_cases a : (q₁ : Zb) ∈ P
    · exact moves hFp hc h₂ z₂ x₂ hg.2 gk (inertia_smul_root_eq h₂ e₂ (two_notMem p₁ p₂ hne a) hg.1)
    · exact moves hFp hc h₁ z₁ x₁ hg.2 gk (inertia_smul_root_eq h₁ e₁ a hg.1)
  have y₁ : 2 * (X₁ : Qb) - 1 ∈ k := sub_mem (mul_mem (ofNat_mem k 2) x₁) (one_mem k)
  have y₂ : 2 * (X₂ : Qb) - 1 ∈ k := sub_mem (mul_mem (ofNat_mem k 2) x₂) (one_mem k)
  have base : AutomorphicTensorProduct.Base k := ⟨unr, IntermediateField.adjoin ℚ {2 * (X₁ : Qb) - 1},
    ⟨q₁, _, p₁.pos, sq_y h₁ e₁, rfl⟩, IntermediateField.adjoin_simple_le_iff.2 y₁,
    ⟨q₁ * q₂, (2 * (X₁ : Qb) - 1) * (2 * (X₂ : Qb) - 1), not_sq p₁ p₂ hne, mul_mem y₁ y₂, by
      rw [mul_pow, sq_y h₁ e₁, sq_y h₂ e₂]; push_cast; ring⟩,
    q₁, _, m₁, IntermediateField.mem_adjoin_simple_self ℚ _, sq_y h₁ e₁⟩
  refine ⟨{ E := E, k := k, nE := nE, nk := nk, cE := cE, ck := ck, s₁ := s₁, σ₁ := σ₁, χ₁ := χ₁, χ₂ := χ₂, C₁ := C₁,
            s₂ := g₂, σ₂ := τ, C₂ := C₂, base := base }, fun v hv => ⟨?_, fun w hw => ?_, fun x hx => ?_⟩,
    fun a => ⟨eta_sq C₁ a, eta_sq C' a⟩, fun v hv => ⟨?_, ?_⟩, placeUnderMaximalIdeal₃ F P₁, ?_, placeUnderMaximalIdeal₃ F P₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact spl_of C₁.le (GE.ge) h₁ d₁ v (hTB v hv)
  · exact spl_of C₂.le (Gk.ge) h₂ d₂ w (natCast_mem_of_mem_under C₁.le (hw ▸ hTB v hv))
  · have hT' : (T : 𝓞 k) ∈ x.asIdeal := natCast_mem_of_mem_under _ (hx ▸ hTB v hv)
    obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over k x
    haveI := hP
    refine (BaseChangeAndInduction.Q.split_iff hFp hc x e).2 fun g hg => ?_
    by_contra gk
    exact moves hFp hc h₁ z₁ x₁ hg.2 gk (dec_fix h₁ (nat_dvd_mem d₁ ((nat_mem_under k P T).1 (e ▸ hT'))) hg.1)
  · exact (triv_iff C₁ v).2 (spl_of C₁.le (GE.ge) h₁ d₁ v (hTB v hv))
  · exact (triv_iff C' v).2 (spl_of C'.le (G₂.ge) h₂ d₂ v (hTB v hv))
  · exact fun h => b₁ ((nat_mem_under F P₁ T).1 (hTB _ h))
  · exact fun h => b₂ ((nat_mem_under F P₂ T).1 (hTB _ h))
  · exact not_unr C₁ GE₁ i₁ f₁ n₁
  · exact unr_of C' G₂.ge h₂ e₂ _ fun P hP e => two_notMem p₁ p₂ hne
      ((nat_mem_under F P q₁).1 (e ▸ (nat_mem_under F P₁ q₁).2 a₁))
  · exact unr_of C₁ GE.ge h₁ e₁ _ fun P hP e => two_notMem p₂ p₁ hne.symm
      ((nat_mem_under F P q₂).1 (e ▸ (nat_mem_under F P₂ q₂).2 a₂))
  · exact not_unr C' (by rw [G₂]; exact inf_le_right) i₂ f₂ n₂

end TotallyRealFunctoriality.V4

namespace TotallyRealFunctoriality

theorem v4 : V4 := by
  intro F _ B hF
  obtain ⟨A, hA0, hA⟩ := V4.exists_A F
  have hT0 : 0 < A * ∏ v ∈ B, Ideal.absNorm v.asIdeal :=
    Nat.mul_pos hA0 (Finset.prod_pos fun v _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  obtain ⟨T, hT⟩ : ∃ T, T = A * ∏ v ∈ B, Ideal.absNorm v.asIdeal := ⟨_, rfl⟩
  rw [← hT] at hT0
  obtain ⟨q₁, t₁, -, p₁, e₁, d₁, z₁, m₁⟩ := V4.ex_q T 0 hT0
  obtain ⟨q₂, t₂, l₂, p₂, e₂, d₂, z₂, -⟩ := V4.ex_q T q₁ hT0
  obtain ⟨X₁, h₁⟩ := V4.exists_root t₁
  obtain ⟨X₂, h₂⟩ := V4.exists_root t₂
  refine V4.build F B hF T (fun P hP h => hA P hP fun a => h (V4.nat_dvd_mem ⟨_, hT⟩ a)) (fun v hv => ?_)
    h₁ h₂ e₁ e₂ p₁ p₂ d₁ d₂ z₁ z₂ m₁ l₂.ne
  obtain ⟨c, hc⟩ : Ideal.absNorm v.asIdeal ∣ T := hT ▸ Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hv) _
  rw [hc]; push_cast
  exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)

end TotallyRealFunctoriality
end
end
