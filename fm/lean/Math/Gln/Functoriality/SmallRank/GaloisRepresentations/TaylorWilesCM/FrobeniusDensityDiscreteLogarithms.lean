import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.TameCharacters
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.SplitFrobeniusDensity
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TameLogarithm
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.BlockStructures

open scoped Matrix Classical NumberField Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation PolarisedDeformation.th1

noncomputable section
namespace DerivedPatching
namespace FrobeniusDensityDiscreteLogarithms
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem tr_close {A : Type} [CommRing A] {r : Rep 2 A} {H : Subgroup G} (hom : IsHom H r) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) {I : Ideal A} (h : ∀ i j, ((r b).val - 1) i j ∈ I) :
    (r (a * b)).val.trace - (r a).val.trace ∈ I := by
  have e : (r (a * b)).val.trace - (r a).val.trace = ((r a).val * ((r b).val - 1)).trace := by
    rw [hom a ha b hb, Units.val_mul, mul_sub, mul_one, Matrix.trace_sub]
  rw [e]
  exact Ideal.sum_mem _ fun i _ => by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h j i)

theorem dens_near {F : Fld} (B : Finset ℕ) {ρb : Rep 2 (kl l)} {R : CompleteNoetherianLocalAlgebra E} {r : Rep 2 R.R} (cm : CM (kp F) F)
    (h : IsLift E (Gal F) ρb (maximalIdeal R.R) r) (n : ℕ) {g : G} (hg : g ∈ Gal F) :
    ∃ P φ, P.IsMaximal ∧ Off B P ∧ Spl F P ∧ IsFrob F P φ ∧
      (r φ⁻¹).val.trace - (r g).val.trace ∈ maximalIdeal R.R ^ n := by
  have : FiniteDimensional ℚ F := cm.fd
  have : NumberField F := ⟨⟩
  let S : Set G := {x | ∃ P φ, P.IsMaximal ∧ Off B P ∧ Spl F P ∧ IsFrob F P φ ∧ x = φ⁻¹}
  have hc : g ∈ closure S := TameTaylorWilesSystems.CommonEigenvectors.splitDense (kp F) F ∅ B (closure S) cm isClosed_closure
    (fun w P φ hG hO hB hφ => subset_closure ⟨P, φ, hO.1, hB, (hG P hO).2, hφ, rfl⟩) hg
  obtain ⟨U, hU, H⟩ := h.cont n
  have c : ContinuousAt (fun x : G => g⁻¹ * x) g := by fun_prop
  obtain ⟨x, hx, P, φ, a, b, c', d, rfl⟩ := mem_closure_iff_nhds.1 hc _
    (c.tendsto (by rwa [inv_mul_cancel]))
  have hi : φ⁻¹ ∈ Gal F := inv_mem d.1
  have hb : g⁻¹ * φ⁻¹ ∈ Gal F := mul_mem (inv_mem hg) hi
  refine ⟨P, φ, a, b, c', d, ?_⟩
  have := tr_close h.hom hg hb (H _ hx hb)
  rwa [mul_inv_cancel_left] at this

theorem q_pow {F : Fld} [NumberField F] {w : TameTaylorWilesSystems.Pl F} {P : Ideal Zb} {N : ℕ} (hO : TameTaylorWilesSystems.Ov w P)
    (hl : (l : Zb) ∉ P) (h : loc F P ≤ Gal (cyc (l ^ N))) : Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ N] := by
  have := hO.1
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  have hn : 0 < l ^ N := pow_pos (Fact.out : l.Prime).pos _
  have : NeZero ((l ^ N : ℕ) : Qb) := ⟨by exact_mod_cast hn.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (l ^ N) Qb)
    (Polynomial.degree_cyclotomic_pos _ Qb hn).ne.symm
  have hz' : IsPrimitiveRoot z (l ^ N) := (Polynomial.isRoot_cyclotomic_iff).1 hz
  have h1 : φ z = z ^ TameTaylorWilesSystems.residueFieldCard₃ F P := LocalLiftingRing.B.pow_fix hO.1 hp hpP
    (Nat.Coprime.pow_left N (LocalLiftingRing.B.cop_l hl hp hpP)) hz'.pow_eq_one hφ.2
  have h2 : φ z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1
    (h (LocalLiftingRing.B.frob_loc inferInstance hO.1 hφ)) z (IntermediateField.subset_adjoin _ _ hz'.pow_eq_one)
  have hz0 : z ≠ 0 := hz'.ne_zero hn.ne'
  have e := TameTaylorWilesSystems.HeckeEigensystems.residueCard_eq_absNorm₆ hO
  have hq : 1 ≤ TameTaylorWilesSystems.residueFieldCard₃ F P := by
    rw [e]; exact Nat.pos_of_ne_zero fun e0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e0)
  have h3 : z ^ (TameTaylorWilesSystems.residueFieldCard₃ F P - 1) = 1 := by
    have e' : z ^ (TameTaylorWilesSystems.residueFieldCard₃ F P - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel hq, ← h1, h2, one_mul]
    exact mul_right_cancel₀ hz0 e'
  rw [← e]
  exact ((Nat.modEq_iff_dvd' hq).2 (hz'.dvd_of_pow_eq_one _ h3)).symm

end FrobeniusDensityDiscreteLogarithms

theorem G.densM : G.Dens := by
  intro l _ E F B ρb R r cm h hD x n
  obtain ⟨b, hb, e⟩ := hD x n
  have key : ∃ b' ∈ Algebra.adjoin (OE E) {t | ∃ P φ, P.IsMaximal ∧ Off B P ∧ Spl F P ∧ IsFrob F P φ ∧
      t = (r φ⁻¹).val.trace}, b - b' ∈ maximalIdeal R.R ^ n := by
    clear e
    induction hb using Algebra.adjoin_induction with
    | mem t ht =>
      obtain ⟨g, hg, rfl⟩ := ht
      obtain ⟨P, φ, a, b, c, d, e⟩ := FrobeniusDensityDiscreteLogarithms.dens_near B cm h n hg
      exact ⟨_, Algebra.subset_adjoin ⟨P, φ, a, b, c, d, rfl⟩, by simpa using neg_mem e⟩
    | algebraMap o => exact ⟨algebraMap _ _ o, Subalgebra.algebraMap_mem _ o, by simp⟩
    | add u v _ _ a b =>
      obtain ⟨u', hu, eu⟩ := a
      obtain ⟨v', hv, ev⟩ := b
      exact ⟨u' + v', add_mem hu hv, by rw [add_sub_add_comm]; exact add_mem eu ev⟩
    | mul u v _ _ a b =>
      obtain ⟨u', hu, eu⟩ := a
      obtain ⟨v', hv, ev⟩ := b
      refine ⟨u' * v', mul_mem hu hv, ?_⟩
      rw [show u * v - u' * v' = u * (v - v') + (u - u') * v' by ring]
      exact add_mem (Ideal.mul_mem_left _ _ ev) (Ideal.mul_mem_right _ _ eu)
  obtain ⟨b', hb', e'⟩ := key
  exact ⟨b', hb', by simpa using add_mem e e'⟩

theorem G.discreteLog_character_exists : G.DiscreteLogarithmsExist := by
  intro l _ F _ w P N hO hl hloc
  have hq := FrobeniusDensityDiscreteLogarithms.q_pow hO hl hloc
  have hRc := TameTaylorWilesSystems.T.rc F w P hO
  refine ⟨hq, TameTaylorWilesSystems.TameRingComponents.exists_inertia_generator ⟨inferInstance, hO.1, hl⟩, hRc.1, fun τ hτ => ?_⟩
  have hn : 0 < l ^ N := pow_pos (Fact.out : l.Prime).pos _
  have : NeZero (l ^ N) := ⟨hn.ne'⟩
  have hq1 : 1 ≤ Ideal.absNorm w.asIdeal :=
    Nat.pos_of_ne_zero fun e0 => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e0)
  obtain ⟨lg, hadd, hone, hsurj⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog F w (l ^ N) hn ((Nat.modEq_iff_dvd' hq1).1 hq.symm)
  have hvI : ∀ g ∈ Ine P ⊓ Gal F, Valued.v (TameTaylorWilesSystems.rc w P g) = 1 := hRc.1
  let f : G → Multiplicative (ZMod (l ^ N)) := fun g => Multiplicative.ofAdd (lg (TameTaylorWilesSystems.rc w P g))
  have hne : ∀ g ∈ Ine P ⊓ Gal F, TameTaylorWilesSystems.rc w P g ≠ 0 := fun g hg e0 => by
    have := hvI g hg
    rw [e0, map_zero] at this
    exact zero_ne_one this
  have hfh : IsHom (Ine P ⊓ Gal F) f := fun x hx y hy => by
    simp only [f]
    rw [(hRc.2.2.1 x y (hne x hx) (hne y hy)).1, hadd _ _ (hvI x hx) (hvI y hy), ofAdd_add]
  have hfs : Sm (Ine P ⊓ Gal F) f := by
    obtain ⟨Nf, hNf, H⟩ := WeilDeligneTheory.F.rec_small ClassFieldsTheory.classFieldTheory_of_reciprocity (x := TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO) (V := WeilDeligneTheory.F.PrincipalUnits₅ w (-1)) (WeilDeligneTheory.F.isOpen_principalUnits₃ w (-1))
    refine ⟨Nf, hNf, fun g hg hgN => ?_⟩
    have hW : g ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO).W := (WeilDeligneTheory.weil.le (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO)).1 hg
    have h1 := (H ⟨g, hW⟩ hg hgN).2
    have h2 : Valued.v (TameTaylorWilesSystems.rc w P g - 1) < 1 := by
      rw [TameTaylorWilesSystems.ParahoricReciprocityLemmas.rc_mem hO hW]
      refine lt_of_le_of_lt h1 ?_
      rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
    simp only [f]
    rw [hone _ h2]; rfl
  have hft : ∀ g ∈ Ine P ⊓ Gal F, ∃ b : ℕ, f g ^ l ^ b = 1 := fun g _ => ⟨N, by
    simp only [f]
    rw [← ofAdd_nsmul, nsmul_eq_mul]
    simp⟩
  obtain ⟨y, hy, hy1⟩ := hsurj 1
  obtain ⟨g₁, hg₁, hg₂, hg₃, -⟩ :=
    hRc.2.1 (Units.mk0 y (fun e0 => by rw [e0, map_zero] at hy; exact zero_ne_one hy))
  have hg₁I : g₁ ∈ Ine P ⊓ Gal F := ⟨hg₃ hy, hg₁.2⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hτ.2 _ f hfh hfs hft g₁ hg₁I)
  have hk' : (k : ZMod (l ^ N)) * lg (TameTaylorWilesSystems.rc w P τ) = 1 := by
    have := congrArg Multiplicative.toAdd hk
    simp only [f, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at this
    rw [this, hg₂]
    simpa using hy1
  exact ⟨fun x => (k : ZMod (l ^ N)) * lg x, hk', fun x y hx hy => by beta_reduce; rw [hadd x y hx hy, mul_add],
    fun x hx => by beta_reduce; rw [hone x hx, mul_zero]⟩

end DerivedPatching
