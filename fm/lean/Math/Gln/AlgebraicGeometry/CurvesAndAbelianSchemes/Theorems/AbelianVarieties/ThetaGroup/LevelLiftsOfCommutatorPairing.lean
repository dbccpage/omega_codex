import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ThetaGroups.GroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.PolarisationType
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.MulAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.OneAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ActionLinear
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ScalarOverIdentity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.SectionsFaithful
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.BaseChangeHom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.PullbackLocalSection
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.Extensionality
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.ScalarAction
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentCohomology.SpanningSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionsBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundles.JacobianSectionBasisPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveEmbeddings.ClosedImmersionBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianPullback
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.CommutatorPairing
section
namespace FermatProofs.S_AddMonoidHom_exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate

set_option autoImplicit false

open AddSubgroup

namespace SympStd

section General

variable {K : Type} [AddCommGroup K] {M : Type} [AddCommGroup M] (B : K →+ K →+ M)

theorem zsmul_left (n : ℤ) (a b : K) : B (n • a) b = n • B a b := by
  rw [← AddMonoidHom.flip_apply B, map_zsmul, AddMonoidHom.flip_apply]

theorem nsmul_left (n : ℕ) (a b : K) : B (n • a) b = n • B a b := by
  rw [← AddMonoidHom.flip_apply B, map_nsmul, AddMonoidHom.flip_apply]

theorem sub_left (a a' b : K) : B (a - a') b = B a b - B a' b := by
  rw [map_sub, AddMonoidHom.sub_apply]

theorem add_left (a a' b : K) : B (a + a') b = B a b + B a' b := by
  rw [map_add, AddMonoidHom.add_apply]

theorem neg_left (a b : K) : B (-a) b = - B a b := by
  rw [map_neg, AddMonoidHom.neg_apply]

theorem skew (halt : ∀ a, B a a = 0) (x y : K) : B x y = - B y x := by
  have h := halt (x + y)
  rw [add_left, map_add, map_add, halt, halt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

end General

section Partner

variable {K : Type} [AddCommGroup K] [Finite K] {d : ℕ} (B : K →+ K →+ ZMod d)

theorem exists_partner (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) (a : K) :
    ∃ b : K, (∀ x, B a x ∈ zmultiples (B a b)) ∧ addOrderOf (B a b) = addOrderOf a := by
  classical
  obtain ⟨⟨g, hg⟩, hgen⟩ := IsAddCyclic.exists_generator (α := (B a).range)
  obtain ⟨b, rfl⟩ := hg
  have hmul : ∀ x, B a x ∈ zmultiples (B a b) := by
    intro x
    have hx : (⟨B a x, ⟨x, rfl⟩⟩ : (B a).range) ∈ zmultiples (⟨B a b, ⟨b, rfl⟩⟩ : (B a).range) := hgen _
    rw [mem_zmultiples_iff] at hx ⊢
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  refine ⟨b, hmul, ?_⟩
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← nsmul_left, addOrderOf_nsmul_eq_zero, map_zero,
      AddMonoidHom.zero_apply]
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    apply hnd
    intro x
    rw [nsmul_left]
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp (hmul x)
    rw [← hk, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]

omit [Finite K] in

theorem mem_zmultiples_of_nsmul_eq_zero [NeZero d] (u y : ZMod d) (hy : addOrderOf u • y = 0) : y ∈ zmultiples u := by
  classical
  let T : AddSubgroup (ZMod d) := (DistribSMul.toAddMonoidHom (ZMod d) (addOrderOf u)).ker
  have hT : ∀ z : ZMod d, z ∈ T ↔ addOrderOf u • z = 0 := fun z => Iff.rfl
  have hle : zmultiples u ≤ T := by
    rw [zmultiples_le, hT]
    exact addOrderOf_nsmul_eq_zero u
  have hexp : AddMonoid.exponent T ∣ addOrderOf u :=
    AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun g => Subtype.ext (by
      simpa using (hT g.1).mp g.2)
  have hcard : Nat.card T ≤ Nat.card (zmultiples u) := by
    rw [Nat.card_zmultiples, ← IsAddCyclic.exponent_eq_card]
    exact Nat.le_of_dvd (addOrderOf_pos u) hexp
  have heq : zmultiples u = T := eq_of_le_of_card_ge hle hcard
  rw [heq, hT]
  exact hy

end Partner

section Main

variable {d : ℕ} [NeZero d]

theorem exists_lagrangian :
    ∀ (n : ℕ) (K : Type) [AddCommGroup K] [Finite K], Nat.card K = n →
    ∀ (B : K →+ K →+ ZMod d), (∀ a, B a a = 0) → (∀ a, (∀ b, B a b = 0) → a = 0) →
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Fintype L) (α : L × (L →+ ZMod d) ≃+ K),
      ∀ (h h' : L) (c c' : L →+ ZMod d), B (α (h, c)) (α (h', c')) = c h' - c' h := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K _ _ hK B halt hnd
  classical
  by_cases hsub : Subsingleton K
  ·
    have hk0 : ∀ k : K, k = 0 := fun k => Subsingleton.elim k 0
    haveI : Subsingleton (PUnit.{1} × (PUnit.{1} →+ ZMod d)) := ⟨fun x y => by
      refine Prod.ext (Subsingleton.elim _ _) (AddMonoidHom.ext fun t => ?_)
      rw [Subsingleton.elim t 0, map_zero, map_zero]⟩
    let α₀ : PUnit.{1} × (PUnit.{1} →+ ZMod d) ≃+ K :=
      AddEquiv.ofBijective (0 : PUnit.{1} × (PUnit.{1} →+ ZMod d) →+ K)
        ⟨Function.injective_of_subsingleton _, fun k => ⟨0, by rw [hk0 k]; rfl⟩⟩
    refine ⟨PUnit, inferInstance, inferInstance, α₀, fun h h' c c' => ?_⟩
    rw [hk0 (α₀ (h, c)), map_zero, AddMonoidHom.zero_apply, Subsingleton.elim h 0, Subsingleton.elim h' 0,
      map_zero, map_zero, sub_zero]
  · rw [not_subsingleton_iff_nontrivial] at hsub

    obtain ⟨a, ha⟩ := Finite.exists_max (fun x : K => addOrderOf x)
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : K)
    have hN2 : 2 ≤ addOrderOf a := by
      have h1 : addOrderOf x₀ ≠ 1 := by rwa [Ne, AddMonoid.addOrderOf_eq_one_iff]
      have h2 := ha x₀
      have h3 := addOrderOf_pos x₀
      omega
    set N := addOrderOf a with hN
    haveI : NeZero N := ⟨by omega⟩
    have hskew := skew B halt

    obtain ⟨b, hbmul, hbu⟩ := exists_partner B hnd a
    rw [← hN] at hbu
    set u := B a b with hu
    have hbN : addOrderOf b = N := by
      apply le_antisymm (ha b)
      apply Nat.le_of_dvd (addOrderOf_pos b)
      rw [← hbu, addOrderOf_dvd_iff_nsmul_eq_zero, hu, ← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    have hu0 : u ≠ 0 := by
      intro h0; rw [h0, addOrderOf_zero] at hbu; omega

    have hamul : ∀ x, B b x ∈ zmultiples u := by
      obtain ⟨b', hb'mul, hb'u⟩ := exists_partner B hnd b
      have hmem : -u ∈ zmultiples (B b b') := by
        rw [hu, hskew a b, neg_neg]; exact hb'mul a
      have hcard : Nat.card (zmultiples (B b b')) ≤ Nat.card (zmultiples (-u)) := by
        rw [Nat.card_zmultiples, Nat.card_zmultiples, hb'u, hbN, addOrderOf_neg, hbu]
      have heq : zmultiples (-u) = zmultiples (B b b') :=
        eq_of_le_of_card_ge (zmultiples_le.mpr hmem) hcard
      intro x
      have := hb'mul x
      rwa [← heq, zmultiples_neg] at this

    let τ : ZMod N →+ ZMod d := ZMod.lift N ⟨zmultiplesHom (ZMod d) u, by
      show (N : ℤ) • u = 0
      rw [natCast_zsmul, ← hbu, addOrderOf_nsmul_eq_zero]⟩
    have hτ : ∀ k : ℤ, τ (k : ZMod N) = k • u := fun k => by
      show ZMod.lift N _ (k : ZMod N) = k • u
      rw [ZMod.lift_coe]; rfl
    have hτinj : Function.Injective τ := by
      intro x y hxy
      obtain ⟨kx, rfl⟩ := ZMod.intCast_surjective x
      obtain ⟨ky, rfl⟩ := ZMod.intCast_surjective y
      rw [hτ, hτ, ← sub_eq_zero, ← sub_smul] at hxy
      have hdvd := (addOrderOf_dvd_iff_zsmul_eq_zero).mpr hxy
      rw [hbu] at hdvd
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
      exact dvd_sub_comm.mp hdvd
    have hτsurj : ∀ y : ZMod d, N • y = 0 → ∃ k : ZMod N, τ k = y := by
      intro y hy
      obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp (mem_zmultiples_of_nsmul_eq_zero u y (by rwa [hbu]))
      exact ⟨(k : ZMod N), by rw [hτ, hk]⟩
    have hτmul : ∀ kx ky : ℤ, τ ((kx : ZMod N) * (ky : ZMod N)) = (kx * ky) • u := fun kx ky => by
      rw [← Int.cast_mul, hτ]

    let la : ZMod N →+ K := ZMod.lift N ⟨zmultiplesHom K a, by
      show (N : ℤ) • a = 0
      rw [natCast_zsmul, hN, addOrderOf_nsmul_eq_zero]⟩
    have hla : ∀ k : ℤ, la (k : ZMod N) = k • a := fun k => by
      show ZMod.lift N _ (k : ZMod N) = k • a
      rw [ZMod.lift_coe]; rfl
    let lb : ZMod N →+ K := ZMod.lift N ⟨zmultiplesHom K b, by
      show (N : ℤ) • b = 0
      rw [natCast_zsmul, ← hbN, addOrderOf_nsmul_eq_zero]⟩
    have hlb : ∀ k : ℤ, lb (k : ZMod N) = k • b := fun k => by
      show ZMod.lift N _ (k : ZMod N) = k • b
      rw [ZMod.lift_coe]; rfl

    have hB_aa : ∀ k k' : ℤ, B (k • a) (k' • a) = 0 := fun k k' => by
      rw [zsmul_left, map_zsmul, halt, smul_zero, smul_zero]
    have hB_bb : ∀ k k' : ℤ, B (k • b) (k' • b) = 0 := fun k k' => by
      rw [zsmul_left, map_zsmul, halt, smul_zero, smul_zero]
    have hB_ab : ∀ k k' : ℤ, B (k • a) (k' • b) = (k * k') • u := fun k k' => by
      rw [zsmul_left, map_zsmul, ← hu, smul_smul]
    have hB_ba : ∀ k k' : ℤ, B (k • b) (k' • a) = -((k' * k) • u) := fun k k' => by
      rw [hskew, hB_ab]

    let Q : AddSubgroup K := (B a).ker ⊓ (B b).ker
    have hQ : ∀ x, x ∈ Q ↔ B a x = 0 ∧ B b x = 0 := fun x => by
      simp only [Q, AddSubgroup.mem_inf, AddMonoidHom.mem_ker]
    have haQ : a ∉ Q := by
      rw [hQ]; rintro ⟨-, h2⟩
      rw [hskew, ← hu, neg_eq_zero] at h2
      exact hu0 h2
    have hQlt : Nat.card Q < n := by
      have hmul := Q.card_mul_index
      rw [hK] at hmul
      have hi1 : Q.index ≠ 1 := by
        rw [Ne, AddSubgroup.index_eq_one]; intro htop; exact haQ (htop.symm ▸ AddSubgroup.mem_top a)
      have hQPositive : 0 < Nat.card Q := Nat.card_pos
      have hi0 : Q.index ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; rw [← hK] at hmul; exact (Nat.card_pos (α := K)).ne' hmul.symm
      have : Nat.card Q * 2 ≤ Nat.card Q * Q.index := Nat.mul_le_mul_left _ (by omega)
      omega

    let BQ : Q →+ Q →+ ZMod d := (B.comp Q.subtype).compl₂ Q.subtype
    have hBQ : ∀ p q : Q, BQ p q = B (p : K) (q : K) := fun p q => rfl
    have haltQ : ∀ p : Q, BQ p p = 0 := fun p => halt (p : K)

    have hci' : ∀ x : K, ∃ i : ZMod N, τ i = B x b := fun x => hτsurj _ (by
      rw [← map_nsmul, ← hbN, addOrderOf_nsmul_eq_zero, map_zero])
    have hcj' : ∀ x : K, ∃ j : ZMod N, τ j = B a x := fun x => hτsurj _ (by
      rw [← nsmul_left, hN, addOrderOf_nsmul_eq_zero, map_zero, AddMonoidHom.zero_apply])
    choose ci hci using hci'
    choose cj hcj using hcj'
    have hq : ∀ x, x - la (ci x) - lb (cj x) ∈ Q := by
      intro x
      obtain ⟨ki, hki⟩ := ZMod.intCast_surjective (ci x)
      obtain ⟨kj, hkj⟩ := ZMod.intCast_surjective (cj x)
      rw [hQ, ← hki, ← hkj, hla, hlb]
      constructor
      · rw [map_sub, map_sub, map_zsmul, map_zsmul, halt, smul_zero, sub_zero, ← hu, ← hτ, hkj, hcj x, sub_self]
      · rw [map_sub, map_sub, map_zsmul, map_zsmul, halt, smul_zero, sub_zero, hskew b x, ← hci x, ← hki, hτ,
          hskew b a, ← hu, smul_neg, sub_neg_eq_add, neg_add_cancel]
    have hndQ : ∀ p : Q, (∀ q : Q, BQ p q = 0) → p = 0 := by
      intro p hp
      apply Subtype.ext
      apply hnd
      intro x
      have hx : x = la (ci x) + lb (cj x) + (x - la (ci x) - lb (cj x)) := by abel
      obtain ⟨ki, hki⟩ := ZMod.intCast_surjective (ci x)
      obtain ⟨kj, hkj⟩ := ZMod.intCast_surjective (cj x)
      have hp2 := (hQ _).mp p.2
      have h1 : B (p : K) (la (ci x)) = 0 := by
        rw [← hki, hla, map_zsmul, hskew, hp2.1, neg_zero, smul_zero]
      have h2 : B (p : K) (lb (cj x)) = 0 := by
        rw [← hkj, hlb, map_zsmul, hskew, hp2.2, neg_zero, smul_zero]
      have h3 : B (p : K) (x - la (ci x) - lb (cj x)) = 0 := hp ⟨_, hq x⟩
      rw [hx, map_add, map_add, h1, h2, h3, add_zero, add_zero]

    obtain ⟨L', instL', instF', α', hα'⟩ := ih (Nat.card Q) hQlt Q rfl BQ haltQ hndQ
    letI := instL'
    letI := instF'

    have hσ' : ∀ c : (ZMod N × L') →+ ZMod d, ∃ s : ZMod N, τ s = c (1, 0) := fun c => hτsurj _ (by
      have h10 : N • ((1 : ZMod N), (0 : L')) = 0 := by
        ext <;> simp
      rw [← map_nsmul, h10, map_zero])
    choose σ hσ using hσ'
    have hσadd : ∀ c c' : (ZMod N × L') →+ ZMod d, σ (c + c') = σ c + σ c' := fun c c' =>
      hτinj (by rw [map_add, hσ, hσ, hσ, AddMonoidHom.add_apply])

    let res : ((ZMod N × L') →+ ZMod d) →+ (L' →+ ZMod d) :=
      AddMonoidHom.mk' (fun c => c.comp (AddMonoidHom.inr (ZMod N) L')) (fun c c' => by ext x; rfl)
    have hres : ∀ (c : (ZMod N × L') →+ ZMod d) (y : L'), res c y = c (0, y) := fun c y => rfl

    let Ff : (ZMod N × L') × ((ZMod N × L') →+ ZMod d) → K := fun p =>
      la p.1.1 - lb (σ p.2) + ((α' (p.1.2, res p.2) : Q) : K)
    have hFadd : ∀ p p', Ff (p + p') = Ff p + Ff p' := by
      intro p p'
      simp only [Ff, Prod.fst_add, Prod.snd_add, map_add, hσadd]
      rw [show ((p.1.2 + p'.1.2, res p.2 + res p'.2) : L' × (L' →+ ZMod d)) = (p.1.2, res p.2) + (p'.1.2, res p'.2)
          from rfl, map_add, AddSubgroup.coe_add]
      abel
    let F : (ZMod N × L') × ((ZMod N × L') →+ ZMod d) →+ K := AddMonoidHom.mk' Ff hFadd
    have hF : ∀ (i : ZMod N) (y : L') (c : (ZMod N × L') →+ ZMod d),
        F ((i, y), c) = la i - lb (σ c) + ((α' (y, res c) : Q) : K) := fun _ _ _ => rfl

    have hB_isLaurentInNegPow_eval_and_ne_zero : ∀ (i : ZMod N) (q : Q), B (la i) (q : K) = 0 := by
      intro i q
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      rw [hla, zsmul_left, ((hQ _).mp q.2).1, smul_zero]
    have hB_lb_Q : ∀ (j : ZMod N) (q : Q), B (lb j) (q : K) = 0 := by
      intro j q
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
      rw [hlb, zsmul_left, ((hQ _).mp q.2).2, smul_zero]
    have hB_Q_la : ∀ (q : Q) (i : ZMod N), B (q : K) (la i) = 0 := fun q i => by
      rw [hskew, hB_isLaurentInNegPow_eval_and_ne_zero, neg_zero]
    have hB_Q_lb : ∀ (q : Q) (j : ZMod N), B (q : K) (lb j) = 0 := fun q j => by
      rw [hskew, hB_lb_Q, neg_zero]
    have hB_la_la : ∀ i i' : ZMod N, B (la i) (la i') = 0 := by
      intro i i'
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      obtain ⟨k', rfl⟩ := ZMod.intCast_surjective i'
      rw [hla, hla, hB_aa]
    have hB_lb_lb : ∀ j j' : ZMod N, B (lb j) (lb j') = 0 := by
      intro j j'
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
      obtain ⟨k', rfl⟩ := ZMod.intCast_surjective j'
      rw [hlb, hlb, hB_bb]
    have hB_la_lb : ∀ i j : ZMod N, B (la i) (lb j) = τ (i * j) := by
      intro i j
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      obtain ⟨k', rfl⟩ := ZMod.intCast_surjective j
      rw [hla, hlb, hB_ab, hτmul]
    have hB_lb_la : ∀ j i : ZMod N, B (lb j) (la i) = - τ (i * j) := by
      intro j i; rw [hskew, hB_la_lb]
    have hB_la_b : ∀ i : ZMod N, B (la i) b = τ i := by
      intro i
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      rw [hla, zsmul_left, ← hu, hτ]
    have hB_lb_b : ∀ j : ZMod N, B (lb j) b = 0 := by
      intro j
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
      rw [hlb, zsmul_left, halt, smul_zero]
    have hB_a_la : ∀ i : ZMod N, B a (la i) = 0 := by
      intro i
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      rw [hla, map_zsmul, halt, smul_zero]
    have hB_a_lb : ∀ j : ZMod N, B a (lb j) = τ j := by
      intro j
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
      rw [hlb, map_zsmul, ← hu, hτ]
    have hB_Q_b : ∀ q : Q, B (q : K) b = 0 := fun q => by
      rw [hskew, ((hQ _).mp q.2).2, neg_zero]
    have hB_a_Q : ∀ q : Q, B a (q : K) = 0 := fun q => ((hQ _).mp q.2).1

    have hc10 : ∀ (c : (ZMod N × L') →+ ZMod d) (i : ZMod N), c (i, 0) = τ (i * σ c) := by
      intro c i
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
      obtain ⟨s, hs⟩ := ZMod.intCast_surjective (σ c)
      have h1 : ((k : ZMod N), (0 : L')) = k • ((1 : ZMod N), (0 : L')) := by
        ext <;> simp
      rw [h1, map_zsmul, ← hσ c, ← hs, hτ, smul_smul, hτmul]
    have hcsplit : ∀ (c : (ZMod N × L') →+ ZMod d) (i : ZMod N) (y : L'), c (i, y) = τ (i * σ c) + c (0, y) := by
      intro c i y
      rw [← hc10, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

    have hFB : ∀ (i i' : ZMod N) (y y' : L') (c c' : (ZMod N × L') →+ ZMod d),
        B (F ((i, y), c)) (F ((i', y'), c')) = c (i', y') - c' (i, y) := by
      intro i i' y y' c c'
      have hqq := hα' y y' (res c) (res c')
      rw [hBQ, hres, hres] at hqq
      rw [hF, hF]
      simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hB_la_la, hB_la_lb, hB_isLaurentInNegPow_eval_and_ne_zero,
        hB_lb_la, hB_lb_lb, hB_lb_Q, hB_Q_la, hB_Q_lb, hqq, hcsplit c i', hcsplit c' i]
      abel

    have hFker : ∀ (i : ZMod N) (y : L') (c : (ZMod N × L') →+ ZMod d), F ((i, y), c) = 0 → ((i, y), c) = 0 := by
      intro i y c h0
      rw [hF] at h0
      have h1 : τ i = 0 := by
        have := congrArg (fun z => B z b) h0
        simpa only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hB_la_b, hB_lb_b, hB_Q_b,
          map_zero, AddMonoidHom.zero_apply, sub_zero, add_zero] using this
      have hi : i = 0 := hτinj (by rw [h1, map_zero])
      have h2 : τ (σ c) = 0 := by
        have := congrArg (fun z => B a z) h0
        simp only [map_add, map_sub, hB_a_la, hB_a_lb, hB_a_Q, map_zero, zero_sub, add_zero, neg_eq_zero] at this
        exact this
      have hσc : σ c = 0 := hτinj (by rw [h2, map_zero])
      have h3 : ((α' (y, res c) : Q) : K) = 0 := by
        rw [hi, hσc, map_zero, map_zero, zero_sub, neg_zero, zero_add] at h0
        exact h0
      have h4 : (y, res c) = 0 := by
        apply α'.injective
        rw [map_zero]
        exact Subtype.ext h3
      have hy : y = 0 := congrArg Prod.fst h4
      have hrc : res c = 0 := congrArg Prod.snd h4
      have hc : c = 0 := by
        ext ⟨k, m⟩
        rw [hcsplit, hσc, mul_zero, map_zero, zero_add, ← hres, hrc, AddMonoidHom.zero_apply,
          AddMonoidHom.zero_apply]
      rw [hi, hy, hc]; rfl
    have hFinj : Function.Injective F := by
      intro p p' hpp'
      obtain ⟨⟨i, y⟩, c⟩ := p
      obtain ⟨⟨i', y'⟩, c'⟩ := p'
      have h := hFker (i - i') (y - y') (c - c') (by
        rw [show (((i - i', y - y'), c - c') : (ZMod N × L') × ((ZMod N × L') →+ ZMod d)) =
            ((i, y), c) - ((i', y'), c') from rfl, map_sub, hpp', sub_self])
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl

    have hFsurj : Function.Surjective F := by
      intro x
      let qx : Q := ⟨x - la (ci x) - lb (cj x), hq x⟩
      let y : L' := (α'.symm qx).1
      let c₂ : L' →+ ZMod d := (α'.symm qx).2
      let c : (ZMod N × L') →+ ZMod d :=
        -(τ.comp ((AddMonoidHom.mulLeft (cj x)).comp (AddMonoidHom.fst (ZMod N) L'))) +
          c₂.comp (AddMonoidHom.snd (ZMod N) L')
      have hc : ∀ (k : ZMod N) (m : L'), c (k, m) = -τ (cj x * k) + c₂ m := fun k m => rfl
      have hσc : σ c = - cj x := hτinj (by rw [hσ, hc, mul_one, map_zero, add_zero, map_neg])
      have hresc : res c = c₂ := by
        ext m; rw [hres, hc, mul_zero, map_zero, neg_zero, zero_add]
      have hα'q : α' (y, c₂) = qx := α'.apply_symm_apply qx
      refine ⟨((ci x, y), c), ?_⟩
      rw [hF, hσc, map_neg, sub_neg_eq_add, hresc, hα'q]
      show la (ci x) + lb (cj x) + (x - la (ci x) - lb (cj x)) = x
      abel
    refine ⟨ZMod N × L', inferInstance, inferInstance, AddEquiv.ofBijective F ⟨hFinj, hFsurj⟩, ?_⟩
    rintro ⟨i, y⟩ ⟨i', y'⟩ c c'
    exact hFB i i' y y' c c'

end Main

end SympStd

theorem solution
    {d : ℕ} [NeZero d] (K : Type) [AddCommGroup K] [Finite K]
    (B : K →+ K →+ ZMod d) (halt : ∀ a : K, B a a = 0) (hnd : ∀ a : K, (∀ b : K, B a b = 0) → a = 0) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Fintype L) (α : L × (L →+ ZMod d) ≃+ K),
      ∀ (x x' : L) (c c' : L →+ ZMod d), B (α (x, c)) (α (x', c')) = c x' - c' x := by
  exact SympStd.exists_lagrangian (Nat.card K) K rfl B halt hnd
end S_AddMonoidHom_exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate
end FermatProofs
end
section

set_option autoImplicit false

theorem AddMonoidHom.exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate
    {d : ℕ} [NeZero d] (K : Type) [AddCommGroup K] [Finite K]
    (B : K →+ K →+ ZMod d) (halt : ∀ a : K, B a a = 0) (hnd : ∀ a : K, (∀ b : K, B a b = 0) → a = 0) :
    ∃ (L : Type) (_ : AddCommGroup L) (_ : Fintype L) (α : L × (L →+ ZMod d) ≃+ K),
      ∀ (x x' : L) (c c' : L →+ ZMod d), B (α (x, c)) (α (x', c')) = c x' - c' x := by p2m_exact_reverting @_root_.FermatProofs.S_AddMonoidHom_exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate.solution
end
section
namespace FermatProofs.S_AddCommGroup_nonempty_addEquiv_of_forall_natCard_torsionBy_eq

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped BigOperators

universe u v

namespace FiniteAbelianTorsionCount

noncomputable def tors (G : Type) [AddCommGroup G] (N : ℕ) : ℕ := Nat.card {x : G // N • x = 0}

theorem tors_congr {G G' : Type} [AddCommGroup G] [AddCommGroup G'] (e : G ≃+ G') (N : ℕ) :
    tors G N = tors G' N := by
  unfold tors
  refine Nat.card_congr ⟨fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩,
    fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩, fun x => ?_, fun y => ?_⟩
  · apply Subtype.ext; simp
  · apply Subtype.ext; simp

theorem tors_prod (G G' : Type) [AddCommGroup G] [AddCommGroup G'] (N : ℕ) :
    tors (G × G') N = tors G N * tors G' N := by
  unfold tors
  rw [← Nat.card_prod]
  refine Nat.card_congr ⟨fun x => (⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.mp x.2).2⟩),
    fun y => ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩, fun x => rfl, fun y => rfl⟩

theorem tors_pi {ι : Type} [Fintype ι] (G : ι → Type) [∀ i, AddCommGroup (G i)] (N : ℕ) :
    tors (∀ i, G i) N = ∏ i, tors (G i) N := by
  unfold tors
  rw [← Nat.card_pi]
  refine Nat.card_congr ⟨fun x i => ⟨x.1 i, congrFun x.2 i⟩, fun y => ⟨fun i => (y i).1, funext fun i => (y i).2⟩,
    fun x => rfl, fun y => rfl⟩

theorem tors_zmod (n : ℕ) [NeZero n] (N : ℕ) : tors (ZMod n) N = Nat.gcd N n := by
  classical
  unfold tors

  let φ : ZMod n →+ ZMod n := nsmulAddMonoidHom N
  have hker : Nat.card {x : ZMod n // N • x = 0} = Nat.card φ.ker := by
    refine Nat.card_congr ⟨fun x => ⟨x.1, x.2⟩, fun y => ⟨y.1, y.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hrange : φ.range = AddSubgroup.zmultiples ((N : ℕ) : ZMod n) := by
    ext x
    simp only [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff, φ, nsmulAddMonoidHom_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(y.val : ℤ), by rw [zsmul_eq_mul, nsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ZMod n), by rw [nsmul_eq_mul, zsmul_eq_mul, mul_comm]⟩
  have h1 : Nat.card φ.ker * Nat.card φ.range = Nat.card (ZMod n) := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, mul_comm,
      ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup]
  rw [hrange, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne n), Nat.card_zmod] at h1
  rw [hker]
  have hg : 0 < n.gcd N := Nat.gcd_pos_of_pos_left _ (NeZero.pos n)
  have hdiv : n / n.gcd N * n.gcd N = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n N)
  have hq : 0 < n / n.gcd N := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n N)) hg
  rw [Nat.gcd_comm]
  have := h1

  nlinarith [this, hdiv]

theorem tors_pi_zmod {ι : Type} [Fintype ι] (n : ι → ℕ) [∀ i, NeZero (n i)] (N : ℕ) :
    tors (∀ i, ZMod (n i)) N = ∏ i, Nat.gcd N (n i) := by
  rw [tors_pi]
  simp_rw [tors_zmod]

end FiniteAbelianTorsionCount

namespace FiniteAbelianTorsionCount

theorem card_torsionBy_eq_tors (A : Type u) [AddCommGroup A] (N : ℕ) :
    Nat.card (Submodule.torsionBy ℤ A N) = Nat.card {x : A // N • x = 0} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]

noncomputable def torsionCard₂ (G : Type u) [AddCommGroup G] (N : ℕ) : ℕ := Nat.card {x : G // N • x = 0}

theorem torsionCard_congr {G : Type u} {G' : Type} [AddCommGroup G] [AddCommGroup G'] (e : G ≃+ G') (N : ℕ) :
    torsionCard₂ G N = tors G' N := by
  unfold tors torsionCard₂
  refine Nat.card_congr ⟨fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩,
    fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩, fun x => ?_, fun y => ?_⟩
  · apply Subtype.ext; simp
  · apply Subtype.ext; simp

theorem exists_pi_zmod (G : Type u) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ ∀ i, ZMod (p i ^ e i)) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  exact ⟨ι, hι, p, hp, e, ⟨f.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv⟩⟩

section Match

variable {ι : Type} [Fintype ι] [DecidableEq ι] (p e : ι → ℕ)

def S (r k : ℕ) : ℕ := ∑ i, if p i = r then min k (e i) else 0

def cge (r k : ℕ) : ℕ := (Finset.univ.filter fun i => p i = r ∧ k ≤ e i).card

def ceq (r k : ℕ) : ℕ := (Finset.univ.filter fun i => p i = r ∧ e i = k).card

theorem prod_gcd_prime_pow (hp : ∀ i, (p i).Prime) (r : ℕ) (hr : r.Prime) (k : ℕ) :
    ∏ i, Nat.gcd (r ^ k) (p i ^ e i) = r ^ S p e r k := by
  unfold S
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : p i = r
  · rw [if_pos h, h]
    rcases le_total k (e i) with hk | hk
    · rw [min_eq_left hk, Nat.gcd_eq_left (pow_dvd_pow r hk)]
    · rw [min_eq_right hk, Nat.gcd_eq_right (pow_dvd_pow r hk)]
  · rw [if_neg h, pow_zero]
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hr (hp i)).mpr (Ne.symm h))

theorem S_succ (r k : ℕ) : S p e r (k + 1) = S p e r k + cge p e r (k + 1) := by
  unfold S cge
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = r
  · simp only [h, true_and, if_true]
    by_cases hk : k + 1 ≤ e i
    · rw [if_pos hk, min_eq_left hk, min_eq_left (Nat.le_of_succ_le hk)]
    · have hle : e i ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_not_le hk)
      rw [if_neg hk, add_zero, min_eq_right (Nat.le_succ_of_le hle), min_eq_right hle]
  · simp [h]

theorem cge_eq_ceq_add_cge_succ (r k : ℕ) : cge p e r k = ceq p e r k + cge p e r (k + 1) := by
  unfold cge ceq
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_or_lt_of_le h2 with h | h
      · exact Or.inl ⟨h1, h.symm⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2 ▸ le_rfl⟩
      · exact ⟨h1, Nat.le_of_succ_le h2⟩
  · rw [Finset.disjoint_filter]
    rintro i - ⟨-, h⟩ ⟨-, h'⟩
    omega

end Match

section Match2

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (p e : ι → ℕ) (q f : κ → ℕ)

theorem eq_of_S_eq (r : ℕ) (hS : ∀ k, S p e r k = S q f r k) (k : ℕ) (hk : 1 ≤ k) :
    ceq p e r k = ceq q f r k := by
  have hcge : ∀ k, 1 ≤ k → cge p e r k = cge q f r k := by
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h1 := S_succ p e r k
    have h2 := S_succ q f r k
    rw [hS k, hS (k + 1)] at h1
    omega
  have h1 := cge_eq_ceq_add_cge_succ p e r k
  have h2 := cge_eq_ceq_add_cge_succ q f r k
  rw [hcge k hk, hcge (k + 1) (by omega)] at h1
  omega

def piSubtypeAddEquiv {ι : Type} (A : ι → Type) [∀ i, AddCommGroup (A i)] (P : ι → Prop) [DecidablePred P]
    (hP : ∀ i, ¬ P i → Subsingleton (A i)) : (∀ i, A i) ≃+ (∀ i : {i // P i}, A i.1) where
  toFun x i := x i.1
  invFun y i := if h : P i then y ⟨i, h⟩ else 0
  left_inv x := by
    funext i
    by_cases h : P i
    · simp [h]
    · haveI := hP i h
      exact Subsingleton.elim _ _
  right_inv y := by
    funext i
    simp [i.2]
  map_add' x y := rfl

theorem nonempty_addEquiv_of_prod_gcd_eq (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (h : ∀ N : ℕ, ∏ i, Nat.gcd N (p i ^ e i) = ∏ j, Nat.gcd N (q j ^ f j)) :
    Nonempty ((∀ i, ZMod (p i ^ e i)) ≃+ (∀ j, ZMod (q j ^ f j))) := by
  classical

  have hS : ∀ r, r.Prime → ∀ k, S p e r k = S q f r k := by
    intro r hr k
    have := h (r ^ k)
    rw [prod_gcd_prime_pow p e hp r hr, prod_gcd_prime_pow q f hq r hr] at this
    exact Nat.pow_right_injective hr.two_le this
  have hceq : ∀ r k, r.Prime → 1 ≤ k → ceq p e r k = ceq q f r k :=
    fun r k hr hk => eq_of_S_eq p e q f r (hS r hr) k hk

  let I₁ := {i : ι // e i ≠ 0}
  let J₁ := {j : κ // f j ≠ 0}
  let key : I₁ → ℕ × ℕ := fun i => (p i.1, e i.1)
  let key' : J₁ → ℕ × ℕ := fun j => (q j.1, f j.1)
  have exists_place_above₆ : ∀ c : ℕ × ℕ, Fintype.card {i : I₁ // key i = c} = Fintype.card {j : J₁ // key' j = c} := by
    rintro ⟨r, k⟩

    have eI : {i : I₁ // key i = (r, k)} ≃ {i : ι // p i = r ∧ e i = k ∧ e i ≠ 0} :=
      ⟨fun x => ⟨x.1.1, (Prod.ext_iff.mp x.2).1, (Prod.ext_iff.mp x.2).2, x.1.2⟩,
       fun y => ⟨⟨y.1, y.2.2.2⟩, Prod.ext y.2.1 y.2.2.1⟩, fun x => rfl, fun y => rfl⟩
    have eJ : {j : J₁ // key' j = (r, k)} ≃ {j : κ // q j = r ∧ f j = k ∧ f j ≠ 0} :=
      ⟨fun x => ⟨x.1.1, (Prod.ext_iff.mp x.2).1, (Prod.ext_iff.mp x.2).2, x.1.2⟩,
       fun y => ⟨⟨y.1, y.2.2.2⟩, Prod.ext y.2.1 y.2.2.1⟩, fun x => rfl, fun y => rfl⟩
    rw [Fintype.card_congr eI, Fintype.card_congr eJ, Fintype.card_subtype, Fintype.card_subtype]
    by_cases hk : k = 0
    · subst hk
      rw [Finset.card_eq_zero.mpr, Finset.card_eq_zero.mpr] <;>
        simp [Finset.filter_eq_empty_iff]
    by_cases hr : r.Prime
    · have h1 : (Finset.univ.filter fun i => p i = r ∧ e i = k ∧ e i ≠ 0) =
          Finset.univ.filter fun i => p i = r ∧ e i = k := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b ▸ hk⟩⟩
      have h2 : (Finset.univ.filter fun j => q j = r ∧ f j = k ∧ f j ≠ 0) =
          Finset.univ.filter fun j => q j = r ∧ f j = k := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b, b ▸ hk⟩⟩
      rw [h1, h2]
      exact hceq r k hr (Nat.one_le_iff_ne_zero.mpr hk)
    · have h1 : (Finset.univ.filter fun i => p i = r ∧ e i = k ∧ e i ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hh => hr (by rw [← hh.1]; exact hp i)
      have h2 : (Finset.univ.filter fun j => q j = r ∧ f j = k ∧ f j ≠ 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ hh => hr (by rw [← hh.1]; exact hq j)
      rw [h1, h2]
      rfl
  let σ : I₁ ≃ J₁ := Equiv.ofFiberEquiv (f := key) (g := key') fun c => Fintype.equivOfCardEq (exists_place_above₆ c)
  have hσ : ∀ i : I₁, key' (σ i) = key i := fun i => Equiv.ofFiberEquiv_map _ i
  have hnm : ∀ i : I₁, p i.1 ^ e i.1 = q (σ i).1 ^ f (σ i).1 := by
    intro i
    have := hσ i
    simp only [key, key', Prod.ext_iff] at this
    rw [this.1, this.2]

  have hsubI : ∀ i : ι, ¬ (e i ≠ 0) → Subsingleton (ZMod (p i ^ e i)) := by
    intro i hi
    rw [not_not] at hi
    rw [hi, pow_zero]
    infer_instance
  have hsubJ : ∀ j : κ, ¬ (f j ≠ 0) → Subsingleton (ZMod (q j ^ f j)) := by
    intro j hj
    rw [not_not] at hj
    rw [hj, pow_zero]
    infer_instance
  let E1 : (∀ i, ZMod (p i ^ e i)) ≃+ (∀ i : I₁, ZMod (p i.1 ^ e i.1)) :=
    piSubtypeAddEquiv (fun i => ZMod (p i ^ e i)) (fun i => e i ≠ 0) hsubI
  let E2 : (∀ i : I₁, ZMod (p i.1 ^ e i.1)) ≃+ (∀ i : I₁, ZMod (q (σ i).1 ^ f (σ i).1)) :=
    AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hnm i)).toAddEquiv
  let E3 : (∀ i : I₁, ZMod (q (σ i).1 ^ f (σ i).1)) ≃+ (∀ j : J₁, ZMod (q j.1 ^ f j.1)) :=
    (LinearEquiv.piCongrLeft ℤ (fun j : J₁ => ZMod (q j.1 ^ f j.1)) σ).toAddEquiv
  let E4 : (∀ j, ZMod (q j ^ f j)) ≃+ (∀ j : J₁, ZMod (q j.1 ^ f j.1)) :=
    piSubtypeAddEquiv (fun j => ZMod (q j ^ f j)) (fun j => f j ≠ 0) hsubJ
  exact ⟨E1.trans (E2.trans (E3.trans E4.symm))⟩

end Match2

end FiniteAbelianTorsionCount

open FiniteAbelianTorsionCount in
theorem solution
    (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (h : ∀ N : ℕ, Nat.card (Submodule.torsionBy ℤ A (N : ℤ)) = Nat.card (Submodule.torsionBy ℤ B (N : ℤ))) :
    Nonempty (A ≃+ B) := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨fA⟩⟩ := exists_pi_zmod A
  obtain ⟨κ, hκ, q, hq, f, ⟨fB⟩⟩ := exists_pi_zmod B
  haveI : ∀ i, NeZero (p i ^ e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  haveI : ∀ j, NeZero (q j ^ f j) := fun j => ⟨pow_ne_zero _ (hq j).ne_zero⟩
  have hprof : ∀ N : ℕ, ∏ i, Nat.gcd N (p i ^ e i) = ∏ j, Nat.gcd N (q j ^ f j) := by
    intro N
    rw [← tors_pi_zmod, ← tors_pi_zmod, ← torsionCard_congr fA, ← torsionCard_congr fB]
    have := h N
    rwa [card_torsionBy_eq_tors, card_torsionBy_eq_tors] at this
  obtain ⟨E⟩ := nonempty_addEquiv_of_prod_gcd_eq p e q f hp hq hprof
  exact ⟨fA.trans (E.trans fB.symm)⟩
end S_AddCommGroup_nonempty_addEquiv_of_forall_natCard_torsionBy_eq
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem AddCommGroup.nonempty_addEquiv_of_forall_natCard_torsionBy_eq
    (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B]
    (h : ∀ N : ℕ, Nat.card (Submodule.torsionBy ℤ A (N : ℤ)) = Nat.card (Submodule.torsionBy ℤ B (N : ℤ))) :
    Nonempty (A ≃+ B) := by p2m_exact_reverting @_root_.FermatProofs.S_AddCommGroup_nonempty_addEquiv_of_forall_natCard_torsionBy_eq.solution
end
section
namespace FermatProofs.S_AddCommGroup_nonempty_addMonoidHom_zmod_addEquiv_of_forall_nsmul_eq_zero

set_option autoImplicit false

open scoped BigOperators

universe u

namespace PoleB1

theorem exists_addMonoidHom_injective_forall_nsmul_eq_zero_iff {M n : ℕ} [NeZero M] (hn : n ∣ M) :
    ∃ g : ZMod n →+ ZMod M, Function.Injective g ∧ ∀ y : ZMod M, n • y = 0 ↔ y ∈ Set.range g := by
  obtain ⟨q, hq⟩ := hn
  have hM : M ≠ 0 := NeZero.ne M
  have hn0 : n ≠ 0 := by rintro rfl; rw [zero_mul] at hq; exact hM hq
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hM hq
  haveI : NeZero n := ⟨hn0⟩
  have hkill : (zmultiplesHom (ZMod M) (q : ZMod M)) (n : ℤ) = 0 := by
    show (n : ℤ) • (q : ZMod M) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ← Nat.cast_mul, ← hq, ZMod.natCast_self]
  let g : ZMod n →+ ZMod M := ZMod.lift n ⟨zmultiplesHom (ZMod M) (q : ZMod M), hkill⟩
  have hg : ∀ z : ℤ, g (z : ZMod n) = ((z * q : ℤ) : ZMod M) := by
    intro z
    rw [show g (z : ZMod n) = (zmultiplesHom (ZMod M) (q : ZMod M)) z from ZMod.lift_coe n _ z]
    show z • (q : ZMod M) = _
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  refine ⟨g, ?_, ?_⟩
  · intro x₁ x₂ h
    obtain ⟨z₁, rfl⟩ := ZMod.intCast_surjective x₁
    obtain ⟨z₂, rfl⟩ := ZMod.intCast_surjective x₂
    rw [hg, hg] at h
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
    rw [← sub_mul, hq, Nat.cast_mul] at h
    exact Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hq0) h
  · intro y
    constructor
    · intro hy
      obtain ⟨w, rfl⟩ := ZMod.intCast_surjective y
      have : ((n * w : ℤ) : ZMod M) = 0 := by
        rw [Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul]; exact hy
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hq, Nat.cast_mul] at this
      obtain ⟨v, hv⟩ := Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hn0) this
      refine ⟨(v : ZMod n), ?_⟩
      rw [hg, mul_comm, ← hv]
    · rintro ⟨x, rfl⟩
      rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

def torsionSub (n : ℕ) (D : Type*) [AddCommGroup D] : AddSubgroup D where
  carrier := {y | n • y = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := by simp only [Set.mem_setOf_eq, nsmul_zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [neg_nsmul, ha, neg_zero]

theorem mem_torsionSub {n : ℕ} {D : Type*} [AddCommGroup D] (y : D) : y ∈ torsionSub n D ↔ n • y = 0 := Iff.rfl

noncomputable def homZModEquivTorsion (n : ℕ) (D : Type*) [AddCommGroup D] :
    (ZMod n →+ D) ≃+ torsionSub n D where
  toFun f := ⟨f 1, by rw [mem_torsionSub, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
  invFun y := ZMod.lift n ⟨zmultiplesHom D y.1, by
    show (n : ℤ) • y.1 = 0
    rw [natCast_zsmul]; exact y.2⟩
  left_inv f := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe]
    show z • f 1 = f z
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) from Int.cast_one.symm, ZMod.lift_coe]
    simp
  map_add' f f' := by
    apply Subtype.ext; rfl

theorem nonempty_addEquiv_hom_zmod_zmod {d n : ℕ} [NeZero d] (hn : n ∣ d) :
    Nonempty ((ZMod n →+ ZMod d) ≃+ ZMod n) := by
  obtain ⟨g, hinj, hrange⟩ := exists_addMonoidHom_injective_forall_nsmul_eq_zero_iff (M := d) hn

  have hTR : torsionSub n (ZMod d) = g.range := by
    ext y
    rw [mem_torsionSub, AddMonoidHom.mem_range, hrange]
    constructor <;> (rintro ⟨x, hx⟩; exact ⟨x, hx⟩)
  exact ⟨(homZModEquivTorsion n (ZMod d)).trans ((AddEquiv.addSubgroupCongr hTR).trans (AddMonoidHom.ofInjective hinj).symm)⟩

theorem nonempty_addEquiv_addMonoidHom_zmod (L : Type u) [AddCommGroup L] [Finite L] {d : ℕ} [NeZero d]
    (hd : ∀ x : L, d • x = 0) : Nonempty ((L →+ ZMod d) ≃+ L) := by
  classical
  obtain ⟨ι, hι, nn, hnn, ⟨eL⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' L

  let eP : L ≃ₗ[ℤ] ((i : ι) → ZMod (nn i)) :=
    eL.toIntLinearEquiv.trans (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (nn i)))

  have hdiv : ∀ i, nn i ∣ d := by
    intro i
    haveI : NeZero (nn i) := ⟨by have := hnn i; omega⟩
    have h1 : d • eP.symm (Pi.single i (1 : ZMod (nn i))) = 0 := hd _
    have h2 : d • (Pi.single i (1 : ZMod (nn i)) : (j : ι) → ZMod (nn j)) = 0 := by
      have := congrArg eP h1
      rwa [map_nsmul, LinearEquiv.apply_symm_apply, map_zero] at this
    have h3 := congrFun h2 i
    rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply] at h3
    exact (ZMod.natCast_eq_zero_iff d (nn i)).mp h3

  have hcomp : ∀ i, Nonempty ((ZMod (nn i) →ₗ[ℤ] ZMod d) ≃ₗ[ℤ] ZMod (nn i)) := fun i => by
    obtain ⟨e⟩ := nonempty_addEquiv_hom_zmod_zmod (d := d) (hdiv i)
    exact ⟨((addMonoidHomLequivInt (A := ZMod (nn i)) (B := ZMod d) ℤ).symm.trans e.toIntLinearEquiv)⟩
  have ec : ∀ i, (ZMod (nn i) →ₗ[ℤ] ZMod d) ≃ₗ[ℤ] ZMod (nn i) := fun i => (hcomp i).some

  let E1 : (L →+ ZMod d) ≃ₗ[ℤ] (L →ₗ[ℤ] ZMod d) := addMonoidHomLequivInt ℤ
  let E2 : (L →ₗ[ℤ] ZMod d) ≃ₗ[ℤ] (((i : ι) → ZMod (nn i)) →ₗ[ℤ] ZMod d) := LinearEquiv.congrLeft (ZMod d) ℤ eP
  let E3 : (((i : ι) → ZMod (nn i)) →ₗ[ℤ] ZMod d) ≃ₗ[ℤ] ((i : ι) → (ZMod (nn i) →ₗ[ℤ] ZMod d)) :=
    (LinearMap.lsum ℤ (fun i => ZMod (nn i)) ℤ).symm
  let E4 : ((i : ι) → (ZMod (nn i) →ₗ[ℤ] ZMod d)) ≃ₗ[ℤ] ((i : ι) → ZMod (nn i)) := LinearEquiv.piCongrRight ec
  exact ⟨(E1.trans (E2.trans (E3.trans (E4.trans eP.symm)))).toAddEquiv⟩

end PoleB1

theorem solution
    (L : Type u) [AddCommGroup L] [Finite L] (d : ℕ) [NeZero d] (hd : ∀ x : L, d • x = 0) :
    Nonempty ((L →+ ZMod d) ≃+ L) := by
  exact PoleB1.nonempty_addEquiv_addMonoidHom_zmod L hd
end S_AddCommGroup_nonempty_addMonoidHom_zmod_addEquiv_of_forall_nsmul_eq_zero
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem AddCommGroup.nonempty_addMonoidHom_zmod_addEquiv_of_forall_nsmul_eq_zero
    (L : Type u) [AddCommGroup L] [Finite L] (d : ℕ) [NeZero d] (hd : ∀ x : L, d • x = 0) :
    Nonempty ((L →+ ZMod d) ≃+ L) := by p2m_exact_reverting @_root_.FermatProofs.S_AddCommGroup_nonempty_addMonoidHom_zmod_addEquiv_of_forall_nsmul_eq_zero.solution
end
section
namespace FermatProofs.S_AddCommGroup_natCard_torsionBy_prod_eq_mul

set_option autoImplicit false

universe u v

theorem solution
    (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] (N : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (A × B) (N : ℤ)) =
      Nat.card (Submodule.torsionBy ℤ A (N : ℤ)) * Nat.card (Submodule.torsionBy ℤ B (N : ℤ)) := by
  rw [← Nat.card_prod]
  refine Nat.card_congr ⟨fun x => (⟨x.1.1, ?_⟩, ⟨x.1.2, ?_⟩), fun y => ⟨(y.1.1, y.2.1), ?_⟩, fun x => rfl, fun y => rfl⟩
  · have := x.2; rw [Submodule.mem_torsionBy_iff] at this ⊢; exact (Prod.ext_iff.mp this).1
  · have := x.2; rw [Submodule.mem_torsionBy_iff] at this ⊢; exact (Prod.ext_iff.mp this).2
  · rw [Submodule.mem_torsionBy_iff, Prod.smul_mk, Prod.mk_eq_zero]
    exact ⟨(Submodule.mem_torsionBy_iff _ _).mp y.1.2, (Submodule.mem_torsionBy_iff _ _).mp y.2.2⟩
end S_AddCommGroup_natCard_torsionBy_prod_eq_mul
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem AddCommGroup.natCard_torsionBy_prod_eq_mul
    (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] (N : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (A × B) (N : ℤ)) =
      Nat.card (Submodule.torsionBy ℤ A (N : ℤ)) * Nat.card (Submodule.torsionBy ℤ B (N : ℤ)) := by p2m_exact_reverting @_root_.FermatProofs.S_AddCommGroup_natCard_torsionBy_prod_eq_mul.solution
end
section
namespace FermatProofs.S_AddEquiv_nonempty_addEquiv_pi_zmod_of_prod_addMonoidHom_zmod

set_option autoImplicit false

open scoped BigOperators

theorem solution
    {g d : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    (L : Type) [AddCommGroup L] [Finite L]
    (e : L × (L →+ ZMod d) ≃+ (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) :
    Nonempty (L ≃+ ((i : Fin g) → ZMod (δ i))) := by
  classical
  haveI hd0 : NeZero d := ⟨by rw [← hδd]; exact Finset.prod_ne_zero_iff.2 fun i _ => NeZero.ne (δ i)⟩
  have hδdvd : ∀ i, δ i ∣ d := fun i => by rw [← hδd]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hdH : ∀ y : ((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)), d • y = 0 := by
    intro y
    have h1 : ∀ z : ((i : Fin g) → ZMod (δ i)), d • z = 0 := by
      intro z; funext i
      rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff d (δ i)).2 (hδdvd i), zero_mul]
    rw [Prod.smul_mk, h1, h1]; rfl
  have hdL : ∀ x : L, d • x = 0 := by
    intro x
    have h : d • (x, (0 : L →+ ZMod d)) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero, hdH]
    have h2 := congrArg Prod.fst h
    simpa using h2
  obtain ⟨φ⟩ := AddCommGroup.nonempty_addMonoidHom_zmod_addEquiv_of_forall_nsmul_eq_zero L d hdL
  let e2 : L × L ≃+ (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) :=
    (AddEquiv.prodCongr (AddEquiv.refl L) φ.symm).trans e

  have hcongr : ∀ (A C : Type) [AddCommGroup A] [AddCommGroup C] (f : A ≃+ C) (N : ℕ),
      Nat.card (Submodule.torsionBy ℤ A (N : ℤ)) = Nat.card (Submodule.torsionBy ℤ C (N : ℤ)) := by
    intro A C _ _ f N
    refine Nat.card_congr (f.toEquiv.subtypeEquiv fun x => ?_)
    change x ∈ Submodule.torsionBy ℤ A (N : ℤ) ↔ f x ∈ Submodule.torsionBy ℤ C (N : ℤ)
    rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, ← map_zsmul, f.map_eq_zero_iff]
  refine AddCommGroup.nonempty_addEquiv_of_forall_natCard_torsionBy_eq L ((i : Fin g) → ZMod (δ i)) fun N => ?_
  have h := hcongr _ _ e2 N
  rw [AddCommGroup.natCard_torsionBy_prod_eq_mul, AddCommGroup.natCard_torsionBy_prod_eq_mul] at h
  exact Nat.mul_self_inj.1 h
end S_AddEquiv_nonempty_addEquiv_pi_zmod_of_prod_addMonoidHom_zmod
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators

theorem AddEquiv.nonempty_addEquiv_pi_zmod_of_prod_addMonoidHom_zmod
    {g d : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    (L : Type) [AddCommGroup L] [Finite L]
    (e : L × (L →+ ZMod d) ≃+ (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) :
    Nonempty (L ≃+ ((i : Fin g) → ZMod (δ i))) := by p2m_exact_reverting @_root_.FermatProofs.S_AddEquiv_nonempty_addEquiv_pi_zmod_of_prod_addMonoidHom_zmod.solution
end
section
namespace FermatProofs.S_ZMod_exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate

set_option autoImplicit false

open scoped BigOperators

theorem solution
    {g d : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) →
      (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d)
    (hadd₁ : ∀ a b c, B (a + b) c = B a c + B b c) (hadd₂ : ∀ a b c, B a (b + c) = B a b + B a c)
    (halt : ∀ a, B a a = 0) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) :
    ∃ α : (((i : Fin g) → ZMod (δ i)) × (((i : Fin g) → ZMod (δ i)) →+ ZMod d)) ≃+
        (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))),
      ∀ (h h' : (i : Fin g) → ZMod (δ i)) (c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d),
        B (α (h, c)) (α (h', c')) = c h' - c' h := by
  classical
  haveI : NeZero d := ⟨by
    rw [← hδd]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => NeZero.ne (δ i))⟩

  let Bh : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) →+
      (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) →+ ZMod d :=
    AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (B a) (hadd₂ a)) (fun a b => by
      ext c; exact hadd₁ a b c)
  have hBh : ∀ a b, Bh a b = B a b := fun _ _ => rfl

  obtain ⟨L, instL, instLF, α, hα⟩ :=
    AddMonoidHom.exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate
      _ Bh (fun a => halt a) (fun a ha => hnd a ha)
  letI := instL
  letI := instLF

  obtain ⟨β⟩ := AddEquiv.nonempty_addEquiv_pi_zmod_of_prod_addMonoidHom_zmod δ hδd L α

  let γ₂ : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) ≃+ (L →+ ZMod d) :=
    { toFun := fun c => c.comp β.toAddMonoidHom
      invFun := fun c => c.comp β.symm.toAddMonoidHom
      left_inv := fun c => by ext x; simp
      right_inv := fun c => by ext x; simp
      map_add' := fun c c' => by ext x; simp }
  refine ⟨(AddEquiv.prodCongr β.symm γ₂).trans α, fun h h' c c' => ?_⟩
  have e1 : ((AddEquiv.prodCongr β.symm γ₂).trans α) (h, c) = α (β.symm h, c.comp β.toAddMonoidHom) := rfl
  have e2 : ((AddEquiv.prodCongr β.symm γ₂).trans α) (h', c') = α (β.symm h', c'.comp β.toAddMonoidHom) := rfl
  rw [e1, e2, ← hBh, hα]
  simp
end S_ZMod_exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate
end FermatProofs
end
section

set_option autoImplicit false

open scoped BigOperators

theorem ZMod.exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate
    {g d : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) →
      (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d)
    (hadd₁ : ∀ a b c, B (a + b) c = B a c + B b c) (hadd₂ : ∀ a b c, B a (b + c) = B a b + B a c)
    (halt : ∀ a, B a a = 0) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) :
    ∃ α : (((i : Fin g) → ZMod (δ i)) × (((i : Fin g) → ZMod (δ i)) →+ ZMod d)) ≃+
        (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))),
      ∀ (h h' : (i : Fin g) → ZMod (δ i)) (c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d),
        B (α (h, c)) (α (h', c')) = c h' - c' h := by p2m_exact_reverting @_root_.FermatProofs.S_ZMod_exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_symmCocycle_forall_mul_act_eq_smul_act_of_forall_act_comm
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj
attribute [-simp] AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem solution
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {K₁ : Type} [AddCommGroup K₁] [Fintype K₁]
    (x : K₁ → SchemeHomOver t u.f) (hx0 : x 0 = u.L.one t) (hx : ∀ k k' : K₁, x (k + k') = u.L.mul t (x k) (x k'))
    (θ₀ : K₁ → ThetaPt u.f u.L u.pol t) (hθ₀ : ∀ k : K₁, (θ₀ k).pt = x k)
    (hcomm : ∀ (k k' : K₁) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)), (θ₀ k).act ((θ₀ k').act s) = (θ₀ k').act ((θ₀ k).act s)) :
    ∃ c : K₁ → K₁ → Rˣ,
      (∀ (k k' : K₁) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)), (θ₀ k * θ₀ k').act s = baseScalar u.f t ((c k k' : Rˣ) : R) • (θ₀ (k + k')).act s) ∧
      (∀ k k' : K₁, c k k' = c k' k) ∧
      (∀ a b k : K₁, c a b * c (a + b) k = c b k * c a (b + k)) := by
  classical

  have hpt : ∀ k k' : K₁, ((θ₀ (k + k'))⁻¹ * (θ₀ k * θ₀ k')).pt = u.L.one t := by
    intro k k'
    simp only [ThetaPt.mul_pt, ThetaPt.inv_pt, hθ₀, ← hx]
    exact u.L.inv_mul_cancel t (x (k + k'))
  choose c hc using fun kk : K₁ × K₁ =>
    AlgebraicGeometry.PolarisedAbelianScheme.exists_units_forall_thetaPt_act_eq_smul_of_pt_eq_one u t ((θ₀ (kk.1 + kk.2))⁻¹ * (θ₀ kk.1 * θ₀ kk.2)) (hpt kk.1 kk.2)

  have hlin : ∀ (θ : ThetaPt u.f u.L u.pol t) (r : R) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)), θ.act (baseScalar u.f t r • s) = baseScalar u.f t r • θ.act s :=
    fun θ r s => (AlgebraicGeometry.Polarisation.ThetaPt.act_add_and_act_baseScalar_smul u.f u.L u.pol t θ).2 r s
  have hsurj : ∀ (θ : ThetaPt u.f u.L u.pol t) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)), ∃ s', θ.act s' = s := by
    intro θ s
    refine ⟨θ⁻¹.act s, ?_⟩
    rw [← AlgebraicGeometry.Polarisation.ThetaPt.mul_act, mul_inv_cancel, AlgebraicGeometry.Polarisation.ThetaPt.one_act]
  have hbsub : ∀ a b : R, baseScalar u.f t (a - b) = baseScalar u.f t a - baseScalar u.f t b := fun a b => (baseScalarHom u.f t).map_sub a b
  have hbmul : ∀ a b : R, baseScalar u.f t a * baseScalar u.f t b = baseScalar u.f t (a * b) := fun a b => ((baseScalarHom u.f t).map_mul a b).symm

  have hrel : ∀ (k k' : K₁) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)), (θ₀ k * θ₀ k').act s = baseScalar u.f t ((c (k, k') : Rˣ) : R) • (θ₀ (k + k')).act s := by
    intro k k' s
    have h1 : θ₀ k * θ₀ k' = θ₀ (k + k') * ((θ₀ (k + k'))⁻¹ * (θ₀ k * θ₀ k')) := by group
    rw [h1, AlgebraicGeometry.Polarisation.ThetaPt.mul_act, hc (k, k'), hlin]

  have hdescale : ∀ (θ : ThetaPt u.f u.L u.pol t) (a b : R),
      (∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤), baseScalar u.f t a • θ.act s = baseScalar u.f t b • θ.act s) → a = b := by
    intro θ a b h
    have h0 : ∀ s' : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤), baseScalar u.f t (a - b) • s' = 0 := by
      intro s'
      obtain ⟨s, rfl⟩ := hsurj θ s'
      rw [hbsub, sub_smul, sub_eq_zero]
      exact h s
    exact sub_eq_zero.mp (AlgebraicGeometry.PolarisedAbelianScheme.eq_zero_of_forall_baseScalar_smul_eq_zero u t (a - b) h0)
  refine ⟨fun k k' => c (k, k'), hrel, ?_, ?_⟩
  ·
    intro k k'
    apply Units.ext
    apply hdescale (θ₀ (k + k'))
    intro s
    have hkk : (θ₀ k * θ₀ k').act s = (θ₀ k' * θ₀ k).act s := by
      rw [AlgebraicGeometry.Polarisation.ThetaPt.mul_act, AlgebraicGeometry.Polarisation.ThetaPt.mul_act, hcomm]
    have := hrel k' k s
    rw [add_comm k' k] at this
    rw [← hrel k k' s, hkk, this]
  ·
    intro a b k
    apply Units.ext
    simp only [Units.val_mul]
    apply hdescale (θ₀ (a + b + k))
    intro s
    have hL : (θ₀ a * θ₀ b * θ₀ k).act s = baseScalar u.f t ((c (a, b) : R) * (c (a + b, k) : R)) • (θ₀ (a + b + k)).act s := by
      rw [AlgebraicGeometry.Polarisation.ThetaPt.mul_act (θ₀ a * θ₀ b) (θ₀ k) s, hrel a b, ← AlgebraicGeometry.Polarisation.ThetaPt.mul_act (θ₀ (a + b)) (θ₀ k) s, hrel (a + b) k s, smul_smul, hbmul]
    have hR : (θ₀ a * (θ₀ b * θ₀ k)).act s = baseScalar u.f t ((c (b, k) : R) * (c (a, b + k) : R)) • (θ₀ (a + b + k)).act s := by
      rw [AlgebraicGeometry.Polarisation.ThetaPt.mul_act (θ₀ a) (θ₀ b * θ₀ k) s, hrel b k s, hlin, ← AlgebraicGeometry.Polarisation.ThetaPt.mul_act (θ₀ a) (θ₀ (b + k)) s, hrel a (b + k) s, smul_smul, hbmul, ← add_assoc]
    rw [← hL, ← hR, mul_assoc]
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_symmCocycle_forall_mul_act_eq_smul_act_of_forall_act_comm
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ThetaLevel.Heis.instInv AlgebraicGeometry.ThetaLevel.Heis.Gam.instFinite AlgebraicGeometry.ThetaLevel.Heis.instMul AlgebraicGeometry.ThetaLevel.Heis.Gam.instFintype AlgebraicGeometry.ThetaLevel.Heis.instGroup AlgebraicGeometry.ThetaLevel.Heis.instDecidableEq AlgebraicGeometry.ThetaLevel.Heis.instOne AlgebraicGeometry.ThetaLevel.Heis.instFintype TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg
attribute [-instance] AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal
attribute [-simp] AlgebraicGeometry.ThetaLevel.Heis.theta_h AlgebraicGeometry.ThetaLevel.Heis.mk.injEq AlgebraicGeometry.ThetaLevel.Heis.one_k AlgebraicGeometry.ThetaLevel.Heis.mk.sizeOf_spec AlgebraicGeometry.ThetaLevel.Heis.mul_a AlgebraicGeometry.ThetaLevel.Heis.eta_a AlgebraicGeometry.ThetaLevel.Heis.mul_h AlgebraicGeometry.ThetaLevel.Heis.inv_k AlgebraicGeometry.ThetaLevel.Heis.mul_k AlgebraicGeometry.ThetaLevel.Heis.one_a AlgebraicGeometry.ThetaLevel.Heis.cen_a AlgebraicGeometry.ThetaLevel.Heis.one_h AlgebraicGeometry.ThetaLevel.Heis.theta_k AlgebraicGeometry.ThetaLevel.Heis.cen_k AlgebraicGeometry.ThetaLevel.Heis.theta_a AlgebraicGeometry.ThetaLevel.Heis.inv_h AlgebraicGeometry.ThetaLevel.diagOp_apply AlgebraicGeometry.ThetaLevel.Heis.cen_h AlgebraicGeometry.ThetaLevel.Heis.eta_h AlgebraicGeometry.ThetaLevel.shiftOp_apply AlgebraicGeometry.ThetaLevel.Heis.inv_a AlgebraicGeometry.ThetaLevel.Heis.eta_k AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq
attribute [-simp] AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_symmCocycle_forall_mul_act_eq_smul_act_of_forall_act_comm
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {K₁ : Type} [AddCommGroup K₁] [Fintype K₁]
    (x : K₁ → SchemeHomOver t u.f) (hx0 : x 0 = u.L.one t) (hx : ∀ k k' : K₁, x (k + k') = u.L.mul t (x k) (x k'))
    (θ₀ : K₁ → ThetaPt u.f u.L u.pol t) (hθ₀ : ∀ k : K₁, (θ₀ k).pt = x k)
    (hcomm : ∀ (k k' : K₁) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)), (θ₀ k).act ((θ₀ k').act s) = (θ₀ k').act ((θ₀ k).act s)) :
    ∃ c : K₁ → K₁ → Rˣ,
      (∀ (k k' : K₁) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)), (θ₀ k * θ₀ k').act s = baseScalar u.f t ((c k k' : Rˣ) : R) • (θ₀ (k + k')).act s) ∧
      (∀ k k' : K₁, c k k' = c k' k) ∧
      (∀ a b k : K₁, c a b * c (a + b) k = c b k * c a (b + k)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_symmCocycle_forall_mul_act_eq_smul_act_of_forall_act_comm.solution
end
section
namespace FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle

set_option autoImplicit false

universe u v

namespace SymmCocycSplit

variable {K : Type u} [AddCommGroup K] {A : Type v} [CommGroup A]

structure Cocyc (K : Type u) [AddCommGroup K] (A : Type v) [CommGroup A] where
  c : K → K → A
  symm : ∀ k k', c k k' = c k' k
  coc : ∀ k k' k'', c k k' * c (k + k') k'' = c k' k'' * c k (k' + k'')

namespace Cocyc

variable (C : Cocyc K A)

theorem c_zero_right (k : K) : C.c k 0 = C.c 0 0 := by
  have h := C.coc k 0 0
  rw [add_zero, zero_add] at h

  exact mul_right_cancel h

theorem c_zero_left (k : K) : C.c 0 k = C.c 0 0 := by
  rw [C.symm]; exact C.c_zero_right k

def map {A' : Type v} [CommGroup A'] (φ : A →* A') : Cocyc K A' where
  c := fun k k' => φ (C.c k k')
  symm := fun k k' => by rw [C.symm]
  coc := fun k k' k'' => by rw [← map_mul, ← map_mul, C.coc]

@[scoped simp] theorem map_c {A' : Type v} [CommGroup A'] (φ : A →* A') (k k' : K) : (C.map φ).c k k' = φ (C.c k k') := rfl

end Cocyc
p2m_reactivate "FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle.SymmCocycSplit.Cocyc"

def Tw (C : Cocyc K A) : Type (max u v) := A × K

namespace Tw

variable {C : Cocyc K A}

def mk (x : A) (k : K) : Tw C := (x, k)
def fstA (z : Tw C) : A := z.1
def sndK (z : Tw C) : K := z.2

@[scoped simp] theorem fstA_mk (x : A) (k : K) : fstA (mk (C := C) x k) = x := rfl
@[scoped simp] theorem sndK_mk (x : A) (k : K) : sndK (mk (C := C) x k) = k := rfl
theorem mk_fstA_sndK (z : Tw C) : mk z.fstA z.sndK = z := rfl

@[scoped ext] theorem ext {z w : Tw C} (h1 : z.fstA = w.fstA) (h2 : z.sndK = w.sndK) : z = w := Prod.ext h1 h2

scoped instance : CommGroup (Tw C) where
  mul z w := mk (z.fstA * w.fstA * C.c z.sndK w.sndK) (z.sndK + w.sndK)
  one := mk (C.c 0 0)⁻¹ 0
  inv z := mk (z.fstA⁻¹ * (C.c z.sndK (-z.sndK))⁻¹ * (C.c 0 0)⁻¹) (-z.sndK)
  mul_assoc z w t := by
    apply ext
    · show z.fstA * w.fstA * C.c z.sndK w.sndK * t.fstA * C.c (z.sndK + w.sndK) t.sndK =
        z.fstA * (w.fstA * t.fstA * C.c w.sndK t.sndK) * C.c z.sndK (w.sndK + t.sndK)
      have h := C.coc z.sndK w.sndK t.sndK
      calc z.fstA * w.fstA * C.c z.sndK w.sndK * t.fstA * C.c (z.sndK + w.sndK) t.sndK
          = z.fstA * w.fstA * t.fstA * (C.c z.sndK w.sndK * C.c (z.sndK + w.sndK) t.sndK) := by simp only [mul_assoc, mul_comm, mul_left_comm]
        _ = z.fstA * w.fstA * t.fstA * (C.c w.sndK t.sndK * C.c z.sndK (w.sndK + t.sndK)) := by rw [h]
        _ = _ := by simp only [mul_assoc, mul_comm, mul_left_comm]
    · show z.sndK + w.sndK + t.sndK = z.sndK + (w.sndK + t.sndK)
      exact add_assoc _ _ _
  one_mul z := by
    apply ext
    · show (C.c 0 0)⁻¹ * z.fstA * C.c 0 z.sndK = z.fstA
      rw [C.c_zero_left z.sndK, mul_right_comm, inv_mul_cancel, one_mul]
    · show 0 + z.sndK = z.sndK
      exact zero_add _
  mul_one z := by
    apply ext
    · show z.fstA * (C.c 0 0)⁻¹ * C.c z.sndK 0 = z.fstA
      rw [C.c_zero_right z.sndK, mul_assoc, inv_mul_cancel, mul_one]
    · show z.sndK + 0 = z.sndK
      exact add_zero _
  inv_mul_cancel z := by
    apply ext
    · show z.fstA⁻¹ * (C.c z.sndK (-z.sndK))⁻¹ * (C.c 0 0)⁻¹ * z.fstA * C.c (-z.sndK) z.sndK = (C.c 0 0)⁻¹
      rw [C.symm (-z.sndK) z.sndK]
      have h : z.fstA⁻¹ * (C.c z.sndK (-z.sndK))⁻¹ * (C.c 0 0)⁻¹ * z.fstA * C.c z.sndK (-z.sndK) =
          (z.fstA⁻¹ * z.fstA) * ((C.c z.sndK (-z.sndK))⁻¹ * C.c z.sndK (-z.sndK)) * (C.c 0 0)⁻¹ := by ac_rfl
      rw [h, inv_mul_cancel, inv_mul_cancel, one_mul, one_mul]
    · show -z.sndK + z.sndK = 0
      exact neg_add_cancel _
  mul_comm z w := by
    apply ext
    · show z.fstA * w.fstA * C.c z.sndK w.sndK = w.fstA * z.fstA * C.c w.sndK z.sndK
      rw [C.symm z.sndK w.sndK, mul_comm z.fstA w.fstA]
    · show z.sndK + w.sndK = w.sndK + z.sndK
      exact add_comm _ _

theorem mul_def (z w : Tw C) : z * w = mk (z.fstA * w.fstA * C.c z.sndK w.sndK) (z.sndK + w.sndK) := rfl
theorem one_def : (1 : Tw C) = mk (C.c 0 0)⁻¹ 0 := rfl
@[scoped simp] theorem fstA_mul (z w : Tw C) : (z * w).fstA = z.fstA * w.fstA * C.c z.sndK w.sndK := rfl
@[scoped simp] theorem sndK_mul (z w : Tw C) : (z * w).sndK = z.sndK + w.sndK := rfl
@[scoped simp] theorem fstA_one : (1 : Tw C).fstA = (C.c 0 0)⁻¹ := rfl
@[scoped simp] theorem sndK_one : (1 : Tw C).sndK = 0 := rfl
@[scoped simp] theorem sndK_inv (z : Tw C) : z⁻¹.sndK = -z.sndK := rfl
@[scoped simp] theorem fstA_inv (z : Tw C) : z⁻¹.fstA = z.fstA⁻¹ * (C.c z.sndK (-z.sndK))⁻¹ * (C.c 0 0)⁻¹ := rfl

def π : Tw C →* Multiplicative K where
  toFun z := Multiplicative.ofAdd z.sndK
  map_one' := rfl
  map_mul' _ _ := rfl

@[scoped simp] theorem π_apply (z : Tw C) : π z = Multiplicative.ofAdd z.sndK := rfl

theorem sndK_pow (z : Tw C) (n : ℕ) : (z ^ n).sndK = n • z.sndK := by
  have := map_pow (π (C := C)) z n
  simp only [π_apply] at this
  rw [← ofAdd_nsmul] at this
  exact Multiplicative.ofAdd.injective this

theorem sndK_prod {ι : Type} (s : Finset ι) (f : ι → Tw C) : (∏ i ∈ s, f i).sndK = ∑ i ∈ s, (f i).sndK := by
  have := map_prod (π (C := C)) f s
  simp only [π_apply] at this
  rw [← ofAdd_sum] at this
  exact Multiplicative.ofAdd.injective this

def ι : A →* Tw C where
  toFun x := mk (x * (C.c 0 0)⁻¹) 0
  map_one' := by apply ext <;> simp [one_def]
  map_mul' x y := by
    apply ext
    · show x * y * (C.c 0 0)⁻¹ = x * (C.c 0 0)⁻¹ * (y * (C.c 0 0)⁻¹) * C.c 0 0
      have h : x * (C.c 0 0)⁻¹ * (y * (C.c 0 0)⁻¹) * C.c 0 0 = x * y * (C.c 0 0)⁻¹ * ((C.c 0 0)⁻¹ * C.c 0 0) := by ac_rfl
      rw [h, inv_mul_cancel, mul_one]
    · show (0 : K) = 0 + 0
      rw [add_zero]

@[scoped simp] theorem fstA_ι (x : A) : (ι (C := C) x).fstA = x * (C.c 0 0)⁻¹ := rfl
@[scoped simp] theorem sndK_ι (x : A) : (ι (C := C) x).sndK = 0 := rfl

theorem eq_inclusion_of_snd_eq_zero (z : Tw C) (hz : z.sndK = 0) : z = ι (z.fstA * C.c 0 0) := by
  apply ext
  · simp
  · simpa using hz

def mapA {A' : Type v} [CommGroup A'] (φ : A →* A') : Tw C →* Tw (C.map φ) where
  toFun z := mk (φ z.fstA) z.sndK
  map_one' := by
    apply ext
    · show φ (C.c 0 0)⁻¹ = ((C.map φ).c 0 0)⁻¹; rw [map_inv]; rfl
    · rfl
  map_mul' z w := by
    apply ext
    · show φ (z.fstA * w.fstA * C.c z.sndK w.sndK) = φ z.fstA * φ w.fstA * (C.map φ).c z.sndK w.sndK
      rw [map_mul, map_mul]; rfl
    · rfl

@[scoped simp] theorem fst_mapCoefficients {A' : Type v} [CommGroup A'] (φ : A →* A') (z : Tw C) : (mapA φ z).fstA = φ z.fstA := rfl
@[scoped simp] theorem snd_mapCoefficients {A' : Type v} [CommGroup A'] (φ : A →* A') (z : Tw C) : (mapA φ z).sndK = z.sndK := rfl

end Tw
p2m_reactivate "FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle.SymmCocycSplit.Cocyc FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle.SymmCocycSplit.Tw"

end SymmCocycSplit
p2m_reactivate "FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle.SymmCocycSplit.Cocyc FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle.SymmCocycSplit.Tw FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle.SymmCocycSplit"

open SymmCocycSplit

theorem solution
    {K : Type u} [AddCommGroup K] [Finite K] {A : Type v} [CommGroup A] (c : K → K → A)
    (hsymm : ∀ k k', c k k' = c k' k) (hcoc : ∀ k k' k'', c k k' * c (k + k') k'' = c k' k'' * c k (k' + k'')) :
    ∃ (m : ℕ) (a : Fin m → A) (n : Fin m → ℕ), (∀ i, 0 < n i ∧ n i ∣ Nat.card K) ∧
      ∀ (A' : Type v) [CommGroup A'] (φ : A →* A'), (∀ i, ∃ α : A', α ^ (n i) = φ (a i)) →
        ∃ b : K → A', ∀ k k', φ (c k k') = b (k + k') * (b k)⁻¹ * (b k')⁻¹ := by
  classical

  obtain ⟨ι, _hι, N, hN, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' K
  haveI : ∀ i, NeZero (N i) := fun i => ⟨by have := hN i; omega⟩
  let C : Cocyc K A := ⟨c, hsymm, hcoc⟩

  let gen : ι → K := fun i => e.symm (DirectSum.of (fun i => ZMod (N i)) i 1)
  have hgen_ord : ∀ i, N i • gen i = 0 := by
    intro i
    show N i • e.symm (DirectSum.of (fun i => ZMod (N i)) i 1) = 0
    rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero, map_zero]
  have hdecomp : ∀ k : K, k = ∑ i, ((e k) i).val • gen i := by
    intro k
    apply e.injective
    rw [map_sum]
    conv_lhs => rw [← DirectSum.sum_univ_of (e k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    show DirectSum.of (fun i => ZMod (N i)) i ((e k) i) = e (((e k) i).val • e.symm (DirectSum.of (fun i => ZMod (N i)) i 1))
    rw [map_nsmul, AddEquiv.apply_symm_apply, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

  let m := Fintype.card ι
  let σ : Fin m ≃ ι := (Fintype.equivFin ι).symm
  let lift : ι → Tw C := fun i => Tw.mk 1 (gen i)
  let a : Fin m → A := fun j => C.c 0 0 * ((lift (σ j)) ^ (N (σ j))).fstA
  refine ⟨m, a, fun j => N (σ j), fun j => ⟨Nat.pos_of_ne_zero (NeZero.ne _), ?_⟩, ?_⟩
  ·
    have hord : addOrderOf (gen (σ j)) = N (σ j) := by
      have : addOrderOf (DirectSum.of (fun i => ZMod (N i)) (σ j) (1 : ZMod (N (σ j)))) = N (σ j) := by
        rw [addOrderOf_injective (DirectSum.of (fun i => ZMod (N i)) (σ j)) (DirectSum.of_injective _) 1]
        exact ZMod.addOrderOf_one _
      rw [← this]
      exact (AddEquiv.addOrderOf_eq e.symm _)
    show N (σ j) ∣ Nat.card K
    rw [← hord]
    exact addOrderOf_dvd_natCard _
  · intro A' _ φ hroots
    let C' : Cocyc K A' := C.map φ

    have key : ∀ i : ι, ∃ z : Tw C', z.sndK = gen i ∧ z ^ (N i) = 1 := by
      intro i
      obtain ⟨α, hα⟩ := hroots (σ.symm i)
      simp only [Equiv.apply_symm_apply] at hα

      refine ⟨Tw.mapA φ (lift i) * (Tw.ι α)⁻¹, ?_, ?_⟩
      · rw [Tw.sndK_mul, Tw.sndK_inv, Tw.sndK_ι, neg_zero, add_zero, Tw.snd_mapCoefficients]
        rfl
      · rw [mul_pow, inv_pow, ← map_pow, ← map_pow]
        have h1 : (Tw.mapA φ ((lift i) ^ N i) : Tw C') = Tw.ι (φ (a (σ.symm i))) := by
          have hz : (Tw.mapA φ ((lift i) ^ N i) : Tw C').sndK = 0 := by
            rw [Tw.snd_mapCoefficients, Tw.sndK_pow]
            show N i • gen i = 0
            exact hgen_ord i
          rw [Tw.eq_inclusion_of_snd_eq_zero _ hz]
          congr 1
          simp only [Tw.fst_mapCoefficients, a, Equiv.apply_symm_apply, map_mul]
          rw [mul_comm]; rfl
        rw [h1, ← hα, map_pow, mul_inv_cancel]
    choose z hz1 hz2 using key

    let s : K → Tw C' := fun k => ∏ i, (z i) ^ ((e k) i).val
    have hs_snd : ∀ k, (s k).sndK = k := by
      intro k
      show (∏ i, (z i) ^ ((e k) i).val).sndK = k
      rw [Tw.sndK_prod]
      conv_rhs => rw [hdecomp k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Tw.sndK_pow, hz1]
    have hpowmod : ∀ (i : ι) (n : ℕ), (z i) ^ n = (z i) ^ (n % N i) := by
      intro i n
      conv_lhs => rw [← Nat.mod_add_div n (N i), pow_add, pow_mul, hz2 i, one_pow, mul_one]
    have hs_mul : ∀ k k', s (k + k') = s k * s k' := by
      intro k k'
      show (∏ i, (z i) ^ ((e (k + k')) i).val) = (∏ i, (z i) ^ ((e k) i).val) * ∏ i, (z i) ^ ((e k') i).val
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← pow_add, map_add, DirectSum.add_apply, ZMod.val_add, ← hpowmod, hpowmod i (((e k) i).val + ((e k') i).val)]

    refine ⟨fun k => (s k).fstA, fun k k' => ?_⟩
    have h := congrArg Tw.fstA (hs_mul k k')
    rw [Tw.fstA_mul, hs_snd, hs_snd] at h

    show φ (c k k') = (s (k + k')).fstA * ((s k).fstA)⁻¹ * ((s k').fstA)⁻¹
    rw [h]
    show φ (c k k') = (s k).fstA * (s k').fstA * φ (c k k') * ((s k).fstA)⁻¹ * ((s k').fstA)⁻¹
    have hre : (s k).fstA * (s k').fstA * φ (c k k') * ((s k).fstA)⁻¹ * ((s k').fstA)⁻¹ =
        φ (c k k') * ((s k).fstA * ((s k).fstA)⁻¹) * ((s k').fstA * ((s k').fstA)⁻¹) := by ac_rfl
    rw [hre, mul_inv_cancel, mul_inv_cancel, mul_one, mul_one]
end S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle
end FermatProofs
end
section

set_option autoImplicit false

universe u v

theorem CommGroup.exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle
    {K : Type u} [AddCommGroup K] [Finite K] {A : Type v} [CommGroup A] (c : K → K → A)
    (hsymm : ∀ k k', c k k' = c k' k) (hcoc : ∀ k k' k'', c k k' * c (k + k') k'' = c k' k'' * c k (k' + k'')) :
    ∃ (m : ℕ) (a : Fin m → A) (n : Fin m → ℕ), (∀ i, 0 < n i ∧ n i ∣ Nat.card K) ∧
      ∀ (A' : Type v) [CommGroup A'] (φ : A →* A'), (∀ i, ∃ α : A', α ^ (n i) = φ (a i)) →
        ∃ b : K → A', ∀ k k', φ (c k k') = b (k + k') * (b k)⁻¹ * (b k')⁻¹ := by p2m_exact_reverting @_root_.FermatProofs.S_CommGroup_exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle.solution
end
section
namespace FermatProofs.S_AdjoinRoot_etale_and_finite_X_pow_sub_C_of_isUnit

set_option autoImplicit false

universe u

open Polynomial

namespace KummerEtaleSol

variable {R : Type u} [CommRing R]

noncomputable def kummerPair (n : ℕ) (u : R) (hn0 : n ≠ 0) (hn : IsUnit (n : R)) (hu : IsUnit u) :
    StandardEtalePair R where
  f := X ^ n - C u
  monic_f := monic_X_pow_sub_C u hn0
  g := 1
  cond := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn0
    refine ⟨C (↑hn.unit⁻¹ * ↑hu.unit⁻¹ : R) * X, - C (↑hu.unit⁻¹ : R), 0, ?_⟩
    have h1 : ((m + 1 : ℕ) : R) * (↑hn.unit⁻¹ : R) = 1 := hn.mul_val_inv
    have h2 : u * (↑hu.unit⁻¹ : R) = 1 := hu.mul_val_inv
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_zero, Nat.add_sub_cancel]
    set a : R := ↑hn.unit⁻¹ with ha
    set b : R := ↑hu.unit⁻¹ with hb
    calc C ((m + 1 : ℕ) : R) * X ^ m * (C (a * b) * X) + (X ^ (m + 1) - C u) * -C b
        = C (((m + 1 : ℕ) : R) * a) * C b * X ^ (m + 1) - C b * X ^ (m + 1) + C (u * b) := by
          simp only [C_mul]; ring
      _ = 1 := by rw [h1, h2, C_1]; ring

lemma kummerPair_f (n : ℕ) (u : R) (hn0 : n ≠ 0) (hn : IsUnit (n : R)) (hu : IsUnit u) :
    (kummerPair n u hn0 hn hu).f = X ^ n - C u := rfl

lemma kummerPair_g (n : ℕ) (u : R) (hn0 : n ≠ 0) (hn : IsUnit (n : R)) (hu : IsUnit u) :
    (kummerPair n u hn0 hn hu).g = 1 := rfl

noncomputable def kummerPresentation (n : ℕ) (u : R) (hn0 : n ≠ 0) (hn : IsUnit (n : R))
    (hu : IsUnit u) : StandardEtalePresentation R (AdjoinRoot (X ^ n - C u : R[X])) where
  __ := kummerPair n u hn0 hn hu
  x := AdjoinRoot.root (X ^ n - C u)
  hasMap := ⟨by rw [kummerPair_f, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
    by rw [kummerPair_g, map_one]; exact isUnit_one⟩
  lift_bijective := by
    set P := kummerPair n u hn0 hn hu with hP
    have hX : P.HasMap (AdjoinRoot.root (X ^ n - C u)) :=
      ⟨by rw [kummerPair_f, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
       by rw [kummerPair_g, map_one]; exact isUnit_one⟩

    let ψ : AdjoinRoot (X ^ n - C u : R[X]) →ₐ[R] P.Ring :=
      AdjoinRoot.liftAlgHom (X ^ n - C u) (Algebra.ofId R P.Ring) P.X
        (by have := P.hasMap_X.1; rwa [kummerPair_f] at this)
    have h1 : (P.lift _ hX).comp ψ = AlgHom.id R _ := by
      apply AdjoinRoot.algHom_ext
      simp [ψ, StandardEtalePair.lift_X]
    have h2 : ψ.comp (P.lift _ hX) = AlgHom.id R _ := by
      apply StandardEtalePair.hom_ext
      simp [ψ, StandardEtalePair.lift_X]
    exact (AlgEquiv.ofAlgHom (P.lift _ hX) ψ h1 h2).bijective

theorem isStandardEtale (n : ℕ) (u : R) (hn0 : n ≠ 0) (hn : IsUnit (n : R)) (hu : IsUnit u) :
    Algebra.IsStandardEtale R (AdjoinRoot (X ^ n - C u : R[X])) :=
  ⟨⟨kummerPresentation n u hn0 hn hu⟩⟩

end KummerEtaleSol

open KummerEtaleSol in
theorem solution
    {R : Type u} [CommRing R] (n : ℕ) (u : R) (hn : IsUnit (n : R)) (hu : IsUnit u) :
    Algebra.Etale R (AdjoinRoot (X ^ n - C u : R[X])) ∧
      Module.Finite R (AdjoinRoot (X ^ n - C u : R[X])) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  ·
    haveI : Subsingleton (AdjoinRoot (X ^ n - C u : R[X])) :=
      (algebraMap R (AdjoinRoot (X ^ n - C u : R[X]))).codomain_trivial
    refine ⟨?_, ?_⟩
    · exact Algebra.Etale.of_equiv
        ((AlgEquiv.ofBijective (Algebra.ofId R (AdjoinRoot (X ^ n - C u : R[X])))
          ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩))
    · exact Module.Finite.of_surjective (Algebra.linearMap R _)
        (fun y => ⟨0, Subsingleton.elim _ _⟩)
  · have hn0 : n ≠ 0 := by rintro rfl; simp at hn
    haveI : Algebra.IsStandardEtale R (AdjoinRoot (X ^ n - C u : R[X])) :=
      isStandardEtale n u hn0 hn hu
    exact ⟨inferInstance, (monic_X_pow_sub_C u hn0).finite_adjoinRoot⟩
end S_AdjoinRoot_etale_and_finite_X_pow_sub_C_of_isUnit
end FermatProofs
end
section

set_option autoImplicit false

universe u

open Polynomial

theorem AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit
    {R : Type u} [CommRing R] (n : ℕ) (u : R) (hn : IsUnit (n : R)) (hu : IsUnit u) :
    Algebra.Etale R (AdjoinRoot (X ^ n - C u : R[X])) ∧
      Module.Finite R (AdjoinRoot (X ^ n - C u : R[X])) := by p2m_exact_reverting @_root_.FermatProofs.S_AdjoinRoot_etale_and_finite_X_pow_sub_C_of_isUnit.solution
end
section
namespace FermatProofs.S_Algebra_exists_etale_faithfullyFlat_finite_forall_exists_units_pow_eq_of_isUnit

set_option autoImplicit false

universe u

open Polynomial

namespace KummerEtaleCover

theorem faithfullyFlat_of_free (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Free R M] (hM : Subsingleton R ∨ Nontrivial M) : Module.FaithfullyFlat R M := by
  rcases hM with hR | hM
  · rw [Module.FaithfullyFlat.iff_flat_and_proper_ideal]
    refine ⟨inferInstance, fun I hI => ?_⟩
    exact absurd (Subsingleton.elim I ⊤) hI
  · infer_instance

theorem step (R : Type u) [CommRing R] (n : ℕ) (hn : 0 < n) (hnu : IsUnit ((n : ℕ) : R)) (u : Rˣ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Module.Finite R R') (_ : Module.FaithfullyFlat R R')
      (_ : Algebra.Etale R R') (v : R'ˣ), v ^ n = Units.map (algebraMap R R' : R →* R') u := by
  classical
  let f : R[X] := X ^ n - C (u : R)
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C (u : R) hn.ne'
  obtain ⟨hE, hF⟩ := AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit n (u : R) hnu u.isUnit
  haveI : Algebra.Etale R (AdjoinRoot f) := hE
  haveI : Module.Finite R (AdjoinRoot f) := hF
  haveI : Module.Free R (AdjoinRoot f) := hf.free_adjoinRoot
  have hFF : Module.FaithfullyFlat R (AdjoinRoot f) := by
    refine faithfullyFlat_of_free R (AdjoinRoot f) ?_
    rcases subsingleton_or_nontrivial R with hR | hR
    · exact Or.inl hR
    · right

      have b := (AdjoinRoot.powerBasis' hf).basis
      have hdeg : 0 < f.natDegree := by rw [Polynomial.natDegree_X_pow_sub_C]; exact hn
      exact ⟨⟨b ⟨0, hdeg⟩, 0, b.ne_zero _⟩⟩

  have hroot : (AdjoinRoot.root f) ^ n = algebraMap R (AdjoinRoot f) (u : R) := by
    have h0 : AdjoinRoot.mk f f = 0 := AdjoinRoot.mk_self
    rw [show f = X ^ n - C (u : R) from rfl, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h0
    rw [h0]; rfl
  have hru : IsUnit (AdjoinRoot.root f) := by
    rw [← isUnit_pow_iff hn.ne', hroot]
    exact u.isUnit.map _
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, hF, hFF, hE, hru.unit, ?_⟩
  ext
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hroot]
  rfl

end KummerEtaleCover

open KummerEtaleCover

theorem solution
    (R : Type u) [CommRing R] {m : ℕ} (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) (hnu : ∀ i, IsUnit ((n i : ℕ) : R))
    (u : Fin m → Rˣ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Module.Finite R R') (_ : Module.FaithfullyFlat R R')
      (_ : Algebra.Etale R R') (v : Fin m → R'ˣ),
      ∀ i, (v i) ^ (n i) = Units.map (algebraMap R R' : R →* R') (u i) := by
  classical
  induction m with
  | zero =>
      refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
      obtain ⟨R₁, _, _, hF₁, hFF₁, hE₁, v, hv⟩ :=
        ih (fun i => n i.castSucc) (fun i => hn i.castSucc) (fun i => hnu i.castSucc) (fun i => u i.castSucc)

      obtain ⟨R', _, _, hF', hFF', hE', w, hw⟩ :=
        step R₁ (n (Fin.last m)) (hn _)
          (by have h := (hnu (Fin.last m)).map (algebraMap R R₁); rwa [map_natCast] at h)
          (Units.map (algebraMap R R₁ : R →* R₁) (u (Fin.last m)))
      letI : Algebra R R' := ((algebraMap R₁ R').comp (algebraMap R R₁)).toAlgebra
      haveI : IsScalarTower R R₁ R' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      haveI : Module.Finite R R' := Module.Finite.trans R₁ R'
      haveI : Module.FaithfullyFlat R R' := Module.FaithfullyFlat.trans R R₁ R'
      haveI : Algebra.Etale R R' := Algebra.Etale.comp R R₁ R'
      refine ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        Fin.lastCases w (fun j => Units.map (algebraMap R₁ R' : R₁ →* R') (v j)), ?_⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.lastCases_last]
        rw [hw, ← MonoidHom.comp_apply, ← Units.map_comp]
        rfl
      · simp only [Fin.lastCases_castSucc]
        rw [← map_pow, hv, ← MonoidHom.comp_apply, ← Units.map_comp]
        rfl
end S_Algebra_exists_etale_faithfullyFlat_finite_forall_exists_units_pow_eq_of_isUnit
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Algebra.exists_etale_faithfullyFlat_finite_forall_exists_units_pow_eq_of_isUnit
    (R : Type u) [CommRing R] {m : ℕ} (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) (hnu : ∀ i, IsUnit ((n i : ℕ) : R))
    (u : Fin m → Rˣ) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Module.Finite R R') (_ : Module.FaithfullyFlat R R')
      (_ : Algebra.Etale R R') (v : Fin m → R'ˣ),
      ∀ i, (v i) ^ (n i) = Units.map (algebraMap R R' : R →* R') (u i) := by p2m_exact_reverting @_root_.FermatProofs.S_Algebra_exists_etale_faithfullyFlat_finite_forall_exists_units_pow_eq_of_isUnit.solution
end
section
namespace FermatProofs.S_CommRing_exists_etale_faithfullyFlat_units_eq_mul_inv_mul_inv_of_symm_of_cocycle_of_isUnit_card

set_option autoImplicit false

theorem solution
    (R : Type) [CommRing R] {K : Type} [AddCommGroup K] [Fintype K]
    (hK : IsUnit ((Fintype.card K : ℕ) : R))
    (c : K → K → Rˣ) (hsymm : ∀ a b : K, c a b = c b a)
    (hcocycle : ∀ a b k : K, c a b * c (a + b) k = c b k * c a (b + k)) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R'), Module.FaithfullyFlat R R' ∧ Algebra.Etale R R' ∧
      ∃ b : K → R'ˣ, ∀ k k' : K,
        Units.map (algebraMap R R').toMonoidHom (c k k') = b (k + k') * (b k)⁻¹ * (b k')⁻¹ := by
  classical
  obtain ⟨m, a, n, hn, H⟩ :=
    CommGroup.exists_forall_monoidHom_exists_apply_eq_mul_inv_mul_inv_of_symm_of_cocycle c hsymm hcocycle
  have hnu : ∀ i, IsUnit ((n i : ℕ) : R) := by
    intro i
    obtain ⟨q, hq⟩ := (hn i).2
    rw [Nat.card_eq_fintype_card] at hq
    have : ((Fintype.card K : ℕ) : R) = (n i : R) * (q : R) := by rw [hq, Nat.cast_mul]
    exact isUnit_of_mul_isUnit_left (by rw [← this]; exact hK)
  obtain ⟨R', _, _, _, _, _, v, hv⟩ :=
    Algebra.exists_etale_faithfullyFlat_finite_forall_exists_units_pow_eq_of_isUnit R n (fun i => (hn i).1) hnu a
  obtain ⟨b, hb⟩ := H R'ˣ (Units.map (algebraMap R R' : R →* R')) (fun i => ⟨v i, hv i⟩)
  exact ⟨R', inferInstance, inferInstance, inferInstance, inferInstance, b, hb⟩
end S_CommRing_exists_etale_faithfullyFlat_units_eq_mul_inv_mul_inv_of_symm_of_cocycle_of_isUnit_card
end FermatProofs
end
section

set_option autoImplicit false

theorem CommRing.exists_etale_faithfullyFlat_units_eq_mul_inv_mul_inv_of_symm_of_cocycle_of_isUnit_card
    (R : Type) [CommRing R] {K : Type} [AddCommGroup K] [Fintype K]
    (hK : IsUnit ((Fintype.card K : ℕ) : R))
    (c : K → K → Rˣ) (hsymm : ∀ a b : K, c a b = c b a)
    (hcocycle : ∀ a b k : K, c a b * c (a + b) k = c b k * c a (b + k)) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R'), Module.FaithfullyFlat R R' ∧ Algebra.Etale R R' ∧
      ∃ b : K → R'ˣ, ∀ k k' : K,
        Units.map (algebraMap R R').toMonoidHom (c k k') = b (k + k') * (b k)⁻¹ * (b k')⁻¹ := by p2m_exact_reverting @_root_.FermatProofs.S_CommRing_exists_etale_faithfullyFlat_units_eq_mul_inv_mul_inv_of_symm_of_cocycle_of_isUnit_card.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_comparison_monoidHom_of_ringHom

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

namespace P1Sol

theorem mul_val_congr {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)
    {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of R)} (h : t₁ = t₂)
    (x₁ y₁ : SchemeHomOver t₁ f) (x₂ y₂ : SchemeHomOver t₂ f) (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) :
    (L.mul t₁ x₁ y₁).1 = (L.mul t₂ x₂ y₂).1 := by
  subst h
  obtain rfl : x₁ = x₂ := Subtype.ext hx
  obtain rfl : y₁ = y₂ := Subtype.ext hy
  rfl

theorem main
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R R' : Type} [CommRing R] [CommRing R'] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R') :
    ∃ (b : pullback f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ⟶ pullback f t)
      (_ : b ≫ pullback.fst f t = pullback.fst f (Spec.map (CommRingCat.ofHom ψ) ≫ t))
      (_ : b ≫ pullback.snd f t = pullback.snd f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ Spec.map (CommRingCat.ofHom ψ))
      (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
        (Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj 𝓛)
      (β : ThetaPt f L 𝓛 t →* ThetaPt f L 𝓛 (Spec.map (CommRingCat.ofHom ψ) ≫ t)),
      (∀ θ : ThetaPt f L 𝓛 t, (β θ).pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ (θ : ThetaPt f L 𝓛 t) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (β θ).act (c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b s :
            Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (θ.act s) :
            Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ u : Rˣ, β (ThetaPt.ofScalar u) = ThetaPt.ofScalar (Units.map (ψ : R →* R') u)) := by
  have hS : Spec.map (CommRingCat.ofHom (RingHom.id S)) = 𝟙 _ := by rw [CommRingCat.ofHom_id, Spec.map_id]

  let t' := Spec.map (CommRingCat.ofHom ψ) ≫ t
  let b : pullback f t' ⟶ pullback f t :=
    pullback.lift (pullback.fst f t') (pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ))
      (by rw [pullback.condition, Category.assoc])
  have hb₁ : b ≫ pullback.fst f t = pullback.fst f t' := pullback.lift_fst _ _ _
  have hb₂ : b ≫ pullback.snd f t = pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ) := pullback.lift_snd _ _ _
  let c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
      (Scheme.Modules.pullback (pullback.fst f t')).obj 𝓛 :=
    (Scheme.Modules.pullbackComp b (pullback.fst f t)).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr hb₁).app 𝓛

  have hg : IsPullback (𝟙 A) f f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
    rw [hS]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have hmul : ∀ {T : Scheme.{0}} (t'' : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t'' f),
      (L.mul t'' x y).1 ≫ 𝟙 A =
        (L.mul (t'' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)))
          ⟨x.1 ≫ 𝟙 A, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
          ⟨y.1 ≫ 𝟙 A, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1 := by
    intro T t'' x y
    rw [Category.comp_id]
    exact mul_val_congr L (by rw [hS, Category.comp_id]) x y _ _ (by simp) (by simp)
  have hr : Spec.map (CommRingCat.ofHom ψ) ≫ t = t' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)) := by
    rw [hS, Category.comp_id]
  obtain ⟨β, hpt, hact, hsc, -⟩ :=
    AlgebraicGeometry.Polarisation.ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback (RingHom.id S) L L (𝟙 A) hg
      hmul 𝓛 𝓛 t t' ψ hr b (by rw [hb₁, Category.comp_id]) hb₂ c
  refine ⟨b, hb₁, hb₂, c, β, fun θ => ?_, hact, hsc⟩
  have := hpt θ
  rwa [Category.comp_id] at this

end P1Sol

theorem solution
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R R' : Type} [CommRing R] [CommRing R'] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R') :
    ∃ (b : pullback f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ⟶ pullback f t)
      (_ : b ≫ pullback.fst f t = pullback.fst f (Spec.map (CommRingCat.ofHom ψ) ≫ t))
      (_ : b ≫ pullback.snd f t = pullback.snd f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ Spec.map (CommRingCat.ofHom ψ))
      (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
        (Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj 𝓛)
      (β : ThetaPt f L 𝓛 t →* ThetaPt f L 𝓛 (Spec.map (CommRingCat.ofHom ψ) ≫ t)),
      (∀ θ : ThetaPt f L 𝓛 t, (β θ).pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ (θ : ThetaPt f L 𝓛 t) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (β θ).act (c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b s :
            Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (θ.act s) :
            Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ u : Rˣ, β (ThetaPt.ofScalar u) = ThetaPt.ofScalar (Units.map (ψ : R →* R') u)) :=
  P1Sol.main L 𝓛 t ψ
end S_AlgebraicGeometry_Polarisation_ThetaPt_exists_comparison_monoidHom_of_ringHom
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Polarisation.ThetaPt.exists_comparison_monoidHom_of_ringHom
    {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
    (L : RelativeGroupLaw S f) (𝓛 : A.Modules)
    {R R' : Type} [CommRing R] [CommRing R'] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R') :
    ∃ (b : pullback f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ⟶ pullback f t)
      (_ : b ≫ pullback.fst f t = pullback.fst f (Spec.map (CommRingCat.ofHom ψ) ≫ t))
      (_ : b ≫ pullback.snd f t = pullback.snd f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ Spec.map (CommRingCat.ofHom ψ))
      (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
        (Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj 𝓛)
      (β : ThetaPt f L 𝓛 t →* ThetaPt f L 𝓛 (Spec.map (CommRingCat.ofHom ψ) ≫ t)),
      (∀ θ : ThetaPt f L 𝓛 t, (β θ).pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ (θ : ThetaPt f L 𝓛 t) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (β θ).act (c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b s :
            Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (θ.act s) :
            Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ u : Rˣ, β (ThetaPt.ofScalar u) = ThetaPt.ofScalar (Units.map (ψ : R →* R') u)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_comparison_monoidHom_of_ringHom.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_levelLift_of_forall_act_comm
attribute [-instance] TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder
attribute [-instance] AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype
attribute [-instance] ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth
attribute [-instance] AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions
attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField
attribute [-instance] AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype
attribute [-instance] AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR int_three_isPrime int_bot_isPrime AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-simp] AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj
attribute [-simp] AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app
attribute [-simp] AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right
attribute [-simp] AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal
attribute [-simp] AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase
attribute [-simp] AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single
attribute [-simp] ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one
attribute [-simp] ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc
attribute [-simp] AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
attribute [-simp] ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc
attribute [-simp] AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff
attribute [-simp] ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace EtaleLevelLift

open Opposite

variable {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
  {R R' : Type} [CommRing R] [CommRing R'] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (ψ : R →+* R')
  (bb : pullback u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ⟶ pullback u.f t)
  (cc : (Scheme.Modules.pullback bb).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) ≅
    (Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj u.pol)

noncomputable def m (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)) : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj u.pol, ⊤) :=
  cc.hom.app ⊤ (Scheme.Modules.pullbackLocalSection bb s :
    Γ((Scheme.Modules.pullback bb).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol), ⊤))

theorem m_baseScalar_smul
    (hbb₁ : bb ≫ pullback.fst u.f t = pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))
    (hbb₂ : bb ≫ pullback.snd u.f t = pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ Spec.map (CommRingCat.ofHom ψ))
    (r : R) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)) :
    m u t ψ bb cc (baseScalar u.f t r • s) = baseScalar u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t) (ψ r) • m u t ψ bb cc s := by
  have key : (bb.app ⊤).hom (baseScalar u.f t r) = baseScalar u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t) (ψ r) := by
    have e1 := Scheme.Hom.comp_app bb (pullback.snd u.f t) ⊤
    rw [hbb₂, Scheme.Hom.comp_app] at e1
    have e4 := congrArg (fun k => k.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) e1
    have e2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ)
    have e3 := congrArg (fun k => k.hom r) e2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e3
    show (bb.app ⊤).hom ((pullback.snd u.f t).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) =
      (pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom (ψ r))
    refine e4.symm.trans ?_
    rw [e3]
    rfl
  unfold m
  rw [Scheme.Modules.pullbackLocalSection_smul]
  refine (Scheme.Modules.Hom.app_smul _ _ _).trans ?_
  rw [key]

theorem act_eq_of_forall_act_m_eq
    (hbb₁ : bb ≫ pullback.fst u.f t = pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))
    (hbb₂ : bb ≫ pullback.snd u.f t = pullback.snd u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t) ≫ Spec.map (CommRingCat.ofHom ψ))
    (θ₁ θ₂ : ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom ψ) ≫ t))
    (h : ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤), θ₁.act (m u t ψ bb cc s) = θ₂.act (m u t ψ bb cc s)) :
    ∀ s' : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t))).obj u.pol, ⊤), θ₁.act s' = θ₂.act s' := by
  classical
  intro s'

  let t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S) := Spec.map (CommRingCat.ofHom ψ) ≫ t
  let fR : pullback u.f t ⟶ Spec (CommRingCat.of R) := pullback.snd u.f t
  let fR' : pullback u.f t' ⟶ Spec (CommRingCat.of R') := pullback.snd u.f t'
  let 𝓛R : (pullback u.f t).Modules := (Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol
  have hAR : AbelianSchemePropertyBundle R fR :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.of_isPullback u.bundle (IsPullback.of_hasPullback u.f t)
  have hinvR : Scheme.Modules.IsInvertible 𝓛R := u.pol_isInvertible.pullback _

  let φ₀ : S →+* R := (Spec.preimage t).hom
  have ht : Spec.map (CommRingCat.ofHom φ₀) = t := by
    show Spec.map (CommRingCat.ofHom (Spec.preimage t).hom) = t
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  have hcart₀ : IsPullback (pullback.fst u.f t) fR u.f (Spec.map (CommRingCat.ofHom φ₀)) := by
    rw [ht]; exact IsPullback.of_hasPullback u.f t
  have hvaR : Scheme.Modules.ClosedImmersionBySections 𝓛R fR :=
    AlgebraicGeometry.Scheme.Modules.ClosedImmersionBySections.pullback_of_isPullback φ₀ (pullback.fst u.f t) hcart₀ u.pol_veryAmple

  have norms_le_uniformBound : IsPullback (bb ≫ pullback.fst u.f t) fR' u.f (Spec.map (CommRingCat.ofHom ψ) ≫ t) := by
    rw [hbb₁]; exact IsPullback.of_hasPullback u.f t'
  have hgA : IsPullback bb fR' fR (Spec.map (CommRingCat.ofHom ψ)) :=
    IsPullback.of_right norms_le_uniformBound hbb₂ (IsPullback.of_hasPullback u.f t)

  letI instR : Module R Γ(𝓛R, ⊤) := Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ fR.appTop).hom
  letI instR' : Module R' Γ((Scheme.Modules.pullback bb).obj 𝓛R, bb ⁻¹ᵁ ⊤) :=
    Module.compHom _ ((Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ fR'.appLE ⊤ (bb ⁻¹ᵁ ⊤) le_top).hom
  letI : Algebra R R' := ψ.toAlgebra

  obtain ⟨⟨hfin, -⟩, -, -, -⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.sections_finite_projective_basis_pullback_universe_zero
      (u.L.baseChange t) hAR 𝓛R hinvR hvaR
  obtain ⟨nσ, σ, hσ⟩ := @Module.Finite.exists_fin R Γ(𝓛R, ⊤) _ _ instR hfin

  have hbc := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_linearEquiv_tensor_sections_pullback_universe_zero
      (u.L.baseChange t) hAR 𝓛R hinvR hvaR R' ψ (pullback u.f t') fR' bb hgA
  let tt : Γ((Scheme.Modules.pullback bb).obj 𝓛R, bb ⁻¹ᵁ ⊤) := cc.inv.app ⊤ s'
  obtain ⟨coef, hcoef⟩ :=
    AlgebraicGeometry.Scheme.Modules.forall_exists_eq_sum_smul_pullbackLocalSection_of_span_eq_top_of_linearEquiv_tensorProduct
      fR 𝓛R σ hσ R' ψ (pullback u.f t') fR' bb hgA hbc tt

  have hs' : s' = cc.hom.app ⊤ tt := by
    show s' = (cc.inv.app ⊤ ≫ cc.hom.app ⊤) s'
    rw [← Scheme.Modules.Hom.comp_app, cc.inv_hom_id, Scheme.Modules.Hom.id_app]
    rfl

  have hscal : ∀ r : R', ((Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ fR'.appLE ⊤ (bb ⁻¹ᵁ ⊤) le_top).hom r =
      baseScalar u.f t' r := by
    intro r
    show (fR'.appLE ⊤ (bb ⁻¹ᵁ ⊤) le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r) =
      (pullback.snd u.f t').appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R')).inv.hom r)
    congr 2
    exact (Scheme.Hom.app_eq_appLE fR' (U := ⊤)).symm
  have hdec : s' = ∑ i, baseScalar u.f t' (coef i) • m u t ψ bb cc (σ i) := by
    rw [hs', hcoef]
    refine (map_sum (ConcreteCategory.hom (Scheme.Modules.Hom.app cc.hom ⊤)) _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Scheme.Modules.Hom.app_smul cc.hom (U := ⊤) _ _).trans ?_
    exact congrArg (fun a : Γ(pullback u.f t', ⊤) =>
      a • (ConcreteCategory.hom (Scheme.Modules.Hom.app cc.hom ⊤)) (Scheme.Modules.pullbackLocalSection bb (σ i))) (hscal (coef i))

  have hlin : ∀ (θ : ThetaPt u.f u.L u.pol t') (c : Fin nσ → R')
      (v : Fin nσ → Γ((Scheme.Modules.pullback (pullback.fst u.f t')).obj u.pol, ⊤)),
      θ.act (∑ i, baseScalar u.f t' (c i) • v i) = ∑ i, baseScalar u.f t' (c i) • θ.act (v i) := by
    intro θ c v
    obtain ⟨hadd, hsmul⟩ := AlgebraicGeometry.Polarisation.ThetaPt.act_add_and_act_baseScalar_smul u.f u.L u.pol t' θ
    have h0 : θ.act 0 = 0 := by
      have h2 : θ.act 0 + θ.act 0 = θ.act 0 + 0 := by rw [add_zero, ← hadd, add_zero]
      exact add_left_cancel h2
    induction (Finset.univ : Finset (Fin nσ)) using Finset.induction_on with
    | empty => simp [h0]
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, hsmul, ih]
  rw [hdec, hlin θ₁, hlin θ₂]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

end EtaleLevelLift

set_option maxHeartbeats 3200000 in
theorem solution
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {K₁ : Type} [AddCommGroup K₁] [Fintype K₁] (hK : IsUnit ((Fintype.card K₁ : ℕ) : R))
    (x : K₁ → SchemeHomOver t u.f) (hx0 : x 0 = u.L.one t) (hx : ∀ k k' : K₁, x (k + k') = u.L.mul t (x k) (x k'))
    (θ₀ : K₁ → ThetaPt u.f u.L u.pol t) (hθ₀ : ∀ k : K₁, (θ₀ k).pt = x k)
    (hcomm : ∀ (k k' : K₁) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)),
      (θ₀ k).act ((θ₀ k').act s) = (θ₀ k').act ((θ₀ k).act s)) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R'), Module.FaithfullyFlat R R' ∧ Algebra.Etale R R' ∧
      ∃ lift : K₁ → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t),
        lift 0 = 1 ∧ (∀ k k' : K₁, lift (k + k') = lift k * lift k') ∧
        (∀ k : K₁, (lift k).pt.1 = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ (x k).1) := by
  classical
  obtain ⟨c, hc, hsymm, hcoc⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_symmCocycle_forall_mul_act_eq_smul_act_of_forall_act_comm u t x hx0 hx θ₀ hθ₀ hcomm
  obtain ⟨R', _, _, hff, het, b, hb⟩ :=
    CommRing.exists_etale_faithfullyFlat_units_eq_mul_inv_mul_inv_of_symm_of_cocycle_of_isUnit_card R hK c hsymm hcoc
  obtain ⟨bb, hbb₁, hbb₂, cc, β, hβpt, hβact, hβsc⟩ :=
    ThetaPt.exists_comparison_monoidHom_of_ringHom u.L u.pol t (algebraMap R R')

  have hsm' : ∀ (θ : ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t)) (r : R') (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t))).obj u.pol, ⊤)),
      θ.act (baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t) r • s) = baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t) r • θ.act s :=
    fun θ => (ThetaPt.act_add_and_act_baseScalar_smul u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t) θ).2
  have hbmul' : ∀ a₁ a₂ : R', baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t) (a₁ * a₂) = baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t) a₁ * baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t) a₂ := fun a₁ a₂ => by
    rw [← baseScalarHom_apply, ← baseScalarHom_apply, ← baseScalarHom_apply, map_mul]
  have hβm : ∀ (θ : ThetaPt u.f u.L u.pol t) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)),
      (β θ).act (EtaleLevelLift.m u t (algebraMap R R') bb cc s) = EtaleLevelLift.m u t (algebraMap R R') bb cc (θ.act s) := fun θ s => hβact θ s

  have hkey : ∀ k k' : K₁, ((b k' : R'ˣ) : R') * ((b k : R'ˣ) : R') * algebraMap R R' ((c k k' : Rˣ) : R) = ((b (k + k') : R'ˣ) : R') := by
    intro k k'
    have h : algebraMap R R' ((c k k' : Rˣ) : R) = ((b (k + k') : R'ˣ) : R') * ((b k)⁻¹ : R'ˣ) * ((b k')⁻¹ : R'ˣ) := by
      have := congrArg Units.val (hb k k'); simpa using this
    rw [h]
    have e1 : ((b k' : R'ˣ) : R') * ((b k : R'ˣ) : R') * (((b (k + k') : R'ˣ) : R') * ((b k)⁻¹ : R'ˣ) * ((b k')⁻¹ : R'ˣ)) =
        ((b (k + k') : R'ˣ) : R') * (((b k : R'ˣ) : R') * ((b k)⁻¹ : R'ˣ)) * (((b k' : R'ˣ) : R') * ((b k')⁻¹ : R'ˣ)) := by ring
    rw [e1, Units.mul_inv, Units.mul_inv, mul_one, mul_one]

  have hl : ∀ k : K₁, (ThetaPt.ofScalar (b k) * β (θ₀ k)).pt = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) rfl (x k) := by
    intro k
    apply Subtype.ext
    rw [ThetaPt.mul_pt, ThetaPt.ofScalar_pt, u.L.one_mul, hβpt, hθ₀, GoodReductionJacobian.schemeHomOverComp_coe]

  have hmul : ∀ k k' : K₁, (ThetaPt.ofScalar (b (k + k')) * β (θ₀ (k + k'))) =
      (ThetaPt.ofScalar (b k) * β (θ₀ k)) * (ThetaPt.ofScalar (b k') * β (θ₀ k')) := by
    intro k k'
    apply AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t)
    · rw [hl (k + k'), ThetaPt.mul_pt, hl k, hl k', ← u.L.mul_natural, ← hx]
    · refine EtaleLevelLift.act_eq_of_forall_act_m_eq u t (algebraMap R R') bb cc hbb₁ hbb₂ _ _ (fun s => ?_)

      rw [ThetaPt.mul_act (ThetaPt.ofScalar (b (k + k'))) (β (θ₀ (k + k'))), hβm, ThetaPt.ofScalar_act]

      rw [ThetaPt.mul_act (ThetaPt.ofScalar (b k) * β (θ₀ k)) (ThetaPt.ofScalar (b k') * β (θ₀ k')),
        ThetaPt.mul_act (ThetaPt.ofScalar (b k')) (β (θ₀ k')), hβm, ThetaPt.ofScalar_act, hsm',
        ThetaPt.mul_act (ThetaPt.ofScalar (b k)) (β (θ₀ k)), hβm, ThetaPt.ofScalar_act, ← ThetaPt.mul_act (θ₀ k) (θ₀ k') s, hc k k',
        EtaleLevelLift.m_baseScalar_smul u t (algebraMap R R') bb cc hbb₁ hbb₂, ← mul_smul, ← mul_smul, ← hbmul', ← hbmul', hkey]
  refine ⟨R', inferInstance, inferInstance, hff, het, fun k => ThetaPt.ofScalar (b k) * β (θ₀ k), ?_, hmul, ?_⟩
  · have h := hmul 0 0
    simp only [add_zero] at h
    exact (mul_left_cancel (h.symm.trans (mul_one _).symm))
  · intro k
    rw [hl, GoodReductionJacobian.schemeHomOverComp_coe]
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_levelLift_of_forall_act_comm
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ThetaLevel.Heis.instInv AlgebraicGeometry.ThetaLevel.Heis.Gam.instFinite AlgebraicGeometry.ThetaLevel.Heis.instMul AlgebraicGeometry.ThetaLevel.Heis.Gam.instFintype AlgebraicGeometry.ThetaLevel.Heis.instGroup AlgebraicGeometry.ThetaLevel.Heis.instDecidableEq AlgebraicGeometry.ThetaLevel.Heis.instOne AlgebraicGeometry.ThetaLevel.Heis.instFintype TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg
attribute [-instance] AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid
attribute [-instance] ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime
attribute [-instance] AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR int_three_isPrime int_bot_isPrime AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.ThetaLevel.Heis.theta_h AlgebraicGeometry.ThetaLevel.Heis.mk.injEq AlgebraicGeometry.ThetaLevel.Heis.one_k AlgebraicGeometry.ThetaLevel.Heis.mk.sizeOf_spec AlgebraicGeometry.ThetaLevel.Heis.mul_a AlgebraicGeometry.ThetaLevel.Heis.eta_a AlgebraicGeometry.ThetaLevel.Heis.mul_h AlgebraicGeometry.ThetaLevel.Heis.inv_k AlgebraicGeometry.ThetaLevel.Heis.mul_k AlgebraicGeometry.ThetaLevel.Heis.one_a AlgebraicGeometry.ThetaLevel.Heis.cen_a AlgebraicGeometry.ThetaLevel.Heis.one_h
attribute [-simp] AlgebraicGeometry.ThetaLevel.Heis.theta_k AlgebraicGeometry.ThetaLevel.Heis.cen_k AlgebraicGeometry.ThetaLevel.Heis.theta_a AlgebraicGeometry.ThetaLevel.Heis.inv_h AlgebraicGeometry.ThetaLevel.diagOp_apply AlgebraicGeometry.ThetaLevel.Heis.cen_h AlgebraicGeometry.ThetaLevel.Heis.eta_h AlgebraicGeometry.ThetaLevel.shiftOp_apply AlgebraicGeometry.ThetaLevel.Heis.inv_a AlgebraicGeometry.ThetaLevel.Heis.eta_k AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply
attribute [-simp] TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val
attribute [-simp] AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0
attribute [-simp] AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
attribute [-simp] AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
attribute [-simp] AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec
attribute [-simp] CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq
attribute [-simp] CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_etale_levelLift_of_forall_act_comm
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {K₁ : Type} [AddCommGroup K₁] [Fintype K₁] (hK : IsUnit ((Fintype.card K₁ : ℕ) : R))
    (x : K₁ → SchemeHomOver t u.f) (hx0 : x 0 = u.L.one t) (hx : ∀ k k' : K₁, x (k + k') = u.L.mul t (x k) (x k'))
    (θ₀ : K₁ → ThetaPt u.f u.L u.pol t) (hθ₀ : ∀ k : K₁, (θ₀ k).pt = x k)
    (hcomm : ∀ (k k' : K₁) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)),
      (θ₀ k).act ((θ₀ k').act s) = (θ₀ k').act ((θ₀ k).act s)) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R'), Module.FaithfullyFlat R R' ∧ Algebra.Etale R R' ∧
      ∃ lift : K₁ → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ t),
        lift 0 = 1 ∧ (∀ k k' : K₁, lift (k + k') = lift k * lift k') ∧
        (∀ k : K₁, (lift k).pt.1 = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ (x k).1) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_levelLift_of_forall_act_comm.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow
attribute [-instance] AlgebraicGeometry.ThetaLevel.Heis.instInv AlgebraicGeometry.ThetaLevel.Heis.Gam.instFinite AlgebraicGeometry.ThetaLevel.Heis.instMul AlgebraicGeometry.ThetaLevel.Heis.Gam.instFintype AlgebraicGeometry.ThetaLevel.Heis.instGroup AlgebraicGeometry.ThetaLevel.Heis.instDecidableEq AlgebraicGeometry.ThetaLevel.Heis.instOne AlgebraicGeometry.ThetaLevel.Heis.instFintype TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg
attribute [-instance] AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid
attribute [-instance] ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime
attribute [-instance] AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR int_three_isPrime int_bot_isPrime AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.ThetaLevel.Heis.theta_h AlgebraicGeometry.ThetaLevel.Heis.mk.injEq AlgebraicGeometry.ThetaLevel.Heis.one_k AlgebraicGeometry.ThetaLevel.Heis.mk.sizeOf_spec AlgebraicGeometry.ThetaLevel.Heis.mul_a AlgebraicGeometry.ThetaLevel.Heis.eta_a AlgebraicGeometry.ThetaLevel.Heis.mul_h AlgebraicGeometry.ThetaLevel.Heis.inv_k AlgebraicGeometry.ThetaLevel.Heis.mul_k AlgebraicGeometry.ThetaLevel.Heis.one_a AlgebraicGeometry.ThetaLevel.Heis.cen_a AlgebraicGeometry.ThetaLevel.Heis.one_h
attribute [-simp] AlgebraicGeometry.ThetaLevel.Heis.theta_k AlgebraicGeometry.ThetaLevel.Heis.cen_k AlgebraicGeometry.ThetaLevel.Heis.theta_a AlgebraicGeometry.ThetaLevel.Heis.inv_h AlgebraicGeometry.ThetaLevel.diagOp_apply AlgebraicGeometry.ThetaLevel.Heis.cen_h AlgebraicGeometry.ThetaLevel.Heis.eta_h AlgebraicGeometry.ThetaLevel.shiftOp_apply AlgebraicGeometry.ThetaLevel.Heis.inv_a AlgebraicGeometry.ThetaLevel.Heis.eta_k AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply
attribute [-simp] TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val
attribute [-simp] AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0
attribute [-simp] AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
attribute [-simp] AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
attribute [-simp] AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec
attribute [-simp] CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq
attribute [-simp] CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow.AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow.AlgebraicGeometry.Polarisation"
open scoped BigOperators

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.pullback Spec Spec.map Scheme Scheme.Modules.pullbackCongr Spec.map_id Etale Scheme.Modules Scheme.Modules.pullbackComp PolarisedAbelianScheme Scheme.Modules.pullbackLocalSection PolarisedAbelianScheme.exists_faithfullyFlat_etale_levelLift_of_forall_act_comm PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq PolarisedAbelianScheme.exists_commutatorPairing_of_thetaPt"
namespace Polarisation
p2m_export "AlgebraicGeometry.Polarisation" "baseScalarHom ThetaPt.mul_pt ThetaPt.ofUnit ThetaPt.ofScalar ThetaPt.ofScalar_pt ThetaPt baseScalar ThetaPt.mul_act ThetaPt.one_act ThetaPt.ofScalar_act ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback"
namespace TA
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
  (𝓛 : A.Modules) {R R' : Type} [CommRing R] [CommRing R']
  (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S))
  (ψ : R →+* R') (hr : Spec.map (CommRingCat.ofHom ψ) ≫ t = t')

def b : pullback f t' ⟶ pullback f t :=
  pullback.lift (pullback.fst f t' ≫ 𝟙 A) (pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ)) (by
    rw [Category.assoc, Category.id_comp, pullback.condition, Category.assoc, hr])

theorem b_fst : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' ≫ 𝟙 A := pullback.lift_fst _ _ _

theorem b_fst' : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' := by rw [b_fst, Category.comp_id]

theorem b_snd : b f t t' ψ hr ≫ pullback.snd f t = pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ) :=
  pullback.lift_snd _ _ _

def c : (Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
    (Scheme.Modules.pullback (pullback.fst f t')).obj 𝓛 :=
  (Scheme.Modules.pullbackComp (b f t t' ψ hr) _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr (b_fst' f t t' ψ hr)).app 𝓛

theorem isPullback_id : IsPullback (𝟙 A) f f (Spec.map (CommRingCat.ofHom (RingHom.id S))) := by
  rw [CommRingCat.ofHom_id, Spec.map_id]
  exact IsPullback.id_horiz f

theorem mul_congr_base {T : Scheme.{0}} {t₁ t₂ : T ⟶ Spec (CommRingCat.of S)} (h : t₁ = t₂)
    (x y : SchemeHomOver t₁ f) :
    (L.mul t₁ x y).1 = (L.mul t₂ ⟨x.1, h ▸ x.2⟩ ⟨y.1, h ▸ y.2⟩).1 := by
  subst h; rfl

theorem hmul_id {T : Scheme.{0}} (t'' : T ⟶ Spec (CommRingCat.of S)) (x y : SchemeHomOver t'' f) :
    (L.mul t'' x y).1 ≫ 𝟙 A =
      (L.mul (t'' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)))
        ⟨x.1 ≫ 𝟙 A, by rw [Category.assoc, (isPullback_id f).w, ← Category.assoc, x.2]⟩
        ⟨y.1 ≫ 𝟙 A, by rw [Category.assoc, (isPullback_id f).w, ← Category.assoc, y.2]⟩).1 := by
  have ht : t'' = t'' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
  rw [Category.comp_id, mul_congr_base f L ht x y]
  congr 2 <;> exact Subtype.ext (Category.comp_id _).symm

include hr in
theorem hr' : Spec.map (CommRingCat.ofHom ψ) ≫ t = t' ≫ Spec.map (CommRingCat.ofHom (RingHom.id S)) := by
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id, hr]

theorem exists_monoidHom_transport :
    ∃ β : ThetaPt f L 𝓛 t →* ThetaPt f L 𝓛 t',
      (∀ θ, (β θ).pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ θ (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (β θ).act ((c f 𝓛 t t' ψ hr).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b f t t' ψ hr) s :
            Γ((Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          (c f 𝓛 t t' ψ hr).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b f t t' ψ hr) (θ.act s) :
            Γ((Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ v : Rˣ, β (ThetaPt.ofScalar v) = ThetaPt.ofScalar (Units.map (ψ : R →* R') v)) ∧
      (∀ w : Γ(pullback f t, ⊤)ˣ,
        β (ThetaPt.ofUnit w) = ThetaPt.ofUnit (Units.map ((b f t t' ψ hr).appTop.hom : _ →* _) w)) := by
  obtain ⟨β, h1, h2, h3, h4⟩ := ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback (RingHom.id S) L L (𝟙 A)
    (isPullback_id f) (fun t'' x y => hmul_id f L t'' x y) 𝓛 𝓛 t t' ψ (hr' t t' ψ hr)
    (b f t t' ψ hr) (b_fst f t t' ψ hr) (b_snd f t t' ψ hr) (c f 𝓛 t t' ψ hr)
  refine ⟨β, fun θ => ?_, h2, h3, h4⟩
  have := h1 θ
  rwa [Category.comp_id] at this

theorem specMap_algebraMap (R R' : Type) [CommRing R] [CommRing R'] [Algebra S R] [Algebra S R'] [Algebra R R']
    [IsScalarTower S R R'] :
    Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R)) =
      Spec.map (CommRingCat.ofHom (algebraMap S R')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]

end AlgebraicGeometry.Polarisation.TA

end

namespace LevelLiftsCommutatorPairing

variable {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))

theorem mul_comm_of_act (θ θ' : ThetaPt u.f u.L u.pol t)
    (h : ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤), θ.act (θ'.act s) = θ'.act (θ.act s)) :
    θ * θ' = θ' * θ := by
  apply AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u t
  · rw [ThetaPt.mul_pt, ThetaPt.mul_pt]; exact u.comm t _ _
  · intro s; rw [ThetaPt.mul_act, ThetaPt.mul_act, h]

theorem mul_eq_ofScalar_mul_of_act (θ θ' : ThetaPt u.f u.L u.pol t) (v : Rˣ)
    (h : ∀ s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤),
      θ.act (θ'.act s) = baseScalar u.f t (v : R) • θ'.act (θ.act s)) :
    θ * θ' = ThetaPt.ofScalar v * (θ' * θ) := by
  apply AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u t
  · rw [ThetaPt.mul_pt, ThetaPt.mul_pt, ThetaPt.mul_pt, ThetaPt.ofScalar_pt, u.L.one_mul]; exact u.comm t _ _
  · intro s; rw [ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.ofScalar_act, h]

theorem act_of_mul_eq_ofScalar_mul (θ θ' : ThetaPt u.f u.L u.pol t) (v : Rˣ)
    (h : θ * θ' = ThetaPt.ofScalar v * (θ' * θ))
    (s : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)) :
    θ.act (θ'.act s) = baseScalar u.f t (v : R) • θ'.act (θ.act s) := by
  rw [← ThetaPt.mul_act, h, ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.ofScalar_act]

theorem act_surjective (θ : ThetaPt u.f u.L u.pol t) (X : Γ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol, ⊤)) :
    θ.act (θ⁻¹.act X) = X := by
  rw [← ThetaPt.mul_act, mul_inv_cancel, ThetaPt.one_act]

end LevelLiftsCommutatorPairing

theorem solution
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] [NeZero d] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] [Algebra S R] (hdR : IsUnit ((d : ℕ) : R))
    (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap S R))) u.f)
    (hx0 : x 0 = u.L.one _) (hx : ∀ k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (k + k') = u.L.mul _ (x k) (x k'))
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R)))) (hθ₀ : ∀ k, (θ₀ k).pt = x k)
    (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d)
    (hB : ∀ (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))))).obj u.pol, ⊤)),
      (θ₀ k).act ((θ₀ k').act s) = baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))) ((ζ : R) ^ (B k k').val) • (θ₀ k').act ((θ₀ k).act s))
    (hadd₁ : ∀ a b c, B (a + b) c = B a c + B b c) (hadd₂ : ∀ a b c, B a (b + c) = B a b + B a c)
    (halt : ∀ a, B a a = 0) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra S R') (_ : IsScalarTower S R R'),
      Module.FaithfullyFlat R R' ∧ Algebra.Etale R R' ∧
      ∃ (lift : ((i : Fin g) → ZMod (δ i)) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R'))))
        (dualLift : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R')))),
        lift 0 = 1 ∧ (∀ h h' : ((i : Fin g) → ZMod (δ i)), lift (h + h') = lift h * lift h') ∧
        dualLift 0 = 1 ∧ (∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, dualLift (c + c') = dualLift c * dualLift c') ∧
        (∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : ((i : Fin g) → ZMod (δ i))),
          dualLift c * lift h =
            ThetaPt.ofScalar (Units.map (algebraMap R R' : R →* R') ζ ^ (c h).val) * (lift h * dualLift c)) := by
  classical

  obtain ⟨α, hα⟩ := ZMod.exists_addEquiv_prod_addMonoidHom_forall_apply_eq_sub_of_alternating_of_nondegenerate δ hδd B
    hadd₁ hadd₂ halt hnd
  have hB_hh : ∀ h h' : (i : Fin g) → ZMod (δ i), B (α (h, 0)) (α (h', 0)) = 0 := fun h h' => by
    rw [hα]; simp
  have hB_cc : ∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, B (α (0, c)) (α (0, c')) = 0 := fun c c' => by
    rw [hα]; simp
  have hB_ch : ∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : (i : Fin g) → ZMod (δ i)),
      B (α (0, c)) (α (h, 0)) = c h := fun c h => by rw [hα]; simp
  have hα0 : α ((0 : (i : Fin g) → ZMod (δ i)), (0 : ((i : Fin g) → ZMod (δ i)) →+ ZMod d)) = 0 := by
    rw [← Prod.zero_eq_mk]; exact map_zero α

  have hbs1 : baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))) (1 : R) = 1 :=
    map_one (baseScalarHom u.f _)

  have hcommR : ∀ k k', B k k' = 0 → θ₀ k * θ₀ k' = θ₀ k' * θ₀ k := by
    intro k k' hkk
    refine LevelLiftsCommutatorPairing.mul_comm_of_act u _ _ _ fun s => ?_
    have := hB k k' s
    rwa [hkk, ZMod.val_zero, pow_zero, hbs1, one_smul] at this
  have hHeisR : ∀ k k', θ₀ k * θ₀ k' = ThetaPt.ofScalar (ζ ^ (B k k').val) * (θ₀ k' * θ₀ k) := fun k k' =>
    LevelLiftsCommutatorPairing.mul_eq_ofScalar_mul_of_act u _ _ _ _ fun s => by rw [Units.val_pow_eq_pow_val]; exact hB k k' s

  have hcardH : Fintype.card ((i : Fin g) → ZMod (δ i)) = d := by
    rw [Fintype.card_pi, ← hδd]; exact Finset.prod_congr rfl fun i _ => ZMod.card (δ i)

  obtain ⟨R₁, instR₁, algR₁, hff₁, het₁, lift₁, hl₁0, hl₁m, hl₁pt⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_etale_levelLift_of_forall_act_comm u
      (Spec.map (CommRingCat.ofHom (algebraMap S R))) (K₁ := (i : Fin g) → ZMod (δ i)) (by rw [hcardH]; exact hdR)
      (fun h => x (α (h, 0))) (by show x (α (0, 0)) = _; rw [hα0, hx0])
      (fun h h' => by rw [← hx, ← map_add, Prod.mk_add_mk, add_zero])
      (fun h => θ₀ (α (h, 0))) (fun h => hθ₀ _)
      (fun h h' s => by rw [← ThetaPt.mul_act, hcommR _ _ (hB_hh h h'), ThetaPt.mul_act])

  obtain ⟨β₁, hβ₁pt, -, hβ₁sc, -⟩ := AlgebraicGeometry.Polarisation.TA.exists_monoidHom_transport u.f u.L u.pol
    (Spec.map (CommRingCat.ofHom (algebraMap S R)))
    (Spec.map (CommRingCat.ofHom (algebraMap R R₁)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R))) (algebraMap R R₁) rfl

  have hx₁0 : schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R₁))) rfl (x (α (0, (0 : ((i : Fin g) → ZMod (δ i)) →+ ZMod d)))) =
      u.L.one (Spec.map (CommRingCat.ofHom (algebraMap R R₁)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R))) := by
    rw [hα0, hx0]; exact u.L.one_natural _ _ _ rfl
  have hx₁add : ∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d,
      schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R₁))) rfl (x (α (0, c + c'))) =
        u.L.mul _ (schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R₁))) rfl (x (α (0, c))))
          (schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R₁))) rfl (x (α (0, c')))) := by
    intro c c'
    rw [← u.L.mul_natural _ _ _ rfl, ← hx, ← map_add, Prod.mk_add_mk, add_zero]
  have hθ₁pt : ∀ c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d,
      (β₁ (θ₀ (α (0, c)))).pt = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R₁))) rfl (x (α (0, c))) :=
    fun c => Subtype.ext (by rw [hβ₁pt, GoodReductionJacobian.schemeHomOverComp_coe, hθ₀])

  haveI : Finite (((i : Fin g) → ZMod (δ i)) →+ ZMod d) :=
    Finite.of_injective (fun c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d => (c : ((i : Fin g) → ZMod (δ i)) → ZMod d))
      DFunLike.coe_injective
  letI : Fintype (((i : Fin g) → ZMod (δ i)) →+ ZMod d) := Fintype.ofFinite _
  have hcardHd : Fintype.card (((i : Fin g) → ZMod (δ i)) →+ ZMod d) = d := by
    have h1 := Fintype.card_congr α.toEquiv
    rw [Fintype.card_prod, Fintype.card_prod, hcardH] at h1
    have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    exact Nat.eq_of_mul_eq_mul_left hd0 h1
  have hK₂ : IsUnit ((Fintype.card (((i : Fin g) → ZMod (δ i)) →+ ZMod d) : ℕ) : R₁) := by
    rw [hcardHd]; have := hdR.map (algebraMap R R₁); rwa [map_natCast] at this

  obtain ⟨R', instR', algR₁R', hff₂, het₂, lift₂, hl₂0, hl₂m, hl₂pt⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_etale_levelLift_of_forall_act_comm u
      (Spec.map (CommRingCat.ofHom (algebraMap R R₁)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R))) hK₂
      (fun c => schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R₁))) rfl (x (α (0, c)))) hx₁0 hx₁add
      (fun c => β₁ (θ₀ (α (0, c)))) hθ₁pt
      (fun c c' s => by rw [← ThetaPt.mul_act, ← map_mul, hcommR _ _ (hB_cc c c'), map_mul, ThetaPt.mul_act])

  letI algRR' : Algebra R R' := ((algebraMap R₁ R').comp (algebraMap R R₁)).toAlgebra
  letI algSR' : Algebra S R' := ((algebraMap R R').comp (algebraMap S R)).toAlgebra
  haveI hstS : IsScalarTower S R R' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hstR : IsScalarTower R R₁ R' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hr₂ : Spec.map (CommRingCat.ofHom (algebraMap R₁ R')) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R R₁)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R))) =
        Spec.map (CommRingCat.ofHom (algebraMap S R')) := by
    rw [← Category.assoc, AlgebraicGeometry.Polarisation.TA.specMap_algebraMap (S := R) R₁ R',
      AlgebraicGeometry.Polarisation.TA.specMap_algebraMap (S := S) R R']
  have hrRR' : Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R)) =
      Spec.map (CommRingCat.ofHom (algebraMap S R')) := AlgebraicGeometry.Polarisation.TA.specMap_algebraMap (S := S) R R'
  have hr₃ : Spec.map (CommRingCat.ofHom (RingHom.id R')) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R₁ R')) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R R₁)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R)))) =
        Spec.map (CommRingCat.ofHom (algebraMap S R')) := by
    rw [hr₂, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

  obtain ⟨β₂, hβ₂pt, -, hβ₂sc, -⟩ := AlgebraicGeometry.Polarisation.TA.exists_monoidHom_transport u.f u.L u.pol
    (Spec.map (CommRingCat.ofHom (algebraMap R R₁)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R)))
    (Spec.map (CommRingCat.ofHom (algebraMap S R'))) (algebraMap R₁ R') hr₂
  obtain ⟨β₃, hβ₃pt, -, hβ₃sc, -⟩ := AlgebraicGeometry.Polarisation.TA.exists_monoidHom_transport u.f u.L u.pol
    (Spec.map (CommRingCat.ofHom (algebraMap R₁ R')) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R R₁)) ≫ Spec.map (CommRingCat.ofHom (algebraMap S R))))
    (Spec.map (CommRingCat.ofHom (algebraMap S R'))) (RingHom.id R') hr₃

  let lift : ((i : Fin g) → ZMod (δ i)) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R'))) :=
    fun h => β₂ (lift₁ h)
  let dualLift : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R'))) :=
    fun c => β₃ (lift₂ c)
  have hl0 : lift 0 = 1 := by show β₂ (lift₁ 0) = 1; rw [hl₁0, map_one]
  have hlm : ∀ h h', lift (h + h') = lift h * lift h' := fun h h' => by
    show β₂ (lift₁ (h + h')) = β₂ (lift₁ h) * β₂ (lift₁ h'); rw [hl₁m, map_mul]
  have hd0' : dualLift 0 = 1 := by show β₃ (lift₂ 0) = 1; rw [hl₂0, map_one]
  have hdm : ∀ c c', dualLift (c + c') = dualLift c * dualLift c' := fun c c' => by
    show β₃ (lift₂ (c + c')) = β₃ (lift₂ c) * β₃ (lift₂ c'); rw [hl₂m, map_mul]

  have hxF0 : schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x 0) = u.L.one _ := by
    rw [hx0]; exact u.L.one_natural _ _ _ hrRR'
  have hxFadd : ∀ k k', schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x (k + k')) =
      u.L.mul _ (schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x k))
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x k')) := fun k k' => by
    rw [← u.L.mul_natural _ _ _ hrRR', ← hx]
  have hSpecRR' : Spec.map (CommRingCat.ofHom (algebraMap R R')) =
      Spec.map (CommRingCat.ofHom (algebraMap R₁ R')) ≫ Spec.map (CommRingCat.ofHom (algebraMap R R₁)) :=
    (AlgebraicGeometry.Polarisation.TA.specMap_algebraMap (S := R) R₁ R').symm

  have hθFpt : ∀ k, (β₂ (β₁ (θ₀ k))).pt = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x k) :=
    fun k => Subtype.ext (by rw [hβ₂pt, hβ₁pt, GoodReductionJacobian.schemeHomOverComp_coe, hθ₀, hSpecRR', Category.assoc])

  have hζmap : ∀ m : ℕ, β₂ (β₁ (ThetaPt.ofScalar (ζ ^ m))) = ThetaPt.ofScalar (Units.map (algebraMap R R' : R →* R') ζ ^ m) := by
    intro m
    rw [hβ₁sc, hβ₂sc, ← map_pow]
    congr 1
  have hHeisF : ∀ k k', β₂ (β₁ (θ₀ k)) * β₂ (β₁ (θ₀ k')) =
      ThetaPt.ofScalar (Units.map (algebraMap R R' : R →* R') ζ ^ (B k k').val) * (β₂ (β₁ (θ₀ k')) * β₂ (β₁ (θ₀ k))) := by
    intro k k'
    rw [← map_mul, ← map_mul, hHeisR, map_mul, map_mul, map_mul, map_mul, hζmap]

  obtain ⟨e, he1, -, -, -, -, -, he7⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_commutatorPairing_of_thetaPt u
    (Spec.map (CommRingCat.ofHom (algebraMap S R')))
    (fun k => schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x k)) hxF0 hxFadd
    (fun k => β₂ (β₁ (θ₀ k))) hθFpt
  have hscal : ∀ (k k') (Y : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S R'))))).obj u.pol, ⊤)),
      baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S R'))) (e k k' : R') • Y =
        baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S R'))) ((Units.map (algebraMap R R' : R →* R') ζ : R') ^ (B k k').val) • Y := by
    intro k k' Y
    have hsurj := LevelLiftsCommutatorPairing.act_surjective u _ (β₂ (β₁ (θ₀ k')) * β₂ (β₁ (θ₀ k))) Y
    rw [ThetaPt.mul_act] at hsurj
    rw [← hsurj, ← he1, LevelLiftsCommutatorPairing.act_of_mul_eq_ofScalar_mul u _ _ _ _ (hHeisF k k'), Units.val_pow_eq_pow_val]

  let θ₂ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) →
      ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R'))) :=
    fun k => lift (α.symm k).1 * dualLift (α.symm k).2
  have hliftpt : ∀ h, (lift h).pt = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x (α (h, 0))) :=
    fun h => Subtype.ext (by
      show (β₂ (lift₁ h)).pt.1 = _
      rw [hβ₂pt, hl₁pt, GoodReductionJacobian.schemeHomOverComp_coe, hSpecRR', Category.assoc])
  have hdualpt : ∀ c, (dualLift c).pt = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x (α (0, c))) :=
    fun c => Subtype.ext (by
      show (β₃ (lift₂ c)).pt.1 = _
      rw [hβ₃pt, hl₂pt, GoodReductionJacobian.schemeHomOverComp_coe, GoodReductionJacobian.schemeHomOverComp_coe, hSpecRR',
        Category.assoc, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
  have hθ₂pt : ∀ k, (θ₂ k).pt = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R R'))) hrRR' (x k) := by
    intro k
    show (lift (α.symm k).1 * dualLift (α.symm k).2).pt = _
    rw [ThetaPt.mul_pt, hliftpt, hdualpt, ← hxFadd, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
      AddEquiv.apply_symm_apply]
  have hθ₂comm := he7 θ₂ hθ₂pt

  have hHeis : ∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : (i : Fin g) → ZMod (δ i)),
      dualLift c * lift h = ThetaPt.ofScalar (Units.map (algebraMap R R' : R →* R') ζ ^ (c h).val) * (lift h * dualLift c) := by
    intro c h
    have e1 : θ₂ (α (0, c)) = dualLift c := by
      show lift (α.symm (α (0, c))).1 * dualLift (α.symm (α (0, c))).2 = dualLift c
      rw [AddEquiv.symm_apply_apply, hl0, one_mul]
    have e2 : θ₂ (α (h, 0)) = lift h := by
      show lift (α.symm (α (h, 0))).1 * dualLift (α.symm (α (h, 0))).2 = lift h
      rw [AddEquiv.symm_apply_apply, hd0', mul_one]
    refine LevelLiftsCommutatorPairing.mul_eq_ofScalar_mul_of_act u _ _ _ _ fun s => ?_
    have h1 := hθ₂comm (α (0, c)) (α (h, 0)) s
    rw [e1, e2, hscal, hB_ch] at h1
    rw [h1, Units.val_pow_eq_pow_val]

  have hff : Module.FaithfullyFlat R R' := by
    haveI := hff₁; haveI := hff₂; exact Module.FaithfullyFlat.trans R R₁ R'
  have het : Algebra.Etale R R' := by
    haveI := het₁; haveI := het₂; exact Algebra.Etale.comp R R₁ R'
  exact ⟨R', instR', algRR', algSR', hstS, hff, het, lift, dualLift, hl0, hlm, hd0', hdm, hHeis⟩
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.ThetaLevel.Heis.instInv AlgebraicGeometry.ThetaLevel.Heis.Gam.instFinite AlgebraicGeometry.ThetaLevel.Heis.instMul AlgebraicGeometry.ThetaLevel.Heis.Gam.instFintype AlgebraicGeometry.ThetaLevel.Heis.instGroup AlgebraicGeometry.ThetaLevel.Heis.instDecidableEq AlgebraicGeometry.ThetaLevel.Heis.instOne AlgebraicGeometry.ThetaLevel.Heis.instFintype TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.SubalgebraStages.compactSpace_pullback AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_pullback AlgebraicGeometry.SubalgebraStages.compactSpace_obj AlgebraicGeometry.SubalgebraStages.quasiSeparatedSpace_obj AlgebraicGeometry.SubalgebraStages.quasiCompact_snd AlgebraicGeometry.SubalgebraStages.isAffineHom_leg
attribute [-instance] AlgebraicGeometry.SubalgebraStages.isAffineHom_trans AlgebraicGeometry.SubalgebraStages.isAffineHom_diagram_map AlgebraicGeometry.SubalgebraStages.quasiSeparated_snd AlgebraicGeometry.SubalgebraStages.isCofiltered_op IsDirectLimit.Module.instDirectLimitCoeLinearMapIdOfOfNonempty AdicCompletion.instIsLocalRingMaximalIdeal AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid
attribute [-instance] ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModulePreGlue AlgebraicGeometry.Scheme.Modules.GlueOfCocycle.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensSubtypeForallMinMemAddSubgroupFamilies SheafOfModules.isIso_ihomModelToIhom PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField
attribute [-instance] AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap AlgebraicCurve.Place.isScalarTower_integers_completion
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime
attribute [-instance] AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintype AlgebraicGeometry.Scheme.OrderedOpenFamily.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedOpenFamily.instLinearOrder AlgebraicGeometry.Scheme.OrderedOpenFamily.instFintypeIdx ModuleCochainComplex.Bounded.abGrp ModuleCochainComplex.Bounded.modR int_three_isPrime int_bot_isPrime AlgebraicGeometry.OModulePresheaf.familyFramesGradedModule.moduleBase AlgebraicGeometry.OModulePresheaf.FamilyFrames.module AlgebraicGeometry.OModulePresheaf.FamilyFrames.addCommGroup CerednikDrinfeld.ShimuraCurveModel.instFieldComplex CerednikDrinfeld.ShimuraCurveModel.isCurveOverC CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeF CerednikDrinfeld.ShimuraCurveModel.instFieldF CerednikDrinfeld.ShimuraCurveModel.instAlgebraGeometric CerednikDrinfeld.ShimuraCurveModel.instAlgebraOverComplex CerednikDrinfeld.ShimuraCurveModel.instFieldGeometric CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeC CerednikDrinfeld.ShimuraCurveModel.instFiniteTors CerednikDrinfeld.ShimuraCurveModel.isCurveOverF CerednikDrinfeld.ShimuraCurveModel.essFiniteTypeBar CerednikDrinfeld.ShimuraCurveModel.isCurveOverBar CerednikDrinfeld.ShimuraCurveModel.instAlgebraF IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion CerednikDrinfeld.TwoPlaceTorsionDatum.instAddCommGroup CerednikDrinfeld.TwoPlaceTorsionDatum.instFinite CerednikDrinfeld.JPrimeTorsionDatum.instAddCommGroup CerednikDrinfeld.JPrimeTorsionDatum.instFinite
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.baseChangePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_coe GoodReductionJacobian.RelativeGroupLaw.baseChange_inv GoodReductionJacobian.RelativeGroupLaw.baseChangePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.baseChange_mul GoodReductionJacobian.RelativeGroupLaw.baseChange_one NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst NeronSpecialFibreInfra.neronEndRestrictEquiv_apply NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd NeronSpecialFibreInfra.neronEndExtension_genericFibreRestrict NeronSpecialFibreInfra.specClosedFibreInclusion_eq NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_fst_assoc NeronSpecialFibreInfra.specialFibreRestrict_coe_comp_snd_assoc NeronSpecialFibreInfra.genericFibreRestrict_neronEndExtension NeronSpecialFibreInfra.homOverId_coe NeronSpecialFibreInfra.homOverComp_coe NeronSpecialFibreInfra.fibreRestrictAlong_coe_comp_snd_assoc GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.ThetaLevel.Heis.theta_h AlgebraicGeometry.ThetaLevel.Heis.mk.injEq AlgebraicGeometry.ThetaLevel.Heis.one_k AlgebraicGeometry.ThetaLevel.Heis.mk.sizeOf_spec AlgebraicGeometry.ThetaLevel.Heis.mul_a AlgebraicGeometry.ThetaLevel.Heis.eta_a AlgebraicGeometry.ThetaLevel.Heis.mul_h AlgebraicGeometry.ThetaLevel.Heis.inv_k AlgebraicGeometry.ThetaLevel.Heis.mul_k AlgebraicGeometry.ThetaLevel.Heis.one_a AlgebraicGeometry.ThetaLevel.Heis.cen_a AlgebraicGeometry.ThetaLevel.Heis.one_h
attribute [-simp] AlgebraicGeometry.ThetaLevel.Heis.theta_k AlgebraicGeometry.ThetaLevel.Heis.cen_k AlgebraicGeometry.ThetaLevel.Heis.theta_a AlgebraicGeometry.ThetaLevel.Heis.inv_h AlgebraicGeometry.ThetaLevel.diagOp_apply AlgebraicGeometry.ThetaLevel.Heis.cen_h AlgebraicGeometry.ThetaLevel.Heis.eta_h AlgebraicGeometry.ThetaLevel.shiftOp_apply AlgebraicGeometry.ThetaLevel.Heis.inv_a AlgebraicGeometry.ThetaLevel.Heis.eta_k AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply
attribute [-simp] TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.SubalgebraStages.specCone_π_app AlgebraicGeometry.SubalgebraStages.specLeg_specHom AlgebraicGeometry.SubalgebraStages.specLeg_specTrans AlgebraicGeometry.SubalgebraStages.cone_pt AlgebraicGeometry.SubalgebraStages.trans_fst AlgebraicGeometry.SubalgebraStages.diagram_obj AlgebraicGeometry.SubalgebraStages.leg_snd AlgebraicGeometry.SubalgebraStages.diagram_map AlgebraicGeometry.SubalgebraStages.specTrans_refl AlgebraicGeometry.SubalgebraStages.trans_snd AlgebraicGeometry.SubalgebraStages.specTrans_specHom AlgebraicGeometry.SubalgebraStages.specCone_pt AlgebraicGeometry.SubalgebraStages.cone_π_app AlgebraicGeometry.SubalgebraStages.specDiagram_map AlgebraicGeometry.SubalgebraStages.specDiagram_obj AlgebraicGeometry.SubalgebraStages.leg_fst AlgebraicGeometry.SubalgebraStages.leg_trans IsDirectLimit.Module.linearEquiv_symm_apply IsDirectLimit.linearEquiv_symm_apply IsDirectLimit.lift_of IsDirectLimit.Module.linearEquiv_apply IsDirectLimit.Module.lift_of IsDirectLimit.Equiv_apply RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec
attribute [-simp] AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicGeometry.Scheme.Modules.glueComponent_glueMk AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.injEq AlgebraicGeometry.Scheme.Modules.UnitCocycle.mk.sizeOf_spec PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app GoodReductionJacobian.RelativeGroupLaw.sndPoint_coe GoodReductionJacobian.RelativeGroupLaw.fstPoint_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val
attribute [-simp] AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0
attribute [-simp] AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
attribute [-simp] AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
attribute [-simp] AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
attribute [-simp] AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict
attribute [-simp] AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.injEq AlgebraicGeometry.Scheme.OrderedOpenFamily.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.sizeOf_spec ModuleCochainComplex.Bounded.mk.injEq CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.injEq CerednikDrinfeld.QM.mapPt_coe CerednikDrinfeld.QM.FakeEllipticCurve.mk.injEq CerednikDrinfeld.QM.FakeEllipticCurve.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.ModuliWitness.mk.sizeOf_spec CerednikDrinfeld.ShimuraCurveModel.mk.injEq CerednikDrinfeld.ShimuraCurveModel.coe_torsionHecke_apply CerednikDrinfeld.ShimuraCurveModel.galJ_apply CerednikDrinfeld.ShimuraCurveModel.heckeGenJ_apply CerednikDrinfeld.ShimuraCurveModel.coe_torsionGal_apply CerednikDrinfeld.ShimuraCurveModel.mk.sizeOf_spec
attribute [-simp] CerednikDrinfeld.ShimuraCurveModel.signTwist_heckeGen CerednikDrinfeld.ShimuraCurveModel.coe_restrictTors_apply Submodule.finiteAdeleEvalAt_tmul Submodule.val_finiteIdeleDiagonal_apply QuaternionAlgebra.reducedNorm_coe QuaternionAlgebra.reducedNorm_one₂ QuaternionAlgebra.reducedTrace_mk QuaternionAlgebra.reducedNorm_mk QuaternionAlgebra.reducedNorm_neg QuaternionAlgebra.reducedNorm_zero₅ QuaternionAlgebra.reducedNorm_star ModularCurve.UniformizedHeckeCurve.mk.sizeOf_spec ModularCurve.UniformizedHeckeCurve.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.injEq ModularCurve.ComplexPlaceCorrespondence.mk.sizeOf_spec ModularCurve.coeffEmb_coeff ModularCurve.coeffMap_coeff ModularCurve.coeffMap_id ModularCurve.coeffMap_single ModularForm.val_heckeDiagMatrix ModularForm.heckeU_zero ModularForm.heckeU_zero_left ModularForm.heckeT_zero ModularForm.val_heckeMatrix ModularForm.heckeMatrix_zero ModularForm.heckeT_zero_left ModularForm.heckeDiagMatrix_zero ModularForm.val_upperTriangularGL CerednikDrinfeld.TwoPlaceTorsionDatum.snd_T CerednikDrinfeld.TwoPlaceTorsionDatum.snd_toric CerednikDrinfeld.TwoPlaceTorsionDatum.mk.injEq CerednikDrinfeld.TwoPlaceTorsionDatum.fst_T CerednikDrinfeld.TwoPlaceTorsionDatum.mk.sizeOf_spec CerednikDrinfeld.TwoPlaceTorsionDatum.fst_D CerednikDrinfeld.TwoPlaceTorsionDatum.snd_D CerednikDrinfeld.TwoPlaceTorsionDatum.fst_toric CerednikDrinfeld.HeckeData.mk.sizeOf_spec CerednikDrinfeld.Matching.mk.injEq CerednikDrinfeld.DegeneracyData.mk.sizeOf_spec CerednikDrinfeld.DegeneracyData.mk.injEq
attribute [-simp] CerednikDrinfeld.ribbonGram_apply CerednikDrinfeld.HeckeData.mk.injEq CerednikDrinfeld.Matching.mk.sizeOf_spec ModularCurve.widthPairing_apply ModularCurve.gramMap_apply ModularCurve.degreeOn_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_levelLifts_of_commutatorPairing_eq_pow
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] [NeZero d] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] [Algebra S R] (hdR : IsUnit ((d : ℕ) : R))
    (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap S R))) u.f)
    (hx0 : x 0 = u.L.one _) (hx : ∀ k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (k + k') = u.L.mul _ (x k) (x k'))
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R)))) (hθ₀ : ∀ k, (θ₀ k).pt = x k)
    (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d)
    (hB : ∀ (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))))).obj u.pol, ⊤)),
      (θ₀ k).act ((θ₀ k').act s) = baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S R))) ((ζ : R) ^ (B k k').val) • (θ₀ k').act ((θ₀ k).act s))
    (hadd₁ : ∀ a b c, B (a + b) c = B a c + B b c) (hadd₂ : ∀ a b c, B a (b + c) = B a b + B a c)
    (halt : ∀ a, B a a = 0) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra S R') (_ : IsScalarTower S R R'),
      Module.FaithfullyFlat R R' ∧ Algebra.Etale R R' ∧
      ∃ (lift : ((i : Fin g) → ZMod (δ i)) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R'))))
        (dualLift : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S R')))),
        lift 0 = 1 ∧ (∀ h h' : ((i : Fin g) → ZMod (δ i)), lift (h + h') = lift h * lift h') ∧
        dualLift 0 = 1 ∧ (∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, dualLift (c + c') = dualLift c * dualLift c') ∧
        (∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : ((i : Fin g) → ZMod (δ i))),
          dualLift c * lift h =
            ThetaPt.ofScalar (Units.map (algebraMap R R' : R →* R') ζ ^ (c h).val) * (lift h * dualLift c)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow.solution
end
