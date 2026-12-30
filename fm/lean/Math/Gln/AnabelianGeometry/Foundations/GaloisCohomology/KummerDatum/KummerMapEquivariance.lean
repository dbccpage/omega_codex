import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Twists

noncomputable section

namespace PadicSections
namespace G
namespace KummerTwistRatio

open KummerCharacterFamilies

variable {K : Type} [Field K]

def HasCoprimeFieldSizes (p l : ℕ) (D : HE.Datum K) : Prop :=
  ∀ b, 0 < HE.Qb l D b - 1 ∧ Nat.Coprime p (HE.Qb l D b - 1)

theorem ratio (p : ℕ) (Q : ℕ) (hQ : 0 < Q) (hc : Nat.Coprime p Q) {w w' : HE.Cl K}
    (hw' : w' ≠ 0) (h : w ^ Q = w' ^ Q) {g : HE.GK K} (hg : g ∈ HE.barPart (K := K) p ⊤) :
    g w / w = g w' / w' := by
  have hw : w ≠ 0 := by
    rintro rfl; rw [zero_pow hQ.ne'] at h; exact pow_ne_zero _ hw' h.symm
  set ζ := w / w' with hζ
  have hζQ : ζ ^ Q = 1 := by rw [hζ, div_pow, h, div_self (pow_ne_zero _ hw')]
  have hζk : ζ ∈ HE.kSet (K := K) p := exists_pow_pow_eq_self_of_pow_eq_one p Q hQ hc ζ hζQ
  have hwe : w = ζ * w' := by rw [hζ, div_mul_cancel₀ _ hw']
  rw [hwe, map_mul, hg.2 ζ hζk, mul_div_mul_left _ _ (by rintro h0; rw [h0, zero_mul] at hwe; exact hw hwe)]

theorem chosenRoot_pow (l : ℕ) (D : HE.Datum K) (b : ℕ) (hQ : 0 < HE.Qb l D b - 1) (y : HE.Cl K) :
    rt l D b y ^ (HE.Qb l D b - 1) = y := by
  rw [rt, dif_pos hQ]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq y hQ)

theorem brF_val (p l : ℕ) (hl : l.Prime) (D : HE.Datum K) (b : ℕ) (hQ : 0 < HE.Qb l D b - 1)
    {y : HE.Cl K} (hy : y ≠ 0) {g : HE.GK K} (hgy : g y = y) :
    let v := (g (rt l D b y) / rt l D b y) ^ lpE l D b
    v ≠ 0 ∧ v ^ (l ^ padicValNat l (HE.Qb l D b - 1)) = 1 ∧
      ((brF l D y b g : (HE.Cl K)ˣ) : HE.Cl K) = v := by
  intro v
  have hrQ := chosenRoot_pow l D b hQ y
  set r := rt l D b y
  have hr0 : r ≠ 0 := by rintro h0; rw [h0, zero_pow hQ.ne'] at hrQ; exact hy hrQ.symm
  have hqQ : (g r / r) ^ (HE.Qb l D b - 1) = 1 := by
    rw [div_pow, ← map_pow, hrQ, hgy, div_self hy]
  have hev : lpE l D b * l ^ padicValNat l (HE.Qb l D b - 1) = HE.Qb l D b - 1 :=
    Nat.div_mul_cancel pow_padicValNat_dvd
  have hvl : v ^ (l ^ padicValNat l (HE.Qb l D b - 1)) = 1 := by
    show ((g r / r) ^ lpE l D b) ^ _ = 1
    rw [← pow_mul, hev, hqQ]
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, zero_pow (pow_ne_zero _ hl.ne_zero)] at hvl; exact zero_ne_one hvl
  exact ⟨hv0, hvl, guard_val l hv0 _ hvl⟩

theorem brF_const (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (D : HE.Datum K)
    (hQ : HasCoprimeFieldSizes p l D) {y : HE.Cl K} (hy : y ≠ 0) (hyk : y ∈ HE.kSet (K := K) p) :
    brF l D y ∈ LocallyTorsionFamilies K p l := by
  refine ⟨1, le_rfl, Set.univ, isOpen_univ, trivial, fun b _ g _ hgb => ?_⟩
  have hgy : g y = y := hgb.2 y hyk
  obtain ⟨hv0, hvl, hval⟩ := brF_val p l hl D b (hQ b).1 hy hgy
  have hrQ := chosenRoot_pow l D b (hQ b).1 y
  have hrk : rt l D b y ∈ HE.kSet (K := K) p := by
    obtain ⟨m, hm, h⟩ := hyk
    exact exists_pow_pow_eq_self_of_pow p hp _ (HE.Qb l D b - 1) (hQ b).1 ⟨m, hm, by rw [hrQ]; exact h⟩
  have hr0 : rt l D b y ≠ 0 := by
    rintro h0; rw [h0, zero_pow (hQ b).1.ne'] at hrQ; exact hy hrQ.symm
  rw [pow_one]
  apply Subtype.ext; apply Units.ext
  rw [hval, hgb.2 _ hrk, div_self hr0, one_pow]; rfl

def brH (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (D : HE.Datum K)
    (hQ : HasCoprimeFieldSizes p l D) : (HE.Cl K)ˣ →* FamiliesModLocallyTorsion K p l where
  toFun y := QuotientGroup.mk (brF l D (y : HE.Cl K))
  map_one' := (mk_one_iff p l _).2 (brF_const p l hp hl D hQ one_ne_zero ⟨1, le_rfl, by simp⟩)
  map_mul' y y' := by
    rw [← QuotientGroup.mk_mul]
    refine mk_eq_of p l 1 le_rfl
      (MulAction.stabilizer (HE.GK K) (y : HE.Cl K) ⊓ MulAction.stabilizer (HE.GK K) (y' : HE.Cl K))
      ((stabilizer_isOpen_of_isIntegral _).inter (stabilizer_isOpen_of_isIntegral _))
      ⟨one_mem _, one_mem _⟩ fun b _ g hg hgb => ?_
    have h1 : g (y : HE.Cl K) = y := hg.1
    have h2 : g (y' : HE.Cl K) = y' := hg.2
    have h3 : g ((y * y' : (HE.Cl K)ˣ) : HE.Cl K) = (y * y' : (HE.Cl K)ˣ) := by
      rw [Units.val_mul, map_mul, h1, h2]
    obtain ⟨a0, al, av⟩ := brF_val p l hl D b (hQ b).1 y.ne_zero h1
    obtain ⟨c0, cl, cv⟩ := brF_val p l hl D b (hQ b).1 y'.ne_zero h2
    obtain ⟨d0, dl, dv⟩ := brF_val p l hl D b (hQ b).1 (y * y').ne_zero h3
    rw [pow_one, pow_one]
    apply Subtype.ext; apply Units.ext
    show ((brF l D ((y * y' : (HE.Cl K)ˣ) : HE.Cl K) b g : (HE.Cl K)ˣ) : HE.Cl K) =
      ((brF l D (y : HE.Cl K) b g : (HE.Cl K)ˣ) : HE.Cl K) * ((brF l D (y' : HE.Cl K) b g : (HE.Cl K)ˣ) : HE.Cl K)
    rw [dv, av, cv, ← mul_pow]
    congr 1
    have hr := chosenRoot_pow l D b (hQ b).1 (y : HE.Cl K)
    have hr' := chosenRoot_pow l D b (hQ b).1 (y' : HE.Cl K)
    have hr'' := chosenRoot_pow l D b (hQ b).1 ((y * y' : (HE.Cl K)ˣ) : HE.Cl K)
    have hne : rt l D b (y : HE.Cl K) * rt l D b (y' : HE.Cl K) ≠ 0 := by
      refine mul_ne_zero ?_ ?_
      · rintro h0; rw [h0, zero_pow (hQ b).1.ne'] at hr; exact y.ne_zero hr.symm
      · rintro h0; rw [h0, zero_pow (hQ b).1.ne'] at hr'; exact y'.ne_zero hr'.symm
    rw [ratio p _ (hQ b).1 (hQ b).2 hne (by rw [hr'', mul_pow, hr, hr', Units.val_mul]) hgb,
      map_mul, mul_div_mul_comm]

theorem brH_equivariant (p l : ℕ) (hp : p.Prime) [CharP (HE.Cl K) p] (hl : l.Prime) (D : HE.Datum K)
    (hQ : HasCoprimeFieldSizes p l D) (s : HE.GK K) (y : (HE.Cl K)ˣ) :
    brH p l hp hl D hQ (Units.map s.toAlgHom.toRingHom.toMonoidHom y) = dAct p l s (brH p l hp hl D hQ y) := by
  show (QuotientGroup.mk (brF l D (s (y : HE.Cl K))) : FamiliesModLocallyTorsion K p l) =
    QuotientGroup.mk (famAct l s (brF l D (y : HE.Cl K)))
  refine mk_eq_of p l 1 le_rfl (MulAction.stabilizer (HE.GK K) (s (y : HE.Cl K)))
    (stabilizer_isOpen_of_isIntegral _) (one_mem _) fun b _ g hg hgb => ?_
  have hgy : g (s (y : HE.Cl K)) = s y := hg
  set g' := s⁻¹ * g * s with hg'
  have hg'y : g' (y : HE.Cl K) = y := by
    show s⁻¹ (g (s y)) = y
    rw [hgy]; exact s.symm_apply_apply _
  have hsy : s (y : HE.Cl K) ≠ 0 := by simp
  obtain ⟨a0, al, av⟩ := brF_val p l hl D b (hQ b).1 hsy hgy
  obtain ⟨c0, cl, cv⟩ := brF_val p l hl D b (hQ b).1 y.ne_zero hg'y
  rw [pow_one, pow_one]
  apply Subtype.ext; apply Units.ext
  show ((brF l D (s (y : HE.Cl K)) b g : (HE.Cl K)ˣ) : HE.Cl K) =
    s ((brF l D (y : HE.Cl K) b g' : (HE.Cl K)ˣ) : HE.Cl K)
  rw [av, cv, map_pow, map_div₀]
  congr 1
  have hr := chosenRoot_pow l D b (hQ b).1 (y : HE.Cl K)
  have hr' := chosenRoot_pow l D b (hQ b).1 (s (y : HE.Cl K))
  have hsr0 : s (rt l D b (y : HE.Cl K)) ≠ 0 := by
    rw [map_ne_zero]; rintro h0; rw [h0, zero_pow (hQ b).1.ne'] at hr; exact y.ne_zero hr.symm
  rw [ratio p _ (hQ b).1 (hQ b).2 hsr0 (by rw [hr', ← map_pow, hr]) hgb]
  congr 1
  show g (s _) = s (s⁻¹ (g (s _)))
  exact (s.apply_symm_apply _).symm

end KummerTwistRatio
end G
end PadicSections
