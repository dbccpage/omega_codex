import Gln.ArtinConjecture.GaloisFields.Families.HeckeActionOnComplexes.UnitOperator
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open DworkFamily.St (Ql)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinMaximalCompactElement
variable {B : Base} {D : Datum B}

theorem mem_GO_of_mem_Ucg {w : RamanujanSelberg.Pl D.K} {k : GL (Fin D.N) (w.adicCompletion D.K)} (h : k ∈ Ucg (D := D) w) : k ∈ IntegralGeneralLinear₃ D w :=
  ⟨h.1, h.2.1⟩

theorem go_mul {w : RamanujanSelberg.Pl D.K} {a b : GL (Fin D.N) (w.adicCompletion D.K)} (ha : a ∈ IntegralGeneralLinear₃ D w) (hb : b ∈ IntegralGeneralLinear₃ D w) :
    a * b ∈ IntegralGeneralLinear₃ D w := by
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact ArtinGaloisProofs.LevelSubgroupCompactOpen.int_mul ha.1 hb.1
  · rw [mul_inv_rev, Units.val_mul]; exact ArtinGaloisProofs.LevelSubgroupCompactOpen.int_mul hb.2 ha.2

theorem go_inv {w : RamanujanSelberg.Pl D.K} {a : GL (Fin D.N) (w.adicCompletion D.K)} (ha : a ∈ IntegralGeneralLinear₃ D w) : a⁻¹ ∈ IntegralGeneralLinear₃ D w :=
  ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

def KwG (w : RamanujanSelberg.Pl D.K) (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : Subgroup (FiniteAdelicGL₁₁ D) where
  carrier := {g | atW D w g ∈ IntegralGeneralLinear₃ D w ∧ ∀ v, v ≠ w →
    (D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g ∈ Ucg (D := D) v) ∧ (¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v → atW D v g = 1)}
  mul_mem' {a b} ha hb := ⟨by rw [map_mul]; exact go_mul ha.1 hb.1, fun v hv =>
    ⟨fun h => by rw [map_mul]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_mul_mem₂ ((ha.2 v hv).1 h) ((hb.2 v hv).1 h),
     fun h => by rw [map_mul, (ha.2 v hv).2 h, (hb.2 v hv).2 h, one_mul]⟩⟩
  one_mem' := ⟨by rw [map_one]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints, fun v _ =>
    ⟨fun _ => by rw [map_one]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup, fun _ => map_one _⟩⟩
  inv_mem' {a} ha := ⟨by rw [map_inv]; exact go_inv ha.1, fun v hv =>
    ⟨fun h => by rw [map_inv]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ ((ha.2 v hv).1 h),
     fun h => by rw [map_inv, (ha.2 v hv).2 h, inv_one]⟩⟩

variable {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w)

theorem localLevelSubgroup_le_KwG : ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D ≤ KwG w hw := fun _ hg =>
  ⟨mem_GO_of_mem_Ucg ((hg w).1 hw), fun v _ => hg v⟩

theorem atW_mem_GO_of_mem_KwG {g : FiniteAdelicGL₁₁ D} (hg : g ∈ KwG w hw) (v : RamanujanSelberg.Pl D.K) : atW D v g ∈ IntegralGeneralLinear₃ D v := by
  by_cases hv : v = w
  · subst hv; exact hg.1
  · by_cases h : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) v
    · exact mem_GO_of_mem_Ucg ((hg.2 v hv).1 h)
    · rw [(hg.2 v hv).2 h]; exact ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints

theorem VRep_mem_descendedBasicLattice_of_mem_KwG {c : Coef B} {W0 : BasicWeightData D} {g : FiniteAdelicGL₁₁ D} (hg : g ∈ KwG w hw) :
    ∀ x ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) (pPart D g) x ∈ DescendedBasicLattice c W0 :=
  descendedLatticeIntegralStableAllBases_holds B D c W0 _ (fun v => atW_mem_GO_of_mem_KwG hw hg v.1)

theorem quot_finite : Finite (KwG w hw ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w hw)) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot D.hnn
  let e : WithZero (Multiplicative ℤ) := Valued.v (baseToCompletion (D := D) w (x : D.F))
  have he : e ≠ 0 := by
    refine (Valuation.ne_zero_iff _).2 ?_
    unfold baseToCompletion
    exact (map_ne_zero_iff _ (RingHom.injective _)).2 ((map_ne_zero_iff _ (RingHom.injective _)).2
      (fun h => hx0 (RingOfIntegers.coe_injective (by simpa using h))))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e = WithZero.exp m := ⟨WithZero.log e, (WithZero.exp_log he).symm⟩
  obtain ⟨t, ht⟩ := (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact (K := D.K) w).elim_finite_subcover
    (fun a : w.adicCompletion D.K => {y | Valued.v (y - a) ≤ WithZero.exp m})
    (fun a => ((ArtinGaloisProofs.LevelSubgroupCompactOpen.clopen_le w m).isOpen).preimage (continuous_id.sub continuous_const))
    (fun y _ => Set.mem_iUnion.2 ⟨y, by simp⟩)
  let cl : w.adicCompletion D.K → Option t := fun y =>
    if h : ∃ a : t, Valued.v (y - a.1) ≤ WithZero.exp m then some h.choose else none
  have hcl : ∀ y y', Valued.v y ≤ 1 → Valued.v y' ≤ 1 → cl y = cl y' → Valued.v (y - y') ≤ WithZero.exp m := by
    intro y y' hy hy' hyy
    have H : ∀ z, Valued.v z ≤ 1 → ∃ a : t, Valued.v (z - a.1) ≤ WithZero.exp m := fun z hz => by
      obtain ⟨a, ha, ha'⟩ := Set.mem_iUnion₂.1 (ht hz)
      exact ⟨⟨a, ha⟩, ha'⟩
    simp only [cl, dif_pos (H y hy), dif_pos (H y' hy'), Option.some.injEq] at hyy
    have h1 := (H y hy).choose_spec
    have h2 := (H y' hy').choose_spec
    rw [hyy] at h1
    rw [← sub_sub_sub_cancel_right y y' ((H y' hy').choose.1)]
    exact (Valuation.map_sub _ _ _).trans (max_le h1 h2)
  refine Finite.of_injective (fun q => fun i j => cl ((atW D w (q.out : FiniteAdelicGL₁₁ D)).val i j)) fun q q' hq => ?_
  rw [← q.out_eq, ← q'.out_eq]
  refine QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 fun v => ?_)
  push_cast
  have a := q.out.2
  have b := q'.out.2
  have hab := (KwG w hw).mul_mem ((KwG w hw).inv_mem a) b
  by_cases hv : v = w
  · subst hv
    refine ⟨fun _ => ⟨hab.1.1, hab.1.2, fun i j => ⟨x, hx, ?_⟩⟩, fun h => absurd hw h⟩
    have ev : (atW D v ((q.out : FiniteAdelicGL₁₁ D)⁻¹ * q'.out)).val i j - (if i = j then 1 else 0) =
        ∑ l, (atW D v (q.out : FiniteAdelicGL₁₁ D))⁻¹.val i l * ((atW D v (q'.out : FiniteAdelicGL₁₁ D)).val l j - (atW D v (q.out : FiniteAdelicGL₁₁ D)).val l j) := by
      have h1 : ((atW D v (q.out : FiniteAdelicGL₁₁ D))⁻¹.val * (atW D v (q.out : FiniteAdelicGL₁₁ D)).val) i j = if i = j then 1 else 0 := by
        rw [Units.inv_mul, Matrix.one_apply]
      rw [map_mul, map_inv, Units.val_mul, Matrix.mul_apply, ← h1, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => (mul_sub _ _ _).symm
    rw [ev]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul]
    refine (mul_le_of_le_one_left zero_le' (a.1.2 i l)).trans ?_
    rw [show Valued.v (baseToCompletion (D := D) v (x : D.F)) = WithZero.exp m from hm]
    exact hcl _ _ (b.1.1 l j) (a.1.1 l j) (congrFun (congrFun hq l) j).symm
  · exact hab.2 v hv

theorem v_nat_coprime (m : ℕ) (hm : ¬ B.p ∣ m) : Valued.v (m : Ql B.p) = (1 : NNReal) := by
  let V : Valuation (Ql B.p) NNReal := Valued.v
  have hp : V (B.p : Ql B.p) < 1 := by
    show Valued.v ((B.p : Ql B.p)) < 1
    rw [PadicAlgCl.valuation_p]
    exact (div_lt_one (by exact_mod_cast B.fp.out.pos)).2 (by exact_mod_cast B.fp.out.one_lt)
  have hZ : ∀ z : ℤ, V (z : Ql B.p) ≤ 1 := fun z => (intCast_mem V.valuationSubring.toSubring z)
  refine le_antisymm (by have := hZ (m : ℤ); rwa [Int.cast_natCast] at this) (not_lt.1 fun hlt => ?_)
  have hg : (m : ℤ) * Int.gcdA m B.p + (B.p : ℤ) * Int.gcdB m B.p = 1 := by
    rw [← Int.gcd_eq_gcd_ab, Int.gcd_natCast_natCast,
      Nat.Coprime.gcd_eq_one ((B.fp.out.coprime_iff_not_dvd.2 hm).symm)]
    rfl
  have h1 := congrArg (fun z : ℤ => V (z : Ql B.p)) hg
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, map_one] at h1
  have h2 := Valuation.map_add V ((m : Ql B.p) * (Int.gcdA m B.p : ℤ)) ((B.p : Ql B.p) * (Int.gcdB m B.p : ℤ))
  rw [h1, map_mul, map_mul] at h2
  exact absurd h2 (not_le.2 (max_lt (lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hZ _)) hlt)
    (lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hZ _)) hp)))

theorem exists_unit (c : Coef B) {N : ℕ} (hN : N ≠ 0) :
    ∃ (k : ℕ) (u : c.O), u ≠ 0 ∧ (N : c.O) * u = (B.p : c.O) ^ k := by
  obtain ⟨k, N', hN', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN B.p B.fp.out.ne_one
  have hv := v_nat_coprime (B := B) N' hN'
  have h0 : (N' : Ql B.p) ≠ 0 := fun h => by rw [h, map_zero] at hv; exact zero_ne_one hv
  have hu : (N' : Ql B.p)⁻¹ ∈ Oof B c.Ep := by
    refine ⟨(c.Ep.inv_mem (natCast_mem c.Ep N') : (N' : Ql B.p)⁻¹ ∈ c.Ep), ?_⟩
    show Valued.v ((N' : Ql B.p)⁻¹) ≤ (1 : NNReal)
    rw [map_inv₀, hv, inv_one]
  refine ⟨k, ⟨_, hu⟩, fun h => h0 (inv_eq_zero.1 (congrArg Subtype.val h)), Subtype.ext ?_⟩
  push_cast
  rw [mul_assoc, mul_inv_cancel₀ h0, mul_one]

variable {c : Coef B} {W0 : BasicWeightData D}

def hK (u : c.O) : RamifiedHeckeFunction D c W0 where
  h g := if g ∈ KwG w hw then u else 0
  supp g hg v hv := by
    split_ifs at hg with h
    · exact (h.2 v fun e => hv (e ▸ hw)).2 hv
    · exact absurd rfl hg
  cpt := by
    have := quot_finite hw
    have := Fintype.ofFinite (KwG w hw ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w hw))
    refine ⟨Finset.univ.image fun q : KwG w hw ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w hw) => (q.out : FiniteAdelicGL₁₁ D), fun g hg => ?_⟩
    split_ifs at hg with h
    · let q : KwG w hw ⧸ (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).subgroupOf (KwG w hw) := QuotientGroup.mk ⟨g, h⟩
      refine ⟨_, Finset.mem_image.2 ⟨q, Finset.mem_univ _, rfl⟩, 1, (ArtinGaloisProofs.LocalLevelHeckeOperator.TameLocalLevelSubgroup D).one_mem, (q.out : FiniteAdelicGL₁₁ D)⁻¹ * g,
        Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (q.out_eq.trans rfl)), ?_⟩
      rw [one_mul, mul_inv_cancel_left]
    · exact absurd rfl hg
  binv g v v' hv hv' := by
    have h1 : v * g * v' ∈ KwG w hw ↔ g ∈ KwG w hw := by
      rw [(KwG w hw).mul_mem_cancel_right (localLevelSubgroup_le_KwG hw hv'), (KwG w hw).mul_mem_cancel_left (localLevelSubgroup_le_KwG hw hv)]
    exact if_congr h1 rfl rfl
  integ g x hx := by
    split_ifs with h
    · exact Submodule.smul_mem (DescendedBasicLattice c W0) u (VRep_mem_descendedBasicLattice_of_mem_KwG hw h x hx)
    · rw [ZeroMemClass.coe_zero, zero_smul, LinearMap.zero_apply]; exact Submodule.zero_mem _

theorem hK_support {u : c.O} (hu : u ≠ 0) (g : FiniteAdelicGL₁₁ D) : (hK (W0 := W0) hw u).h g ≠ 0 ↔ g ∈ KwG w hw :=
  ⟨fun h => by_contra fun h' => h (if_neg h'), fun h => by
    show (if g ∈ KwG w hw then u else 0) ≠ 0
    rwa [if_pos h]⟩

end ArtinGaloisProofs.BernsteinMaximalCompactElement
