import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.TraceAlongCell
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.RankOneBockstein
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx Lc _root_.ArtinAllFields.Cx.Blk _root_.ArtinAllFields.Cx.End EndMap AffineBundleTrace Topology Matrix
variable {p n q g : ℕ} [Fact p.Prime] [NeZero q] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q}

def cOne : List (ZMod q) → R
  | [x, y] => (y - x).val
  | _ => 0
def cTwo : List (ZMod q) → R
  | [x, y, z] => (((y - x).val + (z - y).val) / q : ℕ)
  | _ => 0

theorem carry (x y z : ZMod q) : q * (cTwo [x, y, z] : ℤ) = (y - x).val + (z - y).val - (z - x).val := by
  rw [eq_sub_iff_add_eq, ← sub_add_sub_cancel' y x z, ZMod.val_add, cTwo]; exact_mod_cast Nat.div_add_mod ..

theorem cast_cTwo (x y z : ZMod q) : (cTwo [x, y, z] : R) = (cTwo [x, y, z] : ℤ) := (Int.cast_natCast _).symm

theorem isClass_one (h : (q : R) = 0) : IsClass 1 (cOne (q := q) (R := R)) where
  inv | [x, y], _, _ => by simp [cOne]
  closed | [x, y, z], _ => by
            have := congrArg (Int.cast (R := R)) (carry x y z)
            simp only [Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast, h] at this
            simp only [cob, cOne]; linear_combination -this

theorem isClass_two : IsClass 2 (cTwo (q := q) (R := R)) where
  inv | [x, y, z], _, _ => by simp [cTwo]
  closed | [w, x, y, z], _ => by
            have : (cTwo [x, y, z] : ℤ) = cTwo [w, y, z] - cTwo [w, x, z] + cTwo [w, x, y] := mul_left_cancel₀ (NeZero.ne (q : ℤ)) (by simp only [mul_add, mul_sub, carry]; ring)
            simp only [cob, cast_cTwo (R := R), this]; push_cast; ring

theorem absorbs {M : ℕ} {B : Sh.Blk (n + 1) M K} {ζ : K} (co : Sh.Meta.IsCocycle X S B ζ k) (hB : ∀ v, ¬ B.Has v n) {G : Type} [Group G] {𝔅 : Set (GA K n × G × R)}
    (fine : ∀ b ∈ 𝔅, ∃ g t, B.IsTri X (levi (part S b.1, 1)) g t ∧ g ∈ cong (p * q ^ 2) K M ∧ ∃ s, t = s ^ q) : Absorbs p S 𝔅 (stab k) := by
  have e (T) (m : LeviBlockGroup n (Af K)) : levi (pm T m) = part T (levi m) := (part_levi ..).symm
  refine ⟨fun b m γ a => ?_, fun t γ a => ?_, fun u m γ a => ?_⟩ <;> rw [e]
  · obtain ⟨g, _, h, m, s, rfl⟩ := fine b m
    simpa only [part_levi, part_part, Set.inter_self] using co.tri _ _ _ h m (fun i => ⟨_, map_pow (part S) (s _) q⟩) γ a
  · have tr := (BorelIwasawa.isTri_snoc X (0 : Fin n → Af K) (m := (1, t)) (t := 1)).2 ⟨by simp [Side.IsTri], rfl⟩
    rw [rad_zero, one_mul] at tr
    have cs {v} {i : Fin (n + 1)} (h : B.Has v i) : ∃ j : Fin n, j.castSucc = i := Fin.exists_castSucc_eq.2 (by rintro rfl; exact hB v h)
    refine co.tri _ 1 _ ⟨map_one _, fun v m i j => ?_, fun v i h => by obtain ⟨i, rfl⟩ := cs h; simp, fun v i j l _ => congrArg _ (tr i j l)⟩ (one_mem _) (fun _ => ⟨1, by simp⟩) γ a
    obtain ⟨i', a⟩ := cs (Sh.Par.has_idx m i)
    obtain ⟨j', b⟩ := cs (Sh.Par.has_idx m j)
    simp [one_apply, ← (Sh.Par.idx_mono B v).injective.eq_iff, ← a, ← b]
  · exact co.off _ (cong_anti (one_dvd p) (EndMap.levi_mem m.1 m.2)) γ a

open ArtinAllFields.Zeta in
theorem bockstein_second_cap {τ : Chr q K} (ok : RankOneChains.Ok p S (1 : (Af K)ˣ →* Rˣ)) (cy : IsCyc R q) (sm : IsLocallyConstant (τ ∘ part S)) {κ} (b : RankOneChains.IsCap (R := R) X S 1 τ 2 κ) :
    Htpy R (-2) ((X.one S 1).cap (X.one S 1) id 2 (mulBy (cTwo (R := R)) (gauge (n := 0) fun γ _ => (τ (part S (princ γ.det))).toAdd))) κ := by
  set σ := gauge (n := 0) fun γ _ => (τ (part S (princ γ.det))).toAdd
  have val (v a) : σ v a = -(τ (part S (princ v.g.det))).toAdd := by simp [σ, gauge]
  have G : IsGauge (X.one S (1 : (Af K)ˣ →* Rˣ)) (X.one S (1 : (Af K)ˣ →* Rˣ)).act σ :=
    ⟨fun γ a => ⟨1, (X.emb γ)⁻¹ * a, -(τ (part S (princ γ.det))).toAdd, fun _ => (one_smul ..).symm, fun v => by
      rw [val, val, show ((X.one S (1 : (Af K)ˣ →* Rˣ)).act γ v).g = γ * v.g from rfl]; simp⟩,
      fun _ v u _ m => Submodule.smul_mem _ (u (σ v 1)) m, fun _ v u _ m => Submodule.smul_mem _ (u (σ v 1)) m⟩
  have ex (x : ZMod q) : (q : ℤ) ∣ x.val + (-x).val := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by simp)
  choose e he using ex
  have L := G.isCap (g := 2) (c := fun l => (BocksteinCap.letter (l.map fun x => .ofAdd (-x)) : R)) fun | [x, y, z], _, _ => by simp [BocksteinCap.letter]
  have := (G.isCap (g := 1) (c := fun l => (e (l.getD 1 0 - l.getD 0 0) : R)) fun | [x, y], _, _ => by simp).htpy (G.isCap isClass_two.1)
    L X.valid_sys X.valid_sys fun s t _ l f _ => by
      refine (RankOneChains.LatticeCoefficients.mem_null X).2 (funext fun a => ?_)
      obtain ⟨x, y, z, h⟩ := List.length_eq_three.1 ((t.length_map (σ · a)).trans l)
      have : (cTwo [x, y, z] : ℤ) = -cTwo [-x, -y, -z] + e (z - y) - e (z - x) + e (y - x) :=
        mul_left_cancel₀ (NeZero.ne (q : ℤ)) (by simp only [mul_add, mul_sub, mul_neg, carry, ← he, neg_sub']; ring)
      rw [Pi.sub_apply, Pi.sub_apply, cob_mulBy, mulBy, mulBy, h, cast_cTwo, this, show BocksteinCap.letter ([x, y, z].map fun x => .ofAdd (-x)) = -cTwo [-x, -y, -z] from rfl]
      simp [cob]; ring
  refine this.trans (.trans (.of_eq (LinearMap.congr_fun (Sys.hom_ext fun s _ f m => ?_))) (bockstein_cap_rank_one X ok cy sm le_rfl b).symm)
  have I : BocksteinCap.Inv (X.one S (1 : (Af K)ˣ →* Rˣ)) fun s => (BocksteinCap.letter (s.map fun v => τ (part S (princ v.g.det))) : R) := ⟨X.valid_sys, fun γ s => by
    have e (v) : ((X.one S (1 : (Af K)ˣ →* Rˣ)).act γ v).g = γ * v.g := rfl
    rcases s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp only [List.map, BocksteinCap.letter, e, map_mul, mul_div_mul_left_eq_div]⟩
  rw [L.cap_of X.valid_sys X.valid_sys m, BocksteinCap.cp, (I.isCo 2).desc_of m, List.map_id]
  unfold mulBy
  simp only [List.map_map, Function.comp_def, val, neg_neg, ofAdd_toAdd]
  exact ((X.one S 1).isCo_of.lin _).smul _ f m

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
