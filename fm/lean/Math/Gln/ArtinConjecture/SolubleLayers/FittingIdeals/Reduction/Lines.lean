import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenSkewSymmetry
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenShapiro
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.R.Red
open Setting Matrix Lines Charts
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {S : Set (Place p)} {L : D.Layer} {Q : Finset D.Probe}

theorem tame_N (w : Place p) {x : 𝔾 p} (hx : x ∈ D.N) : w.tame x = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  let e : 𝔾 p →* ZMod (p ^ n) := (PadicInt.toZModPow n).toMonoidHom.comp ((Units.coeHom _).comp (eps p).toMonoidHom)
  let t : e.ker →* Multiplicative (ZMod (p ^ n)) := .mk' (fun g => .ofAdd (PadicInt.toZModPow n (w.tame g))) fun a b => by
    have : PadicInt.toZModPow n (eps p a : ℤ_[p]) = 1 := a.2
    simp [w.tame_mul, this]
  have c : Continuous (PadicInt.toZModPow (p := p) n) := IsLocallyConstant.continuous <|
    (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
      filter_upwards [Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-n : ℤ))] with b hb
      rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  have ho : IsOpen (e.ker : Set (𝔾 p)) :=
    (isOpen_discrete {1}).preimage (c.comp (Units.continuous_val.comp (eps p).continuous))
  have : IsGalPExt p e.ker (t.ker.map e.ker.subtype) := ⟨ho.isOpenMap_subtype_val _
    ((isOpen_discrete {0}).preimage (c.comp (w.continuous_tame.comp continuous_subtype_val))),
    Subgroup.map_subtype_le _, by rintro h hh _ ⟨u, hu, rfl⟩; exact ⟨_, t.normal_ker.conj_mem u hu ⟨h, hh⟩, rfl⟩,
    n, fun h hh => ⟨⟨h, hh⟩ ^ p ^ n, (map_pow t _ _).trans (by
      rw [← toAdd_eq_zero, toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]), rfl⟩⟩
  obtain ⟨u, hu, rfl⟩ := D.N_le_of_isGalPExt (fun x hx => by
    change PadicInt.toZModPow n (eps p x : ℤ_[p]) = 1
    simp [D.eps_N hx]) this hx
  rw [map_zero]; exact hu

theorem exists_c_smul (q : D.Probe) : ∃ n ∈ D.N, (n * D.c) • q.toMarked = ⟨q.w, q.τ⁻¹, q.φ⟩ := by
  obtain ⟨n, hn, hd⟩ : ∃ n ∈ D.N, n * D.c ∈ q.w.D := by
    obtain ⟨n, hn, hd⟩ := q.c_fixes
    exact ⟨_, D.conj_mem_N D.c_mem_F hn, by simpa using hd⟩
  have one : ∀ x ∈ q.w.I, x ∈ D.N → x = 1 := fun x hx h =>
    q.isDeep.moving.tame_injOn hx (one_mem _) (by rw [tame_N _ h, tame_N _ (one_mem D.N)])
  have mem : ∀ x, ∀ y ∈ D.K, D.c * x * D.c⁻¹ * y ∈ D.N → n * D.c * x * (n * D.c)⁻¹ * y ∈ D.N := fun x y hy h => by
    convert mul_mem (mul_mem hn h) (D.conj_mem_N (D.K_le_F (inv_mem hy)) (inv_mem hn)) using 1; group
  refine ⟨n, hn, Marked.ext (Place.mem_D.1 hd) (eq_inv_of_mul_eq_one_left (one _ ?_ (mem _ _ q.τK.2 q.c_τ)))
    (mul_inv_eq_one.1 (one _ ?_ (mem _ _ (inv_mem q.φK.2) q.c_φ)))⟩
  · exact mul_mem (Place.conj_mem_I hd q.isDeep.isTau.1.1) q.isDeep.isTau.1.1
  · exact Place.commutator_mem_I hd q.isDeep.isFrob.mem_D

variable (A) in
structure IsTw (ρ : MatRep D.GK (ZMod p) R) (S : Set (Place p)) (θ : D.W →* R) : Prop where
  rep : ρ.IsRep A S
  level : IsLevel D.K S
  notMem : ∀ q : D.Probe, q.w ∉ S
  polar : ∀ g i j, ρ (D.cK g) i j = ρ g⁻¹ (-j) (-i)
  map_N : ∀ g : D.GK, ↑g ∈ D.N → ρ g = 1
  map_φ : ∀ q : D.Probe, ρ q.φK = diagonal fun j => θ (D.ξ j q.φ)

def SimpleFor (θ : D.W →* R) (Q : Finset D.Probe) : Prop := ∀ q ∈ Q, ∀ j, j ≠ 0 → IsUnit (θ (D.ξ j q.φ) - 1)

variable (Q) in
abbrev marksK : Q → Marked p := fun q => q.1.toMarked
variable (R Q) in
abbrev baseFieldRows : Q → ZMod p → R := fun _ => Pi.single 0 1
variable (L Q) in
abbrev marksL : L.Places Q → Marked p := fun z => L.marked z.1 z.2
variable (L Q) in
abbrev layerRows (ρ : MatRep D.GK (ZMod p) R) : L.Places Q → ZMod p → R := fun z => ρ (L.lift z.2)⁻¹ 0
variable (L) in
abbrev up (ρ : MatRep D.GK (ZMod p) R) : MatRep L.U.toSubgroup (ZMod p) R := ρ.res L.le_K

theorem inK_frobenius (q : D.Probe) : inK D.K q.φ = q.φK := inK_of_mem _
theorem inK_tau (q : D.Probe) : inK D.K q.τ = q.τK := inK_of_mem _

namespace IsTw
variable {ρ : MatRep D.GK (ZMod p) R} {θ : D.W →* R} (h : IsTw A ρ S θ)
include h

theorem isLineMat (hs : SimpleFor θ Q) {q} (hq : q ∈ Q) : IsLineMat 1 (ρ q.φK) (Pi.single 0 1) 0 0 := by
  rw [h.map_φ, ← diagonal_one]; exact .of_diagonal 0 (by simp) (by simp) (hs q hq)

theorem linedK (t : Bool) (hQ : L.Splits Q) (hs : SimpleFor θ Q) :
    ρ.Lined A (D.side t) S (S \ (D.side t).P) (marksK Q) (baseFieldRows R Q) :=
  ⟨D.p_ne_two, .xi (by simpa using D.K_le_E) h.level, h.rep, ⟨fun q => q.1.isDeep, fun q => h.notMem q,
    fun a b g hg e => Subtype.ext (hQ.distinct _ a.2 _ b.2 ⟨g, hg, e⟩)⟩, fun q => by rw [inK_frobenius]; exact h.isLineMat hs q.2⟩

theorem lined_over_layer (t : Bool) (hQ : L.Splits Q) (hs : SimpleFor θ Q) :
    (up L ρ).Lined A (D.side t) S (S \ (D.side t).P) (marksL L Q) (layerRows L Q ρ) := by
  have deep := fun z : L.Places Q => L.marked_isDeep (hQ.split _ z.1.2) z.2
  refine ⟨D.p_ne_two, .xi (by simpa using L.le_K.trans D.K_le_E) (h.level.mono L.le_K), h.rep.res _,
    ⟨deep, fun z hz => h.notMem z.1 ((h.level.stable.smul_mem_iff (L.lift z.2).2).1 hz), hQ.isReps.inj⟩, fun z => ?_⟩
  have := (h.isLineMat hs z.1.2).conj (P := ρ (L.lift z.2)) (P' := ρ (L.lift z.2)⁻¹) (by simp [← map_mul])
  simp only [mul_one, ← map_mul, mul_inv_cancel, map_one, single_one_vecMul] at this
  rw [inK_of_mem (deep z).isFrob.mem]; exact this

theorem above (hQ : L.Splits Q) : GreenShapiro.Above ρ L.U.toSubgroup (marksK Q) (baseFieldRows R Q) (marksL L Q) (layerRows L Q ρ)
    Prod.fst fun z => L.lift z.2 where
  gal := ⟨L.le_K, fun g hg => L.conj_mem g (D.setting_le_conjugationFixedField hg)⟩
  τ_mem q := q.1.τ_mem L
  φ_mem q := (q.1.split_iff L).1 (hQ.split _ q.2)
  τ_fix q := by rw [inK_tau, h.rep.unr _ ⟨_, h.notMem q, q.1.isDeep.isTau.1.1⟩, vecMul_one]
  φ_fix q := by rw [inK_frobenius, h.map_φ, single_vecMul_diagonal]; simp
  Q_eq _ := rfl
  ℓ_eq _ := (single_one_vecMul _ _).symm
  primes_le w hw := by
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hw
    exact Set.mem_iUnion.2 (hQ.isReps.surj w ⟨q, q.2, hq⟩)

theorem green_alt [CA.IsCNL A] (hp : (p : R) = 0) (hc : D.CStable S) (t : Bool) (hQ : L.Splits Q) (hs : SimpleFor θ Q) :
    IsSkew id (ρ.green A S (S \ (D.side t).P) (marksK Q) (baseFieldRows R Q)) := by
  refine (h.linedK t hQ hs).green_skew (e := baseFieldRows R Q) (c := D.c) (B := .of fun i j => if -i = j then 1 else 0)
    ⟨fun q g hg => D.K_fixed g (q.1.isDeep.moving.toAbsoluteGalois_eq_one_of_mem_inertia hg), fun q => ?_, fun q ψ => by simp [q.1.tame_τ]⟩
    ⟨fun x => D.conj_mem_K D.c_mem_F, hc.mem_of_c_smul h.level.stable, fun x y e => ?_, fun _ => rfl, fun q => ?_⟩ fun w hw => ?_
  · rw [inK_frobenius, h.map_φ, diagonal_mulVec_single]; simp
  · rw [MatRep.tate_eq_dual hp fun g hg => by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.eps_K g hg]]
    obtain rfl : D.cK x = y := Subtype.ext e
    ext i j
    rw [mul_apply, mul_apply, Finset.sum_eq_single (-i) (by simp +contextual [eq_comm]) (by simp),
      Finset.sum_eq_single (-j) (by simp +contextual [neg_eq_iff_eq_neg]) (by simp)]
    simp [h.polar]
  · obtain ⟨n, hn, e⟩ := exists_c_smul q.1
    refine ⟨⟨n, D.N_le_K hn⟩, e, ?_⟩
    rw [h.map_N _ hn, vecMul_one, single_one_vecMul]; ext j; simp [Pi.single_apply, eq_comm]
  · refine ⟨hc w hw.1, fun k => hw.2 ⟨hw.1, ?_⟩⟩
    exact (((D.side t).smul_mem_P (by simpa using D.c_notMem_E)).1 k).2

end IsTw
end ArtinSoluble.R.Red
