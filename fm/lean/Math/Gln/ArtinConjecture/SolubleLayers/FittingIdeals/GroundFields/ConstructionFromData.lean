import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.AuxiliaryPrimes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.FiniteExtensions
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.SettingOfGroundField
noncomputable section
namespace ArtinSoluble.R.Construct
open Filter Pointwise
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum Kf LieOverSamePlace IsAbelianProPQuotient₂)
variable {p : ℕ} [hp : Fact p.Prime] {g : GQ}

theorem samePl_iff {A : Fld} {w v : QPlace} : LieOverSamePlace A w.ideal v.ideal ↔ ∃ g ∈ Gal A, g • v = w := by
  refine ⟨fun h => (FrobeniusInertiaGalois₂.trans_primes A v.ideal w.ideal h.symm).imp fun g k => ⟨k.1, QPlace.ext k.2.symm⟩, ?_⟩
  rintro ⟨g, hg, rfl⟩
  refine Ideal.ext fun x => ?_
  rw [Ideal.mem_under, Ideal.mem_under, QPlace.smul_ideal, Ideal.mem_pointwise_smul_iff_inv_smul_mem, FrobeniusInertiaGalois₂.smul_alg (inv_mem hg)]

theorem Ground.anti_of_anti (G : Ground p) {A : Type} [AddCommGroup A] [TopologicalSpace A] {a : GQ → A} (h : IsChar G.M a)
    {c c' : GQ} (hc : c ∈ G.TotallyRealCompositum) (e : G.η c = -1) (hc' : c' ∈ G.TotallyRealCompositum) (e' : G.η c' = -1)
    (k : ∀ x ∈ G.M, a (c * x * c⁻¹) = -a x) : ∀ x ∈ G.M, a (c' * x * c'⁻¹) = -a x := fun x hx => by
  have m : c⁻¹ * c' ∈ G.M := G.mem_M.2 ⟨mul_mem (inv_mem hc) hc', by simp [e, e']⟩
  rw [← h.conj m hx, ← k _ (mul_mem (mul_mem m hx) (inv_mem m))]
  simp [mul_assoc]

theorem root_eq {P : Ideal AlgebraicIntegers₃} [P.IsMaximal] {n : ℕ} (hn : (n : AlgebraicIntegers₃) ∉ P) {x y : AlgebraicIntegers₃} (hx : x ^ n = 1) (hy : y ^ n = 1)
    (h : x - y ∈ P) : x = y := by
  have e := geom_sum₂_mul x y n
  rw [hx, hy, sub_self] at e
  refine sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left fun e => hn ?_)
  have := congrArg (Ideal.Quotient.mk P) e
  simp only [map_sum, map_mul, map_pow, map_zero, Ideal.Quotient.eq.2 h, geom_sum₂_self] at this
  have u : IsUnit y := .of_pow_eq_one hy (by rintro rfl; simp at hn)
  rwa [((u.map _).pow _).mul_left_eq_zero, ← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem] at this

variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8}
  {d10 : AuxiliaryFieldDatum d9}

def patchPlace (d11 : ReflectionTowerDatum d10) (g : d11.gs) : Place p := Place.ofSeq p fun n => ⟨d11.q g n, (d11.frob g g.2 n).1⟩
def patchPlaces (d11 : ReflectionTowerDatum d10) : Set (Place p) := {w | ∃ (g : d11.gs) (s : 𝔾 p), toAbsoluteGalois p s ∈ Gal d9.F ∧ s • patchPlace d11 g = w}

theorem eventually_mem_Fn (d11 : ReflectionTowerDatum d10) (y : Qb) : ∀ᶠ n in (NatHyperfilter : Filter ℕ), y ∈ d11.Fn n :=
  let ⟨m, h⟩ := d11.exh y
  ((eventually_ge_atTop m).filter_mono Nat.hyperfilter_le_atTop).mono fun _ k => d11.mono k h

namespace InOmega
variable {F : Fld} (H : InOmega d10 F)

theorem mem_ground_compositum_iff : g ∈ H.ground.TotallyRealCompositum ↔ g ∈ Gal F ∧ g ∈ Gal d6.M :=
  and_congr_right fun h => ((d6.hM g).trans (and_iff_right (H.gal_le_gal_subfield h))).symm

theorem M_eq : DworkFamily.St.Gal (d2.k ⊔ F ⊔ d6.M) = H.ground.M := Subgroup.ext fun g => by
  have : g ∈ Gal F → (g ∈ Gal d2.k ↔ H.ground.η g = 1) := fun h => mem_k (H.gal_le_gal_subfield h)
  change g ∈ Gal _ ↔ _
  rw [mem_sup, mem_sup, Ground.mem_M, mem_ground_compositum_iff]; tauto

variable (h6 : d6.Claims) {c : GQ} (hc : c ∈ H.ground.TotallyRealCompositum) (ηc : H.ground.η c = -1) {v : QPlace} (hv : v.char = p)
  {d : ℕ} {a : GQ → Fin d → ℤ_[p]} (hW : IsAbelianProPQuotient₂ (d2.k ⊔ F ⊔ d6.M) d7.frakKCompositumM c v.ideal d a)

include hc ηc in
theorem orbit_iff (w : QPlace) : (∃ s ∈ Gal (d7.frakKPlus ⊔ d6.M), s • v = w) ↔
    LieOverSamePlace d7.frakKCompositumM w.ideal v.ideal ∨ LieOverSamePlace d7.frakKCompositumM w.ideal (c • v).ideal := by
  have m : ∀ g, g ∈ Gal d7.frakKCompositumM ↔ g ∈ Gal (d7.frakKPlus ⊔ d6.M) ∧ H.ground.η g = 1 := fun g => by
    have : g ∈ Gal d7.frakKPlus → (g ∈ Gal d2.k ↔ H.ground.η g = 1) := fun h => mem_k (Gal_anti (field_le_largerField d7) h)
    simp only [I7.frakKCompositumM, I7.kk, mem_sup]; tauto
  have c1 : c ∈ Gal (d7.frakKPlus ⊔ d6.M) := mem_sup.2 ⟨Gal_anti H.kkp_le_field hc.1, (H.mem_ground_compositum_iff.1 hc).2⟩
  simp only [samePl_iff, m]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases Int.units_eq_one_or (H.ground.η s) with e | e
    exacts [.inl ⟨s, ⟨hs, e⟩, rfl⟩, .inr ⟨s * c⁻¹, ⟨mul_mem hs (inv_mem c1), by simp [e, ηc]⟩, by simp [mul_smul]⟩]
  · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [⟨s, hs.1, rfl⟩, ⟨_, mul_mem hs.1 c1, mul_smul _ _ _⟩]

def axis : H.ground.Axis where
  Z := {w | ∃ s ∈ Gal (d7.frakKPlus ⊔ d6.M), s • v = w}
  d := d
  a := a
  nonempty := ⟨_, 1, one_mem _, rfl⟩
  char := by rintro _ ⟨s, -, rfl⟩; simpa using hv
  smul_mem := by
    rintro _ ⟨s, hs, rfl⟩ t ht
    have t1 := Gal_anti H.kkp_le_field ht
    refine ⟨fun ⟨u, hu, e⟩ => ?_, fun e => ⟨_, mul_mem (mem_sup.2 ⟨t1, (H.mem_ground_compositum_iff.1 ⟨ht, e⟩).2⟩) hs, mul_smul _ _ _⟩⟩
    rw [mem_sup] at hs hu
    have hD : u⁻¹ * t * s ∈ v.D := QPlace.mem_D.2 (by rw [mul_smul, mul_smul, ← e, inv_smul_smul])
    obtain ⟨m1, m2, -⟩ := mem_gal_iff_cocycle_zero_and_quadChar_one.1 (mem_Gal.2 (h6.2.1 _ (isOver hv) _
      ⟨v.D_eq.le hD, Gal_anti (field_le_largerField d7) (mul_mem (mul_mem (inv_mem hu.1) t1) hs.1)⟩))
    have m3 : u⁻¹ * t * s ∈ Gal d6.M := (d6.hM _).2 ⟨m1, m2⟩
    exact (H.mem_ground_compositum_iff.2 ⟨ht, by simpa using mul_mem hu.2 (mul_mem m3 (inv_mem hs.2))⟩).2
  small :=
    have h : IsChar H.ground.M a := H.M_eq ▸ ⟨hW.hom, hW.cont⟩
    ⟨h, H.ground.anti_of_anti h hc ηc H.ground.conjugation_mem_totallyRealCompositum H.ground.η_c (H.M_eq ▸ hW.inv), fun w hw x hx hM =>
      hW.ram _ w.isMaximal (fun h => hw ((H.orbit_iff hc ηc w).2 (.inl h))) (fun h => hw ((H.orbit_iff hc ηc w).2 (.inr h)))
        x ⟨hx, H.M_eq.ge hM⟩⟩
  onto := H.M_eq ▸ hW.onto
  largest b h := by
    have := hW.univ b
    rw [H.M_eq] at this
    exact (this h.mul h.cont (H.ground.anti_of_anti h.toIsChar H.ground.conjugation_mem_totallyRealCompositum H.ground.η_c hc ηc h.anti)
      fun P hP n1 n2 x hx => h.unram ⟨P, hP⟩ (fun k => ((H.orbit_iff hc ηc _).1 k).elim n1 n2) x hx.1 hx.2).exists

include H in
theorem apply_eq_of_mem_D (d11 : ReflectionTowerDatum d10) (g : d11.gs) {x : 𝔾 p} (hx : x ∈ (patchPlace d11 g).D) {y : Qb}
    (hy : (g : GQ) y = y) : toAbsoluteGalois p x ∈ Gal d9.F → toAbsoluteGalois p x y = y := by
  have := H.base.fd
  have := FrobeniusInertiaGalois₂.nf d9.F
  have cl : IsClosed {s : GQ | s ∈ Gal d9.F → s y = y} :=
    isClosed_imp (isOpen_Gal d9.F) ((GQ.isLocallyConstant_apply y).isClosed_fiber y)
  rw [patchPlace, Place.D_ofSeq] at hx
  refine (limSub_subset (C := toAbsoluteGalois p ⁻¹' {s : GQ | s ∈ Gal d9.F → s y = y}) (U := fun n => (⟨d11.q g n, (d11.frob g g.2 n).1⟩ : QPlace).D)
    (cl.preimage (f := toAbsoluteGalois p) (toAbsoluteGalois p).continuous) (fun s hs => ?_)) hx
  rw [Set.mem_preimage, toAbsGaloisRat_ofSeq]
  refine cl.mem_of_tendsto (tendsto_ultralimit s) ((eventually_mem_Fn d11 y).mono fun n hn hF => ?_)
  obtain ⟨hm, -, hf⟩ := d11.frob g g.2 n
  obtain ⟨_, hle, -⟩ := d11.fin n
  have st : ∀ f, FrobeniusInertiaGalois₂.IsFrob d9.F (d11.q g n) f → f ∈ MulAction.stabilizer GQ y := fun f h =>
    have e : f⁻¹ y = y := (hf f h y hn).trans hy
    inv_mem_iff.1 (MulAction.mem_stabilizer_iff.2 (by rwa [AlgEquiv.smul_def]))
  obtain ⟨f, h⟩ := FrobeniusInertiaGalois₂.exists_frob d9.F (d11.q g n)
  have hD := hs n
  rw [QPlace.D_eq] at hD
  obtain ⟨j, i, hi, k, hk, e⟩ := FrobeniusInertiaGalois₂.cyc (d11.Fn n) hle h hF hD
  have h1 := st (i * f) ⟨(Gal d9.F).mul_mem hi.2 h.1, fun z => by
    simpa [mul_smul] using add_mem (FrobeniusInertiaGalois₂.mem_Ine.1 hi.1 (f • z)) (h.2 z)⟩
  have h2 : k ∈ MulAction.stabilizer GQ y := MulAction.mem_stabilizer_iff.2 (by rw [AlgEquiv.smul_def, mem_Gal.1 hk y hn])
  rw [e, ← AlgEquiv.smul_def, ← MulAction.mem_stabilizer_iff]
  exact mul_mem (mul_mem (pow_mem (st f h) j) ((Subgroup.mul_mem_cancel_right _ (st f h)).1 h1)) h2

theorem isPatching {d11 : ReflectionTowerDatum d10} (h11 : ArtinGalois.AutomorphyLiftingGlobalData.Claims11 d11) : H.ground.IsPatching (patchPlaces d11) := by
  have := H.base.fd
  have := FrobeniusInertiaGalois₂.nf d9.F
  have hm := fun (g : d11.gs) n => (d11.frob g g.2 n).1
  choose f hf using fun (g : d11.gs) n => FrobeniusInertiaGalois₂.exists_frob d9.F (d11.q g n)
  have cj : ∀ s ∈ Gal d9.F, ∀ x ∈ Gal (d9.K ⊔ d10.Ω), s * x * s⁻¹ ∈ H.ground.K := fun s hs x hx =>
    H.mem_K.2 ⟨Gal_anti H.le (conj_Ω d10 hs (mem_sup.1 hx).2), (H.base.mem_K.1 (H.base.ground.conj_K hs (mem_sup.1 hx).1)).2⟩
  refine ⟨⟨?_, (Set.finite_range fun g => (patchPlace d11 g).char).subset ?_⟩, ?_, ?_, ?_⟩
  · rintro t ht _ ⟨g, s, hs, rfl⟩
    exact ⟨g, t * s, by rw [map_mul]; exact mul_mem (Gal_anti H.ge ht) hs, mul_smul _ _ _⟩
  · rintro _ ⟨_, ⟨g, s, -, rfl⟩, rfl⟩
    exact ⟨g, by simp⟩
  · rintro _ ⟨g, s, -, rfl⟩ h
    obtain ⟨n, hn⟩ := (Germ.coe_eq.1 ((Place.char_ofSeq _).symm.trans (Place.smul_mem_pPlaces.1 h))).exists
    exact (d11.frob g g.2 n).2.1 (isOver hn).2
  · rintro _ ⟨g, s, hs, rfl⟩ x hx hF
    have key := fun y hy => H.apply_eq_of_mem_D d11 g (Place.mem_D_smul.1 hx) (y := y) hy
      (by simpa using mul_mem (mul_mem (inv_mem hs) (Gal_anti H.ge hF)) hs)
    constructor
    · simpa [mul_assoc] using cj _ hs _ (mem_Gal.2 fun y hy => key y (mem_Gal.1 (d11.refl g g.2).1.2.1 y hy))
    suffices eps p (s⁻¹ * x * s) = 1 by simpa using this
    refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => (mem_cyc.1 (mem_adjoin.2 fun z hz => key z ?_)).trans (map_one _).symm)
    obtain ⟨-, np, e⟩ := d11.frob g g.2 n
    rw [← e _ (hf g n) z (le_sup_right.trans (d11.big n) (IntermediateField.subset_adjoin _ _ hz))]
    let u : AlgebraicIntegers₃ := ⟨z, IsIntegral.of_pow (pow_pos hp.out.pos n) (by rw [show z ^ p ^ n = 1 from hz]; exact isIntegral_one)⟩
    have hu : u ^ p ^ n = 1 := Subtype.ext hz
    have h1 : f g n • u - u ^ DworkFamily.St.qN d9.F (d11.q g n) ∈ d11.q g n := (hf g n).2 u
    rw [pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ 1 _).1 (((h11 g g.2).1 n).2.1.trans Nat.cast_one.symm)) hu, pow_one] at h1
    have h2 := root_eq (n := p ^ n) (fun h => np ((hm g n).isPrime.mem_of_pow_mem n (by simpa using h)))
      (by rw [← smul_pow', hu, smul_one]) hu h1
    exact congrArg Subtype.val (inv_smul_eq_iff.2 h2.symm)
  · rintro _ ⟨g, s, hs, rfl⟩
    obtain ⟨⟨-, r1, r2⟩, r3⟩ := d11.refl g g.2
    have e : toAbsoluteGalois p (ofSeq p fun n => (f g n)⁻¹) = g := by
      rw [toAbsGaloisRat_ofSeq]
      refine AlgEquiv.ext fun y => ?_
      obtain ⟨n, a, b⟩ := ((eventually_apply_ultralimit (GQ.isLocallyConstant_apply y) fun n => (f g n)⁻¹).and (eventually_mem_Fn d11 y)).exists
      exact a.symm.trans ((d11.frob g g.2 n).2.2 _ (hf g n) y b)
    refine ⟨s * (ofSeq p fun n => (f g n)⁻¹) * s⁻¹, Place.conj_mem_D_smul.2 ?_, ?_⟩
    · rw [patchPlace, Place.D_ofSeq]
      exact ofSeq_mem_limSub (.of_forall fun n => (QPlace.D_eq _).ge (inv_mem (FrobeniusInertiaGalois₂.frob_Dec (hf g n))))
    rw [map_mul, map_mul, map_inv, e]
    refine ⟨cj _ hs _ r1, ?_, fun b hb an ne => ?_⟩
    · rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact Units.ext ((ω_eq _).symm.trans r2)
    have eE : DworkFamily.St.Gal d2.E = H.ground.η.ker := Subgroup.ext fun _ => quadChar_eq_one.symm
    have gE : (g : GQ) ∈ H.ground.η.ker := H.base.ground.η_K (mem_sup.1 r1).1
    have r := r3 b
    rw [eE] at r
    have r := r hb.mul hb.cont (fun c h => an c (H.ground.cx c h).2.2.1) ne
    rcases Int.units_eq_one_or (H.ground.η (toAbsoluteGalois p s)) with k | k
    · rwa [hb.conj k gE]
    · rwa [an _ k _ gE, neg_ne_zero]

variable {d11 : ReflectionTowerDatum d10} (h11 : ArtinGalois.AutomorphyLiftingGlobalData.Claims11 d11)

def setting : Setting p := H.ground.setting (H.axis h6 hc ηc hv hW) (H.ground.nonempty_lifts _).some (H.isPatching h11)

theorem setting_F (x) : x ∈ (H.setting h6 hc ηc hv hW h11).F ↔ toAbsoluteGalois p x ∈ Gal F := .rfl
theorem setting_K (x) : x ∈ (H.setting h6 hc ηc hv hW h11).K ↔ toAbsoluteGalois p x ∈ Gal (Kf d7 F) := .rfl
theorem setting_K1 (x) : x ∈ (H.setting h6 hc ηc hv hW h11).K1 ↔ toAbsoluteGalois p x ∈ Gal (Kf d7 F ⊔ d6.Mt) := .rfl
theorem setting_R : (H.setting h6 hc ηc hv hW h11).R = patchPlaces d11 := rfl
theorem setting_ξ {x} (hx : toAbsoluteGalois p x ∈ Gal (Kf d7 F)) (h0 : d6.c (toAbsoluteGalois p x) = 0) :
    (H.setting h6 hc ηc hv hW h11).ξ 0 x = Multiplicative.ofAdd (a (toAbsoluteGalois p x)) := by
  have key : ∀ (G : Ground p) (X : G.Axis) m, ∀ g ∈ G.K, G.rot g = 0 → X.gauge m 0 g = X.a g := fun G X m g hg h => by
    have ht : G.t 0 ∈ G.M := ⟨⟨G.t_F 0, G.rot_t 0⟩, G.η_K (G.t_K 0)⟩
    simpa [Ground.Axis.gauge, X.inducedCocycle_apply_of_mem hg, G.act_zero, h, G.η_K hg] using
      X.small.toIsChar.conj (y := g) (inv_mem ht) ⟨⟨G.K_le_F hg, h⟩, G.η_K hg⟩
  exact key H.ground (H.axis h6 hc ηc hv hW) _ _ hx h0

end InOmega
end ArtinSoluble.R.Construct
