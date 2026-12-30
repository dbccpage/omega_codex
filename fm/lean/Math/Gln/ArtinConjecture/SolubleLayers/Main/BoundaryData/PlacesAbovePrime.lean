import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.GroundFields.ConstructionFromData
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct NumberField
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal mem_of_fixed)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum LieOverSamePlace)
variable {p : ℕ} [hp : Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} (d10 : AuxiliaryFieldDatum d9) {v : QPlace}

theorem le_of_gal {k L : Fld} (h : Gal L ≤ Gal k) : k ≤ L := fun _ hx => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) _ hx

theorem fd_F (d9 : I9 d8) : FiniteDimensional ℚ d9.F := by
  have := d7.st2.1.2.1; have := d7.st3.1.2.1; have := d1.fdQ
  have : ∀ m ≤ d9.m, FiniteDimensional ℚ (d9.t m) := by
    rintro (_ | m) h
    · rw [d9.tower.1, I7.frakKPlus]; infer_instance
    · exact (d9.tower.2 m h).1.2.1
  exact this _ le_rfl

theorem omega_step {U U' : Subgroup GQ} (o : IsOpen (U' : Set GQ)) (l : U' ≤ U) (hF : U ≤ Gal d9.F) (hΩ : Gal d10.Ω ≤ U)
    (hn : ∀ g ∈ U, ∀ x ∈ U', g * x * g⁻¹ ∈ U') (hi : U'.relIndex U = p) : Gal d10.Ω ≤ U' := by
  obtain ⟨k, _, rfl⟩ := GQ.exists_field (Subgroup.isOpen_mono l o)
  obtain ⟨L, _, rfl⟩ := GQ.exists_field o
  have : ((Gal L).subgroupOf (Gal k)).Normal := ⟨fun x hx g => hn g g.2 x hx⟩
  have : ((Gal L).subgroupOf (Gal k)).FiniteIndex := ⟨hi.trans_ne hp.out.ne_zero⟩
  obtain ⟨σ, hσ⟩ := (isCyclic_of_prime_card (α := Gal k ⧸ (Gal L).subgroupOf (Gal k)) hi).exists_monoid_generator
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective σ
  refine Gal_anti ((d10.hΩ.2.2.2.2.2 k (le_of_gal hF) (le_of_gal hΩ) ‹_›).1 L ⟨le_of_gal l, ‹_›, ?_,
    fun g hg x hx => mem_of_fixed fun h hh => ?_, σ, σ.2, fun g hg => ?_⟩)
  · have := Subgroup.relIndex_mul_index l
    rw [hi, index_Gal, index_Gal] at this; exact this.symm
  · exact g.symm_apply_eq.1 (mem_Gal.1 (hn g⁻¹ (inv_mem hg) h hh) x hx)
  · obtain ⟨m, hm⟩ := hσ (⟨g, hg⟩ : Gal k)
    exact ⟨m, fun x hx => (σ.1 ^ m).symm_apply_eq.1 (mem_Gal.1 (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq (a := σ ^ m)).1 hm)) x hx)⟩

theorem omega_char {Q : Type} [CommGroup Q] [IsCyclic Q] (k : ℕ) (χ : GQ →* Q) (o : IsLocallyConstant χ)
    (h : ∀ g ∈ Gal d10.Ω, χ g ^ p ^ k = 1) : ∀ g ∈ Gal d10.Ω, χ g = 1 := by
  induction k generalizing χ with
  | zero => simpa using h
  | succ k ih =>
    let U := Gal d9.F ⊓ (χ ^ p).ker
    have hU : Gal d10.Ω ≤ U := le_inf (Gal_anti d10.hΩ.1) (ih (χ ^ p) (o.comp (· ^ p)) (by simpa [pow_succ', pow_mul] using h))
    have : χ.ker.relIndex U ∣ p := by
      rw [Subgroup.relIndex_ker, ← IsCyclic.exponent_eq_card]
      exact Monoid.exponent_dvd_of_forall_pow_eq_one (by rintro ⟨_, g, hg, rfl⟩; exact Subtype.ext hg.2)
    obtain e | e := (Nat.dvd_prime hp.out).1 this
    · exact hU.trans (Subgroup.relIndex_eq_one.1 e)
    exact (omega_step d10 (U := U) (U' := U ⊓ χ.ker) (((have := fd_F d9; isOpen_Gal d9.F).inter ((o.comp (· ^ p)).isOpen_fiber 1)).inter
      (o.isOpen_fiber 1)) inf_le_left inf_le_left hU
      (fun g hg x hx => ⟨U.mul_mem (U.mul_mem hg hx.1) (inv_mem hg), χ.normal_ker.conj_mem x hx.2 g⟩)
      (by rwa [Subgroup.inf_relIndex_left])).trans inf_le_right

open PadicInt in
theorem omega_eps {g : GQ} (hg : g ∈ Gal d10.Ω) (h : g ∈ Gal (DworkFamily.St.cyc p)) : Cheb.padicCyclotomicCharacter₂ p g = 1 := by
  have key : ∀ n, (Cheb.padicCyclotomicCharacter₂ p g).1 ^ (p - 1) = 1 → toZModPow n (Cheb.padicCyclotomicCharacter₂ p g).1 = toZModPow n 1 := fun n e => by
    have eq : ∀ m (x : ℤ_[p]), toZModPow m x = 1 ↔ (p : ℤ_[p]) ^ m ∣ x - 1 := fun m x => by
      rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    have h1 := (eq 1 _).1 (mem_cyc.1 (by rwa [pow_one]) : toZModPow 1 (Cheb.padicCyclotomicCharacter₂ p g).1 = 1)
    rw [pow_one] at h1
    rw [map_one, ← pow_eq_one_iff_of_coprime (((Nat.coprime_self_sub_right hp.out.one_le).2 (by simp)).pow_left n),
      ← map_pow, ← map_pow, e, eq]
    exact ⟨(pow_dvd_pow _ n.le_succ).trans (by simpa using dvd_sub_pow_of_dvd_sub h1 n), map_one _⟩
  refine Units.ext (ext_of_toZModPow.1 fun n => key n (ext_of_toZModPow.1 ?_))
  rintro (_ | n)
  · exact (ZMod.subsingleton_iff.2 rfl).elim _ _
  have := ZMod.isCyclic_units_of_prime_pow p hp.out (by have := d3.ge7; omega) (n + 1)
  let χ := (Units.map (toZModPow (n + 1)).toMonoidHom).comp (Cheb.padicCyclotomicCharacter₂ p).toMonoidHom
  have o : IsLocallyConstant χ := .desc _ Units.val ((Qb.isLocallyConstant_toZModPow (n + 1)).comp_continuous
    (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Qb))) Units.val_injective
  rw [map_pow, map_one]
  refine congrArg Units.val (omega_char d10 n (χ ^ (p - 1)) (o.comp (· ^ (p - 1))) (fun g _ => ?_) g hg)
  rw [MonoidHom.pow_apply, ← pow_mul', ← Nat.totient_prime_pow_succ hp.out, ZMod.pow_totient]

theorem two_places (h : LieOverSamePlace d2.E v.ideal d3.P) : LieOverSamePlace d2.k v.ideal d3.v0 ∨ LieOverSamePlace d2.k v.ideal d3.v1 := by
  have key : ∀ w : QPlace, (p : AlgebraicIntegers₃) ∈ w.ideal → ∀ g ∈ Gal d2.E, quadChar (-(d2.q2 : ℚ)) g = 1 →
      LieOverSamePlace d2.k (g • w).ideal w.ideal := fun w hw g hg e => by
    obtain ⟨d, hd, ed⟩ := d3.inert.2 _ w.isMaximal hw g⁻¹
    exact samePl_iff.2 ⟨g * d, mem_sup.2 ⟨mul_mem (mem_sup.2 ⟨hg, quadChar_eq_one.1 e⟩)
      (mem_Gal.2 (d3.split _ w.isMaximal hw d hd 1)), agree ed⟩, by rw [mul_smul, QPlace.mem_D.1 (w.D_eq.ge hd)]⟩
  let v0 : QPlace := ⟨_, d3.o0.1⟩
  let v1 : QPlace := ⟨_, d3.o1.1⟩
  obtain ⟨g, hg, rfl⟩ := (samePl_iff (v := v0)).1 (h.trans d3.e0.symm)
  obtain ⟨t, ht, e⟩ := (samePl_iff (w := v0) (v := v1)).1 (d3.e0.trans d3.e1.symm)
  refine (Int.units_eq_one_or _).imp (key v0 d3.o0.2 g hg) fun h => ?_
  rw [← e, ← mul_smul]
  refine key v1 d3.o1.2 _ (mul_mem hg ht) ?_
  rw [map_mul, h, (Int.units_eq_one_or (quadChar _ t)).resolve_left fun h => d3.ne (by
    have := key v1 d3.o1.2 t ht h; rwa [e] at this)]; rfl

theorem mem_gal_iff {k : Fld} [NumberField k] (hv : v.char = p) (hI : v.I ≤ Gal k) {f : ℕ} (f0 : f ≠ 0)
    (hq : DworkFamily.St.qN k v.ideal = p ^ f) {d : GQ} (hd : d ∈ v.D) : d ∈ Gal k ↔ ∀ z : Qb, z ^ (p ^ f - 1) = 1 → d z = z := by
  have : NeZero (p ^ f - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.one_lt_pow f0 hp.out.one_lt)⟩
  have pr := Qb.zeta_prim (p ^ f - 1)
  generalize Qb.zeta _ = ζ at pr
  have cop : (p ^ f - 1).Coprime v.char :=
    ((Nat.coprime_self_sub_left (NeZero.pos (p ^ f))).2 (by simp)).of_dvd_right (hv.dvd.trans (dvd_pow_self p f0))
  let U := MulAction.stabilizer GQ ζ
  suffices d ∈ Gal k ↔ d ∈ U from this.trans ⟨fun (h : d ζ = ζ) z hz => by
    obtain ⟨i, -, rfl⟩ := pr.eq_pow_of_pow_eq_one hz; rw [map_pow, h], fun h => h _ pr.pow_eq_one⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((isOpen_Gal k).inter ((GQ.isLocallyConstant_apply ζ).isOpen_fiber ζ)) ⟨(Gal k).one_mem, rfl⟩
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  obtain ⟨j, i, hi, e⟩ := hφ.generates (U := W.toSubgroup) W.isOpen (inv_mem hd)
  have hw := hW ((QuotientGroup.eq (b := φ ^ j * i)).1 e)
  have red : ∀ V : Subgroup GQ, i ∈ V → d⁻¹⁻¹ * (φ ^ j * i) ∈ V → (d ∈ V ↔ φ⁻¹ ^ j ∈ V) := fun V a b => by
    rw [← mul_assoc, mul_mem_cancel_right a] at b
    rw [← mul_mem_cancel_left (y := φ⁻¹ ^ j) b]; simp
  rw [red _ (hI hi) hw.1, red U (QPlace.apply_root_of_mem_I hi cop pr.pow_eq_one) hw.2]
  have h1 : ∀ j : ℕ, (φ⁻¹ ^ j) ζ = ζ ^ p ^ j := Nat.rec (by simp) fun j ih => by
    rw [pow_succ, AlgEquiv.mul_apply, hφ.inv_apply_root cop pr.pow_eq_one, map_pow, ih, hv, pow_succ, pow_mul]
  have h2 : ∀ (x : AlgebraicIntegers₃) (j : ℕ), Ideal.Quotient.mk v.ideal (φ⁻¹ ^ j • x) = Ideal.Quotient.mk v.ideal x ^ p ^ j := fun x => Nat.rec (by simp) fun j ih => by
    rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (hφ _), map_pow, ih, hv, pow_succ, pow_mul]
  have h3 : ∀ {F : Type} [Field F] {x : F}, x ≠ 0 → (x ^ p ^ j = x ↔ x ^ (p ^ j - 1) = 1) := fun h => by
    rw [← pow_sub_one_mul (NeZero.ne (p ^ j)), mul_eq_right₀ h]
  change _ ↔ (φ⁻¹ ^ j) ζ = ζ
  rw [h1, h3 (pr.ne_zero (NeZero.ne _)), pr.pow_eq_one_iff_dvd]
  constructor
  · intro h
    let _ := Ideal.Quotient.field (v.ideal.under (𝓞 k))
    rw [← hq, DworkFamily.St.qN, ← Nat.card_units, ← IsCyclic.exponent_eq_card]
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u => Units.ext ((h3 u.ne_zero).1 ?_)
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.1
    rw [← hx, ← map_pow, Ideal.Quotient.eq, Ideal.mem_comap, map_sub, ← Ideal.Quotient.eq, map_pow, map_pow, ← h2]
    exact congrArg _ (RingOfIntegers.ext (mem_Gal.1 h _ (x : k).2))
  · intro h
    obtain ⟨m, rfl⟩ : f ∣ j := by
      rw [Nat.dvd_iff_mod_eq_zero] at h ⊢
      rw [Nat.pow_sub_one_mod_pow_sub_one] at h
      exact by_contra fun h0 => Nat.sub_ne_zero_of_lt (Nat.one_lt_pow h0 hp.out.one_lt) h
    obtain ⟨Φ, hΦ, eΦ⟩ := FrobeniusInertiaGalois₂.exists_frob k v.ideal
    rw [pow_mul]
    refine pow_mem ((mul_mem_cancel_right (inv_mem hΦ)).1 (hI fun x => Ideal.Quotient.eq.1 ?_)) m
    rw [mul_smul, h2, ← hq, ← map_pow, DworkFamily.St.qN, ← Ideal.Quotient.eq.2 (eΦ _), smul_inv_smul]

theorem exists_preimage (j : Qb →+* PadicHodge.Qp p) {n : ℕ} (hn : 0 < n) {a : Qb} {x} (h : x ^ n = j a) : ∃ z, z ^ n = a ∧ j z = x := by
  obtain ⟨z, rfl⟩ := (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C a : Polynomial Qb)).mem_range_of_isRoot (i := j) (x := x)
    (Polynomial.X_pow_sub_C_ne_zero hn a) (by simp [h])
  exact ⟨z, j.injective (by rwa [map_pow]), rfl⟩

instance instNumberFieldSubtypeQbMemFldKk (d7 : I7 d6) : NumberField d7.kk :=
  have := d7.st2.1.2.1; have := d7.st3.1.2.1
  { to_finiteDimensional := inferInstanceAs (FiniteDimensional ℚ ↥(d2.k ⊔ (d7.s2 ⊔ d7.s3))) }

theorem residueCard_eq_pow_two_mul (c7 : d7.Claims) (hv : v.char = p) (h : LieOverSamePlace d2.E v.ideal d3.P) : DworkFamily.St.qN d7.kk v.ideal = p ^ (2 * d7.n0) :=
  (two_places h).elim (c7.2 _ (by simp) _ (isOver hv)) (c7.2 _ (by simp) _ (isOver hv))

theorem q_pos (d7 : I7 d6) : 0 < p ^ (2 * d7.n0) - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (by simp [d7.n0p.ne_zero]) hp.out.one_lt)

theorem loc_mem (c7 : d7.Claims) {Bz : Z.Base p} {g : GQ} (h : LieOverSamePlace d2.E (Bz.inducedPlace g).ideal d3.P) (s) :
    Bz.loc g s ∈ Gal d7.kk ↔ P.Over (2 * d7.n0) s 0 := by
  have hv := Bz.char_inducedPlace g
  rw [mem_gal_iff hv (fun x hx => mem_Gal.2 (c7.1 _ (isOver hv).1 (isOver hv).2 x hx 1)) (by simp [d7.n0p.ne_zero])
    (residueCard_eq_pow_two_mul c7 hv h) ((Bz.mem_D_inducedPlace g).2 ⟨s, rfl⟩), P.Over]
  simp only [ZMod.val_zero, pow_zero, pow_one, ← pow_sub_one_mul (M := PadicHodge.Qp p) (NeZero.ne (p ^ (2 * d7.n0))), mul_left_eq_self₀]
  refine ⟨?_, fun h z hz => (Bz.emb g).injective (by rw [Bz.emb_loc, h _ (.inl (by rw [← map_pow, hz, map_one]))])⟩
  rintro h x (hx | rfl)
  · obtain ⟨z, hz, rfl⟩ := exists_preimage (Bz.emb g) (q_pos d7) (hx.trans (map_one _).symm)
    rw [← Bz.emb_loc, h z hz]
  · simp

end ArtinSoluble.Main.BoundaryDataConstruction
