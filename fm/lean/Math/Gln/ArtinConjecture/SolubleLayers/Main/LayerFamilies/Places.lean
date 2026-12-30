import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}
open ArtinGalois.Fam (PlaceLiesAbove LiesOverWithResidueDegree)
variable {k k' : DworkFamily.St.Fld} [NumberField k] [NumberField k'] {v : QPlace}

variable (k) in
def pl (v : QPlace) : RamanujanSelberg.Pl k :=
  ⟨v.ideal.under (𝓞 k), inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩

theorem place_surjective₃ : Function.Surjective (pl k) := fun w => by
  obtain ⟨P, a, b⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := AlgebraicIntegers₃) w.asIdeal
  exact ⟨⟨P, a⟩, IsDedekindDomain.HeightOneSpectrum.ext b.1.symm⟩

theorem natCast_mem_place_iff {n : ℕ} : ↑n ∈ (pl k v).asIdeal ↔ ↑n ∈ v.ideal := by simp [pl]
theorem place_lies_over_place : PlaceLiesAbove (pl k' v) (pl k v) := ⟨v.ideal, inferInstance, rfl, rfl⟩

theorem place_lies_over_iff (h : k ≤ k') {u} : PlaceLiesAbove (pl k' v) u ↔ u = pl k v :=
  ⟨fun ⟨_, _, a, b⟩ => IsDedekindDomain.HeightOneSpectrum.ext (b.symm.trans
    (congrArg (Ideal.comap (RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom)) a)), fun e => e ▸ place_lies_over_place⟩

variable (k) in
theorem tendsto_place_cofinite : Tendsto (pl k) Z.almostAll cofinite := le_cofinite_iff_eventually_ne.2 fun w => by
  obtain ⟨u, rfl⟩ := place_surjective₃ w
  exact ((eventually_ne_atTop u.char).comap QPlace.char).mono fun v n (e : pl k v = _) =>
    n (QPlace.char_eq_of_mem u.char_prime (natCast_mem_place_iff.1 (e ▸ natCast_mem_place_iff.2 u.char_mem)))

theorem qN_eq_absNorm_pl : DworkFamily.St.qN k v.ideal = Ideal.absNorm (pl k v).asIdeal := rfl

theorem frob_pow {g : GQ} {q : ℕ} (h : ∀ x : AlgebraicIntegers₃, g • x - x ^ q ∈ v.ideal) (n : ℕ) (x : AlgebraicIntegers₃) : g ^ n • x - x ^ q ^ n ∈ v.ideal := by
  simp only [← Ideal.Quotient.eq, map_pow] at h ⊢
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, h, ih, ← pow_mul, pow_succ]

theorem frob_div {g h : GQ} {q : ℕ} (a : ∀ x : AlgebraicIntegers₃, g • x - x ^ q ∈ v.ideal) (b : ∀ x : AlgebraicIntegers₃, h • x - x ^ q ∈ v.ideal) : g * h⁻¹ ∈ v.I :=
  fun x => by simpa [mul_smul] using sub_mem (a (h⁻¹ • x)) (b (h⁻¹ • x))

theorem resDeg_spec {φ} (hφ : v.IsFrob φ) : Ideal.absNorm (pl k v).asIdeal = v.char ^ Z.resDeg k.fixingSubgroup v ∧
    ∀ j : ℕ, φ ^ j ∈ v.D ⊓ k.fixingSubgroup ⊔ v.I ↔ Z.resDeg k.fixingSubgroup v ∣ j := by
  have lt := HeightOneSpectrum.one_lt_absNorm (pl k v)
  have dv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem (pl k v).asIdeal).2 (natCast_mem_place_iff.2 v.char_mem))
  rw [Ideal.absNorm_span_natCast] at dv
  obtain ⟨f, -, hq⟩ := (Nat.dvd_prime_pow v.char_prime).1 dv
  have f0 : 0 < f := Nat.pos_of_ne_zero fun e => by simp [hq, e] at lt
  have pw := frob_pow (v := v) (q := v.char) (g := φ⁻¹) hφ
  let N := v.D ⊓ k.fixingSubgroup ⊔ v.I
  have key : ∀ j, φ ^ j ∈ N ↔ f ∣ j := fun j => by
    rw [← inv_mem_iff, ← inv_pow]
    refine ⟨fun h => ?_, ?_⟩
    · have : v.char ^ f - 1 ∣ v.char ^ j - 1 := by
        let _ := Ideal.Quotient.field (v.ideal.under (𝓞 k))
        rw [← hq, ← qN_eq_absNorm_pl, DworkFamily.St.qN, ← Nat.card_units, ← IsCyclic.exponent_eq_card]
        refine Monoid.exponent_dvd_of_forall_pow_eq_one fun u => mul_eq_right.1 ((pow_sub_one_mul (pow_ne_zero j v.char_prime.ne_zero) u).trans (Units.ext ?_))
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective u.1
        rw [Units.val_pow_eq_pow_val, ← hx, ← map_pow, Ideal.Quotient.eq, Ideal.mem_comap, map_sub, map_pow]
        have fix : ∀ g ∈ N, ∀ y : AlgebraicIntegers₃, y - algebraMap _ AlgebraicIntegers₃ x ∈ v.ideal → g • y - algebraMap _ AlgebraicIntegers₃ x ∈ v.ideal := fun g hg => by
          simp only [N, sup_eq_iSup] at hg
          induction hg using Subgroup.iSup_induction' with
          | hp i g hg =>
            intro y hy
            cases i
            · simpa only [sub_add_sub_cancel] using v.ideal.add_mem (hg y) hy
            · rw [← show g • algebraMap _ AlgebraicIntegers₃ x = algebraMap _ AlgebraicIntegers₃ x from Subtype.ext (hg.2 x.1), ← smul_sub, ← QPlace.mem_D.1 hg.1, QPlace.smul_ideal]
              exact Ideal.smul_mem_pointwise_smul _ _ _ hy
          | h1 => exact fun y h => by rwa [one_smul]
          | hmul _ _ _ _ a b => exact fun y hy => by rw [mul_smul]; exact a _ (b y hy)
        simpa only [sub_sub_sub_cancel_left] using v.ideal.sub_mem (fix _ h (algebraMap _ AlgebraicIntegers₃ x) (by rw [sub_self]; exact v.ideal.zero_mem)) (pw j (algebraMap _ AlgebraicIntegers₃ x))
      rw [Nat.dvd_iff_mod_eq_zero] at this ⊢
      rw [Nat.pow_sub_one_mod_pow_sub_one] at this
      exact by_contra fun h0 => Nat.sub_ne_zero_of_lt (Nat.one_lt_pow h0 v.char_prime.one_lt) this
    · rintro ⟨m, rfl⟩
      obtain ⟨Φ, hΦ, eΦ⟩ := FrobeniusInertiaGalois₂.exists_frob k v.ideal
      have i : φ⁻¹ ^ f * Φ⁻¹ ∈ v.I := frob_div (pw f) (by rw [← hq, ← qN_eq_absNorm_pl]; exact eΦ)
      rw [pow_mul]
      exact pow_mem ((N.mul_mem_cancel_right (Subgroup.mem_sup_left
        ⟨(v.D.mul_mem_cancel_left (pow_mem (inv_mem hφ.mem_D) f)).1 (v.I_le_D i), k.fixingSubgroup.inv_mem hΦ⟩)).1 (Subgroup.mem_sup_right i)) m
  suffices e : f = Z.resDeg k.fixingSubgroup v by rw [← e]; exact ⟨hq, key⟩
  refine (Nat.card_fin f).symm.trans (Nat.card_eq_of_bijective (fun i : Fin f => (QuotientGroup.mk ⟨φ ^ i.1, pow_mem hφ.mem_D _⟩ : v.D ⧸ N.subgroupOf v.D))
    ⟨.of_lt_imp_ne fun i j l e => ?_, QuotientGroup.mk_surjective.forall.2 fun d => ?_⟩)
  · have : (φ ^ i.1)⁻¹ * φ ^ j.1 ∈ N := (QuotientGroup.eq (s := N.subgroupOf v.D)).1 e
    rw [← pow_mul_pow_sub φ (show i.1 ≤ j.1 from l.le), inv_mul_cancel_left, key] at this
    have := Nat.le_of_dvd (by omega) this; omega
  · obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (FrobeniusInertiaGalois₂.isOpen_Gal k) (Gal k).one_mem
    obtain ⟨j, i, hi, e⟩ := hφ.generates (U := W.toSubgroup) W.isOpen d.2
    have hw : (φ ^ j * i)⁻¹ * d ∈ N := Subgroup.mem_sup_left
      ⟨v.D.mul_mem (inv_mem (mul_mem (pow_mem hφ.mem_D _) (v.I_le_D hi))) d.2, hW ((QuotientGroup.eq (a := φ ^ j * i)).1 e.symm)⟩
    refine ⟨⟨j % f, j.mod_lt f0⟩, QuotientGroup.eq.2 (?_ : (φ ^ (j % f))⁻¹ * d ∈ N)⟩
    rw [← Nat.mod_add_div j f, pow_add] at hw
    simpa [mul_assoc] using N.mul_mem ((key _).2 ⟨j / f, rfl⟩) (N.mul_mem (Subgroup.mem_sup_right hi) hw)

theorem absNorm_place : Ideal.absNorm (pl k v).asIdeal = v.char ^ Z.resDeg k.fixingSubgroup v := (resDeg_spec v.exists_isFrob.choose_spec).1

theorem ovDeg (h : k ≤ k') (v) : LiesOverWithResidueDegree (pl k' v) (pl k v) (Z.resDeg k'.fixingSubgroup v / Z.resDeg k.fixingSubgroup v) :=
  ⟨place_lies_over_place, by rw [absNorm_place, absNorm_place, ← pow_mul, Nat.mul_div_cancel' (Z.resDeg_dvd (IntermediateField.fixingSubgroup_antitone h) v)]⟩

theorem deg_ne {w : RamanujanSelberg.Pl k} {w' : RamanujanSelberg.Pl k'} {f} (h : LiesOverWithResidueDegree w' w f) : f ≠ 0 := fun e => by
  simpa [h.2, e] using HeightOneSpectrum.one_lt_absNorm w'

theorem fieldSeq (h : ∀ g, g ∈ K ↔ toAbsoluteGalois B.p g ∈ Gal k) : Z.IsFieldSeq K.toSubgroup fun _ => k.fixingSubgroup :=
  fun s => (h _).trans (Z.toGQ_ofSeq_mem_iff_eventually ⟨_, FrobeniusInertiaGalois₂.isOpen_Gal k⟩ s)

variable {D D' : Datum B}

theorem in_place_iff_place_mem {S} : D.LiesAbovePlaceSet₂ S (pl D.K v) ↔ pl D.F v ∈ S := by simp [Datum.LiesAbovePlaceSet₂, place_lies_over_iff D.hFK]

theorem K_le (l : DatumLiesOver D D') : D.K ≤ D'.K := by
  have := l.reach
  generalize D'.K = k at this
  induction this with
  | refl => rfl
  | tail _ h ih => exact h.elim fun _ h => ih.trans h.1

theorem s0p (G : Ground Δ c) : pl G.D.F v ∈ G.D.S0 ↔ ↑B.p ∈ v.ideal := (G.seed.2.1 _).trans natCast_mem_place_iff

theorem off_iff (l : DatumLiesOver G.D G'.D) (v : ℕ → QPlace) : (Off G'.D fun n => pl _ (v n)) ↔ Off G.D fun n => pl _ (v n) := by
  refine eventually_congr (l.hR.mono fun n h => not_congr ?_)
  simp only [in_place_iff_place_mem, Set.mem_union, Finset.mem_coe, s0p, Datum.AuxiliaryPlaceSet₂]
  split_ifs
  · rfl
  exact or_congr_right ⟨fun ⟨i, e⟩ => ⟨l.ρ i, (place_lies_over_iff l.hF).1 (e ▸ (h.1 i).1)⟩,
    fun ⟨i, e⟩ => (h.2.1 i _ ((place_lies_over_iff l.hF).2 e)).imp fun _ a => a.2.symm⟩

end ArtinSoluble.Main.LayerFamilies
