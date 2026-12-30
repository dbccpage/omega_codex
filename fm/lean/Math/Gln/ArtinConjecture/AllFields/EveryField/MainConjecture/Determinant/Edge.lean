import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystemDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Logarithm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFields.EF.MC.Det
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open Gal
open Blk (weil deg weilToGalois gal Weil)
open scoped PowerSeries Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {ι R R' Γ G H : Type} [Fintype ι] [DecidableEq ι]
  [CommRing R] [IsCNL R] [PComplete p R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Group Γ]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {X S₀ S T : F.Lev}

scoped instance instIsCNLPowerSeries_artinConjecture : IsCNL R⟦X⟧ := ({} : IsCNL (MvPowerSeries Unit R))

theorem norm_unit (u : ℤ_[p]ˣ) : ‖algebraMap ℚ_[p] (PadicAlgCl p) u.1‖ = 1 := (norm_algebraMap' ..).trans (PadicInt.norm_units u)

theorem coe_unitLog_eq_padicLog (u : ℤ_[p]ˣ) : ((unitLog₂ u).toAdd : ℚ_[p]) = P.padicLogarithm (u.1 : ℚ_[p]) := by
  have hp : p.Prime := Fact.out
  have e (u : ℤ_[p]ˣ) := P.padicLog_algebraMap (a := (u.1 : ℚ_[p])) (PadicInt.norm_units u)
  have le (u : ℤ_[p]ˣ) : ‖P.padicLogarithm (u.1 : ℚ_[p])‖ ≤ 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), ← e]
    refine le_of_tendsto (P.tendsto_padicLogarithm (norm_unit u)).norm ((eventually_ge_atTop p).mono fun n h => ?_)
    obtain ⟨c, hc⟩ : (n.factorial : ℤ_[p]) ∣ u.1 ^ n.factorial - 1 := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hp.one_lt) ((p.sub_le 1).trans h)
      obtain ⟨k, m, nd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (right_ne_zero_of_mul (hm ▸ n.factorial_ne_zero)) p hp.ne_one
      have un {m : ℕ} (h : ¬ p ∣ m) : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.2 h))
      rw [hm, Nat.cast_mul, Nat.cast_mul, (un (Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_one_lt hp.ne_zero))).mul_left_dvd,
        (un nd).mul_right_dvd, Nat.cast_pow]
      refine (pow_dvd_pow _ k.le_succ).trans ?_
      have : PadicInt.toZModPow (k + 1) u.1 ^ (p ^ (k + 1)).totient = 1 := congrArg Units.val (ZMod.pow_totient (u.map (PadicInt.toZModPow (k + 1)).toMonoidHom))
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_pow, ← mul_assoc, mul_comm (p - 1),
        ← Nat.totient_prime_pow_succ hp, pow_mul, this, one_pow, map_one]
    have := congrArg (fun x : ℤ_[p] => algebraMap ℚ_[p] (PadicAlgCl p) x) hc
    simp only [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_natCast, map_sub, map_pow, map_one, map_mul, map_natCast] at this
    rw [this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero), norm_algebraMap']; exact c.2
  refine Classical.epsilon_spec (p := fun l : ℤ_[p]ˣ →* Multiplicative ℤ_[p] => ∀ u, ((l u).toAdd : ℚ_[p]) = P.padicLogarithm (u.1 : ℚ_[p]))
    ⟨.mk' (fun u => .ofAdd ⟨_, le u⟩) fun a b => Subtype.ext (?_ : P.padicLogarithm (a.1 * b.1 : ℚ_[p]) = P.padicLogarithm (a.1 : ℚ_[p]) + P.padicLogarithm (b.1 : ℚ_[p])), fun _ => rfl⟩ u
  refine (algebraMap _ (PadicAlgCl p)).injective ?_
  rw [map_add, ← e, ← e, ← P.padicLogarithm_mul₂ (norm_unit a) (norm_unit b), ← map_mul]; exact (e (a * b)).symm

theorem eps_eq_one_of_ulog_eq_one {g} (h : unitLog₂ (F.ε g) = 1) : F.ε g = 1 := by
  obtain ⟨n, pos, e⟩ := ((P.padicLogarithm_eq_zero_iff (norm_unit (F.ε g))).1 (by rw [P.padicLog_algebraMap (PadicInt.norm_units _), ← coe_unitLog_eq_padicLog, h]; simp)).exists_pow_eq_one
  obtain ⟨c, m, -, -, k, -⟩ := F.exists_cyc
  have : c (g ^ n) = n • c g := (MonoidHom.mk' (fun g => Multiplicative.ofAdd (c g)) (m (wildLev F)).1).map_pow g n
  rw [(k _).2 ((map_pow ..).trans (Units.ext (PadicInt.ext ((algebraMap _ (PadicAlgCl p)).injective (by simpa using e)))))] at this
  exact (k g).1 (by simpa [pos.ne'] using this)

theorem coeff_onePow (a : Multiplicative ℤ_[p]) (n) : (onePow R a).1.coeff n = padicIntHom p R (Ring.choose a.toAdd n) := by simp [onePow]
@[simp] theorem const_onePow (a : Multiplicative ℤ_[p]) : (onePow R a).1.constantCoeff = 1 := by simpa using coeff_onePow (R := R) a 0
theorem map_onePow (f : R →+* R') (a : Multiplicative ℤ_[p]) : (onePow R a).1.map f = onePow R' a := by
  ext n; rw [PowerSeries.coeff_map, coeff_onePow, coeff_onePow, ← RingHom.comp_apply, padicIntHom_unique (f.comp _)]
theorem onePow_sub (a : Multiplicative ℤ_[p]) : (onePow R a).1 - 1 ∈ maximalIdeal _ := fun u => by simpa using u.map PowerSeries.constantCoeff

theorem eq_one_of_onePow {a : Multiplicative ℤ_[p]} (h : (onePow R a).1.map (residue R) = 1) : a = 1 := by
  by_contra ne
  obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := a.toAdd) ne PadicInt.irreducible_p
  have : CharP (ResidueField R)⟦X⟧ p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
    simpa only [map_natCast, map_zero] using congrArg PowerSeries.C ((residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p R))
  rw [show a = .ofAdd u.1 ^ p ^ n from Multiplicative.ext (by simp [e, mul_comm]), map_pow, Units.val_pow_eq_pow_val, map_pow] at h
  have := congrArg (PowerSeries.coeff 1) (iterateFrobenius_inj _ p n (h.trans (map_one _).symm))
  rw [PowerSeries.coeff_map, coeff_onePow, Ring.choose_one_right] at this
  exact ((u.isUnit.map (padicIntHom p R)).map (residue R)).ne_zero (this.trans (by simp))

section
include p
variable (p) in
theorem small {α : Type} {χ : α → Rˣ} (h : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) : Pt.Small p χ := ⟨_, inferInstance, PComplete.mem_maximalIdeal p R, h⟩

theorem hom_ext {φ ψ : Iwasawa R G →+* R'} (one : ∀ g, φ (of R g) - 1 ∈ maximalIdeal R') (a : ∀ r, φ (algebraMap R _ r) = ψ (algebraMap R _ r))
    (b : ∀ g, φ (of R g) = ψ (of R g)) : φ = ψ :=
  ((Pt.ofChr_eq _ (small p (χ := Pt.chr φ) one) (fun r => (a r).symm) fun g => (b g).symm).trans (Pt.ofChr_chr φ (small p one))).symm

theorem isLocal {φ : Iwasawa R G →+* R'} (one : ∀ g, φ (of R g) - 1 ∈ maximalIdeal R') (a : ∀ r, IsUnit (φ (algebraMap R _ r)) → IsUnit r) : IsLocalHom φ := by
  have : (residue R').comp φ = Pt.ofChr (((residue R').comp φ).comp (algebraMap R _)) 1 := Pt.ofChr_eq (p := p) _
    ⟨⊥, inferInstance, map_natCast (residue R') p ▸ (residue_eq_zero_iff _).2 (PComplete.mem_maximalIdeal p R'), by simp⟩ (fun _ => rfl) fun g => Ideal.Quotient.eq.2 (one g)
  refine ⟨fun μ u => (Iwasawa.isUnit_iff μ).2 (a _ (.of_map (residue R') _ ?_))⟩
  have u := u.map (residue R')
  rwa [← RingHom.comp_apply, this, Pt.ofChr_one] at u

theorem exists_hom (f : R →+* R') (l : ∀ r, IsUnit (f r) → IsUnit r) (χ : G →* R'ˣ) (h : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R') :
    ∃ φ : Iwasawa R G →+* R', IsLocalHom φ ∧ (∀ r, φ (algebraMap R _ r) = f r) ∧ ∀ g, φ (of R g) = χ g :=
  have e := Pt.ofChr_of f (small p h)
  ⟨Pt.ofChr f χ, isLocal (by simpa only [e] using h) (by simpa using l), by simp, e⟩

theorem isCont_char (χ : G →* Rˣ) (h : ∀ g, (χ g).1 - 1 ∈ maximalIdeal R) : IsCont R fun g => (χ g).1 := by
  obtain ⟨φ, _, -, e⟩ := exists_hom (.id R) (fun _ => id) χ h
  have : IsCont (Iwasawa R G) fun g => (univChar R G g).1 := isCont_char_iff.2 fun k => by
    obtain ⟨U, hU⟩ := adicCont_univChar G (maximalIdeal R) (PComplete.mem_maximalIdeal p _) k
    rw [Iwasawa.maximalIdeal_eq]; exact mem_of_superset U.mem_nhds_one hU
  exact (this.localHom φ).congr e

theorem of_sub (g : G) : of R g - 1 ∈ maximalIdeal _ := fun u => by simpa using u.map (aug R G)

variable (R G) in
def red : 𝕀 R G →+* (ResidueField R)⟦X⟧ := (PowerSeries.map (residue R)).comp (aug R⟦X⟧ G).toRingHom

theorem isUnit_inc {a} : IsUnit (inc R G a) ↔ red R G a ≠ 0 := by rw [Iwasawa.isUnit_iff, inc, aug_mapCoeff, 𝕆.isUnit_of]; rfl
end

variable (R) in
def taut (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) : Γ →* 𝕀 R G :=
  ⟨⟨fun g => of _ (π g) * algebraMap R⟦X⟧ _ (onePow R (unitLog₂ (ε g))), by simp⟩, fun a b => by simp only [map_mul, Units.val_mul]; ring⟩

theorem universalTwist_apply (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ ι R) (g i k) : universalTwist ε π x g i k = taut R ε π g * algebraMap R⟦X⟧ _ (.C (x g i k)) :=
  (mul_assoc ..).trans (congrArg (of _ (π g) * ·) (map_mul (algebraMap R⟦X⟧ (𝕀 R G)) ..).symm) |>.symm

theorem red_taut (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (g) : red R G (taut R ε π g) = (onePow R (unitLog₂ (ε g))).1.map (residue R) := by simp [red, taut]

theorem ε_loc (v : B.PrimesAboveP F.K) (g) : F.ε (B.loc F.K v.emb g) = fixingCyclotomicCharacter g := B.eps_dec

theorem cpt_utw_eq_utw_cpt (π : F.G →* G) (x : MatRep F.G ι R) (v : B.PrimesAboveP F.K) : cpt (universalTwist F.ε π x) v = universalTwist fixingCyclotomicCharacter (π.comp (B.loc F.K v.emb).toMonoidHom) (cpt x v) := by
  rw [← show F.ε.comp (B.loc F.K v.emb).toMonoidHom = fixingCyclotomicCharacter from MonoidHom.ext (ε_loc v)]; rfl

theorem isCont_taut_and_cont_utw [TopologicalSpace Γ] {ε : Γ →* ℤ_[p]ˣ} {π : Γ →* G} {x : MatRep Γ ι R} {l : Γ → F.G} (c : Continuous l) (e : ∀ g, F.ε (l g) = ε g)
    (hπ : Continuous π) (h : x.Cont R) : IsCont (𝕀 R G) (taut R ε π) ∧ (universalTwist ε π x).Cont (𝕀 R G) := by
  have a := (isCont_char ((onePow R).comp (unitLog₂.comp ((wildLev F).desc F.ε))) fun _ => onePow_sub _).comp ((wildLev F).toCl.continuous.comp c)
  have a : IsCont (𝕀 R G) (taut R ε π) := ((isCont_char (univChar R⟦X⟧ G) of_sub).comp hπ).mul <|
    (a.congr fun g => congrArg (fun u => (onePow R (unitLog₂ u)).1) ((Fld.Lev.desc_toCl _ (wildLev F).has_ε _).trans (e g))).localHom (algebraMap R⟦X⟧ (𝕀 R G))
  have : IsLocalHom (PowerSeries.C (R := R)) := ⟨fun a u => by simpa using u.map PowerSeries.constantCoeff⟩
  exact ⟨a, fun i k => (a.mul (((h i k).localHom PowerSeries.C).localHom (algebraMap R⟦X⟧ (𝕀 R G)))).congr fun g => (universalTwist_apply ..).symm⟩

theorem isRep_universalTwist {x : MatRep F.G ι R} (h : x.IsRep R S.set) (π : S.LevelClassGroup →ₜ* G) : (universalTwist F.ε (π.comp S.toCl).toMonoidHom x).IsRep (𝕀 R G) S.set := by
  refine ⟨PComplete.mem_maximalIdeal p (𝕀 R G), (isCont_taut_and_cont_utw continuous_id (fun _ => rfl) (π.comp S.toCl).continuous h.cont).2, fun g m => ?_⟩
  have o : S.toCl g = 1 := let ⟨_, hw, hg⟩ := m; (cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg)
  simp [universalTwist, h.unr g m, o, S.has_ε g ((QuotientGroup.eq_one_iff _).1 o)]

theorem exists_weil (v : B.PrimesAboveP F.K) : ∃ w : weil v.K, deg w.1 = 0 ∧ unitLog₂ (fixingCyclotomicCharacter (weilToGalois w)) ≠ 1 := by
  obtain ⟨c, -, su, -, k, -⟩ := F.exists_cyc
  obtain ⟨g, hg⟩ := su 1
  obtain ⟨τ, m, e⟩ := exists_mem_I_eps_eq (B.place_mem v.emb) (F.ε g)
  obtain ⟨n, pos, -, mem⟩ := F.G.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero τ
  obtain ⟨s, hs⟩ := B.mem_D.1 (Place.I_le_D _ (pow_mem m n))
  have d : HasDeg s 0 := B.dec_mem_I.1 (hs ▸ pow_mem m n)
  obtain ⟨w, rfl, z⟩ : ∃ w : Weil p, gal w = s ∧ deg w = 0 := (Blk.exists_weil_iff s 0).2 d
  refine ⟨⟨w, (B.fixingSubgroup_fld F.K v.emb).ge (show B.dec v.emb (gal w) ∈ F.G from hs ▸ mem)⟩, z, fun h => one_ne_zero (hg ▸ (k g).2 (eps_eq_one_of_ulog_eq_one ?_))⟩
  rw [← pow_eq_one_iff_left pos.ne', ← e, ← map_pow, ← map_pow, ← hs, B.eps_dec]; exact h

theorem residue_one {x : MatRep F.G ι R} (h : Small S x) (g i k) : residue R (x g i k) = if i = k then 1 else 0 :=
  (Ideal.Quotient.eq.2 (h.one g i k)).trans (apply_ite ..)

theorem atEdge_of {Λ A : Type} [CommRing Λ] [IsLocalRing Λ] [CommRing A] {f : Λ →+* A} (hp : (p : A) ∈ nonunits A) {q : Λ →+* (ResidueField R)⟦X⟧}
    (su : Function.Surjective q) (un : ∀ a, IsUnit (f a) ↔ q a ≠ 0) (v : B.PrimesAboveP F.K) {r : MatRep v.K.fixingSubgroup ι Λ} (c : r.Cont Λ)
    {χ : v.K.fixingSubgroup →* Λ} (a : IsCont Λ χ) (eχ : ∀ g, q (χ g) = (onePow R (unitLog₂ (fixingCyclotomicCharacter g))).1.map (residue R))
    (er : ∀ g i k, q (r g i k) = if i = k then q (χ g) else 0) : AtEdge f r := by
  have nu {a} : f a ∈ nonunits _ ↔ q a = 0 := (un a).not_left
  have z (g) : q.mapMatrix (r g - χ g • 1) = 0 := Matrix.ext fun i k => by simp [er, Matrix.one_apply, apply_ite q]
  have := IsLocalHom.of_surjective _ su
  refine ⟨c, hp, ⟨_, a, fun g u => ?_, fun g i k => nu.2 ?_, fun w _ (e : fixingCyclotomicCharacter (weilToGalois w) = 1) => nu.2 (by simp [eχ, e]), ?_⟩,
    .of_forall fun g => ⟨χ g, fun i k => nu.2 (congrFun₂ (z g) i k)⟩, fun a u T m => ?_⟩
  · exact onePow_sub (R := R) (unitLog₂ (fixingCyclotomicCharacter g)) (.of_map (PowerSeries.map (residue R)) _ (by simpa only [map_sub, map_one, eχ] using u.map q))
  · have := q.mapMatrix.map_pow (r g - χ g • 1) (Fintype.card ι)
    rw [z, zero_pow (Fintype.card_pos_iff.2 ⟨i⟩).ne'] at this; exact congrFun₂ this i k
  · exact (exists_weil v).imp fun w h => ⟨h.1, (un _).2 fun e => h.2 (eq_one_of_onePow (R := R) (by rwa [map_sub, map_one, eχ, sub_eq_zero] at e))⟩
  obtain ⟨n, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible ((un _).1 u) PowerSeries.X_irreducible
  obtain ⟨b, e⟩ := e.dvd.trans (pow_dvd_pow_of_dvd (Ideal.mem_span_singleton.1 (PowerSeries.maximalIdeal_eq_span_X.le (map_nonunit q T m))) n)
  obtain ⟨b, rfl⟩ := su b
  exact ⟨n, b, nu.2 (by rw [map_sub, map_pow, map_mul, e, sub_self])⟩

theorem atEdge {x : MatRep F.G ι R} (h : Small S x) (v : B.PrimesAboveP F.K) {π : v.K.fixingSubgroup →* G} (hπ : Continuous π) : AtEdge (inc R G) (universalTwist fixingCyclotomicCharacter π (cpt x v)) := by
  obtain ⟨a, c⟩ := isCont_taut_and_cont_utw (x := cpt x v) (B.loc F.K v.emb).continuous (ε_loc v) hπ (h.isRep.cont.pull (B.loc F.K v.emb).continuous)
  have su : Function.Surjective (red R G) := (PowerSeries.map_surjective _ residue_surjective).forall.2 fun s => ⟨algebraMap _ _ s, by simp [red]⟩
  refine atEdge_of (PComplete.mem_maximalIdeal p (𝔸 R G)) su (fun _ => isUnit_inc) v c a (red_taut _ _) fun g i k => ?_
  rw [universalTwist_apply, RingHom.map_mul]; simp [red, cpt, residue_one h]

end ArtinAllFields.EF.MC.Det
