import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Characters.OneUnits
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
noncomputable section
namespace ArtinSoluble.G
open R Char
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {σ : Type} {χ χ' η : C.UnitValuedFunctions}

namespace Char
variable {S S' : Set (Place p)} {g : 𝔾 p}

theorem zpFinite (h : IsPrimeSet L S) : IsFiniteZpModule p (Cl L.toSubgroup S) :=
  ⟨Fact.out, inferInstance, inferInstance, inferInstance, fun U g => (Cl.exists_pow_mem U).imp fun _ e => e g,
    (Cl.fg h).imp fun _ e => dense_iff_closure_eq.2 (congrArg SetLike.coe e)⟩

variable (L S χ) in
def Lev : Prop := ∃ ψ : Cl L.toSubgroup S →* C.Oˣ, HasSmallOneUnitValues ψ ∧ ∀ g ∈ L, ψ (cl L.toSubgroup S g) = χ g

theorem Lev.mono (h : Lev L χ S) (le : L'.toSubgroup ≤ L.toSubgroup) (hS : S ⊆ S') : Lev L' χ S' := by
  obtain ⟨ψ, a, b⟩ := h
  exact ⟨ψ.comp (Cl.map le hS).toMonoidHom, a.comp _, fun g hg => (congrArg ψ (Cl.map_cl le hS hg)).trans (b g (le hg))⟩

theorem Lev.of_unr (h : Lev L χ S) (hS : IsPrimeSet L S) (hS' : IsPrimeSet L S') (u : ∀ v ∉ S', C.Unr L χ v) : Lev L χ S' := by
  obtain ⟨ψ, a, b⟩ := h.mono le_rfl (Set.subset_union_left (t := S'))
  have := zpFinite (hS.union hS')
  have l : S' ⊆ S ∪ S' := Set.subset_union_right
  have hk : (Cl.map (le_refl L.toSubgroup) l).toMonoidHom.ker ≤ ψ.ker := by
    rw [Cl.ker_map]
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) a.isClosed_ker
    rintro _ ⟨w, hw, x, hx, rfl⟩
    exact (b x hx.2).trans (u w hw.2 x hx.1 hx.2)
  refine ⟨MonoidHom.liftOfSurjective _ (Cl.map_surjective _ l) ⟨ψ, hk⟩, a.comp _, fun g hg => ?_⟩
  rw [← Cl.map_cl le_rfl l hg]
  exact (MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _).trans (b g hg)

theorem Lev.exists_point {b : Bool} (h : Lev L (cond b (χ * C.om) χ) S) (hS : IsLevel L S) (hR : D.R ⊆ S) (hb : b = true → L = D.K) :
    ∃ f, C.IsPoint L b S χ f := by
  obtain ⟨ψ, a, e⟩ := h
  have := zpFinite hS.1
  obtain ⟨f, h1, h2⟩ := a.exists_algHom
  exact ⟨f, hS, hR, hb, h1, fun g hg => by rw [h2, e g hg]⟩

theorem Lev.of_point {b f} (h : C.IsPoint L b S χ f) : Lev L (cond b (χ * C.om) χ) S :=
  have := zpFinite h.level.1
  ⟨_, .of_algHom h.small, fun g hg => Units.ext (h.eq g hg)⟩

theorem isChar_iff : C.IsChar L χ ↔ ∃ S, IsPrimeSet L S ∧ Lev L χ S :=
  ⟨fun ⟨S, _, h⟩ => ⟨S, h.level.1, .of_point h⟩, fun ⟨_, hS, h⟩ => ⟨_, Lev.exists_point (b := false)
    (hS := ((isLevel_pPlaces _).union (isPrimeSet_primesOf _ D.R_primeSet.finite)).union hS)
    (h.mono le_rfl Set.subset_union_right) (fun w hw => .inl (.inr ⟨w, hw, 1, one_mem _, one_smul _ _⟩)) (by simp)⟩⟩

theorem isChar_congr (h : C.IsChar L χ) (e : ∀ g ∈ L, χ g = χ' g) : C.IsChar L χ' :=
  h.imp fun _ h => h.imp fun _ h => { h with eq := fun g hg => (h.eq g hg).trans (congrArg _ (e g hg)) }

theorem omega_mul_self (g : 𝔾 p) : C.om g * C.om g = 1 := by rw [Ctx.om, ← map_mul, Int.units_mul_self, map_one]
theorem om_eq_one_of_mem (h : g ∈ D.Kω) : C.om g = 1 := by simp [Ctx.om, (D.mem_Kω.1 h).2]
theorem omega_eq_neg_one (h : D.ω g = -1) : (C.om g : C.O) = -1 := by simp [Ctx.om, h]

def hom (mul : ∀ g ∈ L, ∀ x ∈ L, η (g * x) = η g * η x) : L.toSubgroup →* C.Oˣ := .mk' (η ·) fun a b => mul a a.2 b b.2

end Char

namespace Ctx

theorem isChar_one (hL : L ≤ D.K) : C.IsChar L 1 := isChar_iff.2 ⟨∅, isPrimeSet_empty _, 1, .one, fun _ _ => rfl⟩

theorem IsChar.map_mul (h : C.IsChar L χ) : ∀ g ∈ L, ∀ x ∈ L, χ (g * x) = χ g * χ x := fun g hg x hx => by
  obtain ⟨S, -, ψ, -, e⟩ := isChar_iff.1 h
  rw [← e _ (mul_mem hg hx), cl_mul hg hx, ψ.map_mul, e g hg, e x hx]

theorem IsChar.oneUnit (h : C.IsChar L χ) : ∀ g ∈ L, C.OneUnit (χ g) := fun g hg => by
  obtain ⟨S, -, ψ, a, e⟩ := isChar_iff.1 h
  exact e g hg ▸ a.oneUnit _

theorem IsChar.mul (h : C.IsChar L χ) (h' : C.IsChar L χ') : C.IsChar L (χ * χ') := by
  obtain ⟨S, hS, h⟩ := isChar_iff.1 h
  obtain ⟨S', hS', h'⟩ := isChar_iff.1 h'
  obtain ⟨ψ, a, e⟩ := h.mono le_rfl (Set.subset_union_left (t := S'))
  obtain ⟨ψ', a', e'⟩ := h'.mono le_rfl (Set.subset_union_right (s := S))
  exact isChar_iff.2 ⟨_, hS.union hS', ψ * ψ', a.mul a', fun g hg => congrArg₂ (· * ·) (e g hg) (e' g hg)⟩

theorem IsChar.zpow (h : C.IsChar L χ) (n : ℤ) : C.IsChar L (χ ^ n) := by
  obtain ⟨S, hS, ψ, a, e⟩ := isChar_iff.1 h
  exact isChar_iff.2 ⟨S, hS, ψ ^ n, a.zpow n, fun g hg => congrArg (· ^ n) (e g hg)⟩

theorem IsChar.mono (h : C.IsChar L χ) (le : L' ≤ L) : C.IsChar L' χ :=
  isChar_iff.2 ((isChar_iff.1 h).imp fun _ h => ⟨h.1.mono le, h.2.mono le le_rfl⟩)

theorem IsChar.bdd (h : C.IsChar L χ) : Bdd {v | ¬ C.Unr L χ v} := by
  obtain ⟨S, hS, ψ, -, e⟩ := isChar_iff.1 h
  exact hS.finite.subset (Set.image_mono fun v hv => by_contra fun n => hv fun g hg hL => by
    rw [← e g hL, cl_eq_one_of_mem_I n hg, map_one])

theorem isChar_of_finite (hL : L ≤ D.K) (mul : ∀ g ∈ L, ∀ x ∈ L, η (g * x) = η g * η x) (triv : ∀ g ∈ L', η g = 1) {k : ℕ}
    (hk : ∀ g ∈ L, η g ^ p ^ k = 1) : C.IsChar L η := by
  obtain ⟨S, hS, hu⟩ := LimitField.exists_level L'
  have : clKer L.toSubgroup S ≤ (hom mul).ker := sInf_le ⟨Subgroup.isOpen_mono (H₁ := L'.toSubgroup.subgroupOf L)
    (fun g hg => triv g hg) (L'.isOpen.preimage continuous_subtype_val), Abelianization.commutator_subset_ker _,
    ⟨k, fun g => (map_pow _ _ _).trans (hk g g.2)⟩, fun w hw g hg => triv g (hu w hw hg)⟩
  exact isChar_iff.2 ⟨S, hS.1.mono le_top, QuotientGroup.lift _ _ this,
    .of_pow (k := k) ((toCl_surjective _ S).forall.2 fun g => hk g g.2), fun g hg => by rw [cl_of_mem hg]; rfl⟩

theorem isFin_one (hL : L ≤ D.K) : C.IsFin L 1 := ⟨.inl (isChar_one hL), 0, by simp⟩

theorem isFin_omega : C.IsFin D.K C.om :=
  ⟨.inr ⟨rfl, isChar_congr (isChar_one le_rfl) fun g _ => (omega_mul_self g).symm⟩, 0, fun g _ => by simpa [sq] using omega_mul_self g⟩

theorem _root_.ArtinSoluble.G.Char.le_K (h : Reached D L) : L ≤ D.K := by
  induction h with
  | K => rfl
  | Kω => exact D.Kω_le_K
  | step _ g _ _ ih => exact fun _ h => ih (g.le h)

theorem Dual.isFin [Fintype σ] {η : σ → C.UnitValuedFunctions} (h : C.Dual L L' η) (s) : C.IsFin L (η s) := by
  rcases h.degree with ⟨rfl, rfl⟩ | ⟨k, hk⟩
  · have key : ∀ g ∈ D.K, ∀ x ∈ D.K, D.ω g = D.ω x → η s g * η s x = 1 := fun g hg x hx e =>
      (h.mul s g hg x hx).symm.trans (h.triv s _ (D.mem_Kω.2 ⟨mul_mem hg hx, by simp [e]⟩))
    refine ⟨?_, 0, fun g hg => by simpa [sq] using key g hg g hg rfl⟩
    have cases : ∀ g ∈ D.K, (η s g = 1 ∧ C.om g = 1) ∨ (η s g * η s D.σ = 1 ∧ (C.om g : C.O) = -1) := fun g hg =>
      (Int.units_eq_one_or (D.ω g)).imp (fun e => ⟨h.triv s g (D.mem_Kω.2 ⟨hg, e⟩), om_eq_one_of_mem (D.mem_Kω.2 ⟨hg, e⟩)⟩)
        fun e => ⟨key g hg _ D.σ_mem_K (by simpa), omega_eq_neg_one e⟩
    rcases mul_self_eq_one_iff.1 (congrArg Units.val (key _ D.σ_mem_K _ D.σ_mem_K rfl)) with e | e
    · exact .inl (isChar_congr (isChar_one le_rfl) fun g hg => (cases g hg).elim (·.1.symm) fun a => by
        simpa [Units.val_eq_one.1 e] using a.1.symm)
    · exact .inr ⟨rfl, isChar_congr (isChar_one le_rfl) fun g hg => (cases g hg).elim (fun a => by simp [a]) fun a => by
        simpa [Units.ext (e.trans a.2.symm)] using a.1.symm⟩
  · have : ∀ g ∈ L, η s g ^ p ^ k = 1 := fun g hg => by
      obtain ⟨m, hm⟩ := Subgroup.index_dvd_of_le (H := L'.toSubgroup.subgroupOf L) (K := (hom (h.mul s)).ker) fun x hx => h.triv s x hx
      have : η s g ^ _ = 1 := (map_pow _ _ _).symm.trans ((hom (h.mul s)).ker.pow_index_mem ⟨g, hg⟩)
      rw [← hk, Subgroup.relIndex, hm, pow_mul, this, one_pow]
    exact ⟨.inl (isChar_of_finite (le_K h.lower) (h.mul s) (h.triv s) this), k, fun g hg => by rw [pow_mul', this g hg, one_pow]⟩

theorem _root_.ArtinSoluble.G.Char.eps_torsion (hL : L ≤ D.K) {g : L.toSubgroup} (h : IsOfFinOrder (toCl _ (pPlaces p) g)) : eps p g = 1 := by
  have h1 : ∀ g : L.toSubgroup, (p : ℤ_[p]) ∣ eps p g - 1 := fun g => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.sub_mem_ker_iff, D.eps_K g (hL g.2), map_one]
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  clear h
  induction n using induction_on_primes generalizing g with
  | zero => omega
  | one =>
    refine Units.ext (PadicInt.ext_of_toZModPow.1 fun m => ?_)
    let f : L.toSubgroup →* (ZMod (p ^ m))ˣ :=
      (Units.map (PadicInt.toZModPow m).toMonoidHom).comp ((eps p).toMonoidHom.comp (Subgroup.subtype _))
    have hf : ∀ x, x ∈ f.ker ↔ (eps p x : ℤ_[p]) - 1 ∈ Ideal.span {(p : ℤ_[p]) ^ m} := fun x => by
      rw [← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]; exact Units.ext_iff
    have : clKer L.toSubgroup (pPlaces p) ≤ f.ker := by
      refine sInf_le ⟨?_, Abelianization.commutator_subset_ker _, ⟨m, fun x => (hf _).2 (Ideal.mem_span_singleton.2 ?_)⟩,
        fun w hw x hx => by simp [f, Place.eps_eq_one_of_mem_I hw (Subgroup.mem_subgroupOf.1 hx)]⟩
      · have := (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p]) (zpow_ne_zero (-m) (Nat.cast_ne_zero.2 hp.out.ne_zero))).preimage
          (f := fun x : L.toSubgroup => (eps p x : ℤ_[p])) (Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val))
        convert this
        ext x
        rw [SetLike.mem_coe, hf, ← PadicInt.norm_le_pow_iff_mem_span_pow]; rfl
      · simpa using (pow_dvd_pow _ m.le_succ).trans (dvd_sub_pow_of_dvd_sub (h1 x) m)
    simpa [f] using congrArg Units.val (this ((QuotientGroup.eq_one_iff g).1 ((pow_one _).symm.trans e)))
  | prime_mul q a hq ih =>
    have h2 : (eps p g : ℤ_[p]) ^ q = 1 := by
      simpa using congrArg Units.val (ih (g := g ^ q) (Nat.pos_of_mul_pos_left hn) (by rwa [map_pow, ← pow_mul]))
    have h3 := geom_sum₂_mul (eps p g : ℤ_[p]) 1 q
    have h4 : ¬ (p : ℤ_[p]) ∣ eps p g := fun h => PadicInt.prime_p.not_unit (isUnit_of_dvd_unit h (Units.isUnit _))
    rw [h2, one_pow, sub_self] at h3
    refine Units.ext (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left fun h0 => ?_))
    rcases eq_or_ne p q with rfl | hne
    · have := emultiplicity_geom_sum₂_eq_one PadicInt.prime_p D.p_odd (h1 g) h4
      rw [h0] at this; simp at this
    · refine not_dvd_geom_sum₂ PadicInt.prime_p (h1 g) h4 (n := q) ?_ (h0 ▸ dvd_zero _)
      rwa [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff, Nat.prime_dvd_prime_iff_eq hp.out hq]

theorem cyc_spec (hL : IsFld D L) : C.IsTwist L C.cyc ∧ C.IsFin L C.cyc ∧ C.IsReal L C.cyc ∧ (∀ v ∉ pPlaces p, C.Unr L C.cyc v) ∧
    ∀ g ∈ D.K, eps p g = 1 → C.cyc g = 1 := by
  have le := le_K hL.reached
  obtain ⟨k, hk⟩ := C.cyc_ker
  have h1 : ∀ g ∈ D.K, eps p g = 1 → C.cyc g = 1 := fun g hg e => (hk g hg).2.2 (by simp [e])
  have h2 : ∀ v ∉ pPlaces p, C.Unr L C.cyc v := fun v hv g hg hL => h1 g (le hL) (Place.eps_eq_one_of_mem_I hv hg)
  have h3 : ∀ g, C.cyc g ^ p ^ 1 = 1 := fun g => by simpa using congrFun C.cyc_pow g
  have h4 : ∀ g : L.toSubgroup, IsOfFinOrder (toCl _ (pPlaces p) g) → C.cyc g = 1 := fun g h => h1 g (le g.2) (eps_torsion le h)
  have h5 : C.IsChar L C.cyc := isChar_iff.2 ⟨_, (isLevel_pPlaces _).1,
    QuotientGroup.lift _ (hom (C := C) fun g hg x hx => C.cyc_mul g (le hg) x (le hx)) fun g hg =>
      h4 g (by rw [show toCl _ (pPlaces p) g = 1 from (QuotientGroup.eq_one_iff g).2 hg]; exact .one),
    .of_pow (k := 1) ((toCl_surjective _ _).forall.2 fun g => h3 g), fun g hg => by rw [cl_of_mem hg]; rfl⟩
  refine ⟨⟨h5, ⟨_, isLevel_pPlaces _, fun g hg e => h4 ⟨g, hg⟩ (by rwa [← cl_of_mem])⟩, fun w ⟨g, hg, e⟩ =>
    h2 w fun h => D.c_notMem_prime_of_mem_pPlaces h ⟨g, le hg, e⟩⟩,
    ⟨.inl h5, 1, fun g _ => by rw [pow_mul', h3, one_pow]⟩, fun g hg => ?_, h2, h1⟩
  have m := le (mul_mem (inv_mem hg) (hL.conj_mem g hg))
  simpa [h1 _ m (by simp)] using C.cyc_mul g (le hg) _ m

theorem IsPoint.exists_level {b S f} (h : C.IsPoint L b S χ f) {S'} (hS : IsLevel L S') (hR : D.R ⊆ S') (u : ∀ v ∉ S', C.Unr L χ v) :
    ∃ f', C.IsPoint L b S' χ f' := by
  refine ((Lev.of_point h).of_unr h.level.1 hS.1 ?_).exists_point hS hR h.branch
  cases b
  · exact u
  obtain rfl := h.branch rfl
  intro v hv g hg hK
  simp [u v hv g hg hK, om_eq_one_of_mem (D.K1_le_Kω (D.K1_unram v ⟨hg, D.K_le_F hK⟩))]

theorem IsPoint.unique {b b' S f f'} (h : C.IsPoint L b S χ f) (h' : C.IsPoint L b' S χ f') : b = b' ∧ f = f' := by
  have := zpFinite h.level.1
  have key : ∀ {f f'}, C.IsPoint L true S χ f → ¬ C.IsPoint L false S χ f' := fun h h' => by
    obtain rfl := h.branch rfl
    have e : cl D.K.toSubgroup S D.σ = 1 := (cl_coe D.σK).trans (D.map_σ _)
    have h1 : (1 : C.O) = -χ D.σ := by simpa [e, omega_eq_neg_one D.ω_σ] using h.eq _ D.σ_mem_K
    have h2 : (1 : C.O) = χ D.σ := by simpa [e] using h'.eq _ D.σ_mem_K
    exact two_ne_zero (α := C.O) (by linear_combination h1 + h2)
  obtain rfl : b = b' := by
    cases b <;> cases b'
    exacts [rfl, (key h' h).elim, (key h h').elim, rfl]
  exact ⟨rfl, algHom_ext h.small h'.small ((toCl_surjective _ S).forall.2 fun g => by
    rw [← cl_coe, h.eq g g.2, h'.eq g g.2])⟩

theorem Reg.isChar' (h : C.Reg L χ) : C.IsChar' L χ := by
  obtain ⟨_ | _, S, f, h, -⟩ := h.unit
  exacts [.inl ⟨S, f, h⟩, .inr ⟨h.branch rfl, isChar_iff.2 ⟨S, h.level.1, .of_point h⟩⟩]

omit hp in
theorem _root_.ArtinSoluble.G.Char.torsion_map {S S' : Set (Place p)} (le : L'.toSubgroup ≤ L.toSubgroup) (hS : S ⊆ S') {g} (hg : g ∈ L')
    (h : IsOfFinOrder (cl L'.toSubgroup S' g)) : IsOfFinOrder (cl L.toSubgroup S g) :=
  Cl.map_cl le hS hg ▸ (Cl.map le hS).toMonoidHom.isOfFinOrder h

theorem IsTwist.mul (h : C.IsTwist L χ) (h' : C.IsTwist L χ') : C.IsTwist L (χ * χ') := by
  obtain ⟨S, hS, a⟩ := h.torus
  obtain ⟨S', hS', b⟩ := h'.torus
  refine ⟨h.1.mul h'.1, ⟨_, hS.union hS'.1, fun g hg e => ?_⟩, fun w hw g hg hL => by simp [h.unr w hw g hg hL, h'.unr w hw g hg hL]⟩
  simp [a g hg (torsion_map le_rfl Set.subset_union_left hg e), b g hg (torsion_map le_rfl Set.subset_union_right hg e)]

theorem IsTwist.zpow (h : C.IsTwist L χ) (n : ℤ) : C.IsTwist L (χ ^ n) :=
  ⟨h.1.zpow n, h.torus.imp fun _ a => ⟨a.1, fun g hg e => by simp [a.2 g hg e]⟩, fun w hw g hg hL => by simp [h.unr w hw g hg hL]⟩

theorem IsTwist.mono (h : C.IsTwist L χ) (le : L' ≤ L) : C.IsTwist L' χ :=
  ⟨h.1.mono le, h.torus.imp fun _ a => ⟨a.1.mono le, fun g hg e => a.2 g (le hg) (torsion_map le le_rfl hg e)⟩,
    fun w ⟨x, hx, e⟩ g hg hL => h.unr w ⟨x, le hx, e⟩ g hg (le hL)⟩

theorem oneUnit_of_pow {u : C.O} {k : ℕ} (h : u ^ p ^ k = 1) : C.OneUnit u := Char.oneUnit_of_pow h

end Ctx

namespace Char
variable {g x : 𝔾 p}

theorem mul' (h : C.IsChar' L χ) : ∀ g ∈ L, ∀ x ∈ L, χ (g * x) = χ g * χ x := fun g hg x hx =>
  h.elim (·.map_mul g hg x hx) fun h => mul_right_cancel (b := C.om (g * x)) ((h.2.map_mul g hg x hx).trans (by
    simp only [Pi.mul_apply, Ctx.om, map_mul]; exact mul_mul_mul_comm _ _ _ _))

theorem pow' (h : C.IsChar' L χ) (hg : g ∈ L) (n : ℕ) : χ (g ^ n) = χ g ^ n := map_pow (hom (mul' h)) ⟨g, hg⟩ n

theorem conj' (h : C.IsChar' L χ) (hg : g ∈ L) (hx : x ∈ L) : χ (g * x * g⁻¹) = χ x :=
  show hom (mul' h) (⟨g, hg⟩ * ⟨x, hx⟩ * ⟨g, hg⟩⁻¹) = hom (mul' h) ⟨x, hx⟩ by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem res' (h : C.IsChar' L χ) (le : L' ≤ L) (hω : L' ≤ D.Kω) : C.IsChar L' χ :=
  h.elim (·.mono le) fun h => isChar_congr (h.2.mono le) fun g hg => by simp [om_eq_one_of_mem (hω hg)]

theorem isClosed' (h : C.IsChar' L χ) : IsClosed {g : L.toSubgroup | χ g = 1} := by
  have key : ∀ {χ}, C.IsChar L χ → IsClosed {g : L.toSubgroup | χ g = 1} := fun h => by
    obtain ⟨S, hS, ψ, a, e⟩ := isChar_iff.1 h
    have := zpFinite hS
    convert a.isClosed_ker.preimage (toCl _ S).continuous
    ext g; simp [← e g g.2]
  rcases h with h | ⟨rfl, h⟩
  · exact key h
  convert (key h).inter (D.Kω.isClosed.preimage continuous_subtype_val)
  ext g
  refine ⟨fun (e : χ g = 1) => ?_, fun e => by simpa [om_eq_one_of_mem e.2] using e.1⟩
  have : C.om g = 1 := eq_one_of_sq D.p_ne_two (by simpa [e] using h.oneUnit g g.2) (omega_mul_self _)
  exact ⟨by simp [e, this], D.mem_Kω.2 ⟨g.2, by simpa [Ctx.om] using congrArg Units.val this⟩⟩

end Char
end ArtinSoluble.G
