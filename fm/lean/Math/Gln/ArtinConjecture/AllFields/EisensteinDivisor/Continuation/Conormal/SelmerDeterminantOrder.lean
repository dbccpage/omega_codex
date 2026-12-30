import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EisensteinContinuation₃.SelmerDeterminantOrder
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ : F.G → ZMod p} {T : F.Lev} {ξ : F.G → ZMod p}
  {A A' Λ Λ' k : Type} [CommRing A] [CommRing A'] [CommRing Λ] [CommRing Λ'] [Field k] {z : Λ →+* k} {D D' : Derivation ℤ Λ Λ} {m : ℕ}

variable (z D) in
def V3 : Ideal Λ where
  carrier := {x | z x = 0 ∧ z (D x) = 0 ∧ z (D (D x)) = 0}
  zero_mem' := by simp
  add_mem' := fun ⟨a, b, c⟩ h => by simpa [a, b, c] using h
  smul_mem' := fun _ _ ⟨a, b, c⟩ => by simp [a, b, c]

theorem V3_cancel {e x : Λ} (he : z e ≠ 0) (h : e * x ∈ V3 z D) : x ∈ V3 z D := by
  have a : z x = 0 := by simpa [he] using h.1
  have b : z (D x) = 0 := by simpa [he, a] using h.2.1
  exact ⟨a, b, by simpa [he, a, b] using h.2.2⟩

theorem V3_quad (two : (2 : k) ≠ 0) {x : Λ} : x ∈ V3 z D → x ∈ V3 z (D + D') → x ∈ V3 z (D + D' + D') → x ∈ V3 z D' := by
  rintro ⟨a0, a1, a2⟩ ⟨-, b1, b2⟩ ⟨-, -, c2⟩
  simp only [Derivation.add_apply, map_add] at b1 b2 c2
  exact ⟨a0, by linear_combination b1 - a1, mul_left_cancel₀ two (by linear_combination a2 - 2 * b2 + c2)⟩

theorem V3_comap (hp : (p : k) = 0) {f : Λ' →+* Λ} {d : Derivation ℤ Λ' Λ'} (h : ∀ x, (p : Λ) ∣ D (f x) - f (d x)) :
    (V3 z D).comap f = V3 (z.comp f) d := by
  choose r hr using h
  simp only [sub_eq_iff_eq_add] at hr
  ext x; simp [V3, hr, hp]

variable [IsCNL A] [IsCNL A']

variable (S) in
abbrev SelmerIdealOffP (M : MatRep F.G (Fin m) A) : Ideal A := M.selmerDetIdeal A S.set (S.set \ E.P)

theorem descend (le : S ≤ T) {M : MatRep F.G (Fin m) A} {M' : MatRep F.G (Fin m) A'} (hM : M.IsRep A S.set) (hM' : M'.IsRep A' T.set)
    (φ : A' →+* A) [IsLocalHom φ] (e : M'.map φ = M) (f : A →+* Λ) (eu : ∀ w ∈ T.primes \ S.primes, z (f (1 - M (frob w)).det) ≠ 0)
    (h : SelmerIdealOffP T M' ≤ (V3 z D).comap (f.comp φ)) : SelmerIdealOffP S M ≤ (V3 z D).comap f := by
  have reps : IsReps F.K (T.set \ S.set) fun w : ↥(T.primes \ S.primes) => w.1.place :=
    ⟨fun ⟨w, h⟩ => by simpa [Fld.Lev.mem_primes] using h,
      fun w h => ⟨⟨F.prime w, by simpa using h⟩, F.prime_eq_iff.1 (F.prime_place _).symm⟩,
      fun i l g hg e => Subtype.ext (by simpa only [F.prime_place] using (F.prime_eq_iff.2 ⟨g, hg, e⟩).symm)⟩
  have Z : T.set \ E.P = S.set \ E.P ∪ T.set \ S.set := by
    rw [Set.union_comm]; exact (sdiff_sup_sdiff_cancel (a := T.set) le (E.P_subset.trans S.isLevel.pPlaces_subset)).symm
  rw [← Ideal.comap_comap, ← Ideal.map_le_iff_le_comap, SelmerIdealOffP, ← hM'.selmerDetIdeal_map (.xi F.le T.isLevel) φ φ fun _ => rfl, e, Z,
    Selmer.selIdeal_level F.odd (.xi F.le S.isLevel) T.isLevel le hM reps fun w => isFrob_frob w.1] at h
  intro x hx
  have := h (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hx)
  rw [Ideal.mem_comap, map_mul] at this
  exact V3_cancel (by rw [map_prod, map_prod]; exact Finset.prod_ne_zero_iff.2 fun w _ => eu w w.2) this

variable [PComplete p A] [PComplete p A']

def IsTwistDerivationModP (ψ : F.G → ZMod p) (f : Iwasawa A S.LevelClassGroup →+* Λ) (D : Derivation ℤ Λ Λ) : Prop :=
  ∀ (R : Type) [CommRing R] (z : Λ →+* R), (p : R) = 0 → SelmerMatrixPencil.IsTw ψ (z.comp f) fun x => z (D (f x))

variable {f : Iwasawa A S.LevelClassGroup →+* Λ}

theorem IsTwistDerivationModP.add (h : IsTwistDerivationModP ψ f D) (h' : IsTwistDerivationModP ξ f D') : IsTwistDerivationModP (ψ + ξ) f (D + D') := fun R _ z hp => by
  obtain ⟨a, b, c⟩ := h R z hp
  obtain ⟨a', b', c'⟩ := h' R z hp
  simp only [Derivation.add_apply, map_add]
  refine ⟨add_mem a a', fun x => by rw [b, b', add_zero], fun g => ?_⟩
  rw [c, c', ← add_mul, ← Nat.cast_add, Pi.add_apply, ZMod.val_add]
  conv_lhs => rw [← Nat.mod_add_div (_ + _) p, Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]

theorem IsTwistDerivationModP.comap [PerfectField (ResidueField A)] (h : IsTwistDerivationModP ψ f D) {d} (hd : IsTwistDerivationModP ψ (.id (Iwasawa A S.LevelClassGroup)) d) (hp : (p : k) = 0) : (V3 z D).comap f = V3 (z.comp f) d :=
  V3_comap hp fun x => SelmerMatrixPencil.dvd_iff.2 fun R _ z hp => (h R z hp).unique (hd R (z.comp f) hp) hp x

variable (A) in
theorem exists_tw (h : ∃ η ∈ S.homs ℤ_[p], BaseChange₃.bar η = ψ) : ∃ d, IsTwistDerivationModP ψ (.id (Iwasawa A S.LevelClassGroup)) d := by
  obtain ⟨η, h, rfl⟩ := h
  obtain ⟨Δ, mul, -, -, H⟩ := SelmerMatrixPencil.exists_tw A (S := S) (dvd_zero p) η h.2 (by simp [h.1])
  have : ∀ {B : Type} [CommRing B] (Δ : B →+ B), (∀ x y, Δ (x * y) = x * Δ y + y * Δ x + (0 : ℕ) * Δ x * Δ y) →
    ∃ d : Derivation ℤ B B, ⇑d = Δ := fun Δ h => ⟨.mk' Δ.toIntLinearMap (by simpa using h), rfl⟩
  exact (this Δ mul).imp fun d e R _ z hp => by rw [e]; exact H R z hp

def lo (h : A' →+* A) (le : S ≤ T) : Iwasawa A' T.LevelClassGroup →+* Iwasawa A S.LevelClassGroup := (mapCoeff _ h).comp (push _ (Fld.Lev.lower le)).toRingHom

variable (h : A' →+* A) (le : S ≤ T)

instance [IsLocalHom h] : IsLocalHom (lo h le) :=
  ⟨fun a u => isUnit_of_map_unit (push A' (Fld.Lev.lower le)) a (isUnit_of_map_unit (mapCoeff S.LevelClassGroup h) _ u)⟩
theorem lo_alg (a) : lo h le (algebraMap A' _ a) = algebraMap A _ (h a) := by simp [lo]
theorem lo_of (g) : lo h le (of A' (T.toCl g)) = of A (S.toCl g) := by
  rw [← Fld.Lev.Sd.lower_toCl le]; generalize T.toCl g = c; simp [lo]

theorem lo_lo {V : F.Lev} (l : T ≤ V) (μ) : lo (.id A) le (lo h l μ) = lo h (le.trans l) μ := by
  have : (Fld.Lev.lower le).comp (Fld.Lev.lower l) = Fld.Lev.lower (le.trans l) := by
    ext c; rw [← V.toCl_out c]; simp only [ContinuousMonoidHom.comp_toFun, Fld.Lev.Sd.lower_toCl]
  simp [lo, ← this, push_mapCoeff, push_push]

theorem IsTwistDerivationModP.lo (t : IsTwistDerivationModP ψ f D) : IsTwistDerivationModP ψ (f.comp (lo h le)) D := fun R _ z hp => by
  obtain ⟨-, b, c⟩ := t R z hp
  exact ⟨⟨by simp, by simp, by simp⟩, fun x => by simp only [RingHom.comp_apply, lo_alg, b], fun g => by simp only [RingHom.comp_apply, lo_of, c]⟩

variable (S) in
def uni (ρ : MatRep F.G (Fin m) A) : MatRep F.G (Fin m) (Iwasawa A S.LevelClassGroup) :=
  (ρ.map (algebraMap _ _)).twist ((univChar A S.LevelClassGroup).comp (ArtinSoluble.toCl F.G S.set).toMonoidHom)

theorem uni_map (ρ : MatRep F.G (Fin m) A') : (uni T ρ).map (lo h le) = uni S (ρ.map h) := MonoidHom.ext fun g => Matrix.ext fun _ _ =>
  ((lo h le).map_mul _ _).trans (congrArg₂ _ (lo_of h le g) (lo_alg h le _))

theorem isRep_uni {ρ : MatRep F.G (Fin m) A} (h : ρ.IsRep A S.set) : (uni S ρ).IsRep (Iwasawa A S.LevelClassGroup) S.set := by
  refine (h.localHom _).twist_cl (isCont_char_iff.2 fun n => ?_)
  obtain ⟨U, hU⟩ := adicCont_univChar S.LevelClassGroup (maximalIdeal A) (PComplete.mem_maximalIdeal p _) n
  rw [Iwasawa.maximalIdeal_eq]
  exact mem_of_superset U.mem_nhds_one hU

scoped instance : IsCNL (Iwasawa A S.LevelClassGroup) := {}

variable {𝓔 : Eis Λ S.U₀} (Pn : Pencil 𝓔 m)

theorem M_uni : Pn.M = uni S Pn.ρ := MonoidHom.ext Pn.M_eq
theorem tw_eis (a : S.U₀) : IsTwistDerivationModP (S.kummerClass a) Pn.f (𝓔.der a) := fun _ _ => Pn.isTw_eis a

variable (z ψ) in
def Deg : Prop := ∀ d, IsTwistDerivationModP ψ (.id (Iwasawa Pn.A T.LevelClassGroup)) d → SelmerIdealOffP T (uni T Pn.ρ) ≤ V3 (z.comp (Pn.f.comp (lo (.id _) le))) d

theorem deg_of_up (hp : (p : k) = 0) {V : F.Lev} (l : T ≤ V) {𝓔' : Eis Λ' V.U₀} (Pn' : Pencil 𝓔' m) (h : Pn'.A →+* Pn.A) [IsLocalHom h]
    (hρ : Pn'.ρ.map h = Pn.ρ) (z' : Λ' →+* k) (hf : ∀ μ, z' (Pn'.f μ) = z (Pn.f (lo h (le.trans l) μ)))
    (eu : ∀ w ∈ V.primes \ S.primes, z (Pn.f (1 - Pn.M (frob w)).det) ≠ 0) {a} (ha : 𝓔'.L ∈ V3 z' (𝓔'.der a)) :
    Deg (V.kummerClass a) z le Pn := fun d hd => by
  obtain ⟨d', hd'⟩ := exists_tw Pn'.A (ψ := V.kummerClass a) ((SelmerMatrixPencil.exists_lift Pn'.hypU a).imp fun _ => And.imp_right funext)
  refine descend l (isRep_uni (Pn.rep.mono le)) Pn'.isRep (lo h l) (by rw [M_uni, uni_map, hρ]) (.id _) (fun w hw => ?_) ?_
  · have e : (uni T Pn.ρ).map (lo (.id _) le) = Pn.M := (uni_map _ _ _).trans (M_uni Pn).symm
    rw [RingHom.id_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.map_det, RingHom.map_sub, RingHom.map_one, RingHom.mapMatrix_apply,
      ← MatRep.map_apply, e]
    exact eu w (Finset.sdiff_subset_sdiff le_rfl (primes_subset.2 le) hw)
  have e : (z.comp (Pn.f.comp (lo (.id _) le))).comp ((RingHom.id _).comp (lo h l)) = z'.comp Pn'.f := RingHom.ext fun μ => by
    simp only [RingHom.comp_apply, RingHom.id_apply, lo_lo, hf]
  rwa [(hd.lo h l).comap hd' hp, e, ← (tw_eis Pn' a).comap hd' hp, ← Ideal.map_le_iff_le_comap, SelmerIdealOffP, ← Pn'.L_eq, Ideal.span_singleton_le_iff_mem]

theorem mem_of_deg (hp : (p : k) = 0) (lift : ∃ η ∈ T.homs ℤ_[p], BaseChange₃.bar η = ψ) (H : ∀ c : ZMod p, Deg (ψ + c • F.σ) z le Pn)
    (eu : ∀ w ∈ T.primes \ S.primes, z (Pn.f (1 - Pn.M (frob w)).det) ≠ 0) {a : S.U₀} (ha : S.kummerClass a = F.σ) : 𝓔.L ∈ V3 z (𝓔.der a) := by
  obtain ⟨d, hd⟩ := exists_tw Pn.A lift
  obtain ⟨s, hs⟩ := exists_tw Pn.A (ψ := F.σ) (F.exists_cyc.imp fun _ h => ⟨h.1 T, funext h.2.2.1⟩)
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp
  rw [← Ideal.span_singleton_le_iff_mem, Pn.L_eq, Ideal.map_le_iff_le_comap]
  refine descend le Pn.isRep (isRep_uni (Pn.rep.mono le)) (lo (.id _) le) ((uni_map _ _ _).trans (M_uni Pn).symm) Pn.f eu ?_
  rw [((tw_eis Pn a).lo (.id _) le).comap (d := s) (by rwa [ha]) hp]
  exact fun x hx => V3_quad (Ring.two_ne_zero (by rw [ringChar.eq k p]; exact F.odd)) (H 0 d (by rwa [zero_smul, add_zero]) hx)
    (H 1 _ (by rw [one_smul]; exact hd.add hs) hx) (H 2 _ (by rw [two_smul, ← add_assoc]; exact (hd.add hs).add hs) hx)
end ArtinAllFields.EisensteinContinuation₃.SelmerDeterminantOrder
