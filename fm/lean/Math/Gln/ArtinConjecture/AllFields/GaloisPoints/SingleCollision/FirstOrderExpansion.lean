import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.LinkSmoothPoint
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.LocalCupProducts
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
noncomputable section
open scoped Classical
namespace ArtinAllFields.Gal.Gap
open ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k m : Type} [CommRing A] [Field k] [Algebra A k] {v : F.Prime}
  {ℓ ℓ' β γ : F.G → k}

theorem lifts_of_det [Fintype m] [DecidableEq m] {B : Matrix m m A} {x : m → k} (hx : mvec B x = 0)
    (h : ∀ y : m → k, mvec B y = 0 → ∃ c : k, y = c • x) {d : Derivation ℤ A k} (z : d B.det = 0) : ∃ x', B.map d *ᵥ x = mvec B x' := by
  obtain rfl | ne := eq_or_ne x 0
  · exact ⟨0, by simp [EisensteinLadder.FlagFilling.LinkContinuity.mv]⟩
  obtain ⟨r, ne⟩ := Function.ne_iff.1 ne
  have a := EisensteinLadder.FlagFilling.LinkContinuity.adj_der d hx
  simp only [EisensteinLadder.FlagFilling.LinkContinuity.mv] at a h ⊢
  rw [z, zero_smul, show B.adjugate.map _ = (B.map (algebraMap A k)).adjugate from (algebraMap A k).map_adjugate B,
    ← Matrix.cramer_eq_adjugate_mulVec] at a
  generalize B.map d *ᵥ x = t, B.map (algebraMap A k) = M at a h
  obtain ⟨w, nw, e⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := M.updateCol r t)).2 (congrFun a r)
  have e : M *ᵥ Function.update w r 0 + w r • t = 0 := by
    rw [← e]; ext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_eq_sum_compl_add r]
    simpa [mul_comm (w r)] using Finset.sum_congr rfl fun j h => by simp [show j ≠ r by simpa using h]
  have : w r ≠ 0 := fun z => by
    rw [Function.update_eq_self_iff.2 z.symm, z, zero_smul, add_zero] at e
    obtain ⟨c, rfl⟩ := h w e
    exact nw (by rw [(mul_eq_zero.1 z).resolve_right ne, zero_smul])
  exact ⟨-(w r)⁻¹ • Function.update w r 0, by rw [Matrix.mulVec_smul, eq_neg_of_add_eq_zero_left e]; simp [this]⟩

theorem up_deep (d : Deep v) : up v = false := @decide_eq_false _ (_) fun h => d.not_wild (E.P_subset h)

theorem gen (d : Deep v) (Z : Subgroup (Tate.Loc F.G v.place)) (c : IsClosed (Z : Set (Tate.Loc F.G v.place)))
    (a : ⟨tau v, tau_mem d.not_wild, (tau v).2⟩ ∈ Z) (b : ⟨frob v, frob_mem v, (frob v).2⟩ ∈ Z) (g) : g ∈ Z := by
  obtain ⟨h, m, e⟩ := d.marked.toIsOver.D_le (K := F.K) (show IsClosed (Z.map (Subgroup.subtype _) : Set (𝔾 p)) from
    (v.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ c) ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ g.2
  rwa [← Subtype.ext e]

theorem exists_class (d : Deep v) (m : v ∈ S.primes)
    (l1 : ∀ η ∈ S.homs (ZMod p), (∀ w ∈ S.primes, w ≠ v → Deep w → ∀ g ∈ Dec w, η g = 0) → ∃ c : ZMod p, η = c • F.σ) (a b : ℕ) :
    ∃ η ∈ S.homs (ZMod p), η (frob v) = a ∧ η (tau v) = b := by
  obtain ⟨f, f1, f2, -⟩ := d.marked.exists_coords (K := F.K)
  have : IsFiniteZpModule p (Multiplicative (ℤ_[p] × ℤ_[p])) := inferInstanceAs (IsFiniteZpModule p (Multiplicative ℤ_[p] × Multiplicative ℤ_[p]))
  obtain ⟨χ, hχ⟩ : ∃ χ : S.H →* Multiplicative (ℤ_[p] × ℤ_[p]), ∀ g h, χ (S.loc v.place g) = f ⟨g, h⟩ :=
    let ⟨χ, e⟩ := Cl.exists_lift (K := v.D) (S := .univ)
      (fun _ n => (not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p)) n)).imp fun U k => ⟨k, IsFiniteZpModule.exists_pow_mem U⟩) f fun _ h => (h trivial).elim
    ⟨MonoidHom.comp χ (S.proj ⟨v, m⟩).toMonoidHom, fun g h => by
      rw [S.loc_place]
      exact (congrArg χ ((S.proj_incl ⟨v, m⟩ _).trans (dif_pos h))).trans (e _)⟩
  obtain ⟨η, h, e⟩ := BaseChange₃.exists_hom (S := S) (V := {w | F.prime w ≠ v ∧ w ∈ S ∧ w.IsDeep F.G})
    (fun g hg w h => ⟨by rw [F.prime_smul hg]; exact h.1, (S.smul_mem_iff hg).2 h.2.1, h.2.2.smul hg⟩) (fun _ h => h.2)
    (fun η h z => l1 η h fun w m ne d => z w.place ⟨by simpa, S.mem_primes.1 m, d⟩)
    ((a • AddMonoidHom.snd ℤ_[p] ℤ_[p] + b • AddMonoidHom.fst ℤ_[p] ℤ_[p]).toMultiplicative.comp χ)
  have e := e v.place (S.mem_primes.1 m) (by simp)
  refine ⟨BaseChange₃.bar η, ⟨fun _ _ => by simp [BaseChange₃.bar, h.1], fun g k => by simp [BaseChange₃.bar, h.2 g k]⟩, ?_, ?_⟩
  · rw [BaseChange₃.bar, e _ (frob_mem v), MonoidHom.comp_apply, hχ (frob v) ⟨frob_mem v, (frob v).2⟩, f2 _ rfl]; simp
  · rw [BaseChange₃.bar, e _ (tau_mem d.not_wild), MonoidHom.comp_apply, hχ (tau v) ⟨tau_mem d.not_wild, (tau v).2⟩, f1 _ rfl]; simp

variable (S A v ℓ β) in
structure Off : Prop where
  mul : ∀ g h, β (g * h) = β g + ℓ g * β h
  cont : IsCont A β
  unr : ∀ g ∈ inertiaOff F.G S.set, β g = 0
  split : ∀ w ∈ S.primes, up w = false → w ≠ v → ∃ t, ∀ g ∈ Dec w, β g = (ℓ g - 1) * t

theorem dual_zero [IsCNL A] {ρ} (o : GaloisCoincidences.Opp S A ρ ℓ ℓ') (d : Deep v) (m : v ∈ S.primes) (col : ∀ g ∈ Dec v, ℓ g = 1)
    (H : ∀ a b, ∃ β, Off S A v ℓ β ∧ β (frob v) = a ∧ β (tau v) = b) (mul : ∀ g h, γ (g * h) = γ g + ℓ' g * γ h) (ct : IsCont A γ)
    (unr : ∀ g ∈ inertiaOff F.G S.set, γ g = 0) (sp : ∀ w, up w = true → ∃ t, ∀ g ∈ Dec w, γ g = (ℓ' g - 1) * t) : γ (frob v) = 0 := by
  have lγ (w) : GaloisCoincidences.IsLoc w A ℓ' γ := ⟨ct, fun g _ => mul g⟩
  obtain ⟨t, e⟩ := (o.symm.isTate v).mem_range_cobd (K := F.K) ((lγ v).isContCocycle_local o.eq') fun χ hχ => by
    obtain ⟨β, h, a, b⟩ := H (χ ⟨frob v, frob_mem v, (frob v).2⟩ ()) (χ ⟨tau v, tau_mem d.not_wild, (tau v).2⟩ ())
    have lβ (w) : GaloisCoincidences.IsLoc w A ℓ β := ⟨h.cont, fun g _ => h.mul g⟩
    have s := o.symm.sum_localProduct_eq_zero (GaloisCoincidences.isCoc o.eq' mul ct unr) (GaloisCoincidences.isCoc o.symm.eq' h.mul h.cont h.unr)
    rw [Finset.sum_eq_single_of_mem v m fun w m ne => by
      cases u : up w
      · obtain ⟨t, e⟩ := h.split w m u ne
        rw [o.flip (lβ w) (lγ w), o.localProduct_eq_zero_of_coboundary (lγ w) e, neg_zero]
      · obtain ⟨t, e⟩ := sp w u
        exact o.symm.localProduct_eq_zero_of_coboundary (lβ w) e] at s
    have c := (lβ v).isContCocycle_local o.symm.eq'
    let hom {χ} (c : IsContCocycle A (ρ.dual.dual.loc v.place).lin ∅ χ) : Tate.Loc F.G v.place →* Multiplicative (Unit → k) :=
      .mk' (fun g => .ofAdd (χ g)) fun g h => (c.1 g h).trans (congrArg (χ g + ·) (funext fun _ => by
        rw [GaloisCoincidences.lin_unit, MatRep.pull_apply, o.symm.eq', col _ (by exact g.2.1), one_mul]; rfl))
    obtain rfl : Tate.loc v.place (fun g _ => β g) = χ :=
      funext (gen d ((hom c).eqLocus (hom hχ)) (c.2.isClosed_eq hχ.2) (funext fun _ => b) (funext fun _ => a))
    exact s
  refine (congrFun₂ e ⟨frob v, frob_mem v, (frob v).2⟩ ()).symm.trans ?_
  change ρ.dual.lin (frob v) t () - t () = 0
  rw [GaloisCoincidences.lin_unit]; simp [o.eq, col _ (inv_mem (frob_mem v))]

local instance instIsCNLPadicInt_artinConjecture : IsCNL ℤ_[p] := {}
local instance : IsCNL S.Λ := {}
attribute [local instance high] Ring.toIntAlgebra

variable (S) in
abbrev dl (g : F.G) : S.Λ := Iwasawa.of ℤ_[p] (S.toCl g)

variable (S) in
theorem exists_matrix : ∃ (ρ : MatRep F.G Unit S.Λ) (m : ℕ) (B : Matrix (Fin m) (Fin m) S.Λ) (u s : _), (∀ g, ρ g () () = dl S g) ∧
    ArrowsBy S ρ false B u s ∧ B.det ∣ S.zeta ∧ S.zeta ∣ B.det := by
  have hρ := C.isRep_universalChar ℤ_[p] S.isLevel
  obtain ⟨m, B, _, pr, e⟩ := exists_selmerMatrix hρ
  obtain ⟨u, s, h⟩ := exists_arrowsBy hρ pr
  have : Ideal.span {S.zeta} = .span {B.det} := (hρ.span_selDet (.xi F.le S.isLevel)).trans e
  exact ⟨_, m, B, u, s, fun g => by rw [MatRep.ofChar_apply, C.coe_universalChar], h, Ideal.span_singleton_le_span_singleton.1 this.le,
    Ideal.span_singleton_le_span_singleton.1 this.ge⟩

section
variable {R : Type} [CommRing R] [Algebra A R] {ρ : MatRep F.G Unit A} [Fintype m] [DecidableEq m] {B : Matrix m m A} {u s}
theorem base_mul (g) (x : Unit → R) (i) : (ρ.base R g *ᵥ x) i = algebraMap A R (ρ g () ()) * x () := by simp [Matrix.mulVec, dotProduct]

theorem exists_null (h : ArrowsBy S ρ false B u s) (col : ∀ g ∈ Dec v, algebraMap A R (ρ g () ()) = 1) : ∃ (x : m → R) (y : R), mvec B x = 0 ∧
    (∀ g, mvec (u g) x () = (algebraMap A R (ρ g () ()) - 1) * y) ∧ ∀ w ∈ S.primes, up w = false → mvec (s w) x () = y + if w = v then 1 else 0 := by
  obtain ⟨⟨x, y⟩, ⟨z, a, b⟩, -⟩ := (h R).2 0 (fun w _ => if w = v then 1 else 0) ⟨zero_mem _, fun w _ _ g m => funext fun _ => by
    rw [Pi.sub_apply, base_mul]; split_ifs with e
    · simp [col g (e ▸ m)]
    · simp⟩
  refine ⟨x, -y (), z, fun g => ?_, fun w m u => ?_⟩
  · have := congrFun (a g) ()
    simp only [Pi.add_apply, Pi.sub_apply, base_mul, Pi.zero_apply] at this
    linear_combination -this
  · rw [congrFun (b w m u) ()]; simp

theorem exists_off [IsCNL A] (h : ArrowsBy S ρ false B u s) (hℓ : ∀ g, algebraMap A k (ρ g () ()) = ℓ g) (dp : Deep v) (mem : v ∈ S.primes)
    (col : ∀ g ∈ Dec v, ℓ g = 1) (sep : ∀ w ∈ S.primes, w ≠ v → ∃ g ∈ Dec w, ℓ g ≠ 1)
    (triv : ∀ β, Off S A v ℓ β → (∀ g ∈ Dec v, β g = 0) → ∃ c, ∀ g, β g = (ℓ g - 1) * c) {d : Derivation ℤ A k} (bd : Mx.Bdd d) {ξ}
    (hξ : Mx.IsHom A ξ (inertiaOff F.G S.set)) (dρ : ∀ g, d (ρ g () ()) = ξ g * ℓ g) (z : d B.det = 0) :
    ∃ β, Off S A v ℓ β ∧ ∀ g ∈ Dec v, β g = -ξ g := by
  obtain ⟨x, y, hx, ux, sx⟩ := exists_null h fun g m => (hℓ g).trans (col g m)
  obtain ⟨β, mul, ct, unr, sp⟩ := (Mx.lifts_iff h bd hξ.mul hξ.cont (fun g => Matrix.ext fun _ _ => (dρ g).trans (by rw [← hℓ]; rfl)) hx).1 <|
    lifts_of_det hx (z := z) fun w hw => by
      have a := (h k).1 w hw
      have sp (q) (m : q ∈ S.primes) (up : up q = false) (g) (hg : g ∈ Dec q) : mvec (u g) w () = (ℓ g - 1) * mvec (s q) w () := by
        rw [a.split q m up g hg, Pi.sub_apply, base_mul, hℓ, sub_one_mul]
      obtain ⟨c, e⟩ := triv (fun g => mvec (u g) w ()) ⟨fun g g' => (congrFun (a.mem.1 g g') ()).trans (by rw [Pi.add_apply, MatRep.lin_apply, base_mul, hℓ]),
        a.mem.2.apply (), fun g m => congrFun (a.mem.3 g m) (), fun q m u _ => ⟨_, sp q m u⟩⟩ fun g m => by simp [sp v mem (up_deep dp) g m, col g m]
      obtain ⟨l, hl⟩ : ∃ l, mvec (s v) w () = l + c := ⟨_, (sub_add_cancel _ _).symm⟩
      have sm {ι : Type} (M : Matrix ι m A) : mvec M (l • x) = l • mvec M x := by simp only [EisensteinLadder.FlagFilling.LinkContinuity.mv, Matrix.mulVec_smul]
      refine ⟨l, congrArg Prod.fst (((h k).2 _ _ a).unique (y₁ := (w, 0)) (y₂ := (l • x, fun _ => c - l * y)) ⟨hw, by simp, by simp⟩
        ⟨by rw [sm, hx, smul_zero], fun g => funext fun () => ?_, fun q m u => funext fun () => ?_⟩)⟩ <;>
        simp only [sm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, base_mul]
      · rw [e, ux, hℓ]; ring
      rw [sx q m u]; split_ifs with n
      · rw [n, hl]; ring
      obtain ⟨g, hg, ne⟩ := sep q m n
      rw [mul_left_cancel₀ (sub_ne_zero.2 ne) ((sp q m u g hg).symm.trans (e g))]; ring
  have key (w) (m : w ∈ S.primes) (u : up w = false) : ∃ t, ∀ g ∈ Dec w, β g () + ξ g * y = (ℓ g - 1) * t - ξ g * if w = v then 1 else 0 := by
    obtain ⟨t, e⟩ := sp w m u
    exact ⟨t (), fun g hg => by simp only [e g hg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, base_mul, hℓ, sx w m u]; ring⟩
  refine ⟨fun g => β g () + ξ g * y, ⟨fun g g' => ?_, (ct.apply ()).add (hξ.cont.mul (.const y)), fun g m => by simp [unr g m, hξ.unr g m],
    fun w m u n => by simpa [n] using key w m u⟩, fun g m => ?_⟩
  · simp only [mul, hξ.mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, base_mul, ux, hℓ]; ring
  · obtain ⟨t, e⟩ := key v mem (up_deep dp)
    simp [e g m, col g m]
end

theorem zeta_eq (d : Deep v) (m : v ∈ S.primes) : ∃ a b, a * (dl S (frob v) - 1) + b * (dl S (tau v) - 1) = S.zeta := by
  rw [← Ideal.mem_span_pair]
  refine Ideal.mem_span _ |>.2 fun I hI => ?_
  obtain ⟨ρ, _, B, u, s, hρ, h, dv, -⟩ := exists_matrix S
  obtain ⟨x, y, hx, -, sx⟩ := exists_null (R := S.Λ ⧸ I) (v := v) h fun g hg => by
    rw [hρ]
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.1 (gen d
      ((Fld.Lev.Sd.ch I).ker.comap (MonoidHom.comp (S.toCl : F.G →* S.LevelClassGroup) (Subgroup.inclusion inf_le_right)))
      ((Fld.Lev.Sd.isClosed_ker I).preimage ((map_continuous S.toCl).comp (continuous_subtype_val.subtype_mk _)))
      (Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.2 (hI (.inr rfl))) (Fld.Lev.Sd.character_eq_one_iff_sub_one_mem.2 (hI (.inl rfl))) ⟨g, hg, g.2⟩))
  obtain ⟨w, hw⟩ := Finset.nonempty_of_sum_ne_zero ((sum_locDeg F false).trans_ne
    (right_ne_zero_of_mul ((index_eq F).symm.trans_ne F.G.index_ne_zero_of_finite)))
  rw [Finset.mem_filter, mem_wildLev] at hw
  have z (w) : algebraMap _ _ B.det * mvec (s w) x () = 0 := by
    have := congrArg (mvec (s w) · ()) (EisensteinLadder.FlagFilling.LinkContinuity.mvec_adjugate_mvec B x)
    simp only [hx] at this
    simp only [EisensteinLadder.FlagFilling.LinkContinuity.mv, Matrix.mulVec_zero, Matrix.mulVec_smul] at this ⊢
    exact this.symm
  have a := z v; have b := z w
  rw [sx w (hw.1.mem S) hw.2, if_neg fun e : w = v => d.not_wild (e ▸ hw.1), add_zero] at b
  rw [sx v m (up_deep d), if_pos rfl, mul_add, b, zero_add, mul_one] at a
  exact I.mem_of_dvd dv (Ideal.Quotient.eq_zero_iff_mem.1 a)

variable [Algebra S.Λ k] [CharP k p] (hℓ : ∀ g, algebraMap _ k (dl S g) = ℓ g)
include hℓ

theorem exists_der {η} (h : η ∈ S.homs (ZMod p)) :
    ∃ d : Derivation ℤ S.Λ k, (∀ g, d (dl S g) = (η g).val * ℓ g) ∧ d S.zeta = algebraMap _ k (S.zetaDifferential η) := by
  have hp := CharP.cast_eq_zero k p
  have : PComplete p k := .of_mem ⊥ hp
  have f := Fld.Lev.isFn_val h
  obtain ⟨d, e⟩ : ∃ d : S.Λ →+ k, ∀ μ, d μ = S.der (Pt.taylor (algebraMap S.Λ k) μ) η :=
    ⟨.mk' (fun μ => S.der (Pt.taylor (algebraMap S.Λ k) μ) η) fun a b => by rw [map_add]; exact moment_add_left _ _ f.continuous, fun _ => rfl⟩
  refine ⟨.mk' d.toIntLinearMap fun a b => ?_, fun g => (e _).trans ?_, (e _).trans (Fld.Lev.apply_zetaMul f _).symm⟩
  · have := Fld.Lev.der_mul (Pt.taylor (algebraMap S.Λ k) a) (Pt.taylor (algebraMap S.Λ k) b) h
    rw [hp, zero_dvd_iff, sub_eq_zero] at this
    change d _ = a • d b + b • d a
    simp only [e, map_mul, this, Pt.aug_taylor, Algebra.smul_def]; ring
  · obtain ⟨c, e⟩ := f
    rw [Pt.taylor_of, ← Algebra.smul_def, Fld.Lev.der, e, Fld.Lev.int_comp, moment_smul_left _ c.continuous, measureIntegral_of c.continuous,
      ← show ((η g).val : ℤ_[p]) = c (S.toCl g) from congrFun e g, map_natCast, mul_comm, ← hℓ]; rfl

theorem core (dp : Deep v) (mem : v ∈ S.primes) (cl : ∀ a b : ℕ, ∃ η ∈ S.homs (ZMod p), η (frob v) = a ∧ η (tau v) = b)
    (col : ∀ g ∈ Dec v, ℓ g = 1) (sep : ∀ w ∈ S.primes, w ≠ v → ∃ g ∈ Dec w, ℓ g ≠ 1)
    (triv : ∀ β, Off S S.Λ v ℓ β → (∀ g ∈ Dec v, β g = 0) → ∃ c, ∀ g, β g = (ℓ g - 1) * c)
    {a b} (e : a * (dl S (frob v) - 1) + b * (dl S (tau v) - 1) = S.zeta) (x y : k)
    (H : x * algebraMap _ k a + y * algebraMap _ k b = 0 ∨ ∀ η ∈ S.homs (ZMod p), algebraMap _ k (S.zetaDifferential η) = 0) :
    ∃ β, Off S S.Λ v ℓ β ∧ β (frob v) = x ∧ β (tau v) = y := by
  have : IsLocalHom (Iwasawa.aug ℤ_[p] S.LevelClassGroup).toRingHom := ⟨fun μ => (Iwasawa.isUnit_iff μ).2⟩
  have : Finite (ResidueField S.Λ) :=
    .of_injective _ (PadicInt.residueField.injective.comp (ResidueField.map (Iwasawa.aug ℤ_[p] S.LevelClassGroup).toRingHom).injective)
  obtain ⟨ρ, _, B, u, s, hρ, h, -, c, dv⟩ := exists_matrix S
  obtain ⟨η, m, e1, e2⟩ := cl 1 0
  obtain ⟨η', m', e3, e4⟩ := cl 0 1
  obtain ⟨d, dg, dz⟩ := exists_der hℓ m
  obtain ⟨d', dg', dz'⟩ := exists_der hℓ m'
  have i := Mx.isHom_val (A := S.Λ) (k := k) m
  have i' := Mx.isHom_val (A := S.Λ) (k := k) m'
  have f := frob_mem v; have t := tau_mem dp.not_wild
  have z : x * d S.zeta + y * d' S.zeta = 0 := by
    obtain H | H := H
    · simpa [← e, Algebra.smul_def, hℓ, dg, dg', col _ f, col _ t, e1, e2, e3, e4] using H
    · simp [dz, dz', H _ m, H _ m']
  obtain ⟨D, hD⟩ : ∃ D : Derivation ℤ S.Λ k, ∀ μ, D μ = -(x * d μ + y * d' μ) := ⟨-(x • d + y • d'), fun _ => rfl⟩
  obtain ⟨β, o, r⟩ := exists_off h (fun g => by rw [hρ, hℓ]) dp mem col sep triv (Mx.bdd p D) (ξ := fun g => -(x * (η g).val + y * (η' g).val))
    ⟨fun _ _ => by rw [i.mul, i'.mul]; ring, (((IsCont.const x).mul i.cont).add ((IsCont.const y).mul i'.cont)).neg,
      fun g u => by rw [i.unr g u, i'.unr g u]; ring⟩ (fun g => by rw [hρ, hD, dg, dg']; ring)
    (by rw [dv, D.leibniz, hD S.zeta, z, ← e]; simp [Algebra.smul_def, hℓ, col _ f, col _ t])
  exact ⟨β, o, by simp [r _ f, r _ t, e1, e2, e3, e4]⟩

end ArtinAllFields.Gal.Gap
