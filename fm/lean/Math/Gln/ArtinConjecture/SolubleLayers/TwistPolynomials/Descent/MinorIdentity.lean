import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Limit
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.UniversalTwists
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GaussRingEmbedding
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}
open PlaceDescent IsLocalRing

structure FreeInert (D : Setting p) (L L' : LimitField p) (w : ι → Place p) (w' : ι' → Place p) (π : ι' → ι) : Prop where
  fld : IsFld D L
  real : RealExt D L L'
  ram : ∀ v ∉ pPlaces p, v.Unram L L' ∨ v.IsDeep L ∧ ¬ Inert D L v
  lines : Lines D L w id
  free : ∀ i, (w i).Split L L'
  above : Over L L' w w' π

namespace FreeInert
variable (f : FreeInert D L L' w w' π)
include f
theorem fld' : IsFld D L' := f.real.isFld f.fld
theorem inert (a) : Inert D L (w' a) := inert_prime f.fld (f.above.mem a) (f.lines.conj _)
theorem lines' : Lines D L' w' id :=
  ⟨fun a => line_prime f.fld.reached.le_K (f.above.mem a) (f.lines.line _),
    fun a => I_le_prime (gal_real f.real) (f.above.mem a) (I_le_of_split (f.free _) (f.lines.unram _)), f.above.upper,
    fun a => f.real.inert f.fld (f.inert a)⟩
theorem through (h : C.Passes L χ w) (a) : C.Through L' χ (w' a) :=
  through_up h.reg f.real.le (f.above.mem a) (h.through _) (f.lines'.unram a)
end FreeInert

namespace Descent
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

theorem gauss_valuationRing {d} (A : SliceRing p d) (T : Type) [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] :
    ValuationRing (Localization.AtPrime (A.gaussPrime T)) := by
  have := CA.isDiscreteValuationRing_of_height_one A.𝔓 A.height_eq
  let f : A.Λ →+* Localization.AtPrime (A.gaussPrime T) := (algebraMap (Iwasawa A.Λ T) _).comp (algebraMap _ _)
  have hf (s : A.𝔓.primeCompl) : IsUnit (f s) := by
    refine (IsLocalization.AtPrime.isUnit_to_map_iff _ (A.gaussPrime T) _).2 fun h => s.2 ?_
    rw [SetLike.mem_coe, SliceRing.gaussPrime, RingHom.mem_ker, Iwasawa.mapCoeff_algebraMap, FaithfulSMul.algebraMap_eq_zero_iff] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  let F : Localization.AtPrime A.𝔓 →+* _ := IsLocalization.lift hf
  obtain ⟨ϖ, h⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime A.𝔓)
  have : (maximalIdeal (Localization.AtPrime (A.gaussPrime T))).IsPrincipal := ⟨F ϖ, by
    rw [Ideal.submodule_span_eq, ← Set.image_singleton, ← Ideal.map_span, ← h.maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
      ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, IsLocalization.lift_comp, ← Ideal.map_map, ← A.gaussPrime_eq]⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 5 2).1 this

theorem kurihara_descends {A O : Type} [CommRing A] [CommRing O] {θ : System L.toSubgroup A} {Q : ι → Marked p}
    {f : Iwasawa A (Cl L.toSubgroup S) →+* B} {l : B →+* O} (inj : Function.Injective l) (loc : IsLocalHom l) (hS : IsLevel L S) {Dn}
    (h : θ.IsKurihara S Q (l.comp f) Dn) (cof : ∀ i, IsUnit (l (f (θ.cofactor S (Q i))))) :
    ∃ E, θ.IsKurihara S Q f E ∧ ∀ J, l (E J) = Dn J := by
  have this (J) : ∃ x, l x = Dn J := by
    obtain ⟨s, c, hs, -, e⟩ := h (S ∪ ⋃ i, (Q i).w.prime L) Set.subset_union_left (hS.union (by
      convert isPrimeSet_primesOf L.toSubgroup (bdd_range fun i => (Q i).w); ext; simp [primesOf, Place.prime]))
      fun i => .inr (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)
    obtain ⟨v, hv⟩ := ((loc.1 _ hs).mul (IsUnit.prod_iff.2 fun i (_ : i ∈ J) => loc.1 _ (cof i))).exists_left_inv
    refine ⟨v * f (System.lower _ A Set.subset_union_left (c J)), ?_⟩
    have e := e J
    have hv := congrArg l hv
    rw [Set.sdiff_self, show θ.eul S ∅ = 1 by simp [System.eul]] at e
    simp only [map_mul, map_prod, map_one, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e hv ⊢
    linear_combination l v * e + Dn J * hv
  choose E hE using this
  refine ⟨E, fun T k hT hQ => ?_, hE⟩
  obtain ⟨s, c, hs, e1, e⟩ := h T k hT hQ
  exact ⟨s, c, loc.1 _ hs, e1, fun J => inj (by simpa [hE] using e J)⟩

theorem exists_embed {T : Type} [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T] {γ : L.toSubgroup →ₜ* T} {j}
    (t : C.IsTaut L γ j χ) : ∃ l : Localization.AtPrime (C.X.gaussPrime T) →+* C.O,
      Function.Injective l ∧ IsLocalHom l ∧ ∀ a, l (algebraMap _ _ a) = j a := by
  have u (a) : IsUnit (j a) ↔ a ∉ C.X.gaussPrime T := (C.isUnit_iff _).trans (t.red_eq_zero a).not
  obtain ⟨l, e⟩ : ∃ l : Localization.AtPrime (C.X.gaussPrime T) →+* C.O, ∀ a, l (algebraMap _ _ a) = j a :=
    ⟨_, IsLocalization.lift_eq (M := (C.X.gaussPrime T).primeCompl) (g := j.toRingHom) fun s => (u s).2 s.2⟩
  refine ⟨l, (IsLocalization.injective_iff_map_algebraMap_eq (C.X.gaussPrime T).primeCompl l).2 fun a b =>
    ⟨congrArg l, fun h => congrArg _ (t.injective (by rwa [e, e] at h))⟩, ⟨fun x hx => ?_⟩, e⟩
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (C.X.gaussPrime T).primeCompl x
  have : IsUnit (j a) := by rw [← e, ← h, map_mul, e]; exact hx.mul ((u s).2 s.2)
  exact isUnit_of_mul_isUnit_left (h ▸ (IsLocalization.AtPrime.isUnit_to_map_iff _ (C.X.gaussPrime T) _).2 ((u a).1 this))

structure Univ (C : Ctx D) (L : LimitField p) (S : Set (Place p)) (χ : C.UnitValuedFunctions) : Prop where
  deep : DeepLevel D L S
  split : ∀ v ∈ S, ¬ Inert D L v
  dec : ∀ v ∈ S, v ∉ pPlaces p → ∃ g : L.toSubgroup, ↑g ∈ v.D ∧ toTor L.toSubgroup D.c S g ≠ 1
  taut : ∃ j, C.IsTaut L ((Tor.ofCl L.toSubgroup D.c S).comp (toCl L.toSubgroup S)) j χ
  moves : ∀ v ∈ S, C.Moves L χ v

theorem Univ.anti (U : Univ C L S χ) (hL : IsFld D L) : C.Anti L χ := fun g hg => by
  obtain ⟨j, t⟩ := U.taut
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  rw [Units.val_mul, t.eq ⟨_, hL.conj_mem g hg⟩, t.eq ⟨g, hg⟩, ← map_mul, ← map_mul]
  change j (Iwasawa.of _ (toTor _ _ _ _ * toTor _ _ _ _)) = _
  rw [toTor_conj (g := ⟨g, hg⟩) (h := ⟨_, hL.conj_mem g hg⟩) rfl]; simp

theorem toTor_inert (hL : IsFld D L) (i : Inert D L v) (hv : v ∉ S) (g : L.toSubgroup) (hg : ↑g ∈ v.D) : toTor L.toSubgroup D.c S g = 1 := by
  obtain ⟨x, hx, e⟩ := i
  have : x⁻¹ * D.c ∈ v.D := Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul])
  obtain ⟨k, hk⟩ : ∃ k : L.toSubgroup, (k : 𝔾 p) = D.c * g * D.c⁻¹ := ⟨⟨_, hL.conj_mem g g.2⟩, rfl⟩
  lift x to L.toSubgroup using hx
  have := toTor_inertia (c := D.c) hv (g := x⁻¹ * k * x * g⁻¹) (by simpa [hk, mul_assoc] using Place.commutator_mem_I this hg)
  simp only [map_mul, map_inv, toTor_conj hk, inv_mul_cancel_comm] at this
  exact inv_eq_one.1 ((pow_eq_one_iff_left two_ne_zero).1 ((pow_two _).trans this))

theorem exists_univ (hL : IsFld D L) (hw : Lines D L w id) (h : C.Passes L χ' w) (ha : C.Anti L χ') (hZ : IsCStablePrimeSet D L Z)
    (sp : ∀ v ∈ Z, (v ∈ pPlaces p ∨ v.IsDeep L) ∧ ¬ Inert D L v) :
    ∃ S χ, Univ C L S χ ∧ Z ⊆ S ∧ C.Passes L χ w ∧ C.Dominates L (primesOf L (Set.range w)) χ χ' := by
  obtain ⟨S, d, ZS, ni, wS, -, dec, H⟩ := Ctx.exists_modulus hL hw (fun i g => not_inert hL.reached.le_K (.inr g) (hw.conj i)) h hZ
    fun v hv => ⟨(sp v hv).1, (sp v hv).2, fun i m => (sp v hv).2 (inert_prime hL m (hw.conj i))⟩
  have := Tor.zpFinite D.c d.level.1
  obtain ⟨j, χ, t⟩ := C.exists_taut ((Tor.ofCl L.toSubgroup D.c S).comp (toCl L.toSubgroup S))
  obtain ⟨h1, h2, h3⟩ := H S d.level (fun _ => .inl) _ (Tor.ofCl L.toSubgroup D.c S) j χ t (fun i g hg => by
      unfold cl; split_ifs with m
      exacts [toTor_inert hL (hw.conj i) (wS i) ⟨g, m⟩ hg, map_one _]) fun a _ an => by
    let b := a.comp (toCl L.toSubgroup S)
    have : IsAnticyclotomicChar L.toSubgroup D.c S fun g => (b g).toAdd := ⟨continuous_toAdd.comp b.continuous, by simp,
      fun v hv g hg => by simp [b, toCl_inertia hv hg], fun g k e => by
        have := an ha g g.2; rw [← e, cl_coe, cl_coe] at this; simp [b, this]⟩
    exact ⟨⟨QuotientGroup.lift (torKer L.toSubgroup D.c S) b.toMonoidHom fun g hg => mem_torKer.1 hg _ this,
      continuous_quot_lift _ b.continuous⟩, fun g hg => by rw [cl_of_mem (K := L.toSubgroup) hg]; rfl⟩
  exact ⟨S, χ, ⟨d, ni, dec, ⟨j, t⟩, fun v hv => h2 v (.inl hv)⟩, ZS, h1, h3⟩

theorem Univ.ident (U : Univ C L S χ) (h : C.Passes L χ w) (f : FreeInert D L L' w w' π) (un : UnramOutside L L' S) (r : C.Reg L' χ)
    {k : ℕ} (k1 : 1 ≤ k) (mu : ∀ g ∈ L', (p : ℤ_[p]) ^ k ∣ eps p g - 1) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W) (g : C.O →+* W) (M : Pair ι' W), (∀ a b, g a ∣ g b → a ∣ b) ∧
      (∀ e, IsSkew id (M e) ∧ Invariant L L' w' (M e)) ∧ ∀ (B : Type) [CommRing B] (q : W →+* B), (p : B) ^ k = 0 →
      (∀ e J, q (g (C.A L' χ w' e J)) = pminor ((M e).map q) J) ∧
      ∀ n, rk D L' < n → ∀ a b : Fin n → ι', (((diff M).map q).submatrix a b).det = 0 := by
  have := Tor.zpFinite D.c U.deep.level.1
  have := gauss_valuationRing C.X.toSliceRing (Tor L.toSubgroup D.c S)
  obtain ⟨j, t⟩ := U.taut
  obtain ⟨l, inj, loc, hl⟩ := exists_embed t
  have G := gal_real f.real
  have hK := r.reached.le_K
  let P := Iwasawa.push C.X.Λ ((Tor.ofCl L.toSubgroup D.c S).comp (Cl.map (L := L'.toSubgroup) f.real.le (subset_refl S)))
  have pt : C.IsPoint L' false S χ (j.comp P) := ⟨U.deep.level.mono f.real.le, U.deep.R_subset, by simp,
    t.small.imp fun R h => ⟨h.1, fun _ => h.2 _⟩, fun g hg => by
      refine Eq.trans ?_ (t.eq ⟨g, f.real.le hg⟩).symm
      rw [AlgHom.comp_apply, Iwasawa.push_of]
      exact congrArg (fun x => j (Iwasawa.of _ (Tor.ofCl _ _ _ x))) ((Cl.map_cl _ _ hg).trans (cl_of_mem _))⟩
  have nS (a) : w' a ∉ S := fun m => U.split _ m (f.inert a)
  have eq : l.comp ((algebraMap _ _).comp P.toRingHom) = (j.comp P).toRingHom := RingHom.ext fun _ => hl _
  have unit := r.isUnit pt fun v hv _ _ => by
    simpa using (h.reg.isChar'.moves_iff f.real.le (Ctx.isFin_one hK)).2 (U.moves v hv)
  have this (e) := kurihara_descends (θ := C.I.sys e false L' hK) (Q := fun a => C.mark L' (w' a)) (f := (algebraMap _ _).comp P.toRingHom) inj loc pt.level
    (Dn := fun J => j.comp P (C.I.Θ e false L' S) * C.A L' χ w' e J)
    (by rw [eq]; exact (r.isKurihara_iff pt f.above.upper (f.through h) nS e _).2 fun _ => rfl)
    fun a => by rw [← RingHom.comp_apply, eq]; exact (pt.line r.reached (nS a) (f.through h a) e).2
  choose E kurihara₂ hE using this
  have E0 (e) : l (E e ∅) = j.comp P (C.I.Θ e false L' S) := by rw [hE, r.A_empty, mul_one]
  obtain ⟨V, _, _, _, i, ii, im, M₀, M₁, H⟩ := C.I.ident L L' f.real hK f.fld f.fld' k k1 mu S U.deep U.split un U.dec ι' (fun a => C.mark L' (w' a))
    (fun a => ⟨Ctx.mark_isDeep hK (f.lines'.line a) (f.lines'.unram a), f.lines'.unram a, split_prime G (f.above.mem a) (f.free _)⟩)
    (fun a => by
      obtain ⟨q, g, hg, e⟩ := (f.lines'.line a).exists_probe_mem_prime_of_inert f.fld' (f.lines'.conj a)
      refine ⟨q, g, hg, e, ?_⟩
      rw [mark_smul (f.lines'.line a) (hK hg) (self_conj hg), e, ← C.frob_testPrime q]; rfl)
    f.above.upper (fun g hg a => by
      have m := mem_prime_trans (smul_mem_prime hg (w' a)) (f.above.mem a)
      obtain ⟨b, hb⟩ := f.above.surj _ _ m
      obtain ⟨x, hx, e⟩ := mem_prime_symm hb
      refine ⟨b, x, hx, ?_⟩
      rw [mark_smul (f.lines'.line a) (f.fld.reached.le_K hg) (G.conj_mem g hg),
        mark_smul (line_prime f.fld.reached.le_K m (f.lines.line _)) (hK hx) (self_conj hx), e])
    E kurihara₂ fun e => loc.1 _ (by rw [E0]; exact unit e)
  obtain ⟨W, _, _, _, g, m, hg, hm⟩ := amalgam l i ii (((local_hom_TFAE i).out 5 1).1 im)
  refine ⟨W, _, inferInstance, inferInstance, g, fun e => (cond e M₁ M₀).map m, hg, fun e => ⟨fun a b => ?_, fun x hx a b a' b' h1 h2 => ?_⟩, fun B _ q z => ?_⟩
  · refine (congrArg m ?_).trans (map_neg m _)
    cases e; exacts [H.alt.2 a b, H.alt'.2 a b]
  · obtain ⟨ρ, hρ, -⟩ := f.above.exists_action G
    have := H.inv (ρ ⟨x, hx⟩) ⟨x, hx, fun a => (hρ ⟨x, hx⟩ a _).1 rfl⟩ a b
    rw [(hρ ⟨x, hx⟩ _ _).2 h1, (hρ ⟨x, hx⟩ _ _).2 h2] at this
    cases e; exacts [congrArg m this.1, congrArg m this.2]
  have z' {y : V} (d : ((p ^ k : ℕ) : V) ∣ y) : q (m y) = 0 := by obtain ⟨y, rfl⟩ := d; simp [z]
  refine ⟨fun e J => ?_, fun n hn a b => ?_⟩
  · have := z' (y := i (E e J) - i (E e ∅) * pminor (cond e M₁ M₀) J) (by cases e; exacts [H.det J, H.det' J])
    rw [map_sub, map_mul, hm, hm, E0, hE, map_mul, ← mul_sub, map_mul, (((unit e).map g).map q).mul_right_eq_zero, map_sub, sub_eq_zero] at this
    rwa [principalMinor_map₂, principalMinor_map₂]
  · have := z' (H.minors n hn a b)
    rw [RingHom.map_det, RingHom.map_det] at this
    rw [diff_map m fun e => cond e M₁ M₀]; exact this

end Descent
end ArtinSoluble.G
