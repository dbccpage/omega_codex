import Gln.ArtinConjecture.AllFields.Assembly.StagewiseNullDefs
import Gln.ArtinConjecture.AllFields.Assembly.ConstantLimitField
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.Top
open ArtinSoluble IsLocalRing NumberField Filter Const
open ArtinAllFields.Cx (Af Pl part)
open ArtinSoluble.C.Zeta (pl)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ}

namespace Const
variable {R Λ K : Type} [CommRing R] [CommRing Λ] [Field K] [NumberField K]

theorem exists_terms {σ : Type} (V : σ → Prop) (w : σ → F.Prime) (i : σ → ℕ) (e : σ → ℤ) (hV : ∀ x, V x → (w x).place ∉ S ∧ IsUnit (e x : R))
    {T : MvPolynomial σ R} (hT : ∀ x ∈ T.vars, V x) : ∃ t : Terms S R, (∀ a ∈ t, ∀ v ∈ a.2, ∃ x, w x = v.1) ∧ ∀ {A : Type} [Ring A] (f : MvPolynomial σ R →+* A) c h,
      (∀ a, f (.C a) = c a) → (∀ x, V x → h (w x) (i x) = e x * f (.X x)) → t.eval c h = f T := by
  obtain ⟨q, rfl⟩ := T.exists_rename_eq_of_vars_subset_range (Subtype.val (p := V)) Subtype.val_injective fun x h => ⟨⟨x, hT x h⟩, rfl⟩
  clear hT
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨[(a, [])], by simp, fun f c h hc _ => by simp [Terms.eval, hc]⟩
  | add _ _ a b =>
    obtain ⟨s, s', a⟩ := a; obtain ⟨t, t', b⟩ := b
    exact ⟨s ++ t, List.forall_mem_append.2 ⟨s', t'⟩, fun f c h hc hh => by rw [map_add, map_add, ← a f c h hc hh, ← b f c h hc hh]; simp [Terms.eval]⟩
  | mul_X q x a =>
    obtain ⟨t, t', a⟩ := a
    obtain ⟨u, hu⟩ := (hV x x.2).2.exists_left_inv
    refine ⟨t.map fun b => (u * b.1, b.2 ++ [(⟨w x, (hV x x.2).1⟩, i x)]),
      List.forall_mem_map.2 fun b h => List.forall_mem_append.2 ⟨t' b h, List.forall_mem_singleton.2 ⟨x, rfl⟩⟩, fun f c h hc hh => ?_⟩
    have : MvPolynomial.rename Subtype.val (q * .X x) = .C u * MvPolynomial.rename Subtype.val q * ((e x : MvPolynomial σ R) * .X x.1) := by
      rw [mul_mul_mul_comm, ← map_intCast (MvPolynomial.C (σ := σ) (R := R)), ← map_mul, hu]; simp
    rw [this, map_mul, map_mul, map_mul, map_intCast, ← hh x x.2, ← a f c h hc hh, Terms.eval, Terms.eval, ← List.sum_map_mul_left,
      ← List.sum_map_mul_right]
    simp [Function.comp_def, ← hc, mul_assoc]

theorem exists_pow_le [IsLocalRing R] (ψ : R →+* Λ) (h : (Set.range ψ).Finite) : ∃ l : ℕ, maximalIdeal R ^ l ≤ RingHom.ker ψ :=
  have : Finite ψ.range := h.to_subtype
  have := Finite.of_equiv _ ψ.quotientKerEquivRange.symm.toEquiv
  have : IsArtinianRing (R ⧸ RingHom.ker ψ) := isArtinian_of_finite
  exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _

theorem padicInt_ringHom_ext_of_pow_eq_zero {l : ℕ} (h : (p : Λ) ^ l = 0) (f g : ℤ_[p] →+* Λ) (a) : f a = g a := by
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec l)
  rw [sub_eq_iff_eq_add.1 e]; simp [h]

theorem eps_deep [Algebra ℤ_[p] Λ] (X : Cx.Side p K) {l : ℕ} (h : (p : Λ) ^ l = 0) {v : Pl K} (d : p ^ l ∣ Ideal.absNorm v.asIdeal - 1) (a) :
    Cx.eps p .univ Λ (idele v a) = 1 := by
  obtain ⟨ζ, -, z⟩ := (Loc.IwahoriCompletions.isRes v).root (e := 1) (n := p ^ l) (by rwa [Loc.IwahoriCompletions.card_units, one_mul])
  have : (p : Λ) ^ l ∣ Cx.eps p {v} Λ (idele v a) - 1 := by apply X.dvd_eps; rintro _ rfl; exact ⟨ζ, IsPrimitiveRoot.coe_units_iff.2 z⟩
  rw [h, zero_dvd_iff, sub_eq_zero, Units.val_eq_one] at this
  rw [← localComponent_idele v a, idele_localComponent]
  simpa only [Cx.eps, MonoidHom.comp_apply, Cx.part_part, Set.univ_inter] using this

def fac (x : Pl K × Fin N) : ℤ := (-1) ^ (x.2.1 + 1) * Ideal.absNorm x.1.asIdeal ^ (x.2.1 + 1).choose 2

theorem isUnit_fac [Algebra ℤ_[p] Λ] (X : Cx.Side p K) {x : Pl K × Fin N} (h : x.1 ∉ Cx.wild p K) : IsUnit (fac x : Λ) := by
  have : (Cx.eps p .univ Λ (Cx.unif x.1) : Λ) * Ideal.absNorm x.1.asIdeal = 1 := by apply Cx.eps_unif; exacts [h, trivial, X.totallyComplex]
  push_cast [fac]
  exact (isUnit_neg_one.pow _).mul ((IsUnit.of_mul_eq_one_right _ this).pow _)

theorem hecke_eq [Algebra ℤ_[p] Λ] (X : Cx.Side p K) {T} (lev : Cx.IsLev p T) (δ : Fin N → (Af K)ˣ →* Λˣ) {x : Pl K × Fin N} (h : x.1 ∉ T) :
    Cx.hecke x.1 (x.2 + 1) (X.ord T δ .univ Λ) = fac x • Ch.Sys.map _ _ id (Cx.heckeT x.1 (x.2 + 1)) := by
  obtain ⟨u, hu⟩ := isUnit_fac X (Λ := Λ) (x := x) fun k => h (lev.wild k)
  have m : (X.ord T δ .univ Λ).IsMap (X.ord T δ .univ Λ) id id (Cx.heckeP x.1 (x.2 + 1)) := by
    apply Cx.Side.isMap_hecke; exacts [lev, h, fun _ _ _ _ => trivial]
  generalize X.ord T δ .univ Λ = Ψ at m
  have k (s) (f) (hf : f ∈ Ψ.sub s) : (u⁻¹.1 • Cx.hecke x.1 (x.2 + 1) Ψ) (Ψ.of s f) = Ψ.of (s.map id) (Cx.heckeT x.1 (x.2 + 1) f) := by
    by_cases e : s = []
    · simp [e]
    rw [LinearMap.smul_apply, Cx.hecke, m.map_of hf, ← (Ψ.isCo_of.lin _).smul _ _ (m.sub s e f hf)]
    exact congrArg _ (show _ • fac x • _ = _ by rw [← Int.cast_smul_eq_zsmul Λ, ← hu, smul_smul, u.inv_mul, one_smul])
  have ex : ∃ g : Module.End Λ Ψ.Ch, ∀ s, ∀ f ∈ Ψ.sub s, g (Ψ.of s f) = Ψ.of (s.map id) (Cx.heckeT x.1 (x.2 + 1) f) := ⟨_, k⟩
  have : ex.choose = u⁻¹.1 • Cx.hecke x.1 (x.2 + 1) Ψ := Ch.Sys.hom_ext fun s _ f hf => (ex.choose_spec s f hf).trans (k s f hf).symm
  rw [Ch.Sys.map, Ch.Sys.desc, dif_pos ex, this, ← Int.cast_smul_eq_zsmul Λ, ← hu, smul_smul, u.mul_inv, one_smul]
end Const

variable {K : IntermediateField ℚ Qb} [NumberField K] {Y O Z : Type} [CommRing Y] [CA.IsCNL Y] [Finite (ResidueField Y)] [Algebra ℤ_[p] Y]
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [CommRing Z]

set_option maxHeartbeats 800000 in
theorem exists_isNullAtAlmostAllStages (hK : F.K = .ofField p K) {R : Subalgebra ℤ_[p] Y} {r : R →ₐ[ℤ_[p]] O} (hr : IsSpec r) {c : Chr K N O}
    (hA : CompactOpen c.S c.A) (wild : Cx.wild p K ⊆ c.S) (J : Finset F.Prime) (hS : S.primes = c.S.image (prime F) ∪ J)
    (off : ∀ v ∉ c.S, (prime F v).place ∉ S) (j : Y →+* Z) (χ : S.Tor N →* Zˣ)
    (hχ : ∀ v ∈ c.S, ∀ i, ∃ χ₀ : (v.adicCompletion K)ˣ →* R, ∀ a ∈ c.A v,
      c.χ v i a = r (χ₀ a) * algebraMap ℤ_[p] O (Cx.eps p .univ ℤ_[p] (idele v a)) ^ i.rev.1 ∧
      χ (S.emb (if (prime F v).place ∈ E.P then i.rev else i) (recAt S v a)) = j (χ₀ a))
    (deep : ∀ w ∈ J, w.place.IsDeep F.G) (chart : ∀ w : J, ∃ η : Polynomial R, (∀ i, r (η.coeff i) = 0) ∧
      ∀ i, χ (S.emb i (S.loc w.1.place (Gal.tau w.1))) = 1 + η.eval₂ (j.comp R.val.toRingHom) (χ (S.emb i (S.loc w.1.place (Gal.frob w.1)))))
    {θ} {Θ : F.Prime → ℕ → R} (hθ : ∀ x : Pl K × Fin N, x.1 ∉ c.S → r (Θ (prime F x.1) (x.2 + 1)) = fac x * θ x) {k : ℕ}
    (abs : ∀ i ≥ k, c.Absent θ i) : ∃ (n : ℕ) (t : Terms S R), (∀ a ∈ t, ∀ w ∈ a.2, ∃ v : Pl K, prime F v = w.1) ∧ 0 < n ∧ (∃ y ≠ 0, t.eval id Θ = y ^ n) ∧
      IsNullAtAlmostAllStages χ t (fun y => (n * ∏ w : J, disc fun i => (χ (S.emb i (S.loc w.1.place (Gal.frob w.1))) : Z)) ^ n * j y)
        (k + N * (c.S.card + Fintype.card J) : ℕ) := by
  have JS (w : J) : w.1 ∈ S.primes := hS ▸ Finset.mem_union_right _ w.2
  obtain ⟨Q, hQ⟩ := exists_aux S hK J fun w h => ⟨JS ⟨w, h⟩, deep w h⟩
  choose η η0 chart using chart
  choose! χ₀ hχ using hχ
  obtain ⟨X₀⟩ : Nonempty (Cx.Side p K) := by clear * - hK; obtain ⟨m, rfl⟩ := (F.field_const hK).exists; exact ⟨F.side m⟩
  have un {x : Pl K × Fin N} (h : x.1 ∉ c.S) : IsUnit (fac x : R) := isUnit_fac X₀ fun k => h (wild k)
  have dp (b : ℕ) : ∀ᶠ m in NatHyperfilter, ∀ w, p ^ b ∣ Ideal.absNorm ((Q m).w w).asIdeal - 1 := eventually_all.2 fun w => by
    filter_upwards [F.field_const hK, (hQ w).1, w.1.deep_st (deep w w.2) b] with m e q h
    rw [q]; clear * - e h; subst e; exact h.symm.dvd'
  obtain ⟨n, T, n0, var, ne, null⟩ := exists_annihilator F.odd hr hA (χ₀ := fun v i => χ₀ v i *
      (algebraMap ℤ_[p] R).toMonoidHom.comp ((Units.coeHom _).comp ((Cx.eps p .univ ℤ_[p]).comp (idele v))) ^ i.rev.1)
    (fun v hv i a ha => by rw [(hχ v hv i a ha).1, ← r.commutes, ← map_pow, ← map_mul]; rfl)
    (θ := θ) (θ₀ := fun x => Ring.inverse (fac x : R) * Θ (prime F x.1) (x.2 + 1)) (fun x h => by
      rw [map_mul, hθ x h, ← map_intCast r, ← mul_assoc, ← map_mul, Ring.inverse_mul_cancel _ (un h), map_one, one_mul]) abs NatHyperfilter Q dp η η0
  obtain ⟨t, fix, ht⟩ := exists_terms (S := S) (· ∈ T.vars) (prime F ·.1) (·.2 + 1) fac (fun x h => ⟨off _ (var x h), un (var x h)⟩)
    (T := T ^ n) fun _ h => T.vars_pow n h
  refine ⟨n, t, fun a h w k => (fix a h w k).elim fun x e => ⟨x.1, e⟩, n0, ⟨_, ne, Eq.trans (ht _ _ _ (by simp) fun x h => ?_) (RingHom.map_pow _ _ _)⟩, fun Λ _ _ ψ a fin ex δ ch lim => ?_⟩
  · rw [MvPolynomial.eval_X, Ring.mul_inverse_cancel_left _ _ (un (var x h))]
  clear fix
  obtain ⟨l, hl⟩ := exists_pow_le (ψ.comp j) (fin.subset (Set.range_comp_subset_range j ψ))
  have chosenPlaceAbove₂ : (p : Λ) ^ l = 0 := by simpa using hl (Ideal.pow_mem_pow hr.p_mem l)
  obtain ⟨δK, hδ⟩ : ∃ δK : ℕ → Fin N → (Af K)ˣ →* Λˣ, ∀ m i x, δK m i x = δ i m (Const.cast K (F.field m) x) :=
    ⟨fun m i => MonoidHom.comp (N := (Af (F.field m))ˣ) (δ i m) (Const.cast K _), fun _ _ _ => rfl⟩
  have rd (x : ℕ → (Af K)ˣ) : ∀ᶠ m in NatHyperfilter, ∀ i, δK m i (x m) = ψ (χ (S.emb i (ideleSequenceArtinMap S K x))) := eventually_all.2 fun i => by
    simp only [hδ]; exact lim i fun m => Const.cast K (F.field m) (x m)
  suffices ∀ᶠ m in NatHyperfilter, ∀ (X : Cx.Side p K) V δ', δK m = δ' → (fun w : F.Prime => pl K (w.seq m)) '' S.primes = V → Cx.IsChar p V δ' →
      (∀ w ∈ S.primes, pl K (w.seq m) ∈ X.P ↔ w.place ∈ E.P) → IsNullOnChains (X.ord V δ' .univ Λ) (fun w => pl K (w.seq m)) t
      (fun y => ψ ((n * ∏ w : J, disc fun i => (χ (S.emb i (S.loc w.1.place (Gal.frob w.1))) : Z)) ^ n * j y))
      (k + N * (c.S.card + Fintype.card J) : ℕ) by
    filter_upwards [this, F.field_const hK, S.bijOn_st, S.primes.eventually_all.2 fun w _ => w.st_spec] with m h e b s
    clear * - h e b s hδ ch; subst e
    exact h (F.side m) (S.st m) (δ · m) (funext fun i => MonoidHom.ext fun x => by rw [hδ, cast_self]; rfl) b.image_eq (ch m)
      fun w h => (s w h).2.1
  have pw : ∀ᶠ m in NatHyperfilter, ∀ x i, δK m i x ^ p ^ a = 1 := Fld.eventually_forall fun x => (rd x).mono fun m h i => Units.ext (by
    rw [Units.val_pow_eq_pow_val, h, ex]; rfl)
  have fx := c.S.eventually_all.2 fun v hv => eventually_all.2 fun i => uniform v (hA v hv).1 (pow_pos (Fact.out : p.Prime).pos a)
    (f := fun m => (δK m i).comp (idele v)) (g := (Units.map ψ.toMonoidHom).comp (χ.comp ((S.emb i).toMonoidHom.comp (recAt S v))))
    (pw.mono fun m h _ => h _ i) fun a => (rd fun _ => idele v a).mono fun m h => Units.ext (h i)
  filter_upwards [null l, dp l, pw, fx, eventually_all.2 fun w => (hQ w).1, c.S.eventually_all.2 fun v _ => eventually_pl_prime_seq_eq hK v,
    T.vars.eventually_all.2 fun x _ => (eventually_pl_prime_seq_eq hK x.1).and (dp (Ideal.absNorm x.1.asIdeal)),
    eventually_all.2 fun w => rd fun m => idele _ ((Q m).ϖ w),
    eventually_all.2 fun w => rd fun m => idele _ ((Q m).τ w).1] with m null dp pw fx qw sv tv fr ta
  rintro X V _ rfl eV ch side
  obtain rfl : ((c.S ∪ Finset.univ.map (Q m).w : Finset _) : Set (Pl K)) = V := by
    rw [← eV, hS, Finset.coe_union, Finset.coe_union, Set.image_union, Finset.coe_image, Set.image_image, Set.image_congr sv, Set.image_id',
      Finset.coe_map, Finset.coe_univ, Set.image_univ, Set.image_eq_range]
    exact congrArg (_ ∪ Set.range ·) (funext qw)
  have val (v i u) : charsOf X (δK m) v i u = δK m (if v ∈ X.P then i.rev else i) (idele v u) * Cx.eps p .univ Λ (idele v u) ^ i.rev.1 := rfl
  have atQ (w i u) : charsOf X (δK m) ((Q m).w w) i u = δK m i (idele _ u) := by
    rw [val, eps_deep X chosenPlaceAbove₂ (dp w), if_neg, Units.val_one, one_pow, mul_one]
    rw [qw, side _ (JS w)]; exact fun h => (deep w w.2).1 ⟨p, E.P_subset h⟩
  simp only [fun w => (hQ w).2] at fr ta
  obtain ⟨b, hb, br⟩ := exists_bridge X ch
  obtain ⟨h, dg, e⟩ := br _ _ (null Λ (ψ.comp (j.comp R.val.toRingHom)) (charsOf X (δK m)) (fun _ h => hl h) (fun v hv i u hu => by
    have s := side (prime F v) (hS ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
    rw [sv v hv] at s
    rw [val, ← MonoidHom.comp_apply (δK m _), fx v hv _ u hu, if_congr s rfl rfl, MonoidHom.mul_apply, map_mul, MonoidHom.pow_apply, map_pow]
    exact congrArg₂ (· * · ^ _) (congrArg ψ (hχ v hv i u hu).2) (padicInt_ringHom_ext_of_pow_eq_zero chosenPlaceAbove₂ (algebraMap _ _) ((ψ.comp j).comp (algebraMap _ _)) _))
    fun w i => ⟨⟨a, MonoidHom.ext fun u => by rw [MonoidHom.pow_apply, atQ]; exact congrArg Units.val (pw _ i)⟩, by
      rw [atQ, atQ, ta, fr, chart, map_add, map_one, Polynomial.hom_eval₂]⟩)
  refine ⟨h, dg, fun y hy => Eq.trans (LinearMap.congr_fun ?_ y) (e y hy)⟩
  have := ht (b.toRingHom.comp (MvPolynomial.map (ψ.comp (j.comp R.val.toRingHom)))) (fun y => algebraMap Λ _ (ψ (j y)))
    (fun w i => Cx.hecke (pl K (w.seq m)) i _) (fun a => by rw [RingHom.comp_apply, MvPolynomial.map_C]; exact b.commutes _) fun x hx => by
      have o : x.1 ∉ c.S ∪ Finset.univ.map (Q m).w := Finset.notMem_union.2 ⟨var x hx, fun h => by
        obtain ⟨w, -, e⟩ := Finset.mem_map.1 h
        exact CompleteLocalCompactness.not_deep (p := p) x.1 (by have := (tv x hx).2 w; rwa [e] at this)⟩
      rw [RingHom.comp_apply, MvPolynomial.map_X, ← zsmul_eq_mul, (tv x hx).1, hecke_eq X ch.lev _ o, ← hb _ o]; rfl
  rw [mul_pow (MvPolynomial.C _), ← map_pow, ← map_pow, map_mul b]
  refine Eq.trans ?_ (congrArg₂ (· * ·) (b.commutes _).symm this)
  simp only [Terms.eval, ← List.sum_map_mul_left, ← mul_assoc, ← RingHom.map_mul (algebraMap Λ _), atQ, fr, disc, ψ.map_mul, ψ.map_pow,
    map_natCast ψ, map_prod ψ, ψ.map_sub]
end ArtinAllFields.Top
