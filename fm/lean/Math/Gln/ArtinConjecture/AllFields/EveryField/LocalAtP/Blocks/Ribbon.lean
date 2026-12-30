import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.ArtinianAlgebras
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.LocalBlocks₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open Smo (Der)
variable {O σ U U' Λ κ : Type} [CommRing O] [CommRing U] [CommRing U'] [CommRing Λ] [Algebra O U] [Algebra O U'] [Algebra O Λ] [Field κ]

def Split (z : U →ₐ[O] Λ) (J : Ideal U) (e : U →ₐ[O] U) : Prop := ∀ l, Smo.Fn z.toRingHom J l → (∀ r, e r ∈ J → l (e r) = 0) →
  ∃ u ≠ 0, ∃ d, Der z.toRingHom d ∧ (∀ r, d (e r) = 0) ∧ ∀ r ∈ J, d r = u * l r

theorem Split.retract {z : U →ₐ[O] Λ} {J : Ideal U} {e : U →ₐ[O] U} {J' e'} {a : U →ₐ[O] U'} {b : U' →ₐ[O] U} (h : Split (z.comp b) J' e') (la : J ≤ J'.comap a)
    (lb : J' ≤ J.comap b) (ba : ∀ r, r - b (a r) ∈ J) (ea : ∀ r, a (e r) = e' (a r)) (eb : ∀ r, b (e' r) = e (b r))
    (eJ : J ≤ J.comap e) : Split z J e := by
  intro l hl le
  obtain ⟨u, ne, d, hd, de, dl⟩ := h (fun r => l (b r)) (hl.comp b.toRingHom (fun _ => rfl) fun _ m => lb m)
    fun r m => by rw [eb]; exact le _ (eb r ▸ lb m)
  have zz (r) : z.toRingHom (b (a r)) = z.toRingHom r := (sub_eq_zero.1 ((map_sub ..).symm.trans (hl.le _ (ba r)))).symm
  have k : Der z.toRingHom fun r => l (r - b (a r)) := ⟨fun x y => by rw [map_add, map_add, add_sub_add_comm, hl.add _ (ba x) _ (ba y)], fun x y => by
    rw [← zz y, ← hl.mul _ _ (ba _), ← hl.mul _ _ (ba _), ← hl.add _ (J.mul_mem_left _ (ba _)) _ (J.mul_mem_left _ (ba _)), map_mul, map_mul]
    congr 1; ring⟩
  refine ⟨u, ne, fun r => 1 * d (a r) + u * l (r - b (a r)), (hd.comp a.toRingHom zz).lin k 1 u, fun r => ?_, fun r m => ?_⟩ <;> dsimp only
  · rw [ea, de, eb, ← map_sub, le _ (eJ (ba r))]; simp
  · rw [dl _ (la m), one_mul, ← mul_add, ← hl.add _ (lb (la m)) _ (ba r), add_sub_cancel]

open Ideal.Quotient in
theorem split_of [IsCNL O] [IsCNL Λ] [IsDomain Λ] {z : Ser O σ →ₐ[O] Λ} (loc : IsLocalHom z) {J J₀ : Ideal (Ser O σ)} {e : Ser O σ →ₐ[O] Ser O σ} [IsNoetherianRing (Ser O σ ⧸ J)]
    (h : SmoothAt (Algebra.ofId O _) ⊥ J (RingHom.ker z)) (h' : SmoothAt e J₀ J (RingHom.ker z)) : Split z J e := by
  intro l hl le
  have := h.cnl
  have := h'.cnl
  have q := h.prime
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top q.ne_top h.mem)
  have := Ideal.isPrime_map_quotientMk_of_isPrime h.mem
  let φ := lift J z.toRingHom fun _ m => h.mem m
  have : IsLocalHom φ := ⟨mk_surjective.forall.2 fun a u => (loc.1 a u).map _⟩
  have ne : ∀ u ∉ (RingHom.ker z).map (mk J), φ u ≠ 0 := mk_surjective.forall.2 fun a m e => m (Ideal.mem_map_of_mem _ e)
  obtain ⟨u, hu, st⟩ := Smo.strong h.jac
  obtain ⟨u', hu', st'⟩ := Smo.strong h'.jac
  have lm := IsLocalHom.of_surjective (mk J) mk_surjective
  obtain ⟨n, π, s, c⟩ := Smo.exists_pres (algebraMap O (_ ⧸ J))
    (mk_surjective.forall.2 fun r => ⟨Ser.const O r, fun u => Ser.sub_const_mem_max r (lm.1 _ u)⟩)
  choose x hx using fun i => mk_surjective (π (.X i))
  obtain ⟨E, hE⟩ := Ser.exists_equiv (O := O) (σ := Fin n)
  obtain ⟨m, hm⟩ : ∃ m : Smo.PS n O →ₐ[O] Ser O σ, ∀ i, m (.X i) = x i := ⟨(Ser.ev O x).comp E.symm.toAlgHom, fun i => by
    simpa [← hE] using Ser.ev_X (O := O) (a := x) (fun i u => Smo.X_mem s i (hx i ▸ u.map _)) i⟩
  have mc (a) : m (.C a) = algebraMap O _ a := m.commutes a
  obtain rfl : π = (mk J).comp m.toRingHom := RingHom.ext (Smo.ps_ext _ _ (Smo.X_mem s) (by simp [c, mc]) (by simp [hm, hx]))
  have l0 : l 0 = 0 := hl.ker.zero_mem.2
  open Smo in
  obtain ⟨d₀, h₀, -, e₀⟩ := st φ (mk ⊥) MvPowerSeries.C _ mk_surjective s c Der.zero
    (hl.comp m.toRingHom (fun _ => rfl) fun _ k => eq_zero_iff_mem.1 k) fun a k => by
      obtain rfl : a = 0 := eq_zero_iff_mem.1 k
      simp [l0]
  obtain ⟨d, hd, -, dl⟩ := Smo.glue (φ := z.toRingHom) m.toRingHom (fun r => (s (mk J r)).imp fun _ k => Ideal.Quotient.eq.1 k.symm) h₀ (hl.smul (φ u))
    fun x k => e₀ x (eq_zero_iff_mem.2 k)
  let f := Ideal.quotientMap J e.toRingHom h'.le
  obtain ⟨δ, hδ, eδ⟩ := Der.desc (φ := φ.comp f) (hd.comp (ψ := (z.comp e).toRingHom) e.toRingHom fun _ => rfl) (mk J₀) mk_surjective (fun _ => rfl)
    fun r k => have m := h'.le (eq_zero_iff_mem.1 k); (dl _ m).trans (by rw [le r m, mul_zero])
  obtain ⟨t, ht, et, -⟩ := st' φ (.id _) f (.id _) surjective_id surjective_id (fun _ => rfl) (l := fun _ => 0) hδ ⟨by simp, by simp, by simp⟩
    (by rintro a (rfl : a = 0); simpa using hδ.add 0 0)
  have t0 : t 0 = 0 := by simpa using ht.add 0 0
  refine ⟨_, mul_ne_zero (ne _ hu') (ne _ hu), _, hd.lin (ht.comp (mk J) fun _ => rfl) (φ u') (-1), fun r => ?_, fun r m => ?_⟩
  · have : t (mk J (e r)) = φ u' * d (e r) := (et (mk J₀ r)).trans (congrArg _ (eδ r))
    simp [this]
  · simp [eq_zero_iff_mem.2 m, t0, dl r m, mul_assoc]

theorem exists_dual [IsDomain Λ] (M : Type) [AddCommGroup M] [Module Λ M] [Module.Finite Λ M] :
    ∃ c ≠ (0 : Λ), ∃ (ι : Type) (_ : Fintype ι) (v : ι → M) (l : ι → M →ₗ[Λ] Λ), ∀ m, c • m = ∑ j, l j m • v j := by
  classical
  obtain ⟨n, g, sp⟩ := Module.Finite.exists_fin (R := Λ) (M := M)
  obtain ⟨s, li, mx⟩ := exists_maximal_linearIndepOn Λ g
  let N := Submodule.span Λ (.range fun i : s => g i)
  have ex (i) : ∃ a ≠ (0 : Λ), a • g i ∈ N := by
    by_cases m : i ∈ s
    · exact ⟨1, one_ne_zero, N.smul_mem _ (Submodule.subset_span ⟨⟨i, m⟩, rfl⟩)⟩
    · simpa only [Set.image_eq_range] using mx i m
  choose a ne mem using ex
  have le : ⊤ ≤ N.comap (LinearMap.lsmul Λ M (∏ i, a i)) := by
    rw [← sp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show (∏ i, a i) • g i ∈ N
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]; exact N.smul_mem _ (mem i)
  let B := Module.Basis.span li
  let f := LinearMap.codRestrict N (LinearMap.lsmul Λ M (∏ i, a i)) fun m => le trivial
  refine ⟨∏ i, a i, Finset.prod_ne_zero_iff.2 fun i _ => ne i, s, inferInstance, fun j => B j, fun j => B.coord j ∘ₗ f, fun m => ?_⟩
  exact (congrArg N.subtype (B.sum_repr (f m))).symm.trans (map_sum ..)

structure SocleIdeal {R : ArtinLocalAlgebra κ} (K : Ideal R) : Prop where
  r : ∀ a ∈ K, R.r a = 0
  mul : ∀ s, ∀ a ∈ K, s * a = R.r s • a

theorem SocleIdeal.of {R : ArtinLocalAlgebra κ} {ϑ : R} (r : R.r ϑ = 0) (h : ∀ s, s * ϑ = R.r s • ϑ) : SocleIdeal (.span {ϑ}) := by
  refine ⟨fun a m => ?_, fun s a m => ?_⟩ <;> obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 m
  · simp [r]
  · rw [← mul_assoc, h, smul_mul_assoc]

theorem SocleIdeal.ne_top {R : ArtinLocalAlgebra κ} {K : Ideal R} (h : SocleIdeal K) : K ≠ ⊤ := fun e => by simpa using h.r 1 (e ▸ trivial)

@[elab_as_elim] theorem artinian_small_extension_induction {P : ArtinLocalAlgebra κ → Prop} (zero : ∀ R : ArtinLocalAlgebra κ, Injective R.r → P R)
    (step : ∀ (R R' : ArtinLocalAlgebra κ) (f : R →ₐ[κ] R') (ϑ : R), ϑ ≠ 0 → SocleIdeal (.span {ϑ}) → Surjective f → (∀ a, f a = 0 ↔ a ∈ Ideal.span {ϑ}) → P R' → P R) (R) : P R := by
  induction R using (measure fun R : ArtinLocalAlgebra κ => Module.finrank κ R).wf.induction with | _ R ih => ?_
  by_cases h : ∀ a, R.r a = 0 → a = 0
  · exact zero R ((injective_iff_map_eq_zero _).2 h)
  push Not at h
  have := IsArtinianRing.of_finite κ R
  obtain ⟨ϑ, ⟨r, ne⟩, min⟩ := (InvImage.wf (fun a : R => Ideal.span {a}) wellFounded_lt).has_min {a | R.r a = 0 ∧ a ≠ 0} h
  have k (s) (h : R.r s = 0) : s * ϑ = 0 := by_contra fun n => min (s * ϑ) ⟨by simp [r], n⟩ <|
    lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_left ..)) fun l => by
      obtain ⟨c, e⟩ := Ideal.span_singleton_le_span_singleton.1 l
      exact ne ((Form.nil_of_r (a := s * c) (by simp [h])).isUnit_one_sub.mul_right_eq_zero.1 (by linear_combination e))
  have so := SocleIdeal.of r fun s => by
    rw [Algebra.smul_def, ← sub_eq_zero, ← sub_mul]; exact k _ (by simp)
  obtain ⟨R', f, s, ker⟩ := Form.exists_quot R _ so.ne_top
  refine step R R' f ϑ ne so s ker (ih R' (lt_of_le_of_ne (f.toLinearMap.finrank_le_finrank_of_surjective s) fun e => ne ?_))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm (f := f.toLinearMap)).2 s
    (((ker _).2 (Ideal.subset_span rfl)).trans (map_zero _).symm)

variable {E : Scal O} {R R' : ArtinLocalAlgebra E.κ} {K : Ideal R} {I J : Ideal U} {e : U →ₐ[O] U} {w : U} {m : ℕ}

theorem unit_f (x : Tay E U R) {u} (h : x.pt u ≠ 0) : IsUnit (x.f u) := Lat.unit_iff_r.2 (by simpa [x.res] using h)
theorem pt_zero (x : Tay E U R) {u} (h : R.r (x.f u) = 0) : x.pt u = 0 := by simpa [x.res] using h
theorem ker_le (x : Tay E U R) : x.ker ≤ x.prime := fun _ (h : _ = 0) => pt_zero x (by simp [show x.f _ = 0 from h])

theorem sat_le_ker (x : Tay E U R) (l : I ≤ x.ker) : sat I x.prime ≤ x.ker :=
  Ideal.span_le.2 fun _ ⟨_, hu, m⟩ => (unit_f x hu).mul_right_eq_zero.1 ((map_mul ..).symm.trans (l m))

theorem SocleIdeal.act (s : SocleIdeal K) (x : Tay E U R) (a) {k} (m : k ∈ K) : x.f a * k = x.pt a • k := by rw [s.mul _ _ m, x.res]; rfl

theorem Split.move {x : Tay E U R} (h : Split x.pt J e) (s : SocleIdeal K) (le : J ≤ x.prime) (L : U → R) {M : Submodule E.Λ R} (fg : M.FG)
    (mem : ∀ r ∈ J, L r ∈ M ∧ L r ∈ K) (add : ∀ a ∈ J, ∀ b ∈ J, L (a + b) = L a + L b) (mul : ∀ a, ∀ b ∈ J, L (a * b) = x.pt a • L b)
    (ze : ∀ r, e r ∈ J → L (e r) = 0) (γ : R) :
    ∃ y : Tay E U R, y.pt = x.pt ∧ (∀ r, y.f r - x.f r ∈ K) ∧ (∀ r, y.f (e r) = x.f (e r)) ∧ ∀ r ∈ J, y.f r = x.f r + γ * L r := by
  classical
  let N := M ⊓ K.restrictScalars E.Λ
  have : Module.Finite E.Λ N := .of_fg (fg.of_le inf_le_left)
  obtain ⟨c, c0, ι, _, v, l, H⟩ := exists_dual (Λ := E.Λ) N
  obtain ⟨L', hL⟩ : ∃ L' : U → N, ∀ r ∈ J, (L' r).1 = L r := ⟨fun r => if m : r ∈ J then ⟨_, mem r m⟩ else 0, fun r m => by simp [m]⟩
  choose u ne d hd de dl using fun j => h (fun r => l j (L' r))
    ⟨fun a ha b hb => by rw [← map_add]; exact congrArg _ (Subtype.ext (by simp [hL, ha, hb, J.add_mem, add])),
      fun a b hb => by rw [← smul_eq_mul _ (l j _), ← map_smul]; exact congrArg _ (Subtype.ext (by simp [hL, hb, J.mul_mem_left, mul])), fun _ m => le m⟩
    fun r m => by rw [show L' (e r) = 0 from Subtype.ext ((hL _ m).trans (ze r m)), map_zero]
  let k j : R := γ * (algebraMap _ E.κ (c * u j))⁻¹ • (v j).1
  obtain ⟨T, hT⟩ : ∃ T : U → R, ∀ r, T r = ∑ j, d j r • k j := ⟨_, fun _ => rfl⟩
  have TK (r) : T r ∈ K := hT r ▸ K.sum_mem fun j _ => K.smul_of_tower_mem _ (K.mul_mem_left _ (K.smul_of_tower_mem _ (v j).2.2))
  have Te (r) : T (e r) = 0 := by simp [hT, de]
  have Ta (a b) : T (a + b) = T a + T b := by simp only [hT, (hd _).add, add_smul, Finset.sum_add_distrib]
  have Tm (a b) : T (a * b) = x.f a * T b + x.f b * T a := by
    rw [s.act x _ (TK _), s.act x _ (TK _)]
    simp only [hT, (hd _).mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]; rfl
  obtain ⟨M₀, f₀, m₀⟩ := x.fin
  let f : U →ₐ[O] R := { toFun r := x.f r + T r
                         map_one' := by simpa using Te 1
                         map_zero' := by simpa using Te 0
                         map_add' a b := by rw [Ta, map_add]; ring
                         map_mul' a b := by
                           have : T a * T b = 0 := by rw [s.mul _ _ (TK b), s.r _ (TK a), zero_smul]
                           rw [Tm, map_mul]; linear_combination -this
                         commutes' a := by simpa using Te (algebraMap O U a) }
  have hf (r) : f r = x.f r + T r := rfl
  refine ⟨⟨f, x.pt, fun a => by simp [hf, s.r _ (TK a), x.res], _, f₀.sup (Submodule.fg_span (Set.finite_range k)), fun a =>
    Submodule.add_mem_sup (m₀ a) ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (hT a).symm⟩)⟩, rfl, by simp [hf, TK], by simp [hf, Te],
    fun r m => congrArg (x.f r + ·) ?_⟩
  have c1 : algebraMap _ E.κ c ≠ 0 := by simpa
  have : L r = (algebraMap _ E.κ c)⁻¹ • ∑ j, algebraMap _ E.κ (l j (L' r)) • (v j).1 := by
    rw [eq_inv_smul_iff₀ c1, ← hL r m]; exact (congrArg N.subtype (H (L' r))).trans (map_sum ..)
  rw [this, hT, Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : algebraMap _ E.κ (u j) ≠ 0 := by simpa using ne j
  rw [← algebraMap_smul E.κ (d j r), dl j r m]
  simp only [k, mul_smul_comm, smul_smul, map_mul]
  congr 1; field_simp

def eqIdeal (s : SocleIdeal K) {x y : Tay E U R} (h : ∀ r, y.f r - x.f r ∈ K) : Ideal U where
  carrier := {r | x.pt r = 0 ∧ y.f r = x.f r}
  zero_mem' := by simp
  add_mem' a b := by simp [a.1, a.2, b.1, b.2]
  smul_mem' c r a := ⟨by simp [a.1], by
    have := s.act x r (h c)
    rw [a.1, zero_smul] at this
    rw [smul_eq_mul, map_mul, map_mul, a.2]; linear_combination this⟩

theorem sat_eqIdeal (s : SocleIdeal K) {x y : Tay E U R} (h : ∀ r, y.f r - x.f r ∈ K) (l : J ≤ eqIdeal s h) : sat J x.prime ≤ eqIdeal s h := by
  refine Ideal.span_le.2 fun r ⟨u, hu, m⟩ => ?_
  obtain ⟨a, b⟩ := l m
  simp only [map_mul] at a b
  have z := (mul_eq_zero.1 a).resolve_left hu
  have k := s.act x r (h u)
  have k' := s.mul (y.f r - x.f r) _ (h u)
  rw [z, zero_smul] at k
  rw [s.r _ (h r), zero_smul] at k'
  exact ⟨z, (unit_f x hu).mul_left_cancel (by linear_combination b - k - k')⟩

variable (I J w m) in
structure IsFlatRibbon (u : U) : Prop where
  mem : w ∈ J
  le : ∀ r ∈ I, u * r ∈ J
  ge : ∀ r ∈ J, u * r ∈ Ideal.span {w} ⊔ I
  flat : ∀ r, w * r ∈ I → u * r ∈ Ideal.span {w ^ m} ⊔ I

theorem IsFlatRibbon.step {u} (rb : IsFlatRibbon I J w m u) {x : Tay E U R} (hu : x.pt u ≠ 0) (h : Split x.pt J e) (s : SocleIdeal K) (le : J ≤ x.prime)
    (mem : ∀ r ∈ I, x.f r ∈ K) (nil : x.f w ^ (m + 1) = 0) (ze : ∀ r, e r ∈ J → e r ∈ I ∧ x.f (e r) = 0) :
    ∃ y : Tay E U R, y.pt = x.pt ∧ (∀ r, y.f r - x.f r ∈ K) ∧ (∀ r, y.f (e r) = x.f (e r)) ∧ y.f w = x.f w ∧ I ≤ y.ker := by
  have un := unit_f x hu
  have kill {a k} (z : x.pt a = 0) (m : k ∈ K) : x.f a * k = 0 := by rw [s.act x a m, z, zero_smul]
  have fl (r) (h : w * r ∈ I) : x.f (w * r) = 0 := by
    obtain ⟨a, i, m, e⟩ := Ideal.mem_span_singleton_sup.1 (rb.flat r h)
    have := congrArg x.f e
    simp only [map_mul, map_add, map_pow] at this ⊢
    exact un.mul_right_eq_zero.1 (by linear_combination -x.f w * this + x.f a * nil + kill (le rb.mem) (mem i m))
  choose! c i mi eq using fun r m => Ideal.mem_span_singleton_sup.1 (rb.ge r m)
  have key {r} (m : r ∈ J) (a) {j} (mj : j ∈ I) (e : a * w + j = u * r) : x.f (i r) = x.f j := by
    have : i r - j = w * (a - c r) := by linear_combination eq r m - e
    rw [← sub_eq_zero, ← map_sub, this, fl _ (this ▸ I.sub_mem (mi r m) mj)]
  obtain ⟨M, fg, bd⟩ := x.fin
  obtain ⟨γ, inv⟩ := un.exists_left_inv
  obtain ⟨y, pt, sub, ee, H⟩ := h.move s le (fun r => x.f (i r)) fg (fun r m => ⟨bd _, mem _ (mi r m)⟩)
    (fun a ha b hb => by rw [key (J.add_mem ha hb) (c a + c b) (I.add_mem (mi a ha) (mi b hb)) (by linear_combination eq a ha + eq b hb), map_add])
    (fun a b hb => by
      rw [key (J.mul_mem_left a hb) (a * c b) (I.mul_mem_left a (mi b hb)) (by linear_combination a * eq b hb), map_mul, s.act x _ (mem _ (mi b hb))])
    (fun r m => by rw [key m 0 (I.mul_mem_left u (ze r m).1) (by ring), map_mul, (ze r m).2, mul_zero]) (-γ)
  refine ⟨y, pt, sub, ee, by simp [H w rb.mem, key rb.mem u I.zero_mem (by ring)], fun r m => (unit_f y (pt ▸ hu)).mul_right_eq_zero.1 ?_⟩
  have := H _ (rb.le r m)
  simp only [key (rb.le r m) 0 (I.mul_mem_left (u * u) m) (by ring), map_mul] at this
  linear_combination this - x.f u * x.f r * inv

theorem exists_lift_agreeing_on_variables [IsCNL O] (x : Tay E (Ser O σ) R) (y : Tay E (Ser O σ) R') (l : IsLocalHom x.pt) (pt : y.pt = x.pt) {f : R →ₐ[E.κ] R'} (s : Surjective f) :
    ∃ z : Tay E _ R, z.map f = y ∧ ∀ i, y.f (Ser.X O i) = f (x.f (Ser.X O i)) → z.f (Ser.X O i) = x.f (Ser.X O i) := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 s)
  have fg (a) : f (g a) = a := LinearMap.congr_fun hg a
  obtain ⟨M₁, f₁, m₁⟩ := x.fin
  obtain ⟨M₂, f₂, m₂⟩ := y.fin
  obtain ⟨M₃, f₃, m₃⟩ := (x.map f).fin
  obtain ⟨z, ⟨e, X⟩, -⟩ := Tay.existsUnique (R := R) x.pt (a := fun i => x.f (Ser.X O i) + g (y.f (Ser.X O i) - f (x.f (Ser.X O i))))
    (fun i => by rw [← Lat.r_map f, map_add, fg, add_sub_cancel, y.res, pt])
    ((f₁.sup ((f₂.sup f₃).map (g.restrictScalars E.Λ))).of_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
      Submodule.add_mem_sup (m₁ _) ⟨_, Submodule.sub_mem_sup (m₂ _) (m₃ _), rfl⟩)))
  exact ⟨z, RealPair.jet_ext (show IsLocalHom z.pt from e ▸ l) fun i => show f (z.f _) = _ by simp [X, fg], fun i h => by simp [X, h]⟩

theorem unif {𝔭 : Ideal U} (q : 𝔭.IsPrime) (n : IsNoetherianRing (U ⧸ I)) (l : I ≤ J) : ∃ u ∉ 𝔭, ∀ r ∈ sat J 𝔭, u * r ∈ J := by
  let F (u : U) : Ideal (U ⧸ I) := Ideal.map (Ideal.Quotient.mk I) (Submodule.comap (LinearMap.mulLeft U u) J)
  obtain ⟨_, ⟨u, hu, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 n (F '' 𝔭ᶜ) ⟨_, 1, q.one_notMem, rfl⟩
  refine ⟨u, hu, fun r m => ?_⟩
  obtain ⟨v, hv, m⟩ := (mem_sat q).1 m
  have : F u = F (u * v) := eq_of_le_of_not_lt (Ideal.map_mono fun a (h : u * a ∈ J) =>
    show u * v * a ∈ J by rw [mul_right_comm]; exact J.mul_mem_right _ h) (mx _ ⟨_, q.mul_notMem hu hv, rfl⟩)
  exact (Ideal.mem_quotient_iff_mem (J := Submodule.comap (LinearMap.mulLeft U u) J) fun a h => J.mul_mem_left u (l h)).1
    (this.ge (Ideal.mem_map_of_mem _ (show u * v * r ∈ J by rw [mul_assoc]; exact J.mul_mem_left _ m)))

theorem exists_notMem_and_ribbon {𝔭 I₀ : Ideal U} (q : 𝔭.IsPrime) (n : IsNoetherianRing (U ⧸ I₀)) (l : I₀ ≤ I) (l' : I₀ ≤ J) (mem : w ∈ J) (le : I ≤ sat J 𝔭)
    (ge : J ≤ sat (.span {w} ⊔ I) 𝔭) (flat : ∀ r, w * r ∈ I → r ∈ sat (.span {w ^ m} ⊔ I) 𝔭) : ∃ u ∉ 𝔭, IsFlatRibbon I J w m u := by
  obtain ⟨a, ha, A⟩ := unif q n l'
  obtain ⟨b, hb, B⟩ := unif q n (le_sup_of_le_right (a := .span {w}) l)
  obtain ⟨c, hc, C⟩ := unif q n (le_sup_of_le_right (a := .span {w ^ m}) l)
  exact ⟨_, q.mul_notMem (q.mul_notMem ha hb) hc, mem, fun r m => Ideal.mem_of_dvd _ ⟨b * c, by ring⟩ (A r (le m)),
    fun r m => Ideal.mem_of_dvd _ ⟨a * c, by ring⟩ (B r (ge m)), fun r m => Ideal.mem_of_dvd _ ⟨a * b, by ring⟩ (C r (flat r m))⟩

end ArtinAllFields.EF.LocalAtP.LocalBlocks₂
