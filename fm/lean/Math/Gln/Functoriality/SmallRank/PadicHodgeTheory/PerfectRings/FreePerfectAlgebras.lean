import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Stalks
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Statement
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
import Gln.Functoriality.SmallRank.Schemes.TopForms.EtaleCharts
section

open CategoryTheory Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace Q
theorem p0 {R : Type*} [CommRing R] (s : Fl p →+* R) : (p : R) = 0 := by
  rw [← map_natCast s, CharP.cast_eq_zero, map_zero]
def frobeniusOfCastEqZero {R : Type*} [CommRing R] (h : (p : R) = 0) : R →+* R where
  toFun x := x ^ p
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' x y := by
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) x y
    rw [e, h]; ring
theorem pow_bij (B : Pf p) (n : ℕ) : Function.Bijective fun x : B.T => x ^ p ^ n := by
  induction n with
  | zero => simp only [pow_zero, pow_one]; exact Function.bijective_id
  | succ n ih => simpa [pow_succ, pow_mul, Function.comp_def] using B.perf.comp ih
theorem eq_zero (B : Pf p) {x : B.T} {n : ℕ} (h : x ^ n = 0) : x = 0 :=
  (pow_bij B n).1 (by
    have := (Nat.lt_pow_self (n := n) (Fact.out : p.Prime).one_lt)
    simp only
    rw [pow_eq_zero_of_le this.le h, zero_pow (by omega)])
theorem hom_ext {B C : Pf p} {f g : B ⟶ C} (h : ∀ x, f.f x = g.f x) : f = g :=
  Pf.Hom.ext (RingHom.ext h)
theorem hom_s {B C : Pf p} (f : B ⟶ C) (x : Fl p) : f.f (B.s x) = C.s x :=
  RingHom.congr_fun f.hs x
abbrev ofP (T : Type) [CommRing T] (s : Fl p →+* T) (h : Function.Bijective fun x : T => x ^ p) :
    Pf p := ⟨T, s, h, _, rfl⟩
def quo (B : Pf p) (I : Ideal B.T) (hI : I.IsRadical) : Pf p :=
  ofP (B.T ⧸ I) ((Ideal.Quotient.mk I).comp B.s) (by
    have h : (p : B.T ⧸ I) = 0 := p0 ((Ideal.Quotient.mk I).comp B.s)
    have := (isRadical_iff_quotient_reduced I).1 hI
    refine ⟨(injective_iff_map_eq_zero (frobeniusOfCastEqZero h)).2 fun _ e => IsReduced.eq_zero _ ⟨_, e⟩, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I (B.frob.symm x), by
      change Ideal.Quotient.mk I _ ^ p = _
      rw [← map_pow]; exact congrArg _ (B.frob.apply_symm_apply x)⟩)
def toQuo (B : Pf p) (I : Ideal B.T) (hI : I.IsRadical) : B ⟶ quo B I hI := ⟨Ideal.Quotient.mk I, rfl⟩
structure Fr (B : Pf p) (σ : Type) where
  Y : Pf p
  u : B ⟶ Y
  X : σ → Y.T
  lift : ∀ (C : Pf p) (b : B ⟶ C) (v : σ → C.T), ∃ c : Y ⟶ C, u ≫ c = b ∧ ∀ i, c.f (X i) = v i
  ext : ∀ (C : Pf p) (c c' : Y ⟶ C), u ≫ c = u ≫ c' → (∀ i, c.f (X i) = c'.f (X i)) → c = c'
theorem perf_ex (B : Pf p) {S : Type} [CommRing S] (j : B.T →+* S) :
    ∃ (Y : Pf p) (i : S →+* Y.T) (u : B ⟶ Y), u.f = i.comp j ∧ (∀ y, ∃ n x, i x = y ^ p ^ n) ∧
      ∀ (C : Pf p) (g : S →+* C.T), ∃ c : Y.T →+* C.T, c.comp i = g := by
  cases subsingleton_or_nontrivial S
  · refine ⟨ofP S (j.comp B.s) ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨x, Subsingleton.elim _ _⟩⟩,
      RingHom.id _, ⟨j, rfl⟩, rfl, fun y => ⟨0, y, by simp⟩, fun C g => ⟨g, rfl⟩⟩
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (p0 (j.comp B.s))
  let i := PerfectClosure.of S p
  refine ⟨ofP (PerfectClosure S p) ((i.comp j).comp B.s) (frobeniusEquiv _ p).bijective, i,
    ⟨i.comp j, rfl⟩, rfl, fun y => ?_, fun C g => ?_⟩
  · obtain ⟨n, x, e⟩ := IsPRadical.pow_mem i p y
    exact ⟨n, x, e⟩
  cases subsingleton_or_nontrivial C.T
  · exact ⟨⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, rfl,
      fun _ _ => Subsingleton.elim _ _⟩, RingHom.ext fun _ => Subsingleton.elim _ _⟩
  have : CharP C.T p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (p0 C.s)
  have : PerfectRing C.T p := ⟨C.perf⟩
  exact ⟨PerfectRing.lift i g p, PerfectRing.lift_comp _ _ _⟩
theorem fr_ex (B : Pf p) (σ : Type) : Nonempty (Fr B σ) := by
  obtain ⟨Y, i, u, hu, h1, h2⟩ := perf_ex B (MvPolynomial.C (σ := σ) (R := B.T))
  refine ⟨⟨Y, u, fun k => i (MvPolynomial.X k), fun C b v => ?_, fun C c c' e e' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := h2 C (MvPolynomial.eval₂Hom b.f v)
    have hc' : ∀ x, c (i x) = MvPolynomial.eval₂Hom b.f v x := fun x => RingHom.congr_fun hc x
    have hb : c.comp u.f = b.f := RingHom.ext fun x => by
      rw [hu]; change c (i (MvPolynomial.C x)) = _; rw [hc']; simp
    exact ⟨⟨c, by rw [← u.hs, ← RingHom.comp_assoc, hb, b.hs]⟩, Pf.Hom.ext hb,
      fun k => (hc' _).trans (by simp)⟩
  · have hi : c.f.comp i = c'.f.comp i := MvPolynomial.ringHom_ext (fun a => by
      have : c.f (u.f a) = c'.f (u.f a) := RingHom.congr_fun (congrArg Pf.Hom.f e) a
      rw [hu] at this; exact this) e'
    refine hom_ext fun y => ?_
    obtain ⟨n, x, hx⟩ := h1 y
    refine (pow_bij C n).1 ?_
    change c.f y ^ p ^ n = c'.f y ^ p ^ n
    rw [← map_pow, ← map_pow, ← hx]
    exact RingHom.congr_fun hi x
def sat {T : Type} [CommRing T] (I : Ideal T) (t : T) : Ideal T where
  carrier := {x | ∃ k : ℕ, t ^ k * x ∈ I}
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [mul_add, pow_add]
    have h1 := I.mul_mem_left (t ^ l) hk
    have h2 := I.mul_mem_left (t ^ k) hl
    exact I.add_mem (by convert h1 using 1; ring) (by convert h2 using 1; ring)
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c a ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := I.mul_mem_left c hk
    simpa [smul_eq_mul, mul_left_comm] using this
theorem mem_sat {T : Type} [CommRing T] {I : Ideal T} {t x : T} : x ∈ sat I t ↔ ∃ k : ℕ, t ^ k * x ∈ I := Iff.rfl
theorem sat_rad {T : Type} [CommRing T] {I : Ideal T} (h : I.IsRadical) (t : T) : (sat I t).IsRadical := by
  rintro x ⟨n, k, hk⟩
  refine ⟨k, h ⟨n + 1, ?_⟩⟩
  have := I.mul_mem_left (t ^ (k * n) * x) hk
  convert this using 1
  rw [mul_pow, ← pow_mul, pow_succ x, mul_add, pow_add]; ring
theorem xi_inj (c : PerfectTestObject p) {w : WittVector p c.T} (h : (p - c.tm c.t) * w = 0) : w = 0 := by
  have tf : ∀ x, c.t * x = 0 → x = 0 := c.tp.td.1
  have key : ∀ n : ℕ, (p : WittVector p c.T) ^ n ∣ w := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨v, rfl⟩ := ih
      have hv : (p - c.tm c.t) * v = 0 := by
        have hp : ∀ (n : ℕ) (x : WittVector p c.T), (p : WittVector p c.T) ^ n * x = 0 → x = 0 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih => exact fun x hx => c.wittVector_eq_zero_of_p_mul_eq_zero₂ _ (ih _ (by rw [← hx]; ring))
        exact hp n _ (by rw [← h]; ring)
      have h0 := congrArg c.c0 hv
      rw [map_mul, map_sub, c.constantCoeff_teichmuller₃, map_zero, map_natCast, c.p_zero, zero_sub, neg_mul] at h0
      obtain ⟨v', rfl⟩ := (c.W_dvd v).2 (tf _ (neg_eq_zero.1 h0))
      exact ⟨v', by ring⟩
  exact IsHausdorff.haus (c.WittVector_isAdicComplete).toIsHausdorff w fun n => by
    rw [SModEq.zero, smul_eq_mul, mul_top, span_singleton_pow]
    exact mem_span_singleton.2 (key n)
theorem map_xi {B C : Pf p} (a : B ⟶ C) :
    WittVector.map a.f ((p : WittVector p B.T) - B.tm B.t) = (p : WittVector p C.T) - C.tm C.t := by
  rw [map_sub, map_natCast]
  change _ - WittVector.map a.f (WittVector.teichmuller p _) = _
  rw [WittVector.map_teichmuller, Pf.t, hom_s]
theorem map_xi' {B C : Pf p} (a : B ⟶ C) :
    WittVector.map a.f ((p : WittVector p B.T) - B.tm B.t) = (p : WittVector p C.T) - C.tm C.t := map_xi a
theorem closed (B : Pf p) {G : Type} (s : G → WittVector p B.T) :
    ∃ (B' : Pf p) (b : B ⟶ B'), B'.IsTiltParameterTorsionFree ∧
      (∀ (c : PerfectTestObject p) (a : B ⟶ c.toPf), (∀ g, c.θ (WittVector.map a.f (s g)) = 0) ↔ ∃ a', b ≫ a' = a) ∧
      ∀ (c : PerfectTestObject p) (a a' : B' ⟶ c.toPf), b ≫ a = b ≫ a' → a = a' := by
  obtain ⟨F⟩ := fr_ex B (G × ℕ)
  let yv : G → WittVector p F.Y.T := fun g => ⟨fun n => F.X (g, n)⟩
  let dg : G → WittVector p F.Y.T := fun g =>
    WittVector.map F.u.f (s g) - ((p : WittVector p F.Y.T) - F.Y.tm F.Y.t) * yv g
  let I : Ideal F.Y.T := span (Set.range fun q : G × ℕ => (dg q.1).coeff q.2)
  let A := sat I.radical F.Y.t
  have hA : A.IsRadical := sat_rad (radical_isRadical I) _
  have hyv : ∀ (C : Pf p) (a : F.Y ⟶ C) g n, (WittVector.map a.f (yv g)).coeff n = a.f (F.X (g, n)) :=
    fun C a g n => WittVector.map_coeff _ _ _
  have kill : ∀ (c : PerfectTestObject p) (a : F.Y ⟶ c.toPf), (∀ g, WittVector.map a.f (dg g) = 0) → ∀ x ∈ A, a.f x = 0 := by
    intro c a h x hx'
    obtain ⟨k, n, hx⟩ := mem_sat.1 hx'
    have hI : I ≤ RingHom.ker a.f := span_le.2 (by
      rintro _ ⟨⟨g, m⟩, rfl⟩
      change a.f _ = 0
      refine (WittVector.map_coeff a.f _ _).symm.trans ?_
      rw [h g]; exact WittVector.zero_coeff _ _ _)
    have h1 : a.f ((F.Y.t ^ k * x) ^ n) = 0 := hI hx
    rw [map_pow] at h1
    have h2 := eq_zero _ h1
    rw [map_mul, map_pow, Pf.t, hom_s] at h2
    have tf : ∀ (k : ℕ) x, c.s (pb p) ^ k * x = 0 → x = 0 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => exact fun x hx => c.tp.td.1 _ (ih _ (by rw [← hx]; ring))
    exact tf _ _ h2
  let π := toQuo F.Y A hA
  have hπ : ∀ g, WittVector.map π.f (dg g) = 0 := fun g => by
    refine WittVector.ext fun n => (WittVector.map_coeff π.f _ _).trans
      (Eq.trans ?_ (WittVector.zero_coeff _ _ _).symm)
    refine (Ideal.Quotient.eq_zero_iff_mem (I := A)).2 (mem_sat.2 ⟨0, ?_⟩)
    rw [pow_zero, one_mul]
    exact le_radical (subset_span ⟨(g, n), rfl⟩)
  have eqn : ∀ {C : Pf p} (a : F.Y ⟶ C) g, WittVector.map a.f (dg g) =
      WittVector.map (F.u ≫ a).f (s g) - ((p : WittVector p C.T) - C.tm C.t) * WittVector.map a.f (yv g) := fun a g => by
    simp only [dg]
    rw [map_sub, map_mul, map_xi a]
    rfl
  have wcomp : ∀ {C D : Pf p} (a : F.Y ⟶ C) (b : C ⟶ D) x,
      WittVector.map b.f (WittVector.map a.f x) = WittVector.map (a ≫ b).f x :=
    fun _ _ _ => WittVector.ext (p := p) fun _ => rfl
  refine ⟨quo F.Y A hA, F.u ≫ π, ?_, fun c a => ⟨fun h => ?_, ?_⟩, fun c a a' e => ?_⟩
  · intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨k, hk⟩ := mem_sat.1 (Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk A (F.Y.t * x) = 0 from hx))
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_sat.2 ⟨k + 1, by rw [pow_succ, mul_assoc]; exact hk⟩)
  · choose v hv using fun g => c.θ_zero.1 (h g)
    obtain ⟨c₁, h1, h2⟩ := F.lift c.toPf a fun q => (v q.1).coeff q.2
    have hy : ∀ g, WittVector.map c₁.f (yv g) = v g := fun g => WittVector.ext fun n =>
      (hyv _ c₁ g n).trans (h2 (g, n))
    have hk := kill c c₁ fun g => by rw [eqn, hy, h1, hv, sub_self]
    let a' : quo F.Y A hA ⟶ c.toPf := ⟨Ideal.Quotient.lift A c₁.f hk, by
      rw [← c₁.hs]; rfl⟩
    refine ⟨a', ?_⟩
    rw [← h1, Category.assoc]
    exact congrArg (F.u ≫ ·) (Pf.Hom.ext (RingHom.ext fun _ => rfl))
  · rintro ⟨a', rfl⟩ g
    have h0 := eqn π g
    rw [hπ g] at h0
    refine c.θ_zero.2 ⟨WittVector.map a'.f (WittVector.map π.f (yv g)), ?_⟩
    have h1 := congrArg (WittVector.map a'.f) (sub_eq_zero.1 h0.symm)
    rw [map_mul, map_xi' a'] at h1
    exact (WittVector.ext (p := p) fun _ => rfl).trans h1
  · have hf : π ≫ a = π ≫ a' := by
      refine F.ext _ _ _ (by simpa using e) fun i => ?_
      obtain ⟨g, n⟩ := i
      have hz : ∀ b : quo F.Y A hA ⟶ c.toPf, WittVector.map (π ≫ b).f (dg g) = 0 := fun b => by
        rw [← wcomp, hπ, map_zero]
      have h1 := eqn (π ≫ a) g
      have h2 := eqn (π ≫ a') g
      rw [hz] at h1 h2
      have e' : F.u ≫ π ≫ a = F.u ≫ π ≫ a' := by simpa using e
      rw [e'] at h1
      have := xi_inj c (w := WittVector.map (π ≫ a).f (yv g) - WittVector.map (π ≫ a').f (yv g))
        (by linear_combination h1 - h2)
      have := congrArg (fun w => WittVector.coeff w n) (sub_eq_zero.1 this)
      simpa only [hyv] using this
    refine hom_ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun (congrArg Pf.Hom.f hf) x
end Q
end
end PerfectRingCohomology
end
section

open CategoryTheory Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace Q
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p)
def ev (ℓ : R₀ → Ainf p) {κ : Type} (B : Pf p) (X : κ → B.T) (g : MvPolynomial κ R₀) :
    WittVector p B.T :=
  ∑ e ∈ g.support, WittVector.map B.s (ℓ (g.coeff e)) * ∏ i ∈ e.support, B.tm (X i) ^ e i
theorem θ_ev {ℓ : R₀ → Ainf p} (hℓ : ∀ a, θ p (ℓ a) = ι a) {κ : Type} (B : Pf p) (X : κ → B.T)
    (g : MvPolynomial κ R₀) (c : PerfectTestObject p) (a : B ⟶ c.toPf) :
    c.θ (WittVector.map a.f (ev ℓ B X g)) =
      MvPolynomial.eval₂ (c.o.comp ι) (fun i => c.sh (a.f (X i))) g := by
  have h1 : ∀ y : Ainf p, c.θ (WittVector.map a.f (WittVector.map B.s y)) = c.o (θ p y) := fun y => by
    have := RingHom.congr_fun c.ho y
    simp only [RingHom.comp_apply] at this
    rw [this]
    refine congrArg c.θ (WittVector.ext (p := p) fun n => ?_)
    exact RingHom.congr_fun a.hs _
  have h2 : ∀ x : B.T, c.θ (WittVector.map a.f (B.tm x)) = c.sh (a.f x) := fun x => by
    change c.θ (WittVector.map a.f (WittVector.teichmuller p x)) = _
    rw [WittVector.map_teichmuller]; rfl
  simp only [ev, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval₂_eq, RingHom.comp_apply, h1,
    h2, hℓ]
theorem sh_hom {c c' : PerfectTestObject p} (a : c ⟶ c') (x : c.T) : a.g (c.sh x) = c'.sh (a.f.f x) := by
  have := RingHom.congr_fun a.hθ (WittVector.teichmuller p x)
  simp only [RingHom.comp_apply, WittVector.map_teichmuller] at this
  exact this
theorem corepresentable_of_generators (R : Type) [CommRing R] [Algebra R₀ R] (κ : Type) (x : κ → R)
    (hx : Algebra.adjoin R₀ (Set.range x) = ⊤) : ∃ (B : Pf p) (_ : B.IsTiltParameterTorsionFree)
    (e : ∀ c : PerfectTestObject p, (B ⟶ c.toPf) ≃
      {z : (ptR ι R).obj c × (κ → c.T) // ∀ i, c.θ (WittVector.teichmuller p (z.2 i)) = z.1.1 (x i)}),
    ∀ (c c' : PerfectTestObject p) (a : c ⟶ c') (b : B ⟶ c.toPf), (e c' (b ≫ a.f)).1 = ((ptR ι R).map a (e c b).1.1,
      fun i => a.f.f ((e c b).1.2 i)) := by
  classical
  obtain ⟨F⟩ := fr_ex (Pf.O p) κ
  choose ℓ hℓ using fun a : R₀ => (ai (p := p)).surj (ι a)
  let ψ : MvPolynomial κ R₀ →ₐ[R₀] R := MvPolynomial.aeval x
  have hψ : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, ← hx, ← Algebra.adjoin_range_eq_range_aeval]
  let G := {g : MvPolynomial κ R₀ // ψ g = 0}
  obtain ⟨B, b, hT, h1, h2⟩ := closed F.Y (fun g : G => ev ℓ F.Y F.X g.1)
  have hO : ∀ {c : PerfectTestObject p} (a a' : F.Y ⟶ c.toPf), (∀ i, a.f (F.X i) = a'.f (F.X i)) → a = a' :=
    fun a a' h => F.ext _ _ _ (Pf.Hom.ext (RingHom.ext fun y => by
      have e1 := RingHom.congr_fun (F.u ≫ a).hs y
      have e2 := RingHom.congr_fun (F.u ≫ a').hs y
      exact e1.trans e2.symm)) h
  have lift_ex : ∀ {A : Type} [CommRing A] (φ : MvPolynomial κ R₀ →+* A), (∀ g, ψ g = 0 → φ g = 0) →
      ∃ y : R →+* A, ∀ g, y (ψ g) = φ g := fun {A} _ φ h =>
    ⟨(ψ : MvPolynomial κ R₀ →+* R).liftOfSurjective hψ ⟨φ, fun g hg => h g hg⟩, fun g =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  have uniq : ∀ {A : Type} [CommRing A] (y y' : R →+* A), y.comp (algebraMap R₀ R) = y'.comp (algebraMap R₀ R) →
      (∀ i, y (x i) = y' (x i)) → y = y' := fun {A} _ y y' h1 h2 => by
    have : y.comp (ψ : MvPolynomial κ R₀ →+* R) = y'.comp (ψ : MvPolynomial κ R₀ →+* R) :=
      MvPolynomial.ringHom_ext (fun a => by
        have := RingHom.congr_fun h1 a
        simpa [ψ, MvPolynomial.algebraMap_eq] using this) (fun i => by simpa [ψ] using h2 i)
    exact RingHom.ext fun r => by
      obtain ⟨g, rfl⟩ := hψ r
      exact RingHom.congr_fun this g
  have pts : ∀ (c : PerfectTestObject p) (a : B ⟶ c.toPf), ∃ y : R →+* c.A, y.comp (algebraMap R₀ R) = c.o.comp ι ∧
      ∀ i, y (x i) = c.sh ((b ≫ a).f (F.X i)) := fun c a => by
    let φ := MvPolynomial.eval₂Hom (c.o.comp ι) fun i => c.sh ((b ≫ a).f (F.X i))
    obtain ⟨y, hy⟩ := lift_ex φ fun g hg => by
      have := (h1 c (b ≫ a)).2 ⟨a, rfl⟩ ⟨g, hg⟩
      rwa [θ_ev ι hℓ] at this
    refine ⟨y, RingHom.ext fun r => ?_, fun i => ?_⟩
    · have := hy (MvPolynomial.C r)
      simpa [ψ, φ, MvPolynomial.algebraMap_eq] using this
    · have := hy (MvPolynomial.X i)
      simpa [ψ, φ] using this
  choose yb hy1 hy2 using pts
  let e₀ : ∀ c : PerfectTestObject p, (B ⟶ c.toPf) →
      {z : (ptR ι R).obj c × (κ → c.T) // ∀ i, c.θ (WittVector.teichmuller p (z.2 i)) = z.1.1 (x i)} :=
    fun c a => ⟨(⟨yb c a, hy1 c a⟩, fun i => (b ≫ a).f (F.X i)), fun i => (hy2 c a i).symm⟩
  have bij : ∀ c, Function.Bijective (e₀ c) := fun c => by
    refine ⟨fun a a' h => h2 c a a' (hO _ _ fun i => ?_), fun z => ?_⟩
    · exact congrFun (congrArg (fun w => w.1.2) h) i
    · obtain ⟨a, -, ha⟩ := F.lift c.toPf c.toPf.perfectStructureMap z.1.2
      obtain ⟨a', rfl⟩ := (h1 c a).1 fun g => by
        rw [θ_ev ι hℓ]
        have : MvPolynomial.eval₂Hom (c.o.comp ι) (fun i => c.sh (a.f (F.X i))) =
            z.1.1.1.comp (ψ : MvPolynomial κ R₀ →+* R) := MvPolynomial.ringHom_ext (fun r => by
              have := RingHom.congr_fun z.1.1.2 r
              simpa [ψ, MvPolynomial.algebraMap_eq] using this.symm) (fun i => by
              have : c.sh (z.1.2 i) = _ := z.2 i
              simp only [MvPolynomial.eval₂Hom_X', RingHom.coe_comp, Function.comp, ha]
              simpa [ψ] using this)
        exact (RingHom.congr_fun this g.1).trans (by simpa using congrArg z.1.1.1 g.2)
      refine ⟨a', Subtype.ext (Prod.ext (Subtype.ext (uniq _ _ ((hy1 c a').trans z.1.1.2.symm) fun i => ?_))
        (funext ha))⟩
      exact (hy2 c a' i).trans ((congrArg c.sh (ha i)).trans (z.2 i))
  refine ⟨B, hT, fun c => Equiv.ofBijective _ (bij c), fun c c' a b' => ?_⟩
  refine Prod.ext (Subtype.ext (uniq _ _ ((hy1 c' _).trans ((ptR ι R).map a (e₀ c b').1.1).2.symm)
    fun i => ?_)) rfl
  refine (hy2 c' _ i).trans ?_
  change _ = a.g (yb c b' (x i))
  rw [hy2 c b' i, sh_hom]
  rfl
variable (p) in
theorem corep : ClosedConditionCorepresentable p := fun ι R _ _ m x h => corepresentable_of_generators ι R (Fin m) x h
end Q
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
namespace Q
theorem eq_ideal {X Y : SmallScheme₃} (f : X ⟶ Y) [IsSeparated f] {T : Type} [CommRing T] (g₁ g₂ : Sp T ⟶ X)
    (h : g₁ ≫ f = g₂ ≫ f) : ∃ J : Ideal T, ∀ {A : Type} [CommRing A] (φ : T →+* A),
      spectrumMap₂ φ ≫ g₁ = spectrumMap₂ φ ≫ g₂ ↔ ∀ t ∈ J, φ t = 0 := by
  let XO : Over Y := Over.mk f
  let TO : Over Y := Over.mk (g₁ ≫ f)
  let F : TO ⟶ XO := Over.homMk g₁ rfl
  let G : TO ⟶ XO := Over.homMk g₂ h.symm
  have hs : IsSeparated XO.hom := ‹_›
  have hi : IsClosedImmersion (equalizer.ι F G).left := inferInstance
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.1 hi
  have hc : (equalizer.ι F G).left ≫ g₁ = (equalizer.ι F G).left ≫ g₂ :=
    congrArg (fun w => w.left) (equalizer.condition F G)
  refine ⟨J, fun {A} _ φ => ⟨fun hφ t ht => ?_, fun hφ => ?_⟩⟩
  · let s : Over.mk (spectrumMap₂ φ ≫ g₁ ≫ f) ⟶ TO := Over.homMk (spectrumMap₂ φ) rfl
    have hsFG : s ≫ F = s ≫ G := Over.OverMorphism.ext hφ
    let l := equalizer.lift s hsFG
    have hl : l.left ≫ (equalizer.ι F G).left = spectrumMap₂ φ := congrArg (fun w => w.left) (equalizer.lift_ι s hsFG)
    let lm := Spec.preimage (l.left ≫ e.hom)
    have e1 : Spec.map lm = l.left ≫ e.hom := Spec.map_preimage _
    have e2 : CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ lm = CommRingCat.ofHom φ := Spec.map_injective (by
      rw [Spec.map_comp, e1, Category.assoc, ← he]; exact hl)
    have := congrArg (fun w => w.hom t) e2
    change lm.hom (Ideal.Quotient.mk J t) = φ t at this
    rw [← this, Ideal.Quotient.eq_zero_iff_mem.2 ht, map_zero]
  · let l : (T ⧸ J) →+* A := Ideal.Quotient.lift J φ hφ
    have e1 : spectrumMap₂ φ = (spectrumMap₂ l ≫ e.inv) ≫ (equalizer.ι F G).left := by
      rw [he, Category.assoc, e.inv_hom_id_assoc, ← Spec.map_comp]
      exact congrArg _ (RingHom.ext fun _ => rfl)
    rw [e1]
    simp only [Category.assoc]
    rw [hc]
theorem specMap_comp_ringHom₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spectrumMap₂ (g.comp f) = spectrumMap₂ g ≫ spectrumMap₂ f := Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
variable {R₀ : Type} [CommRing R₀]
structure PointTupleWithCommonImage {X : SmallScheme₃} (R : Type) [CommRing R] [Algebra R₀ R] (v : Sp R ⟶ X) (n : Type) where
  S : Type
  [cr : CommRing S]
  [al : Algebra R₀ S]
  w : n → R →+* S
  w_alg : ∀ i, (w i).comp (algebraMap R₀ R) = algebraMap R₀ S
  gen : Algebra.adjoin R₀ (Set.range fun q : n × R => w q.1 q.2) = ⊤
  eq : ∀ i j, spectrumMap₂ (w i) ≫ v = spectrumMap₂ (w j) ≫ v
  lift : ∀ {A : Type} [CommRing A] (ρ : R₀ →+* A) (y : n → R →+* A),
    (∀ i, (y i).comp (algebraMap R₀ R) = ρ) → (∀ i j, spectrumMap₂ (y i) ≫ v = spectrumMap₂ (y j) ≫ v) →
    ∃ φ : S →+* A, φ.comp (algebraMap R₀ S) = ρ ∧ ∀ i, φ.comp (w i) = y i
attribute [instance] PointTupleWithCommonImage.cr PointTupleWithCommonImage.al
section
variable (R₀) (R : Type) [CommRing R] [Algebra R₀ R] (n : Type)
abbrev ψ : MvPolynomial R R₀ →ₐ[R₀] R := MvPolynomial.aeval id
theorem ψ_surj : Function.Surjective (ψ R₀ R) := fun r => ⟨MvPolynomial.X r, by simp⟩
abbrev w' (i : n) : MvPolynomial R R₀ →ₐ[R₀] MvPolynomial (n × R) R₀ := MvPolynomial.rename fun r => (i, r)
def tK : Ideal (MvPolynomial (n × R) R₀) := ⨆ i, (RingHom.ker (ψ R₀ R)).map (w' R₀ R n i)
abbrev tT : Type := MvPolynomial (n × R) R₀ ⧸ tK R₀ R n
def tw (i : n) : R →+* tT R₀ R n := ((ψ R₀ R : MvPolynomial R R₀ →+* R)).liftOfSurjective (ψ_surj R₀ R)
  ⟨(Ideal.Quotient.mk (tK R₀ R n)).comp (w' R₀ R n i : MvPolynomial R R₀ →+* MvPolynomial (n × R) R₀),
    fun _ hg => Ideal.Quotient.eq_zero_iff_mem.2 (le_iSup (fun i => (RingHom.ker (ψ R₀ R)).map
      (w' R₀ R n i : MvPolynomial R R₀ →+* MvPolynomial (n × R) R₀)) i (mem_map_of_mem _ hg))⟩
theorem tw_ψ (i : n) (g) : tw R₀ R n i (ψ R₀ R g) = Ideal.Quotient.mk (tK R₀ R n) (w' R₀ R n i g) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
theorem tw_X (i : n) (r : R) : tw R₀ R n i r = Ideal.Quotient.mk (tK R₀ R n) (MvPolynomial.X (i, r)) := by
  have := tw_ψ R₀ R n i (MvPolynomial.X r)
  simpa using this
theorem tw_alg (i : n) : (tw R₀ R n i).comp (algebraMap R₀ R) = algebraMap R₀ (tT R₀ R n) := RingHom.ext fun a => by
  have := tw_ψ R₀ R n i (MvPolynomial.C a)
  have h2 : tw R₀ R n i (algebraMap R₀ R a) = Ideal.Quotient.mk (tK R₀ R n) (MvPolynomial.C a) := by
    simpa [MvPolynomial.algebraMap_eq] using this
  exact h2.trans rfl
variable {R₀ R n} in
theorem t_lift {A : Type} [CommRing A] (ρ : R₀ →+* A) (y : n → R →+* A)
    (h : ∀ i, (y i).comp (algebraMap R₀ R) = ρ) : ∃ φ : tT R₀ R n →+* A,
    φ.comp (algebraMap R₀ (tT R₀ R n)) = ρ ∧ ∀ i, φ.comp (tw R₀ R n i) = y i := by
  let φ₀ := MvPolynomial.eval₂Hom ρ fun q : n × R => y q.1 q.2
  have h0 : ∀ i g, φ₀ (w' R₀ R n i g) = y i (ψ R₀ R g) := fun i g => by
    have : φ₀.comp (w' R₀ R n i : MvPolynomial R R₀ →+* MvPolynomial (n × R) R₀) =
        (y i).comp (ψ R₀ R : MvPolynomial R R₀ →+* R) := MvPolynomial.ringHom_ext (fun a => by
          have := RingHom.congr_fun (h i) a
          simpa [φ₀, MvPolynomial.algebraMap_eq] using this.symm) (fun r => by simp [φ₀])
    exact RingHom.congr_fun this g
  have hK : tK R₀ R n ≤ RingHom.ker φ₀ := iSup_le fun i => Ideal.map_le_iff_le_comap.2 fun g hg => by
    change φ₀ (w' R₀ R n i g) = 0
    rw [h0, show ψ R₀ R g = 0 from hg, map_zero]
  refine ⟨Ideal.Quotient.lift _ φ₀ (fun a ha => hK ha), RingHom.ext fun a => ?_, fun i => RingHom.ext fun r => ?_⟩
  · change φ₀ (MvPolynomial.C a) = _
    simp [φ₀]
  · obtain ⟨g, rfl⟩ := ψ_surj R₀ R r
    change Ideal.Quotient.lift _ φ₀ (fun a ha => hK ha) (tw R₀ R n i (ψ R₀ R g)) = _
    rw [tw_ψ]
    exact h0 i g
end
theorem nonempty_pointTupleWithCommonImage {X : SmallScheme₃} (f : X ⟶ Sp R₀) [IsSeparated f] (R : Type) [CommRing R] [Algebra R₀ R]
    (v : Sp R ⟶ X) (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) (n : Type) : Nonempty (PointTupleWithCommonImage (R₀ := R₀) R v n) := by
  have sep : ∀ q : n × n, (spectrumMap₂ (tw R₀ R n q.1) ≫ v) ≫ f = (spectrumMap₂ (tw R₀ R n q.2) ≫ v) ≫ f := fun q => by
    simp only [Category.assoc, hv]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, tw_alg, tw_alg]
  choose Jf hJ using fun q => eq_ideal f _ _ (sep q)
  let J : Ideal (tT R₀ R n) := ⨆ q, Jf q
  let mk2 : tT R₀ R n →+* tT R₀ R n ⧸ J := Ideal.Quotient.mk J
  refine ⟨⟨tT R₀ R n ⧸ J, fun i => mk2.comp (tw R₀ R n i), fun i => ?_, ?_, fun i j => ?_, ?_⟩⟩
  · rw [RingHom.comp_assoc, tw_alg]; rfl
  · have key : ∀ g, mk2 (Ideal.Quotient.mk _ g) ∈ Algebra.adjoin R₀ (Set.range fun q : n × R => mk2 (tw R₀ R n q.1 q.2)) := fun g => by
      induction g using MvPolynomial.induction_on with
      | C a => exact Subalgebra.algebraMap_mem _ a
      | add x y u v => rw [map_add, map_add]; exact add_mem u v
      | mul_X x q u =>
        rw [map_mul, map_mul]
        exact mul_mem u (Algebra.subset_adjoin ⟨q, by
          change mk2 (tw R₀ R n q.1 q.2) = _
          rw [tw_X]⟩)
    refine eq_top_iff.2 fun s _ => ?_
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact key g
  · have := (hJ (i, j) (A := tT R₀ R n ⧸ J) mk2).2 fun t ht =>
      (Ideal.Quotient.eq_zero_iff_mem (I := J)).2 (le_iSup Jf (i, j) ht)
    rw [specMap_comp_ringHom₂, specMap_comp_ringHom₂]
    simpa only [Category.assoc] using this
  · intro A _ ρ y hy he
    obtain ⟨φ₁, h1, h2⟩ := t_lift ρ y hy
    have hk : J ≤ RingHom.ker φ₁ := iSup_le fun q t ht => by
      refine (hJ q φ₁).1 ?_ t ht
      have h3 : ∀ i, spectrumMap₂ φ₁ ≫ spectrumMap₂ (tw R₀ R n i) ≫ v = spectrumMap₂ (y i) ≫ v := fun i => by
        rw [← h2 i, specMap_comp_ringHom₂, Category.assoc]
      rw [h3, h3]; exact he _ _
    refine ⟨Ideal.Quotient.lift _ φ₁ (fun a ha => hk ha), ?_, fun i => ?_⟩
    · exact h1
    · exact h2 i
end Q
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace Q
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : SmallScheme₃} (f : X ⟶ Sp R₀)
variable {R : Type} [CommRing R] [Algebra R₀ R] (v : Sp R ⟶ X)
theorem PointTupleWithCommonImage.uniq {n : Type} (Tp : PointTupleWithCommonImage (R₀ := R₀) R v n) {A : Type} [CommRing A] (φ φ' : Tp.S →+* A)
    (h1 : φ.comp (algebraMap R₀ Tp.S) = φ'.comp (algebraMap R₀ Tp.S))
    (h2 : ∀ i, φ.comp (Tp.w i) = φ'.comp (Tp.w i)) : φ = φ' := RingHom.ext fun s => by
  have hs : s ∈ Algebra.adjoin R₀ (Set.range fun q : n × R => Tp.w q.1 q.2) := Tp.gen ▸ Algebra.mem_top
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨q, rfl⟩ := hx
    exact RingHom.congr_fun (h2 q.1) q.2
  | algebraMap a => exact RingHom.congr_fun h1 a
  | add x y _ _ a b => rw [map_add, map_add, a, b]
  | mul x y _ _ a b => rw [map_mul, map_mul, a, b]
def h0 : TestObjectOverScheme ι f ⥤ Type where
  obj c := {z : (R →+* c.1.A) × (R → c.1.T) // spectrumMap₂ z.1 ≫ v = c.2.1 ∧ ∀ r, c.1.sh (z.2 r) = z.1 r}
  map {c c'} a := TypeCat.ofHom fun z => ⟨(a.1.g.comp z.1.1, fun r => a.1.f.f (z.1.2 r)), by
    rw [specMap_comp_ringHom₂, Category.assoc, z.2.1]
    exact congrArg Subtype.val a.2, fun r => by
    rw [RingHom.comp_apply, ← z.2.2 r, sh_hom]⟩
def u0 : h0 ι f v ⟶ ptF _ := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
variable {f v}
theorem alg_of (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) {c : PerfectTestObject p} (x : (pt ι f).obj c) (y : R →+* c.A)
    (hy : spectrumMap₂ y ≫ v = x.1) : y.comp (algebraMap R₀ R) = c.o.comp ι := by
  have h1 : spectrumMap₂ (y.comp (algebraMap R₀ R)) = spectrumMap₂ (c.o.comp ι) := by
    rw [specMap_comp_ringHom₂, ← hv, ← Category.assoc, hy]; exact x.2
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
theorem point_of_pointTupleWithCommonImage (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) {n : Type} (Tp : PointTupleWithCommonImage (R₀ := R₀) R v n) (c : TestObjectOverScheme ι f)
    (z : n → (h0 ι f v).obj c) : ∃ φ : Tp.S →+* c.1.A, φ.comp (algebraMap R₀ Tp.S) = c.1.o.comp ι ∧
      ∀ i, φ.comp (Tp.w i) = (z i).1.1 :=
  Tp.lift _ _ (fun i => alg_of ι hv c.2 _ (z i).2.1) fun i j => (z i).2.1.trans (z j).2.1.symm
theorem crp (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) [IsSeparated f] (a : ℕ) :
    ∃ B : Pf p, B.IsTiltParameterTorsionFree ∧ Nonempty (CorepresentationOver (cechNerveTuples (u0 ι f v) a) B) := by
  obtain ⟨Tp⟩ := nonempty_pointTupleWithCommonImage f R v hv (Fin (a + 1))
  obtain ⟨B, tf, E, nat⟩ := corepresentable_of_generators ι Tp.S (Fin (a + 1) × R) (fun q => Tp.w q.1 q.2) Tp.gen
  choose φ hφ1 hφ2 using fun (c : TestObjectOverScheme ι f) (z : (cechNerveTuples (u0 ι f v) a).obj c) => point_of_pointTupleWithCommonImage ι hv Tp c z.1
  let Φ : ∀ (c : TestObjectOverScheme ι f) (_ : (cechNerveTuples (u0 ι f v) a).obj c),
      {z : (ptR ι Tp.S).obj c.1 × (Fin (a + 1) × R → c.1.T) //
        ∀ i, c.1.θ (WittVector.teichmuller p (z.2 i)) = z.1.1 (Tp.w i.1 i.2)} := fun c z =>
    ⟨(⟨φ c z, hφ1 c z⟩, fun q => (z.1 q.1).1.2 q.2), fun q => ((z.1 q.1).2.2 q.2).trans
      (RingHom.congr_fun (hφ2 c z q.1) q.2).symm⟩
  refine ⟨B, tf, ⟨⟨fun c z => (E c.1).symm (Φ c z), fun {c c'} g y => (E c'.1).injective ?_, fun c => ?_⟩⟩⟩
  · rw [Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    refine Eq.trans ?_ (nat c.1 c'.1 g.1 ((E c.1).symm (Φ c y))).symm
    rw [Equiv.apply_symm_apply]
    refine Prod.ext (Subtype.ext (Tp.uniq v _ _ ?_ fun i => ?_)) rfl
    · change _ = (g.1.g.comp (φ c y)).comp _
      rw [hφ1, RingHom.comp_assoc, hφ1, ← RingHom.comp_assoc, PerfectTestObject.Hom.ho]
    · change _ = (g.1.g.comp (φ c y)).comp _
      rw [hφ2, RingHom.comp_assoc, hφ2]
      rfl
  · refine (E c).symm.bijective.comp (g := (E c).symm)
      (f := fun zz : Σ x : (pt ι f).obj c, (cechNerveTuples (u0 ι f v) a).obj (CategoryTheory.Functor.Elements.mk (obj := c) x) => Φ (CategoryTheory.Functor.Elements.mk (obj := c) zz.1) zz.2) ⟨?_, ?_⟩
    · rintro ⟨x, z⟩ ⟨x', z'⟩ h
      have h1 : φ (CategoryTheory.Functor.Elements.mk (obj := c) x) z = φ (CategoryTheory.Functor.Elements.mk (obj := c) x') z' := congrArg (fun w => w.1.1.1) h
      have h2 : ∀ q : Fin (a + 1) × R, (z.1 q.1).1.2 q.2 = (z'.1 q.1).1.2 q.2 := fun q =>
        congrFun (congrArg (fun w => w.1.2) h) q
      have h3 : ∀ i, (z.1 i).1.1 = (z'.1 i).1.1 := fun i =>
        (hφ2 _ z i).symm.trans ((congrArg (·.comp (Tp.w i)) h1).trans (hφ2 _ z' i))
      have hx : x = x' := Subtype.ext ((z.1 0).2.1.symm.trans
        ((congrArg (fun y => spectrumMap₂ y ≫ v) (h3 0)).trans (z'.1 0).2.1))
      subst hx
      exact congrArg (Sigma.mk x) (Subtype.ext (funext fun i => Subtype.ext
        (Prod.ext (h3 i) (funext fun r => h2 (i, r)))))
    · intro w
      let y : Fin (a + 1) → R →+* c.A := fun i => w.1.1.1.comp (Tp.w i)
      have hy : ∀ i j, spectrumMap₂ (y i) ≫ v = spectrumMap₂ (y j) ≫ v := fun i j => by
        simp only [y, specMap_comp_ringHom₂, Category.assoc]
        rw [Tp.eq i j]
      let x : (pt ι f).obj c := ⟨spectrumMap₂ (y 0) ≫ v, by
        rw [Category.assoc, hv, ← specMap_comp_ringHom₂]
        exact congrArg spectrumMap₂ ((RingHom.comp_assoc _ _ _).trans
          ((congrArg (w.1.1.1.comp) (Tp.w_alg 0)).trans w.1.1.2))⟩
      let z : (cechNerveTuples (u0 ι f v) a).obj (CategoryTheory.Functor.Elements.mk (obj := c) x) :=
        ⟨fun i => ⟨(y i, fun r => w.1.2 (i, r)), hy i 0, fun r => w.2 (i, r)⟩, fun _ _ => rfl⟩
      refine ⟨⟨x, z⟩, Subtype.ext (Prod.ext (Subtype.ext (Tp.uniq v _ _ ?_ fun i => ?_)) rfl)⟩
      · exact (hφ1 (CategoryTheory.Functor.Elements.mk (obj := c) x) z).trans w.1.1.2.symm
      · exact hφ2 (CategoryTheory.Functor.Elements.mk (obj := c) x) z i
theorem cov_of (hv : v ≫ f = spectrumMap₂ (algebraMap R₀ R)) [IsSeparated f]
    (hc : ∀ c : TestObjectOverScheme ι f, ∃ y : R →+* c.1.A, spectrumMap₂ y ≫ v = c.2.1) :
    ∃ (h₀ : TestObjectOverScheme ι f ⥤ Type) (u : h₀ ⟶ ptF _), (∀ c, Function.Surjective (u.app c)) ∧
      ∀ a, ∃ B : Pf p, B.IsTiltParameterTorsionFree ∧ Nonempty (CorepresentationOver (cechNerveTuples u a) B) := by
  refine ⟨h0 ι f v, u0 ι f v, fun c _ => ?_, crp ι hv⟩
  obtain ⟨y, hy⟩ := hc c
  choose τ hτ using fun r => (basic c.1).sh_surj (y r)
  exact ⟨⟨(y, τ), hy, hτ⟩, rfl⟩
end Q
end
end PerfectRingCohomology
end
section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry UnitarySimilitudeShimura Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace Q
variable {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : SmallScheme₃} {f : X ⟶ Sp R₀}
theorem sep {d : ℕ} (h : SP d f) : IsSeparated f := by
  obtain ⟨M, i, hi, e⟩ := h.2
  subst e
  have := IsSeparated.of_isAffineHom i
  unfold ProjSpace.π
  infer_instance
theorem im_one {r : ℕ} (I : Fin 1 → Fin (r + 1)) : ChartCoverNerve.im I = {I 0} := by
  ext k
  simp only [ChartCoverNerve.im, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨a, h⟩ => by rw [← h, Fin.fin_one_eq_zero a], fun h => ⟨0, h.symm⟩⟩
theorem lifts {r : ℕ} (P : FiniteMapToProjectiveSpace f r) (ha : ChartCoverNerve.Aff P) (c : TestObjectOverScheme ι f) :
    ∃ y : ChartCoverNerve.NerveRing P 0 →+* c.1.A, spectrumMap₂ y ≫ ChartCoverNerve.v ha 0 = c.2.1 := by
  classical
  have hU : ∀ I : Fin 1 → Fin (r + 1), P.ChartIntersection (ChartCoverNerve.im I) = P.U (I 0) := fun I => by
    rw [im_one]; exact Finset.inf_singleton
  obtain ⟨n, e, k, he, hh⟩ := (c.1.genA).cov' X c.2.1 (Fin 1 → Fin (r + 1))
    (fun I => P.ChartIntersection (ChartCoverNerve.im I)) fun q _ => by
      have hq : c.2.1 q ∈ (⨆ j, P.U j) := by rw [P.cov]; trivial
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hq
      exact ⟨fun _ => j, by rw [hU]; exact hj⟩
  have loc : ∀ j, ∃ φ : P.W (ChartCoverNerve.im (k j)) →+* (c.1.A ⧸ span {1 - e j}),
      spectrumMap₂ φ ≫ (ha _ (ChartCoverNerve.im_ne (k j))).fromSpec = spectrumMap₂ (ChartNerveMaps.q (e j)) ≫ c.2.1 := fun j => by
    obtain ⟨y, hy⟩ := hh j (.of _) (CommRingCat.ofHom (ChartNerveMaps.q (e j))) (by
      change IsUnit (ChartNerveMaps.q (e j) (e j))
      rw [ChartNerveMaps.q_e]; exact isUnit_one)
    refine ChartNerveMaps.lift (ha _ (ChartCoverNerve.im_ne (k j))) _ ?_
    change Set.range (Spec.map (CommRingCat.ofHom (ChartNerveMaps.q (e j))) ≫ c.2.1) ⊆ _
    rw [← hy]
    refine (ChartNerveMaps.range_comp_le y _).trans ?_
    rw [Scheme.Opens.range_ι]
  choose φ hφ using loc
  let Y : ChartCoverNerve.NerveRing P 0 →+* ∀ j, c.1.A ⧸ span {1 - e j} :=
    RingHom.pi fun j => (φ j).comp (Pi.evalRingHom _ (k j))
  let E := RingEquiv.ofBijective _ (ChartNerveMaps.pi_bij he)
  refine ⟨(E.symm : _ →+* _).comp Y, ChartNerveMaps.hom_ext he _ _ fun i => ?_⟩
  have h1 : (ChartNerveMaps.q (e i)).comp ((E.symm : _ →+* _).comp Y) = (φ i).comp (Pi.evalRingHom _ (k i)) := by
    refine RingHom.ext fun x => ?_
    have := congrFun (E.apply_symm_apply (Y x)) i
    exact this
  rw [← Category.assoc, ← specMap_comp_ringHom₂, h1, specMap_comp_ringHom₂, Category.assoc, ChartCoverNerve.v_eval, hφ]
variable (p) in
theorem cov : Cov p := fun {R₀} _ ι X f d _ h => by
  obtain ⟨r, P, -⟩ := T.existsChartedCover_holds f d h
  obtain ⟨-, -, -, (ha : ChartCoverNerve.Aff P), hf, -⟩ := T.chartRingFunctoriality_holds f r P
  have := sep h
  refine cov_of ι (v := ChartCoverNerve.v ha 0) (ChartNerveMaps.ext_pi _ _ _ fun I => ?_) (lifts ι P ha)
  rw [← Category.assoc, ChartCoverNerve.v_eval]
  refine (hf _ (ChartCoverNerve.im_ne I)).trans ?_
  rw [← specMap_comp_ringHom₂]
  rfl
end Q
end
end PerfectRingCohomology
end
