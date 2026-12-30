import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.Defs
section

open CategoryTheory Limits Ideal PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace D
theorem add_pow_of_cast_p_eq_zero {R : Type*} [CommRing R] (h : (p : R) = 0) (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) x y
  rw [e, h]; ring
def fr {R : Type*} [CommRing R] (h : (p : R) = 0) : R →+* R where
  toFun x := x ^ p
  map_one' := one_pow _
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' := add_pow_of_cast_p_eq_zero h
theorem p0 {R : Type*} [CommRing R] (s : Fl p →+* R) : (p : R) = 0 := by
  rw [← map_natCast s, CharP.cast_eq_zero, map_zero]
end D
def Pf.φ (B : Pf p) : B.T ≃+* B.T := RingEquiv.ofBijective (D.fr (D.p0 B.s)) B.perf
theorem Pf.φ_apply (B : Pf p) (x : B.T) : B.φ x = x ^ p := rfl
theorem Pf.symm_pow (B : Pf p) (x : B.T) : B.φ.symm x ^ p = x := B.φ.apply_symm_apply x
theorem Pf.map_symm {B C : Pf p} (f : B.T →+* C.T) (x : B.T) : f (B.φ.symm x) = C.φ.symm (f x) :=
  C.φ.injective (by rw [RingEquiv.apply_symm_apply, Pf.φ_apply, ← map_pow, Pf.symm_pow])
@[simp] theorem Pf.comp_f {A B C : Pf p} (f : A ⟶ B) (g : B ⟶ C) (x : A.T) :
    (f ≫ g).f x = g.f (f.f x) := rfl
@[simp] theorem Pf.Hom.s {B C : Pf p} (f : B ⟶ C) (x : Fl p) : f.f (B.s x) = C.s x :=
  RingHom.congr_fun f.hs x
theorem Pf.hom_ext {B C : Pf p} {f g : B ⟶ C} (h : ∀ x, f.f x = g.f x) : f = g :=
  Pf.Hom.ext (RingHom.ext h)
theorem Pf.mem_pFlatIdeal_iff_dvd {B : Pf p} {x : B.T} : x ∈ B.tI ↔ B.s (pb p) ∣ x := by
  rw [B.htI, mem_span_singleton]
abbrev Pf.of (T : Type) [CommRing T] (s : Fl p →+* T) (h : Function.Bijective fun x : T => x ^ p) :
    Pf p := ⟨T, s, h, _, rfl⟩
variable (p) in
def Pf.V : Pf p ⥤ Under (CommRingCat.of (Fl p)) where
  obj B := Under.mk (CommRingCat.ofHom B.s)
  map f := Under.homMk (CommRingCat.ofHom f.f) (congrArg CommRingCat.ofHom f.hs)
instance : (Pf.V p).Faithful :=
  ⟨fun h => Pf.Hom.ext (congrArg (fun a => a.right.hom) h)⟩
instance : (Pf.V p).Full :=
  ⟨fun a => ⟨⟨a.right.hom, congrArg CommRingCat.Hom.hom (Under.w a)⟩, rfl⟩⟩
namespace D
theorem perf_colim {J : Type} [SmallCategory J] (F : J ⥤ Pf p) (c : Cocone (F ⋙ Pf.V p))
    (hc : IsColimit c) : Function.Bijective fun x : c.pt.right => x ^ p := by
  let O : Pf p := Pf.of (Fl p) (RingHom.id _) (frobeniusEquiv (Fl p) p).bijective
  let s : Fl p →+* c.pt.right := c.pt.hom.hom
  let ι : ∀ j, (F.obj j).T →+* c.pt.right := fun j => (c.ι.app j).right.hom
  have hι : ∀ j x, ι j ((F.obj j).s x) = s x := fun j x =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Under.w (c.ι.app j))) x
  have hn : ∀ {i j} (a : i ⟶ j) x, ι j ((F.map a).f x) = ι i x := fun a x =>
    RingHom.congr_fun (congrArg (fun a => a.right.hom) (c.w a)) x
  let c' : Cocone (F ⋙ Pf.V p) :=
    { pt := Under.mk (CommRingCat.ofHom (s.comp O.φ.symm.toRingHom))
      ι := { app j := Under.homMk (CommRingCat.ofHom ((ι j).comp (F.obj j).φ.symm.toRingHom)) (by
              ext x
              change ι j ((F.obj j).φ.symm ((F.obj j).s x)) = s (O.φ.symm x)
              rw [← Pf.map_symm (B := O), hι])
             naturality i j a := by
              ext x
              change ι j ((F.obj j).φ.symm ((F.map a).f x)) = ι i ((F.obj i).φ.symm x)
              exact (congrArg (ι j) (Pf.map_symm _ _).symm).trans (hn a _) } }
  let ψ : c.pt.right →+* c.pt.right := (hc.desc c').right.hom
  have h1 : ∀ j x, ψ (ι j x) = ι j ((F.obj j).φ.symm x) := fun j x =>
    RingHom.congr_fun (congrArg (fun a => a.right.hom) (hc.fac c' j)) x
  have h2 : ∀ x, ψ (s x) = s (O.φ.symm x) := fun x =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Under.w (hc.desc c'))) x
  let e : c.pt ⟶ c.pt := Under.homMk (CommRingCat.ofHom ((fr (p0 s)).comp ψ)) (by
    ext x
    change ψ (s x) ^ p = s x
    rw [h2, ← map_pow, O.symm_pow])
  have he : e = 𝟙 _ := hc.hom_ext fun j => by
    ext x
    change ψ (ι j x) ^ p = ι j x
    exact (congrArg (· ^ p) (h1 j x)).trans ((map_pow _ _ _).symm.trans (congrArg _ (Pf.symm_pow _ _)))
  have h3 : ∀ x, ψ x ^ p = x := fun x => RingHom.congr_fun (congrArg (fun a => a.right.hom) he) x
  exact Function.bijective_iff_has_inverse.2 ⟨ψ, fun x => by simp only [map_pow, h3], h3⟩
def perfectColimitCocone {J : Type} [SmallCategory J] (F : J ⥤ Pf p) : Cocone F where
  pt := Pf.of (colimit (F ⋙ Pf.V p)).right (colimit (F ⋙ Pf.V p)).hom.hom
    (perf_colim F _ (colimit.isColimit _))
  ι := { app j := ⟨(colimit.ι (F ⋙ Pf.V p) j).right.hom,
          congrArg CommRingCat.Hom.hom (Under.w (colimit.ι (F ⋙ Pf.V p) j))⟩
         naturality i j a := (Pf.V p).map_injective (colimit.w (F ⋙ Pf.V p) a) }
def colimitCoconeForgetIsColimit {J : Type} [SmallCategory J] (F : J ⥤ Pf p) : IsColimit ((Pf.V p).mapCocone (perfectColimitCocone F)) :=
  (colimit.isColimit (F ⋙ Pf.V p)).ofIsoColimit (Cocone.ext (Iso.refl _) fun _ => rfl)
end D
instance : HasColimits (Pf p) :=
  ⟨fun _ _ => ⟨fun F => ⟨⟨_, isColimitOfReflects (Pf.V p) (D.colimitCoconeForgetIsColimit F)⟩⟩⟩⟩
instance : PreservesColimits (Pf.V p) := ⟨⟨fun {F} =>
  preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects (Pf.V p) (D.colimitCoconeForgetIsColimit F))
    (D.colimitCoconeForgetIsColimit F)⟩⟩
instance {J : Type} [SmallCategory J] [IsConnected J] : PreservesColimitsOfShape J (Pf.U p) :=
  inferInstanceAs (PreservesColimitsOfShape J (Pf.V p ⋙ Under.forget _))
instance : PreservesFilteredColimits (Pf.U p) :=
  ⟨fun J _ _ => have := IsFiltered.isConnected J; inferInstance⟩
variable (p) in
theorem D.col : D.Col p := ⟨inferInstance, inferInstance, inferInstance⟩
variable (p) in
theorem D.ratPush : D.RatPush p := by
  intro B B' C C' a f g a' R h r
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have e : ∀ y, a'.f (f.f y) = g.f (a.f y) := fun y => (congrArg (fun k => k.f y) h.w).symm
    simpa [e] using map_dvd g.f (r.dvd x hx)
  · intro D hD b hb
    obtain ⟨c, hc, hu⟩ := r.univ D hD (f ≫ b) fun x hx => hb _ ⟨x, hx, rfl⟩
    refine ⟨h.desc c b hc, h.inr_desc _ _ _, fun y hy => h.hom_ext ?_ ?_⟩
    · rw [h.inl_desc]; exact hu _ (by beta_reduce at hy ⊢; rw [← Category.assoc, h.w, Category.assoc, hy])
    · rw [h.inr_desc]; exact hy
theorem D.universalMayerVietoris_of_mayerVietoris (h : D.MayerVietoris₄ p) : D.UniversalMayerVietoris p := by
  intro B L C C1 C2 C12 f f1 f2 f12 a1 a2 b1 b2 h1 h2 h12 w x hx
  refine h C ⟨f.f L.f, f.f L.g, L.k, by simpa using map_dvd f.f L.hg, C1, C2, C12, a1, a2, b1, b2,
    w, ?_, ?_, ?_⟩ x hx
  · simpa using D.ratPush p h1 L.r1
  · simpa using D.ratPush p h2 L.r2
  · simpa [Set.image_pair] using D.ratPush p h12 L.r12
theorem D.filt_surj {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Pf p} {c : Cocone F}
    (hc : IsColimit c) (x : c.pt.T) : ∃ j y, (c.ι.app j).f y = x :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (Pf.U p ⋙ forget CommRingCat) hc) x
theorem D.filt_eq {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Pf p} {c : Cocone F}
    (hc : IsColimit c) {j : J} {x y : (F.obj j).T} (h : (c.ι.app j).f x = (c.ι.app j).f y) :
    ∃ (k : J) (a : j ⟶ k), (F.map a).f x = (F.map a).f y :=
  (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (Pf.U p ⋙ forget CommRingCat) hc) x y).1 h
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem Pf.pow_bij (B : Pf p) (n : ℕ) : Function.Bijective fun x : B.T => x ^ p ^ n := by
  induction n with
  | zero => simp only [pow_zero, pow_one]; exact Function.bijective_id
  | succ n ih => simpa [pow_succ, pow_mul, Function.comp_def] using B.perf.comp ih
theorem Pf.eq_zero (B : Pf p) {x : B.T} {n : ℕ} (h : x ^ n = 0) : x = 0 :=
  (B.pow_bij n).1 (by
    have := (Nat.lt_pow_self (n := n) (Fact.out : p.Prime).one_lt)
    simp only
    rw [pow_eq_zero_of_le this.le h, zero_pow (by omega)])
instance (B : Pf p) : IsReduced B.T := ⟨fun _ ⟨_, h⟩ => B.eq_zero h⟩
namespace D
theorem bij_of {R : Type*} [CommRing R] [IsReduced R] (h : (p : R) = 0)
    (s : ∀ x : R, ∃ y, y ^ p = x) : Function.Bijective fun x : R => x ^ p :=
  ⟨(injective_iff_map_eq_zero (fr h)).2 fun _ e => IsReduced.eq_zero _ ⟨_, e⟩, s⟩
def frn {R : Type*} [CommRing R] (h : (p : R) = 0) : ℕ → R →+* R
  | 0 => RingHom.id R
  | n + 1 => (fr h).comp (frn h n)
theorem iterateFrobeniusOfZero_apply {R : Type*} [CommRing R] (h : (p : R) = 0) (n : ℕ) (x : R) :
    frn h n x = x ^ p ^ n := by
  induction n with
  | zero => simp [frn]
  | succ n ih => change frn h n x ^ p = _; rw [ih, ← pow_mul, pow_succ]
theorem big {x : Fl p} (hx : nF x < 1) (k : ℕ) : ∃ N, ∀ n, N ≤ n → pb p ^ k ∣ x ^ p ^ n := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos (PadicHodge.norm_p_padicComplex_pos (p := p)) k) hx
  refine ⟨N, fun n hn => (PadicHodge.pb_pow_dvd_iff_nF_le k _).2 ?_⟩
  rw [PadicHodge.tiltNorm_pow₃]
  exact (pow_le_pow_of_le_one (PadicHodge.tiltNorm_nonneg₄ x) hx.le (hn.trans (PadicHodge.self_le_prime_pow n))).trans hN.le
theorem split {x : Fl p} (hx : nF x < 1) : ∃ y z, nF y < 1 ∧ nF z < 1 ∧ x = y * z := by
  obtain ⟨y, rfl⟩ := (frobeniusEquiv (Fl p) p).surjective x
  have h1 := (Fact.out : p.Prime).one_lt
  change nF (y ^ p) < 1 at hx
  rw [PadicHodge.tiltNorm_pow₃, pow_lt_one_iff_of_nonneg (PadicHodge.tiltNorm_nonneg₄ y) (by omega)] at hx
  refine ⟨y, y ^ (p - 1), hx, ?_, ?_⟩
  · rw [PadicHodge.tiltNorm_pow₃]; exact pow_lt_one₀ (PadicHodge.tiltNorm_nonneg₄ y) hx (by omega)
  · change y ^ p = _
    rw [mul_pow_sub_one (by omega)]
end D
open D
theorem Pf.tors (B : Pf p) {b : B.T} {k : ℕ} (h : B.s (pb p) ^ k * b = 0) {x : Fl p}
    (hx : nF x < 1) : B.s x * b = 0 := by
  obtain ⟨N, hN⟩ := big hx k
  obtain ⟨c, e⟩ := hN N le_rfl
  refine B.eq_zero (n := p ^ N) ?_
  rw [mul_pow, ← map_pow, e, map_mul, map_pow,
    ← mul_pow_sub_one (pow_pos (Fact.out : p.Prime).pos N).ne' b]
  linear_combination (B.s c * b ^ (p ^ N - 1)) * h
theorem D.tiltNorm_pFlat_lt_one : nF (pb p) < 1 := by
  exact tiltNorm_pFlat_lt_one₂ fl1
def Pf.quotientByRadical (B : Pf p) (I : Ideal B.T) (hI : I.IsRadical) : Pf p :=
  Pf.of (B.T ⧸ I) ((Ideal.Quotient.mk I).comp B.s)
    (have := (isRadical_iff_quotient_reduced I).1 hI
     bij_of (p0 ((Ideal.Quotient.mk I).comp B.s)) fun x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨Ideal.Quotient.mk I (B.φ.symm x), by rw [← map_pow, B.symm_pow]⟩)
variable (p) in
theorem D.bar : D.Bar p := by
  intro B
  let I : Ideal B.T := LinearMap.ker (LinearMap.mul B.T B.T (B.s (pb p)))
  have m : ∀ x, x ∈ I ↔ B.s (pb p) * x = 0 := fun x => Iff.rfl
  have hI : I.IsRadical := by
    rintro x ⟨n, hn⟩
    rw [m] at hn ⊢
    refine B.eq_zero (n := n + 1) ?_
    linear_combination (B.s (pb p) ^ n * x) * hn
  let u : B ⟶ B.quotientByRadical I hI := ⟨Ideal.Quotient.mk I, rfl⟩
  have k : ∀ b, u.f b = 0 → B.s (pb p) * b = 0 := fun b h => Ideal.Quotient.eq_zero_iff_mem.1 h
  have su : Function.Surjective u.f := Ideal.Quotient.mk_surjective
  have k' : ∀ b, u.f b = 0 → ∀ x : Fl p, nF x < 1 → B.s x * b = 0 := fun b h x hx =>
    B.tors (k := 1) (by rw [pow_one, k b h]) hx
  refine ⟨_, u, fun x hx => ?_, su, k', ⟨fun y => ?_, fun x hx b hb => ?_⟩, by simp,
    fun D hD b _ => ?_⟩
  · obtain ⟨x, rfl⟩ := su x
    rw [← u.s, ← map_mul] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((m _).2
      (B.tors (k := 2) (by linear_combination k _ hx) tiltNorm_pFlat_lt_one))
  · obtain ⟨x, rfl⟩ := su y
    exact ⟨x, by simp⟩
  · obtain ⟨c, e⟩ := Pf.mem_pFlatIdeal_iff_dvd.1 hb
    obtain ⟨c, rfl⟩ := su c
    have := k' (b - B.s (pb p) * c) (by simp [e]) x hx
    exact Pf.mem_pFlatIdeal_iff_dvd.2 ⟨B.s x * c, by linear_combination this⟩
  · refine ⟨⟨Ideal.Quotient.lift I b.f fun a ha => hD _ ?_, b.hs⟩, rfl, fun y hy => Pf.hom_ext fun x => ?_⟩
    · rw [← b.s, ← map_mul, (m _).1 ha, map_zero]
    · obtain ⟨x, rfl⟩ := su x
      subst hy; rfl
def Pf.loc (B : Pf p) (x : B.T) : Pf p :=
  Pf.of (Localization.Away x) ((algebraMap B.T _).comp B.s)
    (bij_of (p0 ((algebraMap B.T _).comp B.s)) fun y => by
      obtain ⟨⟨b, s⟩, h⟩ := IsLocalization.surj (Submonoid.powers x) y
      obtain ⟨v, hv⟩ := (IsLocalization.map_units (Localization.Away x) s).exists_right_inv
      refine ⟨algebraMap B.T _ (B.φ.symm (b * s ^ (p - 1))) * v, ?_⟩
      rw [mul_pow, ← map_pow, B.symm_pow, map_mul, ← h, map_pow, mul_assoc y,
        mul_pow_sub_one (Fact.out : p.Prime).ne_zero, mul_assoc, ← mul_pow, hv]
      simp)
instance (B : Pf p) (x : B.T) : Algebra B.T (B.loc x).T :=
  inferInstanceAs (Algebra B.T (Localization.Away x))
instance (B : Pf p) (x : B.T) : IsLocalization.Away x (B.loc x).T :=
  inferInstanceAs (IsLocalization.Away x (Localization.Away x))
def Pf.toLoc (B : Pf p) (x : B.T) : B ⟶ B.loc x := ⟨algebraMap _ _, rfl⟩
theorem Pf.loc_unit (B : Pf p) (x : B.T) : IsUnit ((B.toLoc x).f x) :=
  IsLocalization.Away.algebraMap_isUnit x
theorem Pf.loc_zero (B : Pf p) (x y : B.T) : (B.toLoc x).f y = 0 ↔ ∃ n, x ^ n * y = 0 := by
  refine (IsLocalization.map_eq_zero_iff (Submonoid.powers x) _ y).trans ⟨?_, ?_⟩
  · rintro ⟨⟨_, n, rfl⟩, h⟩; exact ⟨n, h⟩
  · rintro ⟨n, h⟩; exact ⟨⟨_, n, rfl⟩, h⟩
theorem Pf.loc_lift {B D : Pf p} (x : B.T) (b : B ⟶ D) (h : IsUnit (b.f x)) :
    ∃ c : B.loc x ⟶ D, B.toLoc x ≫ c = b :=
  have e : (IsLocalization.Away.lift (S := (B.loc x).T) x h).comp (algebraMap _ _) = b.f :=
    IsLocalization.Away.lift_comp x h
  ⟨⟨IsLocalization.Away.lift x h, (congrArg (·.comp B.s) e).trans b.hs⟩, Pf.Hom.ext e⟩
theorem Pf.exists_perfection_of_algebra (B : Pf p) {S : Type} [CommRing S] (j : B.T →+* S) :
    ∃ (Y : Pf p) (i : S →+* Y.T) (u : B ⟶ Y), u.f = i.comp j ∧
      (∀ y, ∃ n x, i x = y ^ p ^ n) ∧ (∀ x, i x = 0 → IsNilpotent x) ∧
      ∀ (C : Pf p) (b : B ⟶ C) (g : S →+* C.T), g.comp j = b.f → ∃ c : Y ⟶ C, u ≫ c = b := by
  cases subsingleton_or_nontrivial S
  · refine ⟨Pf.of S (j.comp B.s) ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨x, Subsingleton.elim _ _⟩⟩,
      RingHom.id _, ⟨j, rfl⟩, rfl, fun y => ⟨0, y, by simp⟩, fun x _ => ⟨1, Subsingleton.elim _ _⟩,
      fun C b g h => ⟨⟨g, ?_⟩, Pf.Hom.ext h⟩⟩
    rw [← b.hs, ← h]; rfl
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (p0 (j.comp B.s))
  let i := PerfectClosure.of S p
  refine ⟨Pf.of (PerfectClosure S p) ((i.comp j).comp B.s) (frobeniusEquiv _ p).bijective, i,
    ⟨i.comp j, rfl⟩, rfl, fun y => ?_, fun x h => pNilradical_le_nilradical
      (IsPRadical.ker_le i p h), fun C b g h => ?_⟩
  · obtain ⟨n, x, e⟩ := IsPRadical.pow_mem i p y
    exact ⟨n, x, e⟩
  cases subsingleton_or_nontrivial C.T
  · exact ⟨⟨⟨⟨⟨fun _ => 0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, rfl,
      fun _ _ => Subsingleton.elim _ _⟩, RingHom.ext fun _ => Subsingleton.elim _ _⟩,
      Pf.hom_ext fun _ => Subsingleton.elim _ _⟩
  have : CharP C.T p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (p0 C.s)
  have : PerfectRing C.T p := ⟨C.perf⟩
  have e : ((PerfectRing.lift i g p).comp i).comp j = b.f := by rw [PerfectRing.lift_comp, h]
  exact ⟨⟨PerfectRing.lift i g p, (congrArg (·.comp B.s) e).trans b.hs⟩, Pf.Hom.ext e⟩
theorem Pf.faithfullyFlat_perfection {B Y : Pf p} {S : Type} [CommRing S] [Algebra B.T S]
    [Module.FaithfullyFlat B.T S] (i : S →+* Y.T) (u : B ⟶ Y) (hu : u.f = i.comp (algebraMap _ _))
    (h1 : ∀ y, ∃ n x, i x = y ^ p ^ n) (h2 : ∀ x, i x = 0 → IsNilpotent x) :
    u.f.FaithfullyFlat := by
  rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
  have pS : (p : S) = 0 := p0 ((algebraMap B.T S).comp B.s)
  have hu' : ∀ b, u.f b = i (algebraMap _ _ b) := fun b => by rw [hu]; rfl
  constructor
  · let _ := u.f.toAlgebra
    refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hr => ?_
    choose n z hz using fun a => h1 (x a)
    let N := ∑ a, n a
    have hN : ∀ a, n a ≤ N := fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have hz' : ∀ a, i (z a ^ p ^ (N - n a)) = x a ^ p ^ N := fun a => by
      rw [map_pow, hz, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (hN a)]
    obtain ⟨m, hm⟩ := h2 (∑ a, algebraMap _ _ (f a ^ p ^ N) * z a ^ p ^ (N - n a)) (by
      have := congrArg (frn (p0 Y.s) N) hr
      rw [map_sum, map_zero] at this
      rw [map_sum, ← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, hz', ← hu', iterateFrobeniusOfZero_apply, map_pow, ← mul_pow]; rfl)
    have hm' := pow_eq_zero_of_le (Nat.lt_pow_self (n := m) (Fact.out : p.Prime).one_lt).le hm
    rw [← iterateFrobeniusOfZero_apply pS, map_sum] at hm'
    obtain ⟨k, c, y, e1, e2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := B.T)
      (f := fun a => f a ^ p ^ (N + m)) (x := fun a => (z a ^ p ^ (N - n a)) ^ p ^ m) (by
        rw [← hm']
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [iterateFrobeniusOfZero_apply, mul_pow, ← map_pow, ← pow_mul (f a), ← pow_add, Algebra.smul_def])
    choose c' hc' using fun a j => (B.pow_bij (N + m)).2 (c a j)
    choose y' hy' using fun j => (Y.pow_bij (N + m)).2 (i (y j))
    simp only at hc' hy' e1 e2
    refine ⟨k, c', y', fun a => (Y.pow_bij (N + m)).1 ?_, fun j => (B.pow_bij (N + m)).1 ?_⟩
    · simp only
      rw [← iterateFrobeniusOfZero_apply (p0 Y.s) _ (∑ _, _), map_sum, pow_add, pow_mul, ← hz', ← map_pow, e1, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iterateFrobeniusOfZero_apply, ← hc', Algebra.smul_def, map_mul, ← hu', ← hy', map_pow, ← mul_pow]; rfl
    · simp only
      rw [← iterateFrobeniusOfZero_apply (p0 B.s), ← iterateFrobeniusOfZero_apply (p0 B.s), map_zero, map_sum, ← e2 j]
      exact Finset.sum_congr rfl fun a _ => by rw [iterateFrobeniusOfZero_apply, mul_pow, hc']
  · intro q
    obtain ⟨q', rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := S) q
    obtain ⟨q'', rfl⟩ := (PrimeSpectrum.isHomeomorph_comap i (fun y => by
      obtain ⟨n, x, e⟩ := h1 y
      exact ⟨_, pow_pos (Fact.out : p.Prime).pos n, x, e⟩) h2).surjective q'
    exact ⟨q'', by rw [hu]; rfl⟩
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open D
namespace D
theorem core {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {h w : K} {g f : R}
    (hg : algebraMap R K g * h = algebraMap R K f) (P Q : R[X]) (e : ℕ) (hP : w = aeval h P)
    (hQ : h ^ e * w = aeval h Q) (hd : Q.natDegree ≤ e) :
    ∃ D, ∀ j, algebraMap R K g ^ D * w ^ j ∈ (algebraMap R K).range := by
  let D := e + P.natDegree
  let N : Submodule R K := Submodule.span R ((h ^ ·) '' Set.Iic D)
  have hN : ∀ (F : R[X]) (i : ℕ), i + F.natDegree ≤ D → h ^ i * aeval h F ∈ N := fun F i hi => by
    rw [aeval_eq_sum_range, Finset.mul_sum]
    refine N.sum_mem fun a ha => ?_
    rw [mul_smul_comm, ← pow_add]
    exact N.smul_mem _ (Submodule.subset_span ⟨_, by
      have := Finset.mem_range.1 ha
      simp only [Set.mem_Iic]; omega, rfl⟩)
  have h1 : ∀ x ∈ N, w * x ∈ N := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Set.mem_Iic] at hi ⊢
      rcases le_total i e with l | l
      · rw [mul_comm, hP]; exact hN _ _ (by omega)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le l
        rw [pow_add, ← mul_assoc, mul_comm w, hQ, mul_comm]; exact hN _ _ (by omega)
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact N.add_mem a b
    | smul r x _ a => rw [mul_smul_comm]; exact N.smul_mem _ a
  have h2 : ∀ x ∈ N, algebraMap R K g ^ D * x ∈ (algebraMap R K).range := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Set.mem_Iic.1 hi)
      exact ⟨g ^ c * f ^ i, by simp only [hc, map_mul, map_pow, ← hg]; ring⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact add_mem a b
    | smul r x _ a => rw [Algebra.smul_def, mul_left_comm]; exact mul_mem ⟨r, rfl⟩ a
  refine ⟨D, fun j => h2 _ ?_⟩
  induction j with
  | zero => exact Submodule.subset_span ⟨0, by simp, by simp⟩
  | succ j ih => rw [pow_succ']; exact h1 _ ih
theorem laurent {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {h v : K} (hv : h * v = 1)
    {z : K} (hz : z ∈ Algebra.adjoin R {h, v}) :
    ∃ P Q : R[X], z = aeval h P + aeval v Q := by
  have key : ∀ {h v : K}, h * v = 1 → ∀ P Q : R[X], ∃ P' Q' : R[X],
      h * (aeval h P + aeval v Q) = aeval h P' + aeval v Q' := fun {h v} hv P Q =>
    ⟨X * P + X * C (Q.coeff 0), Q.divX, by
      conv_lhs => rw [← Q.divX_mul_X_add]
      simp only [map_add, map_mul, aeval_X, aeval_C]
      linear_combination (aeval v Q.divX) * hv⟩
  have : ∀ P Q : R[X], ∃ P' Q' : R[X], z * (aeval h P + aeval v Q) = aeval h P' + aeval v Q' := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact key hv
      · intro P Q
        obtain ⟨a, b, e⟩ := key ((mul_comm _ _).trans hv) Q P
        exact ⟨b, a, by rw [add_comm, e, add_comm]⟩
    | algebraMap r => exact fun P Q => ⟨C r * P, C r * Q, by simp [mul_add]⟩
    | add x y _ _ a b =>
      intro P Q
      obtain ⟨a1, a2, e⟩ := a P Q
      obtain ⟨b1, b2, e'⟩ := b P Q
      exact ⟨a1 + b1, a2 + b2, by rw [add_mul, e, e', map_add, map_add]; ring⟩
    | mul x y _ _ a b =>
      intro P Q
      obtain ⟨b1, b2, e'⟩ := b P Q
      obtain ⟨a1, a2, e⟩ := a b1 b2
      exact ⟨a1, a2, by rw [mul_assoc, e', e]⟩
  simpa using this 1 0
end D
def Pf.rad (K : Pf p) (A : Subring K.T) : Subring K.T where
  carrier := {x | ∃ n, ∀ m, n ≤ m → x ^ p ^ m ∈ A}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, fun m _ => by rw [← iterateFrobeniusOfZero_apply (p0 K.s), map_zero]; exact A.zero_mem⟩
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun m h => by rw [mul_pow]; exact mul_mem (ha _ (by omega)) (hb _ (by omega))⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun m h => ?_⟩
    rw [← iterateFrobeniusOfZero_apply (p0 K.s), map_add, iterateFrobeniusOfZero_apply, iterateFrobeniusOfZero_apply]
    exact add_mem (ha _ (by omega)) (hb _ (by omega))
  neg_mem' := by
    rintro x ⟨a, ha⟩
    refine ⟨a, fun m h => ?_⟩
    rw [← iterateFrobeniusOfZero_apply (p0 K.s), map_neg, iterateFrobeniusOfZero_apply]
    exact neg_mem (ha _ h)
theorem Pf.mem_rad {K : Pf p} {A : Subring K.T} {x : K.T} : x ∈ K.rad A ↔ ∃ n, x ^ p ^ n ∈ A :=
  ⟨fun ⟨n, h⟩ => ⟨n, h n le_rfl⟩, fun ⟨n, h⟩ => ⟨n, fun m l => by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
    rw [pow_add, pow_mul]; exact pow_mem h _⟩⟩
theorem Pf.root_mem {B K : Pf p} (f : B.T →+* K.T) {x : K.T} {n : ℕ} (h : x ^ p ^ n ∈ f.range) :
    x ∈ f.range := by
  obtain ⟨b, e⟩ := h
  obtain ⟨c, rfl⟩ := (B.pow_bij n).2 b
  exact ⟨c, (K.pow_bij n).1 (by simpa using e)⟩
def Pf.adj {B K : Pf p} (b : B ⟶ K) (H : Set K.T) : Subring K.T := Subring.closure (Set.range b.f ∪ H)
def Pf.mod {B K : Pf p} (b : B ⟶ K) (H : Set K.T) : Pf p :=
  Pf.of (K.rad (Pf.adj b H)) ((b.f.codRestrict _ fun x => Pf.mem_rad.2
      ⟨0, Subring.subset_closure (Or.inl ⟨x, by simp⟩)⟩).comp B.s)
    (have := isReduced_of_injective (K.rad (Pf.adj b H)).subtype Subtype.val_injective
     bij_of (Subtype.ext (p0 K.s)) fun x => by
      obtain ⟨n, hn⟩ := Pf.mem_rad.1 x.2
      exact ⟨⟨K.φ.symm x, Pf.mem_rad.2 ⟨n + 1, by rwa [pow_succ', pow_mul, K.symm_pow]⟩⟩,
        Subtype.ext (K.symm_pow _)⟩)
def Pf.toMod {B K : Pf p} (b : B ⟶ K) (H : Set K.T) : B ⟶ Pf.mod b H := ⟨b.f.codRestrict _ _, rfl⟩
def Pf.modι {B K : Pf p} (b : B ⟶ K) (H : Set K.T) : Pf.mod b H ⟶ K := ⟨Subring.subtype _, b.hs⟩
def Pf.el {B K : Pf p} {b : B ⟶ K} {H : Set K.T} (z : K.T) (hz : z ∈ Pf.adj b H) : (Pf.mod b H).T :=
  ⟨z, Pf.mem_rad.2 ⟨0, by simpa⟩⟩
theorem Pf.torsionFree_of_isUnit_pFlat {K : Pf p} (h : IsUnit (K.s (pb p))) : K.IsTiltParameterTorsionFree := fun _ e => h.mul_right_eq_zero.1 e
theorem Pf.IsTiltParameterTorsionFree.of_inj {B K : Pf p} (h : K.IsTiltParameterTorsionFree) (b : B ⟶ K) (hb : Function.Injective b.f) : B.IsTiltParameterTorsionFree :=
  fun x e => hb (by rw [map_zero]; exact h _ (by rw [← b.s, ← map_mul, e, map_zero]))
theorem Pf.IsTiltParameterTorsionFree.pow {B : Pf p} (h : B.IsTiltParameterTorsionFree) {x : B.T} {n : ℕ} (e : B.s (pb p) ^ n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa using e
  | succ n ih => exact ih (h _ (by linear_combination e))
theorem Pf.IsTiltParameterTorsionFree.loc_inj {B : Pf p} (h : B.IsTiltParameterTorsionFree) : Function.Injective (B.toLoc (B.s (pb p))).f :=
  (injective_iff_map_eq_zero _).2 fun _ e => let ⟨_, e⟩ := (B.loc_zero _ _).1 e; h.pow e
structure Pf.Gen {B K : Pf p} (b : B ⟶ K) (R : Set (B.T × B.T)) (H : Set K.T) : Prop where
  ut : IsUnit (K.s (pb p))
  ug : ∀ r ∈ R, IsUnit (b.f r.1)
  h1 : ∀ r ∈ R, ∃ h ∈ H, b.f r.1 * h = b.f r.2
  h2 : ∀ h ∈ H, ∃ r ∈ R, b.f r.1 * h = b.f r.2
  lift : ∀ (D : Pf p) (d : B ⟶ D), IsUnit (D.s (pb p)) → (∀ r ∈ R, d.f r.1 ∣ d.f r.2) →
    ∃ c, b ≫ c = d
theorem Pf.Gen.rat {B K : Pf p} {b : B ⟶ K} {R : Set (B.T × B.T)} {H : Set K.T}
    (G : Pf.Gen b R H) : Pf.IsRat (Pf.toMod b H) R := by
  constructor
  · intro r hr
    obtain ⟨h, hh, e⟩ := G.h1 r hr
    exact ⟨⟨h, Pf.mem_rad.2 ⟨0, Subring.subset_closure (Or.inr (by simpa))⟩⟩, Subtype.ext e.symm⟩
  intro D hD d hd
  let l := D.toLoc (D.s (pb p))
  have li : Function.Injective l.f := hD.loc_inj
  obtain ⟨c, hc⟩ := G.lift _ (d ≫ l) (by rw [← l.s]; exact D.loc_unit _) fun r hr => map_dvd l.f (hd r hr)
  have hc' : ∀ x, c.f (b.f x) = l.f (d.f x) := fun x => congrArg (fun k => k.f x) hc
  have ug : ∀ r ∈ R, IsUnit (l.f (d.f r.1)) := fun r hr => hc' _ ▸ (G.ug r hr).map c.f
  have key : ∀ y : Pf.mod b H ⟶ D, Pf.toMod b H ≫ y = d → ∀ x, l.f (y.f x) = c.f x.1 := by
    intro y hy x
    have hy' : ∀ x, y.f ((Pf.toMod b H).f x) = d.f x := fun x => congrArg (fun k => k.f x) hy
    obtain ⟨n, hn⟩ := Pf.mem_rad.1 x.2
    have : ∀ z (hz : z ∈ Pf.adj b H), l.f (y.f (Pf.el z hz)) = c.f z := by
      intro z hz
      induction hz using Subring.closure_induction with
      | mem z hz =>
        rcases hz with ⟨z, rfl⟩ | hz
        · exact (congrArg l.f (hy' z)).trans (hc' z).symm
        · obtain ⟨r, hr, e⟩ := G.h2 z hz
          refine (ug r hr).mul_left_cancel ?_
          conv_rhs => rw [← hc', ← map_mul, e, hc', ← hy']
          rw [← hy', ← map_mul, ← map_mul]
          exact congrArg (fun a => l.f (y.f a)) (Subtype.ext e)
      | zero => exact (map_zero (l.f.comp y.f)).trans (map_zero _).symm
      | one => exact (map_one (l.f.comp y.f)).trans (map_one _).symm
      | add _ _ h h' a b => rw [map_add, ← a, ← b]; exact map_add (l.f.comp y.f) (Pf.el _ h) (Pf.el _ h')
      | neg _ h a => rw [map_neg, ← a]; exact map_neg (l.f.comp y.f) (Pf.el _ h)
      | mul _ _ h h' a b => rw [map_mul, ← a, ← b]; exact map_mul (l.f.comp y.f) (Pf.el _ h) (Pf.el _ h')
    refine (Pf.pow_bij _ n).1 ?_
    simp only
    rw [← map_pow, ← map_pow, ← map_pow, ← this _ hn]; rfl
  have mem : ∀ x : (Pf.mod b H).T, c.f x.1 ∈ l.f.range := fun x => by
    obtain ⟨n, hn⟩ := Pf.mem_rad.1 x.2
    refine Pf.root_mem (n := n) _ ?_
    rw [← map_pow]
    refine (Subring.closure_le (t := l.f.range.comap c.f)).2 ?_ hn
    rintro z (⟨z, rfl⟩ | hz)
    · exact ⟨_, (hc' z).symm⟩
    · obtain ⟨r, hr, e⟩ := G.h2 z hz
      obtain ⟨y, hy⟩ := hd r hr
      exact ⟨y, (ug r hr).mul_left_cancel (by rw [← map_mul, ← hy, ← hc', ← hc', ← map_mul, e])⟩
  let e := RingEquiv.ofBijective l.f.rangeRestrict ⟨fun _ _ h => li (congrArg Subtype.val h),
    l.f.rangeRestrict_surjective⟩
  let y : (Pf.mod b H).T →+* D.T :=
    e.symm.toRingHom.comp ((c.f.comp (Pf.modι b H).f).codRestrict _ mem)
  have hy : ∀ x, l.f (y x) = c.f x.1 := fun x => congrArg Subtype.val (e.apply_symm_apply ⟨_, mem x⟩)
  have hy' : y.comp (Pf.toMod b H).f = d.f := RingHom.ext fun x => li ((hy _).trans (hc' x))
  exact ⟨⟨y, (congrArg (·.comp B.s) hy').trans d.hs⟩, Pf.Hom.ext hy', fun z hz =>
    Pf.hom_ext fun x => li ((key z hz x).trans (hy x).symm)⟩
theorem Pf.Gen.cmp {B K B' : Pf p} {b : B ⟶ K} {R : Set (B.T × B.T)} {H : Set K.T}
    (G : Pf.Gen b R H) {a : B ⟶ B'} (r : Pf.IsRat a R) : ∃ c : B' ⟶ K, a ≫ c = b ∧
      (∀ y, c.f y = 0 → ∀ x : Fl p, nF x < 1 → B'.s x * y = 0) ∧
      ∀ z, z ∈ c.f.range ↔ ∃ n, z ^ p ^ n ∈ Pf.adj b H := by
  have tf : (Pf.mod b H).IsTiltParameterTorsionFree := (Pf.torsionFree_of_isUnit_pFlat G.ut).of_inj (Pf.modι b H) Subtype.val_injective
  obtain ⟨c, hc, -⟩ := r.univ _ tf _ G.rat.dvd
  obtain ⟨Q, u, tQ, su, ku, -, ru⟩ := D.bar p B'
  have hd : ∀ x ∈ R, (a ≫ u).f x.1 ∣ (a ≫ u).f x.2 := fun x hx => map_dvd u.f (r.dvd x hx)
  obtain ⟨d, hd', -⟩ := G.rat.univ _ tQ (a ≫ u) hd
  have e1 : c ≫ d = u := (r.univ _ tQ (a ≫ u) hd).unique (by rw [← Category.assoc, hc, hd']) rfl
  obtain ⟨c', hc', -⟩ := ru.univ _ tf c (by simp)
  have e2 : d ≫ c' = 𝟙 _ := (G.rat.univ _ tf _ G.rat.dvd).unique
    (by rw [← Category.assoc, hd', Category.assoc, hc', hc]) (Category.comp_id _)
  refine ⟨c ≫ Pf.modι b H, by rw [← Category.assoc, hc]; rfl, fun y hy => ku y ?_, fun z => ?_⟩
  · have : c.f y = 0 := Subtype.ext hy
    rw [← e1, Pf.comp_f, this, map_zero]
  · refine ⟨fun ⟨y, e⟩ => e ▸ Pf.mem_rad.1 (c.f y).2, fun h => ?_⟩
    obtain ⟨y, hy⟩ := su (d.f ⟨z, Pf.mem_rad.2 h⟩)
    refine ⟨y, ?_⟩
    rw [← hc', Pf.comp_f, Pf.comp_f, hy]
    exact congrArg (fun k : Pf.mod b H ⟶ Pf.mod b H => (k.f ⟨z, Pf.mem_rad.2 h⟩).1) e2
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open D
theorem Pf.adj1 {B K : Pf p} {b : B ⟶ K} {h z : K.T} :
    z ∈ Pf.adj b {h} ↔ ∃ P : B.T[X], P.eval₂ b.f h = z := by
  let _ := b.f.toAlgebra
  refine (Algebra.mem_adjoin_iff (R := B.T)).symm.trans ?_
  rw [Algebra.adjoin_singleton_eq_range_aeval]; rfl
theorem Pf.adj2 {B K : Pf p} {b : B ⟶ K} {h v z : K.T} (e : h * v = 1) (hz : z ∈ Pf.adj b {h, v}) :
    ∃ P Q : B.T[X], z = P.eval₂ b.f h + Q.eval₂ b.f v :=
  let _ := b.f.toAlgebra
  laurent (R := B.T) e (Algebra.mem_adjoin_iff.2 hz)
structure Pf.GenericFibreTriple {B K K' : Pf p} (f g : B.T) (ι : B ⟶ K) (ρ : K ⟶ K') (h : K.T) (v : K'.T) :
    Prop where
  hh : ι.f g * h = ι.f f
  hv : ρ.f h * v = 1
  k0 : ∀ y, ι.f y = 0 → ∀ x : Fl p, nF x < 1 → B.s x * y = 0
  k1 : ∀ y, ρ.f y = 0 → ∃ n, h ^ n * y = 0
  g1 : Pf.Gen ι {(g, f)} {h}
  g2 : Pf.Gen (ι ≫ ρ) {(f, g)} {v}
  g12 : Pf.Gen (ι ≫ ρ) {(g, f), (f, g)} {ρ.f h, v}
theorem Pf.exists_genericFibreTriple {B : Pf p} (f : B.T) {g : B.T} {k : ℕ} (hg : g ∣ B.s (pb p) ^ k) :
    ∃ (K K' : Pf p) (ι : B ⟶ K) (ρ : K ⟶ K') (h : K.T) (v : K'.T), Pf.GenericFibreTriple f g ι ρ h v := by
  let ι := B.toLoc (B.s (pb p))
  have ug : ∀ {D : Pf p} (d : B ⟶ D), IsUnit (D.s (pb p)) → IsUnit (d.f g) := fun d u =>
    isUnit_of_dvd_unit (by simpa using map_dvd d.f hg) (u.pow k)
  have ut : IsUnit ((B.loc _).s (pb p)) := B.loc_unit (B.s (pb p))
  obtain ⟨h, hh⟩ := (ug ι ut).dvd (a := ι.f f)
  let ρ := Pf.toLoc _ h
  obtain ⟨v, hv⟩ := (Pf.loc_unit _ h).exists_right_inv
  have ut' : IsUnit ((Pf.loc _ h).s (pb p)) := by rw [← ρ.s]; exact ut.map _
  have e1 : (ι ≫ ρ).f g * ρ.f h = (ι ≫ ρ).f f := by simp [hh]
  have e2 : (ι ≫ ρ).f f * v = (ι ≫ ρ).f g := by rw [← e1, mul_assoc, hv, mul_one]
  have uf : IsUnit ((ι ≫ ρ).f f) := e1 ▸ (ug _ ut').mul (Pf.loc_unit _ h)
  have l0 : ∀ (D : Pf p) (d : B ⟶ D), IsUnit (D.s (pb p)) → ∃ c, ι ≫ c = d := fun D d u =>
    Pf.loc_lift _ d (by rwa [d.s])
  have l1 : ∀ (D : Pf p) (d : B ⟶ D), IsUnit (D.s (pb p)) → d.f f ∣ d.f g →
      ∃ c, (ι ≫ ρ) ≫ c = d := fun D d u hd => by
    obtain ⟨c, rfl⟩ := l0 D d u
    have := isUnit_of_dvd_unit hd (ug _ u)
    rw [Pf.comp_f, hh, map_mul] at this
    obtain ⟨c', rfl⟩ := Pf.loc_lift h c (isUnit_of_mul_isUnit_right this)
    exact ⟨c', Category.assoc _ _ _⟩
  refine ⟨_, _, ι, ρ, h, v, hh.symm, hv, fun y hy x hx => ?_, fun y hy => (Pf.loc_zero _ _ _).1 hy,
    ⟨ut, by simpa using ug ι ut, by simpa using hh.symm, by simpa using hh.symm,
      fun D d u _ => l0 D d u⟩,
    ⟨ut', by simpa using uf, by simpa using e2, by simpa using e2,
      fun D d u hd => l1 D d u (hd (f, g) rfl)⟩,
    ⟨ut', ?_, ?_, ?_, fun D d u hd => l1 D d u (hd (f, g) (by simp))⟩⟩
  · obtain ⟨n, e⟩ := (Pf.loc_zero _ _ _).1 hy
    exact B.tors e hx
  · rintro _ (rfl | rfl)
    exacts [ug _ ut', uf]
  · rintro _ (rfl | rfl)
    exacts [⟨_, by simp, e1⟩, ⟨_, by simp, e2⟩]
  · rintro _ (rfl | rfl)
    exacts [⟨(g, f), by simp, e1⟩, ⟨(f, g), by simp, e2⟩]
theorem Pf.exL {B : Pf p} (f : B.T) {g : B.T} {k : ℕ} (hg : g ∣ B.s (pb p) ^ k) :
    ∃ L : B.LaurentCoverData, L.f = f ∧ L.g = g := by
  obtain ⟨K, K', ι, ρ, h, v, S⟩ := Pf.exists_genericFibreTriple f hg
  have tf : (Pf.mod (ι ≫ ρ) {ρ.f h, v}).IsTiltParameterTorsionFree :=
    (Pf.torsionFree_of_isUnit_pFlat S.g12.ut).of_inj (Pf.modι _ _) Subtype.val_injective
  obtain ⟨b1, e1, -⟩ := S.g1.rat.univ _ tf _ fun r hr => S.g12.rat.dvd r (Or.inl hr)
  obtain ⟨b2, e2, -⟩ := S.g2.rat.univ _ tf _ fun r hr => S.g12.rat.dvd r (Or.inr hr)
  exact ⟨⟨f, g, k, hg, _, _, _, _, _, b1, b2, e1.trans e2.symm, S.g1.rat, S.g2.rat,
    e1 ▸ S.g12.rat⟩, rfl, rfl⟩
section
variable {B K K' : Pf p} {f g : B.T} {ι : B ⟶ K} {ρ : K ⟶ K'} {h : K.T} {v : K'.T}
theorem Pf.evD (ι : B ⟶ K) (ρ : K ⟶ K') (h : K.T) (P : B.T[X]) :
    ρ.f (P.eval₂ ι.f h) = P.eval₂ (ι ≫ ρ).f (ρ.f h) := hom_eval₂ _ _ _ _
theorem Pf.GenericFibreTriple.star (S : Pf.GenericFibreTriple f g ι ρ h v) {k : ℕ} (hg : g ∣ B.s (pb p) ^ k) {z : K.T}
    (h1 : ∃ n, z ^ p ^ n ∈ Pf.adj ι {h}) (h2 : ∃ n, ρ.f z ^ p ^ n ∈ Pf.adj (ι ≫ ρ) {v})
    {x : Fl p} (hx : nF x < 1) : K.s x * z ∈ ι.f.range := by
  obtain ⟨n1, h1⟩ := Pf.mem_rad.2 h1
  obtain ⟨n2, h2⟩ := Pf.mem_rad.2 h2
  obtain ⟨P, hP⟩ := Pf.adj1.1 (h1 (n1 + n2) (by omega))
  obtain ⟨Q, hQ⟩ := Pf.adj1.1 (h2 (n1 + n2) (by omega))
  let _ : Invertible v := ⟨ρ.f h, S.hv, (mul_comm _ _).trans S.hv⟩
  have e := eval₂_reverse_mul_pow (ι ≫ ρ).f v Q
  change eval₂ _ (ρ.f h) _ * _ = _ at e
  obtain ⟨r, hr⟩ := S.k1 (h ^ Q.natDegree * z ^ p ^ (n1 + n2) - Q.reverse.eval₂ ι.f h) (by
    rw [map_sub, map_mul, map_pow, map_pow, ← hQ, ← e, Pf.evD, mul_left_comm, ← mul_pow, S.hv]
    simp)
  let _ := ι.f.toAlgebra
  obtain ⟨D, hD⟩ := core (R := B.T) S.hh P (X ^ r * Q.reverse) (r + Q.natDegree) hP.symm (by
    rw [map_mul, map_pow, aeval_X]
    change _ = _ * eval₂ ι.f h _
    linear_combination hr) (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le r)
      Q.reverse_natDegree_le))
  obtain ⟨N, hN⟩ := big hx (k * D)
  obtain ⟨c, hc⟩ := hN (n1 + n2 + N) (by omega)
  obtain ⟨c', hc'⟩ := hg
  obtain ⟨b, hb⟩ := hD (p ^ N)
  refine Pf.root_mem (n := n1 + n2 + N) _ ⟨c' ^ D * B.s c * b, ?_⟩
  change ι.f b = ι.f g ^ D * _ at hb
  rw [mul_pow, ← map_pow, hc, ← ι.s, map_mul B.s, map_pow B.s, pow_mul, hc', pow_add p _ N, pow_mul]
  simp only [map_mul, map_pow, hb]
  ring
theorem Pf.GenericFibreTriple.sum (S : Pf.GenericFibreTriple f g ι ρ h v) {z : K'.T}
    (hz : ∃ n, z ^ p ^ n ∈ Pf.adj (ι ≫ ρ) {ρ.f h, v}) : ∃ z1 z2, z = ρ.f z1 - z2 ∧
      (∃ n, z1 ^ p ^ n ∈ Pf.adj ι {h}) ∧ ∃ n, z2 ^ p ^ n ∈ Pf.adj (ι ≫ ρ) {v} := by
  obtain ⟨n, hz⟩ := hz
  obtain ⟨P, Q, e⟩ := Pf.adj2 S.hv hz
  obtain ⟨z1, h1⟩ := (K.pow_bij n).2 (P.eval₂ ι.f h)
  obtain ⟨z2, h2⟩ := (K'.pow_bij n).2 ((-Q).eval₂ (ι ≫ ρ).f v)
  refine ⟨z1, z2, (K'.pow_bij n).1 ?_, ⟨n, Pf.adj1.2 ⟨_, h1.symm⟩⟩, ⟨n, Pf.adj1.2 ⟨_, h2.symm⟩⟩⟩
  simp only at h1 h2 ⊢
  rw [e, ← iterateFrobeniusOfZero_apply (p0 K'.s), map_sub, iterateFrobeniusOfZero_apply, iterateFrobeniusOfZero_apply, h2, ← map_pow, h1, Pf.evD, eval₂_neg,
    sub_neg_eq_add]
end
variable (p) in
theorem D.mv : D.MayerVietoris₄ p := by
  intro B L x hx
  obtain ⟨K, K', ι, ρ, h, v, S⟩ := Pf.exists_genericFibreTriple L.f L.hg
  obtain ⟨c1, e1, k1, r1⟩ := S.g1.cmp L.r1
  obtain ⟨c2, e2, k2, r2⟩ := S.g2.cmp L.r2
  obtain ⟨c12, e12, k12, r12⟩ := S.g12.cmp L.r12
  have tf := Pf.torsionFree_of_isUnit_pFlat S.g2.ut
  have w1 : L.b1 ≫ c12 = c1 ≫ ρ := (L.r1.univ _ tf (ι ≫ ρ) fun r hr => by
    rw [← e1, Category.assoc]; exact map_dvd (c1 ≫ ρ).f (L.r1.dvd r hr)).unique
    (by rw [← Category.assoc, e12]) (by rw [← Category.assoc, e1])
  have w2 : L.b2 ≫ c12 = c2 := (L.r2.univ _ tf (ι ≫ ρ) fun r hr => by
    rw [← e2]; exact map_dvd c2.f (L.r2.dvd r hr)).unique
    (by rw [← Category.assoc, ← L.w, e12]) e2
  have a1 : ∀ y, c1.f (L.a1.f y) = ι.f y := fun y => congrArg (fun k => k.f y) e1
  have a2 : ∀ y, c2.f (L.a2.f y) = ρ.f (ι.f y) := fun y => congrArg (fun k => k.f y) e2
  have b1 : ∀ y, c12.f (L.b1.f y) = ρ.f (c1.f y) := fun y => congrArg (fun k => k.f y) w1
  have b2 : ∀ y, c12.f (L.b2.f y) = c2.f y := fun y => congrArg (fun k => k.f y) w2
  have st : ∀ y1 y2, ρ.f (c1.f y1) = c2.f y2 → ∀ x : Fl p, nF x < 1 → ∃ b, ι.f b = K.s x * c1.f y1 :=
    fun y1 y2 e x hx => S.star L.hg ((r1 _).1 ⟨_, rfl⟩) ((r2 _).1 ⟨_, e.symm⟩) hx
  have su : ∀ z, ∃ y1 y2, c12.f z = ρ.f (c1.f y1) - c2.f y2 := fun z => by
    obtain ⟨z1, z2, e, h1, h2⟩ := S.sum ((r12 _).1 ⟨z, rfl⟩)
    obtain ⟨y1, rfl⟩ := (r1 _).2 h1
    obtain ⟨y2, rfl⟩ := (r2 _).2 h2
    exact ⟨y1, y2, e⟩
  obtain ⟨y, z, hy, hz, rfl⟩ := split hx
  refine ⟨fun c h1 h2 => ?_, fun d1 d2 hd => ?_, fun w => ?_⟩
  · obtain ⟨y1, h1⟩ := Pf.mem_pFlatIdeal_iff_dvd.1 h1
    obtain ⟨y2, h2⟩ := Pf.mem_pFlatIdeal_iff_dvd.1 h2
    have h1' : ι.f c = K.s (pb p) * c1.f y1 := by rw [← a1, h1, map_mul, c1.s]
    obtain ⟨b, hb⟩ := st y1 y2 (S.g2.ut.mul_left_cancel (by
      rw [← c2.s, ← map_mul, ← h2, a2, h1', map_mul, ρ.s, c2.s])) y hy
    have := S.k0 (B.s y * c - B.s (pb p) * b) (by simp [hb, h1']; ring) z hz
    exact Pf.mem_pFlatIdeal_iff_dvd.2 ⟨B.s z * b, by rw [map_mul]; linear_combination this⟩
  · obtain ⟨w, hw⟩ := Pf.mem_pFlatIdeal_iff_dvd.1 hd
    obtain ⟨y1, y2, e⟩ := su w
    have hw' := congrArg c12.f hw
    simp only [map_sub, map_mul, b1, b2, e, Pf.Hom.s] at hw'
    have e' : ρ.f (c1.f (d1 - L.B1.s (pb p) * y1)) = c2.f (d2 - L.B2.s (pb p) * y2) := by
      simp only [map_sub, map_mul, Pf.Hom.s]; linear_combination hw'
    obtain ⟨b, hb⟩ := st _ _ e' y hy
    have t1 := k1 (L.B1.s y * (d1 - L.B1.s (pb p) * y1) - L.a1.f b)
      (by rw [map_sub, a1, hb, map_mul, c1.s, sub_self]) z hz
    have t2 := k2 (L.B2.s y * (d2 - L.B2.s (pb p) * y2) - L.a2.f b)
      (by rw [map_sub, a2, hb, map_mul, c2.s, map_mul, ρ.s, e', sub_self]) z hz
    exact ⟨B.s z * b, Pf.mem_pFlatIdeal_iff_dvd.2 ⟨L.B1.s (y * z) * y1, by
      simp only [map_mul, Pf.Hom.s]; linear_combination t1⟩, Pf.mem_pFlatIdeal_iff_dvd.2 ⟨L.B2.s (y * z) * y2, by
      simp only [map_mul, Pf.Hom.s]; linear_combination t2⟩⟩
  · obtain ⟨y1, y2, e⟩ := su w
    have := k12 (w - (L.b1.f y1 - L.b2.f y2)) (by simp [b1, b2, e]) _ hx
    refine ⟨L.B1.s (y * z) * y1, L.B2.s (y * z) * y2, ?_⟩
    rw [map_mul L.b1.f, map_mul L.b2.f, L.b1.s, L.b2.s, ← mul_sub, ← mul_sub, this]
    exact zero_mem _
variable (p) in
theorem D.universal_mayer_vietoris : D.UniversalMayerVietoris p := D.universalMayerVietoris_of_mayerVietoris (D.mv p)
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open TensorProduct
def Pf.Pure {B Y : Pf p} (u : B ⟶ Y) : Prop := ∀ {A A' : Pf p} (a : B ⟶ A) (g : A ⟶ A') (v : Y ⟶ A'),
  IsPushout u a v g → ∀ N : AddSubgroup A.T, (∀ b n, n ∈ N → a.f b * n ∈ N) →
  ∀ (z : A.T) (k : ℕ) (ys : Fin k → Y.T) (ns : Fin k → A.T), (∀ i, ns i ∈ N) →
  g.f z - ∑ i, v.f (ys i) * g.f (ns i) ∈ A'.tI → ∀ x : Fl p, nF x < 1 → ∃ n ∈ N, A.s x * z - n ∈ A.tI
theorem Pf.tens {B Y A A' : Pf p} {u : B ⟶ Y} {a : B ⟶ A} {v : Y ⟶ A'} {g : A ⟶ A'}
    [Algebra B.T Y.T] [Algebra B.T A.T] (hu : algebraMap B.T Y.T = u.f) (ha : algebraMap B.T A.T = a.f)
    (h : IsPushout u a v g) : ∃ e : Y.T ⊗[B.T] A.T ≃+* A'.T,
      (∀ y, e (y ⊗ₜ 1) = v.f y) ∧ ∀ x, e (1 ⊗ₜ x) = g.f x := by
  have hU : IsPushout (CommRingCat.ofHom (algebraMap B.T Y.T)) (CommRingCat.ofHom (algebraMap B.T A.T))
      (CommRingCat.ofHom v.f) (CommRingCat.ofHom g.f) := by
    rw [hu, ha]; exact h.map (Pf.U p)
  let hT := CommRingCat.isPushout_tensorProduct B.T Y.T A.T
  let e := hT.isoIsPushout _ _ hU
  refine ⟨e.commRingCatIsoToRingEquiv, fun y => ?_, fun x => ?_⟩
  · exact congrArg (fun k => k.hom y) (hT.inl_isoIsPushout_hom _ _ hU)
  · exact congrArg (fun k => k.hom x) (hT.inr_isoIsPushout_hom _ _ hU)
theorem Pf.psum {B Y A A' : Pf p} {u : B ⟶ Y} {a : B ⟶ A} {v : Y ⟶ A'} {g : A ⟶ A'}
    (h : IsPushout u a v g) (z : A'.T) :
    ∃ (k : ℕ) (ys : Fin k → Y.T) (as : Fin k → A.T), z = ∑ i, v.f (ys i) * g.f (as i) := by
  let _ := u.f.toAlgebra
  let _ := a.f.toAlgebra
  obtain ⟨e, e1, e2⟩ := Pf.tens rfl rfl h
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul y x => exact ⟨1, fun _ => y, fun _ => x, by
      rw [Fin.sum_univ_one, ← e1, ← e2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]⟩
  | add w w' ih ih' =>
    obtain ⟨k, ys, as, hk⟩ := ih
    obtain ⟨k', ys', as', hk'⟩ := ih'
    exact ⟨k + k', Fin.append ys ys', Fin.append as as', by
      rw [map_add, hk, hk', Fin.sum_univ_add]; simp⟩
theorem Pf.pure_of_faithfullyFlat {B Y : Pf p} (u : B ⟶ Y) (hu : u.f.FaithfullyFlat) : Pf.Pure u := by
  intro A A' a g v h N hN z k ys ns hns hz x hx
  let _ := u.f.toAlgebra
  let _ := a.f.toAlgebra
  have : Module.FaithfullyFlat B.T Y.T := hu
  obtain ⟨e, e1, e2⟩ := Pf.tens rfl rfl h
  let t := A.s (pb p)
  let N' : Submodule B.T A.T :=
    { carrier := {w | ∃ n ∈ N, ∃ c, w = n + t * c}
      zero_mem' := ⟨0, N.zero_mem, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨n, hn, c, rfl⟩ ⟨n', hn', c', rfl⟩
        exact ⟨n + n', N.add_mem hn hn', c + c', by ring⟩
      smul_mem' := by
        rintro b _ ⟨n, hn, c, rfl⟩
        exact ⟨a.f b * n, hN b n hn, a.f b * c, by rw [Algebra.smul_def]; change a.f b * _ = _; ring⟩ }
  let q := (LinearMap.lTensor Y.T N'.mkQ : Y.T ⊗[B.T] A.T →ₗ[B.T] Y.T ⊗[B.T] (A.T ⧸ N'))
  have qt : ∀ w, q ((1 ⊗ₜ t) * w) = 0 := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul y c =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [q, LinearMap.lTensor_tmul, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero N').2 ⟨0, N.zero_mem, c, by simp⟩, tmul_zero]
    | add w w' i i' => rw [mul_add, map_add, i, i', add_zero]
  obtain ⟨w, hw⟩ := Pf.mem_pFlatIdeal_iff_dvd.1 hz
  have key : q (1 ⊗ₜ z) = 0 := by
    have : (1 : Y.T) ⊗ₜ[B.T] z = ∑ i, ys i ⊗ₜ ns i + (1 ⊗ₜ t) * e.symm w := e.injective (by
      have e3 : ∀ y c, e (y ⊗ₜ c) = v.f y * g.f c := fun y c => by
        rw [← e1, ← e2, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [map_add, map_sum, map_mul, e.apply_symm_apply, e2, e2, show g.f t = A'.s (pb p) from g.s _,
        ← hw]
      simp only [e3]
      ring)
    rw [this, map_add, qt, add_zero, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [q, LinearMap.lTensor_tmul, Submodule.mkQ_apply]
    rw [(Submodule.Quotient.mk_eq_zero N').2 ⟨ns i, hns i, 0, by simp⟩, tmul_zero]
  simp only [q, LinearMap.lTensor_tmul, Submodule.mkQ_apply] at key
  obtain ⟨n, hn, c, hc⟩ := (Submodule.Quotient.mk_eq_zero N').1
    ((Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := B.T) (M := A.T ⧸ N') (A := Y.T) (Submodule.Quotient.mk z)).1 key)
  refine ⟨a.f (B.s x) * n, hN _ _ hn, Pf.mem_pFlatIdeal_iff_dvd.2 ⟨A.s x * c, ?_⟩⟩
  change A.s x * z - a.f (B.s x) * n = t * _
  rw [hc, a.s]; ring
theorem Pf.pure_of_almostIso {B Y : Pf p} (u : B ⟶ Y) (hu : Pf.IsAlmostIsoModT u) : Pf.Pure u := by
  intro A A' a g v h N hN z k ys ns hns hz x hx
  have hU : IsPushout (CommRingCat.ofHom u.f) (CommRingCat.ofHom a.f) (CommRingCat.ofHom v.f)
    (CommRingCat.ofHom g.f) := h.map (Pf.U p)
  let K := Y.tI.comap u.f
  let J : Ideal A.T := span {A.s (pb p)} ⊔ K.map a.f
  let π := Ideal.Quotient.mk J
  have su : Function.Surjective ((Ideal.Quotient.mk Y.tI).comp u.f) := fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, hb⟩ := hu.surj y
    exact ⟨b, (Ideal.Quotient.eq.2 hb).symm⟩
  have kK : RingHom.ker ((Ideal.Quotient.mk Y.tI).comp u.f) ≤ RingHom.ker (π.comp a.f) := fun b hb =>
    Ideal.Quotient.eq_zero_iff_mem.2 (mem_sup_right (mem_map_of_mem _ (show b ∈ K from (Ideal.Quotient.eq_zero_iff_mem (I := Y.tI)).1 (RingHom.mem_ker.1 hb))))
  let ψ : Y.T →+* A.T ⧸ J :=
    (RingHom.liftOfSurjective _ su ⟨_, kK⟩).comp (Ideal.Quotient.mk Y.tI)
  have hψ : ∀ b, ψ (u.f b) = π (a.f b) := fun b =>
    RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv su) ⟨_, kK⟩ b
  let φ := hU.desc (CommRingCat.ofHom ψ) (CommRingCat.ofHom π) (by ext b; exact hψ b)
  have φg : ∀ y, φ (g.f y) = π y := fun y => RingHom.congr_fun (congrArg CommRingCat.Hom.hom (hU.inr_desc _ _ _)) y
  have φv : ∀ y, φ (v.f y) = ψ y := fun y => RingHom.congr_fun (congrArg CommRingCat.Hom.hom (hU.inl_desc _ _ _)) y
  choose b hb using fun i => hu.surj (ys i)
  have t0 : π (A.s (pb p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (mem_sup_left (mem_span_singleton_self _))
  have h1 : z - ∑ i, a.f (b i) * ns i ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨w, hw⟩ := Pf.mem_pFlatIdeal_iff_dvd.1 hz
    have := congrArg φ.hom hw
    rw [map_sub, map_sum, map_mul, ← g.s, φg, φg, t0, zero_mul] at this
    rw [map_sub, map_sum]
    rw [sub_eq_zero] at this ⊢
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, φv, φg, ← hψ]
    congr 1
    obtain ⟨c, hc⟩ := Pf.mem_pFlatIdeal_iff_dvd.1 (hb i)
    rw [sub_eq_iff_eq_add.1 hc, map_add, map_mul, ← u.s, hψ, a.s, t0, zero_mul, zero_add]
  let J' : Ideal A.T := { carrier := {w | A.s x * w ∈ A.tI}
                          add_mem' := fun h h' => by simp only [Set.mem_ofPred_eq, mul_add] at *; exact add_mem h h'
                          zero_mem' := by simp
                          smul_mem' := fun c w h => by
                            simp only [Set.mem_ofPred_eq, smul_eq_mul] at *; rw [mul_left_comm]; exact mul_mem_left _ _ h }
  have h3 : J ≤ J' := sup_le (span_le.2 (by rintro _ rfl; exact mul_mem_left _ _ (Pf.mem_pFlatIdeal_iff_dvd.2 dvd_rfl)))
    (map_le_iff_le_comap.2 fun k hk => by
      change A.s x * a.f k ∈ A.tI
      rw [← a.s, ← map_mul]
      exact Pf.mem_pFlatIdeal_iff_dvd.2 (by rw [← a.s]; exact map_dvd a.f (Pf.mem_pFlatIdeal_iff_dvd.1 (hu.inj x hx k hk))))
  refine ⟨a.f (B.s x) * ∑ i, a.f (b i) * ns i, hN _ _ (N.sum_mem fun i _ => hN _ _ (hns i)), ?_⟩
  have := h3 h1
  change A.s x * _ ∈ A.tI at this
  rwa [a.s, ← mul_sub]
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace D
section
variable {T : Type} [CommRing T] {τ : T}
theorem smod (n : ℕ) (x y : T) :
    x ≡ y [SMOD (span {τ} ^ n • ⊤ : Submodule T T)] ↔ τ ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]
theorem haus (h : IsAdicComplete (span {τ}) T) {x : T} (hx : ∀ n, τ ^ n ∣ x) : x = 0 :=
  h.toIsHausdorff.haus x fun n => (smod n _ _).2 (by simpa using hx n)
theorem prec (h : IsAdicComplete (span {τ}) T) (f : ℕ → T) (hf : ∀ n, τ ^ n ∣ f (n + 1) - f n) :
    ∃ L, ∀ n, τ ^ n ∣ f n - L := by
  obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec (f := f) fun {m n} l => (smod _ _ _).2 (by
    induction n, l using Nat.le_induction with
    | base => simp
    | succ n l ih => simpa using dvd_sub ih ((pow_dvd_pow τ l).trans (hf n)))
  exact ⟨L, fun n => (smod _ _ _).1 (hL n)⟩
theorem jac (h : IsAdicComplete (span {τ}) T) (z : T) : IsUnit (τ * z + 1) :=
  mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (span {τ}) (mem_span_singleton_self τ)) z
theorem tfp (tf : ∀ x, τ * x = 0 → x = 0) {x : T} {n : ℕ} (e : τ ^ n * x = 0) : x = 0 := by
  induction n with
  | zero => simpa using e
  | succ n ih => exact ih (tf _ (by linear_combination e))
theorem idempotent_eq_zero_of_pow_succ_dvd (h : IsAdicComplete (span {τ}) T) (tf : ∀ x, τ * x = 0 → x = 0) {e : T}
    (he : IsIdempotentElem e) {n : ℕ} (hd : τ ^ (n + 1) ∣ e * τ ^ n) : e = 0 := by
  obtain ⟨c, hc⟩ := hd
  have : e - τ * c = 0 := tfp tf (n := n) (by linear_combination hc)
  exact (jac h (-c)).mul_right_eq_zero.1 (by linear_combination e * this - he.eq)
theorem pick (td : IsTotallyDisconnectedPair τ) (m : ℕ) (L : List T) : ∃ e z, IsIdempotentElem e ∧ τ ^ m ∣ z ∧
    (1 - e) * (L.map (z - ·)).prod = 0 ∧ L.prod ∣ e * τ ^ (m * L.length) := by
  induction L with
  | nil => exact ⟨1, 0, IsIdempotentElem.one, by simp, by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨e, z, he, hz, h1, h2⟩ := ih
    obtain ⟨ε, hε, h3, h4⟩ := td.2 a (τ ^ m) m dvd_rfl
    have hq : ∀ L : List T, (1 - ε) * (L.map ((1 - ε) * z + ε * a - ·)).prod =
        (1 - ε) * (L.map (z - ·)).prod := fun L => by
      induction L with
      | nil => rfl
      | cons b L ih =>
        simp only [List.map_cons, List.prod_cons]
        linear_combination ((1 - ε) * z + ε * a - b) * ih + (z - a) * (L.map (z - ·)).prod * hε.eq
    refine ⟨e * (1 - ε), (1 - ε) * z + ε * a, he.mul hε.one_sub,
      dvd_add (hz.mul_left _) h3, ?_, ?_⟩
    · have := hq L
      simp only [List.map_cons, List.prod_cons]
      set Q := (L.map ((1 - ε) * z + ε * a - ·)).prod
      linear_combination (1 - e) * (z - a) * this + (1 - ε) * (z - a) * h1 -
        e * (z - a) * Q * hε.eq
    · simp only [List.prod_cons, List.length_cons]
      convert mul_dvd_mul h4 h2 using 1
      ring
theorem splits (h : IsAbsolutelyIntegrallyClosed₂ T) (P : T[X]) (hP : P.Monic) :
    ∃ L : List T, L.length = P.natDegree ∧ P = (L.map (X - C ·)).prod := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact ⟨[], by simp, by simpa using hP.natDegree_eq_zero.1 hn⟩
  have : Nontrivial T := by
    by_contra hT
    rw [not_nontrivial_iff_subsingleton] at hT
    rw [natDegree_of_subsingleton] at hn; omega
  obtain ⟨a, ha⟩ := h P hP (hn ▸ h0)
  have e := mul_divByMonic_eq_iff_isRoot.2 ha
  have hQ : (P /ₘ (X - C a)).Monic := (monic_X_sub_C a).of_mul_monic_left (by rwa [e])
  have hd := natDegree_divByMonic P (monic_X_sub_C a)
  rw [natDegree_X_sub_C] at hd
  obtain ⟨L, h1, h2⟩ := ih _ (by omega) _ hQ rfl
  exact ⟨a :: L, by simp; omega, by rw [List.map_cons, List.prod_cons, ← h2, e]⟩
end
structure IsTAdicCompletion {B T : Type} [CommRing B] [CommRing T] (ι : B →+* T) (t : B) : Prop where
  cpl : IsAdicComplete (span {ι t}) T
  den : ∀ y n, ∃ b, ι t ^ n ∣ y - ι b
  inj : ∀ b n, ι t ^ n ∣ ι b → t ^ n ∣ b
variable {B T : Type} [CommRing B] [CommRing T] {ι : B →+* T} {t : B}
theorem IsTAdicCompletion.tf (h : IsTAdicCompletion ι t) (tf : ∀ x, t * x = 0 → x = 0) (x : T) (e : ι t * x = 0) : x = 0 := by
  refine haus h.cpl fun n => ?_
  obtain ⟨b, y, hy⟩ := h.den x n
  obtain ⟨c, hc⟩ := h.inj (t * b) (n + 1) ⟨-y, by rw [map_mul]; linear_combination e - ι t * hy⟩
  have : b = t ^ n * c := sub_eq_zero.1 (tf _ (by linear_combination hc))
  exact ⟨y + ι c, by rw [this, map_mul, map_pow] at hy; linear_combination hy⟩
theorem IsTAdicCompletion.td (h : IsTAdicCompletion ι t) (td : IsTotallyDisconnectedPair t) : IsTotallyDisconnectedPair (ι t) := by
  refine ⟨h.tf td.1, fun f g k ⟨c, hc⟩ => ?_⟩
  obtain ⟨g', y, hy⟩ := h.den g (k + 1)
  obtain ⟨f', x, hx⟩ := h.den f (k + 1)
  have u : Associated g (ι g') := by
    obtain ⟨u, hu⟩ := jac h.cpl (-(c * y))
    exact ⟨u, by rw [hu]; linear_combination hy + ι t * y * hc⟩
  obtain ⟨e, he, h1, ⟨c1, h2⟩⟩ := td.2 g' (t ^ (k + 1)) _ dvd_rfl
  have e0 : ι e = 0 := idempotent_eq_zero_of_pow_succ_dvd h.cpl (h.tf td.1) (he.map ι) (n := k) (by
    have := map_dvd ι h1
    rw [map_pow, map_mul] at this
    exact this.trans (mul_dvd_mul_left _ (u.symm.dvd.trans ⟨c, hc⟩)))
  obtain ⟨ε, hε, h3, h4⟩ := td.2 f' ((1 - e) * g' + e) (k + 1) ⟨(1 - e) * c1 + e * t ^ (k + 1), by
    linear_combination (1 - e) * h2 + (c1 + t ^ (k + 1) * g' - t ^ (k + 1) - t ^ (k + 1) - g' * c1) * he.eq⟩
  replace h3 := map_dvd ι h3
  replace h4 := map_dvd ι h4
  simp only [map_add, map_mul, map_sub, map_one, e0, sub_zero, one_mul, add_zero] at h3 h4
  have hε' := hε.map ι
  refine ⟨ι ε, hε', ?_, ?_⟩
  · convert dvd_add (u.dvd.trans h3) (Dvd.intro (c * ι t * x * ι ε) rfl) using 1
    linear_combination ι ε * hx + ι t * x * ι ε * hc
  · obtain ⟨z, hz⟩ := h4.trans (mul_dvd_mul_left _ u.symm.dvd)
    obtain ⟨v, hv⟩ := (jac h.cpl (x * z * c)).exists_right_inv
    have k1 : (1 - ι ε) * f = (1 - ι ε) * ι f' * (ι t * (x * z * c) + 1) := by
      linear_combination (1 - ι ε) * hx + (1 - ι ε) * ι t * x * hc +
        (1 - ι ε) * ι t * x * c * hz - ι t * x * g * c * hε'.eq
    exact ⟨(1 - ι ε) * v * z, by
      linear_combination (1 - ι ε) * hz - g * hε'.eq - v * z * k1 - (1 - ι ε) * ι f' * z * hv⟩
theorem IsTAdicCompletion.approx (h : IsTAdicCompletion ι t) (ai : IsAbsolutelyIntegrallyClosed₂ B) (P : T[X]) (hP : P.Monic) (N : ℕ) :
    ∃ L : List T, L.length = P.natDegree ∧ ∀ x, ι t ^ N ∣ P.eval x - (L.map (x - ·)).prod := by
  let π := Ideal.Quotient.mk (span {ι t ^ N})
  have su : Function.Surjective (π.comp ι) := fun y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, hb⟩ := h.den y N
    exact ⟨b, (Ideal.Quotient.eq.2 (mem_span_singleton.2 hb)).symm⟩
  cases subsingleton_or_nontrivial (T ⧸ span {ι t ^ N})
  · exact ⟨List.replicate _ 0, List.length_replicate, fun x => mem_span_singleton.1 (Ideal.Quotient.eq.1 (Subsingleton.elim _ _))⟩
  obtain ⟨Q, e, d, m⟩ := lifts_and_natDegree_eq_and_monic (mem_lifts_of_surjective su _) (hP.map π)
  obtain ⟨L, l, rfl⟩ := splits ai Q m
  refine ⟨L.map ι, by rw [List.length_map]; exact l.trans (d.trans (hP.natDegree_map π)),
    fun x => mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)⟩
  change π _ = π _
  rw [← eval₂_at_apply, ← Polynomial.eval_map, ← e, Polynomial.map_list_prod, eval_list_prod, map_list_prod]
  simp [Function.comp_def]
theorem IsTAdicCompletion.aic (h : IsTAdicCompletion ι t) (td : IsTotallyDisconnectedPair t) (ai : IsAbsolutelyIntegrallyClosed₂ B) : IsAbsolutelyIntegrallyClosed₂ T := by
  intro P hP h0
  have td' := h.td td
  set d := P.natDegree
  have step : ∀ (m N : ℕ) (x : T), m * d + 1 ≤ N → ι t ^ (m * d + 1) ∣ P.eval x →
      ∃ y, ι t ^ m ∣ y - x ∧ ι t ^ N ∣ P.eval y := fun m N x l hx => by
    obtain ⟨L, hL, h1⟩ := h.approx ai (taylor x P) (by simpa [Monic] using hP.leadingCoeff) N
    rw [natDegree_taylor] at hL
    obtain ⟨e, z, he, hz, h2, h3⟩ := pick td' m L
    have h4 : ι t ^ (m * d + 1) ∣ L.prod := by
      have := (pow_dvd_pow _ l).trans (h1 0)
      rw [taylor_eval, zero_add] at this
      have h5 := (dvd_sub_right hx).1 this
      have : (L.map (0 - ·)).prod = (-1) ^ L.length * L.prod := by
        rw [← List.prod_map_neg]; simp
      rw [this] at h5
      exact ((isUnit_neg_one.pow _).dvd_mul_left).1 h5
    have e0 := idempotent_eq_zero_of_pow_succ_dvd h.cpl td'.1 he (h4.trans (h3.trans
      (mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.mul_le_mul_left m hL.le)))))
    rw [e0, sub_zero, one_mul] at h2
    refine ⟨z + x, by simpa, ?_⟩
    simpa [h2, taylor_eval] using h1 z
  obtain ⟨x0, hx0⟩ : ∃ x0, ι t ^ (0 * d + 1) ∣ P.eval x0 := by
    obtain ⟨L, hL, h1⟩ := h.approx ai P hP (0 * d + 1)
    cases L with
    | cons a L => exact ⟨a, by simpa using h1 a⟩
    | nil => exact absurd hL h0.ne
  choose! F hF using fun m x => step m ((m + 1) * d + 1) x (by nlinarith)
  let f : ℕ → T := fun n => Nat.rec x0 F n
  have hf : ∀ n, ι t ^ (n * d + 1) ∣ P.eval (f n) := fun n => by
    induction n with
    | zero => exact hx0
    | succ n ih => exact (hF n _ ih).2
  obtain ⟨L, hL⟩ := prec h.cpl f fun n => (hF n _ (hf n)).1
  refine ⟨L, haus h.cpl fun n => ?_⟩
  have := dvd_sub ((pow_dvd_pow _ (by nlinarith : n ≤ n * d + 1)).trans (hf n))
    ((hL n).trans (sub_dvd_eval_sub _ _ P))
  simpa using this
end D
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open D
namespace D
variable {B T : Type} [CommRing B] [CommRing T] {ι : B →+* T} {t : B}
theorem cpl_adicCompletion (t : B) : IsTAdicCompletion (algebraMap B (AdicCompletion (span {t}) B)) t := by
  have fg : (span {t}).FG := ⟨{t}, by simp⟩
  have key : ∀ n (y : AdicCompletion (span {t}) B), algebraMap B _ t ^ n ∣ y ↔
      AdicCompletion.eval (span {t}) B n y = 0 := fun n y => by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval fg, span_singleton_pow,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp [Algebra.smul_def, Dvd.dvd, eq_comm]
  refine ⟨?_, fun y n => ?_, fun b n h => ?_⟩
  · have := AdicCompletion.isAdicComplete (M := B) fg
    rwa [← IsAdicComplete.map_algebraMap_iff (S := AdicCompletion (span {t}) B), map_span,
      Set.image_singleton] at this
  · obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (span {t}) B n y)
    exact ⟨b, (key _ _).2 (by rw [map_sub, ← hb, sub_eq_zero]; rfl)⟩
  · have : b ≡ 0 [SMOD (span {t} ^ n • ⊤ : Submodule B B)] := (key _ _).1 h
    simpa using (smod _ _ _).1 this
theorem IsTAdicCompletion.lift (h : IsTAdicCompletion ι t) {D : Type} [CommRing D] (d : B →+* D)
    (hD : IsAdicComplete (span {d t}) D) : ∃ c : T →+* D, c.comp ι = d := by
  have su : ∀ n, Function.Surjective ((Ideal.Quotient.mk (span {ι t ^ n})).comp ι) := fun n y => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨b, hb⟩ := h.den y n
    exact ⟨b, (Ideal.Quotient.eq.2 (mem_span_singleton.2 hb)).symm⟩
  have kr : ∀ n, RingHom.ker ((Ideal.Quotient.mk (span {ι t ^ n})).comp ι) ≤
      RingHom.ker ((Ideal.Quotient.mk (span {d t} ^ n)).comp d) := fun n b hb => by
    have := map_dvd d (h.inj b n (mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hb)))
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rwa [span_singleton_pow, mem_span_singleton, ← map_pow]
  let g : ∀ n, T →+* D ⧸ span {d t} ^ n := fun n =>
    (RingHom.liftOfSurjective _ (su n) ⟨_, kr n⟩).comp (Ideal.Quotient.mk _)
  have g1 : ∀ n b, g n (ι b) = Ideal.Quotient.mk _ (d b) := fun n b =>
    RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv (su n)) ⟨_, kr n⟩ b
  have g2 : ∀ {m n}, (l : m ≤ n) → (Ideal.Quotient.factorPow _ l).comp (g n) = g m := by
    intro m n l
    ext y
    obtain ⟨b, z, hz⟩ := h.den y m
    have z0 : Ideal.Quotient.mk (span {d t} ^ m) (d t) ^ m = 0 := by
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact pow_mem_pow (mem_span_singleton_self _) _
    rw [sub_eq_iff_eq_add.1 hz]
    simp [g1, z0]
  exact ⟨IsAdicComplete.liftRingHom _ g g2, RingHom.ext fun b => by
    refine sub_eq_zero.1 (haus hD fun n => ?_)
    rw [← mem_span_singleton, ← span_singleton_pow, ← Ideal.Quotient.eq, RingHom.comp_apply,
      IsAdicComplete.mk_liftRingHom, g1]⟩
end D
theorem Pf.dvd_root (B : Pf p) {a b : B.T} (h : a ^ p ∣ b ^ p) : a ∣ b := by
  obtain ⟨c, e⟩ := h
  exact ⟨B.φ.symm c, B.perf.1 (by simp only; rw [mul_pow, B.symm_pow, e])⟩
theorem D.IsTAdicCompletion.perf {B : Pf p} {T : Type} [CommRing T] {ι : B.T →+* T} {t : B.T} (h : IsTAdicCompletion ι t) :
    Function.Bijective fun x : T => x ^ p := by
  have p1 := (Fact.out : p.Prime).pos
  have e := p0 (ι.comp B.s)
  have k : ∀ x n b, ι t ^ (n * p) ∣ x - ι b → ∀ b', ι t ^ (n * p) ∣ x - ι b' →
      ι t ^ n ∣ ι (B.φ.symm b') - ι (B.φ.symm b) := fun x n b hb b' hb' => by
    have := h.inj (b' - b) (n * p) (by simpa using dvd_sub hb hb')
    rw [pow_mul, ← B.symm_pow (b' - b)] at this
    simpa using map_dvd ι (B.dvd_root this)
  have fp : ∀ n (x y : T), ι t ^ n ∣ x - y → ι t ^ (n * p) ∣ x ^ p - y ^ p := fun n x y hh => by
    have := map_dvd (fr e) hh
    rw [map_sub] at this
    rwa [pow_mul]
  refine ⟨(injective_iff_map_eq_zero (fr e)).2 fun x hx => haus h.cpl fun n => ?_, fun x => ?_⟩
  · obtain ⟨b, hb⟩ := h.den x n
    have h1 := fp _ _ _ hb
    rw [← map_pow ι b] at h1
    have h2 := k _ n 0 (by change x ^ p = 0 at hx; simp [hx]) _ h1
    rw [← B.φ_apply, RingEquiv.symm_apply_apply] at h2
    simpa using dvd_add hb h2
  · choose b hb using fun n => h.den x (n * p)
    obtain ⟨L, hL⟩ := prec h.cpl (fun n => ι (B.φ.symm (b n))) fun n =>
      k x n _ (hb n) _ ((pow_dvd_pow _ (Nat.mul_le_mul_right p n.le_succ)).trans (hb (n + 1)))
    refine ⟨L, (sub_eq_zero.1 (haus h.cpl fun n => ?_)).symm⟩
    have := fp _ _ _ (hL n)
    rw [← map_pow ι (B.φ.symm _), B.symm_pow] at this
    exact (pow_dvd_pow _ (Nat.le_mul_of_pos_right n p1)).trans (by simpa using dvd_add (hb n) this)
theorem Pf.exC (B : Pf p) (td : IsTotallyDisconnectedPair (B.s (pb p))) (ai : IsAbsolutelyIntegrallyClosed₂ B.T) : ∃ (T : Pf p) (u : B ⟶ T),
    T.IsCompleteTotallyDisconnectedAIC ∧ Pf.IsAlmostIsoModT u ∧ ∀ D : Pf p, D.IsCompleteTotallyDisconnectedAIC → ∀ d : B ⟶ D, ∃ c, u ≫ c = d := by
  have h := cpl_adicCompletion (B.s (pb p))
  let T := Pf.of _ ((algebraMap _ _).comp B.s) h.perf
  let u : B ⟶ T := ⟨algebraMap _ _, rfl⟩
  refine ⟨T, u, ⟨h.cpl, h.td td, h.aic td ai⟩, ⟨fun y => ?_, fun x _ b hb => ?_⟩, fun D hD d => ?_⟩
  · obtain ⟨b, hb⟩ := h.den y 1
    exact ⟨b, Pf.mem_pFlatIdeal_iff_dvd.2 (by rwa [pow_one] at hb)⟩
  · have := h.inj b 1 (by rw [pow_one]; exact Pf.mem_pFlatIdeal_iff_dvd.1 hb)
    exact Pf.mem_pFlatIdeal_iff_dvd.2 (Dvd.dvd.mul_left (by simpa using this) _)
  · obtain ⟨c, hc⟩ := h.lift d.f (by rw [d.s, ← D.htI]; exact hD.cpl)
    exact ⟨⟨c, (congrArg (·.comp B.s) hc).trans d.hs⟩, Pf.Hom.ext hc⟩
structure Pf.Cov {B Y : Pf p} (u : B ⟶ Y) : Prop where
  wi : ∀ T : Pf p, T.IsCompleteTotallyDisconnectedAIC → ∀ b : B ⟶ T, ∃ c, u ≫ c = b
  cl : ∀ P : ∀ {B B' : Pf p}, (B ⟶ B') → Prop, Pf.Closed P → P u
theorem Pf.Cov.comp {A B C : Pf p} {u : A ⟶ B} {v : B ⟶ C} (h : Pf.Cov u) (h' : Pf.Cov v) :
    Pf.Cov (u ≫ v) := ⟨fun T hT b => by
      obtain ⟨c, rfl⟩ := h.wi T hT b
      obtain ⟨c, rfl⟩ := h'.wi T hT c
      exact ⟨c, Category.assoc _ _ _⟩, fun P hP => hP.comp _ _ (h.cl P hP) (h'.cl P hP)⟩
theorem Pf.exists_cover_with_root {B : Pf p} (P : B.T[X]) (hP : P.Monic) (h0 : 0 < P.natDegree) :
    ∃ (Y : Pf p) (u : B ⟶ Y), Pf.Cov u ∧ ∃ y, P.eval₂ u.f y = 0 := by
  obtain ⟨Y, i, u, hu, h1, h2, h3⟩ := B.exists_perfection_of_algebra (AdjoinRoot.of P)
  have : Nontrivial B.T := by
    by_contra hT
    rw [not_nontrivial_iff_subsingleton] at hT
    rw [natDegree_of_subsingleton] at h0; omega
  have : Module.Free B.T (AdjoinRoot P) := .of_basis (AdjoinRoot.powerBasis' hP).basis
  have : Nontrivial (AdjoinRoot P) :=
    (AdjoinRoot.powerBasis' hP).basis.repr.toEquiv.nontrivial_congr.2
      (have : Nonempty (Fin (AdjoinRoot.powerBasis' hP).dim) := ⟨⟨0, h0⟩⟩; inferInstance)
  refine ⟨Y, u, ⟨fun T hT b => ?_, fun Q hQ => hQ.ff u (Pf.faithfullyFlat_perfection i u hu h1 h2)⟩,
    i (AdjoinRoot.root P), by rw [hu, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]⟩
  obtain ⟨x, hx⟩ : ∃ x, P.eval₂ b.f x = 0 := by
    cases subsingleton_or_nontrivial T.T
    · exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨x, hx⟩ := hT.aic (P.map b.f) (hP.map _) (by rwa [hP.natDegree_map])
    exact ⟨x, by rwa [← Polynomial.eval_map]⟩
  exact h3 T b (AdjoinRoot.lift b.f x hx) (RingHom.ext fun _ => AdjoinRoot.lift_of hx)
theorem Pf.exists_cover_with_idempotent_dvd {B : Pf p} (f : B.T) {g : B.T} {k : ℕ} (hg : g ∣ B.s (pb p) ^ k) :
    ∃ (Y : Pf p) (u : B ⟶ Y), Pf.Cov u ∧
      ∃ e, IsIdempotentElem e ∧ u.f g ∣ e * u.f f ∧ u.f f ∣ (1 - e) * u.f g := by
  obtain ⟨L, rfl, rfl⟩ := Pf.exL f hg
  let x : Fin 3 → MvPolynomial (Fin 3) B.T := MvPolynomial.X
  let c : B.T →+* MvPolynomial (Fin 3) B.T := MvPolynomial.C
  let I := span {x 0 * x 0 - x 0, x 0 * c L.f - c L.g * x 1, (1 - x 0) * c L.g - c L.f * x 2}
  obtain ⟨Y, i, u, hu, -, -, h3⟩ := B.exists_perfection_of_algebra ((Ideal.Quotient.mk I).comp c)
  have key : ∀ (T : Pf p) (b : B ⟶ T) (e : T.T), IsIdempotentElem e → b.f L.g ∣ e * b.f L.f →
      b.f L.f ∣ (1 - e) * b.f L.g → ∃ c, u ≫ c = b := by
    rintro T b e he ⟨y, hy⟩ ⟨z, hz⟩
    refine h3 T b (Ideal.Quotient.lift I (MvPolynomial.eval₂Hom b.f ![e, y, z]) ?_)
      (RingHom.ext fun a => MvPolynomial.eval₂Hom_C _ _ _)
    show I ≤ RingHom.ker _
    rw [span_le]
    rintro _ (rfl | rfl | rfl) <;> simp [x, c, he.eq, hy, hz]
  let j := i.comp (Ideal.Quotient.mk I)
  have hj : ∀ a ∈ I, j a = 0 := fun a ha => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
  have hc : ∀ a, u.f a = j (c a) := fun a => by rw [hu]; rfl
  refine ⟨Y, u, ⟨fun T hT b => ?_, fun P hP => ?_⟩, j (x 0), ?_, ⟨j (x 1), ?_⟩, ⟨j (x 2), ?_⟩⟩
  · obtain ⟨e, a1, a2, a3⟩ := hT.td.2 (b.f L.f) (b.f L.g) k (by simpa using map_dvd b.f hg)
    exact key T b e a1 a2 a3
  · obtain ⟨y1, h1⟩ := key _ L.a1 1 .one (by simpa using L.r1.dvd _ rfl) (by simp)
    obtain ⟨y2, h2⟩ := key _ L.a2 0 .zero (by simp) (by simpa using L.r2.dvd _ rfl)
    exact hP.laurentCoverClosed u L y1 y2 h1 h2
  · show j (x 0) * j (x 0) = j (x 0)
    simpa [sub_eq_zero] using hj _ (subset_span (Or.inl rfl))
  · simpa [sub_eq_zero, hc] using hj _ (subset_span (Or.inr (Or.inl rfl)))
  · simpa [sub_eq_zero, hc] using hj _ (subset_span (Or.inr (Or.inr rfl)))
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open D
theorem Pf.bin {B : Pf p} {X Y : Under B} {c : BinaryCofan X Y} (hc : IsColimit c) :
    IsPushout X.hom Y.hom c.inl.right c.inr.right := by
  have w : X.hom ≫ c.inl.right = Y.hom ≫ c.inr.right := (Under.w c.inl).trans (Under.w c.inr).symm
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ w) (PushoutCocone.IsColimit.mk w
    (fun s => (hc.desc (BinaryCofan.mk (P := Under.mk (X.hom ≫ s.inl)) (Under.homMk s.inl)
      (Under.homMk s.inr s.condition.symm))).right) (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_))
  · exact congrArg CommaMorphism.right (hc.fac _ ⟨.left⟩)
  · exact congrArg CommaMorphism.right (hc.fac _ ⟨.right⟩)
  · let m' : c.pt ⟶ Under.mk (X.hom ≫ s.inl) := Under.homMk m (by
      change c.pt.hom ≫ m = X.hom ≫ s.inl
      rw [← h1]; exact (congrArg (· ≫ m) (Under.w c.inl)).symm.trans (Category.assoc _ _ _))
    refine congrArg CommaMorphism.right (BinaryCofan.IsColimit.hom_ext hc (f := m') ?_ ?_)
    · have := congrArg CommaMorphism.right (hc.fac (BinaryCofan.mk (P := Under.mk (X.hom ≫ s.inl))
        (Under.homMk s.inl) (Under.homMk s.inr s.condition.symm)) ⟨.left⟩)
      ext; exact h1.trans this.symm
    · have := congrArg CommaMorphism.right (hc.fac (BinaryCofan.mk (P := Under.mk (X.hom ≫ s.inl))
        (Under.homMk s.inl) (Under.homMk s.inr s.condition.symm)) ⟨.right⟩)
      ext; exact h2.trans this.symm
theorem Pf.cov_iso {B B' : Pf p} (e : B ≅ B') : Pf.Cov e.hom := by
  refine ⟨fun T _ b => ⟨e.inv ≫ b, by simp⟩, fun P hP => hP.ai _ ⟨fun y => ⟨e.inv.f y, ?_⟩, ?_⟩⟩
  · rw [← Pf.comp_f, e.inv_hom_id]; show y - y ∈ _; rw [sub_self]; exact zero_mem _
  · intro x _ b hb
    have hb' := map_dvd e.inv.f (Pf.mem_pFlatIdeal_iff_dvd.1 hb)
    rw [Pf.Hom.s, ← Pf.comp_f, e.hom_inv_id] at hb'
    exact mul_mem_left _ _ (Pf.mem_pFlatIdeal_iff_dvd.2 hb')
theorem Pf.Cov.push {A B C D : Pf p} {u : A ⟶ B} {f : A ⟶ C} {g : B ⟶ D} {v : C ⟶ D}
    (h : IsPushout u f g v) (hu : Pf.Cov u) : Pf.Cov v :=
  ⟨fun T hT b => by
    obtain ⟨d, hd⟩ := hu.wi T hT (f ≫ b)
    exact ⟨h.desc d b hd, h.inr_desc _ _ _⟩, fun P hP => hP.push h (hu.cl P hP)⟩
def Pf.CoverProperty (B : Pf p) : ObjectProperty (Under B) := fun Y => Pf.Cov Y.hom
instance (B : Pf p) : (Pf.CoverProperty B).IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty) where
  colimitsOfShape_le := by
    rintro X ⟨pr⟩
    have hX : IsInitial X :=
      (IsColimit.equivOfNatIsoOfIso pr.diag.uniqueFromEmpty _ _
        (by exact Cocone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩))).1 pr.isColimit
    let e := hX.uniqueUpToIso Under.mkIdInitial
    have : X.hom = ((Under.mkIdInitial (X := B)).to X).right := by
      simpa using (Under.w (Under.mkIdInitial.to X)).symm
    change Pf.Cov X.hom
    rw [this]
    have e' : IsIso ((Under.mkIdInitial (X := B)).to X).right := by
      rw [show Under.mkIdInitial.to X = e.inv from Under.mkIdInitial.hom_ext _ _]
      exact inferInstanceAs (IsIso ((Under.forget B).map e.inv))
    exact Pf.cov_iso (asIso ((Under.mkIdInitial (X := B)).to X).right)
instance (B : Pf p) : (Pf.CoverProperty B).IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro X ⟨pr, hp⟩
    let c := (Cocone.precompose (diagramIsoPair pr.diag).inv).obj (Cocone.mk _ pr.ι)
    have hc : IsColimit c := (IsColimit.precomposeInvEquiv (diagramIsoPair _) _).symm pr.isColimit
    have h := Pf.bin (c := c) hc
    have h1 : Pf.Cov (pr.diag.obj ⟨.left⟩).hom := hp _
    have h2 : Pf.Cov (pr.diag.obj ⟨.right⟩).hom := hp _
    change Pf.Cov X.hom
    have : X.hom = (pr.diag.obj ⟨.left⟩).hom ≫ (BinaryCofan.inl c).right := (Under.w _).symm
    rw [this]
    exact h1.comp (h2.push h.flip)
open CoproductsFromFiniteFiltered in
theorem Pf.cov_sigma {B : Pf p} {α : Type} (Y : α → Under B) (h : ∀ a, Pf.Cov (Y a).hom) :
    Pf.Cov (∐ Y).hom := by
  have := ObjectProperty.IsClosedUnderFiniteCoproducts.mk' (P := Pf.CoverProperty B)
  refine ⟨fun T hT b => ?_, fun P hP => ?_⟩
  · choose c hc using fun a => (h a).wi T hT b
    let d := Sigma.desc fun a => (Under.homMk (V := Under.mk b) (c a) (hc a) : Y a ⟶ Under.mk b)
    exact ⟨d.right, Under.w d⟩
  · refine hP.filt (liftToFinsetObj (Discrete.functor Y) ⋙ Under.forget B)
      ((Under.forget B).mapCocone (finiteSubcoproductsCocone Y))
      (isColimitOfPreserves (Under.forget B) (isColimitFiniteSubproductsCocone Y))
      { app j := ((liftToFinsetObj (Discrete.functor Y)).obj j).hom
        naturality i j a := by
          have := (Under.w ((liftToFinsetObj (Discrete.functor Y)).map a)).symm
          simp only [Functor.const_obj_obj, Functor.comp_obj, Functor.const_obj_map, Category.id_comp,
            Functor.comp_map]
          exact this } (∐ Y).hom (fun j => Under.w _) fun j => ?_
    exact ((Pf.CoverProperty B).prop_coproduct (f := fun x : j => Y x.1.as) (fun x => h x.1.as)).cl P hP
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open D
theorem Pf.cov_id (B : Pf p) : Pf.Cov (𝟙 B) := Pf.cov_iso (Iso.refl B)
theorem Pf.round (B : Pf p) : ∃ (Y : Pf p) (u : B ⟶ Y), Pf.Cov u ∧
    (∀ (f g : B.T) (k : ℕ), g ∣ B.s (pb p) ^ k → ∃ e, IsIdempotentElem e ∧ u.f g ∣ e * u.f f ∧
      u.f f ∣ (1 - e) * u.f g) ∧
    ∀ P : B.T[X], P.Monic → 0 < P.natDegree → ∃ y, P.eval₂ u.f y = 0 := by
  let Pr := {x : B.T × B.T × ℕ // x.2.1 ∣ B.s (pb p) ^ x.2.2} ⊕ {P : B.T[X] // P.Monic ∧ 0 < P.natDegree}
  have ex : ∀ σ : Pr, ∃ Z : Under B, Pf.Cov Z.hom ∧ ∀ {W : Pf p} (i : Z.right ⟶ W),
      match σ with
      | .inl x => ∃ e, IsIdempotentElem e ∧ (Z.hom ≫ i).f x.1.2.1 ∣ e * (Z.hom ≫ i).f x.1.1 ∧
          (Z.hom ≫ i).f x.1.1 ∣ (1 - e) * (Z.hom ≫ i).f x.1.2.1
      | .inr P => ∃ y, P.1.eval₂ (Z.hom ≫ i).f y = 0 := by
    rintro (⟨⟨f, g, k⟩, hg⟩ | ⟨P, hP, h0⟩)
    · obtain ⟨Y, u, hu, e, he, h1, h2⟩ := Pf.exists_cover_with_idempotent_dvd f hg
      exact ⟨Under.mk u, hu, fun i => ⟨i.f e, he.map i.f, by simpa using map_dvd i.f h1,
        by simpa using map_dvd i.f h2⟩⟩
    · obtain ⟨Y, u, hu, y, hy⟩ := Pf.exists_cover_with_root P hP h0
      exact ⟨Under.mk u, hu, fun i => ⟨i.f y, by
        change P.eval₂ (i.f.comp u.f) (i.f y) = 0
        rw [← hom_eval₂, hy, map_zero]⟩⟩
  choose Z hZ hs using ex
  refine ⟨_, (∐ Z).hom, Pf.cov_sigma Z hZ, fun f g k hg => ?_, fun P hP h0 => ?_⟩
  · have := hs (.inl ⟨(f, g, k), hg⟩) (Sigma.ι Z _).right
    rwa [Under.w] at this
  · have := hs (.inr ⟨P, hP, h0⟩) (Sigma.ι Z _).right
    rwa [Under.w] at this
def Pf.R (B : Pf p) : Pf p := Classical.choose (Pf.round B)
def Pf.r (B : Pf p) : B ⟶ B.R := Classical.choose (Classical.choose_spec (Pf.round B))
theorem Pf.r_spec (B : Pf p) : Pf.Cov B.r ∧
    (∀ (f g : B.T) (k : ℕ), g ∣ B.s (pb p) ^ k → ∃ e, IsIdempotentElem e ∧ B.r.f g ∣ e * B.r.f f ∧
      B.r.f f ∣ (1 - e) * B.r.f g) ∧
    ∀ P : B.T[X], P.Monic → 0 < P.natDegree → ∃ y, P.eval₂ B.r.f y = 0 :=
  Classical.choose_spec (Classical.choose_spec (Pf.round B))
def Pf.it (B : Pf p) : ℕ → Pf p
  | 0 => B
  | n + 1 => (B.it n).R
def Pf.iterateFunctor (B : Pf p) : ℕ ⥤ Pf p := Functor.ofSequence fun n => (B.it n).r
theorem Pf.iterateFunctor_map_succ (B : Pf p) (n : ℕ) : B.iterateFunctor.map (homOfLE (Nat.le_succ n)) = (B.it n).r :=
  Functor.ofSequence_map_homOfLE_succ _ n
def Pf.iterateStageUnit (B : Pf p) : (Functor.const ℕ).obj B ⟶ B.iterateFunctor where
  app n := B.iterateFunctor.map (homOfLE (Nat.zero_le n))
  naturality i j a := by
    exact (Category.id_comp _).trans ((congrArg B.iterateFunctor.map (Subsingleton.elim _ _)).trans
      (B.iterateFunctor.map_comp _ _))
theorem Pf.iterateStageUnit_cover (B : Pf p) (n : ℕ) : Pf.Cov (B.iterateStageUnit.app n) := by
  induction n with
  | zero =>
    have : B.iterateStageUnit.app 0 = 𝟙 B := (congrArg B.iterateFunctor.map (Subsingleton.elim (homOfLE (Nat.zero_le 0)) (𝟙 0))).trans (B.iterateFunctor.map_id 0)
    rw [this]; exact Pf.cov_id B
  | succ n ih =>
    have e : B.iterateStageUnit.app (n + 1) = B.iterateStageUnit.app n ≫ (B.it n).r := by
      rw [← Pf.iterateFunctor_map_succ]
      exact (congrArg B.iterateFunctor.map (Subsingleton.elim (homOfLE (Nat.zero_le (n + 1))) (homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n)))).trans
        (B.iterateFunctor.map_comp _ _)
    rw [e]; exact ih.comp (B.it n).r_spec.1
def Pf.om (B : Pf p) : B ⟶ colimit B.iterateFunctor := colimit.ι B.iterateFunctor 0
theorem Pf.cov_om (B : Pf p) : Pf.Cov B.om := by
  refine ⟨fun T hT b => ?_, fun P hP => hP.filt B.iterateFunctor _ (colimit.isColimit _) B.iterateStageUnit B.om
    (fun j => colimit.w B.iterateFunctor (homOfLE (Nat.zero_le j))) fun j => (B.iterateStageUnit_cover j).cl P hP⟩
  let m : ∀ n, B.it n ⟶ T := fun n => Nat.rec (motive := fun n => B.it n ⟶ T) b
    (fun n x => Classical.choose ((B.it n).r_spec.1.wi T hT x)) n
  have hm : ∀ n, (B.it n).r ≫ m (n + 1) = m n := fun n =>
    Classical.choose_spec ((B.it n).r_spec.1.wi T hT (m n))
  let τ : B.iterateFunctor ⟶ (Functor.const ℕ).obj T := NatTrans.ofSequence (F := B.iterateFunctor) (G := (Functor.const ℕ).obj T)
    m fun n => by
      rw [Pf.iterateFunctor_map_succ]; exact (hm n).trans (Category.comp_id _).symm
  exact ⟨colimit.desc B.iterateFunctor ⟨T, τ⟩, colimit.ι_desc _ 0⟩
end
end PerfectRingCohomology
end
section

open CategoryTheory Limits Ideal PadicHodge Polynomial

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open D
theorem Pf.cover_of_isAlmostIsoModT {B B' : Pf p} (u : B ⟶ B') (hu : Pf.IsAlmostIsoModT u) (hr : Pf.IsRat u ∅) : Pf.Cov u :=
  ⟨fun T hT b => let ⟨c, hc, _⟩ := hr.univ T hT.td.1 b (by simp); ⟨c, hc⟩, fun P hP => hP.ai u hu⟩
theorem Pf.IsTiltParameterTorsionFree.cancel {Q : Pf p} (h : Q.IsTiltParameterTorsionFree) {a b : Q.T} (d : Q.s (pb p) * a ∣ Q.s (pb p) * b) : a ∣ b :=
  let ⟨c, hc⟩ := d; ⟨c, sub_eq_zero.1 (h _ (by linear_combination hc))⟩
def Pf.ιs (B : Pf p) (n : ℕ) : (B.it n).T →+* (colimit B.iterateFunctor).T := (colimit.ι B.iterateFunctor n).f
def Pf.μ (B : Pf p) {n m : ℕ} (h : n ≤ m) : (B.it n).T →+* (B.it m).T := (B.iterateFunctor.map (homOfLE h)).f
theorem Pf.ιs_μ (B : Pf p) {n m : ℕ} (h : n ≤ m) (y) : B.ιs m (B.μ h y) = B.ιs n y :=
  congrArg (fun k => k.f y) (colimit.w B.iterateFunctor (homOfLE h))
def Pf.ιr (B : Pf p) (n : ℕ) : (B.it n).R.T →+* (colimit B.iterateFunctor).T := (colimit.ι B.iterateFunctor (n + 1)).f
theorem Pf.ιr_r (B : Pf p) (n : ℕ) (y) : B.ιr n ((B.it n).r.f y) = B.ιs n y := by
  have := B.ιs_μ (Nat.le_succ n) y
  rw [Pf.μ, Pf.iterateFunctor_map_succ] at this
  exact this
theorem Pf.ιr_s (B : Pf p) (n : ℕ) (x) : B.ιr n ((B.it n).R.s x) = (colimit B.iterateFunctor).s x :=
  (colimit.ι B.iterateFunctor (n + 1)).s x
theorem Pf.ιs_s (B : Pf p) (n : ℕ) (x) : B.ιs n ((B.it n).s x) = (colimit B.iterateFunctor).s x :=
  (colimit.ι B.iterateFunctor n).s x
theorem Pf.μ_s (B : Pf p) {n m : ℕ} (h : n ≤ m) (x) : B.μ h ((B.it n).s x) = (B.it m).s x :=
  (B.iterateFunctor.map (homOfLE h)).s x
theorem Pf.ιs_lift (B : Pf p) (x : (colimit B.iterateFunctor).T) (n0 : ℕ) : ∃ n, n0 ≤ n ∧ ∃ y, B.ιs n y = x := by
  obtain ⟨j, y, rfl⟩ := D.filt_surj (colimit.isColimit B.iterateFunctor) x
  exact ⟨max j n0, le_max_right _ _, B.μ (le_max_left j n0) y, B.ιs_μ _ y⟩
theorem Pf.ιs_eq (B : Pf p) {n : ℕ} {y y' : (B.it n).T} (h : B.ιs n y = B.ιs n y') :
    ∃ m, ∃ hm : n ≤ m, B.μ hm y = B.μ hm y' := by
  obtain ⟨m, hm, e⟩ := D.filt_eq (colimit.isColimit B.iterateFunctor) h
  exact ⟨m, leOfHom hm, e⟩
theorem Pf.φ_fin {B Q : Pf p} {w : colimit B.iterateFunctor ⟶ Q} (sw : Function.Surjective w.f) (c : ℕ → Q.T)
    (s : Finset ℕ) : ∃ n, ∃ a : ℕ → (B.it n).T, ∀ i ∈ s, w.f (B.ιs n (a i)) = c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, by simp⟩
  | insert j s _ ih =>
    obtain ⟨n, a, ha⟩ := ih
    obtain ⟨x, hx⟩ := sw (c j)
    obtain ⟨m, hm, y, rfl⟩ := B.ιs_lift x n
    refine ⟨m, fun i => if i = j then y else B.μ hm (a i), fun i hi => ?_⟩
    by_cases e : i = j
    · subst e; simpa using hx
    · simp only [e, if_false, Pf.ιs_μ]
      exact ha i ((Finset.mem_insert.1 hi).resolve_left e)
variable (p) in
theorem D.tau : D.Tau p := by
  intro B
  obtain ⟨Q, w, tQ, sw, kw, aw, rw⟩ := D.bar p (colimit B.iterateFunctor)
  have hr := fun n => (B.it n).r_spec
  have td : IsTotallyDisconnectedPair (Q.s (pb p)) := by
    refine ⟨tQ, fun f g k ⟨c, hc⟩ => ?_⟩
    obtain ⟨n, a, ha⟩ := Pf.φ_fin sw (fun i => match i with | 0 => f | 1 => g | _ => c) {0, 1, 2}
    have h0 : w.f (B.ιs n (a 0)) = f := ha 0 (by simp)
    have h1 : w.f (B.ιs n (a 1)) = g := ha 1 (by simp)
    have h2 : w.f (B.ιs n (a 2)) = c := ha 2 (by simp)
    let t := (B.it n).s (pb p)
    have k0 := kw (B.ιs n (a 1 * a 2 - t ^ k)) (by
      rw [map_sub, map_mul, map_sub, map_mul, h1, h2, map_pow, map_pow, Pf.ιs_s, w.s, hc, sub_self])
      (pb p) tiltNorm_pFlat_lt_one
    rw [← Pf.ιs_s B n, ← map_mul, ← map_zero (B.ιs n)] at k0
    obtain ⟨m, hm, e⟩ := B.ιs_eq k0
    rw [map_zero] at e
    obtain ⟨ε, hε, d1, d2⟩ := (hr m).2.1 (B.μ hm (t * a 0)) (B.μ hm (t * a 1)) (k + 1)
      ⟨B.μ hm (a 2), by
        simp only [map_mul, map_sub, map_pow, t, Pf.μ_s] at e ⊢
        linear_combination -e⟩
    have f1 : ∀ y, w.f (B.ιr m ((B.it m).r.f (B.μ hm y))) = w.f (B.ιs n y) := fun y => by
      rw [Pf.ιr_r, Pf.ιs_μ]
    refine ⟨w.f (B.ιr m ε), hε.map (w.f.comp (B.ιr m)), tQ.cancel ?_, tQ.cancel ?_⟩
    · have := map_dvd (w.f.comp (B.ιr m)) d1
      simp only [RingHom.comp_apply, map_mul, f1, h0, h1, t, Pf.ιs_s, w.s] at this
      convert this using 1; ring
    · have := map_dvd (w.f.comp (B.ιr m)) d2
      simp only [RingHom.comp_apply, map_mul, map_sub, map_one, f1, h0, h1, t, Pf.ιs_s, w.s] at this
      convert this using 1; ring
  have ai : IsAbsolutelyIntegrallyClosed₂ Q.T := by
    intro P hP h0
    obtain ⟨n, a, ha⟩ := Pf.φ_fin sw P.coeff P.support
    have hl : P ∈ Polynomial.lifts ((w.f).comp (B.ιs n)) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun i => by
        by_cases hi : i ∈ P.support
        · exact ⟨_, ha i hi⟩
        · exact ⟨0, by rw [map_zero, Polynomial.notMem_support_iff.1 hi]⟩
    obtain ⟨P', e, d, m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hP
    obtain ⟨y, hy⟩ := (hr n).2.2 P' m (d ▸ h0)
    refine ⟨w.f (B.ιr n y), ?_⟩
    have h3 : P'.eval₂ (((w.f).comp (B.ιr n)).comp (B.it n).r.f) (w.f (B.ιr n y)) = 0 := by
      rw [← RingHom.comp_apply (w.f) (B.ιr n) y, ← Polynomial.hom_eval₂, hy, map_zero]
    rw [Polynomial.IsRoot, ← e, Polynomial.eval_map, ← h3]
    congr 1
    exact RingHom.ext fun y => by simp [Pf.ιr_r]
  obtain ⟨T, u, hT, hu, hw⟩ := Pf.exC Q td ai
  have c := ((B.cov_om.comp (Pf.cover_of_isAlmostIsoModT w aw rw)).comp ⟨hw, fun P hP => hP.ai u hu⟩)
  exact ⟨T, _, hT, c.wi, c.cl⟩
end
end PerfectRingCohomology
end
