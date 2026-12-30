import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.EdgeMap
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.BarResolution
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Main
section

open CategoryTheory Function
universe u u'
namespace PerfectRingCohomology.Q
noncomputable section
variable {R : Type} [CommRing R]

theorem H_bij {K : Cx.{u} R} {K' : Cx.{u'} R} (φ : Cx.Hom (RingHom.id R) K K')
    (h : ∀ n, Bijective (φ.f n)) (n : ℕ) : Bijective (φ.H n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨z, rfl⟩ := K.cl_surj n x
    rw [Cx.Hom.H_cl, Cx.cl_eq_zero] at hx
    rw [Cx.cl_eq_zero]
    cases n with
    | zero =>
      have : φ.f 0 z.1 = 0 := hx
      rw [show z.1 = 0 from (h 0).1 (this.trans (map_zero _).symm)]; exact zero_mem _
    | succ n =>
      obtain ⟨y', hy'⟩ := hx
      obtain ⟨y, rfl⟩ := (h n).2 y'
      refine ⟨y, (h (n + 1)).1 ?_⟩
      rw [φ.comm]; exact hy'
  · obtain ⟨z, rfl⟩ := K'.cl_surj n x
    obtain ⟨y, hy⟩ := (h n).2 z.1
    have hd : K.d n y = 0 := (h (n + 1)).1 (by
      rw [φ.comm, hy, map_zero]; exact z.2)
    exact ⟨K.cl n ⟨y, hd⟩, by rw [Cx.Hom.H_cl]; exact congrArg _ (Subtype.ext hy)⟩

variable {C : Type 1} [Category.{0} C]
def barCohomologyEquiv (F : C ⥤ ModuleCat.{0} R) (a : ℕ) : (barCochainComplex F).H a ≃ₗ[R] FunctorExtGroup (ZZ C) F a :=
  (LinearEquiv.ofBijective ((barEv F).H a) (H_bij _ (barEv_bij F) a)).symm.trans
    (LinearEquiv.ofBijective (((bar C).resolutionCouple F).edge a) (Couple.edge_bij _ (fun q b x => by
      have := bar_proj (C := C) b
      exact FunctorExtGroup.proj x) a))
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_span_singleton_pow_smul_top {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (a : A) (n : ℕ) (x : M) :
    x ∈ ((span {a}) ^ n • ⊤ : Submodule A M) ↔ ∃ y, x = a ^ n • y := by
  rw [span_singleton_pow, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp [eq_comm]
theorem isAdicComplete_span_singleton_iff {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] (a : A) :
    IsAdicComplete (span {a}) M ↔ (∀ x : M, (∀ n, ∃ y, x = a ^ n • y) → x = 0) ∧
      ∀ f : ℕ → M, (∀ m n, m ≤ n → ∃ y, f m - f n = a ^ m • y) → ∃ L, ∀ n, ∃ y, f n - L = a ^ n • y := by
  constructor
  · intro h
    refine ⟨fun x hx => h.toIsHausdorff.haus' x fun n => SModEq.sub_mem.2 ((mem_span_singleton_pow_smul_top a n _).2 ?_),
      fun f hf => ?_⟩
    · obtain ⟨y, hy⟩ := hx n; exact ⟨y, by rw [sub_zero]; exact hy⟩
    · obtain ⟨L, hL⟩ := h.toIsPrecomplete.prec' f fun {m n} e => SModEq.sub_mem.2 ((mem_span_singleton_pow_smul_top a m _).2 (hf m n e))
      exact ⟨L, fun n => (mem_span_singleton_pow_smul_top a n _).1 (SModEq.sub_mem.1 (hL n))⟩
  · rintro ⟨h1, h2⟩
    refine { toIsHausdorff := ⟨fun x hx => h1 x fun n => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
    · obtain ⟨y, hy⟩ := (mem_span_singleton_pow_smul_top a n _).1 (SModEq.sub_mem.1 (hx n)); exact ⟨y, by rw [← hy, sub_zero]⟩
    · obtain ⟨L, hL⟩ := h2 f fun m n e => (mem_span_singleton_pow_smul_top a m _).1 (SModEq.sub_mem.1 (hf e))
      exact ⟨L, fun n => SModEq.sub_mem.2 ((mem_span_singleton_pow_smul_top a n _).2 (hL n))⟩
theorem isAdicComplete_span_singleton_pi {A : Type*} [CommRing A] {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] (a : A) (h : ∀ i, IsAdicComplete (span {a}) (M i)) :
    IsAdicComplete (span {a}) (∀ i, M i) := by
  refine (isAdicComplete_span_singleton_iff a).2 ⟨fun x hx => funext fun i => ((isAdicComplete_span_singleton_iff a).1 (h i)).1 (x i) fun n => ?_,
    fun f hf => ?_⟩
  · obtain ⟨y, hy⟩ := hx n; exact ⟨y i, congrFun hy i⟩
  · have := fun i => ((isAdicComplete_span_singleton_iff a).1 (h i)).2 (fun n => f n i) fun m n e => by
      obtain ⟨y, hy⟩ := hf m n e; exact ⟨y i, congrFun hy i⟩
    choose L hL using this
    refine ⟨L, fun n => ?_⟩
    choose y hy using fun i => hL i n
    exact ⟨y, funext hy⟩

abbrev TT (B : Pf p) : Type := B.T
scoped instance (B : Pf p) : Algebra (Ainf p) (TT B) := (B.s.comp WittVector.constantCoeff).toAlgebra
theorem TT_smul (B : Pf p) (a : Ainf p) (x : TT B) :
    a • x = B.s (a.coeff 0) * x := rfl
theorem teichmuller_pow_smul_eq (B : Pf p) (x : TT B) (k : ℕ) :
    (tm (pb p)) ^ k • x = B.t ^ k * x := by
  rw [TT_smul, ← map_pow, ← map_pow]
  change B.s ((WittVector.teichmuller p (pb p ^ k)).coeff 0) * _ = _
  rw [WittVector.teichmuller_coeff_zero]
def TT.map {B C : Pf p} (f : B ⟶ C) : TT B →ₗ[Ainf p] TT C where
  toFun := f.f
  map_add' := map_add f.f
  map_smul' a x := by
    exact (map_mul f.f (B.s _) x).trans (congrArg (· * f.f x) (RingHom.congr_fun f.hs _))
variable (p) in
def UnderlyingAinfModuleFunctor : Pf p ⥤ ModuleCat.{0} (Ainf p) where
  obj B := ModuleCat.of _ (TT B)
  map f := ModuleCat.ofHom (TT.map f)
  map_id _ := rfl
  map_comp _ _ := rfl
theorem TF_map_apply {B C : Pf p} (f : B ⟶ C) (x : TT B) : (UnderlyingAinfModuleFunctor p).map f x = (f.f x : C.T) := rfl
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (hX : PerfectTestObject p ⥤ Type)

abbrev TiltBarComplex : Cx.{1} (Ainf p) := barCochainComplex (onE hX (UnderlyingAinfModuleFunctor p))
abbrev ob {n : ℕ} (s : Fin (n + 1) ⥤ hX.Elements) : PerfectTestObject p := (s.obj (Fin.last n)).1
def fr (B : Pf p) : TT B →+ TT B := B.frob.toRingHom.toAddMonoidHom
theorem fr_apply (B : Pf p) (y : TT B) : fr B y = y ^ p := rfl
theorem coeff_p : ((p : Ainf p)).coeff 0 = 0 := by
  change WittVector.constantCoeff (p : Ainf p) = 0
  rw [map_natCast, CharP.cast_eq_zero]
theorem tt_p (B : Pf p) (y : TT B) : (p : Ainf p) • y = 0 := by
  rw [TT_smul, coeff_p, map_zero, zero_mul]
theorem eq_zero_of_teichmuller_smul_eq_zero (B : Pf p) (hB : B.IsCompleteTotallyDisconnectedAIC) (y : TT B) (h : tm (pb p) • y = 0) : y = 0 := by
  have h' := teichmuller_pow_smul_eq B y 1
  rw [pow_one, h, pow_one] at h'
  exact hB.td.1 _ h'.symm
theorem tt_lin (B : Pf p) (a : Ainf p) (y : TT B) : fr B (a • y) = φA a • fr B y := by
  rw [fr_apply, fr_apply, TT_smul, TT_smul, mul_pow, ← map_pow]
  congr 2
theorem tt_nat {B C : Pf p} (f : B ⟶ C) (y : TT B) : fr C (TT.map f y) = TT.map f (fr B y) :=
  (map_pow f.f _ p).symm
theorem isAdicComplete_TT (B : Pf p) (h : B.IsCompleteTotallyDisconnectedAIC) : IsAdicComplete (span {tm (pb p)}) (TT B) := by
  have h1 := (isAdicComplete_span_singleton_iff (M := B.T) B.t).1 (by have := h.cpl; rwa [B.htI] at this)
  refine (isAdicComplete_span_singleton_iff _).2 ⟨fun x hx => h1.1 x fun n => ?_, fun f hf => ?_⟩
  · obtain ⟨y, hy⟩ := hx n; exact ⟨y, hy.trans (teichmuller_pow_smul_eq B y n)⟩
  · obtain ⟨L, hL⟩ := h1.2 f fun m n e => by
      obtain ⟨y, hy⟩ := hf m n e; exact ⟨y, hy.trans (teichmuller_pow_smul_eq B y m)⟩
    exact ⟨L, fun n => by obtain ⟨y, hy⟩ := hL n; exact ⟨y, hy.trans (teichmuller_pow_smul_eq B y n).symm⟩⟩
theorem tt_fix (B : Pf p) (hB : B.IsCompleteTotallyDisconnectedAIC) (k : ℕ) (y : TT B) (h : fr B y = tm (pb p) ^ (k * (p - 1)) • y) :
    ∃ z : TT B, y = tm (pb p) ^ k • z := by
  obtain ⟨z, -, hz⟩ := (as' hB).fix k y (h.trans (teichmuller_pow_smul_eq B y _))
  exact ⟨z, hz.trans (teichmuller_pow_smul_eq B z k).symm⟩
theorem tt_onto (B : Pf p) (hB : B.IsCompleteTotallyDisconnectedAIC) (k : ℕ) (e : TT B) :
    ∃ y : TT B, fr B y - tm (pb p) ^ (k * (p - 1)) • y = e := by
  obtain ⟨y, hy⟩ := (as' hB).onto (B.t ^ (k * (p - 1))) e
  exact ⟨y, (congrArg (fun w => fr B y - w) (teichmuller_pow_smul_eq B y _)).trans hy⟩
def Φ (n : ℕ) : (TiltBarComplex hX).X n →+ (TiltBarComplex hX).X n where
  toFun x s := fr (ob hX s).toPf (x s)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
theorem Φ_apply (n : ℕ) (x : (TiltBarComplex hX).X n) (s) : Φ hX n x s = fr (ob hX s).toPf (x s) := rfl
theorem phiCx : PhiModuleComplex (TiltBarComplex hX).d (Φ hX) where
  dd := (TiltBarComplex hX).dd
  pz n y := funext fun s => tt_p _ (y s)
  tf n y h := funext fun s => eq_zero_of_teichmuller_smul_eq_zero _ (ob hX s).tp (y s) (congrFun h s)
  cpl n := isAdicComplete_span_singleton_pi _ fun s => isAdicComplete_TT _ (ob hX s).tp
  bij n := by
    refine ⟨fun x y h => funext fun s => (ob hX s).toPf.frob.injective (congrFun h s), fun y => ?_⟩
    exact ⟨fun s => (ob hX s).toPf.frob.symm (y s), funext fun s => (ob hX s).toPf.frob.apply_symm_apply _⟩
  lin n a y := funext fun s => tt_lin _ a (y s)
  comm n y := funext fun s => by
    have e1 := congrFun (Cx.alt_d (barCochainFace (onE hX (UnderlyingAinfModuleFunctor p))) (barCochainFace_barCochainFace _) n y) s
    have e2 := congrFun (Cx.alt_d (barCochainFace (onE hX (UnderlyingAinfModuleFunctor p))) (barCochainFace_barCochainFace _) n (Φ hX n y)) s
    rw [Φ_apply]
    refine (congrArg _ e1).trans (Eq.trans ?_ e2.symm)
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine (map_sum (fr (ob hX s).toPf) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    refine (map_zsmul (fr (ob hX s).toPf) _ _).trans (congrArg _ ?_)
    exact tt_nat (s.map (homOfLE (Fin.le_last (i.succAbove (Fin.last n))))).1.f (y (fc (cf i) ⋙ s))
  fix n k y h := by
    have := fun s => tt_fix _ (ob hX s).tp k (y s) (congrFun h s)
    choose z hz using this
    exact ⟨z, funext hz⟩
  onto n k e := by
    have := fun s => tt_onto _ (ob hX s).tp k (e s)
    choose y hy using this
    refine ⟨0, y, funext fun s => ?_⟩
    simp only [add_zero, zero_mul, pow_zero, one_smul]
    exact hy s
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
universe u u'
namespace PerfectRingCohomology.Q
noncomputable section
variable {p' : ℕ} [Fact p'.Prime] {R : Type} [CommRing R] {K : Cx.{u} R} {K' : Cx.{u'} R} (ρ : Cx.Hom (RingHom.id R) K K') (t : R)
theorem Bd_eq (n : ℕ) : Bd K.d n = K.B n := by cases n <;> rfl
def modCyclesToCycles (hk : ∀ n x, x ∈ tS t (K.X n) → ρ.f n x = 0) (n : ℕ) : CocyclesModT K.d t n →ₗ[R] K'.Z n :=
  ((ρ.f n).comp (CocyclesModT K.d t n).subtype).codRestrict _ fun x => by
    change K'.d n (ρ.f n x.1) = 0
    rw [← ρ.comm]; exact hk _ _ x.2
def htMap (hk : ∀ n x, x ∈ tS t (K.X n) → ρ.f n x = 0) (n : ℕ) : CohomologyModT K.d t n →ₗ[R] K'.H n :=
  Submodule.liftQ _ (K'.cl n ∘ₗ modCyclesToCycles ρ t hk n) fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Cx.cl_eq_zero]
    have hx' : x.1 ∈ Bd K.d n ⊔ tS t _ := hx
    obtain ⟨b, hb, c, hc, e⟩ := Submodule.mem_sup.1 hx'
    change ρ.f n x.1 ∈ K'.B n
    rw [← e, map_add, hk n c hc, add_zero]
    rw [Bd_eq] at hb
    exact ρ.mem_B hb
theorem htMap_bij (hk : ∀ n x, x ∈ tS t (K.X n) ↔ ρ.f n x = 0) (hs : ∀ n, Surjective (ρ.f n)) (n : ℕ) :
    Bijective (htMap ρ t (fun n x h => (hk n x).1 h) n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change K'.cl n _ = 0 at hx
    rw [Cx.cl_eq_zero] at hx
    change ρ.f n x.1 ∈ K'.B n at hx
    change x.1 ∈ Bd K.d n ⊔ tS t _
    cases n with
    | zero => exact Submodule.mem_sup_right ((hk 0 x.1).2 hx)
    | succ n =>
      obtain ⟨y', hy'⟩ := hx
      obtain ⟨y, rfl⟩ := hs n y'
      rw [← ρ.comm] at hy'
      have : x.1 - K.d n y ∈ tS t _ := (hk _ _).2 (by rw [map_sub, hy', sub_self])
      rw [show x.1 = K.d n y + (x.1 - K.d n y) by abel]
      exact Submodule.add_mem_sup ⟨y, rfl⟩ this
  · obtain ⟨z, rfl⟩ := K'.cl_surj n y
    obtain ⟨x, hx⟩ := hs n z.1
    have hz : x ∈ CocyclesModT K.d t n := by
      change K.d n x ∈ tS t _
      rw [hk, ρ.comm, hx]; exact z.2
    exact ⟨Submodule.Quotient.mk ⟨x, hz⟩, congrArg (K'.cl n) (Subtype.ext hx)⟩
theorem almostFG_of_bijective {N N' : Type*} [AddCommGroup N] [Module (Ainf p') N] [AddCommGroup N'] [Module (Ainf p') N']
    (g : N →ₗ[Ainf p'] N') (hg : Bijective g) (h : IsAlmostFinitelyGenerated p' (Ainf p') N') : IsAlmostFinitelyGenerated p' (Ainf p') N := by
  intro x hx
  obtain ⟨N₀, hf, hN⟩ := h x hx
  let e := LinearEquiv.ofBijective g hg
  refine ⟨N₀.map e.symm.toLinearMap, hf.map _, fun y => ⟨tm x • g y, hN _, ?_⟩⟩
  change e.symm (tm x • e y) = _
  rw [map_smul, LinearEquiv.symm_apply_apply]; rfl
end
variable {p : ℕ} [Fact p.Prime]
noncomputable section
abbrev WittDefiningSubmodule (B : Pf p) : Submodule (Ainf p) B.W := span {(p : Ainf p), tm (pb p)} • ⊤
theorem mem_wittDefiningSubmodule (B : Pf p) (w : B.W) (h : B.c0 w = 0) : w ∈ WittDefiningSubmodule B := by
  obtain ⟨v, hv⟩ := (B.W_dvd w).2 h
  let v' : B.W := v
  have e : (p : Ainf p) • v' = w := by
    rw [Algebra.smul_def, map_natCast]; exact hv.symm
  rw [← e]; exact Submodule.smul_mem_smul (subset_span (by simp)) trivial
def toWittQuotient (B : Pf p) : TT B →ₗ[Ainf p] (TiltModTFunctor p).obj B where
  toFun x := Submodule.Quotient.mk (p := WittDefiningSubmodule B) (B.tm x)
  map_add' x y := (Submodule.Quotient.eq (WittDefiningSubmodule B)).2 (mem_wittDefiningSubmodule B _ (by
    change B.c0 (B.tm (x + y) - (B.tm x + B.tm y)) = 0
    rw [map_sub, B.constantCoeff_teichmuller₃, map_add, B.constantCoeff_teichmuller₃, B.constantCoeff_teichmuller₃, sub_self]))
  map_smul' a x := (Submodule.Quotient.eq (WittDefiningSubmodule B)).2 (mem_wittDefiningSubmodule B _ (by
    change B.c0 (B.tm (B.s (a.coeff 0) * x) - WittVector.map B.s a * B.tm x) = 0
    rw [map_sub, B.constantCoeff_teichmuller₃, map_mul, B.constantCoeff_teichmuller₃]
    change _ - (WittVector.map B.s a).coeff 0 * x = 0
    rw [WittVector.map_coeff, sub_self]))
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem toWittQuotient_surjective (B : Pf p) : Surjective (toWittQuotient B) := fun y => by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (WittDefiningSubmodule B) y
  have : ∀ w' : WittVector p B.T, B.c0 (B.tm (B.c0 w') - w') = 0 := fun w' => by
    rw [map_sub, B.constantCoeff_teichmuller₃, sub_self]
  exact ⟨B.c0 w, (Submodule.Quotient.eq _).2 (mem_wittDefiningSubmodule B _ (this w))⟩
theorem t_dvd_c0_of_mem_Iq (B : Pf p) (w : B.W) (h : w ∈ WittDefiningSubmodule B) : B.t ∣ B.c0 w := by
  refine Submodule.smul_induction_on h (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · have hr' : r ∈ J0 p := by rw [J0_eq]; exact hr
    obtain ⟨c, hc⟩ := mem_span_singleton.1 ((J0_iff r).1 hr')
    have key : ∀ n' : WittVector p B.T, B.t ∣ B.c0 (WittVector.map B.s r * n') := fun n' => by
      rw [map_mul]
      change B.t ∣ (WittVector.map B.s r).coeff 0 * _
      rw [WittVector.map_coeff, hc, map_mul]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    exact key n
  · have : ∀ x' y' : WittVector p B.T, B.c0 (x' + y') = B.c0 x' + B.c0 y' := fun _ _ => map_add _ _ _
    exact (congrArg (fun z => B.t ∣ z) (this x y)).mpr (dvd_add hx hy)
theorem toWittQuotient_eq_zero_iff (B : Pf p) (x : TT B) : toWittQuotient B x = 0 ↔ ∃ y : TT B, x = B.t * y := by
  constructor
  · intro h
    have := t_dvd_c0_of_mem_Iq B _ ((Submodule.Quotient.mk_eq_zero _).1 h)
    rwa [B.constantCoeff_teichmuller₃] at this
  · rintro ⟨y, rfl⟩
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    let v : B.W := B.tm y
    have e : tm (pb p) • v = B.tm (B.t * y) := by
      rw [Algebra.smul_def]
      change WittVector.map B.s (tm (pb p)) * B.tm y = _
      rw [WittVector.map_teichmuller, ← map_mul]
    rw [← e]; exact Submodule.smul_mem_smul (subset_span (by simp)) trivial
theorem toWittQuotient_naturality {B C : Pf p} (f : B ⟶ C) (x : TT B) : (TiltModTFunctor p).map f (toWittQuotient B x) = toWittQuotient C (f.f x) :=
  congrArg (Submodule.Quotient.mk (p := WittDefiningSubmodule C)) (WittVector.map_teichmuller _ f.f x)
theorem TT_t (B : Pf p) (x : TT B) : tm (pb p) • x = B.t * x := by
  have := teichmuller_pow_smul_eq B x 1; rwa [pow_one, pow_one] at this

variable (hX : PerfectTestObject p ⥤ Type)
def ρT : Cx.Hom (RingHom.id _) (TiltBarComplex hX) (barCochainComplex (onE hX (TiltModTFunctor p))) :=
  Cx.altMap (fun n => LinearMap.pi fun s => (toWittQuotient (ob hX s).toPf).comp (LinearMap.proj s))
    fun n i x => funext fun s => (toWittQuotient_naturality (s.map (homOfLE (Fin.le_last (i.succAbove (Fin.last n))))).1.f
      (x (fc (cf i) ⋙ s))).symm
theorem ρT_apply (n : ℕ) (x : (TiltBarComplex hX).X n) (s) : (ρT hX).f n x s = toWittQuotient (ob hX s).toPf (x s) := rfl
theorem ρT_ker (n : ℕ) (x : (TiltBarComplex hX).X n) : x ∈ tS (tm (pb p)) ((TiltBarComplex hX).X n) ↔ (ρT hX).f n x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    funext s
    exact (toWittQuotient_eq_zero_iff _ _).2 ⟨y s, TT_t _ (y s)⟩
  · intro h
    have := fun s => (toWittQuotient_eq_zero_iff _ (x s)).1 (congrFun h s)
    choose y hy using this
    refine ⟨y, funext fun s => ?_⟩
    exact (TT_t _ (y s)).trans (hy s).symm
theorem ρT_surj (n : ℕ) : Surjective ((ρT hX).f n) := fun y => by
  have := fun s => toWittQuotient_surjective (ob hX s).toPf (y s)
  choose x hx using this
  exact ⟨x, funext hx⟩
theorem isAlmostFinitelyGenerated_Ht_KT (hA : ∀ i, IsAlmostFinitelyGenerated p (Ainf p) (FunctorExtGroup (ZZ hX.Elements) (onE hX (TiltModTFunctor p)) i)) (i : ℕ) :
    IsAlmostFinitelyGenerated p (Ainf p) (CohomologyModT (TiltBarComplex hX).d (tm (pb p)) i) := by
  have h1 := htMap_bij (ρT hX) (tm (pb p)) (ρT_ker hX) (ρT_surj hX) i
  have h2 := (barCohomologyEquiv (onE hX (TiltModTFunctor p)) i).bijective
  exact almostFG_of_bijective ((barCohomologyEquiv (onE hX (TiltModTFunctor p)) i).toLinearMap ∘ₗ
    htMap (ρT hX) (tm (pb p)) (fun n x h => (ρT_ker hX n x).1 h) i) (h2.comp h1) (hA i)
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def zc (c : PerfectTestObject p) : ZMod (p ^ 1) →+* c.T := c.s.comp (ZMod.castHom (by rw [pow_one]) (Fl p))
def locallyConstantToTilt (c : PerfectTestObject p) : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ 1)) →+ c.T :=
  (Classical.choose ((PerfectRingCohomology.lc c).hom c.T c.c0 (ZMod (p ^ 1)) (zc c))).toAddMonoidHom
theorem locallyConstantToTilt_eq (c : PerfectTestObject p) (f) : locallyConstantToTilt c f = c.lc c.c0 (zc c) f :=
  Classical.choose_spec ((PerfectRingCohomology.lc c).hom c.T c.c0 (ZMod (p ^ 1)) (zc c)) f
theorem locallyConstantToTilt_naturality {c c' : PerfectTestObject p} (a : c ⟶ c') (f) : a.f.f (locallyConstantToTilt c f) = locallyConstantToTilt c' ((Lam p 1).map a f) := by
  refine (congrArg a.f.f (locallyConstantToTilt_eq c f)).trans (Eq.trans ?_ (locallyConstantToTilt_eq c' _).symm)
  have h := (PerfectRingCohomology.lc c).nat c' a c.T c'.T c.c0 c'.c0 a.f.f (RingHom.ext fun x => by
    change a.f.f (x.coeff 0) = (WittVector.map a.f.f x).coeff 0
    rw [WittVector.map_coeff]) (ZMod (p ^ 1)) (zc c) f
  refine h.trans ?_
  have e : (a.f.f ∘ zc c) = zc c' := funext fun k => by
    change a.f.f (c.s _) = c'.s _
    rw [← RingHom.comp_apply a.f.f c.s, a.f.hs]
  rw [e]; rfl
theorem ker_c0 (c : PerfectTestObject p) : RingHom.ker c.c0 = span {(p : WittVector p c.T) ^ 1} := by
  ext x; rw [RingHom.mem_ker, pow_one, mem_span_singleton, c.W_dvd]
theorem locallyConstantToTilt_injective (c : PerfectTestObject p) : Injective (locallyConstantToTilt c) := fun f g h => by
  rw [locallyConstantToTilt_eq, locallyConstantToTilt_eq] at h
  exact ((PerfectRingCohomology.ker c).kerW 1 c.T c.c0 (ker_c0 c) (zc c)).1 h
theorem pow_p_eq_self_iff_locallyConstantToTilt (c : PerfectTestObject p) (y : c.T) : y ^ p = y ↔ ∃ f, locallyConstantToTilt c f = y := by
  have := ((PerfectRingCohomology.ker c).kerW 1 c.T c.c0 (ker_c0 c) (zc c)).2 (c.tm y)
  rw [Pf.frobenius_teichmuller₅, c.constantCoeff_teichmuller₃, c.constantCoeff_teichmuller₃] at this
  simp only [locallyConstantToTilt_eq]; exact this
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (hX : PerfectTestObject p ⥤ Type)
abbrev ZModPowBarComplex (n : ℕ) : Cx.{1} ℤ_[p] := barCochainComplex (CategoryOfElements.π hX ⋙ Lam p n)
def ιn (n : ℕ) : (ZModPowBarComplex hX 1).X n →+ (TiltBarComplex hX).X n where
  toFun x s := locallyConstantToTilt (ob hX s) (x s)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _
theorem ιn_apply (n : ℕ) (x : (ZModPowBarComplex hX 1).X n) (s) : ιn hX n x s = locallyConstantToTilt (ob hX s) (x s) := rfl
theorem ιn_comm (n : ℕ) (x : (ZModPowBarComplex hX 1).X n) : ιn hX (n + 1) ((ZModPowBarComplex hX 1).d n x) = (TiltBarComplex hX).d n (ιn hX n x) := by
  funext s
  have e1 := congrFun (Cx.alt_d (barCochainFace (CategoryOfElements.π hX ⋙ Lam p 1)) (barCochainFace_barCochainFace _) n x) s
  have e2 := congrFun (Cx.alt_d (barCochainFace (onE hX (UnderlyingAinfModuleFunctor p))) (barCochainFace_barCochainFace _) n (ιn hX n x)) s
  refine (congrArg (locallyConstantToTilt (ob hX s)) e1).trans (Eq.trans ?_ e2.symm)
  simp only [Finset.sum_apply, Pi.smul_apply]
  refine (map_sum (locallyConstantToTilt (ob hX s)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (map_zsmul (locallyConstantToTilt (ob hX s)) _ _).trans (congrArg _ ?_)
  exact (locallyConstantToTilt_naturality (s.map (homOfLE (Fin.le_last (i.succAbove (Fin.last n))))).1 (x (fc (cf i) ⋙ s))).symm
theorem ιn_inj (n : ℕ) : Injective (ιn hX n) := fun x y h =>
  funext fun s => locallyConstantToTilt_injective _ (congrFun h s)
theorem ιn_fix (n : ℕ) (y : (TiltBarComplex hX).X n) : Φ hX n y = y ↔ ∃ x, ιn hX n x = y := by
  constructor
  · intro h
    have := fun s => (pow_p_eq_self_iff_locallyConstantToTilt (ob hX s) (y s)).1 (congrFun h s)
    choose x hx using this
    exact ⟨x, funext hx⟩
  · rintro ⟨x, rfl⟩
    funext s
    exact (pow_p_eq_self_iff_locallyConstantToTilt (ob hX s) _).2 ⟨x s, rfl⟩
theorem zModPowBarComplex_one_p_smul (n : ℕ) (x : (ZModPowBarComplex hX 1).X n) : (p : ℤ) • x = 0 := funext fun s => by
  let f : LocallyConstant (PrimeSpectrum (ob hX s).A) (ZMod (p ^ 1)) := x s
  change (p : ℤ) • f = 0
  ext q
  change (p : ℤ) • f q = 0
  rw [zsmul_eq_mul, Int.cast_natCast, ← pow_one (p : ZMod (p ^ 1)), ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
theorem H_p (n : ℕ) (g : (ZModPowBarComplex hX 1).H n) : (p : ℤ) • g = 0 := by
  obtain ⟨z, rfl⟩ := (ZModPowBarComplex hX 1).cl_surj n g
  rw [← map_zsmul]
  exact ((ZModPowBarComplex hX 1).cl_eq_zero _).2 (by
    change (p : ℤ) • z.1 ∈ _
    rw [zModPowBarComplex_one_p_smul]; exact zero_mem _)
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (hX : PerfectTestObject p ⥤ Type)

theorem zsmul_mod (n : ℕ) (g : (ZModPowBarComplex hX 1).H n) (a : ℤ) : a • g = ((a : ZMod p).val : ℤ) • g := by
  rw [ZMod.val_intCast]
  conv_lhs => rw [← Int.emod_add_ediv_mul a p]
  rw [add_smul, mul_smul, H_p, smul_zero, add_zero]
theorem zModPowBarComplex_one_cohomology_finite (hA : ∀ i, IsAlmostFinitelyGenerated p (Ainf p) (FunctorExtGroup (ZZ hX.Elements) (onE hX (TiltModTFunctor p)) i)) (i : ℕ) :
    Finite ((ZModPowBarComplex hX 1).H i) := by
  obtain ⟨r, y, hy, hsp, -, -⟩ := PerfectRingCohomology.PhiModuleAlgebra.phiMod (TiltBarComplex hX).X (TiltBarComplex hX).d (Φ hX) (phiCx hX) (isAlmostFinitelyGenerated_Ht_KT hX hA) i
  have hw := fun k => (ιn_fix hX i (y k)).1 (hy k).1
  choose w hw using hw
  have hwz : ∀ k, (ZModPowBarComplex hX 1).d i (w k) = 0 := fun k => ιn_inj hX (i + 1) (by
    rw [ιn_comm, hw, (hy k).2, map_zero])
  have hwz' : ∀ k, w k ∈ (ZModPowBarComplex hX 1).Z i := fun k => LinearMap.mem_ker.2 (hwz k)
  let g : Fin r → (ZModPowBarComplex hX 1).H i := fun k => (ZModPowBarComplex hX 1).cl i ⟨w k, hwz' k⟩
  refine Finite.of_surjective (fun a : Fin r → ZMod p => ∑ k, ((a k).val : ℤ) • g k) fun h => ?_
  obtain ⟨z, rfl⟩ := (ZModPowBarComplex hX 1).cl_surj i h
  have hz1 : Φ hX i (ιn hX i z.1) = ιn hX i z.1 := (ιn_fix hX i _).2 ⟨_, rfl⟩
  have hz2 : (TiltBarComplex hX).d i (ιn hX i z.1) = 0 := by rw [← ιn_comm, show (ZModPowBarComplex hX 1).d i z.1 = 0 from z.2, map_zero]
  obtain ⟨a, ha⟩ := hsp _ hz1 hz2
  have e : ιn hX i z.1 - ∑ k, a k • y k = ιn hX i (z.1 - ∑ k, a k • w k) := by
    rw [map_sub, map_sum]; simp only [map_zsmul, hw]
  have hb : z.1 - ∑ k, a k • w k ∈ (ZModPowBarComplex hX 1).B i := by
    rw [e] at ha
    cases i with
    | zero =>
      have : ιn hX 0 (z.1 - ∑ k, a k • w k) = ιn hX 0 0 := ha.trans (map_zero _).symm
      rw [ιn_inj hX 0 this]; exact zero_mem _
    | succ m =>
      obtain ⟨e', he1, he2⟩ := ha
      obtain ⟨e'', rfl⟩ := (ιn_fix hX m e').1 he1
      exact ⟨e'', ιn_inj hX (m + 1) (by rw [ιn_comm]; exact he2)⟩
  refine ⟨fun k => (a k : ZMod p), ?_⟩
  simp only [← zsmul_mod]
  rw [eq_comm, ← sub_eq_zero]
  have : (ZModPowBarComplex hX 1).cl i z - ∑ k, a k • g k = (ZModPowBarComplex hX 1).cl i ⟨z.1 - ∑ k, a k • w k, Submodule.sub_mem _ z.2
      (Submodule.sum_mem _ fun k _ => zsmul_mem (hwz' k) (a k))⟩ := by
    have h1 : (ZModPowBarComplex hX 1).cl i (z - ∑ k, a k • (⟨w k, hwz' k⟩ : (ZModPowBarComplex hX 1).Z i)) =
        (ZModPowBarComplex hX 1).cl i z - ∑ k, a k • g k := by
      rw [map_sub, map_sum]; simp only [map_zsmul]; rfl
    rw [← h1]; congr 1; ext; simp
  rw [this, Cx.cl_eq_zero]; exact hb
theorem zModP_cohomology_finite (hA : ∀ i, IsAlmostFinitelyGenerated p (Ainf p) (FunctorExtGroup (ZZ hX.Elements) (onE hX (TiltModTFunctor p)) i)) (i : ℕ) :
    Finite (FunctorExtGroup (ZZ hX.Elements) (CategoryOfElements.π hX ⋙ Lam p 1) i) :=
  have := zModPowBarComplex_one_cohomology_finite hX hA i
  Finite.of_equiv _ (barCohomologyEquiv _ i).toEquiv
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (hX : PerfectTestObject p ⥤ Type)

theorem fin_mid {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C)
    (h : Exact f g) [Finite A] [Finite C] : Finite B := by
  have hK : Finite g.ker := by
    refine Set.Finite.to_subtype ((Set.finite_range f).subset fun x hx => (h x).1 hx)
  have hQ : Finite (B ⧸ g.ker) := Finite.of_injective _ (QuotientAddGroup.kerLift_injective g)
  exact Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := g.ker)).symm

theorem shortExact_zmod_pow (n m : ℕ) : FunctorShortExact (Functor.whiskerLeft (CategoryOfElements.π hX) (locallyConstantMulPow (p := p) (Nat.le_add_left m n)))
    (Functor.whiskerLeft (CategoryOfElements.π hX) (Lam.r (p := p) (Nat.le_add_right n m))) where
  inj c x y hxy := LocallyConstant.ext fun q => zmodMulPow_injective (Nat.le_add_left m n) (congrArg (fun φ =>
    DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ (n + m)))) φ q) hxy)
  ex c y := by
    constructor
    · intro hy
      have h0 : ∀ q, zmodPowReduction₃ (Nat.le_add_right n m) (locallyConstantEval (c := c.1) y q) = 0 := fun q => congrArg (fun φ =>
        DFunLike.coe (F := LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n))) φ q) hy
      let sec : ZMod (p ^ (n + m)) → ZMod (p ^ m) := fun v =>
        if hv : zmodPowReduction₃ (Nat.le_add_right n m) v = 0 then Classical.choose (exists_zmodMulPow_eq_of_reduction_eq_zero n m v hv) else 0
      refine ⟨LocallyConstant.map sec (show LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ (n + m))) from y),
        LocallyConstant.ext fun q => ?_⟩
      change zmodMulPow (Nat.le_add_left m n) (sec (locallyConstantEval (c := c.1) y q)) = locallyConstantEval (c := c.1) y q
      simp only [sec, dif_pos (h0 q)]
      exact Classical.choose_spec (exists_zmodMulPow_eq_of_reduction_eq_zero n m _ (h0 q))
    · rintro ⟨x, rfl⟩
      exact LocallyConstant.ext fun q => zmodPowReduction_zmodMulPow_eq_zero n m _
  surj c y := ⟨LocallyConstant.map (fun v : ZMod (p ^ n) => (v.val : ZMod (p ^ (n + m))))
      (show LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ n)) from y), LocallyConstant.ext fun q => by
    change zmodPowReduction₃ (Nat.le_add_right n m) ((locallyConstantEval (c := c.1) y q).val : ZMod (p ^ (n + m))) = locallyConstantEval (c := c.1) y q
    rw [map_natCast, ZMod.natCast_zmod_val]⟩
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (hX : PerfectTestObject p ⥤ Type)
abbrev LL (i n : ℕ) : Type 2 := FunctorExtGroup (ZZ hX.Elements) (CategoryOfElements.π hX ⋙ Lam p n) i

theorem functorExtGroup_map_zero₂ {C : Type 1} [Category.{0} C] {R : Type} [CommRing R] {F F' : C ⥤ ModuleCat.{0} R}
    {q : ℕ} {P : Fab C} (x : FunctorExtGroup P F q) : FunctorExtGroup.map (0 : F ⟶ F') x = 0 := by
  have h := FunctorExtGroup.mapA_add (P := P) (0 : F ⟶ F') 0 x
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
theorem whisker_smul (r : ℤ_[p]) (F : PerfectTestObject p ⥤ ModuleCat.{0} ℤ_[p]) :
    Functor.whiskerLeft (CategoryOfElements.π hX) (r • 𝟙 F) = r • 𝟙 (CategoryOfElements.π hX ⋙ F) := rfl
theorem lam_kill (n : ℕ) : ((p : ℤ_[p]) ^ n) • 𝟙 (Lam p n) = 0 := lam_ext fun c x q => by
  change PadicInt.toZModPow n ((p : ℤ_[p]) ^ n) * locallyConstantEval x q = 0
  rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
theorem zModPow_cohomology_p_pow_smul (i n : ℕ) (x : LL hX i n) : ((p : ℤ_[p]) ^ n) • x = 0 := by
  have hz : Functor.whiskerLeft (CategoryOfElements.π hX) (0 : Lam p n ⟶ Lam p n) = 0 :=
    NatTrans.ext (funext fun _ => rfl)
  rw [FunctorExtGroup.smul_def, ← whisker_smul, lam_kill, hz, functorExtGroup_map_zero₂]
theorem zModPow_cohomology_finite (h1 : ∀ i, Finite (LL hX i 1)) (i n : ℕ) : Finite (LL hX i n) := by
  induction n with
  | zero =>
    have : Subsingleton (LL hX i 0) := ⟨fun x y => by
      have hx := zModPow_cohomology_p_pow_smul hX i 0 x; have hy := zModPow_cohomology_p_pow_smul hX i 0 y
      rw [pow_zero, one_smul] at hx hy; rw [hx, hy]⟩
    exact Finite.of_subsingleton
  | succ n ih =>
    have := h1 i
    exact fin_mid (FunctorExtGroup.map (Functor.whiskerLeft _ (locallyConstantMulPow (p := p) (Nat.le_add_left 1 n)))).toAddMonoidHom
      (FunctorExtGroup.map (Functor.whiskerLeft _ (Lam.r (p := p) (Nat.le_add_right n 1)))).toAddMonoidHom
      (FunctorExtGroup.ex₂ (shortExact_zmod_pow hX n 1) _ i)
def tow (h1 : ∀ i, Finite (LL hX i 1)) : Tow p (LL hX) where
  r i {n m} h := FunctorExtGroup.map (Functor.whiskerLeft _ (Lam.r h))
  s i {m k} h := FunctorExtGroup.map (Functor.whiskerLeft _ (locallyConstantMulPow h))
  δ i n m := FunctorExtGroup.δ (shortExact_zmod_pow hX n m) _ i
  fin := zModPow_cohomology_finite hX h1
  kill := zModPow_cohomology_p_pow_smul hX
  r_id i n x := by rw [locallyConstantReduction_refl]; exact FunctorExtGroup.mapA_id x
  r_r i n m k h h' x := by rw [← locallyConstantReduction_comp h h']; exact (FunctorExtGroup.mapA_comp _ _ x).symm
  r_s i n m h x := by
    refine (FunctorExtGroup.mapA_comp _ _ x).symm.trans ?_
    rw [FunctorExtGroup.smul_def, ← whisker_smul, ← locallyConstantMulPow_comp_reduction n m]; rfl
  r_δ i n m m' h x := by
    have := FunctorExtGroup.δ_nat (shortExact_zmod_pow hX n m') (shortExact_zmod_pow hX n m) (Functor.whiskerLeft _ (Lam.r h))
      (Functor.whiskerLeft _ (Lam.r (Nat.add_le_add_left h n))) (𝟙 _)
      (congrArg (Functor.whiskerLeft (CategoryOfElements.π hX)) (locallyConstantMulPow_reduction_comm n h).symm)
      ((congrArg (Functor.whiskerLeft (CategoryOfElements.π hX))
        (locallyConstantReduction_comp (p := p) (Nat.add_le_add_left h n) (Nat.le_add_right n m))).trans (Category.comp_id _).symm) x
    exact this.trans (congrArg _ (FunctorExtGroup.mapA_id x))
  ex1 i n m := FunctorExtGroup.ex₂ (shortExact_zmod_pow hX n m) _ i
  ex2 i n m := FunctorExtGroup.ex₃ (shortExact_zmod_pow hX n m) _ i
end
end PerfectRingCohomology.Q
end
