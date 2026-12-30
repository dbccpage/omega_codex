import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.AdicCompletion
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PerfectRings.SplitCovers
import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.Statement
section

open CategoryTheory Ideal PadicHodge AlgebraicGeometry Function
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem isAdicComplete_PC (R : Type) [CommRing R] : IsAdicComplete (span {(p : PadicCompletionRing₂ p R)}) (PadicCompletionRing₂ p R) := by
  have := AdicCompletion.isAdicComplete (M := R) (I := span {(p : R)}) (Submodule.fg_span_singleton _)
  have h := (IsAdicComplete.map_algebraMap_iff (I := span {(p : R)}) (S := PadicCompletionRing₂ p R) (M := PadicCompletionRing₂ p R)).2 this
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h
theorem padicCompletion_eval_eq_zero_iff {R : Type} [CommRing R] (n : ℕ) (x : PadicCompletionRing₂ p R) :
    AdicCompletion.evalₐ _ n x = 0 ↔ (p : PadicCompletionRing₂ p R) ^ n ∣ x := by
  refine ⟨fun h => ?_, ?_⟩
  · have : x ∈ (span {(p : R)} ^ n • ⊤ : Submodule R (PadicCompletionRing₂ p R)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
        ← AdicCompletion.factor_evalₐ_eq_eval _ x (by simp), h, map_zero]
    rw [span_singleton_pow, Submodule.ideal_span_singleton_smul] at this
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 this
    exact ⟨y, by simp [Algebra.smul_def]⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk _), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem_pow (mem_span_singleton_self _) n), zero_mul]
theorem padicCompletion_dense {R : Type} [CommRing R] (n : ℕ) (x : PadicCompletionRing₂ p R) :
    ∃ y : R, (p : PadicCompletionRing₂ p R) ^ n ∣ x - algebraMap R _ y := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (span {(p : R)}) n x)
  exact ⟨y, (padicCompletion_eval_eq_zero_iff n _).1 (by rw [map_sub, ← hy, AlgHom.commutes]; exact sub_self _)⟩
theorem padicCompletion_p_pow_dvd_algebraMap {R : Type} [CommRing R] (n : ℕ) (y : R) :
    (p : PadicCompletionRing₂ p R) ^ n ∣ algebraMap R _ y ↔ (p : R) ^ n ∣ y := by
  rw [← padicCompletion_eval_eq_zero_iff, AlgHom.commutes, ← mem_span_singleton, ← span_singleton_pow]
  exact Ideal.Quotient.eq_zero_iff_mem
theorem PC_eq_zero_of_p_mul_eq_zero {R : Type} [CommRing R] (h : ∀ x : R, p * x = 0 → x = 0) (x : PadicCompletionRing₂ p R)
    (hx : p * x = 0) : x = 0 := by
  refine AdicCompletion.ext_evalₐ fun n => (padicCompletion_eval_eq_zero_iff n x).2 ?_ |>.trans (map_zero _).symm
  obtain ⟨y, z, e⟩ := padicCompletion_dense (n + 1) x
  obtain ⟨u, hu⟩ := (padicCompletion_p_pow_dvd_algebraMap (p := p) (n + 1) (p * y)).1 ⟨-(p * z), by
    rw [map_mul, map_natCast]; linear_combination hx - p * e⟩
  have : y = p ^ n * u := sub_eq_zero.1 (h _ (by linear_combination hu))
  exact ⟨algebraMap R _ u + p * z, by
    rw [this, map_mul, map_pow, map_natCast] at e; linear_combination e⟩

variable (p) in
structure Th (W : Type) [CommRing W] where
  B : Type
  [cr : CommRing B]
  J : Ideal B
  ω : W →+* B
  tf : ∀ x : B, p * x = 0 → x = 0
  cpl : IsAdicComplete (span {(p : B)}) B
  pJ : (p : B) ∈ J
  pd : ∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y
attribute [instance] Th.cr
variable {W : Type} [CommRing W]
@[ext] structure Th.Hom (B C : Th p W) where
  f : B.B →+* C.B
  hω : f.comp B.ω = C.ω
  hJ : B.J ≤ C.J.comap f
instance : Category (Th p W) where
  Hom := Th.Hom
  id B := ⟨RingHom.id _, rfl, le_rfl⟩
  comp a b := ⟨b.f.comp a.f, by rw [RingHom.comp_assoc, a.hω, b.hω], fun _ h => b.hJ (a.hJ h)⟩
def Th.Hom.q {B C : Th p W} (a : B ⟶ C) : B.B ⧸ B.J →+* C.B ⧸ C.J := Ideal.quotientMap _ a.f a.hJ
def Th.ω₁ (B : Th p W) : W ⧸ span {(p : W)} →+* B.B ⧸ B.J :=
  Ideal.quotientMap _ B.ω (by simpa [span_le] using B.pJ)
theorem Th.Hom.q_ω {B C : Th p W} (a : B ⟶ C) : a.q.comp B.ω₁ = C.ω₁ :=
  Ideal.Quotient.ringHom_ext (RingHom.ext fun x => congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun a.hω x))
theorem Th.q_id (B : Th p W) : Th.Hom.q (𝟙 B) = RingHom.id _ := Ideal.Quotient.ringHom_ext rfl
theorem Th.q_comp {B C D : Th p W} (a : B ⟶ C) (b : C ⟶ D) : (a ≫ b).q = b.q.comp a.q :=
  Ideal.Quotient.ringHom_ext rfl
def dp {B : Type} [CommRing B] (x : B) (n : ℕ) : B := Classical.epsilon fun y => n.factorial * y = x ^ n
def Th.Q (B : Th p W) (n : ℕ) : Type := B.B ⧸ span {(p : B.B) ^ n}
instance (B : Th p W) (n : ℕ) : CommRing (B.Q n) := inferInstanceAs (CommRing (B.B ⧸ span {(p : B.B) ^ n}))
def Th.pr (B : Th p W) (n : ℕ) : B.B →+* B.Q n := Ideal.Quotient.mk _
theorem Th.pdThickening_proj_surjective (B : Th p W) (n : ℕ) : Surjective (B.pr n) := Ideal.Quotient.mk_surjective
def Th.Hom.Q {B C : Th p W} (a : B ⟶ C) (n : ℕ) : B.Q n →+* C.Q n :=
  Ideal.quotientMap _ a.f (by simp [span_le])
variable (p W) in
def ThickeningModPowFunctor (n : ℕ) : Th p W ⥤ CommRingCat.{0} where
  obj B := CommRingCat.of (B.Q n)
  map a := CommRingCat.ofHom (a.Q n)
  map_id _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
  map_comp _ _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
section
variable {C : Type 1} [Category.{0} C] {Λ : Type} [CommRing Λ]
def Via {A : Type} [CommRing A] (_ : Λ →+* A) : Type := A
instance {A : Type} [CommRing A] (s : Λ →+* A) : CommRing (Via s) := ‹CommRing A›
instance {A : Type} [CommRing A] (s : Λ →+* A) : Algebra Λ (Via s) := RingHom.toAlgebra (S := Via s) s
def ringFunctorToModule (A : C ⥤ CommRingCat.{0}) (s : ∀ c, Λ →+* A.obj c)
    (h : ∀ {c c'} (u : c ⟶ c') a, A.map u (s c a) = s c' a) : C ⥤ ModuleCat.{0} Λ where
  obj c := ModuleCat.of Λ (Via (s c))
  map {c c'} u := ModuleCat.ofHom (⟨(A.map u).hom, h u⟩ : Via (s c) →ₐ[Λ] Via (s c')).toLinearMap
  map_id c := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun f => CommRingCat.Hom.hom f x) (A.map_id c))
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun f => CommRingCat.Hom.hom f x) (A.map_comp u v))
def modM {A A' : C ⥤ CommRingCat.{0}} {s : ∀ c, Λ →+* A.obj c} {s' : ∀ c, Λ →+* A'.obj c} {h h'}
    (τ : A ⟶ A') (e : ∀ c a, τ.app c (s c a) = s' c a) : ringFunctorToModule A s h ⟶ ringFunctorToModule A' s' h' where
  app c := ModuleCat.ofHom (⟨(τ.app c).hom, e c⟩ : Via (s c) →ₐ[Λ] Via (s' c)).toLinearMap
  naturality _ _ u := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun f => CommRingCat.Hom.hom f x) (τ.naturality u))
variable {C' : Type 1} [Category.{0} C'] {Λ' : Type} [CommRing Λ'] {σ : Λ →+* Λ'}
def cmp (G : C' ⥤ C) {P : Fab C} {P' : Fab C'} (e : P' ⟶ G ⋙ P) {F : C ⥤ ModuleCat.{0} Λ}
    {F' : C' ⥤ ModuleCat.{0} Λ'} (a : (ab Λ).obj (G ⋙ F) ⟶ (ab Λ').obj F') (h : Semi σ a) (q : ℕ) :
    FunctorExtGroup P F q →ₛₗ[σ] FunctorExtGroup P' F' q :=
  (FunctorExtGroup.semilinearMap₂ a h).comp ((FunctorExtGroup.pb e).comp (FunctorExtGroup.res G))
def elt (G : C' ⥤ C) {h : C ⥤ Type} {h' : C' ⥤ Type} (u : h' ⟶ G ⋙ h) : h'.Elements ⥤ h.Elements where
  obj c := h.elementsMk (G.obj c.1) (u.app c.1 c.2)
  map {c c'} a := ⟨G.map a.1, (NatTrans.naturality_apply u a.1 c.2).symm.trans (congrArg _ a.2)⟩
  map_id c := Functor.Elements.Hom.ext (G.map_id _)
  map_comp a b := Functor.Elements.Hom.ext (G.map_comp _ _)
end
variable (p W) in
def ThickeningModPowModule (n : ℕ) : Th p W ⥤ ModuleCat.{0} W := ringFunctorToModule (ThickeningModPowFunctor p W n) (fun B => (B.pr n).comp B.ω)
  fun {_ C} a x => congrArg (C.pr n) (RingHom.congr_fun a.hω x)
def ThickeningModPowFunctor.r {n m : ℕ} (h : m ≤ n) : ThickeningModPowFunctor p W n ⟶ ThickeningModPowFunctor p W m where
  app B := CommRingCat.ofHom (Ideal.Quotient.factor
    (span_singleton_le_span_singleton.2 (pow_dvd_pow (p : B.B) h)) : B.Q n →+* B.Q m)
  naturality _ _ _ := CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
def ThickeningModPowModule.r {n m : ℕ} (h : m ≤ n) : ThickeningModPowModule p W n ⟶ ThickeningModPowModule p W m := modM (ThickeningModPowFunctor.r h) fun _ _ => rfl
section
variable {R₀ : Type} [CommRing R₀] (ν : R₀ →+* W ⧸ span {(p : W)})
def ptT (R : Type) [CommRing R] [Algebra R₀ R] : Th p W ⥤ Type where
  obj B := {y : R →+* B.B ⧸ B.J // y.comp (algebraMap R₀ R) = B.ω₁.comp ν}
  map a := TypeCat.ofHom fun y => ⟨a.q.comp y.1, by
    rw [RingHom.comp_assoc, y.2, ← RingHom.comp_assoc, a.q_ω]⟩
  map_id B := by ext y; exact RingHom.congr_fun (congrArg (RingHom.comp · y.1) B.q_id) _
  map_comp a b := by ext y; exact RingHom.congr_fun (congrArg (RingHom.comp · y.1) (Th.q_comp a b)) _
abbrev ThR (R : Type) [CommRing R] [Algebra R₀ R] : Type 1 := (ptT ν R).Elements
end

theorem amax_p_torsionFree (B : Pf p) (x : B.M) (h : p * x = 0) : x = 0 := PC_eq_zero_of_p_mul_eq_zero (fun y e => Subtype.ext (by
  have u : IsUnit (p : B.WittAwayP) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := B.WittAwayP) (p : WittVector p B.T)
  exact u.mul_right_eq_zero.1 (by simpa using congrArg Subtype.val e))) x h
theorem alg_mem (B : Pf p) (x : WittVector p B.T) (h : x.coeff 0 ∈ B.tI) :
    (p : B.M) ∣ algebraMap _ B.M x := by
  obtain ⟨u, hu⟩ : IsUnit (p : B.WittAwayP) := by
    simpa using IsLocalization.Away.algebraMap_isUnit (S := B.WittAwayP) (p : WittVector p B.T)
  have e : (p : B.WittAwayP) * (↑u⁻¹ * algebraMap _ _ x) = algebraMap _ _ x := by
    rw [← mul_assoc, ← hu, u.mul_inv, one_mul]
  let y : B.M0 := ⟨_, Algebra.subset_adjoin ⟨x, h, e⟩⟩
  have : algebraMap _ B.M0 x = p * y := Subtype.ext e.symm
  exact ⟨algebraMap B.M0 (PadicCompletionRing₂ p B.M0) y, by
    have := congrArg (algebraMap B.M0 (PadicCompletionRing₂ p B.M0)) this
    rw [map_mul, map_natCast] at this; exact this⟩
theorem mM_algebraMap_eq_algebraMap_map {B C : Pf p} (f : B.T →+* C.T) (h) (x : WittVector p B.T) :
    Pf.mM f h (algebraMap _ B.M x) = algebraMap _ C.M (WittVector.map f x) :=
  (compMap_of _ _ _ _ (algebraMap _ B.M0 x)).trans (congrArg (algebraMap C.M0 (PadicCompletionRing₂ p C.M0))
    (Subtype.ext (show Pf.mP f (algebraMap _ B.WittAwayP x) = algebraMap _ C.WittAwayP (WittVector.map f x) from
      IsLocalization.map_eq _ _)))
def wittToAmaxModP (B : Pf p) (m : ℕ) : WittVector p B.T →+* B.M ⧸ span {(p : B.M)} :=
  (Ideal.Quotient.mk _).comp ((algebraMap _ B.M).comp (WittVector.map (B.frob.toRingHom ^ m)))
theorem frob_pow (B : Pf p) (m : ℕ) (x : B.T) : (B.frob.toRingHom ^ m) x = x ^ p ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, pow_succ, pow_mul]; rfl
theorem wittToAmaxModP_eq_zero (B : Pf p) (m : ℕ) (x : WittVector p B.T) (h : x.coeff 0 ^ p ^ m ∈ B.tI) :
    wittToAmaxModP B m x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 (alg_mem B _ (by
  rw [WittVector.map_coeff, frob_pow]; exact h)))
theorem wittToAmaxModP_map {B C : Pf p} (f : B ⟶ C) (m : ℕ) (x : WittVector p B.T) :
    wittToAmaxModP C m (WittVector.map f.f x) =
      Ideal.quotientMap _ (Pf.AmaxAlgHom f).toRingHom (by simp [span_le]) (wittToAmaxModP B m x) :=
  congrArg (Ideal.Quotient.mk _) (Eq.trans (congrArg (algebraMap (WittVector p C.T) C.M) (show WittVector.map (C.frob.toRingHom ^ m)
    (WittVector.map f.f x) = _ from WittVector.ext fun n => by
    simp only [WittVector.map_coeff, frob_pow, map_pow]))
    (mM_algebraMap_eq_algebraMap_map f.f f.tI (WittVector.map (B.frob.toRingHom ^ m) x)).symm)
def lam (c : PerfectTestObject p) (m : ℕ) : c.A →+* c.M ⧸ span {(p : c.M)} :=
  c.θ.liftOfSurjective c.surj ⟨wittToAmaxModP c.toPf m, by
    rw [c.ker, span_le, Set.singleton_subset_iff]
    refine wittToAmaxModP_eq_zero _ _ _ (pow_mem_of_mem _ ?_ _ (pow_pos (Fact.out : p.Prime).pos _))
    change c.toPf.c0 (WittVector.map c.s (xi p)) ∈ c.tI
    rw [xi, map_sub, map_natCast, map_sub, map_natCast, c.p_zero, zero_sub, c.htI]
    exact neg_mem (mem_span_singleton_self _)⟩
theorem lam_θ (c : PerfectTestObject p) (m : ℕ) (x) : lam c m (c.θ x) = wittToAmaxModP c.toPf m x :=
  c.θ.liftOfRightInverse_comp_apply _ _ _ x
def thM (ω₀ : W →+* AmaxRing p) : Pf p ⥤ Th p W where
  obj B :=
    { B := B.M, J := span {(p : B.M)}, ω := (algebraMap (AmaxRing p) B.M).comp ω₀, tf := amax_p_torsionFree B
      cpl := isAdicComplete_PC _, pJ := mem_span_singleton_self _
      pd := fun x hx => by
        obtain ⟨y, rfl⟩ := mem_span_singleton.1 hx
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fact.out : p.Prime).two_le
        refine ⟨p * (p ^ k * y ^ p), mem_span_singleton.2 (dvd_mul_right _ _), ?_⟩
        rw [mul_pow, show (p : B.M) ^ p = p ^ (2 + k) from congrArg _ hk]; ring }
  map f := ⟨(Pf.AmaxAlgHom f).toRingHom, RingHom.ext fun x => (Pf.AmaxAlgHom f).commutes _, by simp [span_le]⟩
  map_id B := Th.Hom.ext (RingHom.ext (Pf.mM_id_apply (Pf.Hom.tI (𝟙 B))))
  map_comp f g := Th.Hom.ext (RingHom.ext fun y => (Pf.amaxMap_comp f.f g.f f.tI g.tI (f ≫ g).tI y).symm)
def aM (ω₀ : W →+* AmaxRing p) (n : ℕ) : (ab W).obj (thM ω₀ ⋙ ThickeningModPowModule p W n) ⟶ (ab (AmaxRing p)).obj (AmaxModPowFunctor p n) where
  app B := AddCommGrpCat.ofHom (AddMonoidHom.id (ULift.{1} (B.AmaxModPow n)))
  naturality _ _ _ := rfl
theorem aM_semi (ω₀ : W →+* AmaxRing p) (n : ℕ) : Semi ω₀ (aM ω₀ n) := fun _ => rfl
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open Ideal PadicHodge Polynomial

namespace PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
noncomputable section
variable {p : ℕ} [Fact p.Prime] (B : Pf p)
def wq : WittVector p B.T →+* B.AmaxModPow 1 := (B.mq 1).toRingHom.comp (algebraMap _ B.M)
theorem wq_eq_of_coeff_zero_eq {w w' : WittVector p B.T} (h : w.coeff 0 = w'.coeff 0) : wq B w = wq B w' := by
  refine (G.amaxModPow_mk_eq_iff B 1 _ _).2 ?_
  rw [pow_one, ← map_sub]
  refine alg_mem B _ ?_
  rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, h, sub_self]
  exact zero_mem _
theorem wq_eq_zero_of_coeff_zero_mem_tI {w : WittVector p B.T} (h : w.coeff 0 ∈ B.tI) : wq B w = 0 :=
  (G.amaxModPow_mk_eq_zero_iff B 1 _).2 (by rw [pow_one]; exact alg_mem B _ h)
def be : B.T →+* B.AmaxModPow 1 := (WittVector.constantCoeff (p := p) (R := B.T)).liftOfRightInverse
  (WittVector.teichmuller p) (fun x => WittVector.teichmuller_coeff_zero p x)
  ⟨wq B, fun w h => wq_eq_zero_of_coeff_zero_mem_tI B (by
    rw [← WittVector.constantCoeff_apply, RingHom.mem_ker.1 h]; exact zero_mem _)⟩
theorem be_coeff_zero_eq_wq (w : WittVector p B.T) : be B (w.coeff 0) = wq B w :=
  (WittVector.constantCoeff (p := p) (R := B.T)).liftOfRightInverse_comp_apply _ _ _ w
theorem be_eq_wq_teichmuller (x : B.T) : be B x = wq B (WittVector.teichmuller p x) := by
  rw [← be_coeff_zero_eq_wq, WittVector.teichmuller_coeff_zero]
theorem be_eq_zero_of_mem_tI {x : B.T} (h : x ∈ B.tI) : be B x = 0 := by
  rw [be_eq_wq_teichmuller]; exact wq_eq_zero_of_coeff_zero_mem_tI B (by rwa [WittVector.teichmuller_coeff_zero])
theorem ev1_C (w : WittVector p B.T) : B.ev1 (C w) = wq B w := by
  rw [G.evalModP_eq, G.ev_C]; rfl
abbrev uB : B.M := G.ι B B.u0
theorem ι_alg (w : WittVector p B.T) : G.ι B (algebraMap _ B.M0 w) = algebraMap _ B.M w := rfl
theorem p_mul_teichmullerDivP : (p : B.M) * uB B = algebraMap _ B.M (WittVector.teichmuller p (B.s (pb p))) := by
  have : (p : B.M0) * B.u0 = algebraMap _ B.M0 (WittVector.teichmuller p (B.s (pb p))) := Subtype.ext (by
    change (p : B.WittAwayP) * B.u = algebraMap _ B.WittAwayP _
    rw [Pf.u, mul_comm, ← map_natCast (algebraMap (WittVector p B.T) B.WittAwayP) p]
    exact IsLocalization.mk'_spec (M := Submonoid.powers (p : WittVector p B.T)) B.WittAwayP _ _)
  have := congrArg (G.ι B) this
  rwa [map_mul, map_natCast, ι_alg] at this
theorem alg_u (C : Pf p) : algebraMap (AmaxRing p) C.M (uB (Pf.O p)) = uB C := by
  have e := congrArg (algebraMap (AmaxRing p) C.M) (p_mul_teichmullerDivP (Pf.O p))
  rw [map_mul, map_natCast] at e
  have e' : algebraMap (AmaxRing p) C.M (algebraMap _ _ (WittVector.teichmuller p ((Pf.O p).s (pb p)))) =
      (p : C.M) * uB C := by
    refine (mM_algebraMap_eq_algebraMap_map C.perfectStructureMap.f C.perfectStructureMap.tI _).trans ?_
    rw [p_mul_teichmullerDivP, WittVector.map_teichmuller]; rfl
  rw [e'] at e
  exact sub_eq_zero.1 (amax_p_torsionFree C _ (by rw [mul_sub, e, sub_self]))
theorem ex_map {S : Type} [CommRing S] (hS : (p : S) = 0) (hB : FunctorDescentStability.AmaxPresentation p B) (f : B.T →+* S) (x : S)
    (ht : f (B.s (pb p)) = 0) : ∃ ρ : B.M →+* S, (∀ y, (p : B.M) ∣ y → ρ y = 0) ∧
      (∀ w : WittVector p B.T, ρ (algebraMap _ _ w) = f (w.coeff 0)) ∧ ρ (uB B) = x := by
  let ρ₀ : Polynomial (WittVector p B.T) →+* S := eval₂RingHom (f.comp WittVector.constantCoeff) x
  have hC : ∀ w, ρ₀ (C w) = f (w.coeff 0) := fun w => by
    simp [ρ₀, WittVector.constantCoeff_apply]
  have hk : RingHom.ker B.ev1 ≤ RingHom.ker ρ₀ := by
    rw [hB.ker1, span_le]
    rintro P (rfl | rfl)
    · rw [SetLike.mem_coe, RingHom.mem_ker, hC, ← WittVector.constantCoeff_apply, map_natCast, map_natCast, hS]
    · rw [SetLike.mem_coe, RingHom.mem_ker, hC, WittVector.teichmuller_coeff_zero, ht]
  let ρ₁ : B.AmaxModPow 1 →+* S := B.ev1.liftOfRightInverse (Function.surjInv hB.surj1)
    (Function.rightInverse_surjInv hB.surj1) ⟨ρ₀, hk⟩
  have h1 : ∀ P, ρ₁ (B.ev1 P) = ρ₀ P := B.ev1.liftOfRightInverse_comp_apply _ _ _
  refine ⟨ρ₁.comp (B.mq 1).toRingHom, fun y hy => ?_, fun w => ?_, ?_⟩
  · change ρ₁ (B.mq 1 y) = 0
    rw [(G.amaxModPow_mk_eq_zero_iff B 1 y).2 (by rwa [pow_one]), map_zero]
  · change ρ₁ (wq B w) = _
    rw [← ev1_C, h1, hC]
  · change ρ₁ (B.mq 1 (uB B)) = _
    have : B.mq 1 (uB B) = B.ev1 X := by rw [G.evalModP_eq, Pf.ev, aeval_X]
    rw [this, h1]; simp [ρ₀]
theorem ext_O {S : Type} [CommRing S] (hS : (p : S) = 0) (h₁ h₂ : AmaxRing p →+* S)
    (hw : ∀ w : Ainf p, h₁ (algebraMap _ _ w) = h₂ (algebraMap _ _ w))
    (hu : h₁ (uB (Pf.O p)) = h₂ (uB (Pf.O p))) : h₁ = h₂ := by
  have key : (h₁.comp (G.ι (Pf.O p))).comp (Pf.O p).ev.toRingHom =
      (h₂.comp (G.ι (Pf.O p))).comp (Pf.O p).ev.toRingHom := Polynomial.ringHom_ext
    (fun w => by
      change h₁ (G.ι _ ((Pf.O p).ev (C w))) = h₂ (G.ι _ ((Pf.O p).ev (C w)))
      rw [G.ev_C]; exact hw w)
    (by
      change h₁ (G.ι _ ((Pf.O p).ev X)) = h₂ (G.ι _ ((Pf.O p).ev X))
      rw [Pf.ev, aeval_X]; exact hu)
  refine RingHom.ext fun m => ?_
  obtain ⟨P, hP⟩ := G.evalModP_surjective (Pf.O p) ((Pf.O p).mq 1 m)
  rw [G.evalModP_eq, G.amaxModPow_mk_eq_iff, pow_one] at hP
  obtain ⟨c, hc⟩ := hP
  have hm : m = G.ι _ ((Pf.O p).ev P) - p * c := by rw [← hc]; ring
  rw [hm, map_sub, map_sub, map_mul, map_mul, map_natCast, map_natCast, hS, zero_mul, zero_mul]
  exact congrArg (· - 0) (RingHom.congr_fun key P)
end
end PerfectRingCohomology.CrystallinePoincareLemma.AmaxBasis
end
