import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.NoetherianSpectrum
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.GoodReduction
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DescentFromPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.Adm
open AbS Cl Lvc
variable {R : Type} [CommRing R] {g : ℕ}

section Rho
variable {Ω : Type} [Field Ω] {φ : R →+* Ω} {X : AbS R g} {X' : AbS Ω g} {gA : X'.A ⟶ X.A}
def sectionAtPoint (hb : IsBC φ X X' gA) (x : X.Pt (𝟙 (Sp R))) : X'.P Ω :=
  ⟨hb.pb.lift (spm φ ≫ x.1) (spm (algebraMap Ω Ω)) (by
    rw [Category.assoc, x.2, alg_self, Category.comp_id, Category.id_comp]), hb.pb.lift_snd _ _ _⟩
theorem sectionAtPoint_val_comp (hb : IsBC φ X X' gA) (x : X.Pt (𝟙 (Sp R))) : (sectionAtPoint hb x).1 ≫ gA = spm φ ≫ x.1 :=
  hb.pb.lift_fst _ _ _
theorem eq_sectionAtPoint (hb : IsBC φ X X' gA) {x : X.Pt (𝟙 (Sp R))} {z : X'.P Ω}
    (h : z.1 ≫ gA = spm φ ≫ x.1) : z = sectionAtPoint hb x :=
  Subtype.ext (hb.pb.hom_ext (h.trans (sectionAtPoint_val_comp hb x).symm) (z.2.trans (sectionAtPoint hb x).2.symm))
theorem push_sectionAtPoint (hb : IsBC φ X X' gA) (x : X.Pt (𝟙 (Sp R))) :
    push hb _ (sectionAtPoint hb x) = Pt.res X (spm (algebraMap Ω Ω) ≫ spm φ) (Category.comp_id _) x :=
  Subtype.ext (by
    show (sectionAtPoint hb x).1 ≫ gA = (spm (algebraMap Ω Ω) ≫ spm φ) ≫ x.1
    rw [sectionAtPoint_val_comp, alg_self, Category.id_comp])
def rho (hb : IsBC φ X X' gA) : X.Pt (𝟙 (Sp R)) →+ X'.P Ω :=
  AddMonoidHom.mk' (sectionAtPoint hb) fun x y => by
    refine (eq_sectionAtPoint hb ?_).symm
    have h := map_add (push hb (spm (algebraMap Ω Ω))) (sectionAtPoint hb x) (sectionAtPoint hb y)
    rw [push_sectionAtPoint, push_sectionAtPoint, ← map_add, ] at h
    have h2 := congrArg Subtype.val h
    rw [push_val] at h2
    rw [h2]
    show (spm (algebraMap Ω Ω) ≫ spm φ) ≫ (x + y).1 = _
    rw [alg_self, Category.id_comp]
theorem rho_val (hb : IsBC φ X X' gA) (x : X.Pt (𝟙 (Sp R))) : (rho hb x).1 ≫ gA = spm φ ≫ x.1 :=
  sectionAtPoint_val_comp hb x
theorem eq_rho (hb : IsBC φ X X' gA) {x : X.Pt (𝟙 (Sp R))} {z : X'.P Ω}
    (h : z.1 ≫ gA = spm φ ≫ x.1) : z = rho hb x := eq_sectionAtPoint hb h
theorem rho_app (hb : IsBC φ X X' gA) (a : Hom X X) (a' : Hom X' X')
    (h : Hom.m a' ≫ gA = gA ≫ Hom.m a) (x : X.Pt (𝟙 (Sp R))) :
    rho hb (Hom.app a _ x) = Hom.app a' _ (rho hb x) := by
  refine (eq_rho hb ?_).symm
  rw [Hom.app_val, Category.assoc, h, ← Category.assoc, rho_val, Hom.app_val, Category.assoc]
end Rho

theorem lift_hom {A H H' : Type*} [AddCommGroup A] [AddCommGroup H] [AddCommGroup H'] (ι : H →+ H')
    (hinj : ∀ (n : ℕ) (h : H), 0 < n → n • h = 0 → ι h = 0 → h = 0)
    (hsurj : ∀ (n : ℕ) (z : H'), 0 < n → n • z = 0 → ∃ h, n • h = 0 ∧ ι h = z)
    (f : A →+ H') (hf : ∀ a, ∃ n : ℕ, 0 < n ∧ n • f a = 0) :
    ∃ f' : A →+ H, (∀ a, ι (f' a) = f a) ∧ ∀ (a : A) (n : ℕ), 0 < n → n • f a = 0 → n • f' a = 0 := by
  have hch : ∀ a, ∃ h, ι h = f a ∧ ∃ n : ℕ, 0 < n ∧ n • h = 0 := fun a => by
    obtain ⟨n, hn, h0⟩ := hf a
    obtain ⟨h, h1, h2⟩ := hsurj n _ hn h0
    exact ⟨h, h2, n, hn, h1⟩
  choose F hF hT using hch
  have uniq : ∀ h h' : H, (∃ n : ℕ, 0 < n ∧ n • h = 0) → (∃ n : ℕ, 0 < n ∧ n • h' = 0) → ι h = ι h' → h = h' := by
    rintro h h' ⟨n, hn, h0⟩ ⟨n', hn', h0'⟩ e
    have : h - h' = 0 := hinj (n * n') _ (Nat.mul_pos hn hn') (by
      rw [smul_sub, mul_comm n n', mul_smul, h0, smul_zero, mul_comm, mul_smul, h0', smul_zero, sub_zero]) (by
      rw [map_sub, e, sub_self])
    exact sub_eq_zero.1 this
  refine ⟨AddMonoidHom.mk' F fun a b => uniq _ _ (hT _) ?_ (by rw [map_add, hF, hF, hF, map_add]), hF, ?_⟩
  · obtain ⟨n, hn, h0⟩ := hT a
    obtain ⟨n', hn', h0'⟩ := hT b
    exact ⟨n * n', Nat.mul_pos hn hn', by
      rw [smul_add, mul_comm n n', mul_smul, h0, smul_zero, mul_comm, mul_smul, h0', smul_zero, add_zero]⟩
  · intro a n hn h0
    obtain ⟨h, h1, h2⟩ := hsurj n _ hn h0
    have : F a = h := uniq _ _ (hT a) ⟨n, hn, h1⟩ (by rw [hF, h2])
    show n • F a = 0
    rw [this, h1]
end UnitaryShimuraModels.Adm
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.Adm
open AbS Cl Lvc
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]

structure Good {Ω : Type} [Field Ω] {v : NaiveModuliObject₂ i R} {φ : R →+* Ω} {u : NaiveModuliObject₂ i Ω} {gA : u.X.A ⟶ v.X.A}
    (hb : v.IsNaiveObjectBaseChange₂ φ u gA) : Prop where
  pt_inj : ∀ (n : ℕ) (x : v.X.Pt (𝟙 (Sp R))), 0 < n → n • x = 0 → rho hb.1 x = 0 → x = 0
  pt_surj : ∀ (n : ℕ) (z : u.X.P Ω), 0 < n → n • z = 0 → ∃ x, n • x = 0 ∧ rho hb.1 x = z
  mu_inj : ∀ (n : ℕ) (c : R), 0 < n → c ^ n = 1 → φ c = 1 → c = 1
  mu_surj : ∀ (n : ℕ) (z : Ω), 0 < n → z ^ n = 1 → ∃ c, c ^ n = 1 ∧ φ c = z

theorem torsion_ratModInt_exists_nsmul_eq_zero (q : RatModInt) : ∃ n : ℕ, 0 < n ∧ n • q = 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨r.den, r.den_pos, ?_⟩
  have : r.den • (r : RatModInt) = ((r.den • r : ℚ) : RatModInt) := rfl
  show r.den • (r : RatModInt) = 0
  rw [this, AddCircle.coe_eq_zero_iff]
  exact ⟨r.num, by simp⟩

theorem units_eq {Ω : Type} [Field Ω] {φ : R →+* Ω}
    (bi : ∀ (n : ℕ) (c : R), 0 < n → c ^ n = 1 → φ c = 1 → c = 1) (x y : Rˣ) {n n' : ℕ} (hn : 0 < n)
    (hn' : 0 < n') (hx : (x : R) ^ n = 1) (hy : (y : R) ^ n' = 1) (h : φ x = φ y) : x = y := by
  have ux : x ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hx, Units.val_one])
  have uy : y ^ n' = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hy, Units.val_one])
  have hw : ((x * y⁻¹ : Rˣ) : R) ^ (n * n') = 1 := by
    rw [← Units.val_pow_eq_pow_val, mul_pow, pow_mul x, ux, one_pow, one_mul, mul_comm n n', pow_mul, inv_pow,
      uy, inv_one, one_pow, Units.val_one]
  have h1 : φ ((x * y⁻¹ : Rˣ) : R) = 1 := by
    rw [Units.val_mul, map_mul, h, ← map_mul, ← Units.val_mul, _root_.mul_inv_cancel, Units.val_one, map_one]
  exact mul_inv_eq_one.1 (Units.ext (bi (n * n') _ (Nat.mul_pos hn hn') hw h1))

theorem zeta_lift {Ωa Ωb : Type} [Field Ωa] [Field Ωb] {φa : R →+* Ωa} {φb : R →+* Ωb}
    (ai : ∀ (n : ℕ) (c : R), 0 < n → c ^ n = 1 → φa c = 1 → c = 1)
    (as : ∀ (n : ℕ) (z : Ωa), 0 < n → z ^ n = 1 → ∃ c, c ^ n = 1 ∧ φa c = z)
    (bi : ∀ (n : ℕ) (c : R), 0 < n → c ^ n = 1 → φb c = 1 → c = 1)
    (ζ : Multiplicative RatModInt →* Ωaˣ) (hζ : Function.Injective ζ) :
    ∃ (ξ : RatModInt → Rˣ) (ζb : Multiplicative RatModInt →* Ωbˣ), Function.Injective ζb ∧
      (∀ q, φa (ξ q) = ζ (Multiplicative.ofAdd q)) ∧ (∀ q, φb (ξ q) = ζb (Multiplicative.ofAdd q)) ∧
      ∀ q, ∃ n : ℕ, 0 < n ∧ (ξ q : R) ^ n = 1 := by
  let f : RatModInt →+ Additive Ωaˣ := AddMonoidHom.mk' (fun q => Additive.ofMul (ζ (Multiplicative.ofAdd q)))
    fun a b => by rw [ofAdd_add, map_mul]; rfl
  let ι : Additive Rˣ →+ Additive Ωaˣ := MonoidHom.toAdditive (Units.map φa.toMonoidHom)
  have hf : ∀ q, ∃ n : ℕ, 0 < n ∧ n • f q = 0 := fun q => by
    obtain ⟨n, hn, h0⟩ := torsion_ratModInt_exists_nsmul_eq_zero q
    exact ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩
  have tor : ∀ (n : ℕ) (h : Additive Rˣ), n • h = 0 → ((h.toMul : Rˣ) : R) ^ n = 1 := fun n h e => by
    have : (h.toMul : Rˣ) ^ n = 1 := congrArg Additive.toMul e
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  obtain ⟨ξ, h1, h2⟩ := lift_hom ι (fun n h hn h0 h3 => by
      have e : ((h.toMul : Rˣ) : R) = 1 := ai n _ hn (tor n h h0) (by
        have := congrArg (fun w : Additive Ωaˣ => ((w.toMul : Ωaˣ) : Ωa)) h3
        exact this)
      exact congrArg Additive.ofMul (Units.ext e))
    (fun n z hn h0 => by
      have hz : ((z.toMul : Ωaˣ) : Ωa) ^ n = 1 := by
        have : (z.toMul : Ωaˣ) ^ n = 1 := congrArg Additive.toMul h0
        rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
      obtain ⟨c, hc, hc2⟩ := as n _ hn hz
      refine ⟨Additive.ofMul (Units.ofPowEqOne c n hc hn.ne'), ?_, ?_⟩
      · exact congrArg Additive.ofMul (Units.ext (by simp))
      · exact congrArg Additive.ofMul (Units.ext hc2)) f hf
  have hξ : ∀ q, φa (((ξ q).toMul : Rˣ) : R) = ζ (Multiplicative.ofAdd q) := fun q =>
    congrArg (fun w : Additive Ωaˣ => ((w.toMul : Ωaˣ) : Ωa)) (h1 q)
  have ht : ∀ q, ∃ n : ℕ, 0 < n ∧ (((ξ q).toMul : Rˣ) : R) ^ n = 1 := fun q => by
    obtain ⟨n, hn, h0⟩ := torsion_ratModInt_exists_nsmul_eq_zero q
    exact ⟨n, hn, tor n _ (by rw [← map_nsmul, h0, map_zero])⟩
  let ζb : Multiplicative RatModInt →* Ωbˣ := MonoidHom.mk' (fun q => Units.map φb.toMonoidHom (ξ q.toAdd).toMul) fun a b => by
    rw [toAdd_mul, map_add, toMul_add, map_mul]
  refine ⟨fun q => (ξ q).toMul, ζb, ?_, hξ, fun q => rfl, ht⟩
  intro a b hab
  apply hζ
  obtain ⟨n, hn, h0⟩ := ht a.toAdd
  obtain ⟨n', hn', h0'⟩ := ht b.toAdd
  have e : (ξ a.toAdd).toMul = (ξ b.toAdd).toMul := units_eq bi _ _ hn hn' h0 h0'
    (congrArg Units.val hab)
  have ea : φa (((ξ a.toAdd).toMul : Rˣ) : R) = ζ a := hξ a.toAdd
  have eb : φa (((ξ b.toAdd).toMul : Rˣ) : R) = ζ b := hξ b.toAdd
  apply Units.ext
  rw [← ea, ← eb, e]

section Transfer
variable {Ωa Ωb : Type} [Field Ωa] [Field Ωb] {v : NaiveModuliObject₂ i R} {φa : R →+* Ωa} {φb : R →+* Ωb}
  {ua : NaiveModuliObject₂ i Ωa} {ub : NaiveModuliObject₂ i Ωb} {ga : ua.X.A ⟶ v.X.A} {gb : ub.X.A ⟶ v.X.A}

theorem Good.uniq {hb : v.IsNaiveObjectBaseChange₂ φa ua ga} (h : Good hb) {x x' : v.X.Pt (𝟙 (Sp R))} {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (hx : n • x = 0) (hx' : n' • x' = 0) (e : rho hb.1 x = rho hb.1 x') : x = x' := by
  have : x - x' = 0 := h.pt_inj (n * n') _ (Nat.mul_pos hn hn') (by
    rw [smul_sub, mul_comm n n', mul_smul, hx, smul_zero, mul_comm, mul_smul, hx', smul_zero, sub_zero]) (by
    rw [map_sub, e, sub_self])
  exact sub_eq_zero.1 this

theorem P_rho (hb : v.IsNaiveObjectBaseChange₂ φa ua ga) (j : Fin (2 * D.g)) (z : ua.X.P Ωa)
    (h : z.1 = spm (algebraMap Ωa Ωa) ≫ (ua.u.P j).1) : z = rho hb.1 (v.u.P j) :=
  eq_rho hb.1 (by
    rw [h]
    exact (Category.assoc _ _ _).trans ((congrArg (spm (algebraMap Ωa Ωa) ≫ ·) (hb.2.2.2.1 j)).trans
      (by rw [alg_self, Category.id_comp]; rfl)))
theorem Q_rho (hb : v.IsNaiveObjectBaseChange₂ φa ua ga) (r : Fin i.r) (z : ua.X.P Ωa)
    (h : z.1 = spm (algebraMap Ωa Ωa) ≫ (ua.Q r).1) : z = rho hb.1 (v.Q r) :=
  eq_rho hb.1 (by
    rw [h]
    exact (Category.assoc _ _ _).trans ((congrArg (spm (algebraMap Ωa Ωa) ≫ ·) (hb.2.2.2.2 r)).trans
      (by rw [alg_self, Category.id_comp])))

theorem mark_transfer [IsLocalRing R] [IsReduced R] (hu : ∀ m : ℕ, 0 < m → IsUnit (m : R))
    [IsAlgClosed Ωa] [CharZero Ωa] {ha : v.IsNaiveObjectBaseChange₂ φa ua ga} {hb : v.IsNaiveObjectBaseChange₂ φb ub gb}
    (Ga : Good ha) (Gb : Good hb) (hm : MarkAt ua) : MarkAt ub := by
  obtain ⟨μ, hP, hQ⟩ := hm
  have hV : ∀ y, ∃ n : ℕ, 0 < n ∧ n • μ.η y = 0 := fun y => by
    obtain ⟨n, hn, h⟩ := D.tors y
    exact ⟨n, hn, by rw [← map_nsmul]; exact (μ.ker _).2 h⟩
  obtain ⟨ηR, h1, h2⟩ := lift_hom (rho ha.1) Ga.pt_inj Ga.pt_surj μ.η hV
  have tR : ∀ y, ∃ n : ℕ, 0 < n ∧ n • ηR y = 0 := fun y => by
    obtain ⟨n, hn, h⟩ := hV y
    exact ⟨n, hn, h2 y n hn h⟩
  have etaP : ∀ j, ηR ((i.n : ℚ)⁻¹ • D.e j) = v.u.P j := fun j => by
    obtain ⟨n, hn, h⟩ := tR ((i.n : ℚ)⁻¹ • D.e j)
    have hnn : 0 < i.n := by have := i.hn; omega
    refine Ga.uniq hn hnn h (v.u.P_torsion j) ?_
    rw [h1]
    exact P_rho ha j _ (hP j)
  have etaQ : ∀ r, ηR (i.x r) = v.Q r := fun r => by
    obtain ⟨n, hn, h⟩ := tR (i.x r)
    refine Ga.uniq hn i.hm h (v.Q_tors r) ?_
    rw [h1]
    exact Q_rho ha r _ (hQ r)
  obtain ⟨ζ, hζ, hW⟩ := μ.weil
  obtain ⟨ξ, ζb, hζb, e1, e2, e3⟩ := zeta_lift Ga.mu_inj Ga.mu_surj Gb.mu_inj ζ hζ
  have lin : ∀ (b : D.O) y, ηR (b • y) = Hom.app (End.h (v.ι b)) _ (ηR y) := fun b y => by
    obtain ⟨n, hn, h⟩ := tR (b • y)
    obtain ⟨n', hn', h'⟩ := tR y
    refine Ga.uniq hn hn' h (by rw [← map_nsmul, h', map_zero]) ?_
    rw [h1, μ.lin, rho_app ha.1 _ (End.h (ua.ι b)) (ha.2.1 b), h1]
  refine ⟨⟨(rho hb.1).comp ηR, fun b y => ?_, fun y => ?_, fun x n hn h0 => ?_, ζb, hζb, fun m y y' hm h3 h4 => ?_⟩,
    fun j => ?_, fun r => ?_⟩
  · show rho hb.1 (ηR (b • y)) = _
    rw [lin, rho_app hb.1 _ (End.h (ub.ι b)) (hb.2.1 b)]
    rfl
  · rw [← μ.ker]
    show rho hb.1 (ηR y) = 0 ↔ _
    rw [← h1]
    obtain ⟨n, hn, h⟩ := tR y
    constructor
    · intro e; rw [Gb.pt_inj n _ hn h e, map_zero]
    · intro e; rw [Ga.pt_inj n _ hn h e, map_zero]
  · obtain ⟨x', e4, e5⟩ := Gb.pt_surj n x hn h0
    obtain ⟨y, hy⟩ := μ.surj (rho ha.1 x') n hn (by rw [← map_nsmul, e4, map_zero])
    refine ⟨y, ?_⟩
    show rho hb.1 (ηR y) = x
    obtain ⟨n', hn', h'⟩ := tR y
    rw [Ga.uniq hn' hn h' e4 (by rw [h1, hy]), e5]
  · have hker : ∀ z ∈ D.Λ, ηR z = 0 := fun z hz => by
      obtain ⟨n, hn, h⟩ := tR z
      exact Ga.pt_inj n _ hn h (by rw [h1]; exact (μ.ker z).2 hz)
    have t3 : m • ηR y = 0 := by rw [← map_nsmul]; exact hker _ h3
    have t4 : m • ηR y' = 0 := by rw [← map_nsmul]; exact hker _ h4
    obtain ⟨c, hcu, hcn, hc⟩ := weil_unit' v.X v.u.pol_isInvertible (hu m hm) t3 t4
    have hcm : c ^ m = 1 := sub_eq_zero.1 hcn.eq_zero
    have Wa := hc Ωa φa ua.X ga ha.1 ua.u.pol ha.2.2.1 _ _ (rho_val ha.1 (ηR y)) (rho_val ha.1 (ηR y'))
    have Wb := hc Ωb φb ub.X gb hb.1 ub.u.pol hb.2.2.1 _ _ (rho_val hb.1 (ηR y)) (rho_val hb.1 (ηR y'))
    have Wa' : W ua.X ua.u.pol m (rho ha.1 (ηR y)) (rho ha.1 (ηR y'))
        ((ζ (Multiplicative.ofAdd (D.ψ ((i.t * m) • y) y')) : Ωaˣ) : Ωa) := by
      rw [h1, h1]; exact hW m y y' hm h3 h4
    have e4 := (W.existsUnique_weilPairing_value ua.u.pol_isInvertible hm (by rw [← map_nsmul, t3, map_zero])
      (by rw [← map_nsmul, t4, map_zero])).unique Wa Wa'
    obtain ⟨n, hn, h⟩ := e3 (D.ψ ((i.t * m) • y) y')
    have e5 : hcu.unit = ξ (D.ψ ((i.t * m) • y) y') :=
      units_eq Ga.mu_inj _ _ hm hn hcm h (by rw [IsUnit.unit_spec, e4, e1])
    have e6 : c = ξ (D.ψ ((i.t * m) • y) y') := by rw [← e5, IsUnit.unit_spec]
    rw [← e2, ← e6]
    exact Wb
  · show (rho hb.1 (ηR _)).1 = _
    rw [etaP]
    exact (congrArg Subtype.val (P_rho hb j (Pt.res ub.X (spm (algebraMap Ωb Ωb)) (Category.comp_id _)
      (show ub.X.Pt (𝟙 _) from ub.u.P j)) rfl)).symm
  · show (rho hb.1 (ηR _)).1 = _
    rw [etaQ]
    exact (congrArg Subtype.val (Q_rho hb r (Pt.res ub.X (spm (algebraMap Ωb Ωb)) (Category.comp_id _)
      (ub.Q r)) rfl)).symm
end Transfer
end UnitaryShimuraModels.Adm
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.Adm
open AbS Cl Lvc
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {R : Type} [CommRing R]

theorem mu_inj_of [IsDomain R] {Ω : Type} [Field Ω] {φ : R →+* Ω} (hu : ∀ m : ℕ, 0 < m → IsUnit (m : R))
    (n : ℕ) (c : R) (hn : 0 < n) (h1 : c ^ n = 1) (h2 : φ c = 1) : c = 1 := by
  have h3 : (c - 1) * ∑ j ∈ Finset.range n, c ^ j = 0 := by
    rw [mul_comm, geom_sum_mul, h1, sub_self]
  rcases mul_eq_zero.1 h3 with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h4 := congrArg φ h
    rw [map_sum, map_zero] at h4
    simp only [map_pow, h2, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h4
    exact ((hu n hn).map φ).ne_zero (by simpa using h4)

theorem mu_surj_of [IsDomain R] {K Ω : Type} [Field K] [IsAlgClosed K] [Field Ω] (s₀ : R →+* K) {φ : R →+* Ω}
    (hu : ∀ m : ℕ, 0 < m → IsUnit (m : R))
    (hμ : ∀ (n : ℕ) (z : K), 0 < n → z ^ n = 1 → ∃ c, c ^ n = 1 ∧ s₀ c = z)
    (n : ℕ) (z : Ω) (hn : 0 < n) (hz : z ^ n = 1) : ∃ c, c ^ n = 1 ∧ φ c = z := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : K) := ⟨by simpa using ((hu n hn).map s₀).ne_zero⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
  obtain ⟨c, hc, hc2⟩ := hμ n ξ hn hξ.pow_eq_one
  have hp : IsPrimitiveRoot (φ c) n := by
    refine ⟨by rw [← map_pow, hc, map_one], fun l hl => ?_⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · exact dvd_zero n
    have h1 : c ^ l = 1 := mu_inj_of (φ := φ) hu n _ hn (by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow]) (by rw [map_pow, hl])
    exact hξ.dvd_of_pow_eq_one l (by rw [← hc2, ← map_pow, h1, map_one])
  obtain ⟨j, -, hj⟩ := hp.eq_pow_of_pow_eq_one hz
  exact ⟨c ^ j, by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow], by rw [map_pow, hj]⟩

theorem good_of [IsDomain R] [IsLocalRing R] (hu : ∀ m : ℕ, 0 < m → IsUnit (m : R)) {K : Type} [Field K] [IsAlgClosed K]
    (s₀ : R →+* K) (v : NaiveModuliObject₂ i R)
    (hP : ∀ z : v.X.Pt (spm s₀), ∃ x : v.X.Pt (𝟙 (Sp R)), Pt.res v.X (spm s₀) (Category.comp_id _) x = z)
    (hI : Function.Injective (Pt.res v.X (spm s₀) (Category.comp_id _) : v.X.Pt (𝟙 (Sp R)) →+ v.X.Pt (spm s₀)))
    (hμ : ∀ (n : ℕ) (z : K), 0 < n → z ^ n = 1 → ∃ c, c ^ n = 1 ∧ s₀ c = z)
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] {φ : R →+* Ω} {u : NaiveModuliObject₂ i Ω} {gA : u.X.A ⟶ v.X.A} (hb : v.IsNaiveObjectBaseChange₂ φ u gA) :
    Good hb := by
  have := v.X.bundle.proper
  refine ⟨fun n x hn hx h0 => ?_, fun n z hn hz => ?_, fun n c hn h1 h2 => mu_inj_of hu n c hn h1 h2,
    fun n z hn hz => mu_surj_of s₀ hu hμ n z hn hz⟩
  · refine v.X.L.eq_of_isTorsionPoint_of_comp_eq v.X.comm n (hu n hn) (𝟙 _) _ _ hx (show n • (0 : v.X.Pt (𝟙 (Sp R))) = 0 from smul_zero n) (spm φ) ?_
    rw [← rho_val hb.1, h0, ← map_zero (rho hb.1), rho_val hb.1]
  · have hnu := hu n hn
    obtain ⟨P₀, h1, h2, -⟩ := v.X.bundle.exists_finComb_basis_nsmul_eq_one_of_isAlgClosed v.X.L v.X.comm D.g v.X.dim n hn hnu K s₀
    choose P hPP using fun j => hP (P₀ j)
    have hPt : ∀ j, n • P j = 0 := fun j => hI (by
      rw [map_nsmul, hPP, map_zero]; exact h1 j)
    let r₀ : v.X.Pt (𝟙 (Sp R)) →+ v.X.Pt (spm s₀) := Pt.res v.X (spm s₀) (Category.comp_id _)
    have H : ∀ c c' : Fin (2 * D.g) → Fin n, ∑ j, (c j : ℕ) • P j = ∑ j, (c' j : ℕ) • P j → c = c' := fun c c' e => by
      let P₁ : Fin (2 * D.g) → v.X.Pt (spm s₀) := P₀
      have e1 : ∀ c : Fin (2 * D.g) → Fin n, (v.X.L.finComb (spm s₀) P₁ (fun j => (c j : ℕ)) : v.X.Pt (spm s₀)) =
          r₀ (∑ j, (c j : ℕ) • P j) := fun c => by
        refine (GoodReductionCriterion₂.finComb_eq v.X _ P₁ _).trans ?_
        have hh : ∀ j, r₀ (P j) = P₁ j := hPP
        simp only [map_sum, map_nsmul, hh]
      exact h2 c c' ((e1 c).trans ((congrArg r₀ e).trans (e1 c').symm))
    obtain ⟨-, hsp⟩ := GoodReductionCriterion₂.level v.X n hnu P hPt H Ω φ
    have pf : 𝟙 _ ≫ spm (algebraMap Ω Ω) ≫ spm φ = spm φ := by rw [alg_self, Category.id_comp, Category.id_comp]
    let Q : v.X.Pt (spm φ) := Pt.res v.X (𝟙 _) pf (push hb.1 (spm (algebraMap Ω Ω)) z)
    have nQ : n • Q = 0 := by
      show n • Pt.res v.X (𝟙 _) pf (push hb.1 (spm (algebraMap Ω Ω)) z) = 0
      rw [← map_nsmul, ← map_nsmul, hz, map_zero, map_zero]
    obtain ⟨c, hc⟩ := hsp Q nQ
    let r : v.X.Pt (𝟙 (Sp R)) →+ v.X.Pt (spm φ) := Pt.res v.X (spm φ) (Category.comp_id _)
    have e2 : r (∑ j, (c j : ℕ) • P j) = Q := by
      refine Eq.trans ?_ hc
      refine Eq.symm ((GoodReductionCriterion₂.finComb_eq v.X _ (fun j => r (P j)) _).trans ?_)
      simp only [map_sum, map_nsmul]
    refine ⟨∑ j, (c j : ℕ) • P j, ?_, (eq_rho hb.1 ?_).symm⟩
    · rw [Finset.smul_sum]
      simp only [smul_comm n, hPt, smul_zero, Finset.sum_const_zero]
    · have e3 := congrArg Subtype.val e2
      have e4 : Q.1 = 𝟙 _ ≫ z.1 ≫ gA := rfl
      rw [e4, Category.id_comp] at e3
      exact e3.symm
end UnitaryShimuraModels.Adm
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
open scoped TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Adm
open AbS Lvc
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}

section Cancel
variable {T R Ω : Type} [CommRing T] [CommRing R] [CommRing Ω] {ψ : T →+* R} {φ : R →+* Ω}
  {u : NaiveModuliObject₂ i T} {v : NaiveModuliObject₂ i R} {w : NaiveModuliObject₂ i Ω} {gv : v.X.A ⟶ u.X.A} {g : w.X.A ⟶ u.X.A}

theorem pt_lift {h : w.X.A ⟶ v.X.A} (h1 : u.IsNaiveObjectBaseChange₂ ψ v gv) (hg : h ≫ gv = g)
    (hf : h ≫ v.X.f = w.X.f ≫ spm φ) (x' : w.X.Pt (𝟙 _)) (x : v.X.Pt (𝟙 _)) (y : u.X.Pt (𝟙 _))
    (e1 : x'.1 ≫ g = spm (φ.comp ψ) ≫ y.1) (e2 : x.1 ≫ gv = spm ψ ≫ y.1) :
    x'.1 ≫ h = spm φ ≫ x.1 := by
  apply h1.1.pb.hom_ext
  · rw [Category.assoc, Category.assoc, hg, e1, e2, Cl.specMap_comp_eq₁₃, Category.assoc]
  · rw [Category.assoc, Category.assoc, hf, ← Category.assoc, x'.2, x.2]
    simp

theorem exists_baseChange_of_baseChange_comp (h1 : u.IsNaiveObjectBaseChange₂ ψ v gv) (h2 : u.IsNaiveObjectBaseChange₂ (φ.comp ψ) w g) : ∃ h : w.X.A ⟶ v.X.A, v.IsNaiveObjectBaseChange₂ φ w h := by
  have sp : spm (φ.comp ψ) = spm φ ≫ spm ψ := Cl.specMap_comp_eq₁₃ ψ φ
  have w0 : g ≫ u.X.f = (w.X.f ≫ spm φ) ≫ spm ψ := by rw [h2.1.pb.w, sp, Category.assoc]
  let h := h1.1.pb.lift g (w.X.f ≫ spm φ) w0
  have hg : h ≫ gv = g := h1.1.pb.lift_fst _ _ _
  have hf : h ≫ v.X.f = w.X.f ≫ spm φ := h1.1.pb.lift_snd _ _ _
  obtain ⟨e1⟩ := h1.2.2.1
  obtain ⟨e2⟩ := h2.2.2.1
  refine ⟨h, IsBC.cancel h1.1 (by rw [hg]; exact h2.1) hf, fun b => ?_,
    ⟨(Scheme.Modules.pullback h).mapIso e1.symm ≪≫ (Scheme.Modules.pullbackComp h gv).app _ ≪≫
      (Scheme.Modules.pullbackCongr hg).app _ ≪≫ e2⟩,
    fun j => pt_lift h1 hg hf (w.u.P j) (v.u.P j) (u.u.P j) (h2.2.2.2.1 j) (h1.2.2.2.1 j),
    fun r => pt_lift h1 hg hf (w.Q r) (v.Q r) (u.Q r) (h2.2.2.2.2 r) (h1.2.2.2.2 r)⟩
  apply h1.1.pb.hom_ext
  · rw [Category.assoc, hg, Category.assoc, h1.2.1 b, ← Category.assoc, hg]; exact h2.2.1 b
  · rw [Category.assoc, hf, ← Category.assoc, Hom.over, Category.assoc, Hom.over, hf]
end Cancel

theorem specMap_ringHom_id₉ {R : Type} [CommRing R] : spm (RingHom.id R) = 𝟙 (Sp R) := by simp [spm]

theorem good_field {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (v : NaiveModuliObject₂ i F) {Ω : Type} [Field Ω]
    [IsAlgClosed Ω] {φ : F →+* Ω} {u : NaiveModuliObject₂ i Ω} {gA : u.X.A ⟶ v.X.A} (hb : v.IsNaiveObjectBaseChange₂ φ u gA) : Good hb :=
  good_of (fun m hm => (Nat.cast_ne_zero.2 hm.ne').isUnit) (RingHom.id F) v
    (fun z => ⟨⟨z.1, z.2.trans specMap_ringHom_id₉⟩, Subtype.ext (by
      show spm (RingHom.id F) ≫ z.1 = z.1
      exact (congrArg (· ≫ z.1) specMap_ringHom_id₉).trans (Category.id_comp _))⟩)
    (fun x y h => Subtype.ext (by
      have := congrArg Subtype.val h
      change spm (RingHom.id F) ≫ x.1 = spm (RingHom.id F) ≫ y.1 at this
      rwa [specMap_ringHom_id₉, Category.id_comp, Category.id_comp] at this))
    (fun _ z _ hz => ⟨z, hz, rfl⟩) hb

theorem ker_comap {T Ω : Type} [CommRing T] [Field Ω] (φ : T →+* Ω) :
    (PrimeSpectrum.comap φ (closedPoint Ω)).asIdeal = RingHom.ker φ := by
  show Ideal.comap φ (maximalIdeal Ω) = _
  rw [maximalIdeal_eq_bot]; rfl

theorem exists_common_field {κ A B : Type} [Field κ] [Field A] [Field B] (g₀ : κ →+* A) (g₁ : κ →+* B) :
    ∃ (E : Type) (_ : Field E) (_ : IsAlgClosed E) (a : A →+* E) (b : B →+* E), a.comp g₀ = b.comp g₁ := by
  algebraize [g₀, g₁]
  have : Nontrivial (A ⊗[κ] B) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_right κ A B (algebraMap κ A).injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (A ⊗[κ] B)
  letI := Ideal.Quotient.field M
  let q : (A ⊗[κ] B) →+* AlgebraicClosure ((A ⊗[κ] B) ⧸ M) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk M)
  refine ⟨AlgebraicClosure ((A ⊗[κ] B) ⧸ M), inferInstance, inferInstance,
    q.comp Algebra.TensorProduct.includeLeftRingHom,
    q.comp (Algebra.TensorProduct.includeRight : B →ₐ[κ] _).toRingHom, ?_⟩
  ext c
  show q (g₀ c ⊗ₜ 1) = q (1 ⊗ₜ g₁ c)
  congr 1
  have e₀ : g₀ c = c • (1 : A) := by rw [Algebra.smul_def, mul_one]; rfl
  have e₁ : g₁ c = c • (1 : B) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [e₀, e₁, TensorProduct.smul_tmul]

theorem exists_common {T Ω₀ Ω : Type} [CommRing T] [Field Ω₀] [Field Ω] (φ₀ : T →+* Ω₀) (φ : T →+* Ω)
    (h : RingHom.ker φ₀ = RingHom.ker φ) :
    ∃ (E : Type) (_ : Field E) (_ : IsAlgClosed E) (a : Ω₀ →+* E) (b : Ω →+* E), a.comp φ₀ = b.comp φ := by
  let p := RingHom.ker φ₀
  have : p.IsPrime := RingHom.ker_isPrime φ₀
  let f₀ : (T ⧸ p) →+* Ω₀ := Ideal.Quotient.lift p φ₀ fun a ha => ha
  let f : (T ⧸ p) →+* Ω := Ideal.Quotient.lift p φ fun a ha => (h ▸ ha : a ∈ RingHom.ker φ)
  have i₀ : Function.Injective f₀ := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have i₁ : Function.Injective f := RingHom.lift_injective_of_ker_le_ideal _ _ h.symm.le
  obtain ⟨E, hE, hC, a, b, hab⟩ := exists_common_field (IsFractionRing.lift i₀ : FractionRing (T ⧸ p) →+* Ω₀)
    (IsFractionRing.lift i₁ : FractionRing (T ⧸ p) →+* Ω)
  refine ⟨E, hE, hC, a, b, RingHom.ext fun t => ?_⟩
  have := congrArg (fun w => w (algebraMap (T ⧸ p) (FractionRing (T ⧸ p)) (Ideal.Quotient.mk p t))) hab
  simpa [f₀, f] using this

theorem markingWellDefined_holds₂ : MarkingWellDefined := by
  intro k _ _ D i T _ _ _ u Ω _ _ φ u' gA hu ⟨Ω₀, _, _, φ₀, u₀, g₀, h₀, hc, hm⟩
  have hker : RingHom.ker φ₀ = RingHom.ker φ := by
    rw [← ker_comap, ← ker_comap, hc]
  have c₀ : CharZero Ω₀ := charZero_of_injective_ringHom (φ₀.comp (algebraMap ℚ T)).injective
  have c₁ : CharZero Ω := charZero_of_injective_ringHom (φ.comp (algebraMap ℚ T)).injective
  obtain ⟨E, _, _, a, b, hab⟩ := exists_common φ₀ φ hker
  have c₂ : CharZero E := charZero_of_injective_ringHom a.injective
  obtain ⟨u₃, g₃, h₃⟩ := (moduliObjectBaseChange_of_homBaseChange bcEx_holds bcHom_holds k D T E (a.comp φ₀)).1 i u
  obtain ⟨_, hA⟩ := exists_baseChange_of_baseChange_comp h₀ h₃
  obtain ⟨_, hB⟩ := exists_baseChange_of_baseChange_comp hu (hab ▸ h₃)
  obtain ⟨_, hA0⟩ := exists_baseChange_of_baseChange_comp (φ := RingHom.id Ω₀) h₀ (by rwa [RingHom.id_comp])
  obtain ⟨_, hB0⟩ := exists_baseChange_of_baseChange_comp (φ := RingHom.id Ω) hu (by rwa [RingHom.id_comp])
  have u1 : ∀ {F : Type} [Field F] [CharZero F] (m : ℕ), 0 < m → IsUnit (m : F) := fun m hm =>
    (Nat.cast_ne_zero.2 hm.ne').isUnit
  have m₃ : MarkAt u₃ := mark_transfer u1 (good_field _ hA0) (good_field _ hA) hm
  exact mark_transfer u1 (good_field _ hB) (good_field _ hB0) m₃
end UnitaryShimuraModels.Adm
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open IsLocalRing
noncomputable section
namespace UnitaryShimuraModels.Adm
open AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}

theorem good_val {K : Type} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (hu : ∀ m : ℕ, 0 < m → IsUnit (m : A)) (v : NaiveModuliObject₂ i A) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {φ : A →+* Ω} {u : NaiveModuliObject₂ i Ω} {gA : u.X.A ⟶ v.X.A} (hb : v.IsNaiveObjectBaseChange₂ φ u gA) : Good hb := by
  have := v.X.bundle.proper
  refine good_of hu A.subtype v (fun z => ?_) (fun x x' e => ?_) (fun n z hn hz => ?_) hb
  · obtain ⟨y, hy, -⟩ := ReductionValuativeLifting.existsUnique_valuative_lift A v.X.f z.1 (𝟙 _) (z.2.trans (Category.comp_id _).symm)
    exact ⟨⟨y, hy.1⟩, Subtype.ext hy.2⟩
  · have e' : spm A.subtype ≫ x.1 = spm A.subtype ≫ x'.1 := congrArg Subtype.val e
    have h0 : (spm A.subtype ≫ x.1) ≫ v.X.f = spm A.subtype ≫ 𝟙 _ := by rw [Category.assoc, x.2]
    exact Subtype.ext ((ReductionValuativeLifting.existsUnique_valuative_lift A v.X.f _ (𝟙 _) h0).unique ⟨x.2, rfl⟩ ⟨x'.2, e'.symm⟩)
  · have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact zero_ne_one hz
    have hzA : z ∈ A := by
      rcases A.mem_or_inv_mem z with h | h
      · exact h
      · have e : z = (z⁻¹) ^ (n - 1) := by
          have e1 : z * z ^ (n - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hn, hz]
          rw [inv_pow]
          exact eq_inv_of_mul_eq_one_left e1
        rw [e]
        exact pow_mem h _
    exact ⟨⟨z, hzA⟩, Subtype.ext hz, rfl⟩

theorem comap_eq {T Ω : Type} [CommRing T] [Field Ω] (φ : T →+* Ω) (x : PrimeSpectrum T)
    (h : RingHom.ker φ = x.asIdeal) : PrimeSpectrum.comap φ (closedPoint Ω) = x :=
  PrimeSpectrum.ext ((ker_comap φ).trans h)

theorem exists_val {T : Type} [CommRing T] (x y : PrimeSpectrum T) (h : x ≤ y) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (A : ValuationSubring K) (ψ : T →+* A),
      RingHom.ker (A.subtype.comp ψ) = x.asIdeal ∧ ∀ t, ψ t ∈ maximalIdeal A ↔ t ∈ y.asIdeal := by
  let K := AlgebraicClosure x.asIdeal.ResidueField
  let φ : T →+* K := (algebraMap x.asIdeal.ResidueField K).comp (algebraMap T x.asIdeal.ResidueField)
  have hk : RingHom.ker φ = x.asIdeal := by
    ext t
    rw [RingHom.mem_ker]
    show algebraMap x.asIdeal.ResidueField K _ = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap x.asIdeal.ResidueField K).injective]
    exact Ideal.algebraMap_residueField_eq_zero
  have hg : ∀ t : y.asIdeal.primeCompl, IsUnit (φ t) := fun t => by
    refine IsUnit.mk0 _ fun h0 => t.2 (h ?_)
    rw [← hk]; exact h0
  let f : Localization.AtPrime y.asIdeal →+* K := IsLocalization.lift hg
  obtain ⟨A, hA, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  let F := f.codRestrict A.toSubring hA
  let ψ : T →+* A := F.comp (algebraMap T (Localization.AtPrime y.asIdeal))
  have hfl : ∀ t, f (algebraMap T _ t) = φ t := fun t => IsLocalization.lift_eq hg t
  refine ⟨K, inferInstance, inferInstance, A, ψ, ?_, fun t => ?_⟩
  · have : A.subtype.comp ψ = φ := RingHom.ext hfl
    rw [this, hk]
  · rw [mem_maximalIdeal, mem_nonunits_iff, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y.asIdeal) y.asIdeal t,
      mem_maximalIdeal, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff F _)

theorem markingSpecializationInvariant_holds₂ : MarkingSpecializationInvariant := by
  intro k _ _ D i T _ _ _ u x y hxy
  obtain ⟨K, _, _, A, ψ, h1, h2⟩ := exists_val x y ((PrimeSpectrum.le_iff_specializes x y).2 hxy)
  let κ := AlgebraicClosure (ResidueField A)
  let ρ : A →+* κ := (algebraMap (ResidueField A) κ).comp (residue A)
  have hρ : RingHom.ker (ρ.comp ψ) = y.asIdeal := by
    ext t
    rw [RingHom.mem_ker, ← h2]
    show algebraMap (ResidueField A) κ _ = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap (ResidueField A) κ).injective, residue_eq_zero_iff]
  have hq : ∀ m : ℕ, 0 < m → IsUnit (m : T) := fun m hm => by
    have := ((Nat.cast_ne_zero.2 hm.ne' : (m : ℚ) ≠ 0).isUnit).map (algebraMap ℚ T)
    simpa using this
  have hu : ∀ m : ℕ, 0 < m → IsUnit (m : A) := fun m hm => by
    have := (hq m hm).map ψ
    simpa using this
  have c₀ : CharZero K := charZero_of_injective_ringHom ((A.subtype.comp ψ).comp (algebraMap ℚ T)).injective
  have c₁ : CharZero κ := charZero_of_injective_ringHom ((ρ.comp ψ).comp (algebraMap ℚ T)).injective
  have bc := (moduliObjectBaseChange_of_homBaseChange bcEx_holds bcHom_holds)
  obtain ⟨v, gv, hv⟩ := (bc k D T A ψ).1 i u
  obtain ⟨u₁, g₁, h₁⟩ := (bc k D T K (A.subtype.comp ψ)).1 i u
  obtain ⟨u₂, g₂, h₂⟩ := (bc k D T κ (ρ.comp ψ)).1 i u
  obtain ⟨_, ha⟩ := exists_baseChange_of_baseChange_comp hv h₁
  obtain ⟨_, hb⟩ := exists_baseChange_of_baseChange_comp hv h₂
  have e₁ := comap_eq _ x h1
  have e₂ := comap_eq _ y hρ
  constructor
  · intro h
    have m₁ : MarkAt u₁ := markingWellDefined_holds₂ k D i T u K _ u₁ g₁ h₁ (by rw [e₁]; exact h)
    exact ⟨κ, inferInstance, inferInstance, _, u₂, g₂, h₂, e₂,
      mark_transfer hu (good_val A hu v ha) (good_val A hu v hb) m₁⟩
  · intro h
    have m₂ : MarkAt u₂ := markingWellDefined_holds₂ k D i T u κ _ u₂ g₂ h₂ (by rw [e₂]; exact h)
    exact ⟨K, inferInstance, inferInstance, _, u₁, g₁, h₁, e₁,
      mark_transfer hu (good_val A hu v hb) (good_val A hu v ha) m₂⟩
end UnitaryShimuraModels.Adm
namespace UnitaryShimuraModels
theorem admClopen_holds : AdmClopen := admClopen_of_marking Adm.markingWellDefined_holds₂ Adm.markingSpecializationInvariant_holds₂
end UnitaryShimuraModels
end
end
