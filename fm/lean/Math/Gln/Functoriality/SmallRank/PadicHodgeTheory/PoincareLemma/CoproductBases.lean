import Gln.Functoriality.SmallRank.PadicHodgeTheory.PoincareLemma.ChartLifts
section

open CategoryTheory Ideal PadicHodge Function
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ}
variable {W : Type} [CommRing W] {ν : R₀ →+* W ⧸ span {(p : W)}} {R : Type} [CommRing R] [Algebra R₀ R]
variable {T : Fin d → R}
theorem hom_y {c c' : ThR ν R} (u : c ⟶ c') (r : R) : u.1.q (c.2.1 r) = c'.2.1 r :=
  congrArg (fun y : (ptT ν R).obj c'.1 => y.1 r) u.2
theorem IsCoordinateLift.map {c c' : ThR ν R} (u : c ⟶ c') {t} (h : IsCoordinateLift T c t) : IsCoordinateLift T c' fun j => u.1.f (t j) :=
  fun j => (congrArg u.1.q (h j)).trans (hom_y u _)
theorem IsCoordinateLift.sub {c : ThR ν R} {t t'} (h : IsCoordinateLift T c t) (h' : IsCoordinateLift T c t') (j) : t j - t' j ∈ c.1.J :=
  Ideal.Quotient.eq.1 ((h j).trans (h' j).symm)
theorem Th.proj_eq_iff_pow_dvd_sub (B : Th p W) (n : ℕ) (x y : B.B) : B.pr n x = B.pr n y ↔ (p : B.B) ^ n ∣ x - y :=
  Ideal.Quotient.eq.trans mem_span_singleton
theorem Th.pdThickening_proj_eq_zero_iff (B : Th p W) (n : ℕ) (x : B.B) : B.pr n x = 0 ↔ (p : B.B) ^ n ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans mem_span_singleton
theorem Th.Q_p (B : Th p W) (n : ℕ) : (p : B.Q n) ^ n = 0 := by
  rw [← map_natCast (B.pr n), ← map_pow, B.pdThickening_proj_eq_zero_iff]
theorem Th.pdThickening_map_proj {B C : Th p W} (a : B ⟶ C) (n x) : a.Q n (B.pr n x) = C.pr n (a.f x) := rfl
theorem Th.Q_comp {B C E : Th p W} (a : B ⟶ C) (b : C ⟶ E) (n x) :
    (a ≫ b).Q n x = b.Q n (a.Q n x) := by obtain ⟨x, rfl⟩ := B.pdThickening_proj_surjective n x; rfl
theorem T.HasDividedPowers.zero {B : Th p W} (h : CrystallinePoincareLemma.T.HasDividedPowers p B) {x} (hx : x ∈ B.J) : dp x 0 = 1 := by
  simpa using h.spec x hx 0
theorem T.HasDividedPowers.one {B : Th p W} (h : CrystallinePoincareLemma.T.HasDividedPowers p B) {x} (hx : x ∈ B.J) : dp x 1 = x := by
  simpa using h.spec x hx 1
theorem T.HasDividedPowers.congr {B : Th p W} (h : CrystallinePoincareLemma.T.HasDividedPowers p B) {x x'}
    (hx : x ∈ B.J) {n : ℕ} (e : (p : B.B) ^ (n + 1) ∣ x' - x) (v : ℕ) :
    (p : B.B) ^ n ∣ dp x' v - dp x v := by
  obtain ⟨z, hz⟩ := e
  have : x' = x + (p ^ n * z) * p := by linear_combination hz
  rw [this, h.add x hx _ (mul_mem_left _ _ B.pJ), ← Finset.add_sum_erase _ _
    (show (v, 0) ∈ Finset.HasAntidiagonal.antidiagonal v by simp), h.zero (mul_mem_left _ _ B.pJ),
    mul_one, add_sub_cancel_left]
  refine Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right ?_ _
  have : i.2 ≠ 0 := fun e => by
    simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hi
    exact hi.1 (Prod.ext (by omega) e)
  rw [h.mul _ B.pJ]
  exact ((dvd_mul_right _ z).trans (dvd_pow_self _ this)).mul_right _
namespace Cop
variable {L : Lift ν T} (K : Cop L)
theorem isCoordinateLift_chartThickening : IsCoordinateLift T K.D fun j => K.i (L.t j) := fun j => (K.hi.y _ _ (L.π_t j)).symm
theorem isCoordinateLift_inr (c) : IsCoordinateLift T (K.k.L.obj c) fun j => K.r c (L.t j) := K.isCoordinateLift_chartThickening.map (K.k.inr.app c)
theorem isCoordinateLift_inl {c t} (h : IsCoordinateLift T c t) : IsCoordinateLift T (K.k.L.obj c) fun j => (K.l c).f (t j) :=
  h.map (K.k.inl.app c)
theorem w_mem {c t} (h : IsCoordinateLift T c t) (j) : K.r c (L.t j) - (K.l c).f (t j) ∈ (K.B c).J :=
  (K.isCoordinateLift_inr c).sub (K.isCoordinateLift_inl h) j
theorem l_f {c c' : ThR ν R} (u : c ⟶ c') (b) :
    (K.k.L.map u).1.f ((K.l c).f b) = (K.l c').f (u.1.f b) := congrArg (fun v => Th.Hom.f v b) (K.l_nat u)
theorem l_Q {c c' : ThR ν R} (u : c ⟶ c') (n b) :
    (K.k.L.map u).1.Q n ((K.l c).Q n b) = (K.l c').Q n (u.1.Q n b) := by
  obtain ⟨b, rfl⟩ := c.1.pdThickening_proj_surjective n b; exact congrArg ((K.B c').pr n) (K.l_f u b)
def inrModPow (c : ThR ν R) (n : ℕ) : K.D.1.Q n →+* (K.B c).Q n := (K.k.inr.app c).1.Q n
theorem map_Q_rQ_eq_rQ {c c' : ThR ν R} (u : c ⟶ c') (n b) :
    (K.k.L.map u).1.Q n (K.inrModPow c n b) = K.inrModPow c' n b := by
  obtain ⟨b, rfl⟩ := K.D.1.pdThickening_proj_surjective n b
  exact congrArg (fun v => (K.B c').pr n (Th.Hom.f v.1 b))
    ((K.k.inr.naturality u).symm.trans (Category.id_comp _))
variable (hd : CrystallinePoincareLemma.T.DpAll p)
include hd
theorem w_map {c c' : ThR ν R} (u : c ⟶ c') {t} (h : IsCoordinateLift T c t) (v) :
    (K.k.L.map u).1.f (K.w c t v) = K.w c' (fun j => u.1.f (t j)) v := by
  simp only [w, wB, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [(hd W _).map (K.B c') _ _ (K.w_mem h j), map_sub, K.r_nat, K.l_f]
omit hd in
def bE {c : ThR ν R} {t} (h : IsCoordinateLift T c t) (n : ℕ) : ((Fin d → ℕ) →₀ c.1.Q n) ≃+ (K.B c).Q n :=
  AddEquiv.ofBijective (Finsupp.liftAddHom fun v =>
    (AddMonoidHom.mulRight ((K.B c).pr n (K.w c t v))).comp ((K.l c).Q n).toAddMonoidHom)
    (K.bas c t h n)
omit hd in
theorem bE_single_eq_mul_pr {c : ThR ν R} {t} (h : IsCoordinateLift T c t) (n v b) :
    K.bE h n (Finsupp.single v b) = (K.l c).Q n b * (K.B c).pr n (K.w c t v) :=
  Finsupp.liftAddHom_apply_single _ _ _
omit hd in
theorem bE_smul_eq_mul {c : ThR ν R} {t} (h : IsCoordinateLift T c t) (n) (b : c.1.Q n) (x) :
    K.bE h n (b • x) = (K.l c).Q n b * K.bE h n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a a' => rw [smul_add, map_add, map_add, a, a', mul_add]
  | single v a => rw [Finsupp.smul_single, bE_single_eq_mul_pr, bE_single_eq_mul_pr, smul_eq_mul, map_mul, mul_assoc]
theorem coproductBasisEquiv_naturality {c c' : ThR ν R} (u : c ⟶ c') {t t'} (h : IsCoordinateLift T c t) (h' : IsCoordinateLift T c' t') (n)
    (e : ∀ j, (p : c'.1.B) ^ (n + 1) ∣ u.1.f (t j) - t' j) (x) :
    (K.k.L.map u).1.Q n (K.bE h n x) = K.bE h' n (x.mapRange (u.1.Q n) (map_zero _)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a a' => rw [Finsupp.mapRange_add (map_add _), map_add, map_add, map_add, a, a']
  | single v a =>
    rw [Finsupp.mapRange_single, bE_single_eq_mul_pr, bE_single_eq_mul_pr, map_mul, l_Q, Th.pdThickening_map_proj, K.w_map hd u h]
    congr 1
    simp only [w, wB, map_prod]
    refine Finset.prod_congr rfl fun j _ => (Th.proj_eq_iff_pow_dvd_sub _ _ _ _).2 ?_
    have H := hd W (K.B c')
    refine H.congr (K.w_mem h' j) ?_ _
    have := map_dvd (K.l c').f (e j)
    rw [map_pow, map_natCast, map_sub] at this
    exact this.neg_right.trans (dvd_of_eq (by ring))
end Cop
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
section

open CategoryTheory Ideal PadicHodge Function
open scoped TensorProduct
set_option linter.unusedSectionVars false

namespace PerfectRingCohomology.CrystallinePoincareLemma
noncomputable section
section
variable {W Λ Dn A V N : Type} [CommRing W] [CommRing Λ] [AddCommMonoid Dn] [Algebra W Λ] [Module W Dn]
  [AddCommMonoid N] [Module Λ N]
variable (W Λ) in
def inA (a : A) : (V →₀ Dn) →ₗ[W] (A × V →₀ Λ ⊗[W] Dn) := Finsupp.lsum W fun v =>
  Finsupp.lsingle (a, v) ∘ₗ TensorProduct.mk W Λ Dn 1
theorem finsuppTensorIncl_single (a : A) (v : V) (x : Dn) :
    inA W Λ a (Finsupp.single v x) = Finsupp.single (a, v) (1 ⊗ₜ x) := by simp [inA]
theorem finsupp_tensor_linearMap_ext {f g : (A × V →₀ Λ ⊗[W] Dn) →ₗ[Λ] N}
    (h : ∀ a v x, f (Finsupp.single (a, v) (1 ⊗ₜ x)) = g (Finsupp.single (a, v) (1 ⊗ₜ x))) : f = g := by
  refine Finsupp.lhom_ext fun ⟨a, v⟩ s => ?_
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y e e' => rw [Finsupp.single_add, map_add, map_add, e, e']
  | tmul m x =>
    have : (m ⊗ₜ x : Λ ⊗[W] Dn) = m • (1 : Λ) ⊗ₜ x := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, ← Finsupp.smul_single, map_smul, map_smul, h]
def upA (Θ : (V →₀ Dn) →ₗ[W] (V →₀ Dn)) : Module.End Λ (A × V →₀ Λ ⊗[W] Dn) := Finsupp.lsum Λ fun z =>
  LinearMap.liftBaseChange Λ (inA W Λ z.1 ∘ₗ Θ ∘ₗ Finsupp.lsingle z.2)
theorem upA_in (Θ : (V →₀ Dn) →ₗ[W] (V →₀ Dn)) (a : A) (y) :
    upA (Λ := Λ) Θ (inA W Λ a y) = inA W Λ a (Θ y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y e e' => simp only [map_add, e, e']
  | single v x => rw [finsuppTensorIncl_single]; simp [upA]
theorem swap_bij (Θ : (V →₀ Dn) ≃ₗ[W] (V →₀ Dn)) (Ψl Ψr : (A × V →₀ Λ ⊗[W] Dn) →ₗ[Λ] N)
    (h : ∀ a y, Ψr (inA W Λ a y) = Ψl (inA W Λ a (Θ y))) (hl : Bijective Ψl) : Bijective Ψr := by
  have k : ∀ Θ : (V →₀ Dn) ≃ₗ[W] (V →₀ Dn), ∀ x : A × V →₀ Λ ⊗[W] Dn,
      upA Θ.symm.toLinearMap (upA Θ.toLinearMap x) = x := fun Θ x => by
    have : (upA Θ.symm.toLinearMap ∘ₗ upA Θ.toLinearMap : Module.End Λ (A × V →₀ Λ ⊗[W] Dn)) =
        LinearMap.id := finsupp_tensor_linearMap_ext fun a v x => by
      rw [← finsuppTensorIncl_single, LinearMap.comp_apply, upA_in, upA_in]; simp
    exact LinearMap.congr_fun this x
  have : Ψr = Ψl ∘ₗ upA Θ.toLinearMap := finsupp_tensor_linearMap_ext fun a v x => by
    rw [← finsuppTensorIncl_single, LinearMap.comp_apply, upA_in, h]; rfl
  rw [this]
  exact hl.comp (bijective_iff_has_inverse.2 ⟨_, k Θ, k Θ.symm⟩)
end

variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {d : ℕ}
variable {W : Type} [CommRing W] {ν : R₀ →+* W ⧸ span {(p : W)}} {R : Type} [CommRing R] [Algebra R₀ R]
variable {T : Fin d → R}
namespace Cop
variable {L : Lift ν T} (K : Cop L)
abbrev t₀ (j : Fin d) : K.D.1.B := K.i (L.t j)
theorem exists_coproduct_swap : ∃ s : K.B K.D ⟶ K.B K.D, (∀ x, s.f (s.f x) = x) ∧
    (∀ x, s.f ((K.l K.D).f x) = (K.k.inr.app K.D).1.f x) ∧
    ∀ x, s.f ((K.k.inr.app K.D).1.f x) = (K.l K.D).f x := by
  obtain ⟨s, hs⟩ := (K.k.univ K.D (K.k.L.obj K.D)).2 (K.k.inr.app K.D, K.k.inl.app K.D)
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  have : s ≫ s = 𝟙 _ := (K.k.univ K.D (K.k.L.obj K.D)).1 (Prod.ext
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) h1).trans h2)).trans (Category.comp_id _).symm)
    (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s) h2).trans h1)).trans (Category.comp_id _).symm))
  exact ⟨s.1, fun x => congrArg (fun v => Th.Hom.f v.1 x) this,
    fun x => congrArg (fun v => Th.Hom.f v.1 x) h1, fun x => congrArg (fun v => Th.Hom.f v.1 x) h2⟩
def rE (n : ℕ) : ((Fin d → ℕ) →₀ K.D.1.Q n) →+ (K.B K.D).Q n := Finsupp.liftAddHom fun v =>
  (AddMonoidHom.mulRight ((K.B K.D).pr n (K.w K.D K.t₀ v))).comp (K.inrModPow K.D n).toAddMonoidHom
theorem rightExpansion_single (n v b) :
    K.rE n (Finsupp.single v b) = K.inrModPow K.D n b * (K.B K.D).pr n (K.w K.D K.t₀ v) :=
  Finsupp.liftAddHom_apply_single _ _ _
theorem rightExpansion_smul (n) (b : K.D.1.Q n) (x) : K.rE n (b • x) = K.inrModPow K.D n b * K.rE n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y a a' => rw [smul_add, map_add, map_add, a, a', mul_add]
  | single v a => rw [Finsupp.smul_single, rightExpansion_single, rightExpansion_single, smul_eq_mul, map_mul, mul_assoc]
theorem rightExpansion_bijective (hd : CrystallinePoincareLemma.T.DpAll p) (n : ℕ) : Bijective (K.rE n) := by
  obtain ⟨s, ss, sl, sr⟩ := K.exists_coproduct_swap
  let σ : ((Fin d → ℕ) →₀ K.D.1.Q n) →+ ((Fin d → ℕ) →₀ K.D.1.Q n) := Finsupp.liftAddHom fun v =>
    (Finsupp.singleAddHom v).comp (AddMonoidHom.mulLeft ((-1) ^ ∑ j, v j))
  have hσ : ∀ v b, σ (Finsupp.single v b) = Finsupp.single v ((-1) ^ (∑ j, v j) * b) := fun v b =>
    Finsupp.liftAddHom_apply_single _ _ _
  have σσ : ∀ x, σ (σ x) = x := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y a b => rw [map_add, map_add, a, b]
    | single v b => rw [hσ, hσ, ← mul_assoc, ← mul_pow]; simp
  have sw : ∀ v, s.f (K.w K.D K.t₀ v) = (-1) ^ (∑ j, v j) * K.w K.D K.t₀ v := fun v => by
    simp only [w, wB, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [(hd W _).map (K.B K.D) _ _ (K.w_mem K.isCoordinateLift_chartThickening j), ← (hd W _).mul _ (K.w_mem K.isCoordinateLift_chartThickening j), map_sub, sl,
      neg_one_mul, neg_sub]
    exact congrArg (fun y => dp (y - _) _) (sr _)
  have sq : ∀ x, s.Q n (s.Q n x) = x := fun x => by
    obtain ⟨x, rfl⟩ := (K.B K.D).pdThickening_proj_surjective n x; exact congrArg ((K.B K.D).pr n) (ss x)
  have : ⇑(K.rE n) = s.Q n ∘ K.bE K.isCoordinateLift_chartThickening n ∘ σ := funext fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y a b => simp only [comp_apply, map_add] at *; rw [a, b]
    | single v b =>
      obtain ⟨b, rfl⟩ := K.D.1.pdThickening_proj_surjective n b
      simp only [comp_apply]
      rw [hσ, rightExpansion_single, bE_single_eq_mul_pr, map_mul, map_mul, map_mul, Th.pdThickening_map_proj s n (K.w _ _ _), sw, Th.pdThickening_map_proj,
        Th.pdThickening_map_proj, sl]
      simp only [map_pow, map_neg, map_one, map_mul]
      rw [mul_mul_mul_comm, ← mul_pow]; simp only [neg_mul_neg, one_pow, one_mul]; rfl
  rw [this]
  exact (bijective_iff_has_inverse.2 ⟨_, sq, sq⟩).comp ((K.bE _ n).bijective.comp
    (bijective_iff_has_inverse.2 ⟨_, σσ, σσ⟩))
abbrev ThickeningModPowAlgebra (n : ℕ) : Type := Via ((K.D.1.pr n).comp K.D.1.ω)
theorem rQ_pr_omega_eq (c n w) : K.inrModPow c n (K.D.1.pr n (K.D.1.ω w)) = (K.l c).Q n (c.1.pr n (c.1.ω w)) :=
  congrArg ((K.B c).pr n) ((RingHom.congr_fun (K.k.inr.app c).1.hω w).trans
    (RingHom.congr_fun (K.l c).hω w).symm)
theorem ex_Θ (hd : CrystallinePoincareLemma.T.DpAll p) (n : ℕ) :
    ∃ Θ : ((Fin d → ℕ) →₀ K.ThickeningModPowAlgebra n) ≃ₗ[W] ((Fin d → ℕ) →₀ K.ThickeningModPowAlgebra n),
      ∀ y, K.bE K.isCoordinateLift_chartThickening n (Θ y) = K.rE n y := by
  let e := (AddEquiv.ofBijective _ (K.rightExpansion_bijective hd n)).trans (K.bE K.isCoordinateLift_chartThickening n).symm
  have he : ∀ y, K.bE K.isCoordinateLift_chartThickening n (e y) = K.rE n y := fun y => (K.bE K.isCoordinateLift_chartThickening n).apply_symm_apply _
  refine ⟨AddEquiv.toLinearEquiv (R := W) (M := (Fin d → ℕ) →₀ K.ThickeningModPowAlgebra n) (M₂ := (Fin d → ℕ) →₀ K.ThickeningModPowAlgebra n) e
    fun w y => (K.bE K.isCoordinateLift_chartThickening n).injective ?_, he⟩
  refine (he _).trans (Eq.trans ?_ (K.bE_smul_eq_mul K.isCoordinateLift_chartThickening n (K.D.1.pr n (K.D.1.ω w)) (e y)).symm)
  exact (K.rightExpansion_smul n (K.D.1.pr n (K.D.1.ω w)) y).trans
    (congrArg₂ (· * ·) (K.rQ_pr_omega_eq K.D n w) (he y).symm)
end Cop
end
end PerfectRingCohomology.CrystallinePoincareLemma
end
