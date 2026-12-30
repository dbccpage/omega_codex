import Gln.ArtinConjecture.AllFields.Assembly.Induction.BorelSubgroup
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommonEigenvectors
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing Topology
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top.InductionDescent₂
section abstract
open FramedDeformation.DoubleCosetRepresentatives₄ MulAction
variable {G M : Type} [Group G] [AddCommGroup M] {U : Subgroup G} {F : G → M}

variable (U) in
def hs (g : G) (F : G → M) : M := ∑ᶠ h ∈ orbit U (g : G ⧸ U), F h.out

theorem out_inv (hF : ∀ x, ∀ k ∈ U, F (x * k) = F x) (x : G) : F (x : G ⧸ U).out = F x := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul U x
  rw [e, hF x k k.2]

theorem hs_left (hF : ∀ x, ∀ k ∈ U, F (x * k) = F x) (g : G) {k : G} (hk : k ∈ U) : hs U g (fun x => F (k * x)) = hs U g F := by
  refine finsum_mem_eq_of_bijOn ((⟨k, hk⟩ : U) • ·) ⟨mapsTo_smul_orbit _ _, (MulAction.injective _).injOn, (smul_orbit _ _).ge⟩ fun x _ => ?_
  refine (out_inv hF (k * x.out)).symm.trans ?_
  exact congrArg (fun y : G ⧸ U => F y.out) (Quotient.mk_smul_out U k x)

theorem bijOn_cap (g : G) : Set.BijOn (fun c : U ⧸ interConjSubgroupOf U g => (((c.out : U) * g : G) : G ⧸ U)) Set.univ (orbit U (g : G ⧸ U)) := by
  have key (a b : U) : ((a * g : G) : G ⧸ U) = (b * g : G) ↔ (a : U ⧸ interConjSubgroupOf U g) = b := by
    rw [QuotientGroup.eq, QuotientGroup.eq, mem_interConjSubgroupOf]; simp [mul_assoc]
  refine ⟨fun c _ => ⟨c.out, rfl⟩, fun a _ b _ h => by simpa using (key _ _).1 h, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨a, trivial, (key _ a).2 (by simp)⟩

theorem gelfand (tr : G → G) (hm : ∀ x y, tr (x * y) = tr y * tr x) (htt : ∀ x, tr (tr x) = x) (hU : ∀ k ∈ U, tr k ∈ U)
    (hD : ∀ x, tr x ∈ DoubleCosetSet₂ U x) (fin : ∀ x : G ⧸ U, (orbit U x).Finite) (hF : ∀ x, ∀ k ∈ U, F (x * k) = F x) (g h : G) :
    hs U g (fun x => hs U h fun y => F (x * y)) = hs U h fun x => hs U g fun y => F (x * y) := by
  have (g : G) : Finite (U ⧸ interConjSubgroupOf U g) := Set.finite_univ_iff.1 ((bijOn_cap g).finite_iff_finite.2 (fin _))
  let ρ : Representation ℤ G (G → M) := ⟨⟨fun h => LinearMap.funLeft ℤ M (· * h), by ext; simp⟩, fun a b => by ext; simp [mul_assoc]⟩
  have e {F : G → M} (hF : ∀ x, ∀ k ∈ U, F (x * k) = F x) (g) : DoubleCosetOperator₅ U ρ g F = fun x => hs U g fun y => F (x * y) := by
    have := Fintype.ofFinite (U ⧸ interConjSubgroupOf U g)
    ext x
    rw [DoubleCosetOperator₅, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply, ← finsum_eq_sum_of_fintype, ← finsum_mem_univ]
    exact finsum_mem_eq_of_bijOn _ (bijOn_cap g) fun c _ =>
      (out_inv (F := fun y => F (x * y)) (fun y k hk => by rw [← mul_assoc, hF _ _ hk]) _).symm
  have inv (g x k) (hk : k ∈ U) : (hs U g fun y => F (x * k * y)) = hs U g fun y => F (x * y) := by
    simp only [mul_assoc]
    exact hs_left (F := fun y => F (x * y)) (fun y k hk => by rw [← mul_assoc, hF _ _ hk]) g hk
  have := FramedDeformation.AntiAutomorphismHeckeCommutation.heckeOperator_comm_of_fixed tr ρ hm htt hU hD (g := g) (h := h) (f := F) fun k hk => funext fun x => hF x k hk
  rw [e hF, e hF, e (inv h), e (inv g)] at this
  simpa only [one_mul] using congrFun this 1
end abstract

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {v w : Pl K} {Λ : Type} [CommRing Λ] {c : Chr K N Λ}
  {M : Type} [AddCommGroup M] [Module Λ M] {f : GLa K N → M}

theorem finite_orb (x : GL (Fin N) (Fv K v) ⧸ Loc.maxCompact (Fin N) (Fv K v)) :
    (MulAction.orbit (Loc.maxCompact (Fin N) (Fv K v)) x).Finite :=
  Loc.finite_orbit (Loc.isTame_units_adic v) le_rfl (Loc.iwahori_le_maxCompact (Loc.isTame_units_adic v)) x

theorem hs_comm {F : GL (Fin N) (Fv K v) → M} (hF : ∀ x, ∀ k ∈ Loc.maxCompact _ _, F (x * k) = F x) (g h : GL (Fin N) (Fv K v)) :
    hs (Loc.maxCompact _ _) g (fun x => hs (Loc.maxCompact _ _) h fun y => F (x * y)) =
      hs (Loc.maxCompact _ _) h fun x => hs (Loc.maxCompact _ _) g fun y => F (x * y) := by
  let tr (x : GL (Fin N) (Fv K v)) : GL (Fin N) (Fv K v) := ⟨x.val.transpose, x⁻¹.val.transpose,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one], by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩
  have hm (x y) : tr (x * y) = tr y * tr x := Units.ext (Matrix.transpose_mul _ _)
  have hU (k) (hk : k ∈ Loc.maxCompact _ _) : tr k ∈ Loc.maxCompact _ _ := Loc.mem_maxCompact.2 fun i j => Loc.mem_maxCompact.1 hk j i
  refine gelfand tr hm (fun _ => rfl) hU (fun x => ?_) finite_orb hF g h
  have T := Loc.isTame_units_adic v
  obtain ⟨a, ha, _, ⟨t, w, rfl⟩, b, hb, rfl⟩ := Loc.bruhat T x
  have le (w : Equiv.Perm (Fin N)) (i j) : ‖(Loc.perm (F := Fv K v) w).val i j‖ ≤ 1 := by
    show ‖if i = w j then (1 : Fv K v) else 0‖ ≤ 1
    split_ifs <;> simp
  have hw : Loc.perm w * b ∈ Loc.maxCompact _ _ :=
    mul_mem (Loc.mem_maxCompact.2 fun i j => ⟨le _ _ _, by rw [← map_inv]; exact le _ _ _⟩) (Loc.iwahori_le_maxCompact T hb)
  have ha := Loc.iwahori_le_maxCompact T ha
  refine ⟨_, mul_mem (hU _ hw) (inv_mem ha), _, mul_mem (inv_mem hw) (hU _ ha), ?_⟩
  have : tr (Loc.diag t) = Loc.diag t := Units.ext (Matrix.diagonal_transpose _)
  simp only [hm, this]; group

def dg (v : Pl K) (i : Fin N) : GL (Fin N) (Fv K v) := (Loc.diag (Loc.onSet (Classical.epsilon Loc.IsUniformizer) (Finset.Iic i)))⁻¹

theorem hecke_eq_hs (v : Pl K) (i : Fin N) (f : GLa K N → M) (g) :
    hecke v i f g = hs (Loc.maxCompact _ _) (dg v i) fun x => f (g * localToAdelicGL v x) := rfl

def cosets (v : Pl K) (i : Fin N) : Finset (GL (Fin N) (Fv K v) ⧸ Loc.maxCompact (Fin N) (Fv K v)) :=
  (finite_orb (QuotientGroup.mk (dg v i))).toFinset

theorem hecke_eq_sum (v : Pl K) (i : Fin N) (f : GLa K N → M) (g) : hecke v i f g = ∑ x ∈ cosets v i, f (g * localToAdelicGL v x.out) :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem slice_inv (hf : f ∈ c.ind M) (hv : v ∉ c.S) (g x k) (hk : k ∈ Loc.maxCompact _ _) :
    f (g * localToAdelicGL v (x * k)) = f (g * localToAdelicGL v x) := by rw [map_mul, ← mul_assoc, right_inv hf hv hk]

theorem hecke_comm (hf : f ∈ c.ind M) (hv : v ∉ c.S) (w : Pl K) (i j : Fin N) : hecke v i (hecke w j f) = hecke w j (hecke v i f) := by
  ext g
  by_cases e : w = v
  · subst e
    simp only [hecke_eq_hs, mul_assoc, ← map_mul]
    exact hs_comm (F := fun x => f (g * localToAdelicGL w x)) (slice_inv hf hv g) _ _
  · simp only [hecke_eq_sum, mul_assoc, comm_loc (cmp_loc_ne e _)]
    exact Finset.sum_comm

open scoped Pointwise in
theorem hecke_mem (hf : f ∈ c.ind M) (hv : v ∉ c.S) (i : Fin N) : hecke v i f ∈ c.ind M := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun h t H g => ?_, ?_⟩
  · filter_upwards [(cosets v i).eventually_all.2 fun x _ =>
      (hf.1.comp_continuous (continuous_mul_const (localToAdelicGL v x.out))).eventually_eq g] with y hy
    simp only [hecke_eq_sum]
    exact Finset.sum_congr rfl hy
  · obtain ⟨h, H', h1, k, hk, rfl⟩ := isBorelAt_exists_eq_mul_locGL H hv
    have : hecke v i f (g * (h * localToAdelicGL v k)) = hecke v i f (g * h) := by
      rw [hecke_eq_hs, hecke_eq_hs, ← hs_left (F := fun x => f (g * h * localToAdelicGL v x)) (slice_inv hf hv _) _ hk]
      simp only [map_mul, mul_assoc]
    rw [this, hecke_eq_sum, hecke_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc, comm_loc h1, ← mul_assoc, hf.2.1 h t H']
  · obtain ⟨C, hC, d⟩ := hf.2.2
    refine ⟨_, (hC.mul AutomorphicRepresentationsGL.Loc.Kf_compact).mul ((cosets v i).finite_toSet.image fun x => (localToAdelicGL v x.out)⁻¹).isCompact, fun g hg => ?_⟩
    rw [hecke_eq_sum] at hg
    obtain ⟨x, hx, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    obtain ⟨h, t, H, m⟩ := d _ ne
    obtain ⟨h, H', h1, k, hk, rfl⟩ := isBorelAt_exists_eq_mul_locGL H hv
    refine ⟨h, t, H', _, Set.mul_mem_mul m (inv_mem (loc_mem_Kf hk)), _, ⟨x, hx, rfl⟩, ?_⟩
    simp only [← mul_assoc, mul_inv_cancel_right]
    rw [mul_assoc g, ← comm_loc h1, ← mul_assoc, mul_inv_cancel_right]

variable (c M)
def heckeEnd (hv : v ∉ c.S) (i : Fin N) : End (c.rep M) :=
  Rep.ofHom (σ := c.rho M) (ρ := c.rho M) ⟨
    { toFun := fun f => ⟨_, hecke_mem f.2 hv i⟩
      map_add' := fun a b => by ext; simp [hecke_eq_sum, Finset.sum_add_distrib]
      map_smul' := fun a b => by ext; simp [hecke_eq_sum, Finset.smul_sum] },
    fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
      show hecke v i (fun g => f.1 ((rationalToAdelicGL₅ K N γ)⁻¹ * g)) g = hecke v i f.1 ((rationalToAdelicGL₅ K N γ)⁻¹ * g)
      simp only [hecke_eq_sum, mul_assoc])⟩

theorem exists_algHom {σ B : Type} [Ring B] [Algebra Λ B] (x : σ → B) (h : ∀ i j, x i * x j = x j * x i) :
    ∃ a : MvPolynomial σ Λ →ₐ[Λ] B, ∀ i, a (.X i) = x i := by
  have := CompatibilityTheory.Algebra.isMulCommutative_adjoin Λ (s := Set.range x) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  let _ : CommRing (Algebra.adjoin Λ (Set.range x)) := { mul_comm := this.1.1 }
  exact ⟨(Algebra.adjoin Λ (Set.range x)).val.comp (MvPolynomial.aeval fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩), by simp⟩

theorem exists_op : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then 0 else hecke v i f.1 := by
  obtain ⟨a, ha⟩ := exists_algHom (Λ := Λ) (fun x : Pl K × Fin N => if h : x.1 ∈ c.S then 0 else heckeEnd c M h x.2) fun x y => by
    split_ifs with hx hy hy
    · rfl
    · rw [zero_mul, mul_zero]
    · rw [zero_mul, mul_zero]
    · exact Rep.hom_ext (DFunLike.ext _ _ fun f : c.ind M => Subtype.ext (hecke_comm f.2 hx y.1 x.2 y.2))
  refine ⟨a, fun v i f => ?_⟩
  rw [ha]
  split_ifs <;> rfl
end ArtinAllFields.Top.InductionDescent₂
