import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Iwasawa.LimitPresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.Iwasawa.AdicPresentation
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalEulerCharacteristic.Padic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilGroup
noncomputable section
namespace ArtinSoluble.L.Blk.IwAux
open Function Demushkin Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R A : Type} [CommRing R] [TopologicalSpace R] [Algebra (Unr p) R]
  [CommRing A] [TopologicalSpace A] [Algebra (Unr p) A]
attribute [local instance] Good.na Good.t2
scoped instance instCompactSpaceSubtypeAlgEquivPadicPadicAlgClMemSubgroupFixingSubgroup_artinConjecture : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact

open LocEuler in
theorem euler_level {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] (χ : K.fixingSubgroup →* Λ) {j : ℕ} (hj : (p : Λ) ^ j = 0) (hχ : ∀ᶠ g in 𝓝 1, χ g = 1) :
    Euler χ (fun g => algebraMap ℤ_[p] Λ (cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv)) K.fixingSubgroup.index := by
  intro M _ _ _
  let _ := Module.compHom M (algebraMap ℤ_[p] Λ)
  let τ : Act K.fixingSubgroup M := ⟨fun g => smulAddHom Λ M (χ g), by simp, by simp only [map_mul]; simp [mul_smul]⟩
  have t : IsTorsionKilledByPow p M := ⟨j, fun m => by rw [← Nat.cast_smul_eq_nsmul Λ, Nat.cast_pow, hj, zero_smul]⟩
  have := card_Z_padic K.fixingSubgroup_isOpen (τ := τ) ⟨‹_›, t, hχ.mono fun g h m => by simp [τ, h]⟩
  simp only [pmul_eq_smul t] at this
  refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun h => and_congr_right fun c => ?_)) this
  have h1 : h 1 = 0 := by simpa using c 1 1
  refine ⟨fun l => h1 ▸ l.eventually_eq 1, fun l => (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_⟩
  rw [← map_mul_left_nhds_one, eventually_map]
  exact l.mono fun a e => by rw [c, e]; simp

variable (K)
abbrev AbelianizedGroupRing : Type := MonoidAlgebra ℤ_[p] (Abelianization K.fixingSubgroup)
def taut : K.fixingSubgroup →* AbelianizedGroupRing K := (MonoidAlgebra.of _ _).comp Abelianization.of
abbrev NaturalComplexIndex : Type := Option (Option (Emb p K))
@[irreducible] def sys : Sys (NaturalComplexIndex K) (taut K) (fun g => algebraMap ℤ_[p] _ (cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv)) p := Nonempty.some <| by
  have h {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] (χ : K.fixingSubgroup →* Λ) :
      Nonempty (Sys (NaturalComplexIndex K) χ (fun g => algebraMap ℤ_[p] _ (cyclotomicCharacter (PadicAlgCl p) p g.1.toRingEquiv)) p) :=
    nonempty_sys (n := K.fixingSubgroup.index) (fun I l => l.nil.exists.elim fun j m => euler_level ((Ideal.Quotient.mk I).toMonoidHom.comp χ) (j := j)
      (by simpa using Ideal.Quotient.eq_zero_iff_mem.2 m) (l.smooth.mono fun _ h => Ideal.Quotient.eq.2 h)) (by simp [← K.finrank_eq_fixingSubgroup_index])
  exact h _
variable {K}

variable (p R)
def zp : ℤ_[p] →+* R := (algebraMap (Unr p) R).comp ((algebraMap ℤ_[p] (PadicAlgCl p)).codRestrict (Unr p) fun x => Subalgebra.algebraMap_mem _ x)
class GoodRing : Prop extends IsTopologicalRing R where
  good : Good R
  cont : Continuous (zp p R)
variable {p R}

lemma goodRing {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [CompleteSpace R] [T2Space R] [NonarchimedeanAddGroup R]
    [Algebra (Unr p) R] (h : ∀ W ∈ 𝓝 (0 : R), ∃ n : ℕ, ∀ x, p ^ n * zp p R x ∈ W) : GoodRing p R := by
  have t : Tendsto (zp p R) (𝓝 0) (𝓝 0) := fun W m => (h W m).elim fun n h =>
    mem_map.2 (mem_of_superset (Metric.closedBall_mem_nhds 0 (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-n))) fun x m => by
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.1 ((x.norm_le_pow_iff_mem_span_pow n).1 (mem_closedBall_zero_iff.1 m))
      simpa using h y)
  refine ⟨good hp.out.pos fun x => ?_, continuous_of_continuousAt_zero _ (by rwa [ContinuousAt, map_zero])⟩
  simpa using (t.comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.mem_nonunits.1 PadicInt.p_nonunit))).mul_const x

variable (χ : K.fixingSubgroup →ₜ* Rˣ)
lemma exists_psi : ∃ ψ : AbelianizedGroupRing K →+* R, (∀ g, ψ (taut K g) = χ g) ∧ ∀ x, ψ (algebraMap _ _ x) = zp p R x := by
  obtain ⟨_, h⟩ : ∃ _ : Algebra ℤ_[p] R, ∀ x, algebraMap _ R x = zp p R x := ⟨(zp p R).toAlgebra, fun _ => rfl⟩
  exact ⟨(MonoidAlgebra.lift ℤ_[p] _ _ ((Units.coeHom R).comp (Abelianization.lift χ.toMonoidHom))).toRingHom,
    fun g => MonoidAlgebra.lift_of _ _, fun x => (AlgHom.commutes _ x).trans (h x)⟩
def psi : AbelianizedGroupRing K →+* R := (exists_psi χ).choose
lemma psi_taut (g) : psi χ (taut K g) = χ g := (exists_psi χ).choose_spec.1 g
lemma psi_algebraMap₂ (x) : psi χ (algebraMap _ _ x) = zp p R x := (exists_psi χ).choose_spec.2 x
lemma gr_ind {P : AbelianizedGroupRing K → Prop} (h : ∀ (x : ℤ_[p]) g, P (algebraMap _ _ x * taut K g)) (add : ∀ a b, P a → P b → P (a + b)) (a) : P a := by
  refine MonoidAlgebra.induction_linear a (by simpa using h 0 1) add fun g x => ?_
  obtain ⟨g, rfl⟩ : ∃ a, Abelianization.of a = g := Quot.exists_rep g
  simpa [taut] using h x g

def rl : NaturalComplexIndex K → R := (sys K).lim (psi χ) (sys K).r
def foxDerivative₂ (g : K.fixingSubgroup) : NaturalComplexIndex K → R := (sys K).lim (psi χ) ((sys K).u · g)
def cof (w : weil K) : NaturalComplexIndex K → R := (sys K).lim (psi χ) ((sys K).t · (weilToGalois w))
def cochainCoordinates (h : K.fixingSubgroup → R) : NaturalComplexIndex K → R := (sys K).co (psi χ) h
abbrev IsCharacterCocycle₂ (h : K.fixingSubgroup → R) : Prop := IsContinuousTwistedCocycle (fun g => (χ g).1) h
def bd : NaturalComplexIndex K → R := cochainCoordinates χ fun g => χ g - 1

variable [gR : GoodRing p R]
lemma isPt : IsPt (taut K) p (psi χ) := by
  obtain ⟨_, c⟩ := gR
  have cχ := Units.continuous_val.comp (map_continuous χ)
  refine ⟨(Good.cpt _ ((isCompact_range c).mul (isCompact_range cχ))).of_isClosed_subset isClosed_closure (closure_mono (Set.range_subset_iff.2 ?_)), ?_, ?_⟩
  · refine gr_ind (fun x g => ?_) fun a b x y => by rw [map_add]; exact AddSubgroup.add_mem _ x y
    rw [map_mul, psi_algebraMap₂, psi_taut]; exact AddSubgroup.subset_closure (Set.mul_mem_mul ⟨x, rfl⟩ ⟨g, rfl⟩)
  · simpa only [map_natCast] using IsTopologicallyNilpotent.map c (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.mem_nonunits.1 PadicInt.p_nonunit))
  simpa [psi_taut] using (cχ.tendsto 1).sub_const 1

lemma rl_dotProduct_cof (w) : rl χ ⬝ᵥ cof χ w = χ (weilToGalois w) - zp p R (cyc w.1) := by
  obtain ⟨_, -⟩ := id gR
  rw [rl, cof, (isPt χ).mem, map_sub, psi_taut, psi_algebraMap₂]; rfl
lemma co_bd : IsCharacterCocycle₂ χ fun g => χ g - 1 :=
  haveI := gR.1; ⟨(Units.continuous_val.comp χ.continuous).sub continuous_const, fun a b => by simp; ring⟩

variable {χ} {h h' : K.fixingSubgroup → R}
lemma co_sol (c : IsCharacterCocycle₂ χ h) : rl χ ⬝ᵥ cochainCoordinates χ h = 0 ∧ ∀ g, foxDerivative₂ χ g ⬝ᵥ cochainCoordinates χ h = h g := by
  obtain ⟨_, -⟩ := id gR
  exact (isPt χ).sol (sys K) (h := h) (by simpa only [psi_taut])
lemma co_and_crd_fox_dotProduct {a} (z : rl χ ⬝ᵥ a = 0) : IsCharacterCocycle₂ χ (fun g => foxDerivative₂ χ g ⬝ᵥ a) ∧ cochainCoordinates χ (fun g => foxDerivative₂ χ g ⬝ᵥ a) = a := by
  obtain ⟨_, -⟩ := id gR
  have := (isPt χ).isCocycle_limit_and_coord_eq (sys K) (a := a) z
  simp only [psi_taut] at this; exact this
lemma cochainCoordinates_add (c : Continuous h) (c' : Continuous h') : cochainCoordinates χ (h + h') = cochainCoordinates χ h + cochainCoordinates χ h' := funext fun i => by
  obtain ⟨_, -⟩ := id gR
  exact Tendsto.limUnder_eq ((((isPt χ).co (sys K) c i).add ((isPt χ).co (sys K) c' i)).congr fun I => by simp [mul_add])
lemma cochainCoordinates_smul (c : Continuous h) (a : R) : cochainCoordinates χ (a • h) = a • cochainCoordinates χ h := funext fun i => by
  obtain ⟨_, -⟩ := id gR
  exact Tendsto.limUnder_eq ((((isPt χ).co (sys K) c i).const_mul a).congr fun I => by simp [Finsupp.mul_sum, mul_left_comm])

lemma natural [T2Space A] {f : R →+* A} (cf : Continuous f) (lin : ∀ u, f (algebraMap (Unr p) R u) = algebraMap _ _ u) {η : K.fixingSubgroup →ₜ* Aˣ} (e : ∀ g, f (χ g) = η g) :
    rl η = f ∘ rl χ ∧ ∀ h, Continuous h → cochainCoordinates η (f ∘ h) = f ∘ cochainCoordinates χ h := by
  obtain ⟨_, -⟩ := id gR
  have z (x) : f (zp p R x) = zp p A x := lin _
  have k : ∀ a, f (psi χ a) = psi η a := gr_ind (fun x g => by simp only [map_mul, psi_algebraMap₂, psi_taut, e, z]) fun a b x y => by simp only [map_add, x, y]
  exact ⟨funext fun i => Tendsto.limUnder_eq (((cf.tendsto _).comp ((isPt χ).lim (sys K) _ i)).congr fun _ => k _),
    fun h c => funext fun i => Tendsto.limUnder_eq (((cf.tendsto _).comp ((isPt χ).co (sys K) c i)).congr fun _ => by simp [map_finsuppSum, k])⟩

variable (χ) in
lemma sols (X : Type) [AddCommGroup X] [Module R X] (o : ∀ᶠ r : R in 𝓝 0, ∀ x : X, r • x = 0) : Sols X (fun g => (χ g).1) (rl χ) (foxDerivative₂ χ) := by
  obtain ⟨_, -⟩ := id gR
  obtain ⟨_, _⟩ : ∃ _ : UniformSpace X, DiscreteUniformity X := ⟨⊥, inferInstance⟩
  have : ContinuousSMul R X := ⟨continuous_prod_of_discrete_right.2 fun x => IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun r =>
    ((tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := 𝓝 r))).eventually o).mono fun s h => by simpa [sub_smul, sub_eq_zero] using h x)⟩
  have : NonarchimedeanAddGroup X := ⟨fun W m => ⟨⟨⊥, isOpen_discrete _⟩, Set.singleton_subset_iff.2 (mem_of_mem_nhds m)⟩⟩
  have : Good X := good hp.out.pos fun x => by simpa [← Nat.cast_smul_eq_nsmul R] using Tendsto.smul_const (isPt χ).nil x
  have s := fun h => (isPt χ).sol (sys K) (X := X) (h := h)
  have c := fun a => (isPt χ).isCocycle_limit_and_coord_eq (sys K) (X := X) (a := a)
  simp only [psi_taut] at s c
  refine ⟨fun h k => ⟨_, (s h ⟨k.2.continuous, k.1⟩).imp_right fun e => (funext e).symm⟩,
    fun a z => ⟨(c a z).1.2, (IsLocallyConstant.iff_continuous _).2 (c a z).1.1⟩, fun a z e => ?_⟩
  exact (c a z).2.symm.trans ((congrArg ((sys K).co (psi χ)) (funext e)).trans (funext fun i => Tendsto.limUnder_eq (by simp)))
end ArtinSoluble.L.Blk.IwAux
