import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.Main
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K R A₀ A B 𝒟 G M : Type} [Field K] [NumberField K] [CommRing R] [CommRing A₀] [CommRing A] [Algebra A₀ A] [Ring B] [Algebra R B]
  [AddCommGroup 𝒟] [Module A₀ 𝒟] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M] {X : Side p K} {S 𝔲 : Set (Pl K)}
  {L : At N G 𝔲} {J : Subgroup G} {σ H : G → B} {r : Representation A₀ (G × G) 𝒟} {v v' : 𝒟 →+ B} {𝒟₀ W : Type} [AddCommGroup 𝒟₀] [AddCommGroup W] (δ : G →* (Af K)ˣ) (r₀ : Representation ℤ (G × G) 𝒟₀)
  {w w' : (Af K)ˣ → 𝒟₀ →+ B}
open Finsupp (liftAddHom)

theorem exists_restrict {Γ : Type} [Group Γ] (r : Representation A₀ Γ 𝒟) {i : 𝒟₀ →+ 𝒟} (inj : Injective i) (h : ∀ g D, ∃ E, i E = r g (i D)) :
    ∃ r₀ : Representation ℤ Γ 𝒟₀, ∀ g D, i (r₀ g D) = r g (i D) := by
  choose f e using h
  exact ⟨⟨⟨fun g => (AddMonoidHom.mk' (f g) fun _ _ => inj (by simp [e])).toIntLinearMap, LinearMap.ext fun _ => inj (by simp [e])⟩,
    fun _ _ => LinearMap.ext fun _ => inj (by simp [e])⟩, e⟩

def spread : Representation ℤ (G × G) ((Af K)ˣ →₀ 𝒟₀) where
  toFun g := Finsupp.lsum ℤ fun x => Finsupp.lsingle (x * δ (g.2 * g.1⁻¹)) ∘ₗ r₀ g
  map_one' := Finsupp.lhom_ext (by simp)
  map_mul' _ _ := Finsupp.lhom_ext fun _ _ => by simp [mul_assoc, mul_comm, mul_left_comm]

@[simp] theorem spread_single (g x D) : spread δ r₀ g (.single x D) = .single (x * δ (g.2 * g.1⁻¹)) (r₀ g D) := Finsupp.lsum_single ..

variable {δ r₀}

theorem isForm_spread : IsForm (spread δ r₀) J σ (liftAddHom w) ↔ ∀ g ∈ J, ∀ h ∈ J, ∀ x D, σ h * w (x * δ (g⁻¹ * h⁻¹)) (r₀ (h, g⁻¹) D) * σ g = w x D := by
  refine forall₄_congr fun g _ h _ => ⟨fun e x D => by simpa using e (.single x D), fun e D => ?_⟩
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E a b => simp only [map_add, mul_add, add_mul, a, b]
  | single x D => simpa using e x D

theorem conv_spread {s : Finset (G ⧸ J)} (hs : ∀ q ∉ s, H q.out⁻¹ = 0) (e : ∀ x D, w' x D = ∑ q ∈ s, H q.out⁻¹ * w (x * δ q.out) (r₀ (q.out⁻¹, 1) D)) (D) :
    liftAddHom w' D = ∑ᶠ q : G ⧸ J, H q.out⁻¹ * liftAddHom w (spread δ r₀ (q.out⁻¹, 1) D) := by
  rw [finsum_eq_sum_of_eq_zero s (by simp +contextual [hs])]
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E a b => simp only [map_add, mul_add, Finset.sum_add_distrib, a, b]
  | single x D => simpa using e x D

variable (m : Set G → 𝒟₀ →+ A) (ℓ : A →+ R)

def against (Φ : G → A →+ W) : 𝒟₀ →+ W := ∑ᶠ φ : A →+ W, φ.comp (m (Φ ⁻¹' {φ}))

variable (J σ) in
def thetaVectorIntegrand (f : G → A) (g : G) : A →+ B := ((smulAddHom R B).flip (Set.indicator J σ g)).comp (ℓ.comp (.mulLeft (f g)))

theorem wgt_eq_smul_indicator (f g a) : thetaVectorIntegrand J σ ℓ f g a = ℓ (f g * a) • Set.indicator J σ g := rfl

theorem isSch_wgt (s : IsSch .univ (Set.indicator J σ)) {f : G → A} (sm : IsLocallyConstant f) : IsSch .univ (thetaVectorIntegrand J σ ℓ f) :=
  isSch_apply_of_locally_constant s (fun g b => ((smulAddHom R B).flip b).comp (ℓ.comp (.mulLeft (f g)))) (by simp) fun g _ => (sm.eventually_eq g).mono fun _ e => by simp only [e]

variable {m} (dm : ∀ D, Kron.IsDist .univ (m · D))
include dm

theorem against_apply {Φ : G → A →+ W} (s : IsSch .univ Φ) (D) : against m Φ D = vectorValuedIntegral₂ (m · D) Φ := by
  rw [vint_eq_sum_fiber_of_isSch (dm D) s, against, finsum_eq_sum_of_eq_zero s.finite.toFinset fun φ n => ?_, AddMonoidHom.finset_sum_apply]; rfl
  rw [Set.preimage_singleton_eq_empty.2 (mt s.finite.mem_toFinset.2 n)]
  ext D; exact (congrArg φ (dm D).empty).trans φ.map_zero

theorem exists_int [T2Space G] (act : ∀ g U D, Kron.IsTest .univ U → m U (r₀ g D) = m ((g.2 * · * g.1⁻¹) ⁻¹' U) D) (s : IsSch .univ (Set.indicator J σ))
    {la : (Af K)ˣ → A} (sm : ∀ x, IsLocallyConstant fun g => la (x / δ g)) :
    ∃ m', IsInt J σ (spread δ r₀) (liftAddHom fun x => against m (thetaVectorIntegrand J σ ℓ fun g => la (x / δ g))) m' ∧
      ∀ x D U, Kron.IsTest .univ U → IsSch .univ (U.indicator fun g => la (x / δ g)) ∧ m' (.single x D) U = ℓ (integ (m · D) (U.indicator fun g => la (x / δ g))) := by
  have sc (x) {U : Set G} (t : Kron.IsTest .univ U) : IsSch .univ (U.indicator fun g => la (x / δ g)) := by
    convert (IsSch.ite t (1 : A)).smul (sm x) using 1; ext; simp [Set.indicator_apply]
  obtain ⟨n, e⟩ : ∃ n : Set G → ((Af K)ˣ →₀ 𝒟₀) →+ R, ∀ x D U, Kron.IsTest .univ U → n U (.single x D) = ℓ (integ (m · D) (U.indicator fun g => la (x / δ g))) :=
    ⟨fun U => liftAddHom fun x => against m fun g => ℓ.comp ((smulAddHom A A).flip (U.indicator (fun g => la (x / δ g)) g)), fun x D U t => by
      rw [Finsupp.liftAddHom_apply_single, map_integ_eq_vint (dm D) (sc x t), against_apply dm ((sc x t).comp (fun a => ℓ.comp ((smulAddHom A A).flip a)) (by simp))]⟩
  have dn (D) : Kron.IsDist .univ (n · D) := fun U V a b d => DFunLike.congr_fun (Finsupp.addHom_ext (f := n (U ∪ V)) (g := n U + n V) fun x D => by
    rw [AddMonoidHom.add_apply, e _ _ _ a, e _ _ _ b, e _ _ _ (a.union b), Set.indicator_union_of_disjoint d, ← map_add]
    exact congrArg ℓ (integ_add (dm D) (sc x a) (sc x b))) D
  refine ⟨fun D U => n U D, ⟨dn, fun g U D t => ?_, s, fun D => ?_⟩, fun x D U t => ⟨sc x t, e x D U t⟩⟩
  · induction D using Finsupp.induction_linear with
    | zero => simp
    | add D E a b => simp only [map_add, a, b]
    | single x D =>
      let h := (Homeomorph.mulLeft g.2).trans (.mulRight g.1⁻¹)
      rw [spread_single, e _ _ _ t, e _ _ ((g.2 * · * g.1⁻¹) ⁻¹' U) ⟨h.isCompact_preimage.2 t.1, t.2.preimage h.continuous, Set.subset_univ _⟩,
        integ_congr (μ' := fun U => m ((g.2 * · * g.1⁻¹) ⁻¹' U) D) (sc _ t) fun U t _ => act g U D t]
      change ℓ (integ (m · D) fun y => U.indicator (fun y => la (x * δ (g.2 * g.1⁻¹) / δ y)) (g.2 * y * g.1⁻¹)) = _
      congr 2; ext y
      refine if_congr .rfl (congrArg la ?_) rfl
      simp only [map_mul, div_eq_div_iff_mul_eq_mul]; ac_rfl
  rw [s.integ_eq (dn D).empty]
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E a b => simp only [map_add, a, b, add_smul, Finset.sum_add_distrib]
  | single x D =>
    rw [Finsupp.liftAddHom_apply_single, against_apply dm (isSch_wgt ℓ s (sm x))]
    exact (integ_dens (ν := (n · (.single x D))) (dm D) (dn _).empty (sm x) ℓ (e x D) s).symm.trans (s.integ_eq (dn _).empty)

end ArtinAllFields.EF.Op.TestVectors₂
