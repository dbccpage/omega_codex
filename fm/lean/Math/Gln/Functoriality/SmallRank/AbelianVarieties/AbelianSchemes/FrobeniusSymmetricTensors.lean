import Mathlib
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Isogenies
section
open PiTensorProduct
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace UnitaryShimuraModels
namespace FrobeniusSymmetricTensors

theorem sum_eq_zero_of_invariant {G Ω M : Type} [Group G] [Finite G] [Fintype Ω] [MulAction G Ω]
    [AddCommGroup M] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (hM : ∀ x : M, p • x = 0) (t : Ω → M)
    (ht : ∀ (m : G) (x : Ω), t (m • x) = t x) (hfix : ∀ x, (∀ m : G, m • x = x) → t x = 0) :
    ∑ x, t x = 0 := by
  classical
  rw [← (MulAction.selfEquivSigmaOrbits G Ω).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun ω _ => ?_
  set r : Ω := ω.out with hr
  have hc : ∀ y : MulAction.orbit G r,
      t ((MulAction.selfEquivSigmaOrbits G Ω).symm ⟨ω, y⟩) = t r := by
    rintro ⟨y, m, rfl⟩
    exact ht m r
  simp only [hc, Finset.sum_const, Finset.card_univ]
  obtain ⟨n, hn⟩ := hG.card_orbit r
  rw [← Nat.card_eq_fintype_card, hn]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h1 : Nat.card (MulAction.orbit G r) = 1 := by simpa using hn
    have : ∀ m : G, m • r = r := by
      intro m
      have hs := (Nat.card_eq_one_iff_unique.1 h1).1
      have := hs.elim (⟨m • r, m, rfl⟩ : MulAction.orbit G r) ⟨r, 1, one_smul _ _⟩
      exact congrArg Subtype.val this
    rw [hfix r this, smul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, mul_comm, mul_smul, smul_comm, hM, smul_zero]

variable (T : Type) [CommRing T] (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
  (D : Type) [CommRing D] [Algebra T D]

abbrev GroupTensorPower : Type := PiTensorProduct T (fun _ : G => D)

def rot (m : G) : GroupTensorPower T G D →ₐ[T] GroupTensorPower T G D :=
  PiTensorProduct.liftAlgHom ((PiTensorProduct.tprod T).domDomCongr (Equiv.mulRight m))
    rfl
    (fun x y => by
      simp only [MultilinearMap.domDomCongr_apply, Pi.mul_apply]
      rw [PiTensorProduct.mul_def, PiTensorProduct.mul_tprod_tprod]
      rfl)

theorem rot_tprod (m : G) (v : G → D) :
    rot T G D m (PiTensorProduct.tprod T v) = PiTensorProduct.tprod T (fun i => v (i * m)) := by
  rw [rot, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod, MultilinearMap.domDomCongr_apply]
  rfl

def nabla : GroupTensorPower T G D →ₐ[T] D :=
  PiTensorProduct.liftAlgHom (MultilinearMap.mkPiAlgebra T G D)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])

theorem nabla_tprod (v : G → D) : nabla T G D (PiTensorProduct.tprod T v) = ∏ i, v i := by
  rw [nabla, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod, MultilinearMap.mkPiAlgebra_apply]

def inc (i : G) : D →ₐ[T] GroupTensorPower T G D := PiTensorProduct.singleAlgHom (R := T) (A := fun _ : G => D) i

theorem rot_inc (m i : G) (d : D) : rot T G D m (inc T G D i d) = inc T G D (i * m⁻¹) d := by
  simp only [inc, PiTensorProduct.singleAlgHom_apply]
  rw [rot_tprod]
  congr 1
  funext j
  simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_apply]
  by_cases h : j = i * m⁻¹
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h', mul_inv_cancel_right]))]

theorem nabla_inc (i : G) (d : D) : nabla T G D (inc T G D i d) = d := by
  rw [inc, PiTensorProduct.singleAlgHom_apply, nabla_tprod]
  simp

variable {T G D}
variable {n : ℕ} (b : Fin n → D) (a : Fin n → D →ₗ[T] T)

def coef (g : G → Fin n) : GroupTensorPower T G D →ₗ[T] T :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra T G T).compLinearMap (fun i => a (g i)))

theorem coef_tprod (g : G → Fin n) (v : G → D) :
    coef a g (PiTensorProduct.tprod T v) = ∏ i, a (g i) (v i) := by
  rw [coef, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

theorem expand (hba : ∀ d, d = ∑ j, a j d • b j) (w : GroupTensorPower T G D) :
    w = ∑ g : G → Fin n, coef a g w • PiTensorProduct.tprod T (fun i => b (g i)) := by
  have key : (LinearMap.id : GroupTensorPower T G D →ₗ[T] GroupTensorPower T G D) =
      ∑ g : G → Fin n, (coef a g).smulRight (PiTensorProduct.tprod T (fun i => b (g i))) := by
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.smulRight_apply, coef_tprod]
    conv_lhs => rw [show v = fun i => ∑ j, a j (v i) • b j from funext fun i => hba (v i)]
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ]
  conv_lhs => rw [← LinearMap.id_apply (R := T) w, key]
  simp

theorem coef_rot (m : G) (g : G → Fin n) (w : GroupTensorPower T G D) :
    coef a g (rot T G D m w) = coef a (fun i => g (i * m⁻¹)) w := by
  have key : (coef a g).comp (rot T G D m).toLinearMap = coef a (fun i => g (i * m⁻¹)) := by
    apply PiTensorProduct.ext
    ext v
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      rot_tprod, coef_tprod]
    exact Fintype.prod_equiv (Equiv.mulRight m) _ _ (fun i => by simp)
  exact LinearMap.congr_fun key w

def actΩ : MulAction G (G → Fin n) where
  smul m g := fun i => g (i * m⁻¹)
  one_smul g := by funext i; show g (i * 1⁻¹) = g i; simp
  mul_smul m₁ m₂ g := by
    funext i
    show g (i * (m₁ * m₂)⁻¹) = g (i * m₁⁻¹ * m₂⁻¹)
    rw [mul_inv, mul_assoc]

theorem nabla_mem {p f : ℕ} [Fact p.Prime] (hG : Fintype.card G = p ^ f) (hp : (p : D) = 0)
    (hba : ∀ d, d = ∑ j, a j d • b j) (hD : ∀ d : D, d ^ Fintype.card G ∈ (⊥ : Subalgebra T D))
    (w : GroupTensorPower T G D) (hw : ∀ m, rot T G D m w = w) : nabla T G D w ∈ (⊥ : Subalgebra T D) := by
  classical
  letI := actΩ (G := G) (n := n)
  have hsm : ∀ (m : G) (g : G → Fin n) (i : G), (m • g) i = g (i * m⁻¹) := fun _ _ _ => rfl
  have hPG : IsPGroup p G := IsPGroup.of_card (n := f) (by rw [Nat.card_eq_fintype_card, hG])
  let c : (G → Fin n) → T := fun g => coef a g w
  let β : (G → Fin n) → D := fun g => ∏ i, b (g i)
  have hc : ∀ (m : G) g, c (m • g) = c g := fun m g => by
    show coef a (fun i => g (i * m⁻¹)) w = coef a g w
    rw [← coef_rot, hw]
  have hβ : ∀ (m : G) g, β (m • g) = β g := fun m g =>
    Fintype.prod_equiv (Equiv.mulRight m⁻¹) _ _ (fun i => rfl)
  have e1 : nabla T G D w = ∑ g, c g • β g := by
    conv_lhs => rw [expand b a hba w, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, nabla_tprod]
  let cst : (G → Fin n) → Prop := fun g => ∀ i, g i = g 1
  have hcst : ∀ (m : G) g, cst (m • g) ↔ cst g := by
    intro m g
    constructor
    · intro h i
      have h1 := h (i * m)
      have h2 := h (1 * m)
      simp only [hsm, mul_inv_cancel_right] at h1 h2
      rw [h1, ← h2]
    · intro h i
      show g (i * m⁻¹) = g (1 * m⁻¹)
      rw [h, h (1 * m⁻¹)]
  let t : (G → Fin n) → D := fun g => if cst g then 0 else c g • β g
  let u : (G → Fin n) → D := fun g => if cst g then c g • β g else 0
  have ht : ∑ g, t g = 0 := by
    refine sum_eq_zero_of_invariant (G := G) hPG (p := p) (fun x => ?_) t (fun m g => ?_) (fun g hg => ?_)
    · rw [← Nat.cast_smul_eq_nsmul D, hp, zero_smul]
    · simp only [t, hcst, hc, hβ]
    · have : cst g := fun i => by
        have := congrFun (hg i) i
        rw [hsm, mul_inv_cancel] at this
        exact this.symm
      simp only [t, if_pos this]
  have e2 : nabla T G D w = ∑ g, t g + ∑ g, u g := by
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : cst g <;> simp [t, u, h]
  rw [e2, ht, zero_add]
  refine Subalgebra.sum_mem _ fun g _ => ?_
  by_cases h : cst g
  · simp only [u, if_pos h]
    refine Subalgebra.smul_mem _ ?_ _
    have : β g = b (g 1) ^ Fintype.card G := by
      simp only [β]
      rw [Finset.prod_congr rfl (fun i _ => by rw [h i]), Finset.prod_const, Finset.card_univ]
    rw [this]; exact hD _
  · simp only [u, if_neg h]; exact Subalgebra.zero_mem _

theorem exists_dual (T D : Type) [CommRing T] [AddCommGroup D] [Module T D] [Module.Finite T D]
    [Module.Projective T D] : ∃ (n : ℕ) (b : Fin n → D) (a : Fin n → D →ₗ[T] T),
      ∀ d, d = ∑ j, a j d • b j := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' T D
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun j => f (Pi.single j 1), fun j => (LinearMap.proj j).comp s, fun d => ?_⟩
  have h1 : f (s d) = d := LinearMap.congr_fun hs d
  conv_lhs => rw [← h1, ← Finset.univ_sum_single (s d), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (s d j) : Fin n → T) = s d j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul]
  rfl
end FrobeniusSymmetricTensors
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels
open AbS FiniteSubgroupOrder
namespace FrobeniusSymmetricTensors

theorem zero_comp_baseChange₃ {R R' : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} {g : ℕ} {X : AbS R g} {X' : AbS R' g}
    {gA : X'.A ⟶ X.A} (hb : IsBC φ X X' gA) {T : SmallScheme₄} (t : T ⟶ Sp R') :
    (0 : X'.Pt t).1 ≫ gA = (0 : X.Pt (t ≫ spm φ)).1 := by
  have hp : ((0 : X'.Pt t).1 ≫ gA) ≫ X.f = t ≫ spm φ := by
    rw [Category.assoc, hb.pb.w, ← Category.assoc, (0 : X'.Pt t).2]
  have h := hb.add t 0 0
  rw [add_zero] at h
  let e : X.Pt (t ≫ spm φ) := ⟨_, hp⟩
  have h' : e = e + e := Subtype.ext h
  have h'' : e = 0 := by simpa using h'
  exact congrArg Subtype.val h''

theorem zero_val {R : Type} [CommRing R] {g : ℕ} (X : AbS R g) {S S' : SmallScheme₄} (t : S ⟶ Sp R) (t' : S' ⟶ Sp R)
    (ψ : S' ⟶ S) (h : ψ ≫ t = t') : (0 : X.Pt t').1 = ψ ≫ (0 : X.Pt t).1 :=
  (congrArg Subtype.val (X.L.one_natural t t' ψ h)).symm

theorem isFinite_frob {T : Type} [CommRing T] {g p f : ℕ} {hp : p.Prime} {X X' : AbS T g} {gA : X'.A ⟶ X.A}
    {hX : (p : Γ(X.A, ⊤)) = 0} (F : Hom X X') (h1 : Hom.m F ≫ gA = X.A.frobenius p f hp hX) :
    IsFinite (Hom.m F) := by
  have := X.bundle.proper
  have := X'.bundle.proper
  have hc : Hom.m F ≫ X'.f = X.f := Hom.over F
  have : IsProper (Hom.m F ≫ X'.f) := by rw [hc]; infer_instance
  have : IsProper (Hom.m F) := IsProper.of_comp (Hom.m F) X'.f
  have hinj : Function.Injective (Hom.m F) := by
    intro a b hab
    have e : (Hom.m F ≫ gA) a = (Hom.m F ≫ gA) b := by
      show gA (Hom.m F a) = gA (Hom.m F b)
      rw [hab]
    rw [h1] at e
    exact e
  have : LocallyQuasiFinite (Hom.m F) := .of_injective hinj
  exact .of_isProper_of_locallyQuasiFinite _

section kill
variable {T : Type} [CommRing T] {g g' : ℕ} {X : AbS T g} {Y : AbS T g'} {𝒦 : Type} [CommRing 𝒦] [Algebra T 𝒦]

theorem kill (φ : Hom X Y) {p f : ℕ} [Fact p.Prime] [Module.Finite T 𝒦] [Module.Projective T 𝒦]
    (hp𝒦 : (p : 𝒦) = 0) (k₀ : X.P 𝒦)
    (hk : ∀ (S : Type) [CommRing S] [Algebra T S] (x : X.P S),
      Hom.app φ _ x = 0 ↔ ∃ h : 𝒦 →ₐ[T] S, P.map X h k₀ = x)
    (hu : ∀ (S : Type) [CommRing S] [Algebra T S] (h h' : 𝒦 →ₐ[T] S), P.map X h k₀ = P.map X h' k₀ → h = h')
    (ε : 𝒦 →ₐ[T] T) (hε : P.map X ε k₀ = 0) (hD : ∀ d : 𝒦, d ^ (p ^ f) ∈ (⊥ : Subalgebra T 𝒦)) :
    (p ^ f) • k₀ = 0 := by
  classical
  haveI : NeZero (p ^ f) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let G := Multiplicative (ZMod (p ^ f))
  have hG : Fintype.card G = p ^ f := by simp [G, ZMod.card]
  let E := GroupTensorPower T G 𝒦
  let w : X.P E := ∑ i : G, P.map X (inc T G 𝒦 i) k₀
  have hker : Hom.app φ _ k₀ = 0 := (hk 𝒦 k₀).2 ⟨AlgHom.id T 𝒦, pmap_id X k₀⟩
  have hF : Hom.app φ _ w = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact (hk E _).2 ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ := (hk E w).1 hF
  have hrot : ∀ m : G, (rot T G 𝒦 m).comp ρ = ρ := by
    intro m
    apply hu E
    rw [← pmap_comp, hρ, map_sum]
    refine Fintype.sum_equiv (Equiv.mulRight m⁻¹) _ _ fun i => ?_
    rw [pmap_comp, show (rot T G 𝒦 m).comp (inc T G 𝒦 i) = inc T G 𝒦 (i * m⁻¹) from
      AlgHom.ext fun d => rot_inc T G 𝒦 m i d]
    rfl
  obtain ⟨n, b, a, hba⟩ := exists_dual T 𝒦
  have hnab : ∀ d, nabla T G 𝒦 (ρ d) ∈ (⊥ : Subalgebra T 𝒦) := fun d =>
    nabla_mem b a hG hp𝒦 hba (by rw [hG]; exact hD) (ρ d) fun m => AlgHom.congr_fun (hrot m) d
  let χ : 𝒦 →ₐ[T] T := ε.comp ((nabla T G 𝒦).comp ρ)
  have e : (Algebra.ofId T 𝒦).comp χ = (nabla T G 𝒦).comp ρ := by
    ext d
    obtain ⟨t, ht⟩ := Algebra.mem_bot.1 (hnab d)
    show algebraMap T 𝒦 (ε (nabla T G 𝒦 (ρ d))) = nabla T G 𝒦 (ρ d)
    rw [← ht, AlgHom.commutes]
    rfl
  have h4 : (p ^ f) • k₀ = P.map X ((Algebra.ofId T 𝒦).comp χ) k₀ := by
    rw [e, ← pmap_comp, hρ, map_sum]
    have : ∀ i : G, P.map X (nabla T G 𝒦) (P.map X (inc T G 𝒦 i) k₀) = k₀ := fun i => by
      rw [pmap_comp, show (nabla T G 𝒦).comp (inc T G 𝒦 i) = AlgHom.id T 𝒦 from
        AlgHom.ext fun d => nabla_inc T G 𝒦 i d, pmap_id]
    simp only [this, Finset.sum_const, Finset.card_univ, hG]
  have h5 : P.map X χ k₀ = 0 := by
    have h6 := congrArg (P.map X ε) h4
    rw [map_nsmul, hε, smul_zero, pmap_comp,
      show ε.comp ((Algebra.ofId T 𝒦).comp χ) = χ from AlgHom.ext fun d => by
        show ε (algebraMap T 𝒦 (χ d)) = χ d
        rw [AlgHom.commutes]; rfl] at h6
    exact h6.symm
  rw [h4, ← pmap_comp, h5, map_zero]
end kill

theorem exists_verschiebung_of_isFrobenius (T : Type) [CommRing T] [IsNoetherianRing T] (p f g : ℕ) (σ : T →+* T) (X X' : AbS T g)
    (gA : X'.A ⟶ X.A) (hp : p.Prime) (hpT : (p : T) = 0) (hσ : ∀ y, σ y = y ^ p ^ f) (hBC : IsBC σ X X' gA)
    (F : Hom X X') (h1 : Hom.m F ≫ gA = X.A.frobenius p f hp (natCast_sections_eq_zero X.f hpT))
    (hF : IsFrob gA (p ^ f) F) : ∃ V : Hom X' X, Hom.comp V F = p ^ f • Hom.id X := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI hfin : IsFinite (Hom.m F) := isFinite_frob F h1
  obtain ⟨hs, hfl⟩ := UnitaryAlgebraSetting.isogenyFiniteHomSurjectiveFlat_holds T g X X' F hfin
  haveI := hfl
  obtain ⟨𝒦, _, _, k₀, hf1, hf2, hk, hu⟩ := kernel_representable_mono X X' F (X'.L.one (𝟙 (Sp T))).1 (X'.L.one (𝟙 (Sp T))).2
    (fun S _ _ => (congrArg Subtype.val (X'.L.one_natural (𝟙 _) (spm (algebraMap T S)) (spm (algebraMap T S))
      (Category.comp_id _))).symm)
  haveI := hf1
  haveI := hf2
  have hp𝒦 : (p : 𝒦) = 0 := by rw [← map_natCast (algebraMap T 𝒦), hpT, map_zero]
  obtain ⟨ε, hε⟩ := (hk T 0).1 (map_zero _)
  have hker : Hom.app F _ k₀ = 0 := (hk 𝒦 k₀).2 ⟨AlgHom.id T 𝒦, pmap_id X k₀⟩
  let φ : 𝒦 →+* 𝒦 := powCharRingHom 𝒦 p f hp hp𝒦
  have hφ : φ = (algebraMap T 𝒦).comp (σ.comp ε.toRingHom) := by
    refine hu 𝒦 φ _ ?_ ?_
    · have e1 := hF 𝒦 φ k₀ (fun y => rfl)
      rw [hker, zero_comp_baseChange₃ hBC] at e1
      rw [← e1, zero_val X (spm (algebraMap T T)) (spm (algebraMap T 𝒦) ≫ spm σ) (spm (algebraMap T 𝒦) ≫ spm σ)
        (by rw [show algebraMap T T = RingHom.id T from rfl, specMap_id₁₀, Category.comp_id])]
      have e2 : spm ε.toRingHom ≫ k₀.1 = (0 : X.P T).1 := congrArg Subtype.val hε
      rw [← e2, specMap_comp₂₈, specMap_comp₂₈]
      simp only [Category.assoc]
    · ext t
      show (algebraMap T 𝒦 t) ^ p ^ f = algebraMap T 𝒦 (σ (ε (algebraMap T 𝒦 t)))
      rw [AlgHom.commutes, show algebraMap T T t = t from rfl, hσ, map_pow]
  have hD : ∀ d : 𝒦, d ^ (p ^ f) ∈ (⊥ : Subalgebra T 𝒦) := fun d => by
    have : d ^ (p ^ f) = algebraMap T 𝒦 (σ (ε d)) := RingHom.congr_fun hφ d
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  have hkill : (p ^ f) • k₀ = 0 := kill F hp𝒦 k₀ hk (fun S _ _ h h' e => AlgHom.coe_ringHom_injective
    (hu S h.toRingHom h'.toRingHom (congrArg Subtype.val e) (RingHom.ext fun t => by
      show h (algebraMap T 𝒦 t) = h' (algebraMap T 𝒦 t)
      rw [AlgHom.commutes, AlgHom.commutes]))) ε hε hD
  obtain ⟨V, hV, -⟩ := factor_holds T g g g X X' X F (p ^ f • Hom.id X) ⟨hfin, hfl, hs⟩ (fun S _ _ x hx => by
    obtain ⟨h, rfl⟩ := (hk S x).1 hx
    rw [Hom.app_nsmul_id, ← map_nsmul, hkill, map_zero])
  exact ⟨V, hV⟩

theorem frobV_holds : FrobeniusVerschiebungExists := by
  intro T _ _ p f g σ X X' gA F hp hpT hσ hBC hF
  obtain ⟨F₀, h1, hF₀, -⟩ := frob_ex T p f g σ X X' gA hp hpT hσ hBC
  have e : F = F₀ := by
    apply Subtype.ext
    apply UnitaryAlgebraSetting.pt_eq_of_affine X'
    intro S _ _ u hu
    have hpS : (p : S) = 0 := by rw [← map_natCast (algebraMap T S), hpT, map_zero]
    apply Subtype.ext
    apply hBC.pb.hom_ext
    · exact (hF S (powCharRingHom S p f hp hpS) ⟨u, hu⟩ (fun y => rfl)).trans
        (hF₀ S (powCharRingHom S p f hp hpS) ⟨u, hu⟩ (fun y => rfl)).symm
    · rw [(Pt.res X' u hu F.1).2, (Pt.res X' u hu F₀.1).2]
  subst e
  exact exists_verschiebung_of_isFrobenius T p f g σ X X' gA hp hpT hσ hBC F h1 hF
end FrobeniusSymmetricTensors
end UnitaryShimuraModels
end
end
section
noncomputable section
namespace UnitaryShimuraModels

theorem frob_holds : Frob := FiniteSubgroupOrder.Frob_of isogOf_holds FrobeniusSymmetricTensors.frobV_holds FrobeniusSymmetricTensors.frobeniusPullbackPower_holds
end UnitaryShimuraModels
end
end
