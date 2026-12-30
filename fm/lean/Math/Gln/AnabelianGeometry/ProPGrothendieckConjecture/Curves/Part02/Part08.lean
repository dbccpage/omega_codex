import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (x : T.KK)
def c4P (σ : RingAut T.KK) (g : padicAbsGaloisGroup p) : Prop := (∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) ∧ σ x = x ∧ (∀ q a, σ (T.af q a) = T.af q (σ a)) ∧ ∀ a, v a ≤ 1 → v (σ a - a) < 1
variable {T v x} {W : ValuationSubring T.KK} (w : IsSpecialFibrePoint₂ p v W) {σ : RingAut T.KK} {g : padicAbsGaloisGroup p}
include w
theorem c4_rw (h : c4P T v x σ g) : (∀ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W, σ a ∈ ModelLocalRing (fx (Qb p) T.af ⊤) x W) ∧ (∀ a ∈ DiscRegularFunctions₂ T x W, σ a ∈ DiscRegularFunctions₂ T x W) ∧ ∀ a, W.valuation a < 1 → W.valuation (σ a) < 1 := by
  have l := c4_lr (L := fx (Qb p) T.af ⊤) w σ.toRingHom g h.1 h.2.1 (fun a m => (tower_mem_fixedField_top_iff T _).2 fun q => (h.2.2.1 q a).symm.trans (congrArg σ ((tower_mem_fixedField_top_iff T _).1 m q))) h.2.2.2
  refine ⟨l, fun a ⟨c, c0, m⟩ => ⟨g c, by simpa using c0, ?_⟩, fun a m => ?_⟩
  · rw [Algebra.smul_def, ← h.1, ← map_mul, ← Algebra.smul_def]
    exact c4_int σ.toRingHom l m
  · simpa using W.valuation.map_add_lt (valuation_lt_one_of_abv_lt_one w (h.2.2.2 a (w.1 a ((W.valuation_le_one_iff a).1 m.le)))) m
theorem keepsDiscAndPoints_of_self_and_inv (h : c4P T v x σ g) (h' : c4P T v x σ⁻¹ g⁻¹) : KeepsDiscAndPoints T v x W σ := by
  obtain ⟨l1, l2, l3⟩ := c4_rw w h'
  refine ⟨Set.ext fun a => ⟨?_, fun m => ⟨_, l2 a m, σ.apply_symm_apply a⟩⟩, fun z ⟨⟨z1, z2, z3⟩, z4⟩ => ⟨fun a => g • z (σ⁻¹ a), ⟨⟨fun c => ?_, fun a m b n => ?_, fun a m n => ?_⟩, fun a m f n => ?_⟩,
    g, h.1, fun a _ => congrArg (g • z ·) (σ.symm_apply_apply a)⟩⟩
  · rintro ⟨a, m, rfl⟩
    exact (c4_rw w h).2.1 a m
  · simp only [h'.1, z1, padicAbsGalois_smul_coe]
    exact congrArg _ (g.apply_symm_apply c)
  · simp only [map_add, map_mul, z2 _ (l2 a m) _ (l2 b n)]
    exact ⟨map_add (galoisExtendCompletion g) _ _, map_mul (galoisExtendCompletion g) _ _⟩
  · exact (norm_padicAbsGalois_smul _ _).trans_lt (z3 _ (l1 a m) (l3 a n))
  · exact (norm_padicAbsGalois_smul _ _).trans_lt (z4 _ (l2 a m) (fun d k => (h'.2.2.1 d a).symm.trans (congrArg _ (f d k))) (l3 a n))
end
theorem c4_op {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {N : Subfield F} [IsGalois N F] {B₀ : Finset F} (hN : N = Subfield.closure (B₀ ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c)))
    {A : Set F} (fA : A.Finite) (b : (F ≃ₐ[N] F) →* padicAbsGaloisGroup p) (bc : Continuous b) (hb : ∀ γ z, algebraMap _ F (b γ z) = γ (algebraMap _ F z)) :
    ∃ K' : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K' ∧ K'.fixingSubgroup ≤ (adjoin N A).fixingSubgroup.map b := by
  have cA := InfiniteGalois.fixingSubgroup_isClosed (adjoin N A)
  let _ : Algebra ℚ_[p] F := ((algebraMap (Qb p) F).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨K', -, _, k⟩ := NumberFieldCase₂.W.exists_finiteDimensional_algebraic_subfield_of_fg (fg_adjoin_of_finite (F := ℚ_[p]) (B₀.finite_toSet.union fA))
  obtain ⟨J, hJ⟩ : ∃ J : Qb p →ₐ[ℚ_[p]] F, ∀ z, J z = algebraMap _ F z := ⟨IsScalarTower.toAlgHom ℚ_[p] (Qb p) F, fun _ => rfl⟩
  have l1 : N ≤ (adjoin ℚ_[p] ((B₀ : Set F) ∪ A)).toSubfield := by
    rw [hN, Subfield.closure_le]
    rintro _ (m | ⟨c, rfl⟩)
    · exact subset_adjoin ℚ_[p] _ (.inl m)
    · exact IntermediateField.algebraMap_mem (adjoin ℚ_[p] ((B₀ : Set F) ∪ A)) c
  have l2 : ∀ a ∈ adjoin N A, a ∈ adjoin ℚ_[p] ((B₀ : Set F) ∪ A) := fun a m => by
    induction m using adjoin_induction with
    | mem a m => exact subset_adjoin ℚ_[p] _ (.inr m)
    | algebraMap c => exact l1 c.2
    | add _ _ _ _ s t => exact add_mem s t
    | inv _ _ s => exact inv_mem s
    | mul _ _ _ _ s t => exact mul_mem s t
  have l3 : fixedField ((adjoin N A).fixingSubgroup.map b) ≤ K'.comap J := fun z m => by
    refine k (J z) (l2 _ ?_) ((Algebra.IsAlgebraic.isAlgebraic z).algHom J)
    rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin N A), mem_fixedField_iff]
    intro s o
    rw [hJ, ← hb, (mem_fixedField_iff _ _).1 m _ ⟨s, o, rfl⟩]
  have l4 := InfiniteGalois.fixingSubgroup_fixedField ⟨(adjoin N A).fixingSubgroup.map b, (cA.isCompact.image bc).isClosed⟩
  let f : K'.comap J →ₗ[ℚ_[p]] K' := ⟨⟨fun z => ⟨J z, z.2⟩, fun y z => Subtype.ext (map_add J y.1 z.1)⟩, fun c z => Subtype.ext (map_smul J c z.1)⟩
  exact ⟨K'.comap J, .of_injective f fun y z e => Subtype.ext (J.injective (congrArg Subtype.val e)), (fixingSubgroup_le l3).trans l4.le⟩
theorem c4_ad {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} (h : v a < 1) (k : v b < 1) : v (a - b) < 1 := by
  rw [sub_eq_add_neg]; exact (na _ _).trans_lt (max_lt h (by simpa using k))
theorem c4_in {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} (na : IsNonarchimedean v) (qv : ∀ d a, v (T.af d a) = v a)
    (zf : ∀ f, (∀ q, f * q * f⁻¹ * q⁻¹ ∈ AuxiliaryGroupSubset T v) → f ∈ AuxiliaryGroupSubset T v) {N : Subfield T.KK} [IsGalois N T.KK] (NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤) (δ : T.KK ≃ₐ[N] T.KK)
    (cm : ∀ q a, δ (T.af q a) = T.af q (δ a)) (h : ∀ a ∈ fx (Qb p) T.af ⊤, v a ≤ 1 → v (δ a - a) < 1) (a : T.KK) (o : v a ≤ 1) : v (δ a - a) < 1 := by
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift (abvValuationSubring v na) ((fx (Qb p) T.af ⊤).toSubfield.toIntermediateField fun a : N => NL a a.2) δ fun a o k => (abvValuationSubring_valuation_lt_one_iff na _).2 (h a o k)
  obtain ⟨c, -, d⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 (τ⁻¹ * δ).toRingEquiv fun a o => τ.symm_apply_eq.2 (t2 a o).symm
  have k : ∀ a, v a ≤ 1 → v (δ a - T.af c a) < 1 := fun a o => by
    have := (abvValuationSubring_valuation_lt_one_iff na _).1 (t1 (T.af c a) ((qv c a).trans_le o))
    rwa [show τ (T.af c a) = δ a by rw [← d]; exact τ.apply_symm_apply _] at this
  have := zf c fun q a o => by
    obtain ⟨a, rfl⟩ := (T.af (q * c)).surjective a
    rw [qv] at o
    have := c4_ad na ((qv q _).trans_lt (k a o)) (k (T.af q a) ((qv q a).trans_le o))
    rw [← RingAut.mul_apply, ← map_mul, show c * q * c⁻¹ * q⁻¹ * (q * c) = c * q by group, map_mul, map_mul, RingAut.mul_apply, RingAut.mul_apply]
    rwa [map_sub (T.af q), cm, sub_sub_sub_cancel_left] at this
  have := c4_ad na (k a o) ((v.map_sub _ _).trans_lt (this a o))
  rwa [sub_sub_sub_cancel_right] at this
theorem c4_main (zf : CentreFreeModInertia) : C4 := by
  intro p hp Y T v D x fu na vc xm dx ζ O gd qv _ N B S K₀ ⟨⟨B₀, hN⟩, hL, nm⟩ oy pt fd
  classical
  have H : dsC v D (fx (Qb p) T.af ⊤) x := ((both_charts_of_good_reduction F.s0_holds p Y T v D x fu na vc xm dx ⊤ gd).2 x (.inl rfl)).1
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have NL : ∀ a ∈ N, a ∈ fx (Qb p) T.af ⊤ := fun a m => hL ▸ subset_adjoin _ _ m
  obtain ⟨i, hi⟩ : ∃ i : Y.Q →* (T.KK ≃ₐ[N] T.KK), ∀ q a, i q a = T.af q a :=
    ⟨.mk' (fun q => .ofRingEquiv (f := T.af q) fun a => (tower_mem_fixedField_top_iff T _).1 (NL a a.2) q) fun q r => AlgEquiv.ext fun a => (DFunLike.congr_fun (map_mul T.af q r) a :), fun _ _ => rfl⟩
  obtain ⟨b, bc, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))⟩, rfl⟩
  have rk : ∀ σ : T.KK ≃ₐ[N] T.KK, (∀ a ∈ fx (Qb p) T.af ⊤, σ a = a) → σ ∈ i.range := fun σ h => by
    obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 σ.toRingEquiv h
    exact ⟨c, AlgEquiv.ext fun a => (hi c a).trans (DFunLike.congr_fun e a).symm⟩
  have : i.range.Normal := by
    rw [show i.range = b.ker from le_antisymm ?_ fun σ h => rk σ fun a m => ?_]
    · infer_instance
    · rintro _ ⟨q, rfl⟩
      exact AlgEquiv.ext fun c => (algebraMap (Qb p) T.KK).injective ((hb _ c).trans ((hi _ _).trans (T.lin.1 q c)))
    rw [← hL] at m
    induction m using adjoin_induction with
    | mem a m => exact σ.commutes ⟨a, m⟩
    | algebraMap c => rw [← hb, show b σ = 1 from h]; rfl
    | add _ _ _ _ s t => rw [map_add, s, t]
    | inv _ _ s => rw [map_inv₀, s]
    | mul _ _ _ _ s t => rw [map_mul, s, t]
  obtain ⟨U, u1, u2⟩ := c4_grp Y i (RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ i fun t z => by simpa only [hi] using (isLocallyConstant_orbit_map₂ T.lin.2 z).eventually_eq t)
    (fun q r e => T.inj (RingEquiv.ext fun a => by rw [← hi, e, hi])) this
  obtain ⟨S₂, u1⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 u1
  obtain ⟨S₁, f1, s1⟩ := c4_res H
  obtain ⟨A, fA, a1, a2, a3, a4⟩ : ∃ A : Set T.KK, A.Finite ∧ x ∈ A ∧ ↑B ⊆ A ∧ S₁ ⊆ A ∧ ↑S₂ ⊆ A := ⟨insert x (B ∪ (S₁ ∪ S₂)), (B.finite_toSet.union (f1.union S₂.finite_toSet)).insert x,
    .inl rfl, fun _ m => .inr (.inl m), fun _ m => .inr (.inr (.inl m)), fun _ m => .inr (.inr (.inr m))⟩
  have fA' : ∀ σ ∈ (adjoin N A).fixingSubgroup, ∀ a ∈ A, σ a = a := fun σ m a k => m ⟨a, subset_adjoin _ _ k⟩
  have cA := InfiniteGalois.fixingSubgroup_isClosed (adjoin N A)
  obtain ⟨K', _, k1⟩ := c4_op hN fA b bc hb
  obtain ⟨K₁, l, e, ro⟩ := exists_localFieldPairCondition Y.odd (K₀ ⊔ K')
  refine ⟨K₁, le_sup_left.trans l, e, fun n => ?_⟩
  obtain ⟨K, ϖ, ro⟩ := ro n
  obtain ⟨H₁, h1⟩ : ∃ H₁, H₁ = (adjoin N A).fixingSubgroup ⊓ K.fixingSubgroup.comap b := ⟨_, rfl⟩
  have lf : ∀ g, ∃ γ ∈ H₁, b γ = MeasureValuedCocycles.rs K g := fun g => by
    have m := (K.fixingSubgroupEquiv.symm g).2
    obtain ⟨γ, c, d⟩ := k1 (fixingSubgroup_le (le_sup_right.trans (l.trans ro.1)) m)
    exact ⟨γ, h1 ▸ ⟨c, show b γ ∈ _ from d ▸ m⟩, d⟩
  have dn : ∀ γ ∈ H₁, ∃ g, b γ = MeasureValuedCocycles.rs K g := fun γ m => ⟨K.fixingSubgroupEquiv ⟨_, (h1.le m).2⟩, rfl⟩
  let Z := (H₁ ⊓ Subgroup.centralizer (i.range : Set _)).map (MulSemiringAction.toRingAut (T.KK ≃ₐ[N] T.KK) T.KK)
  choose r hr using fun σ : Z => show ∃ g : Qb p ≃ₐ[K] Qb p, ∀ c, σ.1 (algebraMap _ _ c) = algebraMap _ _ (g c) by
    obtain ⟨_, δ, m, rfl⟩ := σ
    obtain ⟨g, d⟩ := dn δ m.1
    exact ⟨g, fun c => (hb δ c).symm.trans (by rw [d]; rfl)⟩
  have ij := (algebraMap (Qb p) T.KK).injective
  let ρ : Z →* (Qb p ≃ₐ[K] Qb p) := .mk' r fun s t => AlgEquiv.ext fun c => ij (by rw [← hr, AlgEquiv.mul_apply, ← hr, ← hr]; rfl)
  have mr : ∀ g, g ∈ ρ.range ↔ ∃ δ ∈ H₁ ⊓ Subgroup.centralizer (i.range : Set _), b δ = MeasureValuedCocycles.rs K g := fun g => ⟨by
    rintro ⟨⟨_, δ, m, rfl⟩, rfl⟩
    exact ⟨δ, m, AlgEquiv.ext fun c => ij ((hb δ c).trans (hr ⟨_, δ, m, rfl⟩ c))⟩, fun ⟨δ, m, d⟩ => ⟨⟨_, δ, m, rfl⟩, AlgEquiv.ext fun c => ij ((hr _ c).symm.trans ((hb δ c).symm.trans (by rw [d]; rfl)))⟩⟩
  have nr : ρ.range.Normal := ⟨fun s m g => by
    obtain ⟨δ, m, d⟩ := (mr s).1 m
    obtain ⟨γ, c, k⟩ := lf g
    exact (mr _).2 ⟨γ * δ * γ⁻¹, ⟨H₁.mul_mem (H₁.mul_mem c m.1) (H₁.inv_mem c), Subgroup.Normal.conj_mem inferInstance _ m.2 γ⟩, by simp only [map_mul, map_inv, d, k]⟩⟩
  have ie : ∀ δ ∈ H₁, ∀ c : Qb p, ‖c‖ ≤ 1 → v (δ (algebraMap _ _ c) - algebraMap _ _ c) < 1 := fun δ m c o => by
    obtain ⟨g, d⟩ := dn δ m
    rw [← hb, ← map_sub, vc, d]
    exact c2_res ro.2.1.2.2.1 g o
  have P : ∀ δ ∈ H₁ ⊓ Subgroup.centralizer (i.range : Set _), c4P T v x δ.toRingEquiv (b δ) := fun δ m => by
    have cm : ∀ q a, δ (T.af q a) = T.af q (δ a) := fun q a => by
      rw [← hi, ← hi]; exact (DFunLike.congr_fun (m.2 _ ⟨q, rfl⟩) a).symm
    have fx' := fA' δ (h1.le m.1).1
    exact ⟨fun c => (hb δ c).symm, fx' x a1, cm, c4_in na qv (zf p Y T v D x fu na vc xm dx oy) NL δ cm (s1 δ.toRingEquiv.toRingHom (fun a k => fx' a (a3 k)) (ie δ m.1))⟩
  refine ⟨K, ϖ, Z, ρ, ro, ⟨nr, fun V => ?_⟩, ?_⟩
  · have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono (le_sup_right (a := ρ.range)) V.isOpen)
    refine IsPGroup.iff_card.1 fun g => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    obtain ⟨γ, c, d⟩ := lf g
    obtain ⟨O', o1, o2⟩ := ((RestrictedRamification.continuous_algEquiv_of_eventually_eq₂ (MeasureValuedCocycles.rs K) fun t y => RestrictedRamification.eventually_algEquiv_apply_eq₃ t y).isClosedEmbedding fun a b t => AlgEquiv.ext fun y => (DFunLike.congr_fun t y :)).isEmbedding.isOpen_iff.1 V.isOpen
    obtain ⟨k, δ, d1, d2, d3⟩ := u2 γ (u1 γ fun a m => fA' γ (h1.le c).1 a (a4 m)) H₁ (h1 ▸ cA.inter ((InfiniteGalois.fixingSubgroup_isClosed K).preimage bc)) c _
      ((o1.preimage bc).mem_nhds (show b 1 ∈ O' by rw [map_one, ← map_one (MeasureValuedCocycles.rs K)]; exact o2.ge (one_mem V)))
    obtain ⟨s, t⟩ := dn δ d1
    refine ⟨k, (QuotientGroup.eq_one_iff (g ^ p ^ k)).2 ?_⟩
    rw [← mul_inv_cancel_left s (g ^ p ^ k)]
    refine Subgroup.mul_mem_sup ((mr s).2 ⟨δ, ⟨d1, d2⟩, t⟩) (o2.le (show MeasureValuedCocycles.rs K _ ∈ O' from ?_))
    simpa only [Set.mem_preimage, map_mul, map_inv, map_pow, d, t] using d3
  rintro ⟨_, δ, m, rfl⟩
  have q1 := P δ m
  have q2 := P _ (inv_mem m)
  rw [map_inv] at q2
  have lt : ∀ {σ g a}, c4P T v x σ g → v a < 1 → v (σ a) < 1 := fun {σ g a} h o => (congrArg v (by ring : σ a = σ a - a - -a)).trans_lt (c4_ad na (h.2.2.2 a o.le) ((v.map_neg a).trans_lt o))
  refine ⟨⟨fun a o => δ.commutes ⟨a, o⟩, fun q => RingEquiv.ext (q1.2.2.1 q), a5_iso δ.toRingEquiv.toRingHom (c := p) (Nat.cast_ne_zero.2 hp.out.ne_zero) H.p1 (map_natCast _ p) fun a => ⟨fun o => ?_, lt q1⟩⟩,
    ie δ m.1, fun a o => fA' δ (h1.le m.1).1 a (a2 o), fun W o => keepsDiscAndPoints_of_self_and_inv (pt W o) q1 q2, hr ⟨_, δ, m, rfl⟩⟩
  exact (congrArg v (δ.symm_apply_apply a).symm).trans_lt (lt q2 o)
theorem c4_of (_ : FreeSubPadicVarietyExtension) (_ : TowerFrameLemma) (_ : G.A1) (_ : DiscPointsLemma) (_ : O.SheetsOfOneRadius₂) (_ : PoleRemovalLemma) (_ : KummerRootsExist₂) (_ : DiscEquivariance) (zf : CentreFreeModInertia) : C4 := c4_main zf
end ProPGrothendieck.CurveTowers.C
