import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.ChainDecomposition.Main
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.StageFunctors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageLimitDictionary
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.EF ArtinAllFields.CyclicPatchedModules Topology
open scoped Classical Pointwise

section Free
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R F : Type} [CommRing R] [AddCommGroup F] [Module R F]

theorem mem_indTriv (H : Subgroup G) (ho : IsOpen (H : Set G)) (φ : G ⧸ H →₀ F) :
    (fun g : G => φ (g : G ⧸ H)) ∈ indSub {b : G × Unit × R | b.1 ∈ H ∧ b.2.2 = 1} (Rep.trivial R Unit F) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b1, u, b3⟩ ⟨hb1, rfl⟩ g
    have e : ((g * b1 : G) : G ⧸ H) = (g : G ⧸ H) := QuotientGroup.eq.2 (by simpa using hb1)
    simp [e]
  · have hq : ∀ q : G ⧸ H, ∀ᶠ x in 𝓝 (1 : G), x • q = q := fun q => by
      induction q using QuotientGroup.induction_on with
      | H g =>
        have t : Filter.Tendsto (fun x => g⁻¹ * x * g) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
        filter_upwards [t.eventually (ho.mem_nhds H.one_mem)] with x hx
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
        have := H.inv_mem hx
        simpa [mul_assoc] using this
    filter_upwards [(Filter.eventually_all_finset φ.support).2 fun q _ => hq q] with x hx g
    show φ ((x * g : G) : G ⧸ H) = φ (g : G ⧸ H)
    rw [show ((x * g : G) : G ⧸ H) = x • (g : G ⧸ H) from (MulAction.Quotient.smul_mk H x g).symm]
    by_cases m : (g : G ⧸ H) ∈ φ.support
    · rw [hx _ m]
    · rw [Finsupp.notMem_support_iff.1 m]
      by_contra ne
      have m' := hx _ (Finsupp.mem_support_iff.2 ne)
      have : x • (g : G ⧸ H) = (g : G ⧸ H) := smul_left_cancel x m'
      exact m (this ▸ Finsupp.mem_support_iff.2 ne)
  · refine ⟨((φ.support.image Quotient.out : Finset G) : Set G), (Finset.finite_toSet _).isCompact, fun g hg => ?_⟩
    by_contra ne
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g
    refine hg (h, (), 1) ⟨h.2, rfl⟩ ?_
    simp only [Finset.coe_image]
    exact ⟨_, Finsupp.mem_support_iff.2 ne, e⟩

def toIndTriv (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    (G ⧸ H →₀ F) →ₗ[R] indSub {b : G × Unit × R | b.1 ∈ H ∧ b.2.2 = 1} (Rep.trivial R Unit F) where
  toFun φ := ⟨fun g => φ (g : G ⧸ H), mem_indTriv H ho φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toIndTriv_bijective (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    Function.Bijective (toIndTriv (R := R) (F := F) H ho) := by
  refine ⟨fun φ ψ e => Finsupp.ext fun q => ?_, fun f => ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H g => exact congrFun (congrArg Subtype.val e) g
  obtain ⟨a, -, C, k, e⟩ := f.2
  have ra (g : G) (h : G) (hh : h ∈ H) : f.1 (g * h) = f.1 g := by simpa using a (h, (), 1) ⟨hh, rfl⟩ g
  obtain ⟨t, ht⟩ := k.elim_finite_subcover (fun c : G => c • (H : Set G)) (fun c => ho.smul c)
    (fun c hc => Set.mem_iUnion.2 ⟨c, ⟨1, H.one_mem, mul_one c⟩⟩)
  let φ : G ⧸ H →₀ F := Finsupp.onFinset (t.image (QuotientGroup.mk : G → G ⧸ H)) (fun q => f.1 q.out) (by
    intro q hq
    by_contra nm
    refine hq (e _ fun b hb m => nm ?_)
    obtain ⟨i, hi, hm⟩ := Set.mem_iUnion₂.1 (ht m)
    obtain ⟨h', hh', he⟩ := hm
    refine Finset.mem_image.2 ⟨i, hi, ?_⟩
    rw [← QuotientGroup.out_eq' q]
    refine QuotientGroup.eq.2 ?_
    have hb1 : b.1 ∈ H := hb.1
    have he' : i * h' = q.out * b.1 := he
    have : q.out = i * h' * b.1⁻¹ := by rw [he']; group
    rw [this]
    simpa [mul_assoc] using H.mul_mem hh' (H.inv_mem hb1))
  refine ⟨φ, Subtype.ext (funext fun g => ?_)⟩
  show f.1 (g : G ⧸ H).out = f.1 g
  obtain ⟨h, e'⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [e']
  exact ra g h h.2

theorem free_indTriv [Module.Free R F] (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    Module.Free R (indSub {b : G × Unit × R | b.1 ∈ H ∧ b.2.2 = 1} (Rep.trivial R Unit F)) :=
  Module.Free.of_equiv (LinearEquiv.ofBijective (toIndTriv H ho) (toIndTriv_bijective H ho))
end Free

section Basic
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (S : Set (ArtinSoluble.Z.K.Pl K))
  {B : Blk n M K} (𝔫 : NeatLevel p B)

def tq : Subgroup (Fin n → (ArtinSoluble.Z.K.Af K)ˣ) where
  carrier := {t | ∃ u : Fin n → (ArtinSoluble.Z.K.Af K)ˣ, (fun i : Fin n => ArtinAllFields.Cx.part {v ∈ S | ¬ B.Has v i} (t i)) = u ^ 𝔫.Q}
  mul_mem' := by
    rintro a b ⟨u, hu⟩ ⟨w, hw⟩
    refine ⟨u * w, funext fun i => ?_⟩
    have e1 := congrFun hu i
    have e2 := congrFun hw i
    simp only [Pi.mul_apply, map_mul, Pi.pow_apply] at e1 e2 ⊢
    rw [e1, e2, mul_pow]
  one_mem' := ⟨1, funext fun i => by simp⟩
  inv_mem' := by
    rintro a ⟨u, hu⟩
    refine ⟨u⁻¹, funext fun i => ?_⟩
    have e1 := congrFun hu i
    simp only [Pi.inv_apply, map_inv, Pi.pow_apply] at e1 ⊢
    rw [e1, inv_pow]

def setSub : Subgroup (GroupTimesTorus n M K) := (𝔫.𝕂.comap (ArtinAllFields.Cx.part B.V)).prod (tq S 𝔫)

omit [Fact p.Prime] in
theorem mem_setSub (a : GroupTimesTorus n M K) : a ∈ setSub S 𝔫 ↔ a ∈ 𝔫.set S := Iff.rfl

theorem eventually_mem_torusPowers_of_finite (fin : S.Finite) : ∀ᶠ x : GroupTimesTorus n M K in 𝓝 1, x.2 ∈ tq S 𝔫 := by
  obtain ⟨e, he⟩ := 𝔫.pow
  have : NeZero 𝔫.Q := ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h (i : Fin n) : ∀ᶠ x : GroupTimesTorus n M K in 𝓝 1, ∃ y : (ArtinSoluble.Z.K.Af K)ˣ, y ^ 𝔫.Q = ArtinAllFields.Cx.part {v ∈ S | ¬ B.Has v i} (x.2 i) :=
    (((continuous_apply i).comp continuous_snd).tendsto' (1 : GroupTimesTorus n M K) 1 rfl).eventually
      (ArtinAllFields.EF.Sh.FixedFieldPlaces.pows_nhds (fin.subset fun v hv => hv.1) 𝔫.Q)
  filter_upwards [Filter.eventually_all.2 h] with x hx
  choose y hy using hx
  exact ⟨y, funext fun i => (hy i).symm⟩

theorem isOpen_setSub (fin : S.Finite) : IsOpen (setSub S 𝔫 : Set (GroupTimesTorus n M K)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : ∀ᶠ x : GroupTimesTorus n M K in 𝓝 1, ArtinAllFields.Cx.part B.V x.1 ∈ 𝔫.𝕂 :=
    (continuous_fst.tendsto' (1 : GroupTimesTorus n M K) 1 rfl).eventually (𝔫.co.isOpen.mem_nhds (by simp [𝔫.𝕂.one_mem]))
  filter_upwards [h1, eventually_mem_torusPowers_of_finite S 𝔫 fin] with x a b
  exact ⟨a, b⟩

theorem free_basic (fin : S.Finite) (F : Type) [AddCommGroup F] [Module R F] [Module.Free R F] :
    Module.Free R (𝔫.basic R S F) :=
  free_indTriv (R := R) (F := F) (setSub S 𝔫) (isOpen_setSub S 𝔫 fin)

omit [Fact p.Prime] in
theorem cut_mul (a b : GroupTimesTorus n M K) : cut S B (a * b) = cut S B a * cut S B b :=
  Prod.ext (map_mul _ _ _) (funext fun _ => map_mul _ _ _)

omit [Fact p.Prime] in
theorem cut_inv (a : GroupTimesTorus n M K) : cut S B a⁻¹ = (cut S B a)⁻¹ :=
  Prod.ext (map_inv _ _) (funext fun _ => map_inv _ _)

omit [Fact p.Prime] in
theorem cut_cut (a : GroupTimesTorus n M K) : cut S B (cut S B a) = cut S B a := by
  simp only [cut, ArtinAllFields.Cx.part_part, Set.inter_self]

omit [Fact p.Prime] in
theorem isLevel_basicTest (F : Type) [AddCommGroup F] [Module R F] : IsSmoothOfLevel S B (𝔫.basic R S F) := by
  refine ⟨fun f => ?_, fun a => ?_⟩
  · obtain ⟨-, h2, -⟩ := f.2
    filter_upwards [(continuous_inv.tendsto' (1 : GroupTimesTorus n M K) 1 inv_one).eventually h2] with g hg
    exact Subtype.ext (funext fun y => hg y)
  · refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
    have h1 : ∀ z ∈ 𝔫.set S, ∀ g, f.1 (g * z) = f.1 g := fun z hz g => by simpa using f.2.1 (z, (), 1) ⟨hz, rfl⟩ g
    show f.1 ((cut S B a)⁻¹ * g) = f.1 (a⁻¹ * g)
    set z := g⁻¹ * cut S B a * a⁻¹ * g
    have hz : cut S B z = 1 := by
      simp only [z, cut_mul, cut_inv, cut_cut]; group
    have e : a⁻¹ * g = (cut S B a)⁻¹ * g * z := by simp only [z]; group
    have hzs : z ∈ 𝔫.set S := by
      refine ⟨?_, 1, ?_⟩
      · rw [show (cut S B z).1 = 1 from congrArg Prod.fst hz]
        exact 𝔫.𝕂.one_mem
      · rw [show (cut S B z).2 = 1 from congrArg Prod.snd hz, one_pow]
    rw [e, h1 z hzs]

omit [Fact p.Prime] in
theorem isLevel_of_rep_iso {V W : Rep.{0} R (GroupTimesTorus n M K)} (e : V ≅ W) (h : IsSmoothOfLevel S B W) : IsSmoothOfLevel S B V := by
  have k : ∀ v, e.inv.hom (e.hom.hom v) = v := fun v => by simp
  refine ⟨fun v => ?_, fun a => ?_⟩
  · filter_upwards [h.smooth (e.hom.hom v)] with g hg
    rw [← k (V.ρ g v), Rep.hom_comm_apply, hg, k]
  · refine LinearMap.ext fun v => ?_
    have inj : Function.Injective e.hom.hom := fun x y hxy => by rw [← k x, hxy, k]
    apply inj
    rw [Rep.hom_comm_apply, Rep.hom_comm_apply, h.at_ a]

omit [Fact p.Prime] in
theorem isLevel_of_isBasicTest (V : Rep.{0} R (GroupTimesTorus n M K)) (hV : 𝔫.IsBasic S V) : IsSmoothOfLevel S B V := by
  obtain ⟨ι, ⟨e⟩⟩ := hV
  exact isLevel_of_rep_iso S e (isLevel_basicTest S 𝔫 _)

theorem basic_free (fin : S.Finite) (V : Rep.{0} R (GroupTimesTorus n M K)) (hV : 𝔫.IsBasic S V) : Module.Free R V := by
  obtain ⟨ι, ⟨e⟩⟩ := hV
  have k : ∀ v, e.inv.hom (e.hom.hom v) = v := fun v => by simp
  have k' : ∀ w, e.hom.hom (e.inv.hom w) = w := fun w => by simp
  have := free_basic S 𝔫 fin (R := R) (ι →₀ R)
  exact Module.Free.of_equiv (LinearEquiv.ofLinearMap e.inv.hom.toLinearMap e.hom.hom.toLinearMap
    (LinearMap.ext fun v => k v) (LinearMap.ext fun w => k' w))
end Basic

theorem split_stage {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [IsSt p R]
    (X : ArtinAllFields.Cx.Side p K) (S : Set (ArtinSoluble.Z.K.Pl K)) {B : Blk n M K} (𝔫 : NeatLevel p B) (δ : Fin (n + 1) → (ArtinSoluble.Z.K.Af K)ˣ →* Rˣ)
    (V : Rep.{0} R (GroupTimesTorus n M K)) (hV : 𝔫.IsBasic S V) (h : ArtinAllFields.Cx.IsChar p S δ) :
    ArtinAllFields.CyclicPatchedModules.IsSplit ((kerι (highChainRestriction X S B δ)).app V) ((highChainRestriction X S B δ).app V) := by
  have high := ArtinAllFieldsProofs.CoefficientDirectSum.isRel_tor (X := X) (B := B) (C := ⟨B.V, B.o, fun v => (B.le v).trans n.le_succ⟩) (ι := Fin.castSucc)
    h.lev.finite h.nil h.smooth (𝔫.wild.trans h.lev.2)
  have lv := isLevel_of_isBasicTest S 𝔫 V hV
  have fr := basic_free S 𝔫 h.lev.finite V hV
  refine PatchedFunctors.isSplit_of fun k => .of Subtype.val_injective (LinearMap.exact_subtype_ker_map _) ?_
  have su : Function.Surjective (((highChainRestriction X S B δ).app V).f k).hom := PatchedFunctors.res_surjective X _ (allow_le X S (Set.subset_univ _)) V k
  obtain ⟨_, b, -⟩ := ArtinAllFieldsProofs.CoefficientDirectSum.isSum_chains high (X.allow S (Face.types n 1 {true})) k
  have fT : Module.Free R (((highChainFunctor X S B δ {true}).obj V).X k) := Module.Free.of_equiv (b V lv).symm
  have pT : Module.Projective R (((highChainFunctor X S B δ {true}).obj V).X k) := Module.Projective.of_free
  exact Module.projective_lifting_property _ _ su

end ArtinAllFieldsProofs.StageLimitDictionary
