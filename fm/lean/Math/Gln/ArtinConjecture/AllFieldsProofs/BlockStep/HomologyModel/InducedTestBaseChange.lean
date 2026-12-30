import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.ScalarExtension
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactSection
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Patching
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open CategoryTheory Topology ArtinAllFields.EF.Sh
open scoped Classical Pointwise

theorem univ_of_basis {R R' M M' ι : Type} [CommRing R] [CommRing R'] {φ : R →+* R'} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] {f : M →ₛₗ[φ] M'} (b : Module.Basis ι R M) (b' : Module.Basis ι R' M')
    (h : ∀ k, f (b k) = b' k) : PatchedBaseChange.Univ f := by
  refine ⟨fun {N} _ _ g => ⟨b'.constr R' (fun k => g (b k)), fun v => ?_⟩, fun {N} _ _ g g' e v => ?_⟩
  · have : ((b'.constr R' fun k => g (b k)).comp f : M →ₛₗ[φ] N) = g :=
      b.ext fun k => by simp [h, Module.Basis.constr_basis]
    exact congrArg (fun F : M →ₛₗ[φ] N => F v) this
  · have : g = g' := b'.ext fun k => by rw [← h]; exact e (b k)
    rw [this]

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

theorem indTriv_basis (H : Subgroup G) (ho : IsOpen (H : Set G)) (R : Type) [CommRing R] :
    ∃ b : Module.Basis ((_ : G ⧸ H) × Unit) R (indSub {b : G × Unit × R | b.1 ∈ H ∧ b.2.2 = 1} (Rep.trivial R Unit (Unit →₀ R))),
      ∀ k g, (b k).1 g = (Finsupp.single k.1 (Finsupp.single k.2 (1 : R)) : G ⧸ H →₀ Unit →₀ R) (g : G ⧸ H) :=
  ⟨(Finsupp.basis fun _ => Finsupp.basisSingleOne).map (LinearEquiv.ofBijective (toIndTriv H ho) (toIndTriv_bijective H ho)),
    fun k g => by simp [Module.Basis.map_apply, Finsupp.coe_basis, Finsupp.coe_basisSingleOne]; rfl⟩
end Free

section Basic
variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (S : Set (ArtinSoluble.Z.K.Pl K))
  {B : Blk n M K} (𝔫 : ArtinAllFields.EF.BlockStep₂.NeatLevel p B)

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

def setSub : Subgroup (ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K) := (𝔫.𝕂.comap (ArtinAllFields.Cx.part B.V)).prod (tq S 𝔫)

theorem torusPowers_eventually_nhds_one (fin : S.Finite) : ∀ᶠ x : ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K in 𝓝 1, x.2 ∈ tq S 𝔫 := by
  obtain ⟨e, he⟩ := 𝔫.pow
  have : NeZero 𝔫.Q := ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h (i : Fin n) : ∀ᶠ x : ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K in 𝓝 1, ∃ y : (ArtinSoluble.Z.K.Af K)ˣ, y ^ 𝔫.Q = ArtinAllFields.Cx.part {v ∈ S | ¬ B.Has v i} (x.2 i) :=
    (((continuous_apply i).comp continuous_snd).tendsto' (1 : ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K) 1 rfl).eventually
      (ArtinAllFields.EF.Sh.FixedFieldPlaces.pows_nhds (fin.subset fun v hv => hv.1) 𝔫.Q)
  filter_upwards [Filter.eventually_all.2 h] with x hx
  choose y hy using hx
  exact ⟨y, funext fun i => (hy i).symm⟩

theorem isOpen_setSub (fin : S.Finite) : IsOpen (setSub S 𝔫 : Set (ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : ∀ᶠ x : ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K in 𝓝 1, ArtinAllFields.Cx.part B.V x.1 ∈ 𝔫.𝕂 :=
    (continuous_fst.tendsto' (1 : ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K) 1 rfl).eventually (𝔫.co.isOpen.mem_nhds (by simp [𝔫.𝕂.one_mem]))
  filter_upwards [h1, torusPowers_eventually_nhds_one S 𝔫 fin] with x a b
  exact ⟨a, b⟩

theorem basic_basis (fin : S.Finite) (R : Type) [CommRing R] :
    ∃ b : Module.Basis ((_ : ArtinAllFields.EF.BlockStep₂.GroupTimesTorus n M K ⧸ setSub S 𝔫) × Unit) R (𝔫.basic R S (Unit →₀ R)),
      ∀ k g, (b k).1 g = (Finsupp.single k.1 (Finsupp.single k.2 (1 : R)) : _ ⧸ setSub S 𝔫 →₀ Unit →₀ R) (g : _ ⧸ setSub S 𝔫) :=
  indTriv_basis (setSub S 𝔫) (isOpen_setSub S 𝔫 fin) R
end Basic


section Sec
open ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh.Par ArtinAllFields.EF.BlockStep₂ Function
variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem isSmooth_ind_obj {G H R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [CommRing R]
    (𝔅 : Set (G × H × R)) (V : Rep.{0} R H) : IsSmoothRep ((ind 𝔅).obj V) := fun f => by
  obtain ⟨-, c, -⟩ := f.2
  have t : Filter.Tendsto (fun x : G => x⁻¹) (𝓝 1) (𝓝 1) := continuous_inv.tendsto' (1 : G) 1 inv_one
  filter_upwards [t.eventually c] with x hx
  exact Subtype.ext (funext fun g => (indRho_apply 𝔅 V x f g).trans (hx g))

theorem lc_orbitG {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R] {V : Rep.{0} R G} (h : IsSmoothRep V) (w : V) :
    IsLocallyConstant (V.ρ · w) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  rw [← map_mul_left_nhds_one, Filter.eventually_map]; exact (h w).mono fun x e => by simp [e]

theorem lc_of_pow {R : Type} [CommRing R] {S : Set (Pl K)} (fin : S.Finite) (δ : (Af K)ˣ →* Rˣ) (m : ℕ) (h : δ ^ p ^ m = 1) :
    IsLocallyConstant (δ ∘ part S) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let f : (Af K)ˣ →* Rˣ := δ.comp (part S)
  have triv : ∀ᶠ x in 𝓝 (1 : (Af K)ˣ), f x = 1 := (ArtinAllFields.EF.Sh.FixedFieldPlaces.pows_nhds fin (p ^ m)).mono fun x ⟨y, hy⟩ => by
    show δ (part S x) = 1
    rw [← hy, map_pow, ← MonoidHom.pow_apply, h, MonoidHom.one_apply]
  show IsLocallyConstant f
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
  rw [← map_mul_left_nhds_one, Filter.eventually_map]
  exact triv.mono fun x hx => by rw [map_mul, hx, mul_one]

variable (X : Side p K) {S : Set (Pl K)} {B : Blk N M K}

theorem tor_rep (fin : S.Finite) (le : B.V ⊆ S) {R : Type} [CommRing R] [Algebra ℤ_[p] R] {δ : Fin N → (Af K)ˣ →* Rˣ}
    (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part S)) {V : Rep.{0} R (GroupTimesTorus N M K)} (h : IsSmoothRep V) :
    ∃ A : Representation R ((blockParabolicSubgroup₃ B).comap (part S)) V, (∀ w, IsLocallyConstant (A · w)) ∧
      (∀ b ∈ torRel X S δ B id, ∃ m, ∀ w, b.2.2 • V.ρ b.2.1 w = A ⟨b.1, m⟩ w) ∧
      ∀ b ∈ (blockParabolicSubgroup₃ B).comap (part S), ∃ x, (b, x) ∈ torRel X S δ B id := by
  replace fin := fin.subset le
  obtain ⟨π, τ, cπ, cτ, k⟩ := exists_proj X fin
  obtain ⟨χ, lc, e⟩ : ∃ χ : blockParabolicSubgroup₃ B →* Rˣ, IsLocallyConstant χ ∧ ∀ b, (X.wt S δ (τ b))⁻¹ * nu R X B (π b) = χ b :=
    ⟨((X.wt S δ).comp τ)⁻¹ * (nu R X B).comp π, ((wt_smooth X nil sm).comp_continuous cτ).inv.mul ((nu_smooth X fin nil).comp_continuous cπ),
      fun _ => rfl⟩
  let ρ' : blockParabolicSubgroup₃ B →* GroupTimesTorus N M K := MonoidHom.prod π τ
  have cρ : Continuous ρ' := cπ.prodMk cτ
  let A : Representation R (blockParabolicSubgroup₃ B) V := ⟨⟨fun b => (χ b).val • V.ρ (ρ' b), by simp⟩, by
    simp only [map_mul, Units.val_mul, smul_mul_smul_comm, implies_true]⟩
  refine ⟨A.comp ((part S).subgroupComap _), fun w => ?_, ?_, fun b m => ?_⟩
  · exact (lc.comp₂ ((lc_orbitG h w).comp_continuous cρ) fun r w => r.val • w).comp_continuous (f := (part S).subgroupComap (blockParabolicSubgroup₃ B))
      (((continuous_part S).comp continuous_subtype_val).subtype_mk _)
  · rintro ⟨b, ⟨g, t'⟩, r⟩ ⟨m1, t2, h2, e2⟩
    dsimp only at m1 h2 e2 ⊢
    subst e2
    obtain ⟨t, h, rfl⟩ := (mem_rel fin).1 m1
    obtain ⟨-, rfl⟩ := tri_unique h2 h
    have mm := tri_mem h
    obtain ⟨rfl, rfl⟩ := tri_unique h (k ⟨_, mm⟩)
    exact ⟨mm, fun w => by rw [e]; rfl⟩
  · exact ⟨((π ⟨_, m⟩, τ ⟨_, m⟩), ((X.wt S δ (τ ⟨_, m⟩))⁻¹ * nu R X B (π ⟨_, m⟩)).val),
      (mem_rel fin).2 ⟨_, k ⟨_, m⟩, rfl⟩, _, k ⟨_, m⟩, rfl⟩

theorem tor_sec (fin : S.Finite) (le : B.V ⊆ S) :
    ∃ (C : Set (GA K N)) (ι : Type) (e : ι → C → ℤ),
      (∀ (R W : Type) [CommRing R] [AddCommGroup W] [Module R W],
        ∃ E : (ι →₀ W) ≃ₗ[R] LocallyConstant C W, ∀ k w c, E (.single k w) c = e k c • w) ∧
      ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ), IsNilpotent (p : R) →
        (∀ i, IsLocallyConstant (δ i ∘ part S)) → ∀ (V : Rep.{0} R (GroupTimesTorus N M K)), IsSmoothRep V →
        ∀ 𝔅, 𝔅 = torRel X S δ B id → ∃ E : indSub 𝔅 V ≃ₗ[R] LocallyConstant C V, ∀ f c, E f c = f.1 c := by
  have cl : IsClosed ((blockParabolicSubgroup₃ B).comap (part S) : Set (GA K N)) := isClosed_parabolic.preimage (continuous_part S)
  obtain ⟨C, c, l, cpt, cc, lc, eq, mul, fix⟩ : ∃ (C : Set (GA K N)) (c : GA K N → C) (l : GA K N → (blockParabolicSubgroup₃ B).comap (part S)), IsCompact C ∧
      Continuous c ∧ Continuous l ∧ (∀ a, a * l a = c a) ∧ (∀ a h, h * l (a * h.1) = l a ∧ c (a * h.1) = c a) ∧ ∀ x : C, c x = x := by
    obtain ⟨σ, s⟩ := BorelIwasawa.tower.exists_sec cl
    refine ⟨σ '' cong 1 K N, fun a => ⟨σ a, let ⟨b, m, k⟩ := BorelIwasawa.iwasawa a; ⟨_, k, s.inv a b (borel_le_parabolic (BorelIwasawa.part_mem_borel m S))⟩⟩,
      fun a => ⟨_, s.mem a⟩⁻¹, isCompact_cong.image s.cont, s.cont.subtype_mk _, ((s.cont.inv.mul continuous_id).subtype_mk _).inv,
      by simp, fun a h => by simp [Subtype.ext_iff, s.inv a _ h.2, mul_assoc], ?_⟩
    rintro ⟨_, a, _, rfl⟩; exact Subtype.ext (by simpa using (s.inv (σ a) _ (s.mem a)).symm)
  have mem (a) : a * l a ∈ C := eq a ▸ (c a).2
  obtain ⟨ι, e, ind, -, hb⟩ := BorelIwasawa.tower.exists_basis (R := ℤ) (χ := 1) cl .one ∅ C
  refine ⟨C, ι, fun k c => e k c, fun R W _ _ _ => ?_, fun R _ _ δ nil sm V hV 𝔅 h𝔅 => ?_⟩
  · obtain ⟨E, k⟩ : ∃ E : (ι →₀ W) →ₗ[R] LocallyConstant C W, ∀ k w c, E (.single k w) c = e k c • w :=
      ⟨Finsupp.lsum R fun k => ⟨⟨fun w => ⟨_, ((ind k).lc.comp_continuous continuous_subtype_val).comp (· • w)⟩,
        fun _ _ => LocallyConstant.ext fun _ => smul_add ..⟩, fun r w => LocallyConstant.ext fun c => smul_comm (e k c) r w⟩,
        fun k w c => by rw [Finsupp.lsum_single]; rfl⟩
    have ap (x c) : E x c = ArtinAllFields.Cx.Ind.comb e x c := by
      induction x using Finsupp.induction_linear with
      | add x y a b => simp [a, b]
      | _ => simp [k]
    refine ⟨.ofBijective E ⟨(injective_iff_map_eq_zero E).2 fun x z => (hb W).1 x fun a m => by rw [← ap x ⟨a, m⟩, z]; rfl, fun φ => ?_⟩, k⟩
    obtain ⟨x, k⟩ := (hb W).2 (φ ∘ c) ⟨by simp only [comp, mul, MonoidHom.one_apply, one_smul, implies_true], φ.2.comp_continuous cc, C, cpt,
      fun a _ => ⟨_, mem a⟩⟩ (by simp)
    exact ⟨x, LocallyConstant.ext fun y => by rw [ap, k _ y.2, comp, fix]⟩
  subst h𝔅
  obtain ⟨A, smA, rel, ex⟩ := tor_rep X fin le nil sm hV
  have un {f f' : GA K N → V} (h : ∀ b ∈ torRel X S δ B id, ∀ a, b.2.2 • V.ρ b.2.1 (f (a * b.1)) = f a)
      (h' : ∀ b ∈ torRel X S δ B id, ∀ a, b.2.2 • V.ρ b.2.1 (f' (a * b.1)) = f' a) (e : ∀ a ∈ C, f a = f' a) (a) : f a = f' a := by
    obtain ⟨x, m⟩ := ex _ (l a).2
    rw [← h _ m, ← h' _ m, e _ (mem a)]
  let E : indSub (torRel X S δ B id) V →ₗ[R] LocallyConstant C V :=
    ⟨⟨fun f => ⟨_, (ArtinAllFields.Cx.Ind.lc_of_smooth f.2.2.1).comp_continuous continuous_subtype_val⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨.ofBijective E ⟨fun f f' e => Subtype.ext (funext (un f.2.1 f'.2.1 fun a m => LocallyConstant.congr_fun e ⟨a, m⟩)), fun φ => ?_⟩,
    fun _ _ => rfl⟩
  obtain ⟨f, lf, hf⟩ : ∃ f : GA K N → V, IsLocallyConstant f ∧ ∀ a, f a = A (l a) (φ (c a)) :=
    ⟨_, lc_apply (F := fun a w => A (l a) w) (fun w => (smA w).comp_continuous lc) (φ.2.comp_continuous cc), fun _ => rfl⟩
  have eqv : ∀ b ∈ torRel X S δ B id, ∀ a, b.2.2 • V.ρ b.2.1 (f (a * b.1)) = f a := fun b m a => by
    obtain ⟨m, e⟩ := rel b m
    rw [e, hf, hf, ← (mul a ⟨_, m⟩).1, (mul a ⟨_, m⟩).2, map_mul]; rfl
  have : ∀ᶠ x in 𝓝 1, ∀ a ∈ C, f (x * a) - f a = 0 := cpt.eventually_forall_of_forall_eventually fun a _ => by
    exact (((lf.comp_continuous continuous_mul).sub (lf.comp_continuous continuous_snd)).eventually_eq (1, a)).mono
      fun z hz => (show f (z.1 * z.2) - f z.2 = f (1 * a) - f a from hz).trans (by rw [one_mul, sub_self])
  refine ⟨⟨f, eqv, this.mono fun x e => un (fun b m a => by rw [← mul_assoc, eqv b m]) eqv fun a m => sub_eq_zero.1 (e a m), C, cpt,
    fun a n => (ex _ (l a).2).elim fun _ m => (n _ m (mem a)).elim⟩, LocallyConstant.ext fun x => (hf x).trans ?_⟩
  simp [fix, show l x = 1 by simpa [fix] using eq x]
end Sec

section Assemble
open ArtinAllFields.Cx ArtinAllFields.EF.BlockStep₂
variable {p : ℕ} [Fact p.Prime]

theorem univ_ind_basic {K R R' : Type} [Field K] [NumberField K] [CommRing R] [CommRing R'] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R']
    [IsSt p R] (X : Side p K) (S : Set (Pl K)) (lev : IsLev p S) {N M' : ℕ} {B : Blk N M' K} (hB : B.V ⊆ S) (𝔫 : NeatLevel p B)
    (ψ : R →+* R') (δ : Fin N → (Af K)ˣ →* Rˣ) (ord : ∀ k, ∃ m, δ k ^ p ^ m = 1)
    (w : 𝔫.basic R S (Unit →₀ R) →ₛₗ[ψ] 𝔫.basic R' S (Unit →₀ R'))
    (hw : ∀ h g, (w h).1 g = Finsupp.mapRange ψ ψ.map_zero (h.1 g))
    (F : indSub (torRel X S δ B id) (𝔫.basic R S (Unit →₀ R)) →ₛₗ[ψ]
      indSub ((fun b => (b.1, b.2.1, ψ b.2.2)) '' torRel X S δ B id) (𝔫.basic R' S (Unit →₀ R')))
    (hF : ∀ f g, (F f).1 g = w (f.1 g)) : PatchedBaseChange.Univ F := by
  have nil : IsNilpotent (p : R) := IsSt.nil
  have fin : S.Finite := lev.finite
  have sm : ∀ i, IsLocallyConstant (δ i ∘ part S) := fun i => let ⟨m, h⟩ := ord i; lc_of_pow fin (δ i) m h
  obtain ⟨C, ι, e, bas, sec⟩ := tor_sec X fin hB
  obtain ⟨E, hE⟩ := sec R δ nil sm (𝔫.basic R S (Unit →₀ R)) (isSmooth_ind_obj _ _) _ rfl
  let δ' : Fin N → (Af K)ˣ →* R'ˣ := fun i => (Units.map ψ.toMonoidHom).comp (δ i)
  have sm' : ∀ i, IsLocallyConstant (δ' i ∘ part S) := fun i => (sm i).comp (Units.map ψ.toMonoidHom)
  have nil' : IsNilpotent (p : R') := by simpa using nil.map ψ
  have eqS : (fun b => (b.1, b.2.1, ψ b.2.2)) '' torRel X S δ B id = torRel X S δ' B id :=
    (PatchedFunctors.torRel_map X S ψ nil δ B (fin.subset hB) id).symm
  obtain ⟨E', hE'⟩ := sec R' δ' nil' sm' (𝔫.basic R' S (Unit →₀ R')) (isSmooth_ind_obj _ _) _ eqS
  obtain ⟨F0, hF0⟩ := bas R (𝔫.basic R S (Unit →₀ R))
  obtain ⟨F0', hF0'⟩ := bas R' (𝔫.basic R' S (Unit →₀ R'))
  obtain ⟨b, hb⟩ := basic_basis S 𝔫 fin R
  obtain ⟨b', hb'⟩ := basic_basis S 𝔫 fin R'
  have hwb : ∀ q, w (b q) = b' q := fun q => Subtype.ext (funext fun g => by
    rw [hw, hb, hb']
    simp only [Finsupp.single_apply]
    split_ifs <;> simp)
  refine univ_of_basis ((Finsupp.basis fun _ => b).map (F0 ≪≫ₗ E.symm)) ((Finsupp.basis fun _ => b').map (F0' ≪≫ₗ E'.symm))
    fun k => E'.injective (LocallyConstant.ext fun c => ?_)
  rw [hE', hF, ← hE]
  simp [Module.Basis.map_apply, Finsupp.coe_basis, hF0, hF0', hwb, map_zsmul]
end Assemble

end ArtinAllFieldsProofs.StageRingChange
