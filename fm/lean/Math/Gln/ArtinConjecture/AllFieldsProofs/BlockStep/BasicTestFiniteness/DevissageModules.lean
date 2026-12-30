import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BasicTestFiniteness.TrivialModule
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.BasicTestFiniteness.DevissageModule
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx

section Transport
variable {n M : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {B : Blk n M K}
  {Φ : Rep.{0} R (GroupTimesTorus n M K) ⥤ ArtinAllFields.CyclicPatchedModules.Cx R} {V W : Rep.{0} R (GroupTimesTorus n M K)}
  {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

theorem transport (hΦ : IsSum S B Φ) (hV : IsSmoothOfLevel S B V) (hW : IsSmoothOfLevel S B W) (Ψ : (A → W) ≃ₗ[R] V) (ε : V ⟶ W)
    (t : A → (V ⟶ V)) (hε : ∀ φ, ε.hom (Ψ φ) = ∑ a, φ a) (ht : ∀ c φ, (t c).hom (Ψ φ) = Ψ fun a => φ (a + c)) :
    ∃ θ : ∀ j, (A → (Φ.obj W).X j) ≃ₗ[R] (Φ.obj V).X j,
      (∀ j φ, ((Φ.map ε).f j).hom (θ j φ) = ∑ a, φ a) ∧
      (∀ j c φ, ((Φ.map (t c)).f j).hom (θ j φ) = θ j fun a => φ (a + c)) := by
  choose ι e nat using hΦ
  let eV (j : ℤ) := e j V hV
  let eW (j : ℤ) := e j W hW
  let toL (j : ℤ) : (A → (Φ.obj W).X j) →ₗ[R] (Φ.obj V).X j :=
    (eV j).symm.toLinearMap ∘ₗ ∑ a, Finsupp.mapRange.linearMap (Ψ.toLinearMap ∘ₗ LinearMap.single R (fun _ : A => W) a) ∘ₗ
      (eW j).toLinearMap ∘ₗ LinearMap.proj a
  let invL (j : ℤ) : (Φ.obj V).X j →ₗ[R] (A → (Φ.obj W).X j) :=
    LinearMap.pi fun a => (eW j).symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap (LinearMap.proj a ∘ₗ Ψ.symm.toLinearMap) ∘ₗ
      (eV j).toLinearMap
  have toL_apply (j : ℤ) (φ : A → (Φ.obj W).X j) (i : ι j) :
      eV j (toL j φ) i = ∑ b, Ψ (Pi.single b (eW j (φ b) i)) := by
    simp [toL, Finsupp.finset_sum_apply]
  have left (j : ℤ) (φ : A → (Φ.obj W).X j) : invL j (toL j φ) = φ := by
    funext a
    apply (eW j).injective
    ext i
    simp only [invL, LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.proj_apply]
    rw [toL_apply, map_sum]
    simp [Finset.sum_apply, Pi.single_apply]
  have right (j : ℤ) (y : (Φ.obj V).X j) : toL j (invL j y) = y := by
    apply (eV j).injective
    ext i
    rw [toL_apply]
    simp only [invL, LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply, LinearMap.proj_apply]
    rw [← map_sum, Finset.univ_sum_single, LinearEquiv.apply_symm_apply]
  let θ (j : ℤ) : (A → (Φ.obj W).X j) ≃ₗ[R] (Φ.obj V).X j :=
    LinearEquiv.ofLinear (toL j) (invL j) (LinearMap.ext fun y => right j y) (LinearMap.ext fun φ => left j φ)
  refine ⟨θ, fun j φ => ?_, fun j c φ => ?_⟩
  · apply (eW j).injective
    ext i
    show e j W hW (((Φ.map ε).f j).hom (toL j φ)) i = _
    rw [nat j V W hV hW ε, toL_apply, map_sum, map_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hε]
    simp [Pi.single_apply]
  · apply (eV j).injective
    ext i
    show e j V hV (((Φ.map (t c)).f j).hom (toL j φ)) i = eV j (toL j fun a => φ (a + c)) i
    rw [nat j V V hV hV (t c), toL_apply, toL_apply, map_sum]
    simp only [ht]
    refine Fintype.sum_equiv (Equiv.subRight c) _ _ fun b => ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
    congr 1
    funext a
    simp only [Pi.single_apply, eq_sub_iff_add_eq]

end Transport

section Concrete
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] (S : Set (Pl K))
  {B : Blk n M K} (𝔫 : NeatLevel p B)

def Tq : Subgroup (Fin n → (Af K)ˣ) where
  carrier := {t | ∃ u : Fin n → (Af K)ˣ, (fun i : Fin n => part {v ∈ S | ¬ B.Has v i} (t i)) = u ^ 𝔫.Q}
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

theorem mem_set (a : GroupTimesTorus n M K) : a ∈ 𝔫.set S ↔ part B.V a.1 ∈ 𝔫.𝕂 ∧ a.2 ∈ Tq S 𝔫 := Iff.rfl

abbrev AdditiveTorusQuotient : Type := Additive ((Fin n → (Af K)ˣ) ⧸ Tq S 𝔫)

noncomputable def mkA (t : Fin n → (Af K)ˣ) : AdditiveTorusQuotient S 𝔫 := Additive.ofMul (QuotientGroup.mk t)

noncomputable def rep (a : AdditiveTorusQuotient S 𝔫) : Fin n → (Af K)ˣ := Quotient.out (Additive.toMul a)

theorem torusQuotientMk_rep (a : AdditiveTorusQuotient S 𝔫) : mkA S 𝔫 (rep S 𝔫 a) = a := by
  simp only [mkA, rep]
  exact congrArg Additive.ofMul (QuotientGroup.out_eq' (Additive.toMul a))

theorem torusQuotientMk_eq_iff {t t' : Fin n → (Af K)ˣ} : mkA S 𝔫 t = mkA S 𝔫 t' ↔ t⁻¹ * t' ∈ Tq S 𝔫 := by
  simp only [mkA, EmbeddingLike.apply_eq_iff_eq, QuotientGroup.eq]

theorem torusQuotientMk_eq_zero_iff {t : Fin n → (Af K)ˣ} : mkA S 𝔫 t = 0 ↔ t ∈ Tq S 𝔫 := by
  simp only [mkA, ofMul_eq_zero, QuotientGroup.eq_one_iff]

theorem torusQuotientMk_mul (t t' : Fin n → (Af K)ˣ) : mkA S 𝔫 (t * t') = mkA S 𝔫 t + mkA S 𝔫 t' := rfl

theorem smul_torusQuotientMk_eq_zero (t : Fin n → (Af K)ˣ) : 𝔫.Q • mkA S 𝔫 t = 0 := by
  show Additive.ofMul (QuotientGroup.mk (t ^ 𝔫.Q) : (Fin n → (Af K)ˣ) ⧸ Tq S 𝔫) = Additive.ofMul 1
  congr 1
  exact (QuotientGroup.eq_one_iff _).2 ⟨fun i => part {v ∈ S | ¬ B.Has v i} (t i), funext fun i => by simp⟩

variable (R) in
theorem mem_ind_triv {P : Set (GroupTimesTorus n M K)} (f : GroupTimesTorus n M K → R) :
    f ∈ indSub {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ P ∧ b.2.2 = 1} (Rep.trivial R Unit R) ↔
      (∀ a ∈ P, ∀ g, f (g * a) = f g) ∧ (∀ᶠ x in nhds 1, ∀ g, f (x * g) = f g) ∧
      ∃ C, IsCompact C ∧ ∀ g, (∀ a ∈ P, g * a ∉ C) → f g = 0 := by
  unfold indSub
  simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2, C, hC, h3⟩
    refine ⟨fun a ha g => ?_, h2, C, hC, fun g hg => h3 g fun b hb => hg b.1 hb.1⟩
    simpa using h1 (a, (), 1) ⟨ha, rfl⟩ g
  · rintro ⟨h1, h2, C, hC, h3⟩
    refine ⟨fun b hb g => ?_, h2, C, hC, fun g hg => h3 g fun a ha => hg (a, (), 1) ⟨ha, rfl⟩⟩
    obtain ⟨b1, u, b3⟩ := b
    obtain ⟨hb1, rfl⟩ := hb
    simpa using h1 b1 hb1 g

end Concrete

section Module
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)}
  {B : Blk n M K} (𝔫 : NeatLevel p B)

variable (S B) in
noncomputable def cutHom : GroupTimesTorus n M K →* GroupTimesTorus n M K :=
  MonoidHom.prod ((part B.V).comp (MonoidHom.fst _ _))
    (MonoidHom.pi fun i : Fin n => (part {v ∈ S | ¬ B.Has v i}).comp ((Pi.evalMonoidHom _ i).comp (MonoidHom.snd _ _)))

omit [Fact p.Prime] in
theorem cutHom_apply (a : GroupTimesTorus n M K) : cutHom S B a = cut S B a := rfl

omit [Fact p.Prime] in
theorem cut_cut (a : GroupTimesTorus n M K) : cut S B (cut S B a) = cut S B a := by
  simp only [cut, part_part, Set.inter_self]

omit [Fact p.Prime] in
theorem isLv_induced_trivial {P : Set (GroupTimesTorus n M K)} (hP : ∀ z, cut S B z = 1 → z ∈ P) :
    IsSmoothOfLevel S B ((ind {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ P ∧ b.2.2 = 1}).obj (Rep.trivial R Unit R)) := by
  refine ⟨fun f => ?_, fun a => ?_⟩
  · have h2 := ((mem_ind_triv R f.1).1 f.2).2.1
    filter_upwards [(continuous_inv.tendsto' (1 : GroupTimesTorus n M K) 1 inv_one).eventually h2] with g hg
    exact Subtype.ext (funext fun y => hg y)
  · refine LinearMap.ext fun f => Subtype.ext (funext fun g => ?_)
    have h1 := ((mem_ind_triv R f.1).1 f.2).1
    show f.1 ((cut S B a)⁻¹ * g) = f.1 (a⁻¹ * g)
    set z := g⁻¹ * cut S B a * a⁻¹ * g
    have hz : cut S B z = 1 := by
      have hc : cutHom S B (cutHom S B a) = cutHom S B a := cut_cut a
      simp only [z, ← cutHom_apply, map_mul, map_inv, hc]
      group
    have e : a⁻¹ * g = (cut S B a)⁻¹ * g * z := by simp only [z]; group
    rw [e, h1 z (hP z hz)]

theorem one_cut_mem_set {z : GroupTimesTorus n M K} (hz : cut S B z = 1) : z ∈ 𝔫.set S := by
  refine ⟨?_, 1, ?_⟩
  · rw [show (cut S B z).1 = 1 from congrArg Prod.fst hz]
    exact 𝔫.𝕂.one_mem
  · rw [show (cut S B z).2 = 1 from congrArg Prod.snd hz, one_pow]

theorem isLevel_basic_self : IsSmoothOfLevel S B (𝔫.basic R S R) := isLv_induced_trivial fun z hz => one_cut_mem_set 𝔫 hz

theorem isLv_trivial : IsSmoothOfLevel S B (triv S 𝔫 R R) := isLv_induced_trivial fun z hz => by
  show (cut S B z).1 ∈ 𝔫.𝕂
  rw [show (cut S B z).1 = 1 from congrArg Prod.fst hz]
  exact 𝔫.𝕂.one_mem

theorem eventually_nhds_one_mem_torusPowers (fin : S.Finite) : ∀ᶠ x : GroupTimesTorus n M K in nhds 1, x.2 ∈ Tq S 𝔫 := by
  obtain ⟨e, he⟩ := 𝔫.pow
  haveI : NeZero 𝔫.Q := ⟨by rw [he]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h (i : Fin n) : ∀ᶠ x : GroupTimesTorus n M K in nhds 1, ∃ y : (Af K)ˣ, y ^ 𝔫.Q = part {v ∈ S | ¬ B.Has v i} (x.2 i) :=
    (((continuous_apply i).comp continuous_snd).tendsto' (1 : GroupTimesTorus n M K) 1 rfl).eventually
      (ArtinAllFields.EF.Sh.FixedFieldPlaces.pows_nhds (fin.subset fun v hv => hv.1) 𝔫.Q)
  filter_upwards [Filter.eventually_all.2 h] with x hx
  choose y hy using hx
  exact ⟨y, funext fun i => (hy i).symm⟩

theorem basic_snd (f : 𝔫.basic R S R) (x : GA K M) {t t' : Fin n → (Af K)ˣ} (h : mkA S 𝔫 t = mkA S 𝔫 t') :
    f.1 (x, t) = f.1 (x, t') := by
  have h1 := ((mem_ind_triv R f.1).1 f.2).1
  have e : ((x, t) : GroupTimesTorus n M K) * (1, t⁻¹ * t') = (x, t') := Prod.ext (mul_one x) (mul_inv_cancel_left t t')
  rw [← e]
  exact (h1 (1, t⁻¹ * t') ((mem_set S 𝔫 _).2 ⟨by rw [map_one]; exact 𝔫.𝕂.one_mem, (torusQuotientMk_eq_iff S 𝔫).1 h⟩) (x, t)).symm

theorem triv_snd (w : triv S 𝔫 R R) (x : GA K M) (t t' : Fin n → (Af K)ˣ) : w.1 (x, t) = w.1 (x, t') := by
  have h1 := ((mem_ind_triv R (P := {a | (cut S B a).1 ∈ 𝔫.𝕂}) w.1).1 w.2).1
  have e : ((x, t) : GroupTimesTorus n M K) * (1, t⁻¹ * t') = (x, t') := Prod.ext (mul_one x) (mul_inv_cancel_left t t')
  rw [← e]
  exact (h1 (1, t⁻¹ * t') (show part B.V (1 : GA K M) ∈ 𝔫.𝕂 by rw [map_one]; exact 𝔫.𝕂.one_mem) (x, t)).symm

end Module

section Iso
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)}
  {B : Blk n M K} (𝔫 : NeatLevel p B) [Fintype (AdditiveTorusQuotient S 𝔫)]

theorem triv_inv (w : triv S 𝔫 R R) : ∀ a, part B.V a.1 ∈ 𝔫.𝕂 → ∀ g : GroupTimesTorus n M K, w.1 (g * a) = w.1 g :=
  ((mem_ind_triv R (P := {a | (cut S B a).1 ∈ 𝔫.𝕂}) w.1).1 w.2).1

variable (R) in
theorem psi_mem (fin : S.Finite) (φ : AdditiveTorusQuotient S 𝔫 → triv S 𝔫 R R) :
    (fun g : GroupTimesTorus n M K => (φ (mkA S 𝔫 g.2)).1 g) ∈
      indSub {b : GroupTimesTorus n M K × Unit × R | b.1 ∈ 𝔫.set S ∧ b.2.2 = 1} (Rep.trivial R Unit R) := by
  rw [mem_ind_triv]
  have hW (b : AdditiveTorusQuotient S 𝔫) := (mem_ind_triv R (P := {a | (cut S B a).1 ∈ 𝔫.𝕂}) (φ b).1).1 (φ b).2
  refine ⟨fun a ha g => ?_, ?_, ?_⟩
  · rw [mem_set] at ha
    have : mkA S 𝔫 a.2 = 0 := (torusQuotientMk_eq_zero_iff S 𝔫).2 ha.2
    simp only [Prod.snd_mul, torusQuotientMk_mul, this, add_zero]
    exact (hW _).1 a ha.1 g
  · filter_upwards [eventually_nhds_one_mem_torusPowers 𝔫 fin, Filter.eventually_all.2 fun b => (hW b).2.1] with x hx hx2 g
    have : mkA S 𝔫 x.2 = 0 := (torusQuotientMk_eq_zero_iff S 𝔫).2 hx
    simp only [Prod.snd_mul, torusQuotientMk_mul, this, zero_add]
    exact hx2 _ g
  · choose C hC h3 using fun b => (hW b).2.2
    refine ⟨⋃ b, (Prod.fst '' C b) ×ˢ {rep S 𝔫 b}, isCompact_iUnion fun b => ((hC b).image continuous_fst).prod
      isCompact_singleton, fun g hg => h3 _ g fun a ha hm => ?_⟩
    refine hg (a.1, g.2⁻¹ * rep S 𝔫 (mkA S 𝔫 g.2)) ((mem_set S 𝔫 _).2 ⟨ha, (torusQuotientMk_eq_iff S 𝔫).1 (torusQuotientMk_rep S 𝔫 _).symm⟩) ?_
    refine Set.mem_iUnion.2 ⟨mkA S 𝔫 g.2, ⟨g * a, hm, rfl⟩, ?_⟩
    simp

variable (R) in
theorem psiInv_mem (f : 𝔫.basic R S R) (b : AdditiveTorusQuotient S 𝔫) :
    (fun g : GroupTimesTorus n M K => f.1 (g.1, rep S 𝔫 b)) ∈
      indSub {b : GroupTimesTorus n M K × Unit × R | (cut S B b.1).1 ∈ 𝔫.𝕂 ∧ b.2.2 = 1} (Rep.trivial R Unit R) := by
  refine (mem_ind_triv R (P := {a | (cut S B a).1 ∈ 𝔫.𝕂}) _).2 ?_
  obtain ⟨h1, h2, C, hC, h3⟩ := (mem_ind_triv R f.1).1 f.2
  refine ⟨fun a ha g => ?_, ?_, C, hC, fun g hg => h3 _ fun a ha hm => ?_⟩
  · have e : ((g * a).1, rep S 𝔫 b) = ((g.1, rep S 𝔫 b) : GroupTimesTorus n M K) * (a.1, 1) := Prod.ext rfl (mul_one _).symm
    rw [e]
    exact h1 (a.1, 1) ((mem_set S 𝔫 (a.1, 1)).2 ⟨ha, one_mem _⟩) (g.1, rep S 𝔫 b)
  · filter_upwards [((continuous_fst.prodMk continuous_const).tendsto' (1 : GroupTimesTorus n M K)
      ((1 : GA K M), (1 : Fin n → (Af K)ˣ)) rfl).eventually h2] with x hx g
    have e : ((x * g).1, rep S 𝔫 b) = ((x.1, (1 : Fin n → (Af K)ˣ)) : GroupTimesTorus n M K) * (g.1, rep S 𝔫 b) :=
      Prod.ext rfl (one_mul _).symm
    rw [e]
    exact hx _
  · refine hg (a.1, g.2⁻¹ * rep S 𝔫 b * a.2) ((mem_set S 𝔫 a).1 ha).1 ?_
    convert hm using 1
    exact Prod.ext rfl (by simp [mul_assoc])

def psi (fin : S.Finite) : (AdditiveTorusQuotient S 𝔫 → triv S 𝔫 R R) →ₗ[R] 𝔫.basic R S R where
  toFun φ := ⟨_, psi_mem R 𝔫 fin φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def psiInv : 𝔫.basic R S R →ₗ[R] (AdditiveTorusQuotient S 𝔫 → triv S 𝔫 R R) where
  toFun f b := ⟨_, psiInv_mem R 𝔫 f b⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem psi_apply (fin : S.Finite) (φ : AdditiveTorusQuotient S 𝔫 → triv S 𝔫 R R) (g : GroupTimesTorus n M K) :
    (psi 𝔫 fin φ).1 g = (φ (mkA S 𝔫 g.2)).1 g := rfl

theorem psiInv_apply (f : 𝔫.basic R S R) (b : AdditiveTorusQuotient S 𝔫) (g : GroupTimesTorus n M K) :
    (psiInv 𝔫 f b).1 g = f.1 (g.1, rep S 𝔫 b) := rfl

theorem psiInv_psi (fin : S.Finite) (φ : AdditiveTorusQuotient S 𝔫 → triv S 𝔫 R R) : psiInv 𝔫 (psi 𝔫 fin φ) = φ := by
  funext b
  refine Subtype.ext (funext fun g => ?_)
  show (φ (mkA S 𝔫 (rep S 𝔫 b))).1 (g.1, rep S 𝔫 b) = (φ b).1 g
  rw [torusQuotientMk_rep, triv_snd 𝔫 (φ b) g.1 (rep S 𝔫 b) g.2]

theorem psi_psiInv (fin : S.Finite) (f : 𝔫.basic R S R) : psi 𝔫 fin (psiInv 𝔫 f) = f := by
  refine Subtype.ext (funext fun g => ?_)
  show f.1 (g.1, rep S 𝔫 (mkA S 𝔫 g.2)) = f.1 g
  rw [basic_snd 𝔫 f g.1 (torusQuotientMk_rep S 𝔫 _)]

end Iso

section Maps
variable {p n M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)}
  {B : Blk n M K} (𝔫 : NeatLevel p B) [Fintype (AdditiveTorusQuotient S 𝔫)]

def epsLin : 𝔫.basic R S R →ₗ[R] triv S 𝔫 R R := ∑ b, LinearMap.proj b ∘ₗ psiInv 𝔫

theorem epsLin_apply (f : 𝔫.basic R S R) (g : GroupTimesTorus n M K) : (epsLin 𝔫 f).1 g = ∑ b, f.1 (g.1, rep S 𝔫 b) := by
  simp only [epsLin, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

theorem torusQuotientMk_inv (t : Fin n → (Af K)ˣ) : mkA S 𝔫 t⁻¹ = -mkA S 𝔫 t := rfl

def eps : 𝔫.basic R S R ⟶ triv S 𝔫 R R :=
  Rep.ofHom ⟨epsLin 𝔫, fun h => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show (epsLin 𝔫 ((𝔫.basic R S R).ρ h f)).1 g = (epsLin 𝔫 f).1 (h⁻¹ * g)
    rw [epsLin_apply, epsLin_apply]
    have e (b : AdditiveTorusQuotient S 𝔫) : ((𝔫.basic R S R).ρ h f).1 (g.1, rep S 𝔫 b) = f.1 ((h⁻¹ * g).1, rep S 𝔫 (b - mkA S 𝔫 h.2)) := by
      show f.1 (h⁻¹ * (g.1, rep S 𝔫 b)) = _
      exact basic_snd 𝔫 f _ (by simp only [torusQuotientMk_rep, Prod.snd_mul, Prod.snd_inv, torusQuotientMk_mul, torusQuotientMk_inv]; abel)
    simp only [e]
    exact Fintype.sum_equiv (Equiv.subRight (mkA S 𝔫 h.2)) _ _ fun b => rfl)⟩

def tr (c : AdditiveTorusQuotient S 𝔫) : 𝔫.basic R S R ⟶ 𝔫.basic R S R :=
  Rep.ofHom ⟨(𝔫.basic R S R).ρ ((1 : GA K M), (rep S 𝔫 c)⁻¹), fun h => by
    have central : (((1 : GA K M), (rep S 𝔫 c)⁻¹) : GroupTimesTorus n M K) * h = h * ((1 : GA K M), (rep S 𝔫 c)⁻¹) :=
      Prod.ext (by simp) (mul_comm _ _)
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, central]⟩

theorem facts (fin : S.Finite) : ∃ (Ψ : (AdditiveTorusQuotient S 𝔫 → triv S 𝔫 R R) ≃ₗ[R] 𝔫.basic R S R)
    (ε : 𝔫.basic R S R ⟶ triv S 𝔫 R R) (t : AdditiveTorusQuotient S 𝔫 → (𝔫.basic R S R ⟶ 𝔫.basic R S R)),
    (∀ φ, ε.hom (Ψ φ) = ∑ a, φ a) ∧ ∀ c φ, (t c).hom (Ψ φ) = Ψ fun a => φ (a + c) := by
  refine ⟨LinearEquiv.ofLinear (psi 𝔫 fin) (psiInv 𝔫) (LinearMap.ext fun f => psi_psiInv 𝔫 fin f)
    (LinearMap.ext fun φ => psiInv_psi 𝔫 fin φ), eps 𝔫, tr 𝔫, fun φ => ?_, fun c φ => ?_⟩
  · show epsLin 𝔫 (psi 𝔫 fin φ) = _
    simp only [epsLin, LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.proj_apply]
    rw [psiInv_psi 𝔫 fin φ]
  · refine Subtype.ext (funext fun g => ?_)
    show (psi 𝔫 fin φ).1 ((((1 : GA K M), (rep S 𝔫 c)⁻¹) : GroupTimesTorus n M K)⁻¹ * g) = (φ (mkA S 𝔫 g.2 + c)).1 g
    have e : (((1 : GA K M), (rep S 𝔫 c)⁻¹) : GroupTimesTorus n M K)⁻¹ * g = (g.1, rep S 𝔫 c * g.2) := Prod.ext (by simp) (by simp)
    rw [e, psi_apply, torusQuotientMk_mul, torusQuotientMk_rep, add_comm, triv_snd 𝔫 _ g.1 _ g.2]

end Maps

end ArtinAllFieldsProofs.BasicTestFiniteness.DevissageModule
