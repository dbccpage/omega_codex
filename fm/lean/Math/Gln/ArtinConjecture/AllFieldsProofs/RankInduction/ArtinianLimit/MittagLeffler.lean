import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.ClosedConditions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DerivationArtinianLimit
open IsLocalRing ArtinSoluble.CA
open scoped ArtinAllFields.EF.RankInduction₂.Rep

section
variable {O U : Type} [CommRing O] [CommRing U] [Algebra O U]

abbrev Good {B : Type} [CommRing B] [Algebra O B] (g : U →ₐ[O] B) (N : Ideal B) (s : Set U) (K : Ideal U) (l : B)
    (δ : U →ₗ[O] B) : Prop :=
  (∀ a b, δ (a * b) = g a * δ b + g b * δ a) ∧ (∀ u, δ u ∈ N) ∧ (∀ a ∈ s, δ a = 0) ∧ ∀ r ∈ K, δ r = l * g r

variable (C : Type) [CommRing C] [Algebra O C]

abbrev GoodAt [IsLocalRing C] (g : U →ₐ[O] C) (N : Ideal C) (s : Set U) (K : Ideal U) (l : C) (k : ℕ)
    (δ : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1)) : Prop :=
  Good ((Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))).comp g) (N.map (Ideal.Quotient.mk _)) s K
    (Ideal.Quotient.mk _ l) δ

def pr [IsLocalRing C] {k m : ℕ} (h : k ≤ m) : (C ⧸ maximalIdeal C ^ (m + 1)) →ₐ[O] (C ⧸ maximalIdeal C ^ (k + 1)) :=
  Ideal.Quotient.factorₐ O (Ideal.pow_le_pow_right (by omega))

variable {C}

@[simp] theorem artinianProjection_mk [IsLocalRing C] {k m : ℕ} (h : k ≤ m) (x : C) :
    pr (O := O) C h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x := by
  simp [pr]

@[simp] theorem artinianProjection_trans [IsLocalRing C] {k m j : ℕ} (h1 : k ≤ m) (h2 : m ≤ j) (x : C ⧸ maximalIdeal C ^ (j + 1)) :
    pr (O := O) C h1 (pr (O := O) C h2 x) = pr (O := O) C (h1.trans h2) x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

@[simp] theorem artinianProjection_self [IsLocalRing C] {k : ℕ} (x : C ⧸ maximalIdeal C ^ (k + 1)) : pr (O := O) C (le_refl k) x = x := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

end


section
variable (C : Type) [CommRing C] [IsCNL C]

theorem nil_quot (k : ℕ) : maximalIdeal (C ⧸ maximalIdeal C ^ (k + 1)) ^ (k + 1) = ⊥ := ArtinAllFields.EF.RankInduction₂.Rep.nil_quot le_rfl

theorem isCompleteNoetherianLocal_quotient_pow (k : ℕ) : IsCNL (C ⧸ maximalIdeal C ^ (k + 1)) :=
  have := ArtinAllFields.complete_of_nilpotent (I := maximalIdeal (C ⧸ maximalIdeal C ^ (k + 1))) ⟨k + 1, nil_quot C k⟩
  IsCNL.mk

theorem artinian_quot (k : ℕ) : IsArtinianRing (C ⧸ maximalIdeal C ^ (k + 1)) :=
  (isArtinianRing_iff_isNilpotent_maximalIdeal _).2 ⟨k + 1, nil_quot C k⟩

theorem local_quot {N : Ideal C} (h : N ≠ ⊤) : IsLocalRing (C ⧸ N) :=
  have : Fact (N ≠ ⊤) := ⟨h⟩
  inferInstance

theorem localHom_mk {N : Ideal C} (h : N ≠ ⊤) : IsLocalHom (Ideal.Quotient.mk N) :=
  have : Fact (N ≠ ⊤) := ⟨h⟩
  inferInstance

theorem isLocalHom_quot_comp {O U : Type} [CommRing O] [CommRing U] [Algebra O U] [Algebra O C] (g : U →ₐ[O] C)
    [IsLocalHom g] (k : ℕ) : IsLocalHom ((Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))).comp g) :=
  ⟨fun x hx => isUnit_of_map_unit g x (isUnit_of_map_unit (Ideal.Quotient.mkₐ O (maximalIdeal C ^ (k + 1))) _ hx)⟩
end

section
variable {O U C : Type} [CommRing O] [CommRing U] [Algebra O U] [CommRing C] [Algebra O C] [IsCNL C]
  {g : U →ₐ[O] C} {N : Ideal C} {s : Set U} {K : Ideal U} {l : C}

theorem goodAt_projection_comp {k m : ℕ} (h : k ≤ m) {δ : U →ₗ[O] C ⧸ maximalIdeal C ^ (m + 1)} (hδ : GoodAt C g N s K l m δ) :
    GoodAt C g N s K l k ((pr C h).toLinearMap ∘ₗ δ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hδ
  refine ⟨fun a b => ?_, fun x => ?_, fun a ha => ?_, fun r hr => ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, h1, map_add, map_mul,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, artinianProjection_mk]
  · obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (h2 x)
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, ← e, artinianProjection_mk]
    exact Ideal.mem_map_of_mem _ hy
  · simp [h3 a ha]
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, h4 r hr, map_mul,
      AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, artinianProjection_mk]

theorem good_aff {k : ℕ} {α β γ : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1)} (hα : GoodAt C g N s K l k α)
    (hβ : GoodAt C g N s K l k β) (hγ : GoodAt C g N s K l k γ) (c : C ⧸ maximalIdeal C ^ (k + 1)) :
    GoodAt C g N s K l k (c • (α - β) + γ) := by
  refine ⟨fun a b => ?_, fun x => ?_, fun a ha => ?_, fun r hr => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hα.1, hβ.1, hγ.1]
    ring
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (hα.2.1 x) (hβ.2.1 x))) (hγ.2.1 x)
  · simp [hα.2.2.1 a ha, hβ.2.2.1 a ha, hγ.2.2.1 a ha]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hα.2.2.2 r hr,
      hβ.2.2.2 r hr, hγ.2.2.2 r hr, sub_self, mul_zero, zero_add]

variable {ι : Type} [Fintype ι] (u : ι → U)

theorem good_inj (hu : ∀ i, g (u i) ∈ maximalIdeal C)
    (hgen : ∀ z : U, ∃ (o : O) (r : ι → U), z - algebraMap O U o - ∑ i, r i * u i ∈ K)
    {k : ℕ} {x y : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1)} (hx : GoodAt C g N s K l k x) (hy : GoodAt C g N s K l k y)
    (e : ∀ i, x (u i) = y (u i)) : x = y := by
  set d := x - y with hd
  have hL : ∀ a b, d (a * b) = Ideal.Quotient.mk _ (g a) * d b + Ideal.Quotient.mk _ (g b) * d a := by
    intro a b
    simp only [hd, LinearMap.sub_apply, hx.1, hy.1, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    ring
  have hK : ∀ r ∈ K, d r = 0 := fun r hr => by simp [hd, hx.2.2.2 r hr, hy.2.2.2 r hr]
  have h1 : d 1 = 0 := by
    have := hL 1 1
    simp only [mul_one, map_one, one_mul] at this
    linear_combination -this
  have hO : ∀ o, d (algebraMap O U o) = 0 := fun o => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hu0 : ∀ i, d (u i) = 0 := fun i => by simp [hd, e i]
  have hgu : ∀ i, Ideal.Quotient.mk (maximalIdeal C ^ (k + 1)) (g (u i)) ∈ maximalIdeal (C ⧸ maximalIdeal C ^ (k + 1)) :=
    fun i => map_nonunit _ _ (hu i)
  have key : ∀ t z, d z ∈ maximalIdeal (C ⧸ maximalIdeal C ^ (k + 1)) ^ t := by
    intro t
    induction t with
    | zero => intro z; simp
    | succ t ih =>
      intro z
      obtain ⟨o, r, hr⟩ := hgen z
      have ez : z = algebraMap O U o + ∑ i, r i * u i + (z - algebraMap O U o - ∑ i, r i * u i) := by ring
      rw [ez, map_add, map_add, hO, hK _ hr, map_sum, zero_add, add_zero]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [hL, hu0, mul_zero, zero_add]
      have hm := Ideal.mul_mem_mul (hgu i) (ih (r i))
      rwa [← pow_succ'] at hm
  ext z
  have := key (k + 1) z
  rw [nil_quot C k, Ideal.mem_bot] at this
  simpa [hd, sub_eq_zero] using this

end

section
variable {O U C : Type} [CommRing O] [CommRing U] [Algebra O U] [CommRing C] [Algebra O C] [IsCNL C]

variable (g : U →ₐ[O] C) (N : Ideal C) (s : Set U) (K : Ideal U) (l : C)

def Im (k j : ℕ) : Set (U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1)) :=
  {x | ∃ (m : ℕ) (h : k + j ≤ m) (δ : U →ₗ[O] C ⧸ maximalIdeal C ^ (m + 1)), GoodAt C g N s K l m δ ∧
    (pr C (le_trans (Nat.le_add_right k j) h)).toLinearMap ∘ₗ δ = x}

def W {ι : Type} (u : ι → U) (k j : ℕ) :
    Submodule (C ⧸ maximalIdeal C ^ (k + 1)) (ι → C ⧸ maximalIdeal C ^ (k + 1)) :=
  Submodule.span _ {v | ∃ x ∈ Im g N s K l k j, ∃ y ∈ Im g N s K l k j, v = (fun i => x (u i)) - fun i => y (u i)}

variable {g N s K l}

theorem im_good {k j : ℕ} {x} (hx : x ∈ Im g N s K l k j) : GoodAt C g N s K l k x := by
  obtain ⟨m, h, δ, hδ, rfl⟩ := hx
  exact goodAt_projection_comp _ hδ

theorem im_anti {k j j' : ℕ} (hj : j ≤ j') : Im g N s K l k j' ⊆ Im g N s K l k j := by
  rintro x ⟨m, h, δ, hδ, rfl⟩
  exact ⟨m, by omega, δ, hδ, rfl⟩

theorem im_ne (H : ∀ k : ℕ, ∃ δ : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1), GoodAt C g N s K l k δ) (k j : ℕ) :
    (Im g N s K l k j).Nonempty := by
  obtain ⟨δ, hδ⟩ := H (k + j)
  exact ⟨_, k + j, le_rfl, δ, hδ, rfl⟩

theorem im_aff {k j : ℕ} {x y z} (hx : x ∈ Im g N s K l k j) (hy : y ∈ Im g N s K l k j)
    (hz : z ∈ Im g N s K l k j) (c : C) : Ideal.Quotient.mk (maximalIdeal C ^ (k + 1)) c • (x - y) + z ∈ Im g N s K l k j := by
  obtain ⟨m1, h1, α, hα, rfl⟩ := hx
  obtain ⟨m2, h2, β, hβ, rfl⟩ := hy
  obtain ⟨m3, h3, γ, hγ, rfl⟩ := hz
  refine ⟨k + j, le_rfl, Ideal.Quotient.mk _ c • ((pr C h1).toLinearMap ∘ₗ α - (pr C h2).toLinearMap ∘ₗ β) +
    (pr C h3).toLinearMap ∘ₗ γ, good_aff (goodAt_projection_comp h1 hα) (goodAt_projection_comp h2 hβ) (goodAt_projection_comp h3 hγ) _, ?_⟩
  ext w
  simp

variable {ι : Type} [Fintype ι] (u : ι → U)

omit [Fintype ι] in
theorem w_mem {k j : ℕ} (hne : (Im g N s K l k j).Nonempty) {v} (hv : v ∈ W g N s K l u k j) :
    ∃ x ∈ Im g N s K l k j, ∃ y ∈ Im g N s K l k j, v = (fun i => x (u i)) - fun i => y (u i) := by
  induction hv using Submodule.span_induction with
  | mem v h => exact h
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, x, hx, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    obtain ⟨x', hx', y', hy', rfl⟩ := hw
    refine ⟨_, im_aff hx hy hx' 1, y', hy', ?_⟩
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, LinearMap.add_apply, LinearMap.sub_apply, map_one, one_smul]
    ring
  | smul a v _ hv =>
    obtain ⟨x, hx, y, hy, rfl⟩ := hv
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨_, im_aff hx hy hy c, y, hy, ?_⟩
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]
    ring

theorem stab (hu : ∀ i, g (u i) ∈ maximalIdeal C)
    (hgen : ∀ z : U, ∃ (o : O) (r : ι → U), z - algebraMap O U o - ∑ i, r i * u i ∈ K)
    {k : ℕ} (hne : ∀ j, (Im g N s K l k j).Nonempty) :
    ∃ J, ∀ j, J ≤ j → Im g N s K l k j = Im g N s K l k J := by
  have := artinian_quot C k
  obtain ⟨_, ⟨J, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range (W g N s K l u k)) ⟨_, ⟨0, rfl⟩⟩
  refine ⟨J, fun j hj => Set.Subset.antisymm (im_anti hj) fun x hx => ?_⟩
  have hle : W g N s K l u k j ≤ W g N s K l u k J := Submodule.span_mono (by
    rintro v ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, im_anti hj ha, b, im_anti hj hb, rfl⟩)
  have hW : W g N s K l u k j = W g N s K l u k J := hle.eq_of_not_lt (hmin _ ⟨j, rfl⟩)
  obtain ⟨y, hy⟩ := hne j
  have hv : ((fun i => x (u i)) - fun i => y (u i)) ∈ W g N s K l u k j := by
    rw [hW]
    exact Submodule.subset_span ⟨x, hx, y, im_anti hj hy, rfl⟩
  obtain ⟨a, ha, b, hb, e⟩ := w_mem u (hne j) hv
  have hz := im_aff ha hb hy 1
  have hxz : x = Ideal.Quotient.mk _ (1 : C) • (a - b) + y := good_inj u hu hgen (im_good hx) (im_good hz) fun i => by
    have := congrFun e i
    simp only [Pi.sub_apply] at this
    simp only [LinearMap.add_apply, LinearMap.sub_apply, map_one, one_smul]
    linear_combination this
  rw [hxz]
  exact hz

theorem exists_good_of_quot (hu : ∀ i, g (u i) ∈ maximalIdeal C)
    (hgen : ∀ z : U, ∃ (o : O) (r : ι → U), z - algebraMap O U o - ∑ i, r i * u i ∈ K)
    (H : ∀ k : ℕ, ∃ δ : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1), GoodAt C g N s K l k δ) (hN : N ≠ ⊤) :
    ∃ δ : U →ₗ[O] C, Good g N s K l δ := by
  classical
  have hne := im_ne H
  choose J hJ using fun k => stab u hu hgen (k := k) (hne k)
  have lift : ∀ k (x : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1)), x ∈ Im g N s K l k (J k) →
      ∃ y ∈ Im g N s K l (k + 1) (J (k + 1)), (pr C (Nat.le_succ k)).toLinearMap ∘ₗ y = x := by
    intro k x hx
    rw [← hJ k (J k + J (k + 1) + 1) (by omega)] at hx
    obtain ⟨m, hm, δ, hδ, rfl⟩ := hx
    refine ⟨(pr C (by omega : k + 1 ≤ m)).toLinearMap ∘ₗ δ, ⟨m, by omega, δ, hδ, rfl⟩, ?_⟩
    ext w
    simp
  choose F hF using lift
  obtain ⟨x0, hx0⟩ := hne 0 (J 0)
  let f : (k : ℕ) → {x : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1) // x ∈ Im g N s K l k (J k)} := fun k =>
    Nat.rec (motive := fun k => {x : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1) // x ∈ Im g N s K l k (J k)})
      ⟨x0, hx0⟩ (fun k x => ⟨F k x.1 x.2, (hF k x.1 x.2).1⟩) k
  have hf1 : ∀ k z, pr (O := O) C (Nat.le_succ k) ((f (k + 1)).1 z) = (f k).1 z := fun k z =>
    congrArg (fun φ : U →ₗ[O] C ⧸ maximalIdeal C ^ (k + 1) => φ z) (hF k (f k).1 (f k).2).2
  have hf : ∀ k m (h : k ≤ m) z, pr (O := O) C h ((f m).1 z) = (f k).1 z := by
    intro k m h z
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m hkm ih => rw [← ih, ← hf1 m z, artinianProjection_trans]
  have hgood : ∀ k, GoodAt C g N s K l k (f k).1 := fun k => im_good (f k).2
  choose c hc using fun k z => Ideal.Quotient.mk_surjective ((f k).1 z)
  have hcc : ∀ k m, k ≤ m → ∀ z, c k z - c m z ∈ maximalIdeal C ^ (k + 1) := by
    intro k m h z
    rw [← Ideal.Quotient.eq, hc k z, ← artinianProjection_mk (O := O) h (c m z), hc m z, hf k m h z]
  have hlim : ∀ z, ∃ L : C, ∀ k, Ideal.Quotient.mk (maximalIdeal C ^ (k + 1)) L = (f k).1 z := by
    intro z
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal C) C) (f := fun n => c n z)
      (by
        intro m n h
        rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
        exact Ideal.pow_le_pow_right (Nat.le_succ m) (hcc m n h z))
    refine ⟨L, fun k => ?_⟩
    have h1 := hL (k + 1)
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at h1
    rw [← hc k z, Ideal.Quotient.eq]
    have h2 := hcc k (k + 1) (Nat.le_succ k) z
    have e : L - c k z = -((c (k + 1) z - L) + (c k z - c (k + 1) z)) := by ring
    rw [e]
    exact (Ideal.neg_mem_iff _).2 (Ideal.add_mem _ h1 h2)
  choose L key using hlim
  let δ : U →ₗ[O] C :=
    { toFun := L
      map_add' := fun a b => ArtinAllFields.EF.RankInduction₂.Rep.krull fun k => by simp only [map_add, key]
      map_smul' := fun o a => ArtinAllFields.EF.RankInduction₂.Rep.krull fun k => by
        rw [key, LinearMap.map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul, key,
          Ideal.Quotient.mk_algebraMap] }
  refine ⟨δ, fun a b => ArtinAllFields.EF.RankInduction₂.Rep.krull fun k => ?_, fun z => ?_, fun a ha => ArtinAllFields.EF.RankInduction₂.Rep.krull fun k => ?_,
    fun r hr => ArtinAllFields.EF.RankInduction₂.Rep.krull fun k => ?_⟩
  · show Ideal.Quotient.mk _ (L (a * b)) = Ideal.Quotient.mk _ (g a * L b + g b * L a)
    rw [key, (hgood k).1]
    simp [key]
  · have : Fact (N ≠ ⊤) := ⟨hN⟩
    show L z ∈ N
    have hmem : ∀ k, Ideal.Quotient.mk N (L z) ∈ maximalIdeal (C ⧸ N) ^ (k + 1) := by
      intro k
      have h := (hgood k).2.1 z
      rw [← key, Ideal.mem_quotient_iff_mem_sup] at h
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h
      have e : Ideal.Quotient.mk N (L z) = Ideal.Quotient.mk N b := by
        rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
      rw [e]
      have hb' : Ideal.Quotient.mk N b ∈ (Ideal.map (Ideal.Quotient.mk N) (maximalIdeal C)) ^ (k + 1) := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hb
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_comap.2 (map_nonunit (Ideal.Quotient.mk N) x hx))
        (k + 1) hb'
    have h0 : Ideal.Quotient.mk N (L z) = 0 := by
      have := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (C ⧸ N)) (maximalIdeal.isMaximal _).ne_top
      rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
      intro i
      cases i with
      | zero => simp
      | succ k => exact hmem k
    exact Ideal.Quotient.eq_zero_iff_mem.1 h0
  · show Ideal.Quotient.mk _ (L a) = Ideal.Quotient.mk _ 0
    rw [key, (hgood k).2.2.1 a ha, map_zero]
  · show Ideal.Quotient.mk _ (L r) = Ideal.Quotient.mk _ (l * g r)
    rw [key, (hgood k).2.2.2 r hr]
    simp

end

end ArtinAllFieldsProofs.DerivationArtinianLimit
