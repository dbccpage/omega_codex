import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.CompositionMaps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.FreeUpToTorsion
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.PerfectFunctional
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {κ : Type} [Field κ] [IsSepClosed κ] {Y : SmallScheme₂} (q : Y ⟶ Sp κ)
  (ι : ℕ → Type) [∀ i, Fintype (ι i)]
def kunnethSpan (K : D Λ (Sp κ)) (a : ∀ i : ℕ, ι i → EtaleHypercohomology K i) (N : ℕ) (m : ℤ) :
    Submodule Λ (EtaleHypercohomology ((derivedEtalePullback Λ q).obj K) m) :=
  Submodule.span Λ {w | ∃ (i : ℕ) (_ : i < N) (j : ι i) (n : ℤ) (h : (i : ℤ) + n = m) (y : EtaleHypercohomology (done Λ Y) n),
    w = ((DerivedArrowOver.cartesianArrow q K).act (a i j) i).comp y (𝟙 Y) m}
theorem pull_zero_obj (K : D Λ (Sp κ)) (b : ℤ) (hb : b < 0) [K.IsGE 0] [K.IsLE b] {m : ℤ}
    (z : EtaleHypercohomology ((derivedEtalePullback Λ q).obj K) m) : z = 0 := by
  have hz : IsZero K := (isZero_iff_hypercohomology K).2 fun n => if h : n < 0 then (isGE_iff_hypercohomology K 0).1 inferInstance n h
    else (isLE_iff_hypercohomology K b).1 inferInstance n (by omega)
  have hid : DerivedArrowOver.id K = 0 := by
    unfold DerivedArrowOver.id; rw [hz.eq_of_src (𝟙 K) 0]; exact ofD₀_zero'
  have hid' : DerivedArrowOver.id ((derivedEtalePullback Λ q).obj K) = 0 := by
    apply DerivedArrowOver.pull_uniq q (DerivedArrowOver.cartesianArrow q K) (DerivedArrowOver.cart_isCartesianOfDegree q K)
    rw [DerivedArrowOver.id_comp, DerivedArrowOver.zero_comp]
    conv_lhs => rw [← DerivedArrowOver.comp_id (DerivedArrowOver.cartesianArrow q K)]
    rw [hid, DerivedArrowOver.comp_zero]
  rw [← DerivedArrowOver.id_comp z, hid', DerivedArrowOver.zero_comp]
theorem pow_smul_mem_kunnethSpan (s : Λ) (N : ℕ) : ∀ (K : D Λ (Sp κ)) [K.IsGE 0] [K.IsLE ((N : ℤ) - 1)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology K i)
    (_ : ∀ i < N, ∀ x : EtaleHypercohomology K i, s • x ∈ Submodule.span Λ (Set.range (a i)))
    (_ : ∀ i < N, ∀ r : ι i → Λ, ∑ j, r j • a i j = 0 → ∀ j, s * r j = 0) (m : ℤ) (z : EtaleHypercohomology ((derivedEtalePullback Λ q).obj K) m),
    s ^ (2 * N) • z ∈ kunnethSpan q ι K a N m := by
  induction N with
  | zero =>
    intro K _ _ a _ _ m z
    rw [pull_zero_obj q K (((0 : ℕ) : ℤ) - 1) (by omega) z, smul_zero]; exact zero_mem _
  | succ N ih =>
    classical
    intro K _ hle a gen ind m z
    have hKN : K.IsLE (N : ℤ) := by
      have e : ((N + 1 : ℕ) : ℤ) - 1 = N := by push_cast; ring
      rw [e] at hle; exact hle
    obtain ⟨K₁, K₃, T, h1le, h3ge, h1ge, h3le⟩ := exists_trunc K ((N : ℤ) - 1)
    have : K₁.IsGE 0 := h1ge 0 inferInstance
    have : K₃.IsGE (N : ℤ) := by rwa [sub_add_cancel] at h3ge
    have : K₃.IsLE (N : ℤ) := h3le _ hKN
    have hvanishThirdBelow : ∀ i : ℤ, i < N → ∀ x : EtaleHypercohomology K₃ i, x = 0 := fun i hi x =>
      @Subsingleton.elim _ ((isGE_iff_hypercohomology K₃ N).1 inferInstance i hi) x 0
    have hvanishThirdAbove : ∀ i : ℤ, (N : ℤ) < i → ∀ x : EtaleHypercohomology K₃ i, x = 0 := fun i hi x =>
      @Subsingleton.elim _ ((isLE_iff_hypercohomology K₃ N).1 inferInstance i hi) x 0
    have hvanishFirstAbove : ∀ i : ℤ, (N : ℤ) - 1 < i → ∀ x : EtaleHypercohomology K₁ i, x = 0 := fun i hi x =>
      @Subsingleton.elim _ ((isLE_iff_hypercohomology K₁ _).1 h1le i hi) x 0
    let B := T.b.lcomp (g := 𝟙 _) (N : ℤ) N (done Λ _) (𝟙 _) (by simp) (by omega)
    have hBi : Function.Injective B := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, rfl⟩ := T.ex₂ (f := 𝟙 _) N (done Λ _) x hx
      rw [hvanishFirstAbove N (by omega) y, DerivedArrowOver.comp_zero]
    have hBs : Function.Surjective B := fun x =>
      T.ex₃ (f := 𝟙 _) N (1 + N) rfl (done Λ _) x (hvanishFirstAbove _ (by omega) _)
    let eB := LinearEquiv.ofBijective B ⟨hBi, hBs⟩
    let b : ι N → EtaleHypercohomology K₃ N := fun j => eB (a N j)
    have hb : (eB.symm.toLinearMap ∘ b) = a N := funext fun j => eB.symm_apply_apply _
    have genb := gen_transfer eB.symm.toLinearMap eB.symm.injective b s (by rw [hb]; exact gen N (by omega))
    have indb := ind_transfer eB.symm.toLinearMap b s (by rw [hb]; exact ind N (by omega))
    obtain ⟨h, hsum⟩ := top_split (L := K₃) N b s genb indb
    obtain ⟨TY, hArr⟩ := Tri.exists_pull T q (DerivedArrowOver.cartesianArrow q K₁) (DerivedArrowOver.cartesianArrow q K) (DerivedArrowOver.cartesianArrow q K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hH : ∀ j, ∃ H : DerivedArrowOver (𝟙 Y) (-N) (done Λ Y) ((derivedEtalePullback Λ q).obj K₃),
        H.comp (DerivedArrowOver.cartesianArrow q K₃) q (-N) = (DerivedArrowOver.u q).comp (h j) q (-N) := fun j =>
      DerivedArrowOver.pull_ex q (DerivedArrowOver.u q) (DerivedArrowOver.cartesianArrow q K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (h j)
    choose H hH using hH
    let At : ι N → EtaleHypercohomology ((derivedEtalePullback Λ q).obj K) N := fun j => (DerivedArrowOver.cartesianArrow q K).act (a N j) N
    have hBj : ∀ j, (TY.b.comp (At j) (𝟙 Y) N).comp (DerivedArrowOver.u q) q N = (DerivedArrowOver.cartesianArrow q K₃).comp (b j) q N := fun j =>
      DerivedArrowOver.pull_comp q (DerivedArrowOver.cartesianArrow q K₃) (DerivedArrowOver.cartesianArrow q K) (DerivedArrowOver.u q) hArr.b (DerivedArrowOver.act_pull q _ _) (by omega)
    have hsumY : ∑ j, (TY.b.comp (At j) (𝟙 Y) N).comp (H j) (𝟙 Y) 0 = (s * s) • DerivedArrowOver.id _ := by
      apply DerivedArrowOver.pull_uniq q (DerivedArrowOver.cartesianArrow q K₃) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
      rw [DerivedArrowOver.pull_sum q (DerivedArrowOver.cartesianArrow q K₃) (DerivedArrowOver.cartesianArrow q K₃) Finset.univ (α := fun j => (b j).comp (h j) (𝟙 _) 0)
        (fun j _ => DerivedArrowOver.pull_comp q (DerivedArrowOver.cartesianArrow q K₃) (DerivedArrowOver.u q) (DerivedArrowOver.cartesianArrow q K₃) (hBj j) (hH j) (by omega)), hsum]
      exact (DerivedArrowOver.pull_smul_id q _ _).symm
    let z' := TY.b.comp z (𝟙 Y) m
    let y : ι N → EtaleHypercohomology (done Λ Y) (m - N) := fun j => (H j).comp z' (𝟙 Y) (m - N)
    have key : TY.b.comp ((s * s) • z - ∑ j, (At j).comp (y j) (𝟙 Y) m) (𝟙 Y) m = 0 := by
      rw [DerivedArrowOver.comp_sub', DerivedArrowOver.comp_smul, DerivedArrowOver.comp_sum', sub_eq_zero]
      calc (s * s) • TY.b.comp z (𝟙 Y) m = ((s * s) • DerivedArrowOver.id _).comp z' (𝟙 Y) m := by
            rw [DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp]
        _ = (∑ j, (TY.b.comp (At j) (𝟙 Y) N).comp (H j) (𝟙 Y) 0).comp z' (𝟙 Y) m := by rw [hsumY]
        _ = ∑ j, ((TY.b.comp (At j) (𝟙 Y) N).comp (H j) (𝟙 Y) 0).comp z' (𝟙 Y) m := DerivedArrowOver.sum_comp' _ _ _ _ _
        _ = ∑ j, TY.b.comp ((At j).comp (y j) (𝟙 Y) m) (𝟙 Y) m := Finset.sum_congr rfl fun j _ => by
            rw [DerivedArrowOver.assoc1 (a := 0) (b := m - N) (c := m) _ _ _ (by omega) (by omega) (by omega),
              DerivedArrowOver.assoc1 (a := N) (b := m) (c := m) _ _ _ (by omega) (by omega) (by omega)]
    obtain ⟨w, hw⟩ := TY.ex₂ (f := 𝟙 Y) m (done Λ Y) _ key
    have hsurj : ∀ i : ℕ, i < N → ∀ x : EtaleHypercohomology K i, ∃ y : EtaleHypercohomology K₁ i, T.a.comp y (𝟙 _) i = x := fun i hi x =>
      T.ex₂ (f := 𝟙 _) i (done Λ _) x (hvanishThirdBelow i (by omega) _)
    have hinj : ∀ i : ℕ, i < N →
        Function.Injective (T.a.lcomp (g := 𝟙 _) (i : ℤ) i (done Λ _) (𝟙 _) (by simp) (by omega)) := by
      intro i hi
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨w, rfl⟩ := T.ex₁ (f := 𝟙 _) ((i : ℤ) - 1) i (by omega) (done Λ _) y hy
      rw [hvanishThirdBelow _ (by omega) w, DerivedArrowOver.comp_zero]
    choose g hg using hsurj
    let a' : ∀ i : ℕ, ι i → EtaleHypercohomology K₁ i := fun i j => if hi : i < N then g i hi (a i j) else 0
    have ha' : ∀ i (hi : i < N) j, T.a.comp (a' i j) (𝟙 _) i = a i j := by
      intro i hi j; simp only [a', dif_pos hi]; exact hg i hi _
    have hA' : ∀ i (hi : i < N),
        (T.a.lcomp (g := 𝟙 _) (i : ℤ) i (done Λ _) (𝟙 _) (by simp) (by omega)) ∘ a' i = a i :=
      fun i hi => funext fun j => ha' i hi j
    have gen' : ∀ i < N, ∀ x : EtaleHypercohomology K₁ i, s • x ∈ Submodule.span Λ (Set.range (a' i)) := fun i hi =>
      gen_transfer _ (hinj i hi) (a' i) s (by rw [hA' i hi]; exact gen i (by omega))
    have ind' : ∀ i < N, ∀ r : ι i → Λ, ∑ j, r j • a' i j = 0 → ∀ j, s * r j = 0 := fun i hi =>
      ind_transfer _ (a' i) s (by rw [hA' i hi]; exact ind i (by omega))
    have IH := ih K₁ a' gen' ind' m w
    have hmap : kunnethSpan q ι K₁ a' N m ≤
        (kunnethSpan q ι K a (N + 1) m).comap (TY.a.lcomp (g := 𝟙 _) m m (done Λ Y) (𝟙 _) (by simp) (by omega)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, j, n, hn, y, rfl⟩
      refine Submodule.subset_span ⟨i, by omega, j, n, hn, y, ?_⟩
      simp only [DerivedArrowOver.lcomp_apply]
      rw [← DerivedArrowOver.assoc1 (a := i) (b := m) (c := m) _ _ _ (by omega) (by omega) (by omega)]
      congr 1
      apply DerivedArrowOver.pull_uniq q (DerivedArrowOver.u q) (DerivedArrowOver.cst_isCartesianOfDegree _)
      rw [DerivedArrowOver.pull_comp q (DerivedArrowOver.cartesianArrow q K) (DerivedArrowOver.cartesianArrow q K₁) (DerivedArrowOver.u q) hArr.a (DerivedArrowOver.act_pull q _ _) (by omega), ha' i hi j,
        DerivedArrowOver.act_pull]
    have hz : s ^ (2 * (N + 1)) • z = s ^ (2 * N) • ∑ j, (At j).comp (y j) (𝟙 Y) m +
        TY.a.comp (s ^ (2 * N) • w) (𝟙 Y) m := by
      rw [DerivedArrowOver.comp_smul, hw, smul_sub, add_sub_cancel, smul_smul]
      congr 1; ring
    rw [hz]
    refine add_mem (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ => Submodule.subset_span
      ⟨N, by omega, j, m - N, by omega, y j, rfl⟩)) (hmap IH)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y : SmallScheme₂}
namespace DerivedArrowOver
theorem act_comp_puL {f : X ⟶ Y} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f 0 K L) {i n m : ℤ} (c : EtaleHypercohomology L i)
    (y : EtaleHypercohomology (done Λ Y) n) (h : i + n = m) :
    φ.act (c.comp y (𝟙 Y) m) m = (φ.act c i).comp (puL Λ f n y) (𝟙 X) m := by
  apply ((cst_isCartesianOfDegree (f := f) (ModuleCat.of Λ Λ)).bij (𝟙 X) f (by simp) m m (by omega) K).1
  simp only
  rw [act_comp_u φ _ (by omega)]
  rw [comp_assoc (ef := 𝟙 X) (fg := f) (efg := f) (a := m) (b := n) (c := m) (φ.act c i) (puL Λ f n y) (u f)
    (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)]
  have e1 : (puL Λ f n y).comp (u f) f n = (u f).comp y f n := act_comp_u (u f) y (by omega)
  rw [e1, ← comp_assoc (ef := f) (fg := f) (efg := f) (a := i) (b := n) (c := m) (φ.act c i) (u f) y
    (by simp) (by simp) (by simp) (by omega) (by omega) (by omega), act_comp_u φ c (by omega),
    comp_assoc (ef := f) (fg := 𝟙 Y) (efg := f) (a := i) (b := m) (c := m) φ c y
    (by simp) (by simp) (by simp) (by omega) (by omega) (by omega)]
end DerivedArrowOver
variable {κ : Type} [Field κ] [IsAlgClosed κ]
theorem kunneth_mem_span_box [IsQuasiCompactSeparated X] [IsQuasiCompactSeparated Y] {p : X ⟶ Sp κ} (hp : UniversalPushforwardBaseChange Λ p) {q : Y ⟶ Sp κ} {p₁ : W ⟶ X} {p₂ : W ⟶ Y}
    (sq : IsPullback p₁ p₂ p q) (e : ℕ) (he : ∀ n : ℤ, e < n → Subsingleton (EtaleHypercohomology (done Λ X) n)) (ι : ℕ → Type)
    [∀ i, Fintype (ι i)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) i) (s : Λ)
    (gen : ∀ i ≤ e, ∀ x : EtaleHypercohomology (done Λ X) i, s • x ∈ Submodule.span Λ (Set.range (a i)))
    (ind : ∀ i ≤ e, ∀ r : ι i → Λ, ∑ j, r j • a i j = 0 → ∀ j, s * r j = 0) (m : ℤ) (z : EtaleHypercohomology (done Λ W) m) :
    s ^ (2 * (e + 1)) • z ∈ Submodule.span Λ {w | ∃ (i : ℕ) (_ : i ≤ e) (j : ι i) (n : ℤ) (h : i + n = m)
      (y : EtaleHypercohomology (done Λ Y) n), w = box p₁ p₂ (a i j) y m h} := by
  obtain ⟨K, φ, hKge, hφ⟩ := DerivedArrowOver.exists_push p (done Λ X) 0
  have hac := hφ.acyc
  have hKle : K.IsLE (((e + 1 : ℕ) : ℤ) - 1) := by
    refine (isLE_iff_hypercohomology K _).2 fun n hn => ?_
    have := he n (by push_cast at hn; omega)
    exact (hac n n (by omega)).1.subsingleton
  have hsurj : ∀ i : ℕ, ∀ j, ∃ c : EtaleHypercohomology K i, φ.act c i = a i j := fun i j => (hac i i (by omega)).2 (a i j)
  choose at' hat using hsurj
  have hA : ∀ i : ℕ, (φ.actLinearMap (i : ℤ) i (by omega)) ∘ at' i = a i := fun i => funext fun j => hat i j
  have gen' : ∀ i < e + 1, ∀ x : EtaleHypercohomology K i, s • x ∈ Submodule.span Λ (Set.range (at' i)) := fun i hi =>
    gen_transfer _ (hac i i (by omega)).1 (at' i) s (by rw [hA i]; exact gen i (by omega))
  have ind' : ∀ i < e + 1, ∀ r : ι i → Λ, ∑ j, r j • at' i j = 0 → ∀ j, s * r j = 0 := fun i hi =>
    ind_transfer _ (at' i) s (by rw [hA i]; exact ind i (by omega))
  obtain ⟨φ', hbc⟩ := exists_isBC sq φ (DerivedArrowOver.u p₁) (DerivedArrowOver.cartesianArrow q K) (DerivedArrowOver.cst_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hφ' : φ'.IsPush := (hp.baseChangeAlong_of_properBaseChange q) φ' φ _ _ hbc (bounded_single₂ _) hφ
  obtain ⟨z₀, rfl⟩ := (hφ'.acyc m m (by omega)).2 z
  have hk := pow_smul_mem_kunnethSpan q ι s (e + 1) K at' gen' ind' m z₀
  have hle : kunnethSpan q ι K at' (e + 1) m ≤ (Submodule.span Λ {w | ∃ (i : ℕ) (_ : i ≤ e) (j : ι i) (n : ℤ)
      (h : i + n = m) (y : EtaleHypercohomology (done Λ Y) n), w = box p₁ p₂ (a i j) y m h}).comap (φ'.actLinearMap m m (by omega)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, j, n, hn, y, rfl⟩
    refine Submodule.subset_span ⟨i, by omega, j, n, hn, y, ?_⟩
    simp only [DerivedArrowOver.actL_apply']
    rw [DerivedArrowOver.act_comp_puL φ' _ y hn, DerivedArrowOver.act_act φ' (DerivedArrowOver.cartesianArrow q K) (at' i j) (ef := p₁ ≫ p) (a := i) (b := i) (d := 0) sq.w.symm (by omega)
      (by omega) (by omega), hbc.w, ← DerivedArrowOver.act_act (DerivedArrowOver.u p₁) φ (at' i j) (a := i) (b := i) (d := 0) rfl (by omega) (by omega) (by omega), hat]
    rfl
  have := hle hk
  simpa [DerivedArrowOver.actL_apply'] using this
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
theorem bdd_one (X : SmallScheme₂) : Bdd (done Λ X) := bounded_single₂ _
theorem id_preimage_subset {Z : Set X} : (𝟙 X : X ⟶ X) ⁻¹' Z ⊆ Z := fun _ h => h
theorem isCart_unit (f : X ⟶ Y) : (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) _).IsCartesianOfDegree := DerivedArrowOver.cst_isCartesianOfDegree _
theorem unitArrow_comp (f : X ⟶ Y) (g : Y ⟶ T) {fg} (h : f ≫ g = fg) :
    (DerivedArrowOver.u f : DerivedArrowOver f 0 (done Λ X) _).comp (DerivedArrowOver.u g) fg 0 = DerivedArrowOver.u fg := DerivedArrowOver.cst_comp _ h
theorem aa {e : W ⟶ X} {f : X ⟶ Y} {n : ℤ} {J : D Λ W} {K : D Λ X} {L : D Λ Y} (α : DerivedArrowOver e 0 J K) (φ : DerivedArrowOver f 0 K L)
    (c : EtaleHypercohomology L n) {ef} (h : e ≫ f = ef) : α.act (φ.act c n) n = (α.comp φ ef 0).act c n :=
  DerivedArrowOver.act_act _ _ _ h (zero_add n) (zero_add n) (zero_add 0)
abbrev pt (Ω : Type) [Field Ω] : Sp Ω := IsLocalRing.closedPoint Ω
theorem range_pt {Ω : Type} [Field Ω] (x : Sp Ω ⟶ X) : Set.range x = {x (pt Ω)} := by
  ext p; constructor
  · rintro ⟨q, rfl⟩; rw [Subsingleton.elim q (pt Ω)]; rfl
  · rintro rfl; exact ⟨_, rfl⟩
section
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω] {n : ℤ}
theorem eq_zero_fin (f : X ⟶ Sp Ω) [IsFinite f] {K : D Λ X} (η : EtaleHypercohomology K n)
    (h : ∀ a : Sp Ω ⟶ X, a ≫ f = 𝟙 _ → η ∈ G0 a K n) : η = 0 :=
  (HH_finite_scheme_bijective_points f K n).2.1 (funext fun a => (h a.1 a.2).trans (act_zero _ _).symm)
theorem g0_fin {c : C ⟶ X} [IsFinite c] {K : D Λ C} {L : D Λ X} {Φ : DerivedArrowOver c 0 K L} (hΦ : Φ.IsPush) (hK : Bdd K)
    (x : Sp Ω ⟶ X) (w : EtaleHypercohomology L n) (h : ∀ z : Sp Ω ⟶ C, z ≫ c = x → Φ.act w n ∈ G0 z K n) : w ∈ G0 x L n := by
  have sq := IsPullback.of_hasPullback c x
  obtain ⟨φ, hb⟩ := exists_isBC sq Φ (DerivedArrowOver.cartesianArrow _ K) (DerivedArrowOver.cartesianArrow x L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p := baseChangeAlong_integral c x _ _ _ _ hb hK hΦ
  refine (p.acyc n n (zero_add n)).1 (?_ : φ.act ((DerivedArrowOver.cartesianArrow x L).act w n) n = φ.act 0 n)
  rw [act_zero, aa _ _ _ sq.w.symm, hb.w, ← aa _ _ _ rfl]
  refine eq_zero_fin (pullback.snd c x) _ fun a ha => G0.pull rfl (h _ ?_) _
  rw [Category.assoc, sq.w, ← Category.assoc, ha, Category.id_comp]
theorem eq_zero_supp (f : X ⟶ Sp Ω) [IsProper f] {Z : Set X} (hZ : IsClosed Z) (hf : Z.Finite) {K : D Λ X}
    (hv : VanOn K Zᶜ) (η : EtaleHypercohomology K n) (h : ∀ x : Sp Ω ⟶ X, x ≫ f = 𝟙 _ → x (pt Ω) ∈ Z → η ∈ G0 x K n) : η = 0 := by
  let i := (Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι
  have hr : Set.range i = Z := by simp [i]
  have : Finite (Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subscheme :=
    Set.finite_univ_iff.1 (Set.Finite.of_finite_image (f := i) (by rw [Set.image_univ, hr]; exact hf)
      i.isClosedEmbedding.injective.injOn)
  have : LocallyQuasiFinite (i ≫ f) := .of_finite_preimage_singleton _ fun _ => Set.toFinite _
  have : IsFinite (i ≫ f) := .of_isProper_of_locallyQuasiFinite _
  have p := (DerivedArrowOver.cart_isCartesianOfDegree i K).isPush_closed (hr.symm ▸ hv)
  refine (p.acyc n n (zero_add n)).1 (?_ : (DerivedArrowOver.cartesianArrow i K).act η n = (DerivedArrowOver.cartesianArrow i K).act 0 n)
  rw [act_zero]
  refine eq_zero_fin (i ≫ f) _ fun a ha => G0.pull rfl (h _ (by simpa using ha) ?_) _
  exact hr.le ⟨a (pt Ω), by simp⟩
omit [IsAlgClosed Ω] in
theorem g0_scal {Z : Set Y} (hZ : IsClosed Z) (S : RS Z (done Λ Y)) (y : EtaleHypercohomology (done Λ Y) 0) (z : Sp Ω ⟶ Y) (r : Λ)
    (h : (DerivedArrowOver.u z).act y 0 = r • DerivedArrowOver.id _) (ρ : EtaleHypercohomology S.R n) :
    (S.map S y id_preimage_subset).act ρ n - r • ρ ∈ G0 z S.R n := by
  set y' := y + (-r) • DerivedArrowOver.id _ with hy
  have e : (S.map S y' id_preimage_subset).act ρ n = (S.map S y id_preimage_subset).act ρ n - r • ρ := by
    rw [hy, RS.map_add, RS.map_smul, RS.map_id, DerivedArrowOver.add_act _ _ _ (zero_add n), DerivedArrowOver.smul_act _ _ _ (zero_add n), id_act,
      neg_smul, sub_eq_add_neg]
  have h0 : lcEquiv Y _ y' (z (pt Ω)) = 0 := by
    have := lcEquiv_act z (ModuleCat.of Λ Λ) y (pt Ω)
    rw [show (DerivedArrowOver.cst z _).act y 0 = _ from h] at this
    simp only [hy, map_add, map_smul, LocallyConstant.add_apply, LocallyConstant.smul_apply] at this ⊢
    rw [← this]; erw [lcEquiv_id, lcEquiv_id]; simp
  let V : Y.Opens := ⟨lcEquiv Y _ y' ⁻¹' {0}, (lcEquiv Y _ y').isLocallyConstant _⟩
  have h1 : (DerivedArrowOver.u V.ι).act y' 0 = 0 := (lcEquiv V (ModuleCat.of Λ Λ)).injective (by
    ext p
    rw [lcEquiv_act, map_zero]
    exact p.2)
  have h2 : (DerivedArrowOver.u V.ι).comp y' V.ι 0 = 0 := by rw [← DerivedArrowOver.act_comp_u _ _ (zero_add 0), h1, DerivedArrowOver.zero_comp]
  obtain ⟨S'⟩ := RS.nonempty (hZ.preimage V.ι.continuous) (bdd_one (Λ := Λ) V)
  have hr : Set.range z ⊆ Set.range V.ι := by rw [range_pt]; simpa [V] using h0
  rw [← e]
  refine G0.of_pull (IsOpenImmersion.lift_fac V.ι z hr)
    (RS.map_isCartesianOfDegree_of_bcAlong S' S (isCart_unit V.ι) rfl (baseChangeAlong_etale _ _)) ?_
  rw [RS.map_act S' S S (Category.comp_id _) _ _ _ _ Set.Subset.rfl, h2, RS.map_zero, zero_act]
  exact zero_mem _
end
theorem acyc_of_isCartesianOfDegree_of_vanOn {E B L : SmallScheme₂} (ε : E ⟶ B) (σ : L ⟶ E) [IsClosedImmersion σ] [IsClosedImmersion (σ ≫ ε)]
    {K' : D Λ E} {K : D Λ B} {χ : DerivedArrowOver ε 0 K' K} (hχ : χ.IsCartesianOfDegree) (hv' : VanOn K' (Set.range σ)ᶜ)
    (hv : VanOn K (Set.range (σ ≫ ε))ᶜ) : χ.Acyc :=
  DerivedArrowOver.Acyc.of_comp_left (ef := σ ≫ ε) (d := 0) rfl rfl
    (((DerivedArrowOver.cart_isCartesianOfDegree σ K').comp hχ _ _).isPush_closed hv).acyc ((DerivedArrowOver.cart_isCartesianOfDegree σ K').isPush_closed hv').acyc
theorem homotopy_invariance_with_supports {l k : ℕ} [Coef Λ l k] {V B E L V' : SmallScheme₂} [IsQuasiCompactSeparated V] (hl : Inv l V) {pr : B ⟶ V} {s : Γ(B, ⊤)}
    (hB : IsAffineLineOver pr s) {Z : Set V} (hZ : IsClosed Z) (ε : E ⟶ B) [Etale ε] (σ : L ⟶ E) [IsClosedImmersion σ]
    [IsClosedImmersion (σ ≫ ε)] (h₁ : Set.range σ = (ε ≫ pr) ⁻¹' Z) (h₂ : Set.range (σ ≫ ε) = pr ⁻¹' Z)
    (σ₀ σ₁ : V' ⟶ E) (h : σ₀ ≫ ε ≫ pr = σ₁ ≫ ε ≫ pr) (SE : RS ((ε ≫ pr) ⁻¹' Z) (done Λ E)) {Z' : Set V'}
    (S' : RS Z' (done Λ V')) (k₀ k₁) (k₂ : (σ₁ ≫ ε ≫ pr) ⁻¹' Z ⊆ Z') {n : ℤ} (b : EtaleHypercohomology SE.R n) :
    (S'.map SE (DerivedArrowOver.u σ₀) k₀).act b n = (S'.map SE (DerivedArrowOver.u σ₁) k₁).act b n := by
  obtain ⟨SV⟩ := RS.nonempty hZ (bdd_one (Λ := Λ) V)
  obtain ⟨SB⟩ := RS.nonempty (hZ.preimage pr.continuous) (bdd_one (Λ := Λ) B)
  have e : ε ⁻¹' (pr ⁻¹' Z) = (ε ≫ pr) ⁻¹' Z := by ext; simp
  have a₁ := acyc_of_isCartesianOfDegree_of_vanOn ε σ (RS.map_isCartesianOfDegree_of_bcAlong SE SB (isCart_unit ε) e (baseChangeAlong_etale _ _)) (by rw [h₁]; exact SE.van) (by rw [h₂]; exact SB.van)
  have a₂ := (RS.map_push SB SV (hB.isPush hl (isCart_unit pr) (bdd_one _)) rfl).acyc
  obtain ⟨b', rfl⟩ := (a₁ n n (zero_add n)).2 b
  obtain ⟨ω, rfl⟩ := (a₂ n n (zero_add n)).2 b'
  dsimp only
  rw [RS.map_act SE SB SV rfl _ _ _ _ Set.Subset.rfl, RS.map_act S' SE SV h _ _ _ _ k₂, RS.map_act S' SE SV rfl _ _ _ _ k₂,
    unitArrow_comp _ _ rfl, unitArrow_comp _ _ h, unitArrow_comp _ _ rfl]
theorem exists_lift {e e' : ℤ} (he' : e + e = e') (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) {t' : EtaleHypercohomology (done Λ W) e' →ₗ[Λ] Λ}
    (ht' : Perfect t') {Δ : X ⟶ W} [IsClosedImmersion Δ] {δ : EtaleHypercohomology (done Λ W) e} (hδ : IsDiag he' t t' Δ δ)
    (S : RS (Set.range Δ) (done Λ W)) : ∃ b : EtaleHypercohomology S.R e, S.T.a.act b e = δ := by
  obtain ⟨Q, φ, hφ, h1, h2⟩ := exists_push_integral Δ (done Λ X)
  have := h1 0 inferInstance
  have := h2 0 inferInstance
  obtain ⟨υ, hυ⟩ := (hφ 0 0 rfl _).2 (DerivedArrowOver.u Δ)
  obtain ⟨β, hβ⟩ := (ht' Q 0 0 e e he').2 (t ∘ₗ φ.actLinearMap e e)
  obtain ⟨β', rfl⟩ := (S.up (𝟙 W) hφ.vanOn_closed id_preimage_subset e).2 β
  dsimp only at hυ hβ
  refine ⟨β'.comp υ (𝟙 W) e, (ht' (done Λ W) 0 0 e e he').1 (LinearMap.ext fun z => ?_)⟩
  have h3 := LinearMap.congr_fun hβ (υ.act z e)
  change t' (DerivedArrowOver.act _ _ _) = t (φ.act _ _) at h3
  change t' (DerivedArrowOver.act _ _ _) = t' (DerivedArrowOver.act _ _ _)
  rw [aa _ _ _ (Category.comp_id _), hυ, DerivedArrowOver.act_act _ _ _ (Category.comp_id _) (zero_add e) he' (add_zero e)] at h3
  rw [DerivedArrowOver.act_id_map δ _ he', hδ z, DerivedArrowOver.act_id_map S.T.a _ (zero_add e),
    ← DerivedArrowOver.comp_assoc S.T.a β' υ (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (zero_add e)
      (add_zero e) (add_zero e)]
  exact h3
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
theorem preimage_subset_preimage_preimage_of_comp {a : Y ⟶ X} {b : W ⟶ Y} {ba : W ⟶ X} (e : b ≫ a = ba) {Z : Set X} : ba ⁻¹' Z ⊆ b ⁻¹' (a ⁻¹' Z) := by
  subst e; intro p h; simpa using h
theorem exists_fn {Ω : Type} [Field Ω] [IsAlgClosed Ω] (f : X ⟶ Sp Ω) [IsFinite f] (μ : (Sp Ω ⟶ X) → Λ) :
    ∃ y : EtaleHypercohomology (done Λ X) 0, ∀ a : Sp Ω ⟶ X, a ≫ f = 𝟙 _ → (DerivedArrowOver.u a).act y 0 = μ a • DerivedArrowOver.id _ := by
  have H : ∀ a : Sp Ω ⟶ X, ∃ v : EtaleHypercohomology ((derivedEtalePullback Λ a).obj (done Λ X)) 0, ∀ y : EtaleHypercohomology (done Λ X) 0,
      (DerivedArrowOver.cartesianArrow a _).act y 0 = v → (DerivedArrowOver.u a).act y 0 = μ a • DerivedArrowOver.id _ := fun a => by
    obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree a (done Λ X)).bij (𝟙 _) a (by simp) 0 0 rfl _).2 (DerivedArrowOver.u a)
    dsimp only at hα
    have : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := a) (k := 0) (by simp) rfl (hα ▸ isCart_unit a) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    obtain ⟨v, hv⟩ := (((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 this).acyc 0 0 rfl).2 (μ a • DerivedArrowOver.id _)
    exact ⟨v, fun y hy => by rw [← hα, ← aa _ _ _ (Category.id_comp _), hy]; exact hv⟩
  choose v hv using H
  obtain ⟨y, hy⟩ := (HH_finite_scheme_bijective_points f (done Λ X) 0).2.2 fun a => v a.1
  exact ⟨y, fun a ha => hv a y (congrFun hy ⟨a, ha⟩)⟩
theorem u_act_id (a : Y ⟶ X) : (DerivedArrowOver.u a).act (DerivedArrowOver.id (done Λ X)) 0 = DerivedArrowOver.id _ :=
  ((isCart_unit a).bij (𝟙 _) a (by simp) 0 0 rfl _).1 (by
    dsimp only; rw [DerivedArrowOver.act_comp_u _ _ (zero_add 0), DerivedArrowOver.comp_id, DerivedArrowOver.id_comp])
variable {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem exists_sec (hφ : φ.IsPush) (x : Sp Ω ⟶ X) (hx : AcycMap Λ x) {m : (Sp Ω ⟶ C) → Λ} (hm : IsWt φ τ x m)
    (μ : (Sp Ω ⟶ C) → Λ) : ∃ s : EtaleHypercohomology P 0, τ.comp s (𝟙 X) 0 = (∑ᶠ z ∈ {z : Sp Ω ⟶ C | z ≫ c = x}, m z * μ z) • DerivedArrowOver.id _ ∧
      ∀ z : Sp Ω ⟶ C, z ≫ c = x → (DerivedArrowOver.u z).act (φ.act s 0) 0 = μ z • DerivedArrowOver.id _ := by
  have sq := IsPullback.of_hasPullback c x
  set g := pullback.fst c x
  set c' := pullback.snd c x
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.u g) (DerivedArrowOver.cartesianArrow x P) (isCart_unit _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p := baseChangeAlong_integral c x _ _ _ _ hb (bdd_one _) hφ
  obtain ⟨y, hy⟩ := exists_fn (Λ := Λ) c' fun a => μ (a ≫ g)
  obtain ⟨w, rfl⟩ := (p.acyc 0 0 rfl).2 y
  obtain ⟨s, rfl⟩ := (hx P (hφ.bdd (bdd_one _)) 0 0 rfl).2 w
  dsimp only at hy
  obtain ⟨τ', hτ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree x P).bij (𝟙 _) x (by simp) 0 0 rfl _).2 ((DerivedArrowOver.u x).comp τ x 0)
  have h := hm φ' _ hb τ' hτ' 0 ((DerivedArrowOver.cartesianArrow x P).act s 0)
  refine ⟨s, ((hx.acyc (isCart_unit x) (bdd_one _)) 0 0 rfl).1 ?_, fun z hz => ?_⟩
  · dsimp only at hτ' ⊢
    rw [← DerivedArrowOver.act_id_map τ s (zero_add 0), aa _ _ _ (Category.comp_id _), ← hτ', ← aa _ _ _ (Category.id_comp _), h]
    have := (HH_finite_scheme_bijective_points c' (done Λ _) 0).1
    let e : {a : Sp Ω ⟶ pullback c x // a ≫ c' = 𝟙 _} ≃ {z : Sp Ω ⟶ C // z ≫ c = x} :=
      { toFun := fun a => ⟨a.1 ≫ g, by rw [Category.assoc, sq.w, ← Category.assoc, a.2, Category.id_comp]⟩
        invFun := fun z => ⟨sq.lift z.1 (𝟙 _) (by simpa using z.2), sq.lift_snd _ _ _⟩
        left_inv := fun a => Subtype.ext (sq.hom_ext (by simp) (by simp [a.2]))
        right_inv := fun z => Subtype.ext (by simp) }
    have e1 : (∑ᶠ z ∈ {z : Sp Ω ⟶ C | z ≫ c = x}, m z * μ z) =
        ∑ᶠ a : {a : Sp Ω ⟶ pullback c x // a ≫ c' = 𝟙 _}, m (a.1 ≫ g) * μ (a.1 ≫ g) := by
      rw [← finsum_set_coe_eq_finsum_mem]
      exact (finsum_comp_equiv e (f := fun z => m z.1 * μ z.1)).symm
    rw [e1, show (DerivedArrowOver.u x).act (_ • DerivedArrowOver.id (done Λ X)) 0 = _ from ((DerivedArrowOver.u x).actLinearMap 0 0).map_smul _ _,
      finsum_smul' (Set.toFinite _)]
    refine finsum_congr fun a => ?_
    rw [hy a.1 a.2, smul_smul]
    exact congrArg _ (u_act_id x).symm
  · have := hy (sq.lift z (𝟙 _) (by simpa using hz)) (sq.lift_snd _ _ _)
    rw [aa φ' _ _ sq.w.symm, hb.w, ← aa _ _ _ rfl, aa (DerivedArrowOver.u _) (DerivedArrowOver.u g) _ (sq.lift_fst _ _ _), unitArrow_comp, sq.lift_fst] at this
    exact this
theorem proj_acyc (hφ : φ.IsPush) (x : Sp Ω ⟶ X) (hx : AcycMap Λ x) {m : (Sp Ω ⟶ C) → Λ} (hm : IsWt φ τ x m)
    (μ : (Sp Ω ⟶ C) → Λ) {Z : Set X} (hZ : IsClosed Z) (SX : RS Z (done Λ X)) (SP : RS Z P)
    (SC : RS (c ⁻¹' Z) (done Λ C)) {n : ℤ} (θ : EtaleHypercohomology SX.R n) (w : EtaleHypercohomology SP.R n)
    (h : ∀ z : Sp Ω ⟶ C, z ≫ c = x → (SC.map SP φ Set.Subset.rfl).act w n -
      μ z • (SC.map SX (DerivedArrowOver.u c) Set.Subset.rfl).act θ n ∈ G0 z SC.R n) :
    (SX.map SP τ id_preimage_subset).act w n - (∑ᶠ z ∈ {z : Sp Ω ⟶ C | z ≫ c = x}, m z * μ z) • θ ∈ G0 x SX.R n := by
  obtain ⟨s, h1, h2⟩ := exists_sec hφ x hx hm μ
  have k : w - (SP.map SX s id_preimage_subset).act θ n ∈ G0 x SP.R n := by
    refine g0_fin (RS.map_push SC SP hφ rfl) SC.bR x _ fun z hz => ?_
    rw [show (SC.map SP φ _).act (w - _) n = _ from ((SC.map SP φ Set.Subset.rfl).actLinearMap n n).map_sub _ _]
    change (SC.map SP φ Set.Subset.rfl).act w n - (SC.map SP φ Set.Subset.rfl).act _ n ∈ _
    rw [RS.map_act SC SP SX (Category.comp_id _) _ _ _ _ Set.Subset.rfl, ← DerivedArrowOver.act_comp_u φ s (zero_add 0),
      ← RS.map_act SC SC SX (Category.id_comp _) _ _ id_preimage_subset Set.Subset.rfl]
    have := sub_mem (h z hz) (g0_scal (hZ.preimage c.continuous) SC _ z _ (h2 z hz)
      ((SC.map SX (DerivedArrowOver.u c) Set.Subset.rfl).act θ n))
    rwa [sub_sub_sub_cancel_right] at this
  have := G0.pull (Category.comp_id x) k (SX.map SP τ id_preimage_subset)
  rw [show (SX.map SP τ _).act (w - _) n = _ from ((SX.map SP τ id_preimage_subset).actLinearMap n n).map_sub _ _] at this
  change (SX.map SP τ id_preimage_subset).act w n - (SX.map SP τ id_preimage_subset).act _ n ∈ _ at this
  rwa [RS.map_act SX SP SX (Category.comp_id _) _ _ _ _ id_preimage_subset, h1, RS.map_smul, RS.map_id,
    DerivedArrowOver.smul_act _ _ _ (zero_add n), id_act] at this
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
open IsLocalRing
section
variable {Ω : Type} [Field Ω]
def ev (z : Sp Ω ⟶ X) : Γ(X, ⊤) →+* Ω := (Scheme.ΓSpecIso (.of Ω)).hom.hom.comp z.appTop.hom
theorem ev_comp (z : Sp Ω ⟶ X) (a : X ⟶ Y) (t : Γ(Y, ⊤)) : ev (z ≫ a) t = ev z (fn a t) := by
  simp [ev]; rfl
theorem ev_inj {z : Sp Ω ⟶ X} {z' : Sp Ω ⟶ Y} {t t'} (h : ev z t = ev z' t') : fn z t = fn z' t' :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of Ω)).hom).1 h
theorem ev_ne (z : Sp Ω ⟶ X) (t : Γ(X, ⊤)) : ev z t ≠ 0 ↔ z (pt Ω) ∈ X.basicOpen t := by
  rw [← isUnit_iff_ne_zero]
  change IsUnit ((Scheme.ΓSpecIso (.of Ω)).hom.hom (z.appTop t)) ↔ pt Ω ∈ z ⁻¹ᵁ X.basicOpen t
  have := isLocalHom_of_isIso (Scheme.ΓSpecIso (.of Ω)).hom
  rw [isUnit_map_iff, Scheme.preimage_basicOpen_top, Scheme.mem_basicOpen_top]
  exact ⟨fun h => h.map _, fun h => RingedSpace.isUnit_of_isUnit_germ (Sp Ω).toRingedSpace ⊤ _ fun p _ => by
    obtain rfl := Subsingleton.elim (α := Sp Ω) p (pt Ω); exact h⟩
theorem eq_of_pt {κ : Type} [Field κ] {f : X ⟶ Sp κ} {x : Sp κ ⟶ X} (hx : x ≫ f = 𝟙 _) [IsClosedImmersion x]
    (a : Sp Ω ⟶ X) (h : a (pt Ω) = x (pt κ)) : a = (a ≫ f) ≫ x := by
  have : Surjective (pullback.fst a x) := ⟨by
    rw [← Set.range_eq_univ, Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun p => ⟨pt κ, by rw [Subsingleton.elim p (pt Ω), h]⟩⟩
  have : IsIso (pullback.fst a x) := isIso_of_isClosedImmersion_of_surjective _
  rw [← cancel_epi (pullback.fst a x)]
  simp only [pullback.condition_assoc, Category.assoc, reassoc_of% hx, pullback.condition]
theorem kill {ι : Type} [Fintype ι] [DecidableEq ι] {r s : Ω} {A : Matrix ι ι Ω} {a b : ι → Ω}
    (h : ∀ i, r * a i = ∑ j, A i j * b j) (h' : ∀ i, b i = s * a i) (hd : (r • (1 : Matrix ι ι Ω) - s • A).det ≠ 0) :
    b = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hd (funext fun i => ?_)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change r * b i - s * ∑ j, A i j * b j = 0
  rw [← h, h' i]; ring
end
theorem exists_field_point_of_mem_range (H : Y ⟶ W) (Δ : X ⟶ W) (e : Y) (h : H e ∈ Set.range Δ) :
    ∃ (Ω : Type) (_ : Field Ω) (a : Sp Ω ⟶ Y) (y : Sp Ω ⟶ X), a (pt Ω) = e ∧ a ≫ H = y ≫ Δ := by
  obtain ⟨p, rfl⟩ : e ∈ Set.range (pullback.fst H Δ) := by rw [Scheme.Pullback.range_fst]; exact h
  exact ⟨(pullback H Δ).residueField p, inferInstance, Scheme.fromSpecResidueField _ p ≫ pullback.fst _ _,
    Scheme.fromSpecResidueField _ p ≫ pullback.snd _ _,
    congrArg (pullback.fst H Δ) (Scheme.fromSpecResidueField_apply p _), by simp [pullback.condition]⟩
theorem iso_open (g : X ⟶ Y) [LocallyQuasiFinite g] (x : X) :
    ∃ O : X.Opens, x ∈ O ∧ ∀ y ∈ O, g y = g x → y = x := by
  obtain ⟨O, hO, e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 (g.isDiscrete_preimage_singleton (g x)) x rfl
  exact ⟨⟨O, hO⟩, (e.ge rfl).1, fun y hy h => e.le ⟨hy, h⟩⟩
theorem map_maximalIdeal_stalkMap_comp (a : X ⟶ Y) (b : Y ⟶ T) (p : X) : (maximalIdeal _).map ((a ≫ b).stalkMap p).hom =
    ((maximalIdeal _).map (b.stalkMap (a p)).hom).map (a.stalkMap p).hom := by
  rw [Scheme.Hom.stalkMap_comp, Ideal.map_map]; rfl
theorem map_maximalIdeal_stalkMap_of_etale (h : X ⟶ Y) [Etale h] (p : X) : (maximalIdeal _).map (h.stalkMap p).hom = maximalIdeal _ := by
  have h1 := FormallyUnramified.stalkMap h p
  have h2 := LocallyOfFiniteType.stalkMap h p
  algebraize [(h.stalkMap p).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (h p)) (X.presheaf.stalk p)) :=
    inferInstanceAs <| IsLocalHom (h.stalkMap p).hom
  exact Algebra.FormallyUnramified.map_maximalIdeal
theorem contr_pre {γ c : C ⟶ X} (v : Y ⟶ C) (p : Y) (h : Contr γ c (v p)) : Contr (v ≫ γ) (v ≫ c) p := by
  unfold Contr at *
  rw [map_maximalIdeal_stalkMap_comp, map_maximalIdeal_stalkMap_comp]
  refine (Ideal.map_mono h).trans ?_
  rw [Ideal.map_mul]
  have hl : IsLocalHom (v.stalkMap p).hom := inferInstance
  exact Ideal.mul_mono_left (((local_hom_TFAE (v.stalkMap p).hom).out 1 3).1 hl)
theorem contr_post {γ c : C ⟶ X} (h : X ⟶ Y) [Etale h] (p : C) : Contr (γ ≫ h) (c ≫ h) p ↔ Contr γ c p := by
  unfold Contr
  rw [map_maximalIdeal_stalkMap_comp, map_maximalIdeal_stalkMap_comp, map_maximalIdeal_stalkMap_of_etale h, map_maximalIdeal_stalkMap_of_etale h]
def van [IsAffine X] (p : X) : Ideal Γ(X, ⊤) := ((isAffineOpen_top X).primeIdealOf ⟨p, trivial⟩).asIdeal
instance [IsAffine X] (p : X) : (van p).IsPrime := PrimeSpectrum.isPrime _
theorem van_loc [IsAffine X] (p : X) : letI := (X.presheaf.germ ⊤ p trivial).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk p) (van p) := (isAffineOpen_top X).isLocalization_stalk ⟨p, trivial⟩
theorem mem_van [IsAffine X] {p : X} {t : Γ(X, ⊤)} : t ∈ van p ↔ p ∉ X.basicOpen t := by
  let := (X.presheaf.germ ⊤ p trivial).hom.toAlgebra
  have := van_loc p
  rw [Scheme.mem_basicOpen_top]
  exact not_iff_comm.1 (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk p) (van p) t).symm |>.symm
theorem van_map [IsAffine X] (p : X) : (van p).map (X.presheaf.germ ⊤ p trivial).hom = maximalIdeal _ := by
  let := (X.presheaf.germ ⊤ p trivial).hom.toAlgebra
  have := van_loc p
  exact IsLocalization.AtPrime.map_eq_maximalIdeal (van p) _
theorem exists_mat [IsAffine X] [IsAffine Y] {a b : X ⟶ Y} {p : X} (hp : a p = b p) (h : Contr a b p) {ι : Type}
    [Fintype ι] (τ : ι → Γ(Y, ⊤)) (hτ : van (b p) = Ideal.span (Set.range τ)) :
    ∃ (r : Γ(X, ⊤)) (A : Matrix ι ι Γ(X, ⊤)), r ∉ van p ∧ (∀ i j, A i j ∈ van p) ∧
      ∀ i, r * fn a (τ i) = ∑ j, A i j * fn b (τ j) := by
  classical
  let := (X.presheaf.germ ⊤ p trivial).hom.toAlgebra
  have := van_loc p
  have g : ∀ (c : X ⟶ Y) t, (c.stalkMap p).hom ((Y.presheaf.germ ⊤ (c p) trivial).hom t) =
      algebraMap Γ(X, ⊤) (X.presheaf.stalk p) (fn c t) := fun c t => Scheme.Hom.germ_stalkMap_apply c ⊤ p trivial t
  have H : ∀ i, ∃ m ∈ (van p).primeCompl, m * fn a (τ i) ∈ van p * Ideal.span (Set.range fun j => fn b (τ j)) := by
    intro i
    rw [← IsLocalization.algebraMap_mem_map_algebraMap_iff _ (X.presheaf.stalk p), Ideal.map_mul, ← g]
    have h1 : τ i ∈ van (a p) := by rw [hp, hτ]; exact Ideal.subset_span ⟨i, rfl⟩
    have h2 := h (Ideal.mem_map_of_mem _ (van_map (a p) ▸ Ideal.mem_map_of_mem _ h1))
    rw [← van_map p, ← van_map (b p), hτ] at h2
    rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp] at h2
    rw [Ideal.map_span, ← Set.range_comp]
    convert h2 using 4
    · exact funext fun j => (g b _).symm
  choose m hm hm' using H
  have H2 : ∀ i, ∃ A : ι → Γ(X, ⊤), (∀ j, A j ∈ van p) ∧ (∏ k, m k) * fn a (τ i) = ∑ j, A j * fn b (τ j) := by
    intro i
    have : (∏ k, m k) * fn a (τ i) ∈ van p • Submodule.span Γ(X, ⊤) (Set.range fun j => fn b (τ j)) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      exact Ideal.mul_mem_left _ _ (hm' i)
    obtain ⟨A, h1, h2⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 this
    exact ⟨A, h1, by rw [← h2, Finsupp.sum_fintype _ _ (by simp)]; rfl⟩
  choose A h1 h2 using H2
  exact ⟨_, A, Submonoid.prod_mem (van p).primeCompl fun k _ => hm k, h1, h2⟩
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
theorem exists_affine_open_neighbourhood_factor {U : SmallScheme₂} (u : U ⟶ X) [IsOpenImmersion u] (γ c : C ⟶ X) (p : C) (hγ : γ p ∈ Set.range u)
    (hc : c p ∈ Set.range u) (O : C.Opens) (hp : p ∈ O) : ∃ (V : SmallScheme₂) (_ : IsAffine V) (v : V ⟶ C)
      (_ : IsOpenImmersion v) (a b : V ⟶ U), p ∈ Set.range v ∧ a ≫ u = v ≫ γ ∧ b ≫ u = v ≫ c ∧ ∀ q, v q ∈ O := by
  obtain ⟨_, ⟨V : C.Opens, hV, rfl⟩, h1, h2⟩ := C.isBasis_affineOpens.exists_subset_of_mem_open
    (show p ∈ (γ ⁻¹ᵁ u.opensRange ⊓ c ⁻¹ᵁ u.opensRange ⊓ O : C.Opens) from ⟨⟨hγ, hc⟩, hp⟩)
    (γ ⁻¹ᵁ u.opensRange ⊓ c ⁻¹ᵁ u.opensRange ⊓ O).isOpen
  refine ⟨V, hV, V.ι, inferInstance, IsOpenImmersion.lift u (V.ι ≫ γ) ?_, IsOpenImmersion.lift u (V.ι ≫ c) ?_,
    ⟨⟨p, h1⟩, rfl⟩, IsOpenImmersion.lift_fac _ _ _, IsOpenImmersion.lift_fac _ _ _, fun q => (h2 q.2).2⟩
  · rintro _ ⟨q, rfl⟩; exact (h2 q.2).1.1
  · rintro _ ⟨q, rfl⟩; exact (h2 q.2).1.2
theorem lift_pt {Ω : Type} [Field Ω] (v : Y ⟶ X) [IsOpenImmersion v] (z : Sp Ω ⟶ X) (h : z (pt Ω) ∈ Set.range v) :
    ∃ z' : Sp Ω ⟶ Y, z' ≫ v = z :=
  ⟨IsOpenImmersion.lift v z (by rw [range_pt]; simpa using h), IsOpenImmersion.lift_fac _ _ _⟩
theorem ev_van {Ω : Type} [Field Ω] [IsAffine X] (z : Sp Ω ⟶ X) (t : Γ(X, ⊤)) : t ∈ van (z (pt Ω)) ↔ ev z t = 0 := by
  rw [mem_van, ← ev_ne, not_not]
theorem map_det' {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] (e : R →+* S) (r s : R)
    (A : Matrix ι ι R) : e (r • (1 : Matrix ι ι R) - s • A).det = (e r • (1 : Matrix ι ι S) - e s • A.map e).det := by
  rw [RingHom.map_det]; congr 1; ext i j
  by_cases h : i = j <;> simp [h]
theorem det_ne {Ω ι : Type} [Field Ω] [Fintype ι] [DecidableEq ι] {r : Ω} (hr : r ≠ 0) (s : Ω) {A : Matrix ι ι Ω}
    (hA : ∀ i j, A i j = 0) : (r • (1 : Matrix ι ι Ω) - s • A).det ≠ 0 := by
  obtain rfl : A = 0 := Matrix.ext hA
  simp [hr]
variable {κ : Type} [Field κ] [IsAlgClosed κ]
omit [IsAlgClosed κ] in
theorem isClosedImmersion_of_section_of_isSeparated {f : X ⟶ Sp κ} [IsSeparated f] {x : Sp κ ⟶ X} (hx : x ≫ f = 𝟙 _) : IsClosedImmersion x := by
  have : IsClosedImmersion (x ≫ f) := by rw [hx]; infer_instance
  exact .of_comp x f
theorem fix_nbhd {f : X ⟶ Sp κ} [IsProper f] {c : C ⟶ X} [IsFinite c] {γ : C ⟶ X} (z : Sp κ ⟶ C)
    (hz : z ≫ c ≫ f = 𝟙 _) (hz' : z ≫ γ = z ≫ c) (hc : Contr γ c (z (pt κ))) :
    ∃ N : C.Opens, z (pt κ) ∈ N ∧ ∀ z' : Sp κ ⟶ C, z' ≫ γ = z' ≫ c → z' (pt κ) ∈ N → c (z' (pt κ)) = c (z (pt κ)) := by
  classical
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, h1, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (c (z (pt κ)))) isOpen_univ
  have : IsAffine U := hU
  have e0 : γ (z (pt κ)) = c (z (pt κ)) := by simpa using congrArg (fun g : Sp κ ⟶ X => g (pt κ)) hz'
  obtain ⟨V, _, v, _, a, b, hp, ha, hb, -⟩ := exists_affine_open_neighbourhood_factor U.ι γ c (z (pt κ)) (by simpa [e0] using h1) (by simpa using h1) ⊤ trivial
  obtain ⟨y, rfl⟩ := lift_pt v z hp
  have fx : ∀ y : Sp κ ⟶ V, (y ≫ v) ≫ γ = (y ≫ v) ≫ c → y ≫ a = y ≫ b := fun y h => by
    rw [← cancel_mono U.ι]; simpa [ha, hb] using h
  have h2 : Contr a b (y (pt κ)) := (contr_post U.ι _).1 (by rw [ha, hb]; exact contr_pre v _ hc)
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ f)
  have : IsNoetherianRing Γ(U.toScheme, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  obtain ⟨n, τ, hτ⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (van (b (y (pt κ)))))
  obtain ⟨r, A, hr, hA, H⟩ := exists_mat (by simpa using congrArg (fun g : Sp κ ⟶ U => g (pt κ)) (fx y hz')) h2 τ hτ.symm
  refine ⟨v ''ᵁ V.basicOpen (r • (1 : Matrix _ _ _) - (1 : Γ(V, ⊤)) • A).det, ⟨y (pt κ), (ev_ne _ _).1 ?_, rfl⟩, ?_⟩
  · rw [map_det']
    exact det_ne (mt (ev_van _ _).2 hr) _ fun i j => (ev_van _ _).1 (hA i j)
  · rintro z' h' ⟨q, hq, e⟩
    obtain ⟨y', rfl⟩ := lift_pt v z' ⟨q, e⟩
    obtain rfl : q = y' (pt κ) := v.isOpenEmbedding.injective e
    have hd := (ev_ne _ _).2 hq
    rw [map_det'] at hd
    have k := kill (a := fun i => ev (y' ≫ a) (τ i)) (b := fun i => ev (y' ≫ b) (τ i)) (fun i => by
      simpa [ev_comp] using congrArg (ev y') (H i)) (fun i => by rw [fx y' h', map_one, one_mul]) hd
    have k2 : van (b (y (pt κ))) ≤ van ((y' ≫ b) (pt κ)) := by
      rw [← hτ, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (ev_van _ _).2 (congrFun k i)
    have : IsClosedImmersion (y ≫ b) := isClosedImmersion_of_section_of_isSeparated (f := U.ι ≫ f) (by simpa [reassoc_of% hb] using hz)
    have hcl := (y ≫ b).isClosedEmbedding.isClosed_range
    rw [range_pt] at hcl
    have k3 : (y' ≫ b) (pt κ) = (y ≫ b) (pt κ) := by
      by_contra hne
      obtain ⟨t, t1, t2⟩ := (isAffineOpen_top U.toScheme).exists_basicOpen_le (V := ⟨_, hcl.isOpen_compl⟩)
        ⟨_, hne⟩ trivial
      exact mem_van.1 (k2 (mem_van.2 fun h => t1 h rfl)) t2
    have : ((y' ≫ b) ≫ U.ι) (pt κ) = ((y ≫ b) ≫ U.ι) (pt κ) := congrArg U.ι k3
    rw [Category.assoc, Category.assoc, hb] at this
    exact this
theorem fix_cover {κ : Type} [Field κ] [IsAlgClosed κ] {f : X ⟶ Sp κ} [IsProper f]
    {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) {Δ : X ⟶ W} (h₁ : Δ ≫ p₁ = 𝟙 X) (h₂ : Δ ≫ p₂ = 𝟙 X)
    {c : C ⟶ X} [IsFinite c] {γ : C ⟶ X} {Γ : C ⟶ W} (g₁ : Γ ≫ p₁ = γ) (g₂ : Γ ≫ p₂ = c)
    (hF : {z : Sp κ ⟶ C | z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c}.Finite) (p : C) (hp : Γ p ∈ Set.range Δ) :
    ∃ z : Sp κ ⟶ C, (z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c) ∧ z (pt κ) = p := by
  have : IsProper p₁ := MorphismProperty.of_isPullback sq.flip ‹IsProper f›
  have : IsClosedImmersion (Δ ≫ p₁) := by rw [h₁]; infer_instance
  have : IsClosedImmersion Δ := .of_comp Δ p₁
  obtain ⟨q, rfl⟩ : p ∈ Set.range (pullback.fst Γ Δ) := by rw [Scheme.Pullback.range_fst]; exact hp
  let g := pullback.fst Γ Δ ≫ c ≫ f
  have : JacobsonSpace ↥(pullback Γ Δ) := LocallyOfFiniteType.jacobsonSpace g
  have e : pullback.fst Γ Δ ≫ γ = pullback.fst Γ Δ ≫ c := by
    rw [← g₁, ← g₂, pullback.condition_assoc, pullback.condition_assoc, h₁, h₂]
  have H : ∀ q ∈ closedPoints ↥(pullback Γ Δ), ∃ z : Sp κ ⟶ C, (z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c) ∧
      z (pt κ) = pullback.fst Γ Δ q := fun q hq =>
    ⟨pointOfClosedPoint g q hq ≫ pullback.fst Γ Δ, ⟨by simpa using pointOfClosedPoint_comp g q hq, by simp [e]⟩,
      congrArg (pullback.fst Γ Δ) (pointOfClosedPoint_apply g q hq _)⟩
  have fin : (closedPoints ↥(pullback Γ Δ)).Finite :=
    Set.Finite.of_finite_image (f := pullback.fst Γ Δ) ((hF.image fun z => z (pt κ)).subset (by
      rintro _ ⟨q, hq, rfl⟩; exact H q hq)) (pullback.fst Γ Δ).isClosedEmbedding.injective.injOn
  have := JacobsonSpace.discreteTopology fin
  exact H q (isClosed_discrete _)
end Loc
open Loc in
theorem fix_finite' {κ : Type} [Field κ] [IsAlgClosed κ] {f : X ⟶ Sp κ} [IsProper f] {c : C ⟶ X} [IsFinite c] {γ : C ⟶ X}
    (hγ : γ ≫ f = c ≫ f)
    (hc : ∀ z : Sp κ ⟶ C, z ≫ c ≫ f = 𝟙 _ → z ≫ γ = z ≫ c → Contr γ c (z (IsLocalRing.closedPoint κ))) :
    {z : Sp κ ⟶ C | z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c}.Finite := by
  let Γ : C ⟶ pullback f f := pullback.lift γ c hγ
  let Δ := pullback.diagonal f
  let ι := pullback.fst Γ Δ
  let g := ι ≫ c ≫ f
  have : JacobsonSpace ↥(pullback Γ Δ) := LocallyOfFiniteType.jacobsonSpace g
  have : CompactSpace ↥(pullback Γ Δ) := QuasiCompact.compactSpace_of_compactSpace g
  have e : ι ≫ γ = ι ≫ c := by
    have h1 := pullback.condition (f := Γ) (g := Δ) =≫ pullback.fst f f
    have h2 := pullback.condition (f := Γ) (g := Δ) =≫ pullback.snd f f
    simp only [Γ, Δ, Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd] at h1 h2
    exact h1.trans h2.symm
  set F := {z : Sp κ ⟶ C | z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c}
  choose N hN hN' using fun z : F => fix_nbhd z.1 z.2.1 z.2.2 (hc _ z.2.1 z.2.2)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z : F => ι ⁻¹' (N z : Set C))
    (fun z => (N z).isOpen.preimage ι.continuous) (by
      by_contra hne
      obtain ⟨q, hq, hq'⟩ := nonempty_inter_closedPoints (Z := (⋃ z : F, ι ⁻¹' (N z : Set C))ᶜ)
        (Set.nonempty_compl.2 fun h => hne h.ge)
        (isOpen_iUnion fun z => (N z).isOpen.preimage ι.continuous).isClosed_compl.isLocallyClosed
      let z : F := ⟨pointOfClosedPoint g q hq' ≫ ι, by simpa using pointOfClosedPoint_comp g q hq', by simp [e]⟩
      exact hq (Set.mem_iUnion.2 ⟨z, (congrArg (fun p => ι p ∈ N z)
        (pointOfClosedPoint_apply g q hq' (pt κ))).mp (hN z)⟩))
  refine Set.Finite.of_finite_image (f := fun z => z (pt κ))
    ((s.finite_toSet.biUnion fun z _ => c.finite_preimage_singleton (c (z.1 (pt κ)))).subset ?_)
    fun z hz z' hz' h => ext_of_apply_closedPoint_eq (c ≫ f) hz.1 hz'.1 h
  rintro _ ⟨z, hz, rfl⟩
  let y : Sp κ ⟶ pullback Γ Δ := pullback.lift z (z ≫ c) (by
    apply pullback.hom_ext <;> simp [Γ, Δ, hz.2, pullback.lift_fst, pullback.lift_snd])
  have hy : y ≫ ι = z := pullback.lift_fst _ _ _
  obtain ⟨w, hw, h⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (y (pt κ))))
  exact Set.mem_iUnion₂.2 ⟨w, hw, hN' w z hz.2 (by rw [← hy]; exact h)⟩
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
theorem fn_comp (a : W ⟶ X) (b : X ⟶ Y) (t : Γ(Y, ⊤)) : fn (a ≫ b) t = fn a (fn b t) := by
  simp [fn]; rfl
theorem fn_sub (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s - t) = fn a s - fn a t := map_sub a.appTop.hom s t
theorem fn_add (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s + t) = fn a s + fn a t := map_add a.appTop.hom s t
theorem fn_mul (a : X ⟶ Y) (s t : Γ(Y, ⊤)) : fn a (s * t) = fn a s * fn a t := map_mul a.appTop.hom s t
theorem fn_zero (a : X ⟶ Y) : fn a 0 = 0 := map_zero a.appTop.hom
theorem fn_id (t : Γ(X, ⊤)) : fn (𝟙 X) t = t := by simp [fn]
theorem aff_ext {A S : SmallScheme₂} {ι : Type} {α : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff α t) {g g' : T ⟶ A}
    (e : g ≫ α = g' ≫ α) (e' : ∀ i, fn g (t i) = fn g' (t i)) : g = g' :=
  (h T _ _).unique ⟨e, e'⟩ ⟨rfl, fun _ => rfl⟩
theorem aff_sub {A S : SmallScheme₂} {ι : Type} {α : A ⟶ S} {t : ι → Γ(A, ⊤)} (h : IsAff α t) (p : ι → Γ(S, ⊤)) :
    IsAff α fun i => t i - fn α (p i) := fun T g s => by
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := h T g fun i => s i + fn g (p i)
  refine ⟨a, ⟨h1, fun i => by rw [fn_sub, h2, ← fn_comp, h1, add_sub_cancel_right]⟩, fun b hb => h3 b ⟨hb.1, fun i => ?_⟩⟩
  rw [← hb.2 i, fn_sub, ← fn_comp, hb.1, sub_add_cancel]
theorem locallyQuasiFinite_of_etale₅ (e : X ⟶ Y) [Etale e] : LocallyQuasiFinite e := ⟨fun {U} hU {V} hV h => by
  have h1 := HasRingHomProperty.appLE @Etale e inferInstance ⟨U, hU⟩ ⟨V, hV⟩ h
  algebraize [(e.appLE U V h).hom]
  exact inferInstanceAs (Algebra.QuasiFinite _ _)⟩
variable {κ : Type} [Field κ]
theorem origin {ι : Type} (o : Sp κ ⟶ Sp (MvPolynomial ι κ)) (ho : o ≫ specMapOfRingHom₂ (algebraMap κ _) = 𝟙 _) :
    ∃ τ : ι → Γ(Sp (MvPolynomial ι κ), ⊤), IsAff (specMapOfRingHom₂ (algebraMap κ (MvPolynomial ι κ))) τ ∧ (∀ i, fn o (τ i) = 0) ∧
      van (o (pt κ)) = Ideal.span (Set.range τ) := by
  set α : Sp (MvPolynomial ι κ) ⟶ Sp κ := specMapOfRingHom₂ (algebraMap κ _) with hα
  let E := (Scheme.ΓSpecIso (.of (MvPolynomial ι κ))).inv
  let τ : ι → Γ(Sp (MvPolynomial ι κ), ⊤) := fun i => E (MvPolynomial.X i) - fn α (fn o (E (MvPolynomial.X i)))
  have oa : ∀ s, fn o (fn α s) = s := fun s => by rw [← fn_comp, ho, fn_id]
  have h0 : ∀ i, fn o (τ i) = 0 := fun i => by rw [fn_sub, oa, sub_self]
  refine ⟨τ, aff_sub (isAff_spec κ ι) _, h0, le_antisymm (fun g hg => ?_) ?_⟩
  · have H : ∀ P : MvPolynomial ι κ, E P - fn α (fn o (E P)) ∈ Ideal.span (Set.range τ) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r =>
        have : E (MvPolynomial.C r) = fn α ((Scheme.ΓSpecIso (.of κ)).inv r) :=
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
            (CommRingCat.ofHom (algebraMap κ (MvPolynomial ι κ)))) r)
        rw [this, oa, sub_self]; exact zero_mem _
      | add p q hp hq =>
        rw [map_add, fn_add, fn_add, add_sub_add_comm]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul, fn_mul, fn_mul]
        have := add_mem (Ideal.mul_mem_right (E (MvPolynomial.X i)) _ hp)
          (Ideal.mul_mem_left _ (fn α (fn o (E p))) (Ideal.subset_span ⟨i, rfl⟩))
        convert this using 1
        simp only [τ]; ring
    obtain ⟨P, rfl⟩ := (ConcreteCategory.bijective_of_isIso E).2 g
    have h1 : fn o (E P) = 0 := (ev_inj (z' := o) (t' := 0) (((ev_van _ _).1 hg).trans (map_zero _).symm)).trans (fn_zero _)
    have := H P
    rwa [h1, fn_zero, sub_zero] at this
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    refine (ev_van _ _).2 ?_
    change (Scheme.ΓSpecIso (.of κ)).hom.hom (fn o (τ i)) = 0
    rw [h0, map_zero]
theorem chart {d : ℕ} (f : X ⟶ Sp κ) [SmoothOfRelativeDimension d f] (x : Sp κ ⟶ X) (hx : x ≫ f = 𝟙 _) :
    ∃ (U A : SmallScheme₂) (_ : IsAffine A) (u : U ⟶ X) (_ : IsOpenImmersion u) (h : U ⟶ A) (_ : Etale h) (α : A ⟶ Sp κ)
      (τ : Fin d → Γ(A, ⊤)) (x' : Sp κ ⟶ U), IsAff α τ ∧ h ≫ α = u ≫ f ∧ x' ≫ u = x ∧ (∀ i, fn (x' ≫ h) (τ i) = 0) ∧
      van ((x' ≫ h) (pt κ)) = Ideal.span (Set.range τ) ∧ ∀ y, h y = h (x' (pt κ)) → y = x' (pt κ) := by
  obtain ⟨U, e, h1, -, _, h2⟩ := exists_chart f (isAff_spec κ (Fin d)) (x (pt κ))
  obtain ⟨x₁, rfl⟩ := lift_pt U.ι x ⟨⟨_, h1⟩, rfl⟩
  have := locallyQuasiFinite_of_etale₅ e
  obtain ⟨O, hO, hO'⟩ := iso_open e (x₁ (pt κ))
  obtain ⟨x₂, rfl⟩ := lift_pt O.ι x₁ ⟨⟨_, hO⟩, rfl⟩
  obtain ⟨τ, t1, t2, t3⟩ := origin (x₂ ≫ O.ι ≫ e) (by simpa only [Category.assoc, h2] using hx)
  exact ⟨O, _, inferInstance, O.ι ≫ U.ι, inferInstance, O.ι ≫ e, inferInstance, _, τ, x₂, t1, by simp only [Category.assoc, h2], by simp, t2, t3,
    fun y hy => O.ι.isOpenEmbedding.injective (hO' (O.ι y) y.2 hy)⟩
theorem exists_E {B U A : SmallScheme₂} (G : B ⟶ A) (h : U ⟶ A) [Etale h] [IsSeparated h] (O : B.Opens) :
    ∃ (E : SmallScheme₂) (ε : E ⟶ B) (π : E ⟶ U) (_ : Etale ε) (_ : IsSeparated ε), ε ≫ G = π ≫ h ∧ (∀ e, ε e ∈ O) ∧
      (∀ (T : SmallScheme₂) (β : T ⟶ B) (y : T ⟶ U), (∀ p, β p ∈ O) → β ≫ G = y ≫ h → ∃ η : T ⟶ E, η ≫ ε = β ∧ η ≫ π = y) ∧
      ∀ (T : SmallScheme₂) (η η' : T ⟶ E), η ≫ ε = η' ≫ ε → η ≫ π = η' ≫ π → η = η' := by
  refine ⟨pullback (O.ι ≫ G) h, pullback.fst _ _ ≫ O.ι, pullback.snd _ _, inferInstance, inferInstance,
    by simpa using pullback.condition, fun e => (pullback.fst (O.ι ≫ G) h e).2, fun T β y h1 h2 => ?_,
    fun T η η' h1 h2 => pullback.hom_ext (by rw [← cancel_mono O.ι]; simpa using h1) h2⟩
  have hr : Set.range β ⊆ Set.range O.ι := by rintro _ ⟨p, rfl⟩; exact ⟨⟨_, h1 p⟩, rfl⟩
  exact ⟨pullback.lift (IsOpenImmersion.lift O.ι β hr) y (by rw [IsOpenImmersion.lift_fac_assoc, h2]),
    by rw [pullback.lift_fst_assoc, IsOpenImmersion.lift_fac], pullback.lift_snd _ _ _⟩
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
theorem geom {κ : Type} [Field κ] [IsAlgClosed κ] {d : ℕ} {f : X ⟶ Sp κ} [SmoothOfRelativeDimension d f] [IsSeparated f]
    {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) {Δ : X ⟶ W} (h₁ : Δ ≫ p₁ = 𝟙 X) (h₂ : Δ ≫ p₂ = 𝟙 X)
    {c : C ⟶ X} [IsFinite c] {γ : C ⟶ X} {Γ : C ⟶ W} (g₁ : Γ ≫ p₁ = γ) (g₂ : Γ ≫ p₂ = c) (z : Sp κ ⟶ C)
    (hz : z ≫ c ≫ f = 𝟙 _) (hz' : z ≫ γ = z ≫ c) (hc : Contr γ c (z (pt κ))) (i : X ⟶ W)
    (i₁ : i ≫ p₁ = f ≫ z ≫ c) (i₂ : i ≫ p₂ = 𝟙 X) :
    ∃ (V B E L V' : SmallScheme₂) (_ : IsAffine V) (_ : V ⟶ Sp κ) (pr : B ⟶ V) (s : Γ(B, ⊤)) (_ : IsAffineLineOver pr s) (Z : Set V)
      (_ : IsClosed Z) (ε : E ⟶ B) (_ : Etale ε) (σ : L ⟶ E) (_ : IsClosedImmersion σ) (_ : IsClosedImmersion (σ ≫ ε))
      (σ₀ σ₁ : V' ⟶ E) (j : V' ⟶ C) (_ : IsOpenImmersion j) (H : E ⟶ W),
      Set.range σ = (ε ≫ pr) ⁻¹' Z ∧ Set.range (σ ≫ ε) = pr ⁻¹' Z ∧ σ₀ ≫ ε ≫ pr = σ₁ ≫ ε ≫ pr ∧
      z (pt κ) ∈ Set.range j ∧ H ⁻¹' Set.range Δ ⊆ (ε ≫ pr) ⁻¹' Z ∧ σ₁ ≫ H = j ≫ Γ ∧ σ₀ ≫ H = j ≫ c ≫ i ∧
      (σ₁ ≫ ε ≫ pr) ⁻¹' Z ⊆ j ⁻¹' {z (pt κ)} := by
  classical
  obtain ⟨U, A, _, u, _, h, _, α, τ, x, hA, hα, hx, t0, t1, t2⟩ := chart (d := d) f (z ≫ c) (by simpa using hz)
  have hγ : γ ≫ f = c ≫ f := by rw [← g₁, ← g₂, Category.assoc, Category.assoc, sq.w]
  obtain ⟨O, hO, hO'⟩ := iso_open c (z (pt κ))
  obtain ⟨V, _, v, _, a, b, hp, ha, hb, hv⟩ := exists_affine_open_neighbourhood_factor u γ c (z (pt κ))
    ⟨x (pt κ), congrArg (fun g : Sp κ ⟶ X => g (pt κ)) (hx.trans hz'.symm)⟩
    ⟨x (pt κ), congrArg (fun g : Sp κ ⟶ X => g (pt κ)) hx⟩ O hO
  obtain ⟨y, rfl⟩ := lift_pt v z hp
  obtain ⟨q, hq⟩ : ∃ q, v ≫ c ≫ f = q := ⟨_, rfl⟩
  have yq : y ≫ q = 𝟙 _ := by simpa [← hq] using hz
  have yb : y ≫ b = x := by rw [← cancel_mono u, hx]; simp [hb]
  have ya : y ≫ a = x := by rw [← cancel_mono u, hx, ← hz']; simp [ha]
  have aq : a ≫ h ≫ α = q := by rw [hα, reassoc_of% ha, hγ, hq]
  have bq : b ≫ h ≫ α = q := by rw [hα, reassoc_of% hb, hq]
  have xq : x ≫ h ≫ α = 𝟙 _ := by rw [← yb, Category.assoc, bq, yq]
  have : IsSeparated (h ≫ α) := by rw [hα]; infer_instance
  have : IsSeparated h := .of_comp h α
  have : IsSeparated q := by rw [← hq]; infer_instance
  have : IsClosedImmersion y := isClosedImmersion_of_section_of_isSeparated yq
  have : IsClosedImmersion x := isClosedImmersion_of_section_of_isSeparated xq
  have c1 : Contr (a ≫ h) (b ≫ h) (y (pt κ)) :=
    (contr_post h _).2 ((contr_post u _).1 (by rw [ha, hb]; exact contr_pre v _ hc))
  have e1 : y ≫ a ≫ h = x ≫ h := by rw [reassoc_of% ya]
  have e2 : y ≫ b ≫ h = x ≫ h := by rw [reassoc_of% yb]
  obtain ⟨r, M, hr, hM, HM⟩ := exists_mat (a := a ≫ h) (b := b ≫ h) (p := y (pt κ))
    (congrArg (fun g : Sp κ ⟶ A => g (pt κ)) (e1.trans e2.symm)) c1 τ
    ((congrArg (fun g : Sp κ ⟶ A => van (g (pt κ))) e2).trans t1)
  obtain ⟨B, pr, s', hB⟩ := exists_isAff V Unit
  obtain ⟨s, rfl⟩ : ∃ s, s' = fun _ => s := ⟨s' (), rfl⟩
  obtain ⟨G, ⟨G₁, G₂⟩, -⟩ := hA B (pr ≫ q) fun i => s * fn (pr ≫ a ≫ h) (τ i)
  let D : Γ(B, ⊤) := (fn pr r • (1 : Matrix _ _ _) - s • M.map pr.appTop.hom).det
  have evD : ∀ (Ω : Type) [Field Ω] (β : Sp Ω ⟶ B), ev β D =
      (ev (β ≫ pr) r • (1 : Matrix _ _ _) - ev β s • M.map (ev (β ≫ pr))).det := fun Ω _ β => by
    rw [map_det', ev_comp, Matrix.map_map]; congr 3
  have DZ : ∀ p : B, pr p = y (pt κ) → p ∈ B.basicOpen D := fun p hp => by
    obtain ⟨Ω, _, β, l, rfl, e⟩ := exists_field_point_of_mem_range pr y p ⟨_, hp.symm⟩
    have k : (β ≫ pr) (pt Ω) = y (pt κ) := hp
    rw [← ev_ne, evD]
    exact det_ne (mt (ev_van _ _).2 (by rw [k]; exact hr)) _ fun i j => (ev_van _ _).1 (by rw [k]; exact hM i j)
  obtain ⟨E, ε, π, _, _, w, hE, mk, ext⟩ := exists_E G h (B.basicOpen D)
  have org : ∀ (T : SmallScheme₂) (g : T ⟶ A), (∀ i, fn g (τ i) = 0) → g = (g ≫ α) ≫ x ≫ h := fun T g hg =>
    aff_ext hA (by simp [xq]) fun i => by rw [hg, fn_comp, t0, fn_zero]
  have org' : ∀ (Ω : Type) [Field Ω] (g : Sp Ω ⟶ U), (∀ i, fn (g ≫ h) (τ i) = 0) → g (pt Ω) = x (pt κ) :=
    fun Ω _ g hg => t2 _ (by
      have := congrArg (fun g : Sp Ω ⟶ A => g (pt Ω)) (org _ _ hg)
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, Subsingleton.elim (α := Sp κ) (α _) (pt κ)])
  have G0' : ∀ (T : SmallScheme₂) (β : T ⟶ B) (l : T ⟶ Sp κ), β ≫ pr = l ≫ y → ∀ i, fn (β ≫ G) (τ i) = 0 := fun T β l e i => by
    rw [fn_comp, G₂, fn_mul, ← fn_comp, reassoc_of% e, e1, fn_comp l, t0, fn_zero, mul_zero]
  have rι : Set.range (pullback.fst pr y) = pr ⁻¹' {y (pt κ)} := by rw [Scheme.Pullback.range_fst, range_pt]
  obtain ⟨σ, σ1, σ2⟩ := mk _ (pullback.fst pr y) (pullback.snd pr y ≫ x) (fun p => DZ _ (rι.le ⟨p, rfl⟩)) (by
    rw [org _ _ (G0' _ _ _ pullback.condition), Category.assoc _ G, G₁, pullback.condition_assoc, yq]; simp)
  have : IsClosedImmersion (σ ≫ ε) := by rw [σ1]; infer_instance
  have : IsClosedImmersion σ := .of_comp σ ε
  obtain ⟨s₀, ⟨s₀1, s₀2⟩, -⟩ := hB V (𝟙 V) fun _ => 0
  obtain ⟨s₁, ⟨s₁1, s₁2⟩, -⟩ := hB V (𝟙 V) fun _ => 1
  let V' : V.Opens := s₀ ⁻¹ᵁ B.basicOpen D ⊓ s₁ ⁻¹ᵁ B.basicOpen D
  have yV : y (pt κ) ∈ V' := ⟨DZ _ (by rw [← Scheme.Hom.comp_apply, s₀1]; rfl), DZ _ (by
    rw [← Scheme.Hom.comp_apply, s₁1]; rfl)⟩
  obtain ⟨σ₀, a₀, b₀⟩ := mk _ (V'.ι ≫ s₀) (V'.ι ≫ q ≫ x) (fun p => p.2.1) (by
    rw [org _ ((V'.ι ≫ s₀) ≫ G) fun i => by rw [fn_comp, G₂, fn_mul, fn_comp _ s₀ s, s₀2 (), fn_zero, zero_mul]]
    simp [G₁, reassoc_of% s₀1])
  obtain ⟨σ₁, a₁, b₁⟩ := mk _ (V'.ι ≫ s₁) (V'.ι ≫ a) (fun p => p.2.2) (aff_ext hA (by simp [G₁, reassoc_of% s₁1, aq])
    fun i => by
      rw [fn_comp, G₂, fn_mul, fn_comp _ s₁ s, s₁2 (), ← fn_comp, show fn V'.ι 1 = 1 from map_one V'.ι.appTop.hom]
      simp [reassoc_of% s₁1])
  have wH : (π ≫ u) ≫ f = (ε ≫ pr ≫ v ≫ c) ≫ f := by
    simp only [Category.assoc]; rw [← hα, ← reassoc_of% w, G₁, hq]
  have H₁ := sq.lift_fst _ _ wH
  have H₂ := sq.lift_snd _ _ wH
  set H := sq.lift _ _ wH
  refine ⟨V, B, E, pullback pr y, V', inferInstance, q, pr, s, hB, {y (pt κ)}, ?_, ε, inferInstance, σ, inferInstance,
    inferInstance, σ₀, σ₁, V'.ι ≫ v, inferInstance, H, ?_, by rw [σ1, rι], by simp [reassoc_of% a₀, reassoc_of% a₁, s₀1, s₁1],
    ⟨⟨_, yV⟩, rfl⟩, fun e he => ?_, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun p hp => ?_⟩
  · rw [← range_pt]; exact y.isClosedEmbedding.isClosed_range
  · refine le_antisymm ?_ fun e he => ?_
    · rintro _ ⟨p, rfl⟩
      have := rι.le ⟨p, rfl⟩
      rw [← σ1] at this
      exact this
    · obtain ⟨Ω, _, e', l, rfl, k⟩ := exists_field_point_of_mem_range ε (pullback.fst pr y) e (rι.ge he)
      have k1 : (e' ≫ ε) ≫ pr = (l ≫ pullback.snd pr y) ≫ y := by rw [k]; simp [pullback.condition]
      have k2 := eq_of_pt xq (e' ≫ π) (org' Ω _ fun i => by
        rw [Category.assoc, ← w, ← Category.assoc]; exact G0' _ _ _ k1 i)
      refine ⟨l (pt Ω), congrArg (fun g : Sp Ω ⟶ E => g (pt Ω)) (ext _ (l ≫ σ) e' (by rw [k, ← σ1]; simp) ?_)⟩
      rw [k2, Category.assoc, σ2, Category.assoc e', ← reassoc_of% w, G₁, reassoc_of% k1, yq]
      simp
  · obtain ⟨Ω, _, e', l, rfl, k⟩ := exists_field_point_of_mem_range H Δ e he
    have k1 : e' ≫ π = e' ≫ ε ≫ pr ≫ b := by
      have m₁ := k =≫ p₁
      have m₂ := k =≫ p₂
      simp only [Category.assoc, H₁, H₂, h₁, h₂] at m₁ m₂
      rw [← cancel_mono u]; simp only [Category.assoc, hb]; exact m₁.trans m₂.symm
    have hd := (ev_ne (e' ≫ ε) D).2 (hE _)
    rw [evD] at hd
    have k2 := kill (a := fun i => ev ((e' ≫ ε) ≫ pr) (fn (a ≫ h) (τ i)))
      (b := fun i => ev ((e' ≫ ε) ≫ pr) (fn (b ≫ h) (τ i))) (fun i => by
        simpa using congrArg (ev ((e' ≫ ε) ≫ pr)) (HM i)) (fun i => by
        have := congrArg (ev (e' ≫ ε)) (G₂ i)
        rw [map_mul, ← ev_comp, ← ev_comp, Category.assoc, w, reassoc_of% k1] at this
        simpa only [← ev_comp, Category.assoc] using this) hd
    have k3 := org' Ω (e' ≫ ε ≫ pr ≫ b) fun i => (ev_inj (z' := e') (t' := 0) (by
      have := congrFun k2 i
      simp only [← ev_comp, Category.assoc, Pi.zero_apply] at this
      simp only [Category.assoc, map_zero]; exact this)).trans (fn_zero _)
    have k4 : ((e' ≫ ε ≫ pr ≫ b) ≫ u) (pt Ω) = (x ≫ u) (pt κ) := congrArg u k3
    rw [hx] at k4
    simp only [Category.assoc, hb] at k4
    exact v.isOpenEmbedding.injective (hO' _ (hv ((ε ≫ pr) (e' (pt Ω)))) k4)
  · simp [H₁, reassoc_of% b₁, g₁, ha]
  · simp [H₂, reassoc_of% a₁, reassoc_of% s₁1, g₂]
  · simp [H₁, reassoc_of% b₀, i₁, hx, ← hq]
  · simp [H₂, reassoc_of% a₀, reassoc_of% s₀1, i₂]
  · rw [reassoc_of% a₁, s₁1, Category.comp_id] at hp
    exact congrArg v hp
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
variable {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
  {Ω : Type} [Field Ω] [IsAlgClosed Ω]
theorem act_sub_smul {a : Y ⟶ X} {K : D Λ X} {K' : D Λ Y} (χ : DerivedArrowOver a 0 K' K) {n : ℤ} (u v : EtaleHypercohomology K n) (r : Λ) :
    χ.act (u - r • v) n = χ.act u n - r • χ.act v n := by
  have := (χ.actLinearMap n n).map_sub u (r • v)
  rw [map_smul] at this; exact this
theorem proj [IsQuasiCompactSeparated X] (hφ : φ.IsPush) (x : Sp Ω ⟶ X) {m : (Sp Ω ⟶ C) → Λ} (hm : IsWt φ τ x m)
    (μ : (Sp Ω ⟶ C) → Λ) {Z : Set X} (hZ : IsClosed Z) (hZ' : IsCompact Zᶜ) (SX : RS Z (done Λ X)) (SP : RS Z P)
    (SC : RS (c ⁻¹' Z) (done Λ C)) {n : ℤ} (θ : EtaleHypercohomology SX.R n) (w : EtaleHypercohomology SP.R n)
    (h : ∀ z : Sp Ω ⟶ C, z ≫ c = x → (SC.map SP φ Set.Subset.rfl).act w n -
      μ z • (SC.map SX (DerivedArrowOver.u c) Set.Subset.rfl).act θ n ∈ G0 z SC.R n) :
    (SX.map SP τ id_preimage_subset).act w n - (∑ᶠ z ∈ {z : Sp Ω ⟶ C | z ≫ c = x}, m z * μ z) • θ ∈ G0 x SX.R n := by
  obtain ⟨A, _, _, g, r, hg, hx, -⟩ := exists_strLoc (⟨Ω, x⟩ : GPt X)
  dsimp only at hx r
  set x' : Sp Ω ⟶ Sp A := specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))
  have sq := IsPullback.of_hasPullback c g
  set g' := pullback.fst c g
  set c' := pullback.snd c g
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.u g') (DerivedArrowOver.cartesianArrow g P) (isCart_unit _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have p := baseChangeAlong_integral c g _ _ _ _ hb (bdd_one _) hφ
  obtain ⟨τ', hτ'⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree g P).bij (𝟙 _) g (by simp) 0 0 rfl _).2 ((DerivedArrowOver.u g).comp τ g 0)
  dsimp only at hτ'
  have hm' := (IsWt.bc hb hτ' x' m).1 (hx.symm ▸ hm)
  have hZ₁ := hZ.preimage g.continuous
  obtain ⟨SX'⟩ := RS.nonempty hZ₁ (bdd_one (Λ := Λ) _)
  obtain ⟨SP'⟩ := RS.nonempty hZ₁ (p.bdd (bdd_one _))
  obtain ⟨SC'⟩ := RS.nonempty (hZ₁.preimage c'.continuous) (bdd_one (Λ := Λ) _)
  have k₁ : (g' ≫ c) ⁻¹' Z ⊆ c' ⁻¹' (g ⁻¹' Z) := preimage_subset_preimage_preimage_of_comp sq.w.symm
  have k₂ : g' ⁻¹' (c ⁻¹' Z) ⊆ c' ⁻¹' (g ⁻¹' Z) := fun q hq => k₁ (by simpa using hq)
  have key := proj_acyc p x' (acycMap_sh A r) hm' (fun z => μ (z ≫ g')) hZ₁ SX' SP' SC'
    ((SX'.map SX (DerivedArrowOver.u g) Set.Subset.rfl).act θ n) ((SP'.map SP (DerivedArrowOver.cartesianArrow g P) Set.Subset.rfl).act w n) (fun z hz => by
      have := G0.pull (rfl : z ≫ g' = _) (h (z ≫ g') (by rw [Category.assoc, sq.w, ← Category.assoc, hz, hx]))
        (SC'.map SC (DerivedArrowOver.u g') k₂)
      rw [act_sub_smul, RS.map_act SC' SC SP rfl _ _ _ _ k₁, RS.map_act SC' SC SX rfl _ _ _ _ k₁, unitArrow_comp _ _ rfl,
        ← hb.w] at this
      rw [RS.map_act SC' SP' SP sq.w.symm _ _ _ _ k₁, RS.map_act SC' SX' SX sq.w.symm _ _ _ _ k₁, unitArrow_comp _ _ sq.w.symm]
      exact this)
  have e1 : (∑ᶠ z ∈ {z : Sp Ω ⟶ pullback c g | z ≫ c' = x'}, m (z ≫ g') * μ (z ≫ g')) =
      ∑ᶠ z ∈ {z : Sp Ω ⟶ C | z ≫ c = x}, m z * μ z := by
    refine finsum_mem_eq_of_bijOn (fun z => z ≫ g') ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun z hz => ?_⟩
      fun _ _ => rfl
    · show (z ≫ g') ≫ c = x
      rw [Category.assoc, sq.w, ← Category.assoc, show z ≫ c' = x' from hz, hx]
    · exact sq.hom_ext e ((show z ≫ c' = x' from hz).trans (show z' ≫ c' = x' from hz').symm)
    · exact ⟨sq.lift z x' ((show z ≫ c = x from hz).trans hx.symm), sq.lift_snd _ _ _, sq.lift_fst _ _ _⟩
  have : IsQuasiCompactSeparated SX.U := by
    have : CompactSpace SX.U := ⟨by
      rw [SX.j.isOpenEmbedding.isInducing.isCompact_iff, Set.image_univ, SX.rj]; exact hZ'⟩
    have : SX.U.IsSeparated := ⟨by rw [← terminal.comp_from SX.j]; infer_instance⟩
    exact ⟨inferInstance, inferInstance⟩
  refine G0.of_pull hx (RS.map_isCartesianOfDegree_of_bcAlong SX' SX (isCart_unit g) rfl (bcAlong_of_isProEt _ _ hg)) ?_
  rw [act_sub_smul, RS.map_act SX' SX SP (Category.comp_id _) _ _ _ _ Set.Subset.rfl, ← hτ',
    ← RS.map_act SX' SP' SP (Category.id_comp _) _ _ id_preimage_subset Set.Subset.rfl, ← e1]
  exact key
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
namespace Loc
theorem inv_of {κ : Type} [Field κ] {l : ℕ} (hl : (l : κ) ≠ 0) (q : X ⟶ Sp κ) : Inv l X := by
  refine Inv.pull ?_ q
  have := (IsUnit.mk0 _ hl).map (Scheme.ΓSpecIso (.of κ)).inv.hom
  rwa [map_natCast] at this
theorem loc_germ {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ}
    {f : X ⟶ Sp κ} [SmoothOfRelativeDimension d f] [IsSeparated f]
    {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) {Δ : X ⟶ W} (h₁ : Δ ≫ p₁ = 𝟙 X) (h₂ : Δ ≫ p₂ = 𝟙 X)
    {c : C ⟶ X} [IsFinite c] {γ : C ⟶ X} {Γ : C ⟶ W} (g₁ : Γ ≫ p₁ = γ) (g₂ : Γ ≫ p₂ = c) (z : Sp κ ⟶ C)
    (hz : z ≫ c ≫ f = 𝟙 _) (hz' : z ≫ γ = z ≫ c) (hc : Contr γ c (z (pt κ))) (i : X ⟶ W)
    (i₁ : i ≫ p₁ = f ≫ z ≫ c) (i₂ : i ≫ p₂ = 𝟙 X) {S : Set C} (hS : IsClosed S) (hzS : z (pt κ) ∈ S)
    (SC : RS S (done Λ C)) (SW : RS (Set.range Δ) (done Λ W)) (k₁ k₂) {n : ℤ} (b : EtaleHypercohomology SW.R n) :
    (SC.map SW (DerivedArrowOver.u Γ) k₁).act b n - (SC.map SW (DerivedArrowOver.u (c ≫ i)) k₂).act b n ∈ G0 z SC.R n := by
  obtain ⟨V, B, E, L, V', _, q, pr, s, hB, Z, hZ, ε, _, σ, _, _, σ₀, σ₁, j, _, H, r₁, r₂, e, hj, hH, e₁, e₀, hs⟩ :=
    geom (d := d) sq h₁ h₂ g₁ g₂ z hz hz' hc i i₁ i₂
  have : IsQuasiCompactSeparated V := IsQuasiCompactSeparated.of_isAffine
  obtain ⟨SE⟩ := RS.nonempty (hZ.preimage (ε ≫ pr).continuous) (bdd_one (Λ := Λ) E)
  obtain ⟨S'⟩ := RS.nonempty (hS.preimage j.continuous) (bdd_one (Λ := Λ) V')
  have k : (σ₁ ≫ ε ≫ pr) ⁻¹' Z ⊆ j ⁻¹' S := fun p hp => by
    have : j p = z (pt κ) := hs hp
    show j p ∈ S
    rwa [this]
  have n₀ : σ₀ ⁻¹' ((ε ≫ pr) ⁻¹' Z) ⊆ j ⁻¹' S := fun p hp => k (by rw [← e]; simpa using hp)
  have n₁ : σ₁ ⁻¹' ((ε ≫ pr) ⁻¹' Z) ⊆ j ⁻¹' S := fun p hp => k (by simpa using hp)
  have key := homotopy_invariance_with_supports (inv_of hl q) hB hZ ε σ r₁ r₂ σ₀ σ₁ e SE S' n₀ n₁ k ((SE.map SW (DerivedArrowOver.u H) hH).act b n)
  have m₁ : (j ≫ Γ) ⁻¹' Set.range Δ ⊆ j ⁻¹' S := fun p hp => k₁ (by simpa using hp)
  have m₀ : (j ≫ c ≫ i) ⁻¹' Set.range Δ ⊆ j ⁻¹' S := fun p hp => k₂ (by simpa using hp)
  rw [RS.map_act S' SE SW e₀ _ _ _ _ m₀, RS.map_act S' SE SW e₁ _ _ _ _ m₁, unitArrow_comp, unitArrow_comp] at key
  have hr : Set.range z ⊆ Set.range j := by rw [range_pt]; simpa using hj
  refine G0.of_pull (IsOpenImmersion.lift_fac j z hr) (RS.map_isCartesianOfDegree_of_bcAlong S' SC (isCart_unit j) rfl (baseChangeAlong_etale _ _)) ?_
  rw [← one_smul Λ ((SC.map SW (DerivedArrowOver.u (c ≫ i)) k₂).act b n), act_sub_smul, RS.map_act S' SC SW rfl _ _ _ _ m₀,
    RS.map_act S' SC SW rfl _ _ _ _ m₁, unitArrow_comp, unitArrow_comp, key, one_smul, sub_self]
  exact zero_mem _
theorem closed_pt {κ : Type} [Field κ] {f : X ⟶ Sp κ} [IsSeparated f] {x : Sp κ ⟶ X} (hx : x ≫ f = 𝟙 _) :
    IsClosed {x (pt κ)} := by
  have := isClosedImmersion_of_section_of_isSeparated hx
  rw [← range_pt]; exact x.isClosedEmbedding.isClosed_range
theorem sum_fib {α β : Type*} (F : Set α) (hF : F.Finite) (g : α → β) (m : α → Λ) [Fintype (g '' F)] :
    ∑ x : g '' F, ∑ᶠ z ∈ {z ∈ F | g z = x}, m z = ∑ᶠ z ∈ F, m z := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hF, ← Finset.sum_fiberwise_of_maps_to (t := (g '' F).toFinset) (g := g)
    (fun z hz => by simpa using ⟨z, by simpa using hz, rfl⟩), ← Finset.sum_set_coe]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← finsum_mem_coe_finset]; congr! 2; simp
end Loc
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y T C : SmallScheme₂}
open Loc
theorem loc' {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [hΛ : Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ}
    {f : X ⟶ Sp κ} (hf : Good Λ d f)
    {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) {e e' : ℤ} (he : e = 2 * d) (he' : e + e = e')
    (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) {t' : EtaleHypercohomology (done Λ W) e' →ₗ[Λ] Λ} (ht' : Perfect t') {Δ : X ⟶ W} (h₁ : Δ ≫ p₁ = 𝟙 X)
    (h₂ : Δ ≫ p₂ = 𝟙 X) {δ : EtaleHypercohomology (done Λ W) e} (hδ : IsDiag he' t t' Δ δ)
    (hn : ∀ (x : Sp κ ⟶ X) (i : X ⟶ W), x ≫ f = 𝟙 _ → i ≫ p₁ = f ≫ x → i ≫ p₂ = 𝟙 X → t (puL Λ i e δ) = 1)
    {c : C ⟶ X} [IsFinite c] {γ : C ⟶ X} {Γ : C ⟶ W} (g₁ : Γ ≫ p₁ = γ) (g₂ : Γ ≫ p₂ = c) {P : D Λ X}
    {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P) (m : (Sp κ ⟶ C) → Λ)
    (hm : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → IsWt φ τ x m)
    (hc : ∀ z : Sp κ ⟶ C, z ≫ c ≫ f = 𝟙 _ → z ≫ γ = z ≫ c → Contr γ c (z (IsLocalRing.closedPoint κ))) :
      t (trL hφ τ e (puL Λ Γ e δ)) = ∑ᶠ z ∈ {z : Sp κ ⟶ C | z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c}, m z := by
  classical
  have := hf.sm
  have := hf.pr
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have : IsProper p₁ := MorphismProperty.of_isPullback sq.flip hf.pr
  have : IsClosedImmersion (Δ ≫ p₁) := by rw [h₁]; infer_instance
  have : IsClosedImmersion Δ := .of_comp Δ p₁
  have hγ : γ ≫ f = c ≫ f := by rw [← g₁, ← g₂, Category.assoc, Category.assoc, sq.w]
  have hF := fix_finite' hγ hc
  set F := {z : Sp κ ⟶ C | z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c} with hFd
  let G : Set (Sp κ ⟶ X) := (· ≫ c) '' F
  have hG : G.Finite := hF.image _
  have : Fintype G := hG.fintype
  have Gf : ∀ x ∈ G, x ≫ f = 𝟙 _ := by rintro _ ⟨z, hz, rfl⟩; simpa using hz.1
  let T : Set X := (fun x : Sp κ ⟶ X => x (pt κ)) '' G
  have hT : T.Finite := hG.image _
  have cT : IsClosed T := by
    rw [← Set.biUnion_of_singleton T]
    exact hT.isClosed_biUnion (by rintro _ ⟨x, hx, rfl⟩; exact closed_pt (Gf x hx))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  have kT : IsCompact Tᶜ := TopologicalSpace.NoetherianSpace.isCompact _
  obtain ⟨SW⟩ := RS.nonempty Δ.isClosedEmbedding.isClosed_range (bdd_one (Λ := Λ) W)
  obtain ⟨SX⟩ := RS.nonempty cT (bdd_one (Λ := Λ) X)
  obtain ⟨SP⟩ := RS.nonempty cT (hφ.bdd (bdd_one _))
  obtain ⟨SC⟩ := RS.nonempty (cT.preimage c.continuous) (bdd_one (Λ := Λ) C)
  obtain ⟨b, hb⟩ := exists_lift he' t ht' hδ SW
  have k₁ : Γ ⁻¹' Set.range Δ ⊆ c ⁻¹' T := fun p hp => by
    obtain ⟨z, hz, rfl⟩ := fix_cover sq h₁ h₂ g₁ g₂ hF p hp
    exact ⟨_, ⟨z, hz, rfl⟩, by simp⟩
  obtain ⟨w, hw⟩ := ((RS.map_push SC SP hφ rfl).acyc e e (zero_add e)).2 ((SC.map SW (DerivedArrowOver.u Γ) k₁).act b e)
  dsimp only at hw
  have H : ∀ x : G, ∃ θ : EtaleHypercohomology SX.R e, t (SX.T.a.act θ e) = 1 ∧
      (∀ x' : G, x' ≠ x → θ ∈ G0 x'.1 SX.R e) ∧
      (SX.map SP τ id_preimage_subset).act w e - (∑ᶠ z ∈ {z ∈ F | z ≫ c = x}, m z) • θ ∈ G0 x.1 SX.R e := by
    rintro ⟨x, hx⟩
    have xf := Gf x hx
    let i : X ⟶ W := sq.lift (f ≫ x) (𝟙 X) (by simp [xf])
    have i₁ : i ≫ p₁ = f ≫ x := sq.lift_fst _ _ _
    have i₂ : i ≫ p₂ = 𝟙 X := sq.lift_snd _ _ _
    have ki : ∀ y, i y ∈ Set.range Δ → y = x (pt κ) := by
      rintro y ⟨y', hy⟩
      have a₁ := congrArg p₁ hy
      have a₂ := congrArg p₂ hy
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply] at a₁ a₂
      rw [h₁, i₁, Scheme.Hom.comp_apply, Subsingleton.elim (f y) (pt κ)] at a₁
      rw [h₂, i₂] at a₂
      exact a₂.symm.trans a₁
    have k₂ : i ⁻¹' Set.range Δ ⊆ T := fun y hy => ⟨x, hx, (ki y hy).symm⟩
    have k₃ : (c ≫ i) ⁻¹' Set.range Δ ⊆ c ⁻¹' T := fun y hy => k₂ (by simpa using hy)
    have off : ∀ a : Sp κ ⟶ W, a (pt κ) ∉ Set.range Δ → b ∈ G0 a SW.R e := fun a ha =>
      G0.of_zero (SW.van ⟨κ, a⟩ ha) b
    refine ⟨(SX.map SW (DerivedArrowOver.u i) k₂).act b e, ?_, fun x' hx' => ?_, ?_⟩
    · rw [RS.a_act, hb]; exact hn x i xf i₁ i₂
    · refine G0.pull rfl (off _ fun h => hx' (Subtype.ext ?_)) _
      exact ext_of_apply_closedPoint_eq f (Gf _ x'.2) xf (ki _ (by simpa using h))
    · have := proj hφ x (hm x xf) (fun z => if z ≫ γ = z ≫ c then 1 else 0) cT kT SX SP SC
        ((SX.map SW (DerivedArrowOver.u i) k₂).act b e) w (fun z hz => by
          have zf : z ≫ c ≫ f = 𝟙 _ := by rw [← Category.assoc, hz, xf]
          rw [hw, RS.map_act SC SX SW rfl _ _ _ _ k₃, unitArrow_comp]
          split_ifs with h
          · rw [one_smul]
            exact loc_germ (d := d) hl sq h₁ h₂ g₁ g₂ z zf h (hc z zf h) i (by rw [hz, i₁]) i₂
              (cT.preimage c.continuous) ⟨x, hx, by simp [← hz]⟩ SC SW k₁ k₃ b
          · rw [zero_smul, sub_zero]
            refine G0.pull rfl (off _ fun hh => h ?_) _
            obtain ⟨z', hz', e⟩ := fix_cover sq h₁ h₂ g₁ g₂ hF (z (pt κ)) (by simpa using hh)
            rw [ext_of_apply_closedPoint_eq (c ≫ f) zf hz'.1 e.symm]
            exact hz'.2)
      convert this using 3
      refine finsum_congr fun z => ?_
      by_cases h : z ≫ c = x
      · have zf : z ≫ c ≫ f = 𝟙 _ := by rw [← Category.assoc, h, xf]
        by_cases h' : z ≫ γ = x <;> simp [hFd, h, h', zf]
      · simp [h]
  choose θ θ₁ θ₂ θ₃ using H
  have E : (SX.map SP τ id_preimage_subset).act w e - ∑ x : G, (∑ᶠ z ∈ {z ∈ F | z ≫ c = x}, m z) • θ x = 0 := by
    refine eq_zero_supp f cT hT SX.van _ ?_
    rintro x xf ⟨x', hx', e⟩
    obtain rfl : x' = x := ext_of_apply_closedPoint_eq f (Gf _ hx') xf e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨x', hx'⟩ : G)), ← sub_sub]
    exact sub_mem (θ₃ ⟨x', hx'⟩) (Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _
      (θ₂ y ⟨x', hx'⟩ (Finset.ne_of_mem_erase hy).symm))
  have e1 : φ.actLinearMap e e (zero_add e) (SP.T.a.act w e) = puL Λ Γ e δ := by
    change φ.act (SP.T.a.act w e) e = (DerivedArrowOver.u Γ).act δ e
    rw [← RS.a_act SC SP φ Set.Subset.rfl, hw, RS.a_act, hb]
  have e2 : trL hφ τ e (puL Λ Γ e δ) = SX.T.a.actLinearMap e e (zero_add e) ((SX.map SP τ id_preimage_subset).act w e) := by
    rw [← e1]
    exact (congrArg (τ.actLinearMap e e) ((LinearEquiv.ofBijective (φ.actLinearMap e e) (hφ.acyc e e (zero_add e))).symm_apply_apply
      _)).trans (RS.a_act SX SP τ id_preimage_subset w).symm
  rw [e2, sub_eq_zero.1 E, map_sum, map_sum, ← sum_fib F hF (· ≫ c) m]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul, show t (SX.T.a.actLinearMap e e (zero_add e) (θ x)) = 1 from θ₁ x, smul_eq_mul, mul_one]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y C : SmallScheme₂}
section trg
variable {c : C ⟶ X} {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} {a : ℤ}
def trG (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) a (done Λ X) P) (n m : ℤ) (h : a + n = m) :
    EtaleHypercohomology (done Λ C) n →ₗ[Λ] EtaleHypercohomology (done Λ X) m :=
  τ.actLinearMap n m h ∘ₗ (LinearEquiv.ofBijective (φ.actLinearMap n n) (hφ.acyc n n (zero_add n))).symm.toLinearMap
theorem trG_act (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) a (done Λ X) P) {n m : ℤ} (h : a + n = m) (w : EtaleHypercohomology P n) :
    trG hφ τ n m h (φ.act w n) = τ.act w m := by
  unfold trG
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [LinearEquiv.ofBijective_symm_apply_apply]
  rfl
theorem trG_projection_formula (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) a (done Λ X) P) {i j m i' m' : ℤ} (h : i + j = m) (hi : a + i = i')
    (hm : a + m = m') (y : EtaleHypercohomology (done Λ C) i) (x : EtaleHypercohomology (done Λ X) j) :
    trG hφ τ m m' hm (y.comp (puL Λ c j x) (𝟙 C) m) = (trG hφ τ i i' hi y).comp x (𝟙 X) m' := by
  obtain ⟨w, rfl⟩ := hφ.surj i y
  rw [← DerivedArrowOver.act_mul (k := m) (k' := i) φ w x h (by omega) (by omega), trG_act, trG_act,
    DerivedArrowOver.act_mul (k := m') (k' := i') τ w x h (by omega) (by omega), puL_id']
theorem trG_baseChange {τ : DerivedArrowOver (𝟙 X) a (done Λ X) P} (hφ : φ.IsPush) {X' C' : SmallScheme₂} {g : X' ⟶ X}
    {g' : C' ⟶ C} {c' : C' ⟶ X'} {P' : D Λ X'} {φ' : DerivedArrowOver c' 0 (done Λ C') P'} (hφ' : φ'.IsPush) {χ : DerivedArrowOver g 0 P' P}
    (sq : c' ≫ g = g' ≫ c) (hb : φ'.comp χ (g' ≫ c) 0 sq = (DerivedArrowOver.u g').comp φ (g' ≫ c) 0)
    {τ' : DerivedArrowOver (𝟙 X') a (done Λ X') P'} (hτ : τ'.comp χ g a = (DerivedArrowOver.u g).comp τ g a) {n m : ℤ} (h : a + n = m)
    (y : EtaleHypercohomology (done Λ C) n) : puL Λ g m (trG hφ τ n m h y) = trG hφ' τ' n m h (puL Λ g' n y) := by
  obtain ⟨w, rfl⟩ := hφ.surj n y
  have e1 : φ'.act (χ.act w n) n = puL Λ g' n (φ.act w n) := by
    rw [DerivedArrowOver.act_act (ef := g' ≫ c) (a := n) (b := n) (d := 0) φ' χ w sq (by omega) (by omega)
      (by omega), hb]
    exact (DerivedArrowOver.act_act (ef := g' ≫ c) (a := n) (b := n) (d := 0) (DerivedArrowOver.u g') φ w rfl (by omega) (by omega)
      (by omega)).symm
  rw [← e1, trG_act, trG_act, DerivedArrowOver.act_act (ef := g) (a := n) (b := m) (d := a) τ' χ w (Category.id_comp g)
    (by omega) (by omega) (by omega), hτ]
  exact (DerivedArrowOver.act_act (ef := g) (a := m) (b := m) (d := a) (DerivedArrowOver.u g) τ w (Category.comp_id g) (by omega) (by omega)
      (by omega))
end trg
theorem exists_top_arrow {Ω : Type} [Field Ω] [IsSepClosed Ω] (K : D Λ (Sp Ω)) (e : ℤ) (hK : K.IsLE e)
    (lam : EtaleHypercohomology K e →ₗ[Λ] Λ) :
    ∃ T : DerivedArrowOver (𝟙 (Sp Ω)) (-e) (done Λ _) K, ∀ w : EtaleHypercohomology K e, T.comp w (𝟙 _) 0 = lam w • DerivedArrowOver.id (done Λ _) := by
  obtain ⟨K₁, K₃, R, h₁, h₃, -, h₃'⟩ := exists_trunc K (e - 1)
  have g₃ : K₃.IsGE e := by simpa using h₃
  have l₃ : K₃.IsLE e := h₃' e hK
  have v₁ := (isLE_iff_hypercohomology K₁ (e - 1)).1 h₁
  let B := R.b.lcomp (g := 𝟙 _) e e (done Λ _) (𝟙 _) (by simp) (by omega)
  have hB : Function.Bijective B := by
    refine ⟨(injective_iff_map_eq_zero B).2 fun x hx => ?_, fun x => ?_⟩
    · obtain ⟨y, hy⟩ := R.ex₂ e _ x hx
      have := v₁ e (by omega)
      rw [← hy, Subsingleton.elim y 0, DerivedArrowOver.comp_zero]
    · have := v₁ (1 + e) (by omega)
      exact R.ex₃ e (1 + e) rfl _ x (Subsingleton.elim _ _)
  obtain ⟨F, α, hα⟩ := exists_single_isCartesianOfDegree K₃ e
  have hαp : α.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hα
  let A := α.lcomp (g := 𝟙 _) 0 e (done Λ _) (𝟙 _) (by simp) (by omega)
  have hA : Function.Bijective A := hαp 0 e (by omega) (done Λ _)
  obtain ⟨ψ, hψ⟩ := pt_surj (F := one Λ _) (G := F) ((LinearMap.toSpanSingleton Λ _ (DerivedArrowOver.id (done Λ _))) ∘ₗ lam ∘ₗ
    (LinearEquiv.ofBijective B hB).symm.toLinearMap ∘ₗ A)
  obtain ⟨h, hh⟩ := (hα.bij (𝟙 _) (𝟙 _) (by simp) (-e) 0 (by omega) (done Λ _)).2 ψ
  simp only at hh
  refine ⟨h.comp R.b (𝟙 _) (-e), fun w => ?_⟩
  obtain ⟨x, hx⟩ := hA.2 (B w)
  have hx' : R.b.comp w (𝟙 _) e = α.comp x (𝟙 _) e := hx.symm
  rw [DerivedArrowOver.assoc1 (a := -e) (b := e) (c := 0) _ _ _ (by omega) (by omega) (by omega), hx',
    ← DerivedArrowOver.assoc1 (a := 0) (b := e) (c := 0) _ _ _ (by omega) (by omega) (by omega), hh, hψ]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx, LinearEquiv.ofBijective_symm_apply_apply,
    LinearMap.toSpanSingleton_apply]
theorem smul_id_inj {Ω : Type} [Field Ω] {r s : Λ}
    (h : r • DerivedArrowOver.id (done Λ (Sp Ω)) = s • DerivedArrowOver.id (done Λ (Sp Ω))) : r = s := by
  obtain ⟨p⟩ : Nonempty (Sp Ω) := ⟨IsLocalRing.closedPoint Ω⟩
  have := congrArg (fun c => lcEquiv (Sp Ω) (ModuleCat.of Λ Λ) c p) h
  simp only [map_smul, LocallyConstant.smul_apply] at this
  rw [lcEquiv_id] at this
  simpa using this
theorem puL_one (f : X ⟶ Y) : puL Λ f 0 (DerivedArrowOver.id (done Λ Y)) = DerivedArrowOver.id (done Λ X) :=
  DerivedArrowOver.act_eq_of _ _ (by omega) _ (by rw [DerivedArrowOver.id_comp, DerivedArrowOver.comp_id])
theorem h0_zero_of_points {κ : Type} [Field κ] [IsAlgClosed κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
    (r : EtaleHypercohomology (done Λ X) 0) (h : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → puL Λ x 0 r = 0) : r = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_ofD0_single_map r
  have : a = 0 := sh_ext_closed f a 0 fun x hx => by
    have e1 := DerivedArrowOver.act_comp_u (DerivedArrowOver.u x) (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)) (k := 0) (by omega)
    have e2 : (DerivedArrowOver.u x).act (DerivedArrowOver.ofD₀ ((singleTerm₂ Λ X).map a)) 0 = 0 := h x hx
    rw [e2, DerivedArrowOver.zero_comp, DerivedArrowOver.ofD_degreeZero_single_map] at e1
    have e3 := e1.trans (DerivedArrowOver.ofSh_comp ((constantSheafPullbackIso Λ x).hom.app _) _ (Category.comp_id x))
    have e4 := DerivedArrowOver.ofSh_smul (0 : Λ) ((pbComp Λ x (𝟙 X) x (Category.comp_id x)).inv.app (one Λ X) ≫
      (pb Λ x).map ((etalePullbackIdIso Λ X).hom.app (one Λ X) ≫ a) ≫ (constantSheafPullbackIso Λ x).hom.app (ModuleCat.of Λ Λ))
    rw [zero_smul, zero_smul] at e4
    have e5 := DerivedArrowOver.ofSh_bij.1 (e4.trans e3)
    rw [Functor.map_comp, Category.assoc, eq_comm, Preadditive.IsIso.comp_left_eq_zero,
      Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at e5
    rw [e5, Functor.map_zero]
  rw [this, Functor.map_zero, ofD₀_zero']
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X : SmallScheme₂}
theorem Perfect.inj0 {e : ℤ} {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : Perfect t) (u v : EtaleHypercohomology (done Λ X) 0)
    (h : ∀ x : EtaleHypercohomology (done Λ X) e, t (u.comp x (𝟙 X) e) = t (v.comp x (𝟙 X) e)) : u = v := by
  refine (ht (done Λ X) 0 0 e 0 (by omega)).1 ?_
  ext x
  simpa [DerivedArrowOver.actL_apply', DerivedArrowOver.act_id_map] using h x
variable {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [hΛ : Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ}
  {f : X ⟶ Sp κ} (hf : Good Λ d f)
include hf in
omit [IsAlgClosed κ] in
theorem Good.prod {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) : Good Λ (d + d) (p₁ ≫ f) := by
  have := hf.sm
  have := hf.pr
  have h1 : SmoothOfRelativeDimension d p₁ :=
    (smoothOfRelativeDimension_isStableUnderBaseChange d).of_isPullback sq.flip hf.sm
  have h2 : IsProper p₁ := MorphismProperty.of_isPullback (P := @IsProper) sq.flip hf.pr
  exact ⟨inferInstance, inferInstance, (hf.pbc.bc sq.flip).comp hf.pbc⟩
include hΛ hl hf
theorem exists_fibre_int {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) {e : ℤ} (he : e = 2 * d)
    (t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ) :
    ∃ I : ∀ n m : ℤ, -e + n = m → (EtaleHypercohomology (done Λ W) n →ₗ[Λ] EtaleHypercohomology (done Λ X) m),
      (∀ {i j m i' m' : ℤ} (h : i + j = m) (hi : -e + i = i') (hm : -e + m = m') (y : EtaleHypercohomology (done Λ W) i)
        (x : EtaleHypercohomology (done Λ X) j), I m m' hm (y.comp (puL Λ p₁ j x) (𝟙 W) m) = (I i i' hi y).comp x (𝟙 X) m') ∧
      (∀ h y, I e 0 h (puL Λ p₂ e y) = t y • DerivedArrowOver.id _) ∧
      ∀ (x : Sp κ ⟶ X) (i : X ⟶ W), x ≫ f = 𝟙 _ → i ≫ p₁ = f ≫ x → i ≫ p₂ = 𝟙 X → ∀ h z,
        puL Λ x 0 (I e 0 h z) = t (puL Λ i e z) • DerivedArrowOver.id _ := by
  have := hf.pr
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  obtain ⟨K, φ, -, hφ⟩ := DerivedArrowOver.exists_push f (done Λ X) 0
  have hK : K.IsLE e := (isLE_iff_hypercohomology K e).2 fun n hn => by
    have := hf.cd hl (one Λ X) n (by omega)
    exact (hφ.acyc n n (by omega)).1.subsingleton
  obtain ⟨T, hT⟩ := exists_top_arrow K e hK (t ∘ₗ φ.actLinearMap e e)
  have hT' : ∀ h y, trG hφ T e 0 h y = t y • DerivedArrowOver.id _ := fun h y => by
    obtain ⟨w, rfl⟩ := hφ.surj e y
    rw [trG_act, DerivedArrowOver.act_id_map _ _ (by omega), hT]
    rfl
  have hχ := DerivedArrowOver.cart_isCartesianOfDegree f K
  obtain ⟨φ₁, hb⟩ := exists_isBC sq.flip φ (DerivedArrowOver.u p₂) (DerivedArrowOver.cartesianArrow f K) (DerivedArrowOver.cst_isCartesianOfDegree _) hχ
  have hφ₁ : φ₁.IsPush := hf.pbc.baseChangeAlong_of_properBaseChange f φ₁ φ _ _ hb (bounded_single₂ _) hφ
  obtain ⟨T₁, hT₁⟩ := (hχ.bij (𝟙 X) f (Category.id_comp f) (-e) (-e) (add_zero _) (done Λ X)).2
    ((DerivedArrowOver.u f).comp T f (-e))
  simp only at hT₁
  refine ⟨fun n m h => trG hφ₁ T₁ n m h, fun h hi hm y x => trG_projection_formula hφ₁ T₁ h hi hm y x, fun h y => ?_,
    fun x i hx h₁ h₂ h z => ?_⟩
  · rw [← trG_baseChange hφ hφ₁ hb.sq.w.symm hb.w hT₁ h y, hT', map_smul, puL_one]
  · obtain ⟨χ', hχ'⟩ := (hχ.bij x (𝟙 _) hx 0 0 (add_zero _) K).2 (DerivedArrowOver.id K)
    simp only at hχ'
    have hi : (i ≫ p₁) ≫ f = f := by rw [h₁, Category.assoc, hx, Category.comp_id]
    have w : φ.comp χ' (i ≫ p₁) 0 h₁.symm = (DerivedArrowOver.u i).comp φ₁ (i ≫ p₁) 0 := by
      apply (hχ.bij (i ≫ p₁) f hi 0 0 (add_zero _) _).1
      simp only
      rw [DerivedArrowOver.comp_assoc (fg := 𝟙 _) (b := 0) φ χ' _ h₁.symm hx hi (by omega) (by omega) (by omega), hχ',
        DerivedArrowOver.comp_id, DerivedArrowOver.comp_assoc (fg := p₂ ≫ f) (b := 0) _ φ₁ _ rfl sq.w hi (by omega) (by omega) (by omega),
        hb.w, ← DerivedArrowOver.comp_assoc (ef := 𝟙 X) (a := 0) _ _ φ h₂ rfl (Category.id_comp f) (by omega) (by omega)
        (by omega), DerivedArrowOver.cst_comp, DerivedArrowOver.cst_id, DerivedArrowOver.id_comp]
    have wT : T.comp χ' x (-e) = (DerivedArrowOver.u x).comp T₁ x (-e) := by
      apply (hχ.bij x (𝟙 _) hx (-e) (-e) (add_zero _) _).1
      simp only
      rw [DerivedArrowOver.comp_assoc (fg := 𝟙 _) (b := 0) T χ' _ (Category.id_comp x) hx hx (by omega) (by omega) (by omega),
        hχ', DerivedArrowOver.comp_id, DerivedArrowOver.comp_assoc (fg := f) (b := -e) _ T₁ _ (Category.comp_id x) (Category.id_comp f) hx
        (by omega) (by omega) (by omega), hT₁,
        ← DerivedArrowOver.comp_assoc (ef := 𝟙 _) (a := 0) _ _ T hx (Category.comp_id f) (Category.id_comp _) (by omega)
        (by omega) (by omega), DerivedArrowOver.cst_comp, DerivedArrowOver.cst_id, DerivedArrowOver.id_comp]
    rw [trG_baseChange hφ₁ hφ h₁.symm w wT h z, hT']
theorem exists_perfect_prod' {p₁ p₂ : W ⟶ X} (sq : IsPullback p₁ p₂ f f) {e e' : ℤ} (he : e = 2 * d) (he' : e + e = e')
    {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : Perfect t) : ∃ t' : EtaleHypercohomology (done Λ W) e' →ₗ[Λ] Λ, Perfect t' ∧
      (∀ x y, t' (box p₁ p₂ x y e') = t x * t y) ∧
      ∀ (Δ : X ⟶ W), Δ ≫ p₁ = 𝟙 X → Δ ≫ p₂ = 𝟙 X → ∀ δ, IsDiag he' t t' Δ δ → ∀ (x : Sp κ ⟶ X) (i : X ⟶ W),
        x ≫ f = 𝟙 _ → i ≫ p₁ = f ≫ x → i ≫ p₂ = 𝟙 X → t (puL Λ i e δ) = 1 := by
  obtain ⟨I, hp, h2, hx⟩ := exists_fibre_int hl hf sq he t
  have k₁ : -e + e' = e := by omega
  have k₀ : -e + e = 0 := by omega
  have hW := hf.prod sq
  refine ⟨t ∘ₗ I e' e k₁, perfect_of_inj' hl hW (by push_cast; omega) _ fun r hr => ?_, fun x y => ?_,
    fun Δ d₁ d₂ δ hδ x i a₀ a₁ a₂ => ?_⟩
  · have := hW.pr
    refine h0_zero_of_points (p₁ ≫ f) r fun w hw => ?_
    have a₀ : (w ≫ p₁) ≫ f = 𝟙 _ := by rw [Category.assoc, hw]
    have c : (f ≫ w ≫ p₁) ≫ f = 𝟙 X ≫ f := by rw [Category.assoc, a₀]; simp
    have a₁ := sq.lift_fst _ _ c
    have a₂ := sq.lift_snd _ _ c
    generalize sq.lift _ _ c = i at a₁ a₂
    have hw' : w = (w ≫ p₂) ≫ i := by
      refine sq.hom_ext ?_ (by simp [a₂])
      rw [Category.assoc, a₁, Category.assoc, ← sq.w_assoc, ← Category.assoc p₁, ← Category.assoc w, hw,
        Category.id_comp]
    have hi : puL Λ i 0 r = 0 := ht.inj0 _ _ fun y => by
      have e1 : I e 0 k₀ (r.comp (puL Λ p₂ e y) (𝟙 W) e) = 0 := ht.inj0 _ _ fun x => by
        rw [← hp he' k₀ k₁, DerivedArrowOver.assoc1 (a := e) (b := e') (c := e') _ _ _ (by omega) (by omega) (by omega),
          DerivedArrowOver.zero_comp, map_zero]
        exact hr _
      have e2 := hx _ i a₀ a₁ a₂ k₀ (r.comp (puL Λ p₂ e y) (𝟙 W) e)
      rw [e1, map_zero, puL_mul' i (by omega), ← puL_comp', a₂, puL_id'] at e2
      rw [DerivedArrowOver.zero_comp, map_zero]
      exact smul_id_inj (e2.symm.trans (zero_smul _ _).symm)
    rw [hw', puL_comp', hi, map_zero]
  · have : (e * e).negOnePow = 1 := Int.negOnePow_even _ ⟨d * e, by rw [he]; ring⟩
    rw [box, cup_comm _ _ he', this, one_smul, LinearMap.comp_apply, hp he' k₀ k₁, h2, DerivedArrowOver.smul_comp, DerivedArrowOver.id_comp,
      map_smul, smul_eq_mul, mul_comm]
  · have e1 : I e 0 k₀ δ = DerivedArrowOver.id _ := ht.inj0 _ _ fun w => by
      have := hδ (puL Λ p₁ e w)
      rw [← puL_comp', d₁, puL_id', LinearMap.comp_apply, hp he' k₀ k₁] at this
      rw [this, DerivedArrowOver.id_comp]
    have e2 := hx x i a₀ a₁ a₂ k₀ δ
    rw [e1, puL_one] at e2
    exact smul_id_inj (e2.symm.trans (one_smul _ _).symm)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y C : SmallScheme₂}
namespace DerivedArrowOver
theorem comp_units_smul₂ {f : X ⟶ Y} {g : Y ⟶ W} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ W} (φ : DerivedArrowOver f n K L)
    (u : ℤˣ) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) : φ.comp (u • ψ) fg k h hk = u • φ.comp ψ fg k h hk := by
  simp only [Units.smul_def]; exact map_zsmul (φ.lcomp m k M fg h hk) _ _
theorem units_smul_comp₂ {f : X ⟶ Y} {g : Y ⟶ W} {n m : ℤ} {K : D Λ X} {L : D Λ Y} {M : D Λ W} (u : ℤˣ)
    (φ : DerivedArrowOver f n K L) (ψ : DerivedArrowOver g m L M) {fg k} (h hk) : (u • φ).comp ψ fg k h hk = u • φ.comp ψ fg k h hk := by
  simp only [Units.smul_def]; exact map_zsmul (ψ.rightCompLinear n k K fg h hk) _ _
end DerivedArrowOver
theorem box_mul (p₁ : W ⟶ X) (p₂ : W ⟶ Y) {i j i' j' m m' k₁ k₂ M : ℤ} (x : EtaleHypercohomology (done Λ X) i) (y : EtaleHypercohomology (done Λ Y) j)
    (x' : EtaleHypercohomology (done Λ X) i') (y' : EtaleHypercohomology (done Λ Y) j') (h : i + j = m) (h' : i' + j' = m') (hk₁ : i + i' = k₁)
    (hk₂ : j + j' = k₂) (hM : m + m' = M) :
    (box p₁ p₂ x y m h).comp (box p₁ p₂ x' y' m' h') (𝟙 W) M =
      (j * i').negOnePow • box p₁ p₂ (x.comp x' (𝟙 X) k₁) (y.comp y' (𝟙 Y) k₂) M (by omega) := by
  unfold box
  rw [puL_mul p₁ hk₁, puL_mul p₂ hk₂]
  set A := puL Λ p₁ i x
  set B := puL Λ p₂ j y
  set A' := puL Λ p₁ i' x'
  set B' := puL Λ p₂ j' y'
  rw [DerivedArrowOver.assoc1 (a := m) (b := j + m') (c := M) A B _ (by omega) (by omega) (by omega),
    ← DerivedArrowOver.assoc1 (a := j + i') (b := m') (c := j + m') B A' B' (by omega) (by omega) (by omega),
    cup_comm B A' (by omega), DerivedArrowOver.units_smul_comp₂, DerivedArrowOver.comp_units_smul₂,
    DerivedArrowOver.assoc1 (a := j + i') (b := k₂) (c := j + m') A' B B' (by omega) (by omega) (by omega),
    ← DerivedArrowOver.assoc1 (a := k₁) (b := j + m') (c := M) A A' _ (by omega) (by omega) (by omega)]
theorem puL_box (g : C ⟶ W) (p₁ : W ⟶ X) (p₂ : W ⟶ Y) {i j m : ℤ} (x : EtaleHypercohomology (done Λ X) i) (y : EtaleHypercohomology (done Λ Y) j)
    (h : i + j = m) : puL Λ g m (box p₁ p₂ x y m h) = (puL Λ (g ≫ p₁) i x).comp (puL Λ (g ≫ p₂) j y) (𝟙 C) m := by
  unfold box
  rw [puL_mul g h, puL_comp, puL_comp]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X : SmallScheme₂}
theorem sign_aux {d i₀ : ℕ} (h : i₀ ≤ 2 * d) : ((i₀ : ℤ) * ((2 * d - i₀ : ℕ) : ℤ)).negOnePow = (i₀ : ℤ).negOnePow := by
  rw [Nat.cast_sub h, show (i₀ : ℤ) * (((2 * d : ℕ) : ℤ) - i₀) = 2 * (d * i₀) - i₀ * i₀ by push_cast; ring,
    Int.negOnePow_sub, Int.negOnePow_two_mul, Int.negOnePow_mul_self, one_mul]
theorem sign_aux' {d i₀ : ℕ} (h : i₀ ≤ 2 * d) :
    ((2 * (d : ℤ) - ((2 * d - i₀ : ℕ) : ℤ)) * i₀).negOnePow = (i₀ : ℤ).negOnePow := by
  rw [show 2 * (d : ℤ) - ((2 * d - i₀ : ℕ) : ℤ) = i₀ by omega, Int.negOnePow_mul_self]
theorem box_zero_left (p₁ p₂ : W ⟶ X) {i j m : ℤ} (y : EtaleHypercohomology (done Λ X) j) (h : i + j = m) :
    box p₁ p₂ (0 : EtaleHypercohomology (done Λ X) i) y m h = 0 := by
  unfold box; rw [map_zero, DerivedArrowOver.zero_comp]
theorem box_zero_right (p₁ p₂ : W ⟶ X) {i j m : ℤ} (x : EtaleHypercohomology (done Λ X) i) (h : i + j = m) :
    box p₁ p₂ x (0 : EtaleHypercohomology (done Λ X) j) m h = 0 := by
  unfold box; rw [map_zero, DerivedArrowOver.comp_zero]
def kunnethDiagonalClass (p₁ p₂ : W ⟶ X) (d : ℕ) (ι : ℕ → Type) [∀ i, Fintype (ι i)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) i)
    (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) (2 * d - i)) : EtaleHypercohomology (done Λ W) (2 * d) :=
  ∑ i ∈ Finset.range (2 * d + 1), ∑ j, box p₁ p₂ (a i j) (b i j) (2 * d) (by omega)
theorem pair_D (p₁ p₂ : W ⟶ X) {d : ℕ} (t : EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ)
    (t' : EtaleHypercohomology (done Λ W) (2 * d + 2 * d) →ₗ[Λ] Λ) (hprod : ∀ x y, t' (box p₁ p₂ x y (2 * d + 2 * d)) = t x * t y)
    (hcd : ∀ n : ℤ, 2 * d < n → ∀ x : EtaleHypercohomology (done Λ X) n, x = 0)
    (ι : ℕ → Type) [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) i)
    (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) (2 * d - i)) (s : Λ)
    (gen : ∀ i ≤ 2 * d, ∀ x : EtaleHypercohomology (done Λ X) i, s • x ∈ Submodule.span Λ (Set.range (a i)))
    (dual : ∀ i ≤ 2 * d, ∀ j j', t ((b i j).comp (a i j') (𝟙 X) _) = if j = j' then s else 0)
    (i₀ : ℕ) (hi₀ : i₀ ≤ 2 * d) (x' : EtaleHypercohomology (done Λ X) i₀) (y' : EtaleHypercohomology (done Λ X) ((2 * d - i₀ : ℕ) : ℤ)) :
    s * t' ((kunnethDiagonalClass p₁ p₂ d ι a b).comp (box p₁ p₂ x' y' (2 * d) (by omega)) (𝟙 W) (2 * d + 2 * d)) =
      s * s * t (x'.comp y' (𝟙 X) (2 * d)) := by
  unfold kunnethDiagonalClass
  rw [DerivedArrowOver.sum_comp', map_sum, Finset.sum_eq_single (2 * d - i₀)]
  · rw [DerivedArrowOver.sum_comp', map_sum]
    have each : ∀ j, t' ((box p₁ p₂ (a (2 * d - i₀) j) (b (2 * d - i₀) j) (2 * d) (by omega)).comp
        (box p₁ p₂ x' y' (2 * d) (by omega)) (𝟙 W) (2 * d + 2 * d)) =
        (((i₀ : ℤ).negOnePow : ℤ) : Λ) * (t ((a (2 * d - i₀) j).comp x' (𝟙 X) (2 * d)) *
          t ((b (2 * d - i₀) j).comp y' (𝟙 X) (2 * d))) := by
      intro j
      rw [box_mul p₁ p₂ (a (2 * d - i₀) j) (b (2 * d - i₀) j) x' y' (by omega) (by omega) (k₁ := 2 * d) (k₂ := 2 * d)
        (by omega) (by omega) (by omega), Units.smul_def, map_zsmul, hprod, sign_aux' hi₀, zsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _ => each j)]
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun Λ).1 (gen (2 * d - i₀) (by omega) y')
    have hb : ∀ j, s * t ((b (2 * d - i₀) j).comp y' (𝟙 X) (2 * d)) = r j * s := by
      intro j
      rw [← smul_eq_mul, ← map_smul, ← DerivedArrowOver.comp_smul, ← hr, DerivedArrowOver.comp_sum', map_sum]
      simp_rw [DerivedArrowOver.comp_smul, map_smul, dual (2 * d - i₀) (by omega)]
      simp [Finset.sum_ite_eq]
    have hy : s * t (y'.comp x' (𝟙 X) (2 * d)) = ∑ j, r j * t ((a (2 * d - i₀) j).comp x' (𝟙 X) (2 * d)) := by
      rw [← smul_eq_mul, ← map_smul, ← DerivedArrowOver.smul_comp, ← hr, DerivedArrowOver.sum_comp', map_sum]
      simp_rw [DerivedArrowOver.smul_comp, map_smul, smul_eq_mul]
    rw [cup_comm x' y' (by omega), Units.smul_def, map_zsmul, sign_aux hi₀, zsmul_eq_mul]
    calc s * ∑ j, (((i₀ : ℤ).negOnePow : ℤ) : Λ) * (t ((a (2 * d - i₀) j).comp x' (𝟙 X) (2 * d)) *
          t ((b (2 * d - i₀) j).comp y' (𝟙 X) (2 * d)))
        = (((i₀ : ℤ).negOnePow : ℤ) : Λ) * ∑ j, t ((a (2 * d - i₀) j).comp x' (𝟙 X) (2 * d)) *
          (s * t ((b (2 * d - i₀) j).comp y' (𝟙 X) (2 * d))) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = (((i₀ : ℤ).negOnePow : ℤ) : Λ) * (s * (s * t (y'.comp x' (𝟙 X) (2 * d)))) := by
          simp_rw [hb]; rw [hy]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by ring
  · intro i _ hne
    rw [DerivedArrowOver.sum_comp', map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [box_mul p₁ p₂ (a i j) (b i j) x' y' (by omega) (by omega) (k₁ := i + i₀)
      (k₂ := (2 * d - i) + ((2 * d - i₀ : ℕ) : ℤ)) rfl rfl (by omega)]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hcd _ (by omega) ((b i j).comp y' (𝟙 X) _), box_zero_right, smul_zero, map_zero]
    · rw [hcd _ (by omega) ((a i j).comp x' (𝟙 X) _), box_zero_left, smul_zero, map_zero]
  · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
end EtaleCohomologyTheory
end
end
section
namespace EtaleCohomologyTheory
alias kun := kunneth_mem_span_box
alias fix_finite := fix_finite'
alias exists_perfect_prod := exists_perfect_prod'
alias perfect_of_inj := perfect_of_inj'
alias loc := loc'
end EtaleCohomologyTheory
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X C : SmallScheme₂}
theorem sign_aux'' (d i : ℕ) : ((i : ℤ) * (2 * d - i)).negOnePow = (i : ℤ).negOnePow := by
  rw [show (i : ℤ) * (2 * d - i) = 2 * (d * i) - i * i by ring, Int.negOnePow_sub, Int.negOnePow_two_mul,
    Int.negOnePow_mul_self, one_mul]
variable {κ : Type} [Field κ] [IsAlgClosed κ] {l k : ℕ} [hΛ : Coef Λ l k] (hl : (l : κ) ≠ 0) {d : ℕ}
  {f : X ⟶ Sp κ} (hf : Good Λ d f)
include hΛ hl hf
theorem lefschetz_alternating_trace_field {t : EtaleHypercohomology (done Λ X) (2 * d) →ₗ[Λ] Λ} (ht : Perfect t) {c : C ⟶ X} [IsFinite c] {γ : C ⟶ X}
    (hγ : γ ≫ f = c ≫ f) {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush) (τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P)
    (m : (Sp κ ⟶ C) → Λ) (hm : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → IsWt φ τ x m)
    (hc : ∀ z : Sp κ ⟶ C, z ≫ c ≫ f = 𝟙 _ → z ≫ γ = z ≫ c → Contr γ c (z (IsLocalRing.closedPoint κ)))
    (ι : ℕ → Type) [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (a : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) i)
    (b : ∀ i : ℕ, ι i → EtaleHypercohomology (done Λ X) (2 * d - i)) (s : Λ)
    (gen : ∀ i ≤ 2 * d, ∀ x : EtaleHypercohomology (done Λ X) i, s • x ∈ Submodule.span Λ (Set.range (a i)))
    (dual : ∀ i ≤ 2 * d, ∀ j j', t ((b i j).comp (a i j') (𝟙 X) _) = if j = j' then s else 0) :
    s ^ (4 * d + 4) * ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i *
        ∑ j, t ((b i j).comp (trL hφ τ i (puL Λ γ i (a i j))) (𝟙 X) _) =
      s ^ (4 * d + 4) * (s * ∑ᶠ z ∈ {z : Sp κ ⟶ C | z ≫ c ≫ f = 𝟙 _ ∧ z ≫ γ = z ≫ c}, m z) := by
  have hcd : ∀ n : ℤ, 2 * d < n → ∀ x : EtaleHypercohomology (done Λ X) n, x = 0 := fun n hn x =>
    @Subsingleton.elim _ (Good.cd hl hf (one Λ X) n hn) x 0
  obtain ⟨W, p₁, p₂, sq⟩ : ∃ (W : SmallScheme₂) (p₁ p₂ : W ⟶ X), IsPullback p₁ p₂ f f :=
    ⟨_, _, _, IsPullback.of_hasPullback f f⟩
  obtain ⟨Δ, h₁, h₂⟩ : ∃ Δ : X ⟶ W, Δ ≫ p₁ = 𝟙 X ∧ Δ ≫ p₂ = 𝟙 X :=
    ⟨sq.lift (𝟙 X) (𝟙 X) rfl, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  obtain ⟨Γ, g₁, g₂⟩ : ∃ Γ : C ⟶ W, Γ ≫ p₁ = γ ∧ Γ ≫ p₂ = c :=
    ⟨sq.lift γ c hγ, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have he' : (2 * d : ℤ) + 2 * d = 2 * d + 2 * d := rfl
  obtain ⟨t', ht', hprod, hnorm⟩ := exists_perfect_prod hl hf sq (e := 2 * d) rfl he' ht
  obtain ⟨δ, hδ'⟩ := (ht' (done Λ W) 0 0 (2 * d) (2 * d) (by omega)).2 (t ∘ₗ puL Λ Δ (2 * d))
  have hδ : IsDiag he' t t' Δ δ := fun z => by
    have := LinearMap.congr_fun hδ' z
    simpa [DerivedArrowOver.actL_apply', DerivedArrowOver.act_id_map] using this
  have hloc := loc hl hf sq rfl he' t ht' h₁ h₂ hδ (hnorm Δ h₁ h₂ δ hδ) g₁ g₂ hφ τ m hm hc
  have := hf.pr
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have hind : ∀ i ≤ 2 * d, ∀ r : ι i → Λ, ∑ j, r j • a i j = 0 → ∀ j, s * r j = 0 := by
    intro i hi r hr j'
    have := congrArg (fun x => t ((b i j').comp x (𝟙 X) (2 * d))) hr
    simp only [DerivedArrowOver.comp_sum', DerivedArrowOver.comp_smul, map_sum, map_smul, dual i hi, DerivedArrowOver.comp_zero, map_zero, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    rw [mul_comm]; exact this
  let E := s • kunnethDiagonalClass p₁ p₂ d ι a b - (s * s) • δ
  have hgen : ∀ v ∈ Submodule.span Λ {w | ∃ (i : ℕ) (_ : i ≤ 2 * d) (j : ι i) (n : ℤ) (h : i + n = 2 * (d : ℤ))
      (y : EtaleHypercohomology (done Λ X) n), w = box p₁ p₂ (a i j) y (2 * d) h}, t' (E.comp v (𝟙 W) (2 * d + 2 * d)) = 0 := by
    intro v hv
    refine (Submodule.span_le (p := LinearMap.ker (t' ∘ₗ E.lcomp (g := 𝟙 W) (2 * d) (2 * d + 2 * d) (done Λ W) (𝟙 W)
      (by simp) (by omega)))).2 ?_ hv
    rintro _ ⟨i₀, hi₀, j, n, hn, y, rfl⟩
    obtain rfl : n = ((2 * d - i₀ : ℕ) : ℤ) := by omega
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, DerivedArrowOver.lcomp_apply, E]
    rw [DerivedArrowOver.sub_comp', DerivedArrowOver.smul_comp, DerivedArrowOver.smul_comp, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      pair_D p₁ p₂ t t' hprod hcd ι a b s gen dual i₀ hi₀ (a i₀ j) y, hδ, puL_box, h₁, h₂, puL_id, puL_id, sub_self]
  have hE : s ^ (2 * (2 * d + 1)) • E = 0 := by
    apply (ht' (done Λ W) 0 0 (2 * d) (2 * d) (by omega)).1
    ext w
    simp only [LinearMap.comp_apply, DerivedArrowOver.actL_apply']
    rw [DerivedArrowOver.act_id_map _ _ (by omega), DerivedArrowOver.act_id_map _ _ (by omega), DerivedArrowOver.zero_comp, map_zero, DerivedArrowOver.smul_comp,
      ← DerivedArrowOver.comp_smul]
    exact hgen _ (kunneth_mem_span_box hf.pbc sq (2 * d) (fun n hn => Good.cd hl hf (one Λ X) n (by exact_mod_cast hn)) ι a s gen
      hind (2 * d) w)
  have hterm : ∀ i ∈ Finset.range (2 * d + 1), ∀ j,
      t (trL hφ τ (2 * d) (puL Λ Γ (2 * d) (box p₁ p₂ (a i j) (b i j) (2 * d) (by omega)))) =
        (-1) ^ i * t ((b i j).comp (trL hφ τ i (puL Λ γ i (a i j))) (𝟙 X) _) := by
    intro i _ j
    rw [puL_box, g₁, g₂, trL_projection_formula hφ (by omega), cup_comm _ _ (by omega), Units.smul_def, map_zsmul,
      sign_aux'' d i, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  have hD : t (trL hφ τ (2 * d) (puL Λ Γ (2 * d) (kunnethDiagonalClass p₁ p₂ d ι a b))) = ∑ i ∈ Finset.range (2 * d + 1),
      (-1) ^ i * ∑ j, t ((b i j).comp (trL hφ τ i (puL Λ γ i (a i j))) (𝟙 X) _) := by
    unfold kunnethDiagonalClass
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hterm i hi j
  have hΦ := congrArg (fun v => t (trL hφ τ (2 * d) (puL Λ Γ (2 * d) v))) hE
  simp only [E, map_smul, map_sub, map_zero, smul_eq_mul, hD, hloc] at hΦ
  linear_combination s * hΦ
end EtaleCohomologyTheory
end
end
