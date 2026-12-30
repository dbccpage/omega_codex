import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem exists_cpt (u : Y ⟶ X) (M : ModuleCat.{0} Λ) :
    ∃ α : DerivedArrowOver (𝟙 Y) 0 ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) ((derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))),
      α.comp (DerivedArrowOver.cartesianArrow u _) u 0 = DerivedArrowOver.cst u M :=
  ((DerivedArrowOver.cart_isCartesianOfDegree u _).bij (𝟙 Y) u (by simp) 0 0 (by simp) _).2 _

def cpt (u : Y ⟶ X) (M : ModuleCat.{0} Λ) :
    DerivedArrowOver (𝟙 Y) 0 ((singleTerm₂ Λ Y).obj ((cst Λ Y).obj M)) ((derivedEtalePullback Λ u).obj ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))) :=
  (exists_cpt u M).choose

theorem cpt_spec (u : Y ⟶ X) (M : ModuleCat.{0} Λ) : (cpt u M).comp (DerivedArrowOver.cartesianArrow u _) u 0 = DerivedArrowOver.cst u M :=
  (exists_cpt u M).choose_spec

theorem cpt_acyc (u : Y ⟶ X) (M : ModuleCat.{0} Λ) : (cpt u M).Acyc := by
  have h : (cpt u M).IsCartesianOfDegree := by
    refine DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := u) (k := 0) (by simp) (by simp) ?_ (DerivedArrowOver.cart_isCartesianOfDegree u _)
    rw [cpt_spec]; exact DerivedArrowOver.cst_isCartesianOfDegree M
  exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 h).acyc

theorem cpt_res (u : Y ⟶ X) (b : Z ⟶ Y) (M : ModuleCat.{0} Λ) {n : ℤ}
    (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) u n) :
    (cpt (b ≫ u) M).act (c.res b (b ≫ u)) n = (DerivedArrowOver.cst b M).act ((cpt u M).act c n) n := by
  have key : (cpt (b ≫ u) M).comp (DerivedArrowOver.tr _ b u (b ≫ u)) b 0 = (DerivedArrowOver.cst b M).comp (cpt u M) b 0 := by
    apply ((DerivedArrowOver.cart_isCartesianOfDegree u _).bij b (b ≫ u) rfl 0 0 (by simp) _).1
    simp only
    rw [DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) _ _ _ (by simp) rfl (by simp) (by simp) (by simp) (by simp),
      DerivedArrowOver.comp_assoc (a := 0) (b := 0) (c := 0) (fg := u) _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), DerivedArrowOver.tr_comp_cart_eq_cart, cpt_spec,
      cpt_spec, DerivedArrowOver.cst_comp]
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act (ef := b) (a := n) (d := 0) _ _ _ (by simp) (by simp) (by simp) (by simp),
    DerivedArrowOver.act_act (ef := b) (a := n) (d := 0) _ _ _ (by simp) (by simp) (by simp) (by simp), key]

theorem cpt_res' (u : Y ⟶ X) (b : Z ⟶ Y) (a' : Z ⟶ X) (h : b ≫ u = a') (M : ModuleCat.{0} Λ) {n : ℤ}
    (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) u n) :
    (cpt a' M).act (c.res b a' h) n = (DerivedArrowOver.cst b M).act ((cpt u M).act c n) n := by
  subst h; exact cpt_res u b M c

theorem cpt_bij (u : Y ⟶ X) (M : ModuleCat.{0} Λ) (n : ℤ) :
    Function.Bijective fun c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) u n => (cpt u M).act c n :=
  cpt_acyc u M n n (zero_add n)

theorem act_sub {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (c d : EtaleHypercohomology L n)
    (h : m + n = k) : φ.act (c - d) k = φ.act c k - φ.act d k :=
  map_sub (φ.actLinearMap n k h) c d

theorem act_zero {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L)
    (h : m + n = k) : φ.act (0 : EtaleHypercohomology L n) k = 0 :=
  map_zero (φ.actLinearMap n k h)

end AffineLineCharts
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem subsingleton_HH_of_isEmpty [IsEmpty X] (K : D Λ X) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  have : ∀ i : Empty, IsOpenImmersion ((fun i => i.elim : ∀ i : Empty, X ⟶ X) i) := fun i => i.elim
  have h := HH_disjoint_union_bijective (ι := Empty) (U := fun _ => X) (fun i => i.elim) (fun x => isEmptyElim x) K n
  exact ⟨fun a b => h.1 (funext fun i => i.elim)⟩

theorem bij_of_sub {A B : Type*} [Zero A] [Subsingleton A] [Subsingleton B] (f : A → B) :
    Function.Bijective f :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

theorem DerivedArrowOver.IsCartesianOfDegree.acyc_iso {f : X ⟶ Y} [IsIso f] {n : ℤ} {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver f n K L}
    (h : φ.IsCartesianOfDegree) : φ.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree φ).2 h).acyc

theorem DerivedArrowOver.cst_acyc_iso (f : X ⟶ Y) [IsIso f] (M : ModuleCat.{0} Λ) : (DerivedArrowOver.cst f M).Acyc :=
  (DerivedArrowOver.cst_isCartesianOfDegree M).acyc_iso

theorem exists_kappa (a : W ⟶ X) (M : ModuleCat.{0} Λ) :
    ∃ κ : DerivedArrowOver (𝟙 W) 0 ((singleTerm₂ Λ W).obj ((cst Λ W).obj M)) ((derivedEtalePullback Λ a).obj ((singleTerm₂ Λ X).obj ((cst Λ X).obj M))),
      κ.comp (DerivedArrowOver.cartesianArrow a _) a 0 = DerivedArrowOver.cst a M :=
  (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree a _) (𝟙 W) a (by simp) 0 0 (by simp) _).2 (DerivedArrowOver.cst a M)

def kappa (a : W ⟶ X) (M : ModuleCat.{0} Λ) := (exists_kappa (Λ := Λ) a M).choose

theorem kappa_spec (a : W ⟶ X) (M : ModuleCat.{0} Λ) :
    (kappa (Λ := Λ) a M).comp (DerivedArrowOver.cartesianArrow a _) a 0 = DerivedArrowOver.cst a M := (exists_kappa a M).choose_spec

theorem kappa_isCartesianOfDegree (a : W ⟶ X) (M : ModuleCat.{0} Λ) : (kappa (Λ := Λ) a M).IsCartesianOfDegree :=
  DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ ((kappa_spec a M).symm ▸ DerivedArrowOver.cst_isCartesianOfDegree M) (DerivedArrowOver.cart_isCartesianOfDegree a _)


abbrev cK (X : SmallScheme₂) (M : ModuleCat.{0} Λ) : D Λ X := (singleTerm₂ Λ X).obj ((cst Λ X).obj M)

def cstE (a : W ⟶ X) (M : ModuleCat.{0} Λ) (n : ℤ) : PullbackHypercohomologyAlong (cK X M) a n ≃ₗ[Λ] EtaleHypercohomology (cK (Λ := Λ) W M) n :=
  LinearEquiv.ofBijective ((kappa a M).actLinearMap n n) ((kappa_isCartesianOfDegree a M).acyc_iso n n (by simp))

theorem cstE_apply (a : W ⟶ X) (M : ModuleCat.{0} Λ) (n : ℤ) (c : PullbackHypercohomologyAlong (cK X M) a n) :
    cstE a M n c = (kappa a M).act c n := rfl

theorem kappa_tr {W' : SmallScheme₂} (b : W' ⟶ W) (a : W ⟶ X) (a' : W' ⟶ X) (h : b ≫ a = a') (M : ModuleCat.{0} Λ) :
    (kappa (Λ := Λ) a' M).comp (DerivedArrowOver.tr _ b a a' h) b 0 = (DerivedArrowOver.cst b M).comp (kappa a M) b 0 := by
  apply (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree a _) b a' h 0 0 (by simp) _).1
  simp only
  rw [DerivedArrowOver.comp_assoc _ _ _ (Category.id_comp b) h h (add_zero 0) (add_zero 0) (add_zero 0), DerivedArrowOver.tr_comp_cart_eq_cart, kappa_spec,
    DerivedArrowOver.comp_assoc _ _ _ (Category.comp_id b) (Category.id_comp a) h (add_zero 0) (add_zero 0) (add_zero 0), kappa_spec,
    DerivedArrowOver.cst_comp]

theorem cstE_res {W' : SmallScheme₂} {a : W ⟶ X} (M : ModuleCat.{0} Λ) {n : ℤ} (c : PullbackHypercohomologyAlong (cK X M) a n) (b : W' ⟶ W)
    (a' : W' ⟶ X) (h : b ≫ a = a') :
    cstE a' M n (c.res b a' h) = (DerivedArrowOver.cst b M).act (cstE a M n c) n := by
  simp only [cstE_apply, PullbackHypercohomologyAlong.res]
  rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp b) (zero_add _) (zero_add _) (add_zero 0),
    DerivedArrowOver.act_act _ _ _ (Category.comp_id b) (zero_add _) (zero_add _) (add_zero 0), kappa_tr]

theorem pi_bij {ι : Type*} {A B : ι → Type*} (f : ∀ i, A i → B i) (h : ∀ i, Function.Bijective (f i)) :
    Function.Bijective (fun (x : ∀ i, A i) i => f i (x i)) :=
  ⟨fun x y hxy => funext fun i => (h i).1 (congrFun hxy i),
    fun y => ⟨fun i => ((h i).2 (y i)).choose, funext fun i => ((h i).2 (y i)).choose_spec⟩⟩

theorem bijective_cohomology_sum_constantSheaf {ι : Type} [Finite ι] {U : ι → SmallScheme₂} (u : ∀ i, U i ⟶ X) [∀ i, IsOpenImmersion (u i)]
    (cov : ∀ x, ∃! i, x ∈ Set.range (u i)) (M : ModuleCat.{0} Λ) (n : ℤ) :
    Function.Bijective fun (c : EtaleHypercohomology (cK X M) n) (i : ι) => (DerivedArrowOver.cst (u i) M).act c n := by
  have e : (fun (c : EtaleHypercohomology (cK X M) n) (i : ι) => (DerivedArrowOver.cst (u i) M).act c n) =
      (fun x i => (kappa (u i) M).act (x i) n) ∘ fun (c : EtaleHypercohomology (cK X M) n) (i : ι) => (DerivedArrowOver.cartesianArrow (u i) _).act c n := by
    funext c i
    simp only [Function.comp_apply]
    rw [DerivedArrowOver.act_act _ _ _ (Category.id_comp (u i)) (zero_add _) (zero_add _) (add_zero 0), kappa_spec]
  rw [e]
  exact (pi_bij _ fun i => (kappa_isCartesianOfDegree (u i) M).acyc_iso n n (by simp)).comp (HH_disjoint_union_bijective u cov _ n)

theorem acyc_cst_of_sum {X' S' : SmallScheme₂} (p : X' ⟶ S') (M : ModuleCat.{0} Λ) {ι : Type} [Finite ι]
    {U U' : ι → SmallScheme₂} (u : ∀ i, U i ⟶ S') (u' : ∀ i, U' i ⟶ X') (q : ∀ i, U' i ⟶ U i)
    [∀ i, IsOpenImmersion (u i)] [∀ i, IsOpenImmersion (u' i)]
    (cov : ∀ x, ∃! i, x ∈ Set.range (u i)) (cov' : ∀ x, ∃! i, x ∈ Set.range (u' i))
    (w : ∀ i, u' i ≫ p = q i ≫ u i) (hq : ∀ i, (DerivedArrowOver.cst (q i) M).Acyc) : (DerivedArrowOver.cst p M).Acyc := by
  intro n k hk
  obtain rfl : n = k := by omega
  have e : (fun (c : EtaleHypercohomology (cK X' M) n) (i : ι) => (DerivedArrowOver.cst (u' i) M).act c n) ∘ (fun c => (DerivedArrowOver.cst p M).act c n) =
      (fun x i => (DerivedArrowOver.cst (q i) M).act (x i) n) ∘ fun (c : EtaleHypercohomology (cK S' M) n) (i : ι) => (DerivedArrowOver.cst (u i) M).act c n := by
    funext c i
    simp only [Function.comp_apply]
    rw [DerivedArrowOver.act_act _ _ _ rfl (zero_add _) (zero_add _) (add_zero 0), DerivedArrowOver.act_act _ _ _ rfl (zero_add _) (zero_add _) (add_zero 0),
      DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp, w]
  have := e ▸ (pi_bij _ fun i => hq i n n (by simp)).comp (bijective_cohomology_sum_constantSheaf u cov M n)
  exact (Function.Bijective.of_comp_iff' (bijective_cohomology_sum_constantSheaf u' cov' M n) _).1 this

theorem IsBC.acyc_of_cst {X' S' : SmallScheme₂} {p : X ⟶ S} {p' : X' ⟶ S'} {g' : X' ⟶ X} {g : S' ⟶ S}
    {K' : D Λ X'} {L' : D Λ S'} (M : ModuleCat.{0} Λ) {φ' : DerivedArrowOver p' 0 K' L'} {ψ : DerivedArrowOver g' 0 K' (cK X M)}
    {χ : DerivedArrowOver g 0 L' (cK S M)} (h : IsBC φ' (DerivedArrowOver.cst p M) ψ χ) (hc : (DerivedArrowOver.cst p' M).Acyc) : φ'.Acyc := by
  obtain ⟨ιK, hK⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cst_isCartesianOfDegree (f := g') M) (𝟙 X') g' (by simp) 0 0 (by simp) K').2 ψ
  obtain ⟨ιL, hL⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cst_isCartesianOfDegree (f := g) M) (𝟙 S') g (by simp) 0 0 (by simp) L').2 χ
  simp only at hK hL
  have cK' : ιK.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hK.symm ▸ h.c₁) (DerivedArrowOver.cst_isCartesianOfDegree M)
  have cL' : ιL.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hL.symm ▸ h.c₂) (DerivedArrowOver.cst_isCartesianOfDegree M)
  have key : φ'.comp ιL p' 0 = ιK.comp (DerivedArrowOver.cst p' M) p' 0 := by
    apply (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cst_isCartesianOfDegree (f := g) M) p' (g' ≫ p) h.sq.w.symm 0 0 (by simp) K').1
    simp only
    rw [DerivedArrowOver.comp_assoc φ' ιL _ (Category.comp_id p') (Category.id_comp g) h.sq.w.symm (add_zero 0) (add_zero 0)
        (add_zero 0), hL, h.w,
      show ψ.comp (DerivedArrowOver.cst p M) (g' ≫ p) 0 = (ιK.comp (DerivedArrowOver.cst g' M) g' 0).comp (DerivedArrowOver.cst p M) (g' ≫ p) 0 by rw [hK],
      DerivedArrowOver.comp_assoc ιK _ _ (Category.id_comp g') rfl rfl (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.comp_assoc ιK _ _ (Category.id_comp p') h.sq.w.symm h.sq.w.symm (add_zero 0) (add_zero 0) (add_zero 0),
      DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  have h1 : (φ'.comp ιL p' 0).Acyc := key ▸ DerivedArrowOver.Acyc.comp cK'.acyc_iso hc _ _
  exact DerivedArrowOver.Acyc.of_comp_right _ _ h1 cL'.acyc_iso

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace AffineLineCharts
variable {Λ : Type} [CommRing Λ] {W X Y Z S : SmallScheme₂}

theorem hp_zero (u : W ⟶ X) (M : ModuleCat.{0} Λ) (n : ℤ)
    (hs : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ W).obj ((cst Λ W).obj M)) n))
    (c : PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj ((cst Λ X).obj M)) u n) : c = 0 :=
  (cpt_bij u M n).1 (Subsingleton.elim ((cpt u M).act c n) ((cpt u M).act 0 n))

theorem mv_vanish (Y₀ : SmallScheme₂) (U V : Y₀.Opens) (hcov : ∀ x, x ∈ U ∨ x ∈ V) (M : ModuleCat.{0} Λ)
    (hU : ∀ q : ℤ, q ≠ 0 → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ U.toScheme).obj ((cst Λ _).obj M)) q))
    (hV : ∀ q : ℤ, q ≠ 0 → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ V.toScheme).obj ((cst Λ _).obj M)) q))
    (hW : ∀ q : ℤ, q ≠ 0 → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ (U ⊓ V).toScheme).obj ((cst Λ _).obj M)) q))
    (h1 : ∀ φ : LocallyConstant (U ⊓ V).toScheme M, ∃ (α : LocallyConstant U.toScheme M)
      (β : LocallyConstant V.toScheme M),
      ∀ w, φ w = α (Y₀.homOfLE inf_le_left w) - β (Y₀.homOfLE inf_le_right w)) :
    ∀ q : ℤ, q ≠ 0 → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ Y₀).obj ((cst Λ Y₀).obj M)) q) := by
  intro q hq
  have hmv : MayerVietorisSquare₂ U.ι V.ι (Y₀.homOfLE inf_le_left) (Y₀.homOfLE inf_le_right) :=
    ⟨inferInstance, inferInstance, isPullback_opens_inf U V, fun x => by
      simpa [Scheme.Opens.range_ι] using hcov x⟩
  obtain ⟨δ, e1, e2, -⟩ := mayerVietoris hmv ((singleTerm₂ Λ Y₀).obj ((cst Λ Y₀).obj M)) (bounded_single₂ _) (𝟙 Y₀)
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by ring⟩
  suffices H : ∀ c : PullbackHypercohomologyAlong ((singleTerm₂ Λ Y₀).obj ((cst Λ Y₀).obj M)) (𝟙 Y₀) (n + 1), c = 0 by
    refine ⟨fun c d => ?_⟩
    obtain ⟨c', rfl⟩ := (cpt_bij (𝟙 Y₀) M (n + 1)).2 c
    obtain ⟨d', rfl⟩ := (cpt_bij (𝟙 Y₀) M (n + 1)).2 d
    simp only [H c', H d']
  intro c
  obtain ⟨w, rfl⟩ := (e1 n c).1 ⟨hp_zero _ M _ (hU _ hq) _, hp_zero _ M _ (hV _ hq) _⟩
  by_cases hn : n = 0
  · subst hn
    rw [e2]
    obtain ⟨α, β, hαβ⟩ := h1 (lcEquiv _ M ((cpt _ M).act w 0))
    obtain ⟨x, hx⟩ := (cpt_bij (U.ι ≫ 𝟙 Y₀) M 0).2 ((lcEquiv _ M).symm α)
    obtain ⟨y, hy⟩ := (cpt_bij (V.ι ≫ 𝟙 Y₀) M 0).2 ((lcEquiv _ M).symm β)
    refine ⟨x, y, ?_⟩
    apply (cpt_bij _ M 0).1
    apply (lcEquiv _ M).injective
    ext w'
    dsimp only
    rw [act_sub, map_sub, cpt_res', cpt_res', LocallyConstant.sub_apply, lcEquiv_act, lcEquiv_act]
    dsimp only at hx hy
    rw [hx, hy, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hαβ w'
  · rw [hp_zero _ M _ (hW _ hn) w, map_zero]

end AffineLineCharts
end EtaleCohomologyTheory
end
end
