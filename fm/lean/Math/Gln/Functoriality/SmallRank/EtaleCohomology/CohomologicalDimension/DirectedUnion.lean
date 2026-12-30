import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.ProetaleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.AffineSpace
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section dir1
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {I : Type} [Preorder I] (S : I → Subalgebra A B) (hS : Monotone S)

def dir_G : I ⥤ CommRingCat.{0} where
  obj i := CommRingCat.of (S i)
  map {i j} a := CommRingCat.ofHom (Subalgebra.inclusion (hS (leOfHom a))).toRingHom
  map_id i := by ext x; rfl
  map_comp a b := by ext x; rfl

def dir_cc : Cocone (dir_G S hS) where
  pt := CommRingCat.of B
  ι :=
    { app := fun i => CommRingCat.ofHom (S i).val.toRingHom
      naturality := fun i j a => by ext x; rfl }

variable {S hS}

theorem cocone_app_eq_of_directed_subalgebra [IsDirected I (· ≤ ·)] (s : Cocone (dir_G S hS)) {b : B} {i j : I} (hi : b ∈ S i) (hj : b ∈ S j) :
    s.ι.app i ⟨b, hi⟩ = s.ι.app j ⟨b, hj⟩ := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have h1 := congrArg (fun f => f.hom (⟨b, hi⟩ : S i)) (s.w (homOfLE hik))
  have h2 := congrArg (fun f => f.hom (⟨b, hj⟩ : S j)) (s.w (homOfLE hjk))
  exact h1.symm.trans h2

variable (htop : ∀ b : B, ∃ i, b ∈ S i)

def dir_f (s : Cocone (dir_G S hS)) (b : B) : s.pt := s.ι.app (htop b).choose ⟨b, (htop b).choose_spec⟩

theorem dir_f_eq [IsDirected I (· ≤ ·)] (s : Cocone (dir_G S hS)) {b : B} {i : I} (hi : b ∈ S i) :
    dir_f htop s b = s.ι.app i ⟨b, hi⟩ := cocone_app_eq_of_directed_subalgebra s _ _

def dir_desc [IsDirected I (· ≤ ·)] [Nonempty I] (s : Cocone (dir_G S hS)) : B →+* s.pt where
  toFun := dir_f htop s
  map_one' := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [dir_f_eq htop s (one_mem (S i))]
    exact map_one (s.ι.app i).hom
  map_zero' := by
    obtain ⟨i⟩ := ‹Nonempty I›
    rw [dir_f_eq htop s (zero_mem (S i))]
    exact map_zero (s.ι.app i).hom
  map_mul' x y := by
    obtain ⟨i, hi⟩ := htop x
    obtain ⟨j, hj⟩ := htop y
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hx := hS hik hi
    have hy := hS hjk hj
    rw [dir_f_eq htop s hx, dir_f_eq htop s hy, dir_f_eq htop s (mul_mem hx hy)]
    exact map_mul (s.ι.app k).hom (⟨x, hx⟩ : S k) ⟨y, hy⟩
  map_add' x y := by
    obtain ⟨i, hi⟩ := htop x
    obtain ⟨j, hj⟩ := htop y
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have hx := hS hik hi
    have hy := hS hjk hj
    rw [dir_f_eq htop s hx, dir_f_eq htop s hy, dir_f_eq htop s (add_mem hx hy)]
    exact map_add (s.ι.app k).hom (⟨x, hx⟩ : S k) ⟨y, hy⟩

def dir_isColimit [IsDirected I (· ≤ ·)] [Nonempty I] : IsColimit (dir_cc S hS) where
  desc s := CommRingCat.ofHom (dir_desc htop s)
  fac s i := by
    ext x
    exact dir_f_eq htop s x.2
  uniq s m hm := by
    ext b
    obtain ⟨i, hi⟩ := htop b
    have h := congrArg (fun f => f.hom (⟨b, hi⟩ : S i)) (hm i)
    exact h.trans (dir_f_eq htop s hi).symm

end dir1
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
section dir2
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
variable {I : Type} [Preorder I] (S : I → Subalgebra A B) (hS : Monotone S)

theorem dir_w1 (T : Subalgebra A B) :
    specMapOfRingHom₂ T.val.toRingHom ≫ specMapOfRingHom₂ (algebraMap A T) = specMapOfRingHom₂ (algebraMap A B) := by
  rw [← Spec.map_comp]; rfl

theorem dir_w2 {T U : Subalgebra A B} (h : T ≤ U) :
    specMapOfRingHom₂ (Subalgebra.inclusion h).toRingHom ≫ specMapOfRingHom₂ (algebraMap A T) = specMapOfRingHom₂ (algebraMap A U) := by
  rw [← Spec.map_comp]; rfl

theorem dir_w3 {T U : Subalgebra A B} (h : T ≤ U) :
    specMapOfRingHom₂ U.val.toRingHom ≫ specMapOfRingHom₂ (Subalgebra.inclusion h).toRingHom = specMapOfRingHom₂ T.val.toRingHom := by
  rw [← Spec.map_comp]; rfl

def dir_F : Iᵒᵖ ⥤ Over (Sp A) where
  obj i := Over.mk (specMapOfRingHom₂ (algebraMap A (S i.unop)))
  map {i j} a := Over.homMk (specMapOfRingHom₂ (Subalgebra.inclusion (hS (leOfHom a.unop))).toRingHom) (dir_w2 _)
  map_id i := by
    apply Over.OverMorphism.ext
    exact (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_id _)
  map_comp a b := by
    apply Over.OverMorphism.ext
    exact (congrArg Spec.map (by ext x; rfl)).trans (Spec.map_comp _ _)

def dir_c : Cone (dir_F S hS) where
  pt := Over.mk (specMapOfRingHom₂ (algebraMap A B))
  π :=
    { app := fun i => Over.homMk (specMapOfRingHom₂ (S i.unop).val.toRingHom) (dir_w1 _)
      naturality := fun i j a => by
        apply Over.OverMorphism.ext
        exact (Category.id_comp _).trans (dir_w3 (hS (leOfHom a.unop))).symm }

variable {S hS}
variable (htop : ∀ b : B, ∃ i, b ∈ S i)

def dir_sc (s : Cone (dir_F S hS)) : Cone ((dir_G S hS).op ⋙ Scheme.Spec) where
  pt := s.pt.left
  π :=
    { app := fun i => (s.π.app i).left
      naturality := fun i j a => by
        exact (Category.id_comp _).trans (congrArg (fun m => m.left) (s.w a)).symm }

include htop in
theorem dir_limit_spec [IsDirected I (· ≤ ·)] [Nonempty I] :
    Nonempty (IsLimit (Scheme.Spec.mapCone (dir_cc S hS).op)) := by
  have := ΓSpec.adjunction.{0}.rightAdjoint_preservesLimits.{0, 0}
  exact ⟨isLimitOfPreserves Scheme.Spec (dir_isColimit htop).op⟩

include htop in
theorem dir_isLimit [IsDirected I (· ≤ ·)] [Nonempty I] : Nonempty (IsLimit (dir_c S hS)) := by
  obtain ⟨hL⟩ := dir_limit_spec (S := S) (hS := hS) htop
  have hfac : ∀ (s : Cone (dir_F S hS)) (i : Iᵒᵖ),
      (hL.lift (dir_sc s) : s.pt.left ⟶ Sp B) ≫ specMapOfRingHom₂ (S i.unop).val.toRingHom = (s.π.app i).left :=
    fun s i => hL.fac (dir_sc s) i
  have hw : ∀ s : Cone (dir_F S hS), (hL.lift (dir_sc s) : s.pt.left ⟶ Sp B) ≫ specMapOfRingHom₂ (algebraMap A B) = s.pt.hom := by
    intro s
    obtain ⟨i⟩ := ‹Nonempty I›
    have key : ∀ {T : SmallScheme₂} (L : T ⟶ Sp B) (m : T ⟶ Sp (S i)), L ≫ specMapOfRingHom₂ (S i).val.toRingHom = m →
        L ≫ specMapOfRingHom₂ (algebraMap A B) = m ≫ specMapOfRingHom₂ (algebraMap A (S i)) := by
      intro _ L m h
      rw [← h, ← dir_w1 (S i), Category.assoc]
    exact (key _ _ (hfac s (op i))).trans (Over.w (s.π.app (op i)))
  refine ⟨{ lift := fun s => Over.homMk (hL.lift (dir_sc s)) (hw s), fac := ?_, uniq := ?_ }⟩
  · intro s i
    apply Over.OverMorphism.ext
    exact hfac s i
  · intro s m hm
    apply Over.OverMorphism.ext
    refine hL.uniq (dir_sc s) m.left fun i => ?_
    exact congrArg (fun u => u.left) (hm i)

end dir2
end EtaleCohomologyTheory
end
end
section
open IntermediateField Module
noncomputable section
namespace EtaleCohomologyTheory
section cdR2
variable (K : Type) [Field K] (l : ℕ) [Fact l.Prime]
  (P : ∀ (E L : Type) [Field E] [Field L], (E →+* L) → Prop)

theorem induction_of_finrank_eq_prime_pow
    (comp : ∀ (E F L : Type) [Field E] [Field F] [Field L] (f : E →+* F) (g : F →+* L),
      P E F f → P F L g → P E L (g.comp f))
    (triv : ∀ (E L : Type) [Field E] [Field L] [Algebra E L], finrank E L = 1 → P E L (algebraMap E L))
    (step : ∀ (E L : Type) [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra.IsAlgebraic K E]
      [IsGalois E L], finrank E L = l → P E L (algebraMap E L)) (n : ℕ) :
    ∀ (E L : Type) [Field E] [Field L] [Algebra K E] [Algebra E L] [Algebra.IsAlgebraic K E]
      [FiniteDimensional E L] [IsGalois E L], finrank E L = l ^ n → P E L (algebraMap E L) := by
  induction n with
  | zero => intro E L _ _ _ _ _ _ _ h; exact triv E L (by simpa using h)
  | succ n ih =>
    intro E L _ _ _ _ _ _ _ h
    have hl : l.Prime := Fact.out
    have hG : Nat.card Gal(L/E) = l ^ (n + 1) := by rw [IsGalois.card_aut_eq_finrank, h]
    have hp : IsPGroup l Gal(L/E) := IsPGroup.of_card hG
    haveI : Nontrivial Gal(L/E) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hG]; exact Nat.one_lt_pow (Nat.succ_ne_zero n) hl.one_lt
    haveI := hp.center_nontrivial
    obtain ⟨k, hk, hkc⟩ := ((hp.to_subgroup (Subgroup.center _)).nontrivial_iff_card).1 inferInstance
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center Gal(L/E)) l
      (by rw [hkc]; exact dvd_pow_self l hk.ne')
    set C := Subgroup.zpowers (w : Gal(L/E))
    haveI hCn : C.Normal := ⟨fun c hc g => by
      have hc' : c ∈ Subgroup.center _ := (Subgroup.zpowers_le.2 w.2) hc
      rw [Subgroup.mem_center_iff.1 hc' g, mul_inv_cancel_right]; exact hc⟩
    have hC : Nat.card C = l := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hw]
    set F := fixedField C
    have hFL : finrank F L = l := by rw [finrank_fixedField_eq_card, hC]
    have hEF : finrank E F = l ^ n := by
      have h2 := Module.finrank_mul_finrank E F L
      rw [hFL, h, pow_succ] at h2
      exact Nat.eq_of_mul_eq_mul_right hl.pos h2
    letI : Algebra K L := ((algebraMap E L).comp (algebraMap K E)).toAlgebra
    haveI : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : Algebra.IsAlgebraic K F := Algebra.IsAlgebraic.trans K E F
    have h1 := ih E F hEF
    have h2 := step F L hFL
    rw [IsScalarTower.algebraMap_eq E F L]
    exact comp E F L _ _ h1 h2

end cdR2
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]
section dir
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
theorem dir_w (S : Subalgebra A B) :
    specMapOfRingHom₂ S.val.toRingHom ≫ specMapOfRingHom₂ (algebraMap A S) = specMapOfRingHom₂ (algebraMap A B) := by
  rw [← Spec.map_comp]; rfl
theorem dir_w' {S T : Subalgebra A B} (h : S ≤ T) :
    specMapOfRingHom₂ (Subalgebra.inclusion h).toRingHom ≫ specMapOfRingHom₂ (algebraMap A S) = specMapOfRingHom₂ (algebraMap A T) := by
  rw [← Spec.map_comp]; rfl
variable {I : Type} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I] (S : I → Subalgebra A B) (hS : Monotone S)
  (htop : ∀ b : B, ∃ i, b ∈ S i) (K : D Λ (Sp A)) (hK : Bdd K) (n : ℤ)
include hS htop hK
theorem dir_surj (x : PullbackHypercohomologyAlong K (specMapOfRingHom₂ (algebraMap A B)) n) : ∃ (i : I) (y : PullbackHypercohomologyAlong K (specMapOfRingHom₂ (algebraMap A (S i))) n),
    y.res (specMapOfRingHom₂ (S i).val.toRingHom) (specMapOfRingHom₂ (algebraMap A B)) (dir_w (S i)) = x := by
  obtain ⟨hc⟩ := dir_isLimit (S := S) (hS := hS) htop
  have : ∀ i, IsQuasiCompactSeparated ((dir_F S hS).obj i).left := fun i => inferInstanceAs (IsQuasiCompactSeparated (Spec _))
  have : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom ((dir_F S hS).map a).left := fun a =>
    inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨i, y, hy⟩ := lim_surj (dir_F S hS) (dir_c S hS) hc K hK n x
  exact ⟨i.unop, y, hy⟩
theorem dir_inj (i : I) (y : PullbackHypercohomologyAlong K (specMapOfRingHom₂ (algebraMap A (S i))) n)
    (h : y.res (specMapOfRingHom₂ (S i).val.toRingHom) (specMapOfRingHom₂ (algebraMap A B)) (dir_w (S i)) = 0) :
    ∃ (j : I) (hij : i ≤ j), y.res (specMapOfRingHom₂ (Subalgebra.inclusion (hS hij)).toRingHom) (specMapOfRingHom₂ (algebraMap A (S j)))
      (dir_w' (hS hij)) = 0 := by
  obtain ⟨hc⟩ := dir_isLimit (S := S) (hS := hS) htop
  have : ∀ i, IsQuasiCompactSeparated ((dir_F S hS).obj i).left := fun i => inferInstanceAs (IsQuasiCompactSeparated (Spec _))
  have : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom ((dir_F S hS).map a).left := fun a =>
    inferInstanceAs (IsAffineHom (Spec.map _))
  obtain ⟨j, a, hy⟩ := lim_inj (dir_F S hS) (dir_c S hS) hc K hK n (op i) y h
  exact ⟨j.unop, leOfHom a.unop, hy⟩
end dir
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y : SmallScheme₂}

theorem act_zero_HH {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (φ : DerivedArrowOver f m K L) (h : m + n = k) :
    φ.act (0 : EtaleHypercohomology L n) k h = 0 := (φ.actLinearMap n k h).map_zero

theorem cdR_factor {f : X ⟶ Y} {L : D Λ Y} (g : W ⟶ X) (gf : W ⟶ Y) (h : g ≫ f = gf) {m : ℤ} {J : D Λ W}
    (φ : DerivedArrowOver gf m J L) : ∃ α : DerivedArrowOver g m J ((derivedEtalePullback Λ f).obj L), α.comp (DerivedArrowOver.cartesianArrow f L) gf m h = φ :=
  (DerivedArrowOver.IsCartesianOfDegree.bij (DerivedArrowOver.cart_isCartesianOfDegree f L) g gf h m m (add_zero m) J).2 φ

theorem act_eq_zero_of_cart_act_eq_zero {f : X ⟶ Y} {L : D Λ Y} {n : ℤ} {c : EtaleHypercohomology L n} (hc : (DerivedArrowOver.cartesianArrow f L).act c n = 0)
    (g : W ⟶ X) (gf : W ⟶ Y) (h : g ≫ f = gf) {J : D Λ W} (φ : DerivedArrowOver gf 0 J L) : φ.act c n = 0 := by
  obtain ⟨α, rfl⟩ := cdR_factor g gf h φ
  have e := DerivedArrowOver.act_act α (DerivedArrowOver.cartesianArrow f L) c (a := n) (b := n) (d := 0) h (by omega) (by omega) (by omega)
  rw [← e, hc, act_zero_HH]

theorem res_cart_act_eq_cart_act {K : D Λ X} {T T' : SmallScheme₂} (a : T ⟶ X) (b : T' ⟶ T) (a' : T' ⟶ X) (h : b ≫ a = a') {n : ℤ}
    (c : EtaleHypercohomology K n) : PullbackHypercohomologyAlong.res ((DerivedArrowOver.cartesianArrow a K).act c n) b a' h = (DerivedArrowOver.cartesianArrow a' K).act c n := by
  unfold PullbackHypercohomologyAlong.res
  rw [DerivedArrowOver.act_act _ _ _ (a := n) (b := n) (d := 0) h (by omega) (by omega) (by omega), DerivedArrowOver.tr_comp_cart_eq_cart]

theorem bijective_act_of_isCartesianOfDegree {K K' : D Λ X} {α : DerivedArrowOver (𝟙 X) 0 K' K} (hα : α.IsCartesianOfDegree) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology K n => α.act c n :=
  ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hα).acyc n n (by omega)

theorem exists_isCartesianOfDegree_comp_eq {f : X ⟶ Y} {K₁ K₂ : D Λ X} {L : D Λ Y} {φ₁ : DerivedArrowOver f 0 K₁ L} (h₁ : φ₁.IsCartesianOfDegree)
    (φ₂ : DerivedArrowOver f 0 K₂ L) (h₂ : φ₂.IsCartesianOfDegree) : ∃ α : DerivedArrowOver (𝟙 X) 0 K₂ K₁, α.IsCartesianOfDegree ∧ α.comp φ₁ f 0 = φ₂ := by
  obtain ⟨α, hα⟩ := (DerivedArrowOver.IsCartesianOfDegree.bij h₁ (𝟙 X) f (Category.id_comp f) 0 0 (add_zero 0) K₂).2 φ₂
  have hα : α.comp φ₁ f 0 = φ₂ := hα
  refine ⟨α, DerivedArrowOver.IsCartesianOfDegree.of_comp (Category.id_comp f) (add_zero 0) ?_ h₁, hα⟩
  rw [hα]; exact h₂

theorem subsingleton_HP_of_subsingleton_HH_pb (f : X ⟶ Y) (F : Sh Λ Y) (n : ℤ)
    (h : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj ((pb Λ f).obj F)) n)) : Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ Y).obj F) f n) := by
  obtain ⟨α, hα, -⟩ := exists_isCartesianOfDegree_comp_eq (DerivedArrowOver.cart_isCartesianOfDegree f ((singleTerm₂ Λ Y).obj F)) (DerivedArrowOver.ofSh (𝟙 ((pb Λ f).obj F)))
    ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance)
  exact (bijective_act_of_isCartesianOfDegree hα n).1.subsingleton

theorem subsingleton_HH_of_isZero {K : D Λ X} (h : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) := by
  have h' : IsZero ((shiftFunctor (D Λ X) n).obj K) := (shiftFunctor (D Λ X) n).map_isZero h
  exact ⟨fun a b => h'.eq_of_tgt (f := (a : ShiftedHom _ _ _)) (g := b)⟩

theorem subsingleton_HP_of_isSepClosed {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Sp Ω ⟶ X) (F : Sh Λ X) (n : ℤ) (hn : 0 < n) :
    Subsingleton (PullbackHypercohomologyAlong ((singleTerm₂ Λ X).obj F) a n) := by
  haveI : ((derivedEtalePullback Λ a).obj ((singleTerm₂ Λ X).obj F)).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree a _) 0 0 (by simp)
  exact (isLE_iff_hypercohomology _ 0).1 inferInstance n hn

theorem subsingleton_HH_of_tri {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) (n : ℤ) (h₁ : Subsingleton (EtaleHypercohomology K₁ n))
    (h₃ : Subsingleton (EtaleHypercohomology K₃ n)) : Subsingleton (EtaleHypercohomology K₂ n) := by
  suffices ∀ x : EtaleHypercohomology K₂ n, x = 0 from ⟨fun a b => by rw [this a, this b]⟩
  intro x
  obtain ⟨y, rfl⟩ := T.ex₂ n (done Λ X) x (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, DerivedArrowOver.comp_zero]

theorem exists_cart_act_eq_zero_of_directed {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {I : Type} [Preorder I]
    [IsDirected I (· ≤ ·)] [Nonempty I] (S : I → Subalgebra A B) (hS : Monotone S) (htop : ∀ b : B, ∃ i, b ∈ S i)
    (K : D Λ (Sp A)) (hK : Bdd K) (n : ℤ) (c : EtaleHypercohomology K n) (hB : Subsingleton (PullbackHypercohomologyAlong K (specMapOfRingHom₂ (algebraMap A B)) n)) :
    ∃ j, (DerivedArrowOver.cartesianArrow (specMapOfRingHom₂ (algebraMap A (S j))) K).act c n = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨j, hij, hj⟩ := dir_inj S hS htop K hK n i ((DerivedArrowOver.cartesianArrow _ K).act c n) (Subsingleton.elim _ _)
  exact ⟨j, by rwa [res_cart_act_eq_cart_act] at hj⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite IntermediateField Module
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]

theorem spm_ringHom_comp₂ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    specMapOfRingHom₂ (g.comp f) = specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem cst_spm_comp_act {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C)
    (N : ModuleCat.{0} Λ) (n : ℤ) (c : EtaleHypercohomology ((singleTerm₂ Λ (Sp A)).obj ((cst Λ (Sp A)).obj N)) n) :
    (DerivedArrowOver.cst (specMapOfRingHom₂ (g.comp f)) N).act c n = (DerivedArrowOver.cst (specMapOfRingHom₂ g) N).act ((DerivedArrowOver.cst (specMapOfRingHom₂ f) N).act c n) n := by
  rw [DerivedArrowOver.act_act (a := n) (b := n) (d := 0) _ _ _ (spm_ringHom_comp₂ f g).symm (by omega) (by omega) (by omega),
    DerivedArrowOver.cst_comp]

theorem bijective_cst_act_of_iso {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Bijective f)
    (N : ModuleCat.{0} Λ) (n : ℤ) :
    Function.Bijective fun c : EtaleHypercohomology ((singleTerm₂ Λ (Sp A)).obj ((cst Λ (Sp A)).obj N)) n => (DerivedArrowOver.cst (specMapOfRingHom₂ f) N).act c n := by
  haveI : IsIso (CommRingCat.ofHom f) := by
    rw [show CommRingCat.ofHom f = (RingEquiv.ofBijective f hf).toCommRingCatIso.hom from rfl]; infer_instance
  haveI : IsIso (specMapOfRingHom₂ f) := by unfold specMapOfRingHom₂; infer_instance
  exact ((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 (DerivedArrowOver.cst_isCartesianOfDegree N)).acyc n n (by omega)

variable (l : ℕ) [Fact l.Prime]

theorem subsingleton_HH_two_cst_zmod (K : Type) [Field K]
    (H : ∀ (K' L : Type) [Field K'] [Field L] [Algebra K K'] [Algebra K' L] [Algebra.IsAlgebraic K K']
      [IsGalois K' L], Module.finrank K' L = l → Function.Injective fun c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp K')).obj
        ((cst ℤ (Sp K')).obj (ModuleCat.of ℤ (ZMod l)))) 2 =>
        (DerivedArrowOver.cst (specMapOfRingHom₂ (algebraMap K' L)) (ModuleCat.of ℤ (ZMod l))).act c 2)
    {Ω : Type} [Field Ω] [Algebra K Ω] [IsSepClosed Ω] [IsGalois K Ω] (K₁ : IntermediateField K Ω)
    (hpow : ∀ (M : IntermediateField K₁ Ω) [FiniteDimensional K₁ M] [IsGalois K₁ M], ∃ n, finrank K₁ M = l ^ n) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ ℤ (Sp K₁)).obj ((cst ℤ (Sp K₁)).obj (ModuleCat.of ℤ (ZMod l)))) 2) := by
  set N := ModuleCat.of ℤ (ZMod l)
  let P : ∀ (E L : Type) [Field E] [Field L], (E →+* L) → Prop := fun E L _ _ f =>
    Function.Injective fun c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp E)).obj ((cst ℤ (Sp E)).obj N)) 2 => (DerivedArrowOver.cst (specMapOfRingHom₂ f) N).act c 2
  have hchain := induction_of_finrank_eq_prime_pow K l P
    (fun E F L _ _ _ f g hf hg => by
      show Function.Injective _
      have : (fun c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp E)).obj ((cst ℤ (Sp E)).obj N)) 2 => (DerivedArrowOver.cst (specMapOfRingHom₂ (g.comp f)) N).act c 2) =
          (fun c => (DerivedArrowOver.cst (specMapOfRingHom₂ g) N).act c 2) ∘ (fun c => (DerivedArrowOver.cst (specMapOfRingHom₂ f) N).act c 2) :=
        funext fun c => cst_spm_comp_act f g N 2 c
      rw [this]; exact hg.comp hf)
    (fun E L _ _ _ h => (bijective_cst_act_of_iso _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h) N 2).1)
    (fun E L _ _ _ _ _ _ h => H E L h)
  haveI : Algebra.IsAlgebraic K K₁ := inferInstance
  suffices ∀ c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp K₁)).obj ((cst ℤ (Sp K₁)).obj N)) 2, c = 0 from
    ⟨fun a b => by rw [this a, this b]⟩
  intro c
  obtain ⟨j, hj⟩ := exists_cart_act_eq_zero_of_directed (A := K₁) (B := Ω) (I := FiniteGaloisIntermediateField K₁ Ω)
    (fun L => L.toIntermediateField.toSubalgebra) (fun L₁ L₂ h => h)
    (fun b => ⟨FiniteGaloisIntermediateField.adjoin K₁ {b},
      FiniteGaloisIntermediateField.subset_adjoin K₁ {b} rfl⟩) _ (bounded_single₂ _) 2 c
    (subsingleton_HP_of_isSepClosed _ _ 2 (by norm_num))
  set L := j.toIntermediateField
  let e : L →+* L.toSubalgebra :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have he : specMapOfRingHom₂ e ≫ specMapOfRingHom₂ (algebraMap K₁ L.toSubalgebra) = specMapOfRingHom₂ (algebraMap K₁ L) := by
    rw [← spm_ringHom_comp₂]
  have h0 := act_eq_zero_of_cart_act_eq_zero hj (specMapOfRingHom₂ e) _ he (DerivedArrowOver.cst (specMapOfRingHom₂ (algebraMap K₁ L)) N)
  obtain ⟨n, hn⟩ := hpow L
  have hinj : Function.Injective fun c : EtaleHypercohomology ((singleTerm₂ ℤ (Sp K₁)).obj ((cst ℤ (Sp K₁)).obj N)) 2 =>
      (DerivedArrowOver.cst (specMapOfRingHom₂ (algebraMap K₁ L)) N).act c 2 := hchain n K₁ L hn
  exact hinj (show (DerivedArrowOver.cst _ N).act c 2 = (DerivedArrowOver.cst _ N).act 0 2 by rw [h0, act_zero_HH])

end EtaleCohomologyTheory
end
end
