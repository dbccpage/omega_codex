import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.TotalComplex
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.LocalOperator
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.Core
open CategoryTheory MonoidalCategory Sh Ch _root_.ArtinAllFields.Cx Function HomologicalComplex
open _root_.ArtinAllFields.EF.Op.TestVectors₂ (At IndOp)
open _root_.ArtinAllFields.EF.Op.BoundedChains (Bdd)
variable {p N : ℕ} [Fact p.Prime] {K G : Type} [Field K] [NumberField K] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X : Side p K) {𝔲 : Set (Pl K)}
  {L : At N G 𝔲} {J : Subgroup G} {M : ℕ}

section
variable {R B : Type} [CommRing R] [Ring B] [Algebra R B] {σ H : G → B} (I : EF.Op.TestVectors₂.Ind R L J σ) {W : Rep.{0} R (GA K N)} {T : I.V ⟶ I.V}

theorem tsum_eq {ι V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (F : ι → Module.End R (V ⊗[R] W)) (T : Module.End R (V ⊗[R] W))
    (f : V → ι → V) (fin : ∀ v, (support (f v)).Finite) (hF : ∀ q v w, F q (v ⊗ₜ w) = f v q ⊗ₜ w) (hT : ∀ v w, T (v ⊗ₜ w) = finsum (f v) ⊗ₜ w) (z) : ∑ᶠ q, F q z = T z := by
  suffices (support (F · z)).Finite ∧ ∑ᶠ q, F q z = T z from this.2
  induction z with
  | zero => simp
  | add x y a b => simp only [map_add]; exact ⟨(a.1.union b.1).subset (support_add _ _), by rw [finsum_add_distrib a.1 b.1, a.2, b.2]⟩
  | tmul v w =>
    simp only [hF, hT]
    exact ⟨(fin v).subset fun q => mt fun e => by simp [e], (map_finsum ((TensorProduct.mk R V W).flip w) (fin v)).symm⟩

theorem rho_tmul (tr : ∀ g, W.ρ (L.inc g) = 1) (V : Rep.{0} R (GA K N)) (g) (v : V) (w : W) : (V ⊗ W).ρ (L.inc g) (v ⊗ₜ w) = V.ρ (L.inc g) v ⊗ₜ[R] w :=
  congrArg (fun f : Module.End R W => V.ρ (L.inc g) v ⊗ₜ[R] f w) (tr g)

theorem isSmooth_tensor {V : Rep.{0} R (GA K N)} (h : IsSmoothRep V) (k : IsSmoothRep W) : IsSmoothRep (V ⊗ W) := fun z => by
  induction z using TensorProduct.induction_on with
  | zero => exact .of_forall fun _ => map_zero _
  | add x y a b => exact (a.and b).mono fun _ h => (map_add _ _ _).trans (congrArg₂ _ h.1 h.2)
  | tmul v w => exact ((h v).and (k w)).mono fun _ h => congrArg₂ (· ⊗ₜ[R] ·) h.1 h.2

theorem triv {Q : Set (Pl K)} (m : IsMod Q W) (dj : Disjoint Q 𝔲) (g) : W.ρ (L.inc g) = 1 := by
  rw [← m.at_, ← L.part_inc, part_part, dj.inter_eq, show part (∅ : Set (Pl K)) (L.inc g) = 1 from Lc.ga_ext (by simp), map_one]

def tensor (sm : IsSmoothRep W) (tr : ∀ g, W.ρ (L.inc g) = 1) : EF.Op.TestVectors₂.Ind R L J σ :=
  have ex (f g : Module.End R (I.V ⊗[R] W)) (h : ∀ v w, f (v ⊗ₜ w) = g (v ⊗ₜ w)) := LinearMap.congr_fun (TensorProduct.ext' h)
  let β := LinearMap.rTensorHom W ∘ₗ I.β
  let ρ (g) : Module.End R (I.V ⊗[R] W) := (I.V ⊗ W).ρ g
  have e (g v w) : ρ (L.inc g) (v ⊗ₜ w) = _ := rho_tmul tr I.V g v w
  { V := I.V ⊗ W
    smooth := isSmooth_tensor I.smooth sm
    β := β
    mul b b' := ex (β _) (β b * β b') fun v w => congrArg (· ⊗ₜ[R] w) (I.mul b b' v)
    left j m := ex (β _) (ρ _ * β 1) fun v w => (congrArg (· ⊗ₜ[R] w) (I.left j m v)).trans (e _ _ _).symm
    right j m := ex (β _) (β 1 * ρ _) fun v w => (congrArg (· ⊗ₜ[R] w) (I.right j m v)).trans (congrArg (β 1) (e j⁻¹ v w).symm)
    away g b := ex (β b * ρ _) (ρ _ * β b) fun v w => congrArg (· ⊗ₜ[R] W.ρ _ w) (I.away g b v)
    sum := tsum_eq (fun q : G ⧸ J => ρ (L.inc q.out) * β 1 * ρ (L.inc q.out⁻¹)) 1 (fun v q => I.act q.out (I.β 1 (I.act q.out⁻¹ v)))
      (fun v => (I.fin' (fun _ => 1) v).subset fun q => mt fun e => (congrArg _ e).trans (map_zero _))
      (fun q v w => by rw [Module.End.mul_apply, e]; exact e _ _ _) fun v w => congrArg (· ⊗ₜ[R] w) (I.sum v).symm }

theorem IsHeckeEndomorphism.tensor (h : IsHeckeEndomorphism H I T) (fin : (support fun q : G ⧸ J => H q.out).Finite) (sm : IsSmoothRep W) (tr) : IsHeckeEndomorphism H (tensor I sm tr) (T ▷ W) := fun z =>
  (tsum_eq (fun q : G ⧸ J => (I.V ⊗ W).ρ (L.inc q.out) ∘ₗ (I.β (H q.out)).rTensor W) (T.hom.toLinearMap.rTensor W ∘ₗ (I.β 1).rTensor W)
    (fun v q => I.V.ρ (L.inc q.out) (I.β (H q.out) v)) (fun v => fin.subset fun q => mt fun e : H _ = 0 => by simp [e]) (fun _ _ _ => rho_tmul tr _ _ _ _)
    (fun v w => congrArg (· ⊗ₜ[R] w) (h v)) z).symm

def ofIso (e : I.V ≅ W) : EF.Op.TestVectors₂.Ind R L J σ :=
  have a (v) : e.inv.hom (e.hom.hom v) = v := congr($(e.3).hom v)
  have b (v) : e.hom.hom (e.inv.hom v) = v := congr($(e.4).hom v)
  { V := W
    smooth v := (I.smooth (e.inv.hom v)).mono fun g h => by rw [← b v, ← Rep.hom_comm_apply, h]
    β := LinearMap.mk₂ R (fun c v => e.hom.hom (I.β c (e.inv.hom v))) (by simp) (by simp) (by simp) (by simp)
    mul _ _ _ := by simp only [LinearMap.mk₂_apply, a, I.mul]
    left j m _ := by simp only [LinearMap.mk₂_apply, I.left j m, Rep.hom_comm_apply]
    right j m _ := by simp only [LinearMap.mk₂_apply, I.right j m, Rep.hom_comm_apply]
    away _ _ _ := by simp only [LinearMap.mk₂_apply, I.away, Rep.hom_comm_apply]
    sum v := by
      conv_rhs => rw [← b v, ← I.sum (e.inv.hom v)]
      refine .trans (finsum_congr fun q => ?_) (e.hom.hom.toLinearMap.toAddMonoidHom.map_finsum_of_injective (LeftInverse.injective a) _).symm
      rw [LinearMap.mk₂_apply, Rep.hom_comm_apply, ← Rep.hom_comm_apply]; rfl }

theorem IsHeckeEndomorphism.ofIso (h : IsHeckeEndomorphism H I T) (e : I.V ≅ W) {T' : W ⟶ W} (c : T ≫ e.hom = e.hom ≫ T') : IsHeckeEndomorphism H (ofIso I e) T' := fun v =>
  have a (v) : e.inv.hom (e.hom.hom v) = v := congr($(e.3).hom v)
  (Eq.symm congr($(c).hom (I.β 1 (e.inv.hom v)))).trans <| (congrArg e.hom.hom (h _)).trans <|
    (e.hom.hom.toLinearMap.toAddMonoidHom.map_finsum_of_injective (LeftInverse.injective a) _).trans (finsum_congr fun _ => Rep.hom_comm_apply e.hom _ _)

theorem exists_real (le : 𝔲 ⊆ wild p K) {S} (ret : HasRet X S M I.V) {C : RepCochainComplex R (GA K N)} (mod : ∀ a, IsMod (wild p K)ᶜ (C.X a)) (n : ℤ) :
    ∃ (𝔅 : Submodule R (((tot (chains X S (idRel N R S) ∅)).obj ((onComplexes (tensorLeft I.V)).obj C)).X n)) (r : IndOp R X S L J σ ∅ →ₗ[R] Module.End R _),
      HomotopyRetractsOnto 𝔅 ∧ (∀ Z, Adm M Z → CommutesWithDifferentialOn 𝔅 (r Z)) ∧ (∀ Z, IsNullHomotopicOnBounded M Z → IsNullHomotopicOn 𝔅 (r Z)) ∧ (∀ T, r (ofOp T) = (((totMap (T.nat _ _)).app _).f n).hom) ∧
      ∀ Z Z' H T, Adm M Z → Hec M Z Z' H → IsHeckeEndomorphism H I T → (support fun q : G ⧸ J => H q.out).Finite → IsNullHomotopicOn 𝔅 ((((tot _).map (left T C)).f n).hom ∘ₗ r Z - r Z') := by
  let τ := (onComplexes (tensorLeft I.V)).obj C
  obtain ⟨ι, t, hι⟩ := exists_tot X S τ
  let I' (a) := tensor I (mod a).smooth (triv (mod a) (disjoint_compl_left.mono_right le))
  let ev (Z : IndOp R X S L J σ ∅) (a) : Module.End R (SystemChains X S (τ.X a)) := Z (I' a)
  have nat {Z : IndOp R X S L J σ ∅} (h : Z.Nat) (a x) : ev Z (a + 1) (cm X S (τ.d a _) x) = cm X S (τ.d a _) (ev Z a x) :=
    h (I' a) (I' (a + 1)) (I.V ◁ C.d a _) (fun b => LinearMap.congr_fun
      ((LinearMap.lTensor_comp_rTensor _ (I.β b) (C.d a (a + 1)).hom.toLinearMap).trans (LinearMap.rTensor_comp_lTensor _ _ _).symm)) x
  choose r e using fun Z => t.desc n n (ev Z)
  obtain ⟨ρ, hρ⟩ := ret
  refine ⟨boundedTotalSubmodule n ι fun _ => Bdd X M _, ⟨⟨r, fun Z Z' => t.ext fun a x m => ?_⟩, fun c Z => t.ext fun a x m => ?_⟩, ?_, fun Z h => ?_, fun Z ⟨h, a, b⟩ => ?_,
    fun T => t.ext fun a x m => (e _ a x m).trans ((hι a n x m).2 T).symm, fun Z Z' H T ad ⟨h, a, b⟩ k fin => ?_⟩
  · exact (e _ a x m).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (e Z a x m) (e Z' a x m)).symm)
  · exact (e _ a x m).trans ((map_smul _ _ _).trans (congrArg (c • ·) (e Z a x m)).symm)
  · exact t.ret (H := fun a => ρ (C.X a)) (fun m a => (hρ _ (mod a)).2 _ (mod _) (C.d a _) m) (fun m a => (hρ _ (mod a)).1.deg m) fun a => (hρ _ (mod a)).1.mem
  · exact t.adm (nat h.1) (fun a => (h.2 (I' a)).1) (fun a => (h.2 (I' a)).2) (e Z)
  · exact t.isNullHomotopicOn_boundedTotal (nat a) (fun a => (b (I' a)).1) fun a x m k => (e Z a x m).trans (congrArg _ ((b (I' a)).2 x k))
  refine t.isNullHomotopicOn_boundedTotal (nat a) (fun a => (b (I' a)).1) fun a x m bd => .trans ?_ (congrArg (ι a n) ((b (I' a)).2 _ (k.tensor I fin _ _) x bd))
  exact (congrArg₂ (· - ·) ((congrArg _ (e Z a x m)).trans ((hι a n _ (cast_mem ((ad.2 (I' a)).1 m))).1 (left T C))) (e Z' a x m)).trans (map_sub _ _ _).symm
end

variable {A : Type} [CommRing A] {R : ℕ → Type} [∀ j, CommRing (R j)] {B : StageIndex₂ → Type} [∀ i, Ring (B i)] [∀ i : StageIndex₂, Algebra (R i.1) (B i)] {S : ℕ → Set (Pl K)}
  {σ : ∀ i, G → B i} {x : StageRingProduct R →+* A}

local notation "𝒫" => patch (N := N) X S x (fun i => idRel N _ (S (Prod.snd i))) ⊥

theorem exists_val (ae : FactorsThroughGerm x) (le : 𝔲 ⊆ wild p K) (I : ∀ i : StageIndex₂, EF.Op.TestVectors₂.Ind (R i.1) L J (σ i)) (ret : ∀ i : StageIndex₂, HasRet X (S i.2) M (I i).V) {C τ : Tower N K R}
    (mod : ∀ᶠ i in StageUltrafilter₃, ∀ a, IsMod (wild p K)ᶜ ((C i).X a)) (e : ∀ i, (onComplexes (tensorLeft (I i).V)).obj (C i) ≅ τ i) {k} (v : ((𝒫).obj τ).homology k) (φ : _ →ₗ[A] A) :
    ∃ Val, IsVal (X := X) (S := S) (L := L) (J := J) (σ := σ) M x (fun T => φ ((homologyMap ((patchOp X S x _ _ T).app τ) k).hom v))
      (fun H n b => ∃ f : τ ⟶ τ, (∀ h, n * φ ((homologyMap ((𝒫).map f) k).hom h) = b * φ h) ∧
        ∀ i, ∃ T, IsHeckeEndomorphism (H i) (I i) T ∧ (support fun q : G ⧸ J => H i q.out).Finite ∧ left T (C i) ≫ (e i).hom = (e i).hom ≫ f i) Val := by
  obtain ⟨𝔅, h⟩ := Filter.skolem.1 (mod.mono fun i m => exists_real X (I i) le (ret i) m k)
  obtain ⟨r, h⟩ := Filter.skolem.1 h
  let τ' : Tower N K R := fun i => (onComplexes (tensorLeft (I i).V)).obj (C i)
  let Y (i : StageIndex₂) := (tot (chains X (S i.2) (idRel N (R i.1) (S i.2)) ∅)).obj (τ' i)
  let ε : τ' ≅ τ := Pi.isoMk e
  let E : ((patchingFunctor x).obj Y).homology k ≃ₗ[A] ((𝒫).obj τ).homology k := ((homologyFunctor _ _ k).mapIso ((𝒫).mapIso ε)).toLinearEquiv
  have sq (a : (patchingFunctor x).obj Y ⟶ (patchingFunctor x).obj Y) (b : (𝒫).obj τ ⟶ (𝒫).obj τ) (w : a ≫ (𝒫).map ε.hom = (𝒫).map ε.hom ≫ b) (h) :
      E ((homologyMap a k).hom h) = (homologyMap b k).hom (E h) := congr($(((CommSq.mk w).map (homologyFunctor _ _ k)).w).hom h)
  clear_value E
  obtain ⟨v, rfl⟩ := E.surjective v
  obtain ⟨y, m, c⟩ := exists_bdd (Y := Y) (𝔅 := 𝔅) ae (h.mono fun _ => And.left) v
  have cg {f g : ∀ i : StageIndex₂, Module.End (R i.1) ((Y i).X k)} {w} (a : Cls (pm x f y) w) (z : ∀ᶠ i in StageUltrafilter₃, IsNullHomotopicOn (𝔅 i) (f i - g i)) : Cls (pm x g y) w := by
    have := (cls_pm_zero_of_eventually_nullHomotopic ae m c z).lin (x (-1)) a
    rw [← pm_smul_add, smul_zero, zero_add] at this
    convert this using 3
    simp
  refine ⟨fun Z a => ∃ w, Cls (pm (Y := Y) x (fun i => r i (Z i)) y) w ∧ φ (E w) = a, ?_, fun a => ?_, ?_, fun a => ?_, fun T => ?_, ?_⟩
  · rintro Z _ _ ⟨w, a, rfl⟩ ⟨w', b, rfl⟩; rw [a.unique b]
  · obtain ⟨w, a⟩ := cls_adm ae m c ((h.and a).mono fun i h => h.1.2.1 _ h.2)
    exact ⟨_, w, a, rfl⟩
  · rintro Z Z' _ _ c ⟨w, a, rfl⟩ ⟨w', b, rfl⟩
    have := a.lin (x c) b
    rw [← pm_smul_add] at this
    refine ⟨x c • w + w', ?_, by rw [map_add, map_add, map_smul, map_smul]; rfl⟩
    convert this using 3
    exact funext fun i => ((r i).map_add _ _).trans (congrArg (· + _) ((r i).map_smul (c i) (Z i)))
  · exact ⟨0, cls_pm_zero_of_eventually_nullHomotopic ae m c ((h.and a).mono fun i h => h.1.2.2.1 _ h.2), by rw [map_zero, map_zero]⟩
  · refine ⟨_, cg (f := fun i => (((totMap ((T i).nat _ _)).app _).f k).hom) (c.map ((patchOp X S x _ ⊥ T).app τ')) (h.mono fun i h => ⟨0, 0, fun v _ => ?_⟩),
      congrArg φ (sq _ _ ((patchOp X S x _ ⊥ T).naturality ε.hom).symm v)⟩
    rw [h.2.2.2.1]; exact (sub_self _).trans (by simp)
  rintro H n b _ Z Z' ⟨f, eig, ex⟩ ⟨w, a, rfl⟩ z
  choose T hk fin comm using ex
  let g : τ' ⟶ τ' := fun i => left (T i) (C i)
  let g' : Y ⟶ Y := fun i => (tot _).map (g i)
  have := a.map ((patchingFunctor x).map g')
  rw [← patchedMap_comp] at this
  refine ⟨_, ⟨_, cg this ((h.and z).mono fun i h => h.1.2.2.2.2 _ _ _ _ h.2.1 h.2.2 (hk i) (fin i)), rfl⟩, ?_⟩
  rw [sq ((patchingFunctor x).map g') ((𝒫).map f) ((CommSq.mk (f := g) (g := ε.hom) (h := ε.hom) (i := f) (funext comm)).map (𝒫)).w, eig]

end ArtinAllFields.EF.An.Core
