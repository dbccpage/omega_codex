import Gln.ArtinConjecture.AllFields.EveryField.Operators.TestVectors.InducedModule.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.BoundedChains.TruncatedKernel
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
variable {p N : ℕ} [Fact p.Prime] {K R A₀ A B 𝒟 G M : Type} [Field K] [NumberField K] [CommRing R] [CommRing A₀] [CommRing A] [Algebra A₀ A] [Ring B] [Algebra R B]
  [AddCommGroup 𝒟] [Module A₀ 𝒟] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup M] [Module R M] {X : Side p K} {S 𝔲 : Set (Pl K)}
  {L : At N G 𝔲} {J : Subgroup G} {σ H : G → B} {r : Representation A₀ (G × G) 𝒟} {v v' : 𝒟 →+ B} [NeZero N] {𝒜 : Set (Pos K)} {n : ℕ}
  {𝒟₀ : Type} [AddCommGroup 𝒟₀] {c : Ker N N K 𝒟₀} {ρ : Representation ℤ (GeneralLinearOver K N × GeneralLinearOver K N) 𝒟₀} {ι : (Af K)ˣ → 𝒟₀ →+ 𝒟} {U : Subgroup (GA K N)} {S' : Set (Pl K)}
open Ind

variable (N X 𝔲 r v n ι) in
def HasCond : Prop := ∀ u ∈ cong n K N, part (wild p K \ 𝔲) u = u → ∀ x g D, v (r g (ι (x / X.cls u) D)) = v (r g (ι x D))

theorem HasCond.isLoc (h : HasCond N X 𝔲 r v n ι) (I : Ind R L J σ) (𝒮 : Submodule R _) : Cut.IsLoc n X 𝔲 𝒮 fun x => I.test r v (ι x) := fun u m e f _ k x a => by
  ext D
  simp only [I.test_congr (h u m e x), test_apply, k, map_mul, L.loc_one (Cut.part_one e fun _ m => m.2), one_mul]

namespace Setup
variable (h : Setup X S L J 𝒜 c ρ U S')
include h

theorem htpy_bdd {Y Y' Z : Half R X S L J σ 𝒜} (I) (dg : Deg 1 (Z I))
    (k : ∀ s, ∀ f ∈ I.src p S, Cut.Gen n X f s → Y I (Sys.of _ s f) - Y' I (Sys.of _ s f) = d (Z I (Sys.of _ s f)) + Z I (d (Sys.of _ s f))) :
    Deg 1 (Z.out I) ∧ ∀ x ∈ BoundedChains.Bdd X n _, Y.out I x - Y'.out I x = d (Z.out I x) + Z.out I (d x) := by
  refine ⟨fun n x m => by simpa [Half.out] using (h.isHom_out I).deg (dg m), fun x m => ?_⟩
  refine Cut.bdd_ind m (fun s f m g => ?_) fun x y hx hy => ?_
  · simp only [Half.out, LinearMap.comp_apply]
    rw [← map_sub, k s f m g, map_add, (h.isHom_out I).comm]
  · simp only [map_add]; rw [add_sub_add_comm, hx, hy, add_add_add_comm]

variable (hv : IsForm r J σ v ∧ IsCl X S' L r v ι ρ) (lc : HasCond N X 𝔲 r v n ι) (hc : Cut.IsCoc n X S' 𝔲 ρ c)
include hv

include hc in
theorem deg (I) : Deg 0 (vecOp R X S L J σ r v 𝒜 c ι U S' I) := fun n x m => by
  simpa [vecOp, Half.out] using (h.isHom_out I).deg (hc.deg (h.isTest hv I) h.supp m)

include lc

theorem cut_eq {ℰ ℰ₀ : Type} [AddCommGroup ℰ] [Module A₀ ℰ] [AddCommGroup ℰ₀] {c' : Ker N N K ℰ₀} {ρ'} {r' : Representation A₀ (G × G) ℰ} {v' ι'}
    (h' : Setup X S L J 𝒜 c' ρ' U S') (hv' : IsForm r' J σ v' ∧ IsCl X S' L r' v' ι' ρ') (i : ℰ₀ →+ 𝒟₀)
    (ec : ∀ r Y, Kron.IsTest (invOn N S') Y → Cut.Fix n X 𝔲 (· ∈ Y) → i (c' r Y) = c r Y) (e : ∀ x g D, v' (r' g (ι' x D)) = v (r g (ι x (i D))))
    (I : Ind R L J σ) (x) (m : x ∈ BoundedChains.Bdd X n (X.sys (I.src p S) 𝒜)) : vecOp R X S L J σ r' v' 𝒜 c' ι' U S' I x = vecOp R X S L J σ r v 𝒜 c ι U S' I x := by
  simp only [vecOp, Half.out, LinearMap.comp_apply]
  rw [Cut.op_eq (h.isTest hv I) (h'.isTest hv' I) h.supp (lc.isLoc I _) h.ker h'.ker i ec (fun _ _ _ _ _ => by simp only [test_apply, loc_eq, r_r, e]) m]

include hc

theorem comm (I : Ind R L J σ) (x) (m : x ∈ BoundedChains.Bdd X n (X.sys (I.src p S) 𝒜)) : d (vecOp R X S L J σ r v 𝒜 c ι U S' I x) = vecOp R X S L J σ r v 𝒜 c ι U S' I (d x) := by
  simp only [vecOp, Half.out, LinearMap.comp_apply]
  rw [(h.isHom_out I).comm, hc.comm (h.isTest hv I) h.supp (lc.isLoc I _) m]

theorem hecke (one : σ 1 = 1) (cpt : HasCompactSupport H) (hH : ∀ g ∈ J, ∀ h ∈ J, ∀ x, H (g * x * h) = σ h * H x * σ g)
    (e : ∀ D, v' D = ∑ᶠ q : G ⧸ J, H q.out⁻¹ * v (r (q.out⁻¹, 1) D)) : ∃ k : IndOp R X S L J σ 𝒜, k.Nat ∧ ∀ I, Deg 1 (k I) ∧ ∀ T : I.V ⟶ I.V,
    (∀ w, T.hom (I.β 1 w) = ∑ᶠ q : G ⧸ J, I.V.ρ (L.inc q.out) (I.β (H q.out) w)) → ∀ x ∈ BoundedChains.Bdd X n _,
      Sys.map _ _ id (T.hom ∘ ·) (vecOp R X S L J σ r v 𝒜 c ι U S' I x) - vecOp R X S L J σ r v' 𝒜 c ι U S' I x = d (k I x) + k I (d x) := by
  obtain ⟨Q, hQ⟩ := exists_cosets h.hJ.2 (IsCompact.inv cpt)
  replace hQ (q) (n : q ∉ Q) : H q.out⁻¹ = 0 := image_eq_zero_of_notMem_tsupport (hQ q n)
  have hv' := And.intro (hv.1.conv one hQ hH e) (hv.2.conv e)
  have cv (I : Ind R L J σ) : IsConv X S' 𝔲 (I.src p S) (I.tgt p S) (fun x => I.test r v (ι x)) (fun q : Q => I.β (H q.1.out⁻¹)) (fun q => L.inc q.1.out) 𝔲 _ _ :=
    ⟨(h.isTest hv I).1, subset_rfl, left_mem, (h.isTest hv I).cut, hecke_mem hQ hH, fun _ _ => ⟨{1}, by simp⟩⟩
  choose Z dg eq ht using fun I => hc.conv (h.isTest hv I) h.supp (lc.isLoc I _) (cv I)
  refine ⟨Half.out Z, h.nat_of fun I I' φ k s f m m' => ?_, fun I => ?_⟩
  · rw [eq I s f m, eq I' s _ m']
    simp only [test_map φ k]
    exact (h.isTest hv I).conv_natural h.supp (cv I) h.ker m _ (Sys.map _ _ id (φ.hom ∘ ·)).toAddMonoidHom (fun _ => k _) fun _ _ => map_of (isMap_tgt φ k)
  refine (h.htpy_bdd (n := n) (Y := fun I => (X.sys (I.tgt p S) 𝒜).map _ id (I.hecke H Q) ∘ₗ op X S' 𝔲 U c (fun x => I.test r v (ι x)) _ _)
    (Y' := fun I => op X S' 𝔲 U c (fun x => I.test r v' (ι x)) _ _) I (dg I) fun s f m gen => ?_).imp_right fun k T hT x m => ?_
  · have : (fun x => I.test r v' (ι x) f) = fun x a => ∑ q : Q, post 𝒟₀ (I.β (H q.1.out⁻¹)) (I.test r v (ι x) f (a * L.inc q.1.out)) := by
      ext x a D
      rw [test_apply, I.loc_conv hQ e, ← Finset.sum_coe_sort, AddMonoidHom.finset_sum_apply]
      refine Finset.sum_congr rfl fun q _ => congrArg (I.β _) (((I.loc_act hv.1 J.one_mem q.1.out⁻¹ _ _).trans (I.act_one _)).symm.trans ?_)
      simp [test_apply, r_r, src_inc h.le m]
    rw [← ht I s f m gen, (h.isTest hv' I).op_of h.supp h.ker m, ((h.isTest hv I).isFn m).sum_corr_mul_right_eq_corr_sum _ fun _ => L.part_off _ h.lvl.1.le, this]; rfl
  rw [← k x m]
  exact congrArg (· - _) (map_square (h.out I) (Sh.isMap_sysOf X S _ T subset_rfl) (isMap_hecke₂ _ _ (cv I).maps h.supp) (h.out I) (out_hecke h.hJ hQ hH cpt T hT) _)

end ArtinAllFields.EF.Op.TestVectors₂.Setup
