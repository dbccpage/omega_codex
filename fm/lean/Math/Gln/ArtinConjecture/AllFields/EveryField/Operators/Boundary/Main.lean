import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.ArbitraryFace
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)}

theorem isStd_cell (lev : IsLev p S) (w m) : IsStd S (X.pos (endSub n n' K b) (cell X b w m)) (endType n n' b) := fun v hv => by
  rw [← (Sh.Face.isStd_iff_cell X lev b 1).2 ⟨0, zero_mem _, 1, 0, 1, one_mem _, by simp [cell]⟩ v hv,
    X.pos_stable (y := (cell X b w m).val) (a₁ := 1) (a₂ := cell X b w m) (F := (endSub n n' K b, endSub n n' K b)) (fun v _ i j _ => ?_)
      (fun v _ => Md.val_mem_tri.2 Md.cell_mem v trivial) lev hv]
  rw [Units.inv_mul]; simp [one_apply, Fin.val_inj]

variable (n n' X b) in
theorem boundary : ∃ u : ℤ_[p]ˣ, ∀ (R W W₁ W₂ : Type) [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] [AddCommGroup W₁] [Module R W₁]
    [AddCommGroup W₂] [Module R W₂] π (σ : Submodule R (LA n n' K → W)) (μ : W₁ →ₗ[R] W₂ →ₗ[R] W) π₁ π₂ S S', IsStep X S π σ → IsProd p S σ μ π₁ π₂ → IsLev p S' → S ⊆ S' →
    ∀ (χ : Kˣ →* R) (c : ∀ N, [NeZero N] → Ker N N K R) κ ω, (∀ N [NeZero N], (zetaSite N X S' χ).IsCocycle (dimX K N) (c N)) → HasFace X S' b χ n n' κ c →
    IsCentral X (lcoef p S σ) κ ω →
    ∀ (ι : Type) [Fintype ι] (la : (Af K)ˣ → R) (la₁ la₂ : ι → (Af K)ˣ → R), IsTwFn S' χ la → (∀ i, IsTwFn S' χ (la₁ i) ∧ IsTwFn S' χ (la₂ i)) →
    (∀ x y, (integ κ fun z => ω z * ((eps p .univ R (x / z.1 ^ n)⁻¹ : R) ^ n' * la (x / z.1 ^ n * (y / z.2 ^ n')))) = ∑ i, la₁ i x * la₂ i y) →
    Htpy R (-(deg K * (n * n') : ℕ)) (Sh.Face.endMap X S b π σ μ π₁ π₂ {b} ∘ X.zeta S' (c _) la _)
      (⇑(algebraMap _ R u.val • ∑ i, TensorProduct.map (X.zeta S' (c n) (la₁ i) (Sh.Face.low X S π₁)) (X.zeta S' (c n') (la₂ i) (Sh.Face.low X S π₂))) ∘
        Sh.Face.endMap X S b π σ μ π₁ π₂ {b}) := by
  obtain ⟨u, k⟩ := join n n' X b
  refine ⟨u, fun R W W₁ W₂ _ _ _ _ _ _ _ _ π σ μ π₁ π₂ S S' h pr lv le => ?_⟩
  have tr := Sh.Face.isCellTrace (X := X) (n := n) (n' := n') (R := R) (b := b) h.lev
  obtain ⟨T, hT, eT⟩ := tr.smooth
  obtain ⟨aw, eq⟩ := pr.kunneth X
  have M : (lev X (lcoef p S σ) ∅).IsMap (leviSys X S σ) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => Submodule.mem_sup_left,
      fun s _ _ _ z a al => z a (by rw [List.map_id] at al; rwa [Sh.Face.survivingSet_empty])⟩
  let H : Hyp n n' R X S b := ⟨W, π, σ, X.allow S (Sh.Face.types n n' ∅), X.allow S (Sh.Face.types n n' {b}), ∅, T⟩
  have rc {f} (m : f ∈ (FaceEndSystem H).sub []) := (h.range_cell b _).1 ⟨f, (mem_end (H := H)).1 m, rfl⟩
  refine k R _ _ S S' H μ π₁ π₂ _ rfl ⟨⟨h.nil, h.lev, lv, le, fun _ => False.elim⟩, X.isSupp_allow h.lev, X.isSupp_allow h.lev, h.shapiro b,
    fun s ne sh w m => ?_, hT, fun f m => (rc m).1, fun f m w a => ((Group.isUnit a).map (cellWt R X S b)).smul_left_cancel.1 ((rc m).2.1 w a)⟩ pr
    (leviAlexanderWhitney X S σ μ π₁ π₂ ∘ₗ Sys.map _ _ id id) _ (eq.1.comp (M.isHom Md.valid_lev Sh.Face.valid_levi)) (.refl _) (fun r f a g c => ?_) _ fun s sh f m mem => ?_
  · refine (Sh.Face.mem_alive_allow_iff_inner h (Set.mem_singleton b) ne sh (isStd_cell h.lev w m)).trans ?_
    rw [show H.A = ∅ from rfl, Sh.Face.survivingSet_empty, Sh.Face.Inner₂, List.map_map, List.map_map]; rfl
  · exact (congrArg (leviAlexanderWhitney X S σ μ π₁ π₂) ((M.map_of (pr.mem a c)).trans (by rw [List.map_id]; rfl))).trans (aw r f a g c)
  have e := congr($(h.toLevi_comp b) (Sys.of _ s f))
  rw [LinearMap.comp_apply, (h.shapiro b).2.1.map_of m, (h.isCocycle tr.cocycle).1.cap_of Sh.Face.valid_par Sh.Face.valid_levi m, List.map_id] at e
  refine congrArg (leviAlexanderWhitney X S σ μ π₁ π₂) (e.trans (.trans ?_ (M.map_of (mem _)).symm))
  refine congrArg₂ _ (List.map_id _).symm (funext fun a => ?_)
  rw [endCap, funext (eT _)]; rfl

end ArtinAllFields.EF.Op.Bd
