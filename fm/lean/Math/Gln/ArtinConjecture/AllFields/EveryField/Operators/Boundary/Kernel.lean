import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.KernelFaceBaseChange
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.KernelReindex
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n n' : ℕ} [Fact p.Prime] [NeZero n] [NeZero n'] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {b : Bool} {S S' : Set (Pl K)} {A : Set (Pos K)} {χ : Kˣ →* R} {σ : Submodule R (LA n n' K → W)}

namespace KernelReindex
theorem leviKernelPair_true : KernelFaceDefs.faceLeviKernelPair ∘ rv (.refl _) = leviKernelPair (n := n) (n' := n') (K := K) true := funext fun v => by
  have : rv (.refl _) v = v := Vx.ext rfl (Set.EqOn.image_eq_self fun F _ => Prod.ext (Submodule.map_id F.1) (Submodule.map_id F.2))
  have f (g : GeneralLinearOver K (n + n')) : frame true g = KernelFaceDefs.frame g := by
    obtain ⟨w, m, e⟩ := (Sh.Face.mem_par_end true).1 (Lc.toPar_mem _ g)
    rw [frame, KernelFaceDefs.frame, ← std_true, e, Sh.Face.split_eq, Sh.Face.rad_true, KernelFaces.parts_eq]
  simp only [Function.comp_apply, this, leviKernelPair, f, pr₁, pr₂, if_true, inf_top_eq, std_true]; rfl

def fr (g : GeneralLinearOver K (n' + n)) : LeviGroup n' n K := (frame false ((rg finAddFlip).symm g)).swap

theorem fr_mul (X : Side p K) (γ) (m : γ ∈ par (KernelFaceDefs.std K n' n)) (g) : fr (γ * g) = (KernelFaceDefs.parts γ).2 * fr g := by
  obtain ⟨w, l, rfl⟩ := KernelFaces.mem_par_std.1 m
  have k := (Sh.Face.mem_par_end false).2 ⟨tau (.prodComm _ _) w, l.swap, rfl⟩
  rw [KernelFaces.parts_eq, ← (fits_false X).rad, ← l.swap_swap, ← rg_finAddFlip_levi_eq_levi_swap, ← map_mul, fr, map_mul (rg _).symm, MulEquiv.symm_apply_apply, frame, Lc.toPar_mul k,
    Sh.Face.split_mul_snd k (Lc.toPar_mem ..), Sh.Face.split_eq]
  rfl

theorem swap_comp_lk_fr_eq_leviKx (X : Side p K) : Prod.swap ∘ KernelFaceBaseChange.lk fr ∘ rv finAddFlip = leviKernelPair (n := n) (n' := n') (K := K) false := funext fun v => by
  have A (F : CoordSubspace K (n + n')) : KernelFaceDefs.pr₂ (rs finAddFlip F) = pr₁ false F := (Submodule.map_comp ..).symm.trans <|
    congrArg₂ Submodule.map (LinearMap.ext fun x => funext fun i => congrArg x (finAddFlip_apply_natAdd i n')) (inf_top_eq F).symm
  have B (F : CoordSubspace K (n + n')) : KernelFaceDefs.pr₁ (rs finAddFlip F) = pr₂ false F := by
    simp only [KernelFaceDefs.pr₁, OrderHom.coe_mk, ← (fits_false X).std]
    rw [← show rs finAddFlip (F ⊓ endSub n n' K false) = rs finAddFlip F ⊓ rs finAddFlip (endSub n n' K false) from
      Submodule.map_inf _ (LinearMap.funLeft_injective_of_surjective K K _ finAddFlip.surjective)]
    refine (Submodule.map_comp ..).symm.trans ?_
    exact congrArg (Submodule.map · (F ⊓ endSub n n' K false)) (LinearMap.ext fun x => funext fun i => by simp : _ = LinearMap.funLeft K K (Fin.natAdd n))
  refine Prod.ext (Vx.ext ?_ ((Set.image_image _ _ v.fl).trans (Set.image_congr' fun F => Prod.ext (A F.1) (A F.2))))
    (Vx.ext ?_ ((Set.image_image _ _ v.fl).trans (Set.image_congr' fun F => Prod.ext (B F.1) (B F.2)))) <;> simp [KernelFaceBaseChange.lk, fr, rv, leviKernelPair]

theorem cenKer_swap (κ : _ → R) (c : LeviKernel n n' K R) (c' : LeviKernel n' n K R) {s s'} (e : ∀ U, c' s' U = c s (Prod.swap ⁻¹' U)) (U) :
    cenKer X (fun U => κ (Prod.swap ⁻¹' U)) c' s' U = cenKer X κ c s (Prod.swap ⁻¹' U) := by
  have i {Z : Type} (κ : Set (Z × Z) → R) (f g : Z × Z → R) (e : ∀ x y, f (x, y) = g (y, x)) : integ (fun U => κ (Prod.swap ⁻¹' U)) f = integ κ g :=
    congrArg (integ κ) (funext fun z => e z.2 z.1)
  have j {Y Z : Type} (f : Y → Y) (g : Z → Z) (U) : Prod.swap ⁻¹' (Prod.map f g ⁻¹' U) = Prod.map g f ⁻¹' (Prod.swap ⁻¹' U) := rfl
  unfold cenKer
  exact i κ _ _ fun x y => by rw [e, j, mul_comm (_ ^ (n' * n'))]

theorem opCup_eq (c : Ker n n K R) (c' : Ker n' n' K R) (s U) : KernelFaceBaseChange.opCup (dimX K n') c' c s U = prodKer c c' (s.map Prod.swap) (Prod.swap ⁻¹' U) := rfl
end KernelReindex

variable (n n' X b) in
theorem exists_radTrace : ∃ t, IsTorus (n := n) (n' := n') (K := K) t ∧ ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] S' (χ : Kˣ →* R) κ (c : ∀ N, [NeZero N] → Ker N N K R),
    IsLev p S' → IsNilpotent (p : R) → (∀ N [NeZero N], (zetaSite N X S' χ).IsCocycle (dimX K N) (c N)) → HasFace X S' b χ n n' κ c →
    ∃ T, IsRadTrace X b t T ∧ (parSite n n' X S' b χ).IsExact (c _ - inflKer X b T (cenKer X κ (prodKer (c n) (c n')))) := by
  cases b
  · obtain ⟨t, tor, per⟩ := KernelReindex.exists_torus X (.prodComm (Fin n) (Fin n'))
    refine ⟨t, tor, fun R _ _ S' χ κ c _ nil hc h => ?_⟩
    obtain ⟨T, hT, ex⟩ := KernelFaceBaseChange.face_op nil h (hc n') (hc n) (KernelReindex.fr_mul X)
    refine ⟨_, (KernelReindex.fits_false X).trace hT per, (KernelReindex.fits_false X).exact c (hc _) ex fun s => funext fun U => ?_⟩
    exact KernelReindex.cenKer_swap κ _ _ (fun U => by rw [KernelReindex.opCup_eq, List.map_map, KernelReindex.swap_comp_lk_fr_eq_leviKx X]) U
  · obtain ⟨t, tor, per⟩ := KernelReindex.exists_torus X (.refl (Fin n × Fin n'))
    refine ⟨t, tor, fun R _ _ S' χ κ c _ nil hc h => ?_⟩
    obtain ⟨T, hT, ex⟩ := IsFace.exact h
    exact ⟨_, (KernelReindex.fits_true X).trace hT per, (KernelReindex.fits_true X).exact c (hc _) (π := KernelFaceDefs.faceLeviKernelPair) ex fun s => by rw [KernelReindex.leviKernelPair_true]; rfl⟩

theorem HasFace.map {R' : Type} [CommRing R'] [Algebra ℤ_[p] R'] {κ} {c : ∀ N, [NeZero N] → Ker N N K R} (h : HasFace X S' b χ n n' κ c) (lev : IsLev p S')
    (nil : IsNilpotent (p : R)) (hc : ∀ N [NeZero N], (zetaSite N X S' χ).IsCocycle (dimX K N) (c N)) (φ : R →+* R') :
    HasFace X S' b (φ.toMonoidHom.comp χ) n n' (φ ∘ κ) fun N _ s => φ ∘ c N s := by
  cases b <;> exact IsFace.map nil h (hc _) (hc _) φ

end ArtinAllFields.EF.Op.Bd
