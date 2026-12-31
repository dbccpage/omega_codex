import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.RigidityAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Linkage.AbstractComplexes
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory RankInduction₂ RankInduction₂.Purity₃ RankInduction₂.Purity₃.ModuleAnnihilators RankInduction₂.Purity₃.TowerConstituents IsLocalRing LinkedModules.ModuleLinkage
variable {T R L L' : Type} [CommRing T] [CommRing R] {Y : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}

theorem evalAlgebra_eval {B : Type} [Ring B] [Algebra R B] (a : L' → B) (g : T →+* R) (i : L → L') (f) : evA R a (ev g (fun l => X R (i l)) f) = ev g (fun l => a (i l)) f :=
  (ev_ev g (.id R) _ a f).trans (by simp only [ev_X]; rfl)

theorem on_all (v : Pol R (L ⊕ L') →ₗ[R] R) (g : T →+* R) {t : L' → R} (sc : ∀ h, X R (.inr h) - algebraMap _ _ (t h) ∈ LinkedModules.ModuleLinkage.ann v) (x y x' y')
    (h : ∀ f, v (x * ev g (fun l => X R (.inl l)) f * y) = v (x' * ev g (fun l => X R (.inl l)) f * y')) (q) : v (x * q * y) = v (x' * q * y') := by
  obtain ⟨B, _, _, π, z, e⟩ := LinkedModules.ModuleLinkage.exists_quot v
  let ι : Pol R L →ₐ[R] Pol R (L ⊕ L') := evA R fun l => X R (.inl l)
  obtain ⟨r, k⟩ : π q ∈ (π.comp ι).range := by
    induction q using TowerConstituents.ind with
    | C r => rw [π.commutes]; exact Subalgebra.algebraMap_mem ..
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | mul _ _ a b => rw [map_mul]; exact mul_mem a b
    | X l =>
      obtain l | l := l
      · exact ⟨X R l, congrArg π (evalAlgHom_single_of (k := R) _ l)⟩
      rw [sub_eq_zero.1 ((map_sub π ..).symm.trans ((z _).2 (sc l))), π.commutes]; exact Subalgebra.algebraMap_mem ..
  rw [← (e (ι r) q).1 k, ← (e (ι r) q).1 k, ← sub_eq_zero]
  refine mp_dense g ((v ∘ₗ .mulLeftRight R (x, y) - v ∘ₗ .mulLeftRight R (x', y')) ∘ₗ ι.toLinearMap) (fun f => ?_) r
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, show ι (LinkedModules.ModuleLinkage.mp g f) = _ from evalAlgebra_eval _ g id f]
  exact sub_eq_zero.2 (h f)

theorem coef_proj {c : Vec Y j} {e : End Y} (h : c.IsProj e) (x y : End Y) : LinkedModules.ModuleLinkage.coef c (x * e * y) = LinkedModules.ModuleLinkage.coef c x * LinkedModules.ModuleLinkage.coef c y := by
  refine (InductionComplexes.proj_pair h (x := (y.f j).hom c.v) ?_ (l := c.ℓ ∘ₗ (x.f j).hom) (LinearMap.ext fun z => ?_)).trans (mul_comm ..)
  · exact (congrArg (·.hom c.v) (y.comm j (j + 1))).trans ((congrArg (y.f (j + 1)).hom c.cyc).trans (map_zero _))
  · exact (congrArg (fun f => c.ℓ (f.hom z)) (x.comm (j - 1) j)).symm.trans (LinearMap.congr_fun c.cocyc _)

theorem exists_link {O : Type*} [Ring O] [IsLocalRing R] (art : IsArtinianRing R) {c : Vec Y j} (ρ : O →+* End Y) (o : L → O) (o' : L ⊕ L' → O) (inl : ∀ l, o' (.inl l) = o l)
    {val : O → R} (k : ∀ x, LinkedModules.ModuleLinkage.coef c (ρ x) = val x) (g : T →+* R) {t : L' → R} (sc : ∀ h, X R (.inr h) - algebraMap _ _ (t h) ∈ LinkedModules.ModuleLinkage.ann (form c fun l => ρ (o' l)))
    (pr : ∃ f ∈ (evA R fun l => ρ (o' l)).range, c.IsProj f) (H : L → Module.End R (Y.homology j)) (e : ∀ l, H l = (HomologicalComplex.homologyMap (ρ (o l)) j).hom)
    (M : GeometricPointModule T L) (s : M.Simple) (θ : L → M.k) (res : ∀ f : Pol T L, (f.coeff.sum fun w a => g a * val (FreeMonoid.lift o w)) ∈ maximalIdeal R ↔ f ∈ kerOf M.g θ)
    (rat : ∀ l, ∃ a c, IsUnit (g c) ∧ residue R (g c) * residue R (val (o l)) = residue R (g a))
    (ker : ∀ f : Pol T L, (∀ x y, ((x * f * y).coeff.sum fun w a => g a * val (FreeMonoid.lift o w)) = 0) → f ∈ M.ker) : ∃ φ : _ →ₛₗ[g] R, Link φ (ev g H) M θ := by
  have sum (f) := LinkedModules.ModuleLinkage.sum_eq ρ o k g f 1 1
  simp only [map_one, mul_one, one_mul] at sum
  simp only [sum] at res ker
  obtain ⟨_, ⟨q, rfl⟩, pr⟩ := pr
  have hom : ev g H = (onH Y j).toRingHom.comp (ev g fun l => ρ (o l)) := TowerConstituents.ext
    (fun r => by rw [RingHom.comp_apply, ev_C, ev_C]; exact ((onH Y j).commutes _).symm) fun l => by rw [RingHom.comp_apply, ev_X, ev_X]; exact e l
  refine ⟨⟨⟨fun f => LinkedModules.ModuleLinkage.coef c (ev g (fun l => ρ (o l)) f), fun _ _ => by rw [map_add, map_add]⟩, fun _ _ => by simp only [CompressionRigidity.ev_smul, map_smul]⟩, art, s,
    fun x z => pair_eq_zero (f := ev g (fun l => ρ (o l)) x) c.cyc c.cocyc (by rwa [hom] at z), fun x y x' y' h => ?_, res, fun l => ?_, ker⟩
  · let ι : Pol T L →+* Pol R (L ⊕ L') := ev g fun l => X R (.inl l)
    have := fun h => on_all _ g sc (ι x) (ι y) (ι x') (ι y') h q
    simp only [form, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, ι, evalAlgebra_eval, inl] at this
    exact (coef_proj pr _ _).symm.trans ((this fun f => by simp only [← map_mul]; exact h f).trans (coef_proj pr _ _))
  obtain ⟨a, d, un, e⟩ := rat l
  have one : LinkedModules.ModuleLinkage.coef c 1 = 1 := c.one
  have x := res (d • X T l - a • 1)
  have y := res (d • 1)
  simp only [RingHom.mem_ker, map_sub, CompressionRigidity.ev_smul, map_smul, ev_X, map_one, one, k, smul_eq_mul, mul_one, sub_eq_zero] at x y
  exact ⟨a, d, by rw [← x.1 (Ideal.Quotient.eq.1 e), mul_div_cancel_left₀ _ fun z => y.2 z un]⟩

end ArtinAllFields.EF.Rat.CompressionRigidity
