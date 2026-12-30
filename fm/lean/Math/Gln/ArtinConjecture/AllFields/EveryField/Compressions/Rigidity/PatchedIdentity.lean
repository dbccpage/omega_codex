import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.FiniteStageIdentity
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.TotalComplexes
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Eisenstein
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ComplexComparison
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory _root_.ArtinAllFields.Cx Sh
variable {p n : ℕ} [Fact p.Prime] [NeZero n] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A W : Type} [CommRing A] [CommRing W] [Algebra ℤ_[p] W]

theorem stages {P : StageIndex₂ → Prop} (h : ∀ j, ∀ᶠ m in ArtinSoluble.NatHyperfilter, P (j, m)) : ∀ᶠ i in StageUltrafilter₃, P i := Filter.Eventually.of_forall (f := (ArtinSoluble.NatHyperfilter : Filter ℕ)) h

theorem factors_katz (dp : S.IsDeep) (hS : S.Large) : ∃ c : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] [Algebra W R], IsNilpotent (p : R) → ∀ᶠ m in ArtinSoluble.NatHyperfilter,
    ∀ (κ : D.X.KroneckerData W) s (χ : (Af D.K)ˣ →* Rˣ), IsClassFn (D.lev S m) χ → ∀ ω : (Af D.K)ˣ →* Rˣ, IsLocallyConstant ω →
    let Z (k : ℕ) := fl s (Oper.zeta D.X (D.lev S m) (D.lev S m) (fun s U => algebraMap W R (Zeta.kernel κ n n s U)) fun a => (eps p .univ R a).val ^ k * (χ a).val)
    Factors ω fun P Q => ∃ G : Bool → Oper n R D.X (D.lev S m), move s χ ∘ G ∈ Submonoid.closure {G | ∀ ω : (Af D.K)ˣ →* Rˣ, IsLocallyConstant ω → Lifts ω G} ∧
      P = p ^ c • (Z 0 * G false * Z 1) ∧ Q = Z 1 * G true := by
  refine (exists_eis D dp hS).imp fun c eis R _ _ _ nil => ?_
  have ⟨j, z⟩ := nil
  filter_upwards [eis j] with m eis κ s χ cl ω lc
  have lev := D.isLev S m
  obtain ⟨κ', eq⟩ := Zeta.exists_kernel_eq_map κ ⟨algebraMap W R, EndMap.map_padic nil _⟩
  rw [show (fun s U => algebraMap W R (Zeta.kernel κ n n s U)) = _ from (funext₂ (eq n n)).symm]
  intro Z A W _ _ _ _ φ π cen
  have mv (k) : move s χ (Z k) = zetaEpsPow D.X _ (Zeta.kernel κ' n n) k := by
    refine .trans (congrArg (Oper.twistBy χ) ?_) (twistBy_zeta (std_eps lev nil (Zeta.isKernel κ' n n) k) cl fun _ => rfl)
    cases s
    exacts [rfl, Oper.flip_flip _ lev nil]
  obtain ⟨f, hf, H⟩ := factors_move lev nil (fun ω lc => factors lev nil κ' (fun A _ _ φ => eis A (by simpa using congrArg φ z) n)
    {G | ∀ ω : (Af D.K)ˣ →* Rˣ, IsLocallyConstant ω → Lifts ω G} ω fun _ h => h ω lc) cl ω lc s A W φ π cen
  exact ⟨f, hf, fun P Q ⟨G, m, a, b⟩ => H P Q ⟨_, m, by rw [a, map_nsmul, map_mul, map_mul, mv, mv]; rfl, by rw [b, map_mul, mv]; rfl⟩⟩

variable {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A} (V : Tower n D.K R)

theorem patched (dp : S.IsDeep) (hS : S.Large) (nil : ∀ j, IsNilpotent (p : R j)) (ae : FactorsThroughGerm x) (κ : D.KroneckerClassFamily₂ W) (s) (χ : ∀ i : StageIndex₂, (Af D.K)ˣ →* (R i.1)ˣ)
    (cl : ∀ i : StageIndex₂, IsClassFn (D.lev S i.2) (χ i)) (cen : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ ω : (Af D.K)ˣ →* (R i.1)ˣ, IsLocallyConstant ω ∧
      ∀ k, ∀ z ∈ wildUnits p D.K, ∀ v, ((V i).X k).ρ (part (D.lev S i.2) (D.X.nat (Cx.diag fun _ => z))) v = (ω z).val • v) :
    let Z (k : ℕ) : D.Ops n S R := fun i => fl s (D.katz (R := R) n S κ S (fun i a => (eps p .univ (R i.1) a).val ^ k * (χ i a).val) i)
    ∃ (c : ℕ) (f : _) (N : Submonoid (Bool → D.Ops n S R)), (∀ (G : D.Ops n S R) (u : Bool → StageRingProduct R), (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ ω : (Af D.K)ˣ →* (R i.1)ˣ, IsLocallyConstant ω →
      Lifts ω fun e => u e i • move s (χ i) (G i)) → (fun e i => u e i • G i) ∈ N) ∧
      ∀ G ∈ N, ArtinAllFields.OperatorCalculus.Htpy ((D.op x ⊥ (p ^ c • (Z 0 * G false * Z 1))).app V) (f ≫ (D.op x ⊥ (Z 1 * G true)).app V) := by
  intro Z
  obtain ⟨c, h⟩ := factors_katz (W := W) (n := n) D dp hS
  let N (i : StageIndex₂) : Submonoid (Bool → Oper n (R i.1) D.X (D.lev S i.2)) :=
    .comap ((move s (χ i)).toMonoidHom.compLeft Bool) (.closure {G | ∀ ω : (Af D.K)ˣ →* (R i.1)ˣ, IsLocallyConstant ω → Lifts ω G})
  have : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∃ f, ∀ G ∈ N i, Nonempty (Homotopy ((totMap ((p ^ c • (Z 0 i * G false * Z 1 i)).nat (idRel n _ (D.lev S i.2)) ∅)).app (V i))
      (f ≫ (totMap ((Z 1 i * G true).nat (idRel n _ (D.lev S i.2)) ∅)).app (V i))) := by
    refine cen.mp (stages fun j => (h (R j) (nil j)).mono fun m h ⟨ω, lc, cen⟩ => ?_)
    exact ((h (κ m) s _ (cl (j, m)) ω lc).tot (V (j, m)) cen).imp fun f k G m => k _ _ ⟨G, m, rfl, rfl⟩
  obtain ⟨f, H⟩ := Filter.skolem.1 this
  refine ⟨c, (patchingFunctor x).map f, ⟨⟨{G | ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (G · i) ∈ N i}, fun {G G'} (a : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (G · i) ∈ N i) (b : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (G' · i) ∈ N i) =>
    ((a.and b).mono fun i m => (N i).mul_mem m.1 m.2 :)⟩, (Filter.Eventually.of_forall (f := (StageUltrafilter₃ : Filter StageIndex₂)) fun i => (N i).one_mem :)⟩,
    fun G u k => k.mono fun i k => Submonoid.subset_closure ?_, fun G m => ?_⟩
  · simp only [← map_smul] at k; exact k
  obtain ⟨k⟩ := ae.map_htpy ((H.and m).mono fun i k => k.1 _ k.2)
  exact ⟨k.trans (.ofEq ((patchingFunctor x).map_comp f _))⟩

end ArtinAllFields.EF.Rat.CompressionRigidity
