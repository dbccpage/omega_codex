import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.LeadingForm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.SquaredIdentity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.Theta
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Hartogs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.NormRelations
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.Sharpness
noncomputable section
set_option synthInstance.maxHeartbeats 100000
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm
open Filter Chars Crys Root Function
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D : Setting p} (Z : R.Zeta D) (L : R.Level D) {T : Fix.Lev D.K}

section
variable {S : Site p C A n} {χ : S.X} {b : S.β}

def residualVertex (S : Site p C A n) (b : S.β) : S.H b.1 →ₜ* Cˣ :=
  .comp ⟨Units.map (IsJet.r (C := C) (A := A) : A →* C), Continuous.units_map _ (CrystallineBlocks.hom_r S).cont⟩ (S.ψ b)

theorem shift_vertex (b) : Blk.Shift (S.gap b) (down (IsJet.r (C := C)) (S.δ b)) (onUnits (residualVertex S b)) := fun u => by
  show (IsJet.r (C := C) (A := A) : A →+* C) (S.δ b u) = _
  rw [CrystallineBlocks.δ_apply, map_mul, CrystallineBlocks.lin_r p C A]; rfl

theorem wtPoly_vertex_eq_prod {G : Type} [CommGroup G] [TopologicalSpace G] [T2Space G] (b : S.β) (π : S.H b.1 →ₜ* G) (χ : Chars G C) :
    Blk.wtPoly (onK (residualVertex S b) π χ) (S.gap b) = ∏ σ : Emb p (S.K b.1), ∏ i ∈ .Ico (S.wt b (side σ)) S.top, (wt ⇑(χ.comp (onUnits π)) σ + i) := by
  refine Finset.prod_congr rfl fun σ _ => ?_
  obtain ⟨ξ, a, e⟩ := CrystallineBlocks.like_ψ b
  have sp : Blk.Spec _ (onUnits (S.ψ b)) (onUnits (residualVertex S b)) := ⟨CrystallineBlocks.hom_r S, fun _ => rfl⟩
  rw [show onK (residualVertex S b) π χ = onUnits (residualVertex S b) * χ.comp (onUnits π) from rfl, Blk.BlockBundleRank.wt_mul', sp.wt_eq (CrystallineBlocks.lin_r p C A), a.wt, e,
    map_intCast, map_intCast, Int.Ico_eq_finset_map, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => by simp; ring

theorem red_mem {w} (h : w ∈ S.Z b χ) : red C w ∈ S.Z₀ b χ :=
  ⟨(CrystallineBlocks.hom_r S).cont.comp h.1, by simp [h.2.1], fun g k => by simp [h.2.2, Site.ψ₀, mul_assoc]⟩

theorem tied_zero {m : Type} [Fintype m] [DecidableEq m] (X : Geo S) (χ) (Q : m → _) (y) : X.Tied X.ι₀ χ Q y 0 :=
  ⟨0, 0, fun _ => ⟨zero_mem _, fun _ _ => rfl, 0, zero_mem _, fun _ => ⟨0, by simp⟩⟩, by simp⟩

theorem under_of {F : Blk.Frame (S.K b.1)} {x w} (m : w ∈ S.Z b χ) (h : F.shift (S.shift b χ) x = S.cls b χ w) :
    Under (IsJet.r (C := C)) F (S.gap b) x (red C w) := fun η γ sp sh => by
  have s : Blk.Spec _ (S.gal b χ) γ := ⟨sp.hom, fun u => by
    have := sp.eq u
    rw [sh u, S.shift b χ u, map_mul, CrystallineBlocks.lin_r p C A] at this
    exact mul_right_cancel₀ (right_ne_zero_of_mul (sh u ▸ (η u).ne_zero)) this⟩
  rw [← F.map_shift s sp (CrystallineBlocks.lin_r p C A) (S.shift b χ) sh, h]
  exact (CrystallineBlocks.isGal b χ).map_cls s ⟨w, m⟩
end

variable (T) in
abbrev localToTorus (v : D.B.PrimesAboveP D.K) : v.K.fixingSubgroup →ₜ* Torus D.K.toSubgroup T.S := (toTorus _ _).comp (D.B.loc D.K v.emb)

theorem prod_wtPoly (χ : Chars (Torus D.K.toSubgroup T.S) C) : ∏ b : PrimeVertex D, Blk.wtPoly (onK (residualVertex L.site b) (localToTorus T b.1) χ) (L.site.gap b) =
    ∏ v, D.basic.P p ((χ.comp (Torus.ofCl _ _)).comp (localToClassGroup D.B D.K T.S v)) := by
  rw [Fintype.prod_congr _ _ fun b : PrimeVertex D => wtPoly_vertex_eq_prod (S := L.site) b (localToTorus T b.1) χ, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp only
  refine (Finset.prod_comm (s := .univ) (t := .univ) (f := fun (j : ZMod p) (σ : Emb p v.K) =>
    ∏ i ∈ Finset.Ico (R.seed.w (D.B.place v.emb) j (side σ)) D.basic.top, (wt ⇑(χ.comp (onUnits (localToTorus T v))) σ + i))).trans ?_
  rw [L.basic_eq]
  refine Finset.prod_congr rfl fun σ _ => ?_
  obtain ⟨e, he⟩ := R.seed.w_range (D.B.place v.emb) (L.geo.reps.mem v) (side σ)
  exact Fintype.prod_equiv e _ _ fun j => by rw [he]; rfl

theorem dense_T (sub : L.T ⊆ T.S) :
    Kur.Dense (K := fun v : D.B.PrimesAboveP D.K => v.K) C (fun v i => L.site.δ (v, Z.σ v i)) (fun v => onUnits (localToTorus T v)) (T.edge D.B) := by
  obtain ⟨a, b, -⟩ := L.site.dense_hyp
  refine ⟨L.site.odd, fun l => ?_, ⟨fun v σ => (b.1 v σ).imp fun _ h _ => h _, fun v _ _ e => b.2 v ((Z.σ v).injective.ne e)⟩, fun v => ?_⟩
  · obtain ⟨m, h⟩ := a l
    exact ⟨m.comp (L.proj T), fun v u => (congrArg m (L.proj_apply sub _)).trans (h v u)⟩
  · have : Fam.IsIso D.B := ⟨fun z => (Set.ext_iff.1 D.B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
    exact ⟨D.B.sign v.emb, fun u h => ⟨(Fam.Scal.site D.B (toTorus D.K.toSubgroup T.S) v.emb).mem u (CrystallineBlocks.norm_one h),
      (Fam.Scal.ell_comp D.B (toTorus D.K.toSubgroup T.S) v.emb u (CrystallineBlocks.norm_one h)).trans (by simp [Vec.logNorm, Units.smul_def])⟩⟩

end ArtinSoluble.L.Multivectors.SeedGaloisForm
