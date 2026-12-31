import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.SegmentsOfCharacters
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.GeometricLemma
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions

open NumberField Matrix MeasureTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl class_reindex Dat IsGenericClass)
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesConstituent

section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {v : AdelicSymplecticBasics.Pl K} {w : AdelicSymplecticBasics.Pl L}
  {c : AdelicSymplecticBasics.Fv K v ≃+* AdelicSymplecticBasics.Fv L w} {n : ℕ}

theorem pp {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι w)) : AutomorphicRepresentationsGL.Ld.pull c.symm (AutomorphicRepresentationsGL.Ld.pull c ρ) = ρ := by
  obtain ⟨Y, π⟩ := ρ
  unfold AutomorphicRepresentationsGL.Ld.pull
  congr 1
  exact MonoidHom.ext fun g => congrArg π (AutomorphicRepresentationsGL.Ld.gm_gm g)

theorem iso_pull (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) w)} {ρ : Rp (GLv (Fin n) w)}
    (T : (GLv (Fin n) w → PiTensorProduct ℂ fun i => (π i).Y) →ₗ[ℂ] ρ.Y) (s : Submodule.map T (ParabolicInducedSpace β π 0) = ⊤)
    (k : ∀ f ∈ ParabolicInducedSpace β π 0, T f = 0 → f = 0)
    (e : ∀ g, ∀ f ∈ ParabolicInducedSpace β π 0, T (SymplecticTransfer.rt g f) = ρ.π g (T f)) :
    AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct β fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) (AutomorphicRepresentationsGL.Ld.pull c ρ) := by
  have up : ∀ f ∈ ParabolicInducedSpace β π 0, f ∘ AutomorphicRepresentationsGL.Ld.gm c ∈ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) 0 := fun f hf => h.ind hf
  have dn : ∀ f ∈ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) 0, f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm ∈ ParabolicInducedSpace β π 0 := fun f hf => by
    have := h.symm.ind hf
    have := AutomorphicRepresentationsGL.Lc.mem_I.1 this
    exact AutomorphicRepresentationsGL.Lc.mem_I.2 ⟨this.1, fun l p g e => (this.2 l p g e).trans
      (congrArg (fun A => (_ • PiTensorProduct.map A) _) (funext fun i => congrArg (π i).π (AutomorphicRepresentationsGL.Ld.gm_gm _)))⟩
  let T' : (ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) 0 : Submodule ℂ _) →ₗ[ℂ] ρ.Y :=
    (T ∘ₗ LinearMap.funLeft ℂ _ (AutomorphicRepresentationsGL.Ld.gm c.symm)).domRestrict _
  have bi : Function.Bijective T' := by
    refine ⟨(injective_iff_map_eq_zero T').2 fun f hf => ?_, fun y => ?_⟩
    · refine Subtype.ext (funext fun g => ?_)
      obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c.symm) g
      exact congrFun (k _ (dn _ f.2) hf) g
    · obtain ⟨f, hf, rfl⟩ := s.ge (Submodule.mem_top (x := y))
      exact ⟨⟨_, up f hf⟩, congrArg T (funext fun g => congrArg f (AutomorphicRepresentationsGL.Ld.gm_gm g))⟩
  refine ⟨LinearEquiv.ofBijective T' bi, fun g f => ?_⟩
  refine Eq.trans (congrArg T (funext fun u => congrArg f.1 ?_)) (e (AutomorphicRepresentationsGL.Ld.gm c g) _ (dn _ f.2))
  rw [map_mul]; exact congrArg _ (AutomorphicRepresentationsGL.Ld.gm_gm (c := c.symm) g).symm

theorem quo_back (h : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso c) {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) w)} {ρ : Rp (GLv (Fin n) w)}
    (q : Quo (ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) 0) (AutomorphicRepresentationsGL.Ld.pull c ρ)) : Quo (ParabolicInducedSpace β π 0) ρ := by
  obtain ⟨T, a, b⟩ := q
  have k : ∀ f ∈ ParabolicInducedSpace β π 0, f ∘ AutomorphicRepresentationsGL.Ld.gm c ∈ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.Ld.pull c (π i)) 0 := fun f hf => h.ind hf
  refine ⟨T ∘ₗ LinearMap.funLeft ℂ _ (AutomorphicRepresentationsGL.Ld.gm c), eq_top_iff.2 fun y _ => ?_, fun g f hf => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := a.ge (Submodule.mem_top (x := y))
    refine ⟨f ∘ AutomorphicRepresentationsGL.Ld.gm c.symm, ?_, congrArg T (funext fun g => congrArg f (AutomorphicRepresentationsGL.Ld.gm_gm (c := c.symm) g))⟩
    have := AutomorphicRepresentationsGL.Lc.mem_I.1 (h.symm.ind hf)
    exact AutomorphicRepresentationsGL.Lc.mem_I.2 ⟨this.1, fun l p g e => (this.2 l p g e).trans
      (congrArg (fun A => (_ • PiTensorProduct.map A) _) (funext fun i => congrArg (π i).π (AutomorphicRepresentationsGL.Ld.gm_gm _)))⟩
  · obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := c) g
    refine Eq.trans (congrArg T (funext fun u => congrArg f ?_)) (b g _ (k f hf))
    exact (map_mul (AutomorphicRepresentationsGL.Ld.gm c) u g).symm

theorem good_one {ρ : Rp (GLv (Fin 1) v)} (g : ρ.Good) : AutomorphicRepresentationsGL.SC ρ :=
  ⟨one_pos, g, fun a ⟨b, hb⟩ => absurd (Subsingleton.elim a b) hb.ne⟩
end

def f1 (n : ℕ) (i : Fin n) : (AutomorphicRepresentationsGL.borel n).B i ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨i, rfl⟩
  left_inv a := Subtype.ext a.2.symm
  right_inv _ := Subsingleton.elim _ _

theorem reorder {x : LocalCorrespondence.LF} {n : ℕ} (χ : Fin n → Rp (GLv (Fin 1) x.v)) (g : ∀ i, (χ i).Good) (ρ : LocalCorrespondence.Irr x n) (gρ : ρ.rp.Good)
    (s : Equiv.Perm (Fin n))
    (T : (GLv (Fin n) x.v → PiTensorProduct ℂ fun i => (AutomorphicRepresentationsGL.reidx (f1 n i) (χ i)).Y) →ₗ[ℂ] ρ.V)
    (h1 : Submodule.map T (ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => AutomorphicRepresentationsGL.reidx (f1 n i) (χ i)) 0) = ⊤)
    (h0 : ∀ f ∈ ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => AutomorphicRepresentationsGL.reidx (f1 n i) (χ i)) 0, T f = 0 → f = 0)
    (h2 : ∀ g, ∀ f ∈ ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => AutomorphicRepresentationsGL.reidx (f1 n i) (χ i)) 0, T (SymplecticTransfer.rt g f) = ρ.π g (T f)) :
    Quo (ParabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => AutomorphicRepresentationsGL.reidx (f1 n i) (χ (s i))) 0) ρ.rp := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  have e0 : AutomorphicRepresentationsGL.IsIsomorphicRep (AutomorphicRepresentationsGL.parabolicProduct (AutomorphicRepresentationsGL.borel n) fun i => AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f1 n i) (χ i))) (AutomorphicRepresentationsGL.Ld.pull M.c ρ.rp) :=
    iso_pull M.tp (ρ := ρ.rp) T h1 h0 h2
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi M.pt
  have gp : ∀ i, IsGenericClass ψ (cl (x := M.pt) (AutomorphicRepresentationsGL.Ld.pull M.c (χ i))) := fun i =>
    LocalHarmonicAnalysis.LinkedSegments.Cu.gp G ⟨1, _, M.tp.sc (good_one (g i)), rfl⟩
  have gπ : ∀ i j, (AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f1 n i) (χ j))).Good := fun i j =>
    AutomorphicRepresentationsGL.Lc.good_reidx (f1 n i) (M.tp.good (g j))
  have ec : ∀ i j, cl (x := M.pt) (AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f1 n i) (χ j))) = cl (x := M.pt) (AutomorphicRepresentationsGL.Ld.pull M.c (χ j)) :=
    fun i j => class_reindex (f1 n i) (M.tp.good (g j))
  obtain ⟨-, i'⟩ := LocalCoefficients.PrincipalSeriesSegments.irr_perm (LocalHarmonicAnalysis.ClassTwistDual.hy G) (β := AutomorphicRepresentationsGL.borel n) (γ := AutomorphicRepresentationsGL.borel n)
    (π := fun i => AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f1 n i) (χ i))) (π' := fun i => AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f1 n i) (χ (s i))))
    ⟨fun i => gπ i i, rfl⟩ ⟨fun i => gπ i (s i), rfl⟩
    (LocalHarmonicAnalysis.GeometricLemma.ofFn_perm.2 ⟨s.symm, fun i => by
      show cl (x := M.pt) _ = cl (x := M.pt) _
      exact (ec _ _).trans ((congrArg (fun j => cl (x := M.pt) (AutomorphicRepresentationsGL.Ld.pull M.c (χ j))) (s.apply_symm_apply i).symm).trans (ec _ _).symm)⟩)
    (List.forall_mem_ofFn_iff.2 fun i => (ec i i).symm ▸ gp i)
    (AutomorphicRepresentationsGL.CM.good_iso e0 (M.tp.good gρ))
  exact quo_back (n := n) (β := AutomorphicRepresentationsGL.borel n) M.tp (π := fun i => AutomorphicRepresentationsGL.reidx (f1 n i) (χ (s i))) (ρ := ρ.rp)
    (AutomorphicRepresentationsGL.Lc.quo_iso (AutomorphicComparison.quo_self (AutomorphicComparison.rightInvariant_parabolicInducedSpace (AutomorphicRepresentationsGL.borel n) (fun i => AutomorphicRepresentationsGL.Ld.pull M.c (AutomorphicRepresentationsGL.reidx (f1 n i) (χ (s i)))) 0))
      (AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.sy i') e0))

end ArtinGaloisProofs.PrincipalSeriesConstituent
