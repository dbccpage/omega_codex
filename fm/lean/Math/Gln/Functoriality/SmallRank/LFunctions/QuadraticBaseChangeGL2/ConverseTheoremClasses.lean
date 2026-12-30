import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.WhittakerBounds
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
open NumberField Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open BaseChangeAndInduction BaseChangeAndInduction.Cp
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassSubquotientOfProduct ClassEmbedsInProduct Dat)
namespace Xc
theorem emb_nz {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ} {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) v)}
    (g : ρ.Good) {ψ : AddChar (AdelicSymplecticBasics.Fv K v) Circle} {X : Type} [AddCommGroup X] [Module ℂ X]
    {I : Submodule ℂ (AutomorphicComparison.GLv (Fin n) v → X)} {T : (AutomorphicComparison.GLv (Fin n) v → ℂ) →ₗ[ℂ] (AutomorphicComparison.GLv (Fin n) v → X)}
    (hT : SymplecticTransfer.NzMap (Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)) (SetLike.coe I) T) : AutomorphicRepresentationsGL.Lc.Emb I ρ := by
  have ⟨W₀, h₀, ne⟩ : ∃ W ∈ AutomorphicRepresentationsGL.Wh ρ ψ, T W ≠ 0 := by
    by_contra c
    push Not at c
    obtain ⟨W, hW, ne⟩ := hT.2.2
    exact ne ((Submodule.span_le (p := LinearMap.ker T)).2 (fun w hw => c w hw) hW)
  obtain ⟨Λ, hΛ, y₀, rfl⟩ := h₀
  let A : ρ.Y →ₗ[ℂ] (AutomorphicComparison.GLv (Fin n) v → ℂ) :=
    { toFun := fun y g => Λ (ρ.π g y)
      map_add' := fun a b => funext fun g => by simp
      map_smul' := fun c a => funext fun g => by simp }
  have mA : ∀ y, A y ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ) := fun y => Submodule.subset_span ⟨Λ, hΛ, y, rfl⟩
  have eA : ∀ h y, A (ρ.π h y) = SymplecticTransfer.rt h (A y) := fun h y => funext fun a => by
    show Λ (ρ.π a (ρ.π h y)) = Λ (ρ.π (a * h) y)
    rw [map_mul]; rfl
  have eU : ∀ h y, (T ∘ₗ A) (ρ.π h y) = SymplecticTransfer.rt h ((T ∘ₗ A) y) := fun h y => by
    show T (A _) = SymplecticTransfer.rt h (T (A y))
    rw [eA, hT.2.1 h _ (mA y)]
  refine ⟨T ∘ₗ A, ?_, fun y => hT.1 _ (mA y), eU⟩
  have inv : ∀ h, ∀ ξ ∈ LinearMap.ker (T ∘ₗ A), ρ.π h ξ ∈ LinearMap.ker (T ∘ₗ A) := fun h ξ hξ => by
    rw [LinearMap.mem_ker, eU, LinearMap.mem_ker.1 hξ, SymplecticTransfer.rightTranslate_zero]
  rcases g.2.2 _ inv with e | e
  · exact LinearMap.ker_eq_bot.1 e
  · exact (ne (LinearMap.mem_ker.1 (e ▸ Submodule.mem_top : y₀ ∈ LinearMap.ker (T ∘ₗ A)))).elim

variable {k : Fld} [NumberField k]
theorem cl_blk {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (π : Cusp k (Fin m)) (v : AutomorphicTensorProduct.Pl k) (z : ℂ) (e : ι ≃ Fin m) :
    cl (x := ptV k v) ((reidx e (π.loc v)).tw z) = localComponentClass (π.twAbs z) v := by
  have g : (π.loc v).Good := (LocalCoefficients.locF_holds k m π v).1.1
  have g' : ((π.loc v).tw z).Good := AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) g z
  have a : AutomorphicRepresentationsGL.IsIsomorphicRep ((π.loc v).tw z) ((π.twAbs z).loc v) :=
    (LocalCoefficients.locF_holds k m (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds k m π v).2.2.2.2.1 z)
  have b := AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_twist_iso (x := ptV k v) e (π.loc v) z
  have g2 : (reidx e ((π.loc v).tw z)).Good := AutomorphicRepresentationsGL.Lc.good_reidx e g'
  exact (LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso (x := ptV k v) g2 b).symm.trans ((LocalHarmonicAnalysis.LinkedSegments.class_reindex (x := ptV k v) e g').trans
    (LocalHarmonicAnalysis.LinkedSegments.cl_eq_of_rIso (x := ptV k v) g' a))
end Xc

open Xc in
theorem classe : BaseChangeAndInduction.Cp.ClassE := by
  intro k _ D hC
  obtain ⟨l, ρ, z, -, hT⟩ := hC
  have pos : ∀ i, 0 < l.m i := fun i => by
    have := Fintype.card_congr (l.e i).toEquiv
    rw [Fintype.card_fin] at this
    rw [← this]; exact Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B l.β i)
  let A : Isob k := (Finset.univ.val : Multiset (Fin l.β.r)).map fun i => cf ((ρ i).twAbs (z i)) (pos i)
  refine ⟨A, ?_, fun v hv => ?_⟩
  · have : rank A = ∑ i, l.m i := by
      simp only [rank, A, Multiset.map_map]; rfl
    exact this.trans ((Finset.sum_congr rfl fun i _ => by
      have := Fintype.card_congr (l.e i).toEquiv
      rw [Fintype.card_fin] at this; exact this.symm).trans (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card l.β))
  obtain ⟨T, hT⟩ := hT ⟨v, hv⟩
  have sp := BaseChangeAndInduction.LocalWhittakerBounds₃.rho_spec D.φ hv
  have emb : AutomorphicRepresentationsGL.Lc.Emb (l.I ρ z v) (rho D.φ v) := emb_nz sp.1 hT
  let π' : ∀ i, AutomorphicComparison.Rp (AutomorphicComparison.GLv (l.β.B i) v) := fun i => reidx (l.e i).toEquiv ((ρ i).loc v)
  have dat : Dat (x := ptV k v) l.β (fun i => (π' i).tw (z i)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_reidx _ (LocalCoefficients.locF_holds k _ (ρ i) v).1.1) _,
      congrArg List.ofFn (funext fun i => cl_blk (ρ i) v (z i) _)⟩
  have e0 : AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0 = l.I ρ z v := AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := ptV k v) π' z
  have emb' : AutomorphicRepresentationsGL.Lc.Emb (AutomorphicComparison.ParabolicInducedSpace l.β (fun i => (π' i).tw (z i)) 0) (rho D.φ v) := by rw [e0]; exact emb
  have el : ClassEmbedsInProduct (x := ptV k v) (cl (x := ptV k v) (rho D.φ v)) (List.ofFn fun i => localComponentClass ((ρ i).twAbs (z i)) v) :=
    ⟨2, rho D.φ v, l.β, _, sp.1, rfl, dat, emb'⟩
  have hs := (LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.sq el).supp
  have hI : isobaricSupport A v = (D.φ.D v).bind supp := by
    rw [← sp.2.2, hs, List.map_ofFn, List.sum_ofFn]
    simp only [isobaricSupport, A, Multiset.bind, Multiset.map_map]; rfl
  refine ⟨hI, fun u π hπ => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
  have e1 : (D.φ.D v).bind supp = D.φ.D v := by
    have : ∀ a ∈ D.φ.D v, supp a = {a} := fun a ha => by
      obtain ⟨w, rfl⟩ := u a ha
      exact LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont w))
    rw [Multiset.bind_congr this, Multiset.bind_singleton, Multiset.map_id']
  obtain ⟨y, y0, hy⟩ := AutomorphicTensorProduct.sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) (D.φ.gen v hv).1 (D.loc v hv).1 u sp.1 (le_of_eq (sp.2.2.trans e1))
  obtain ⟨U, iU, mU, eU⟩ := emb
  have s := UnitaryConverseTheorem.ind_unr (mU y) (fun h => y0 (iU (h.trans (map_zero U).symm))) (fun κ hκ => (eU κ y).symm.trans (congrArg U (hy κ hκ))) i
  exact AutomorphicTensorProduct.Sl.sph_abs (z i) ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).1 s)
end AutomorphicTensorProduct
