import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.RestrictionInduction
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.WeilDeligneSatakeParameters
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree

set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField LocalCorrespondence LocalCorrespondence.LF
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.WeilDeligneProjectionFormula
open ArtinGalois.Par

theorem im_ex (hS : LocalCorrespondence.LocalDataNonempty) : ∀ (x y : LF) (e : Ext x y) (w' : y.W), ∃ w, e.Im w' w :=
  fun x y e w' => (hS.2.1 x y e w').exists

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ext_at (hS : LocalCorrespondence.LocalDataNonempty) (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (h : w.under (𝓞 F) = v) :
    ∃ e : Ext (lf v) (lf w), e.Over := by
  subst h; exact hS.2.2 F K w

theorem res_at {φ : Fam F} {φ' : Fam K} (h : Res φ φ') (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F) (hv : w.under (𝓞 F) = v)
    (e : Ext (lf v) (lf w)) (he : e.Over) : IsRestrictionIsomorphic e (φ.fin v) (φ'.fin w) := by
  subst hv
  obtain ⟨hn, hf, -⟩ := h
  exact restriction_matrices_of_isRes hn (hf w e he)

theorem change {m n : ℕ} (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) m) {v : RamanujanSelberg.Pl F} (U : WD (lf v) n) {ι : Type} [Fintype ι]
    (w : ι ≃ {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}) {e e' : ∀ i, Ext (lf v) (lf (w i).1)} (he : ∀ i, (e i).Over)
    (he' : ∀ i, (e' i).Over) (h : WD.IsInd e' (fun i => V (w i).1) U) : WD.IsInd e (fun i => V (w i).1) U := by
  obtain ⟨f, k, _, _, hh, s, σ, c⟩ := AutomorphicRepComparison.Mod.ext_model F K
  have _ : Fintype {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v} := Fintype.ofEquiv ι w
  obtain ⟨φ, hd, hφ⟩ := ArtinGaloisProofs.InducedSatakeParameters.ex_par σ V
  obtain ⟨U', hU'⟩ := (ArtinGaloisProofs.InducedSatakeParameters.gex f F s v _).1 (AutomorphicRepresentationsGL.indFin hh φ (AutomorphicRepresentationsGL.plE s v)) rfl
  have main : ∀ d : ∀ i, Ext (lf v) (lf (w i).1), (∀ i, (d i).Over) → WD.IsInd d (fun i => V (w i).1) U' := by
    intro d hd'
    let E := Equiv.piCongrLeft (fun s => Ext (lf v) (lf s.1)) w d
    have hE : ∀ i, E (w i) = d i := fun i => Equiv.piCongrLeft_apply_apply (fun s => Ext (lf v) (lf s.1)) w d i
    have hE' : ∀ s, (E s).Over := fun s => by
      obtain ⟨i, rfl⟩ := w.surjective s
      rw [hE]; exact hd' i
    have hI := ArtinGaloisProofs.InducedSatakeParameters.gInd_holds f k F K hh s σ c φ v E m _ (fun w => V w.1) U' (fun w => ⟨hE' w, hφ w.1⟩) hU'
    have hR := ind_reindex w hI
    rwa [show (fun i => E (w i)) = d from funext hE] at hR
  obtain rfl : n = SymmetricPowerDeduction.Loc.parameterDim (AutomorphicRepresentationsGL.indFin hh φ (AutomorphicRepresentationsGL.plE s v)) := h.1.trans (main e' he').1.symm
  exact ind_iso (main e he)
    (WeilDeligneDictionary.induction_unique_of_operations WeilDeligneDictionary.ops (lf v) _ _ e' m _ _ _ U' U (fun i => ⟨1, by simp, fun z => by simp⟩) (main e' he') h)

theorem move {m n : ℕ} (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) m) {v : RamanujanSelberg.Pl F} (U : WD (lf v) n) {ι P : Type} [Fintype ι]
    [Fintype P] (pl : P → RamanujanSelberg.Pl K) {d : ∀ p, Ext (lf v) (lf (pl p))} (hd : ∀ p, (d p).Over)
    (h : WD.IsInd d (fun p => V (pl p)) U) (τ : ι ≃ P) (g : ι → RamanujanSelberg.Pl K) (hg : (fun i => pl (τ i)) = g) :
    ∃ e' : ∀ i, Ext (lf v) (lf (g i)), (∀ i, (e' i).Over) ∧ WD.IsInd e' (fun i => V (g i)) U := by
  subst hg
  exact ⟨fun i => d (τ i), fun i => hd (τ i), ind_reindex τ h⟩

end

section tower
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]

omit [NumberField F] [NumberField K] [NumberField M] in
theorem under_two (x : RamanujanSelberg.Pl M) : (x.under (𝓞 K)).under (𝓞 F) = x.under (𝓞 F) := by
  have : IsScalarTower (𝓞 F) (𝓞 K) (𝓞 M) :=
    IsScalarTower.of_algebraMap_eq fun a => RingOfIntegers.ext (IsScalarTower.algebraMap_apply F K M a)
  apply IsDedekindDomain.HeightOneSpectrum.ext
  exact Ideal.under_under x.asIdeal

theorem comp_over {v : RamanujanSelberg.Pl F} {u : RamanujanSelberg.Pl K} {x : RamanujanSelberg.Pl M} {e0 : Ext (lf v) (lf u)} {e1 : Ext (lf u) (lf x)}
    (h0 : e0.Over) (h1 : e1.Over) : (comp e0 e1).Over := fun a => by
  show e1.f (e0.f _) = _
  rw [h0 a, IsScalarTower.algebraMap_apply F K M]
  exact h1 _

theorem res_fin (hS : LocalCorrespondence.LocalDataNonempty) {φ : Fam F} {ψ : Fam K} {η : Fam M} (h0 : Res φ ψ) (h1 : Res ψ η) (x : RamanujanSelberg.Pl M)
    (e : Ext (lf (x.under (𝓞 F))) (lf x)) (he : e.Over) : IsRestrictionIsomorphic e (φ.fin (x.under (𝓞 F))) (η.fin x) := by
  obtain ⟨g0, hg0⟩ := ext_at hS (x.under (𝓞 K)) (x.under (𝓞 F)) (under_two x)
  obtain ⟨e1, he1⟩ := ext_at hS x (x.under (𝓞 K)) rfl
  have hf : ∀ a, e1.f (g0.f a) = e.f a := fun a => congrFun (ArtinGaloisProofs.e_deg.eq_on (f := fun a => e1.f (g0.f a))
    (e1.cont.comp g0.cont) e.cont fun b => (comp_over hg0 he1 b).trans (he b).symm) a
  let e0 : Ext (lf (x.under (𝓞 F))) (lf (x.under (𝓞 K))) :=
    { f := g0.f
      cont := g0.cont
      b := e.b.trans e1.b.symm
      comm := fun a => e1.b.injective <| by
        rw [e1.comm, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, e.comm, hf] }
  have he0 : e0.Over := hg0
  refine restriction_matrices_trans (fun w' w hw => ?_) (res_at h0 _ _ (under_two x) e0 he0) (res_at h1 x _ rfl e1 he1)
  exact lift_im (fun a => (e1.b.apply_symm_apply _).symm) (im_ex hS _ _ e1) hw

def fibTwo (v : RamanujanSelberg.Pl F) : (Σ u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}, {x : RamanujanSelberg.Pl M // x.under (𝓞 K) = u.1}) ≃
    {x : RamanujanSelberg.Pl M // x.under (𝓞 F) = v} where
  toFun p := ⟨p.2.1, by rw [← under_two (K := K) p.2.1, p.2.2, p.1.2]⟩
  invFun x := ⟨⟨x.1.under (𝓞 K), (under_two x.1).trans x.2⟩, x.1, rfl⟩
  left_inv := by rintro ⟨⟨u, hu⟩, x, hx⟩; cases hx; rfl
  right_inv x := rfl

set_option maxHeartbeats 800000 in
theorem ind_fin (hS : LocalCorrespondence.LocalDataNonempty) {φ : Fam F} {ψ : Fam K} {η : Fam M} (h1 : Ind η ψ) (h0 : Ind ψ φ) (v : RamanujanSelberg.Pl F)
    {ι : Type} [Fintype ι] (w : ι ≃ {x : RamanujanSelberg.Pl M // x.under (𝓞 F) = v})
    (e : ∀ i, Ext (lf v) (lf (w i).1)) (he : ∀ i, (e i).Over) :
    WD.IsInd e (fun i => η.fin (w i).1) (φ.fin v) := by
  have _ : Fintype {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} := (AutomorphicRepComparison.SatakeInductionRestriction.fib_finite v).fintype
  have _ : ∀ u : RamanujanSelberg.Pl K, Fintype {x : RamanujanSelberg.Pl M // x.under (𝓞 K) = u} := fun u => (AutomorphicRepComparison.SatakeInductionRestriction.fib_finite u).fintype
  choose e0 he0 using fun u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} => ext_at hS u.1 v u.2
  choose e1 he1 using fun (u : RamanujanSelberg.Pl K) (x : {x : RamanujanSelberg.Pl M // x.under (𝓞 K) = u}) => ext_at hS x.1 u x.2
  have H := ind_trans (im_ex hS) (h0.1 v _ (Equiv.refl _) e0 he0) fun u => h1.1 u.1 _ (Equiv.refl _) (e1 u.1) (he1 u.1)
  have hp : (fun i => ((w.trans (fibTwo (K := K) v).symm) i).2.1) = fun i => (w i).1 := funext fun i =>
    congrArg Subtype.val ((fibTwo (K := K) v).apply_symm_apply (w i))
  have H' : WD.IsInd (fun p : Σ u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}, {x : RamanujanSelberg.Pl M // x.under (𝓞 K) = u.1} =>
      comp (e0 p.1) (e1 p.1.1 p.2)) (fun p => η.fin p.2.1) (φ.fin v) := by
    exact H
  let P := Σ u : {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v}, {x : RamanujanSelberg.Pl M // x.under (𝓞 K) = u.1}
  let d : ∀ p : P, Ext (lf v) (lf p.2.1) := fun p => comp (e0 p.1) (e1 p.1.1 p.2)
  have hd : ∀ p, (d p).Over := fun p => comp_over (he0 p.1) (he1 p.1.1 p.2)
  obtain ⟨d', hd', hI⟩ := move (F := F) (K := M) (P := P) η.fin (φ.fin v) (fun p : P => p.2.1) (d := d) hd H'
    (w.trans (fibTwo (K := K) v).symm) (fun i => (w i).1) hp
  exact change η.fin (φ.fin v) w he hd' hI

end tower
end ArtinGaloisProofs.WeilDeligneProjectionFormula
end
