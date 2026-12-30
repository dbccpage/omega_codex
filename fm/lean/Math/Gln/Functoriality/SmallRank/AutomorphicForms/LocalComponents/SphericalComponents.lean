import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.CuspFormLocalComponents₂
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass ClassSubquotientOfProduct)
variable {x : Pt} {n : ℕ}
theorem cl_triv {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = 1) :
    cl (x := x) (triv (GLv ι x.v)) = ch 1 := by
  have e : cl (x := x) (triv (GLv ι x.v)) = cl (triv (GLv (Fin 1) x.v)) :=
    LocalHarmonicAnalysis.LinkedSegments.cl_eq.2 ⟨Fintype.equivFinOfCardEq h |>.symm, LinearEquiv.refl ℂ _, fun _ _ => rfl⟩
  rw [e, ← tw_one (cl (triv (GLv (Fin 1) x.v))), tw_cl]; rfl
theorem cl_triv_tw {ι : Type} [Fintype ι] [DecidableEq ι] (h : Fintype.card ι = 1) (z : ℂ) :
    cl (x := x) ((triv (GLv ι x.v)).tw z) = ch (nu x z) := by
  rw [← tw_nu, cl_triv h, twist_charClass, mul_one (nu x z)]
theorem card_borel (i : Fin (borel n).r) : Fintype.card ((borel n).B i) = 1 := by
  rw [Fintype.card_eq_one_iff]
  exact ⟨⟨i, rfl⟩, fun a => Subtype.ext a.2⟩
theorem supp_borel {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {z : Fin n → ℂ}
    (h : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun _ => triv _) z) ρ) :
    supp (cl ρ) = (Finset.univ.val.map z).map fun z => ch (nu x z) := by
  replace h : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (borel n) (fun i => (AutomorphicRepresentationsGL.triv _).tw (z i)) 0) ρ := by
    have e := AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := x) (β := borel n) (fun _ => AutomorphicRepresentationsGL.triv _) z
    rw [e]; exact h
  have hq : ClassSubquotientOfProduct (cl ρ) (List.ofFn fun i : Fin n => ch (nu x (z i))) :=
    ⟨n, ρ, borel n, _, g, rfl, ⟨fun i => LocalHarmonicAnalysis.LinkedSegments.good_cl (cl_triv_tw (card_borel i) (z i)).symm (good_chr (nu_cont _)),
      congrArg List.ofFn (funext fun i => cl_triv_tw (card_borel i) (z i))⟩, h⟩
  have key : ∀ L : List (Cl x), (∀ a ∈ L, Cu a) → (L.map supp).sum = (L : Multiset (Cl x)) := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro h
      rw [List.map_cons, List.sum_cons, ih fun b hb => h b (by simp [hb]), (h a (by simp)).supp]
      simp [Multiset.singleton_add]
  rw [hq.supp, key _ (fun a ha => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact cuspidal_charClass (nu_cont _)),
    Multiset.map_map, Fin.univ_val_map]; rfl
theorem nu_pi (x : Pt) : ∃ ϖ : x.Kˣ, ∀ z, ((nu x z ϖ : ℂˣ) : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z) := by
  obtain ⟨ϖ, h⟩ := WeilDeligneTheory.E.F.ex_pi x.v
  refine ⟨ϖ, fun z => ?_⟩
  show ((WeilDeligneTheory.E.om x z ϖ : ℂˣ) : ℂ) = _
  rw [WeilDeligneTheory.E.coe_normQuasicharacter, h, AutomorphicRepresentationsGL.Lc.q_eq]; simp
theorem qPow_eq_of_charClass_eq {z z' : ℂ} (h : ch (nu x z) = ch (nu x z')) : (SymplecticTransfer.qv x.v : ℂ) ^ (-z) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z') := by
  obtain ⟨ϖ, hϖ⟩ := nu_pi x
  rw [← hϖ, ← hϖ, charClass_injective h]
theorem map_qPow_eq_of_map_charClass_eq {Z Z' : Multiset ℂ} (h : Z.map (fun z => ch (nu x z)) = Z'.map fun z => ch (nu x z)) :
    Z.map (fun z => (SymplecticTransfer.qv x.v : ℂ) ^ (-z)) = Z'.map fun z => (SymplecticTransfer.qv x.v : ℂ) ^ (-z) := by
  let g : Cl x → ℂ := fun a => if h : ∃ z, a = ch (nu x z) then (SymplecticTransfer.qv x.v : ℂ) ^ (-h.choose) else 0
  have hg : ∀ z, g (ch (nu x z)) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z) := fun z => by
    have h : ∃ z', ch (nu x z) = ch (nu x z') := ⟨z, rfl⟩
    simp only [g, dif_pos h]; exact (qPow_eq_of_charClass_eq h.choose_spec).symm
  have e := congrArg (Multiset.map g) h
  simp only [Multiset.map_map, Function.comp_def, hg] at e
  exact e
variable {k : Fld} [NumberField k]
theorem sph_clause (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (hs : (π.loc v).Sph) :
    (∃ α, HeckeM (π.loc v) α ∧ sat (π.loc v) = ms α) ∧ ∃ Z : Multiset ℂ,
      sat (π.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ supp (localComponentClass π v) = Z.map fun z => ch (nu _ z) := by
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (loc_good π v) hs
  have hsat : ∃ α', HeckeM (π.loc v) α' ∧ sat (π.loc v) = ms α' :=
    Classical.epsilon_spec (p := fun t => ∃ α, HeckeM (π.loc v) α ∧ t = ms α) ⟨_, α, hα, rfl⟩
  obtain ⟨α', hα', e⟩ := hsat
  refine ⟨⟨α', hα', e⟩, Finset.univ.val.map hα'.2.choose, ?_, supp_borel (x := ptV k v) (loc_good π v) hα'.2.choose_spec.1⟩
  rw [e, Multiset.map_map]
  exact Multiset.map_congr rfl fun a _ => hα'.2.choose_spec.2 a
end BaseChangeAndInduction.CuspFormLocalComponents₂
