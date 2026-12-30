import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraicity
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.HasseInvariants.Main
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Main
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node}

theorem exists_moduli (G : Chevalley C n) (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) (all : ∀ s, s ∈ w) (two : 2 ≤ w.length) {a : C.Node → ℕ} (pos : ∀ s, 0 < a s) :
    ∃ Q N, ∀ (𝔊 : Ground) [RamanujanBound.Formal.IsLocallyFinite 𝔊.k 𝔊.p] (𝔖 : Setup G 𝔊 w), Q ≤ 𝔊.q → N ≤ 𝔖.radius →
      ∀ (c : ℕ) (S : Fin (w.length + 1) → System 𝔖), 0 < c → Embeds S → (∀ j, (S j).weight = c • hodgeWeight 𝔊 w a j) →
        (∀ l : Fin w.length, Matches 𝔖 l (S l.castSucc).weight (S l.succ).weight) →
          ∃ (E : Embedding 𝔖) (M : E.Moduli), (∀ j, ∃ s, E.sys s = S j) ∧ M.cover₂.Lefschetz := by
  obtain ⟨⟨Q, flag⟩, ⟨Q', moduli⟩, N, surfaces⟩ := And.intro (exists_hasFlag G w pos) (And.intro (nonempty_moduli G all) (exists_surfaces G w rank))
  refine ⟨Q + Q', N, fun 𝔊 _ 𝔖 large roomy c S pc embeds weight same => ?_⟩
  obtain ⟨E, sub, flag⟩ := flag 𝔊 𝔖 (by omega) c S pc embeds weight same
  obtain ⟨M⟩ := moduli 𝔊 𝔖 E (by omega)
  obtain ⟨d, e⟩ := Nat.le.dest two
  obtain ⟨H, ample, ⟨F⟩⟩ := flag.exists_flag M.toModel (surfaces 𝔊 𝔖 roomy) e (I := M.I₂) fun x =>
    ⟨fun ⟨m, max⟩ => (M.exists_pt (M.I_le.trans m) max).imp fun z (e : (M.germ z).pt = x) => ⟨M.pt_mem_zeros₂.1 (e ▸ m), e⟩,
      fun ⟨z, h, e⟩ => e ▸ ⟨M.pt_mem_zeros₂.2 h, RamanujanBound.Variety.Coords.isMax_pt _⟩⟩
  exact ⟨E, M, sub, F.lefschetz (C := M.cover₂) 𝔊.p ample (fun x m => M.smooth x (M.I_le.trans m)) (M.weak_lefschetz_second_ideal all) (M.dim_eq.trans e.symm) fun _ => M.dim_le_two⟩

end ArthurParameters.Carrier
