import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Parameters.LimitCharacters
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.Par
open Filter Topology Polynomial
open Fam hiding Generic decompositionEmbedding₂
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {B : Base p} {W : Basic} {d : ℕ} {α : Fin d → ℂ_[p]ˣ}

variable {ϰ : Kˣ →* ℂ_[p]ˣ}

variable [IsIso B] {L : LimitField p} [B.Over L.toSubgroup] {π : ℕ → Z.Form} {S₀ : Set (Place p)} {O : Coef p} {e : B.PrimesAboveP L → ℕ → GQ}

theorem exists_chars (h : IsLim B W L π S₀ O) (gen : Fam.Generic B W L π 1) (he : IsEmbSeq e) (v : B.PrimesAboveP L) :
    ∃ (i : Fin W.N) (η : Fin W.N → v.Kˣ →* ℂ_[p]ˣ) (η' : ℕ → Fin W.N → v.Kˣ →* ℂ_[p]ˣ), Generic η ∧ (∀ m, ∀ j ≠ i, Unram (η' m j)) ∧
      (∀ j u, Tendsto (η' · j u) NatHyperfilter (𝓝 (η j u))) ∧ ∀ᶠ m in NatHyperfilter, IsPar B (π m) (e v m) (η' m) := by
  obtain ⟨d, α, deg, lim, ap, c⟩ := gen _ (ofSeq_mem (B := B) (e v))
  replace ap : Apart α := fun i j n => by simpa using ap n
  obtain ⟨β, t, hH⟩ := exists_roots deg lim ap.injective (h.basic.mono fun _ b => b.coeff_zero _)
  obtain rfl | ⟨c, g, hg, ne⟩ := c
  · refine ⟨⟨0, Nat.succ_pos _⟩, _, fun m j => unr _ (β m j), ap.generic, fun _ _ _ => unram_unr _, fun j u => (t j).zpow _, ?_⟩
    filter_upwards [he.eventually_decompositionEmbedding_mem_iff h.field, h.basic, hH] with m a b c using isPar_unr (a v) b c
  have r : ¬ Unram (B.comp v.emb (cen B L π)).toMonoidHom := fun un => ne <| by
    simp only [place_eq, Hecke.ofSeq_inducedPlace] at hg
    obtain ⟨s, hs⟩ := B.mem_D.1 (Place.I_le_D _ hg)
    obtain ⟨y, hy⟩ : ∃ y : L.toSubgroup, B.dec v.emb s = (y * g * y⁻¹).1 := ⟨⟨_, he v⟩, by simp [← hs, B.dec_apply, mul_assoc]⟩
    have m : s ∈ v.K.fixingSubgroup := (B.fixingSubgroup_fld L _).ge (show B.dec v.emb s ∈ L.toSubgroup from hy ▸ Subtype.prop _)
    obtain ⟨u, a⟩ := ClassFieldTheory₃.exists_artin_eq (s := ⟨s, m⟩) (B.dec_mem_I.1 (hs ▸ hg))
    have n := (ClassFieldTheory₃.hasDeg_iff a 0).1 (B.dec_mem_I.1 (hs ▸ hg))
    rw [pow_zero, pow_eq_one_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne'] at n
    have : cen B L π (B.loc L v.emb ⟨s, m⟩) = 1 := (ClassFieldTheory₃.onUnits_eq ((cen B L π).comp (B.loc L v.emb)) a).symm.trans (un u n)
    simpa [show B.loc L v.emb ⟨s, m⟩ = _ from Subtype.ext hy] using this
  rw [← c]
  refine ⟨0, _, fun m => ram (β m) (B.comp v.emb (cen B L π)).toMonoidHom, ap.generic_ram r, fun _ => unram_ram,
    Fin.cases (fun u => ((tendsto_finset_prod .univ fun j _ => t j).zpow (ord u)).const_div' _) fun j u => (t j).zpow _, ?_⟩
  obtain ⟨ω, l, cc⟩ := h.cen_spec
  filter_upwards [ap.eventually t, cc, eventually_comp he l h.isFix_cen.fin v, hH] with m a cc k
  exact a.isPar_ram r (smooth_cen h _) cc fun u => k _

end ArtinSoluble.L.Multivectors.Par
