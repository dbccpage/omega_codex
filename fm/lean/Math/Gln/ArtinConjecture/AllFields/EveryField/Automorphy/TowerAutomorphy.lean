import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Statement
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Level
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DatumExtension
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.ApproximateFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Newton
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.Versal
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.FullLevel
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.OrderLifting
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] 

theorem mid (I : Input p) : AutomorphyBeforeDescent p := by
  classical
  obtain ⟨Φ, crit, sup⟩ := I
  intro D T T' w₁ V r 𝒦 _ a1 hp G hw path fit
  have hN : ¬ p ∣ 2 * D.b + 1 := fun h => hp.ne ((Nat.prime_dvd_prime_iff_eq Fact.out D.prime).1 h)
  have ΓK {g} (h : g ∈ D.Γ) : g ∈ D.K.G := D.mem_K g h.1 (by rw [show eps p g = 1 from h.2]; simp)
  obtain ⟨E, _, hE⟩ := fit.rep.finite
  obtain ⟨ρ, eρ⟩ : ∃ ρ : 𝔾 p → Mat (2 * D.b) (IntegerSubring₂ E), ∀ g ∈ D.K.G, (ρ g).map Subtype.val = r g := by
    obtain ⟨ρ, -, e⟩ := fit.rep.int hE
    exact ⟨fun g => if h : g ∈ D.K.G then ρ ⟨g, h⟩ else 1, fun g h => by simp only [dif_pos h, e]⟩
  have inj : Function.Injective fun m : Mat (2 * D.b) (IntegerSubring₂ E) => m.map Subtype.val := Matrix.map_injective Subtype.val_injective
  have im {s : Set _} (h : s ⊆ D.Γ) : (·.map Subtype.val) '' (ρ '' s) = r '' s := by
    rw [Set.image_image]; exact Set.image_congr fun g m => eρ g (ΓK (h m))
  have ok {D'} (f : Further D T T' D') : IsLift (fun g : D'.K.G => ρ g) ∧ (∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D'.K.G, ρ g = 1) ∧ ρ '' D'.Γ = ρ '' D.Γ := by
    have e := f.image G (r := r) (fun g a h b => fit.rep.mul ⟨g, a⟩ ⟨h, b⟩) (isClosed_eq fit.rep.cont continuous_const) fit.unr
    obtain ⟨F', h, s, rfl⟩ := f
    obtain ⟨ρ', l, e'⟩ := (fit.extend G h s).rep.int fun g => hE ⟨g, g.2.1⟩
    refine ⟨?_, fun w a g b => inj ?_, inj.image_injective ?_⟩
    · rwa [show ρ' = fun g => ρ g.1 from funext fun g => inj ((e' g).trans (eρ g g.2.1).symm)] at l
    · exact (eρ g b.2.1).trans ((fit.unr w a g ⟨b.1, b.2.1⟩).trans (Matrix.map_one _ rfl rfl).symm)
    · rw [im le_rfl, im fun g m => ⟨m.1.1, m.2⟩, e]
  obtain ⟨ν, hν⟩ := exists_index (s := ρ '' D.Γ) (by rw [im le_rfl, fit.span])
  obtain ⟨j, hj, newton⟩ := exists_newton E hN ν
  obtain ⟨D₁, f₁, y, hy, ind, ap⟩ := exists_indep_and_apart G hN (Fin ((2 * D.b + 1) ^ 2 + 1)) (j := j + 1) (by omega) (ok (.refl D)).1 (ok (.refl D)).2.1
  obtain ⟨D₂, f₂, link⟩ := exists_links (f₁.guards G) (ok f₁).1 (ok f₁).2.1 hy
  have c₂ : D₂.toConst = D.toConst := by obtain ⟨_, _, _, rfl⟩ := f₁.trans f₂; rfl
  obtain ⟨D₃, f₃, A, cr⟩ := crit D₂ T T' (c₂ ▸ a1) (c₂ ▸ hp) ((f₁.trans f₂).guards G)
  have le : D₃.K.G ≤ D₂.K.G := by obtain ⟨_, _, _, rfl⟩ := f₃; exact fun _ h => h.1
  have f := f₁.trans (f₂.trans f₃)
  obtain ⟨hy, ind⟩ := (f₂.trans f₃).hubs (f₁.guards G) (by omega) hy ind
  obtain ⟨S₀, full⟩ := (Filter.frequently_map.1 (cr.and_eventually (eventually_full A (2 * D.b)))).exists
  choose y' hy' ey using fun i => exists_coeff_congruent_of_fullLevel hN S₀ full.2 hj (hy i)
  have ind' : Indep D₃ y' := fun X t => let ⟨g, m, e⟩ := ind X t
    ⟨g, m, fun i => (ey i g ⟨D₃.galois.le m.1, D₃.L₀_le_E m.1⟩ 1 hj).trans (e i)⟩
  have near i : ∀ᶠ S in far A, Near S (y' i) (.of fun g => (ρ g).map Subtype.val) := by
    obtain ⟨x, l⟩ := link i
    refine newton D₃ A S₀ ρ _ x (ok f).1 (ok f).2.1 ((ok f).2.2 ▸ hν) (hy' i) (fun X t => let ⟨g, m, o, e⟩ := ap D₃ (f₂.trans f₃) i X t
      ⟨g, m, o, (ey i g ⟨D₃.galois.le m.1, D₃.L₀_le_E m.1⟩ 1 hj).trans e⟩) ⟨l.cont.comp_continuous (continuous_inclusion le),
      fun g a h b => l.mul g (le a) h (le b), fun w a g b => l.unr w a g ⟨b.1, le b.2⟩, fun g a => l.left g (le a), fun g a u k m h => ?_,
      fun w a => (l.frame w a).imp fun e h => ⟨h.1, fun g b => h.2 g ⟨b.1, le b.2⟩⟩⟩
    rw [show PowerSeries.coeff m (y' i g u k) = _ from congrFun₂ (ey i g (D₃.K_le_k a) m h) u k]
    exact l.right g (le a) u k m h
  obtain ⟨S, ⟨cr, full, ⟨E₀, Ψ, _, cl, cs⟩, H⟩, l⟩ := ((Filter.frequently_map.1 (cr.and_eventually ((eventually_full A (2 * D.b)).and
    ((sup D₃ A w₁ hw).and (Filter.eventually_all.2 fun i => (near i).and (eventually_versal hN S₀ (by omega) (hy' i))))))).and_eventually
    (Filter.eventually_ge_atTop S₀)).exists
  refine ⟨D₃, f, ?_⟩
  obtain ⟨F', h, s, rfl⟩ := f
  obtain ⟨Y, ⟨U⟩, cV⟩ := (fit.extend G h s).deep
  obtain ⟨E₁, U, z, _, cr⟩ := cr Y 𝒦 U
  obtain ⟨i, nz⟩ := near_of_par hN l full (by omega) hy' ind' cr.par
  refine aut_of_near (D := D.extend h) path (fit.extend G h s) (cV U) (H i).2 nz ?_ cr cl cs
  convert (H i).1 using 1
  exact Sol.ext (funext fun g => (eρ g g.2.1).symm) rfl rfl (funext₂ fun _ g => (eρ g.1 g.1.2.1).symm)

end ArtinAllFields.EF.EveryFieldAutomorphy
