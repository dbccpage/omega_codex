import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ProductCount
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

variable {k : Fld} [NumberField k] [IsCMField k]

def UnramifiedTwistEquivalentAt (Tw : Tower2 k) (e : ℕ) (w : RamanujanSelberg.Pl k) (t t' : Tw.Dat) : Prop :=
  ∀ (f f' : RamanujanSelberg.Form k) (hf : f.n = Tw.N) (hf' : f'.n = Tw.N), Tw.Member e t f → Tw.Member e t' f' →
    ∀ σ σ', ArtinGalois.Aut.Loc w f.φ σ → ArtinGalois.Aut.Loc w f'.φ σ' →
      ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (hf ▸ σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N) (hf' ▸ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N)

theorem rw_refl (tr : Tree) {Tw : Tower2 k} {e : ℕ} (w : RamanujanSelberg.Pl k) {t : Tw.Dat} : UnramifiedTwistEquivalentAt Tw e w t t :=
  fun f f' hf hf' hm hm' σ σ' l l' => unrTw_of_iso (key_iso tr hm hm' hf hf' w σ σ' l l')

theorem rw_symm {Tw : Tower2 k} {e : ℕ} {w : RamanujanSelberg.Pl k} {t t' : Tw.Dat} (h : UnramifiedTwistEquivalentAt Tw e w t t') : UnramifiedTwistEquivalentAt Tw e w t' t :=
  fun f f' hf hf' hm hm' σ σ' l l' => unrTw_symm (h f' f hf' hf hm' hm σ' σ l' l)

theorem rw_trans (tr : Tree) {Tw : Tower2 k} {e : ℕ} {w : RamanujanSelberg.Pl k} {t t' t'' : Tw.Dat} (ht' : t' ∈ Tw.Floor e)
    (h : UnramifiedTwistEquivalentAt Tw e w t t') (h' : UnramifiedTwistEquivalentAt Tw e w t' t'') : UnramifiedTwistEquivalentAt Tw e w t t'' := by
  intro f f'' hf hf'' hm hm'' σ σ'' l l''
  obtain ⟨f1, hm1⟩ := ht'
  obtain ⟨σ1, l1⟩ := comp_ex tr f1 (member_sph hm1) w
  exact unrTw_trans (h f f1 hf (member_n hm1) hm hm1 σ σ1 l l1) (h' f1 f'' (member_n hm1) hf'' hm1 hm'' σ1 σ'' l1 l'')

theorem twAt_of (tr : Tree) {Tw : Tower2 k} {e : ℕ} {H : Finset (RamanujanSelberg.Pl k)} {t t' : Tw.Dat} (ht : t ∈ Tw.Floor e)
    (ht' : t' ∈ Tw.Floor e) (h : ∀ w ∈ H, UnramifiedTwistEquivalentAt Tw e w t t') : ArtinGalois.AutomorphicHeckeAnalysis.TwAt Tw H e t t' := by
  obtain ⟨f, hm⟩ := ht
  obtain ⟨f', hm'⟩ := ht'
  refine ⟨f, f', member_n hm, member_n hm', hm, hm', fun w hw => ?_⟩
  obtain ⟨σ, l⟩ := comp_ex tr f (member_sph hm) w
  obtain ⟨σ', l'⟩ := comp_ex tr f' (member_sph hm') w
  exact ⟨σ, σ', l, l', h w hw f f' _ _ hm hm' σ σ' l l'⟩

theorem loc_count (pr : ArtinGalois.AutomorphicHeckeAnalysis.FamilyCountHypotheses) (h4 : ArtinGalois.AutomorphicHeckeAnalysis.CompEllP) (hk : BaseField k) {Tw : Tower2 k} {e : ℕ}
    {w : RamanujanSelberg.Pl k} (hw : w ∈ Tw.Sd) {C : ℝ}
    (hC : ∀ (m : ℕ) (σ : Fin m → LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N), (∀ i, ArtinGalois.EllipticPrimeRank.Ell e (σ i) ∧ ∃ ω, (σ i).IsCentralCharacter ω) →
      (∀ i j, ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (σ i) (σ j) → i = j) → (m : ℝ) ≤ C * ((LocalCorrespondence.lf w).q : ℝ) ^ (e * Tw.N))
    (v : Finset Tw.Dat) (hv : (↑v : Set Tw.Dat) ⊆ Tw.Floor e) (hp : ∀ a ∈ v, ∀ b ∈ v, UnramifiedTwistEquivalentAt Tw e w a b → a = b) :
    (v.card : ℝ) ≤ C * (RamanujanSelberg.q w) ^ (e * Tw.N) := by
  have tr := tree_of_prem pr
  let g : Fin v.card ≃ v := v.equivFin.symm
  have hfl : ∀ i, ∃ f, Tw.Member e (g i).1 f := fun i => hv (g i).2
  let mem : Fin v.card → RamanujanSelberg.Form k := fun i => (hfl i).choose
  have hmem : ∀ i, Tw.Member e (g i).1 (mem i) := fun i => (hfl i).choose_spec
  have hc : ∀ i, ∃ σ, ArtinGalois.Aut.Loc w (mem i).φ σ := fun i => comp_ex tr (mem i) (member_sph (hmem i)) w
  let cp : ∀ i, LocalCorrespondence.Irr (LocalCorrespondence.lf w) (mem i).n := fun i => (hc i).choose
  have hcp : ∀ i, ArtinGalois.Aut.Loc w (mem i).φ (cp i) := fun i => (hc i).choose_spec
  let σ : Fin v.card → LocalCorrespondence.Irr (LocalCorrespondence.lf w) Tw.N := fun i => member_n (hmem i) ▸ cp i
  have h1 : ∀ i, ArtinGalois.EllipticPrimeRank.Ell e (σ i) ∧ ∃ ω, (σ i).IsCentralCharacter ω := fun i =>
    h4 pr k hk Tw e (g i).1 (mem i) (member_n (hmem i)) (hmem i) w hw (cp i) (hcp i)
  have h2 : ∀ i j, ArtinGalois.AutomorphicHeckeAnalysis.UnrTw (σ i) (σ j) → i = j := by
    intro i j hij
    have : UnramifiedTwistEquivalentAt Tw e w (g i).1 (g j).1 := by
      intro f f' hf hf' hm hm' τ τ' l l'
      exact unrTw_trans (unrTw_of_iso (key_iso tr hm (hmem i) hf (member_n (hmem i)) w τ (cp i) l (hcp i)))
        (unrTw_trans hij (unrTw_of_iso (key_iso tr (hmem j) hm' (member_n (hmem j)) hf' w (cp j) τ' (hcp j) l')))
    have := hp _ (g i).2 _ (g j).2 this
    exact g.injective (Subtype.ext this)
  have := hC v.card σ h1 h2
  have hq : ((LocalCorrespondence.lf w).q : ℝ) = RamanujanSelberg.q w := rfl
  rwa [hq] at this

end ArtinGaloisProofs.FamilyCount
