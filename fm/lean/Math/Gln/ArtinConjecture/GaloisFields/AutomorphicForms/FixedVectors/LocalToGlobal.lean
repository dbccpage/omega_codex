import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.Basic
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FixedVectors.ProductSubgroups
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalToGlobalFixedVectors
open ArtinGalois.Aut

theorem isE {K : Type} [Field K] [NumberField K] {n : ℕ} : ∃ e : RamanujanSelberg.G K n ≃ₜ* RamanujanSelberg.GK K n, RamanujanSelberg.IsAdelicModelComparison e := RamanujanSelberg.exists_adelicModelComparison K n

theorem main {K : Type} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n) (φ : RamanujanSelberg.G K n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ)
    (hs : Sph φ) (σ : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (hl : ∀ w, Loc w φ (σ w))
    (V : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin n) (w.adicCompletion K)))
    (hV : ∀ w, IsCompact (V w : Set (GL (Fin n) (w.adicCompletion K))))
    (hK : ∀ᶠ w in cofinite, V w = RamanujanSelberg.KO w n) (hF : ∀ w, ArtinGalois.CohomologicalHeckeSystems.Fix (σ w) (V w) ≠ ⊥) :
    ∃ ψ ∈ SatakeSpan φ, ψ ≠ 0 ∧ ∀ u : GL (Fin n) (FiniteAdeleRing (𝓞 K) K),
      (∀ w, ∃ k ∈ V w, k.val = fun a b => (u.val a b) w) → ∀ h g : RamanujanSelberg.G K n,
        (∀ a b, (h.val a b).1 = (if a = b then 1 else 0) ∧ (h.val a b).2 = u.val a b) → ψ (g * h) = ψ g := by
  obtain ⟨π, hu, hL⟩ := RamanujanSelberg.down K ⟨n, hn, φ, hc⟩
  have hd := fun v => RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n φ π v hL
  have hy : ∀ v, ∃ y : (π.loc v).Y, y ≠ 0 ∧ ∀ k ∈ V v, (π.loc v).π k y = y := fun v => by
    obtain ⟨E, hE⟩ := ArtinGaloisProofs.FlathLocalFixedLines.loc_link hn (hl v) hL
    obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 (hF v)
    refine ⟨E x, fun e => x0 (E.injective (e.trans (map_zero E).symm)), fun k hk => ?_⟩
    exact (hE k x).symm.trans (congrArg E ((ArtinGaloisProofs.FlathLocalFixedLines.mem_fix _ _ x).1 hx k hk))
  have hG : ∀ᶠ v in cofinite, (∃ a, RamanujanSelberg.Sat v φ a) ∧ V v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
    filter_upwards [hs, hK] with v a b
    exact ⟨a, b.trans (RamanujanSelberg.hkL K n v).1⟩
  obtain ⟨ψ, m, n0, hf⟩ := exists_fixed π V hV (by
    filter_upwards [hG] with v h
    obtain ⟨⟨a, ha⟩, b⟩ := h
    exact ⟨b, ((hd v).1 a ha).1⟩) hy
  obtain ⟨e, he⟩ := isE (K := K) (n := n)
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K n e he
  let ψ' : RamanujanSelberg.G K n → ℂ := fun g => ψ (e g)
  have hc' : RamanujanSelberg.IsCuspForm ψ' := RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom K n e ψ he (RamanujanSelberg.bdd K n π hn hu ψ m n0)
  have hsat : ∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v ψ' a := by
    filter_upwards [hG] with v h a ha
    obtain ⟨-, hv⟩ := h
    obtain ⟨hsp, hsa⟩ := (hd v).1 a ha
    obtain ⟨-, -, hsph, hsr⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
    obtain ⟨α, hα⟩ := hsph.1 hsp
    have hk : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) ψ = ψ := fun k hk => hf v k (hv ▸ hk)
    refine ⟨ha.1, fun k hk' g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
      rw [map_mul, hjF]
      exact congrFun (hk k ((RamanujanSelberg.hkL K n v).1 ▸ hk')) (e g)
    · have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ m hk ϖ hϖ i hi (e g)
      rw [← hsa, hsr α hα]
      simp only [ψ', RamanujanSelberg.hecke, map_mul, hjF]
      exact h
  refine ⟨ψ', Submodule.subset_span ⟨hs, hc', hsat⟩, hc'.ne, fun u hu' h g hh => ?_⟩
  show ψ (e (g * h)) = ψ (e g)
  rw [map_mul]
  obtain ⟨e1, e2, e3⟩ := he h
  have key : ∀ (w : InfinitePlace K) a b, RamanujanSelberg.evI w (h.val a b) = if a = b then 1 else 0 := fun w a b => by
    show (h.val a b).1 w = _
    rw [(hh a b).1]
    split_ifs <;> rfl
  refine fixed_prod π m V (hG.mono fun v h => h.2) hf (e h) ?_ (fun v => ?_) _
  · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · rw [e1 w]
      apply Units.ext
      ext a b
      simp only [GeneralLinearGroup.map_apply, Prod.fst_one, Pi.one_apply, Units.val_one, Matrix.one_apply, RingHom.comp_apply, key]
      split_ifs <;> simp
    · rw [e2 w]
      apply Units.ext
      ext a b
      simp only [GeneralLinearGroup.map_apply, Prod.snd_one, Pi.one_apply, Units.val_one, Matrix.one_apply, RingHom.comp_apply, key]
      split_ifs <;> simp
  · obtain ⟨k, hk, hkv⟩ := hu' v
    suffices LocalHarmonicAnalysis.NumberFieldFlath.cA v (e h) = k from this ▸ hk
    apply Units.ext
    rw [hkv]
    refine Matrix.ext fun a b => ?_
    show ((e h).2.val a b) v = (u.val a b) v
    rw [e3]
    exact congrArg (fun z : FiniteAdeleRing (𝓞 K) K => z v) (hh a b).2

end ArtinGaloisProofs.LocalToGlobalFixedVectors

theorem ArtinGalois.CuspidalOccurrence.fixVec_holds : ArtinGalois.CuspidalOccurrence.FixVec := by
  unfold ArtinGalois.CuspidalOccurrence.FixVec
  intro _ B D U Uw S f hn σw hL hs hl hF
  obtain ⟨n, pos, φ, cusp⟩ := f
  dsimp only at hn
  subst hn
  obtain ⟨⟨hP, hK⟩, -, -, hO, -⟩ := hL
  obtain ⟨ψ, hψ, h0, hfix⟩ := ArtinGaloisProofs.LocalToGlobalFixedVectors.main pos φ cusp hs σw hl Uw (fun w => (hO w).2) hK hF
  exact ⟨ψ, hψ, h0, fun u hu h g hh => hfix u (fun w => (hP u).1 hu w) h g hh⟩
