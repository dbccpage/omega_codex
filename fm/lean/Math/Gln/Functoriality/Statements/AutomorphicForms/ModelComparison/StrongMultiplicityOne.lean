import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl IsAdelicModelComparison satR)
namespace CuspFormMultiplicityOne
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cusp_eq_of_satake_eventually_eq (π π' : Cusp K (Fin n)) (n0 : 0 < n) (h : ∀ᶠ v in cofinite, satR π v = satR π' v) : π = π' := by
  obtain ⟨e, k⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one K 1 1 (fun _ => n) (fun _ => n) (fun _ => π) (fun _ => π') (fun _ => n0) (fun _ => n0) rfl (by
    filter_upwards [h, (LocalHarmonicAnalysis.flathAll K n π).unr, (LocalHarmonicAnalysis.flathAll K n π').unr] with v e a b
    obtain ⟨-, l, s, t⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
    obtain ⟨-, l', s', t'⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π' v
    obtain ⟨α, p⟩ := s.1 (a _ l)
    obtain ⟨α', p'⟩ := s'.1 (b _ l')
    exact ⟨fun _ => α, fun _ => α', fun _ => p, fun _ => p', by simp only [← t α p, ← t' α' p', e]⟩)
  obtain ⟨_, u⟩ := k 0
  exact LocalHarmonicAnalysis.multiplicityOne₄ K n _ _ u
theorem satOf (π : Cusp K (Fin n)) (e : RamanujanSelberg.G K n ≃ₜ* GK K n) (he : IsAdelicModelComparison e) (v : Pl K) (s : (π.loc v).Sph) {ψ : GK K n → ℂ}
    (hψ : ψ ∈ π.fin) (hk : ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), SymplecticTransfer.rt (finitePlaceEmbeddingGL v k) ψ = ψ) : RamanujanSelberg.Sat v (fun g => ψ (e g)) (satR π v) := by
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB K n e he
  obtain ⟨hK, -, -, -⟩ := RamanujanSelberg.hkL K n v
  obtain ⟨-, -, hsph, hsat⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K n π v
  obtain ⟨α, hα⟩ := hsph.1 s
  refine And.intro ?_ (And.intro ?_ ?_)
  · rw [hsat α hα]; simp
  · intro k hk' g
    show ψ (e (g * RamanujanSelberg.finitePlaceEmbedding v k)) = ψ (e g)
    rw [map_mul, hjF]
    exact congrFun (hk k (hK ▸ hk')) (e g)
  · intro ϖ hϖ i hi g
    have h := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n π v α hα ψ hψ hk ϖ hϖ i hi (e g)
    rw [hsat α hα]
    simp only [RamanujanSelberg.hecke, map_mul, hjF]
    exact h
end CuspFormMultiplicityOne
open CuspFormMultiplicityOne
theorem multiplicityOneImplication_holds : MultiplicityOneImplication := by
  intro h0 h1 h2 hU up dn of
  refine ⟨fun F _ _ => ⟨fun n π hc hu => ?_, fun f => ?_⟩, fun F _ _ n π π' hc hc' h => ?_⟩
  · obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
    have hn : 0 < n := hc.1
    obtain ⟨p, hp⟩ := dn F n e he π hc
    obtain ⟨-, hV, hUn, -, -, hS, -⟩ := of F n e he hn π p hp
    have pu : p.Unitary := hUn.1 hu
    refine ⟨fun f hf f0 => ?_, ?_, ?_⟩
    · have hf' : f ∈ (π.V : Set (AdelicFunction F n)) := hf
      rw [hV] at hf'
      obtain ⟨ψ, hψ, rfl⟩ := hf'
      refine RamanujanSelberg.isoD RamanujanSelberg.isoB RamanujanSelberg.sanDom F n e ψ he (RamanujanSelberg.bdd F n p hn pu ψ hψ fun c => f0 ?_)
      rw [c]; rfl
    · filter_upwards [(LocalHarmonicAnalysis.flathAll F n p).unr] with v s
      exact ⟨_, (hS v _).2 ⟨s _ (RamanujanSelberg.satakeLocalComponentProperties_holds F n p v).2.1, rfl⟩⟩
    · obtain ⟨ψ, hψ, ψ0, hk⟩ := RamanujanSelberg.upV F n p
      have hf : (ψ ∘ e) ∈ (π.V : Set (AdelicFunction F n)) := by rw [hV]; exact ⟨ψ, hψ, rfl⟩
      refine ⟨ψ ∘ e, hf, fun c => ψ0 (funext fun g => ?_), fun v a ha => ?_⟩
      · simpa using congrFun c (e.symm g)
      · obtain ⟨s, rfl⟩ := (hS v a).1 ha
        exact satOf p e he v s hψ (hk v s)
  · obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F f.n
    obtain ⟨p, pu, hl⟩ := RamanujanSelberg.down F f
    obtain ⟨ρ, hρ⟩ := up F f.n e he f.pos p
    obtain ⟨hc, -, hUn, -, -, hS, -⟩ := of F f.n e he f.pos ρ p hρ
    exact ⟨ρ, hc, hUn.2 pu, fun v a ha => (hS v a).2 ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F f.n f.φ p v hl).1 a ha)⟩
  · obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
    have hn : 0 < n := hc.1
    obtain ⟨p, hp⟩ := dn F n e he π hc
    obtain ⟨p', hp'⟩ := dn F n e he π' hc'
    obtain ⟨-, -, -, -, -, hS, -⟩ := of F n e he hn π p hp
    obtain ⟨-, -, -, -, -, hS', -⟩ := of F n e he hn π' p' hp'
    have : p = p' := cusp_eq_of_satake_eventually_eq p p' hn (h.mono fun v ⟨a, x, y⟩ => ((hS v a).1 x).2.trans ((hS' v a).1 y).2.symm)
    rw [hp.2, hp'.2, this]
end AutomorphicRepComparison
