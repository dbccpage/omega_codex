import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalFamilyVector
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalValueSeries
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalValueFrame
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.LocalValueFarTwists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (Pole)
open _root_.ArtinAllFields.EF.Op (mu HasAdicSumModPowers IsCont)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (F : Model 𝔈 K)
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Vec.Site K E} (s : Bool)

theorem value (hS : S.IsUniv) (𝔉 : Vec.Frame N F) : ∃ (W : Vec.Pt K → ℤ → ℂ_[p]ˣ)
    (ε : ℕ → (NormalClosureIntegers K)ˣ),
    (∀ᶠ x in Vec.far 𝔈 K, (W x 0 : ℂ_[p]) = Vec.fac F (ArtinAllFields.EF.Op.triv N) x) ∧
    ∀ᶠ j in atTop, ∃ c : (Z2 p)ˣ,
    ∀ A : ((Vec.Two N F →₀ ℕ) → NormalClosureIntegers K) → Pole p (Vec.Two N F) → E.𝔸 (NormalClosureIntegers K), IsVecA F S 𝔉 j A →
    ∀ᶠ y in S.far 𝔈 ℂ_[p], y.1.η = 1 →
      ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ),
        (∀ σ, (N : ℤ) + D σ ≤ integerWeights y.1.χ σ) → ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K,
        algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∃ V : C.Rec.M p (Vec.Two N F),
          (∀ α β, V (pp F α β) = algebraMap (NormalClosureIntegers K) ℂ_[p] (ε j) * W y.1 (deg m D) * TensorOperatorValue F true (stdFn 𝔉 j a b m D) y.1 α β) ∧
          ∀ a', E.val (algebraMap (NormalClosureIntegers K) ℂ_[p]) (A (gOf 𝔉 j Ω) a') y.2 = Vec.inc c.1 * 𝔈.pull (𝔉.change (-j)) V a' := by
  obtain ⟨W, ε, hW0, hb⟩ := frame_value_monom F 𝔉
  refine ⟨W, ε, hW0, ?_⟩
  filter_upwards [hb, far_sum (S := S) hS 𝔉, far_root (S := S) hS 𝔉, support_det F 𝔉] with j ⟨c, hc⟩ hin hroot hsup
  refine ⟨c, fun A hA => ?_⟩
  obtain ⟨M, ε', u, R, i1, i2, i3, i4, ι, ψ, T, t, κ, hM, hSm, hT, ht0, ht1, hTt, hTi, hp, hι, hψ, hψ1, hκ, hW, hfar⟩ :=
    isVecA_series_far hA
  have hsum := hin M ε' u R ι ψ T t κ hM hSm hT ht0 ht1 hTt hTi hp hι hψ hψ1 hκ
  have hin' := hroot M ε' u R ι ψ T t κ hM hSm hT ht0 ht1 hTt hTi hp hι hψ hψ1 hκ
  have hc' : ∀ᶠ y in S.far 𝔈 ℂ_[p], y ∈ {x | x.η = 1 → ∀ (T : ℂ_[p]) (κ : (Vec.Two N F →₀ ℕ) → Pole p (Vec.Two N F) → ℂ_[p]),
      ‖T‖ = Vec.cyc p (x.n / 2 - j) → Vec.IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ →
      (∀ m, ‖Vec.mahlerCoefficient (Vec.centre 𝔉.o T)
          (fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det) m‖ ≤ (‖T‖ ^ (p ^ 3 + 1)) ^ m.degree) →
      ∀ a ∈ Vec.cpt K N, ∀ b ∈ Vec.cpt K N, ∀ (m : Emb p K → Fin N → Fin N → ℕ) (D : Emb p K → ℤ),
        (∀ σ, (N : ℤ) + D σ ≤ integerWeights x.χ σ) → ∀ Ω : GL (Fin N) K × GL (Fin N) K → NormalClosureIntegers K,
        algebraMap _ ℂ_[p] ∘ Ω = stdFn 𝔉 j a b m D → ∃ V : C.Rec.M p (Vec.Two N F),
          (∀ α β, V (pp F α β) = algebraMap (NormalClosureIntegers K) ℂ_[p] (ε j) * W x (deg m D) * TensorOperatorValue F true (stdFn 𝔉 j a b m D) x α β) ∧
          ∀ a', HasSum (fun n => Vec.mahlerCoefficient (Vec.centre 𝔉.o T)
            (fun k => algebraMap (NormalClosureIntegers K) ℂ_[p] (gOf 𝔉 j Ω k) * ext0 (fun v => (x.χ v : ℂ_[p])) (Vec.latPt (𝔉.b j) k).det) n *
              κ n a') (Vec.inc c.1 * 𝔈.pull (𝔉.change (-j)) V a')} ×ˢ Set.univ :=
    Filter.mem_inf_of_left (Filter.prod_mem_prod hc Filter.univ_mem)
  filter_upwards [hfar, hc', hin'] with y ⟨φ, s, hφ, hs, hφs, hφι, hφψ, hlift, hval⟩ ⟨hcy, _⟩ hiny hη a ha b hb m D hD Ω hΩ
  obtain ⟨hnorm, hmah⟩ := hiny hη φ s hφ hs hφs hφι hφψ
  have hinc : φ.comp (ι.comp (algebraMap (Z2 p) (NormalClosureIntegers K))) = Vec.inc := RingHom.ext fun z => (hφι _).trans rfl
  obtain ⟨V, hV, hser⟩ := hcy hη (φ T.1) (fun n a => φ (κ n a)) hnorm (hW φ s hs hφs hinc) hmah a ha b hb m D hD Ω hΩ
  refine ⟨V, hV, fun a' => ?_⟩
  obtain ⟨r, hr⟩ := hsum a ha b hb m D Ω hΩ a'
  refine (hval _ a' r hr).unique ?_
  convert hser a' using 3 with n
  congr 1
  funext k
  by_cases hk : gOf 𝔉 j Ω k = 0
  · simp only [hk, map_zero, zero_mul]
  · obtain ⟨v, hv1, hv⟩ := hsup a ha b hb m D Ω hΩ k hk
    rw [hv, Vec.Val.extendZero_val, Vec.Val.extendZero_val, hlift v hv1]

end ArtinAllFieldsProofs.AnalyticPairing
