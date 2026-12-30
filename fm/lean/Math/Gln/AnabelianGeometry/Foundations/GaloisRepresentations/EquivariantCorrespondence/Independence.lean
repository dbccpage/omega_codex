import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.SumIdentity
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.Part05
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)

theorem linearIndependent_smul_sum_comp {l : ℕ} [Fact l.Prime] {W Z H : Type} [AddCommGroup W] [Module ℚ_[l] W] [AddCommGroup Z]
    [Module ℚ_[l] Z] [AddCommGroup H] [Module ℚ_[l] H] {m a : ℕ} (Jw : Fin m → Fin a → Z →ₗ[ℚ_[l]] H) (io : W →ₗ[ℚ_[l]] Z)
    (Nw : Fin m → ℤ) (hN : ∀ q, Nw q ≠ 0) (h : LinearIndependent ℚ_[l] fun q => (∑ i, Jw q i) ∘ₗ io) :
    LinearIndependent ℚ_[l] fun q => (∑ i, Nw q • Jw q i) ∘ₗ io := by
  have h0 := h.units_smul (fun q => Units.mk0 ((Nw q : ℚ_[l])) (Int.cast_ne_zero.mpr (hN q)))
  convert h0 using 1
  funext q
  apply LinearMap.ext; intro x
  show (∑ i, Nw q • Jw q i) (io x) = ((Nw q : ℚ_[l]) • ((∑ i, Jw q i) ∘ₗ io)) x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finset.smul_sum, Int.cast_smul_eq_zsmul]
set_option maxHeartbeats 1600000 in
theorem levelConclusion_of_span_of_logarithm (hTM : ArtinSchreierPicard.TM) (hG3 : G3) (hY0 : Y0) (hU0 : U0) (hE2 : E2) (hU4 : U4) (hU7 : U7) (hU8 : U8)
    (hO6 : O6) (hOP : TorsionMapIsCorrespondence) (hV : LevelDifferenceSpanStatement) (hL : LevelLogarithmVanishing) : LevelConclusion := by
  intro l _ Ω κ F F' _ _ _ _ _ _ b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ' n u u' N0 ps g v Ns w Xs Nv cv Nw cw hl hSs hNs hNv hNw
    hMpv hMpw hXs hac hvaluesAtInfinity hRs hFu hdet hVp
  have thv := fun s => hU7 l Ω κ F b M k τ e ε (fun i => Nv s • v s i + ct e (cv s)) Xs hac hXs (hMpv s)
  have thw := fun q => hU7 l Ω κ F b M k τ e ε (fun i => Nw q • w q i + ct e (cw q)) Xs hac hXs (hMpw q)
  choose kv hkv using thv
  choose kw hkw using thw
  let ιt := (Σ i, Fin (n i)) ⊕ Fin (4 * (minpoly ℚ_[l] θ).natDegree)
  let ks : Fin (Fintype.card ιt) → FinitePadicSubfield l := fun x => Sum.elim kv kw ((Fintype.equivFin ιt).symm x)
  obtain ⟨k₀, -, hk₀⟩ := exists_common_extension_field k ks
  refine ⟨k₀, fun L hk₀L hBl hRel hInd => ?_⟩
  have hkv' : ∀ s, (kv s).1 ≤ L.k1.1 := fun s => by
    have := hk₀ ((Fintype.equivFin ιt) (Sum.inl s)); simp only [ks, Equiv.symm_apply_apply, Sum.elim_inl] at this
    exact le_trans this hk₀L
  have hkw' : ∀ q, (kw q).1 ≤ L.k1.1 := fun q => by
    have := hk₀ ((Fintype.equivFin ιt) (Sum.inr q)); simp only [ks, Equiv.symm_apply_apply, Sum.elim_inr] at this
    exact le_trans this hk₀L
  obtain ⟨hGc, hGc', hSc, hIc, hIc', hπ⟩ := L.ok
  obtain ⟨-, -, hOnK', hζM, hcomL, -, m, q0, hz, -, -, -⟩ := hSc
  have hζ'M : ζ'.σ M.t = M.t := by rw [hz]; exact ringEquiv_pow_apply_of_fixed ζ.σ M.t hζM _
  have hcom' : ∀ σ, IsIsometryFixingField L.k1 σ → (τ σ).σ * ζ'.σ = ζ'.σ * (τ σ).σ := fun σ hσ => by
    rw [hz]; exact (Commute.pow_right (hcomL σ hσ) _).eq
  obtain ⟨ζz, s', -, -, hIn', -⟩ := hO6 l L.f L.r L.r' L.k1 L.rh L.R Ω κ L.P b e ε L.E L.S L.S' F M τ L.X ζ' hOnK' hζ'M hcom'
  obtain ⟨hVr, hgal⟩ := hV l Ω κ F F' b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ' L s' g hRs hVp hIn'
  have hinj := injective_of_coverInclusionCondition L.X T L.io hIc

  obtain ⟨xt, yt, et, Jt, Jp, hU4a, hU4π, -⟩ :=
    hU4 l L.f L.r' L.k1 L.rh L.R Ω κ F' L.B L.P b e ε L.E L.Y M' τ' L.S' L.X' n u u' N0 hBl
  obtain ⟨-, hNl, -, hSrM, nM, uM, uM', NM, hBlM⟩ := hGc
  obtain ⟨xM, yM, eM, JM, JM', -, -, -, hLaM⟩ := hU4 l L.f L.r L.k1 L.rh L.R Ω κ F L.B L.P b e ε L.E L.Y M τ L.S L.X nM uM uM' NM hBlM
  obtain ⟨x8, y8, hSh8, hUp8⟩ := hU8 l L.f L.r L.r' L.k1 L.rh L.R Ω κ L.P b e ε L.E L.S L.S'
  choose Jv hJv using fun s i => (existsUnique_Uc hG3 hY0 hU0 L.X L.E i (v s i)).exists
  choose Jw hJw using fun q i => (existsUnique_Uc hG3 hY0 hU0 L.X L.E i (w q i)).exists
  have hJv' : ∀ s i, IsInducedByPoint L.X L.E i (Nv s • v s i + ct e (cv s)) (Nv s • Jv s i) := fun s i =>
    (Uc_add_ct_iff L.X L.E i _ (cv s) _).2 (Uc_zsmul hG3 hY0 hU0 hE2 L.X L.E i (hJv s i) (Nv s))
  have hJw' : ∀ q i, IsInducedByPoint L.X L.E i (Nw q • w q i + ct e (cw q)) (Nw q • Jw q i) := fun q i =>
    (Uc_add_ct_iff L.X L.E i _ (cw q) _).2 (Uc_zsmul hG3 hY0 hU0 hE2 L.X L.E i (hJw q i) (Nw q))
  have hTw : ∀ q, ∃ T0 : Tm L.E L.S L.E.toSv, T0.ComputesComposite (∑ i, Nw q • Jw q i) LinearMap.id := fun q =>
    hkw q L.k1 L.rh L.f L.r 0 L.R L.P L.E L.S L.E.toSv L.X x8 y8 1 (fun i => Nw q • Jw q i) LinearMap.id (hkw' q)
      hSh8 hUp8 (fun j h => absurd h one_ne_zero) (hJw' q)
  have hTv : ∀ s, ∃ T0 : Tm L.E L.S L.S', T0.ComputesComposite (∑ i, Nv s • Jv s i) (Jp s) := fun s =>
    hkv s L.k1 L.rh L.f L.r L.r' L.R L.P L.E L.S L.S' L.X (xt s) (yt s) (et s) (fun i => Nv s • Jv s i) (Jp s) (hkv' s)
      (hU4a s).1 (hU4a s).2.1 (fun j hj => by
        obtain ⟨c, hc1, hc2⟩ := (hU4a s).2.2.2.2 j hj
        refine ⟨c, hc1, ?_⟩
        rcases hc2 with h0 | ⟨W, y', hW, hCo⟩
        · rw [h0]; exact hvaluesAtInfinity.1
        · exact hvaluesAtInfinity.2 s W _ y' hW hCo) (hJv' s)

  obtain ⟨Nb, tt, hNb0, htt, mJ, Jf, J'f, hJf, hsumf⟩ := exists_family_sum_eq_weighted_sum (R := ℚ_[l]) (fun s => Nv s * Ns s)
    (fun s => mul_ne_zero (hNv s) (hNs s)) (fun s => ∑ i, Nv s • Jv s i) Jp
    (fun J J' => ∃ T0 : Tm L.E L.S L.S', T0.ComputesComposite J J') hTv (fun J J' ⟨T0, hT0⟩ => ⟨NegatedTerm T0, negatedTerm_computes_neg T0 J J' hT0⟩)
  have hio : ∀ x : Vp T φ θ, ∑ i, J'f i (Jf i (L.io x)) = L.io' ((Nb * N0) • ps x) := fun x => by
    rw [hsumf]
    exact weighted_sum_apply_eq_smul (fun s i => Jv s i) Jt Jp L.io L.io' ps Nv Ns tt Nb N0
      (fun s => hRel s (Jt s) (Jv s) (hU4a s).2.2.1 (hJv s)) htt (fun x => hU4π _ (hπ (ps x))) x

  let jq : Fin (4 * (minpoly ℚ_[l] θ).natDegree) → CoverHom L.E L.S := fun q => ∑ i, Nw q • Jw q i
  have hjmem : ∀ q, jq q ∈ InducedHomLattice L.X L.E := fun q =>
    AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ⟨i, _, hJw' q i⟩
  have hindq : LinearIndependent ℚ_[l] fun q => jq q ∘ₗ L.io := linearIndependent_smul_sum_comp Jw L.io Nw hNw (hInd Jw hJw)
  have hk1 : ∀ σ, IsIsometryFixingField L.k1 σ → IsIsometryFixingField k σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hNl.1 hc)⟩
  obtain ⟨hfd, hfr, ⟨gV, hgV⟩, hind'⟩ := span_eq_image_of_injective L.io hinj _ hVr (minpoly ℚ_[l] θ).natDegree hFu.1
    (fun σ => g (some σ)) L.S.V.g (fun σ => IsIsometryFixingField L.k1 σ) chi (fun σ hσ w => hgal σ hσ w) (fun σ hσ => hdet σ (hk1 σ hσ))
    jq hindq
  have hLc : ∀ z ∈ Submodule.span ℚ_[l] {x | ∃ z, L.S.at z 0 = 0 ∧ x = s' z - z},
      L.S'.V.L (L.S'.at (∑ i, J'f i (Jf i z)) 0) = 0 := by
    intro z hz
    rw [hVr] at hz
    obtain ⟨x, rfl⟩ := hz
    rw [hio x]
    exact hL l Ω κ F F' b e ε M M' k τ τ' T T' φ φ' θ N ζ ζ' L ((Nb * N0) • ps x)
  obtain ⟨φc, Nφ, hNφ, hCr, hOPr⟩ := hOP l L.f L.r L.r' L.k1 L.rh L.R Ω κ L.P b e ε L.E L.S L.S' F M τ L.X F' M' τ' L.X' ζ' s'
    _ (minpoly ℚ_[l] θ).natDegree mJ gV jq Jf J'f hSrM hOnK' hζ'M hcom' hIn' rfl hfd hfr hgV
    (fun q => ⟨hTw q, (hLaM (jq q) (hjmem q)).2.2.1⟩) hind' hJf hLc
  have hVst : ∀ x ∈ Vp T φ θ, mq T (Pic.push ζ') x ∈ Vp T φ θ := by
    intro x hx
    rw [hVp] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨mq T (Pic.push ζ') y, by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]⟩
  have hN0 : (N0 : ℤ) ≠ 0 := by
    have := ((hBl (L.X'.w 0).1).1).1
    exact_mod_cast this.ne'
  refine ⟨φc, Nφ * (Nb * N0), mul_ne_zero hNφ (mul_ne_zero hNb0 hN0), hCr, ?_⟩
  exact thetaPart_correspondence_identity hTM L.X L.X' T T' L.io L.io' ps ζ' s' (∑ i, J'f i ∘ₗ Jf i) φc Nφ (Nb * N0) hIc hIc' hIn' hVst
    (fun d => by simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using hio d)
    (fun y z hy hy0 => by simpa only [LinearMap.sum_apply, LinearMap.comp_apply] using hOPr y z hy hy0)
end PadicSections.G.LocalCurveModels
