import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzUniquenessTransport
open ArtinSoluble ArtinSoluble.Z Filter Pointwise Polynomial

variable {p : ℕ} [Fact p.Prime] {B : Base p} {G G₁ : Subgroup GQ} {χ ψ : GQ → ℂ_[p]} {k : GQ → ℤ} {π π' : Form}

theorem exists_alg (h : π.IsPadicAvatar B.ι χ) : ∃ k : GQ → ℤ, C.IsAlg B π.G χ k ∧ ∀ g, π.wt g = {k g} := by
  choose k hk using fun g => Finset.card_eq_one.1 ((PartialLFunctionIdentity.card_wt π g).trans h.rank)
  exact ⟨k, ⟨π, rfl, h, hk⟩, hk⟩

theorem wt_eq_singleton_of_isPadicAvatar (h : π.IsPadicAvatar B.ι χ) (a : C.IsAlg B π.G χ k) (g : GQ) : π.wt g = {k g} := by
  obtain ⟨l, b, w⟩ := exists_alg h
  rw [w, b.unique a]

theorem alg_conj (h : C.IsAlg B G χ k) (a : GQ) (e : ∀ g, g ∈ G₁ ↔ a * g * a⁻¹ ∈ G) :
    C.IsAlg B G₁ (fun g => χ (a * g * a⁻¹)) fun g => k (g * a⁻¹) := by
  obtain ⟨o, ν, c, w, q⟩ := PadicHeckeCharacter.isAlg_iff.1 h
  have ct := IsTopologicalGroup.continuous_conj a
  refine PadicHeckeCharacter.isAlg_iff.2 ⟨(Set.ext e : ↑G₁ = (a * · * a⁻¹) ⁻¹' G) ▸ o.preimage ct, fun g => ν (a * g * a⁻¹),
    ⟨c.1.comp ct.continuousOn fun g => (e g).1, by simp [c.2],
      fun x hx y hy => by rw [← c.3 _ ((e x).1 hx) _ ((e y).1 hy), conj_mul], by simp⟩,
    fun g => ?_, fun g m => q _ ((e g).1 m)⟩
  simpa only [B.loc_mul_left, inv_inv] using w (g * a⁻¹)

theorem twist_N {ι : ℂ →+* ℂ_[p]} (t : π.IsTwist ι χ π') (hN : π.N = 1) : π'.N = 1 := by
  have field_eq : ∀ {σ : Form}, σ.G = π.G → σ.K = π.K := fun {σ} h => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup π.K, ← InfiniteGalois.fixedField_fixingSubgroup σ.K]
    exact congrArg _ h
  obtain ⟨η, av⟩ : ∃ η : AutomorphicRepresentationsGL.Hecke π.K, IsPadicAvatar₂ ι η χ := by
    obtain ⟨⟨K, _⟩, e, a⟩ := t.alg
    obtain rfl : K = π.K := field_eq e
    exact a.exists_hecke.imp fun _ ⟨_, _, h⟩ => h
  obtain ⟨K, φ, x, o, s, k, i⟩ := π'
  obtain rfl : K = π.K := field_eq t.field
  obtain ⟨P, hP⟩ := π.exists_isCusp
  obtain ⟨Q, hQ⟩ := Form.exists_isCusp ⟨π.K, φ, x, o, s, k, i⟩
  exact (t.cusp hP av hQ).1.symm.trans hN

theorem isPadicAvatar_twist {ι : ℂ →+* ℂ_[p]} (t : π.IsTwist ι ψ π') (h : π.IsPadicAvatar ι χ) :
    π'.IsPadicAvatar ι (χ * ψ) := by
  refine ⟨twist_N t h.rank, t.field ▸ PadicHeckeCharacter.char_mul h.char (PartialLFunctionIdentity.isChar t), ?_⟩
  filter_upwards [t.frob, h.frob] with v a b φ f
  rw [t.field] at f
  rw [a φ f, b φ f]
  simp [Polynomial.sub_comp, mul_assoc]

theorem isPadicAvatar_transport_of_rank_one {ι : ℂ →+* ℂ_[p]} {a : GQ} (c : π.IsConj a π') (hN : π'.N = 1) (h : π.IsPadicAvatar ι χ) :
    π'.IsPadicAvatar ι fun g => χ (a⁻¹ * g * a) := by
  have mem : ∀ g ∈ π'.G, a⁻¹ * g * a ∈ π.G := fun g m => (c.field _).1 (by simpa [mul_assoc] using m)
  refine ⟨hN, ⟨h.char.cont.comp (by fun_prop) mem, by simp [h.char.one], fun x hx y hy => ?_, by simp⟩, ?_⟩
  · rw [← h.char.mul _ (mem x hx) _ (mem y hy)]
    exact congrArg χ (by group)
  filter_upwards [PartialLFunctionIdentity.ae_smul (c.frob.and h.frob)] with v hv φ f
  obtain ⟨e, b⟩ := hv a⁻¹
  rw [smul_inv_smul] at e
  have f' : IsFrob π.G (a⁻¹ • v) (a⁻¹ * φ * a) := by
    have := PartialLFunctionIdentity.frob_smul (G₁ := π.G) (a := a⁻¹) (fun g => by rw [← c.field]; simp [mul_assoc]) f
    simpa using this
  exact (congrArg (Polynomial.map ι) e).trans (b _ f')

theorem norm_char_one (h : C.IsAlg B G χ k) {g : GQ} (hg : g ∈ G) : ‖χ g‖ = 1 := by
  obtain ⟨o, ν, c, -, e⟩ := PadicHeckeCharacter.isAlg_iff.1 h
  rw [← e g hg, P.norm_toCp_eq]; exact PadicHeckeCharacter.char_norm o c hg

theorem exists_crit {a : GQ} {σ : Form} (c : π.IsConj a π') (hN : π'.N = 1) (ha : a ∉ B.E) (h : π.IsPadicAvatar B.ι χ)
    {star : Bool} (t : π'.IsTwist B.ι ψ σ) (crit : σ.Critical (B.type star)) :
    ∃ τ : Form, π.IsTwist B.ι (fun g => ψ (a * g * a⁻¹)) τ ∧ τ.Critical (B.type (!star)) := by
  obtain ⟨k, hk, wk⟩ := exists_alg h
  obtain ⟨β, eβ, hβ⟩ := t.alg
  obtain ⟨m, hm, -⟩ := exists_alg hβ
  rw [eβ] at hm
  have h' := alg_conj hk a⁻¹ (G₁ := π'.G) fun g => by rw [← c.field]; simp [mul_assoc]
  have hσ : C.IsAlg B σ.G ((fun g => χ (a⁻¹ * g * a)) * ψ) ((fun g => k (g * a⁻¹⁻¹)) + m) := by
    simpa [t.field] using h'.mul hm
  have wσ := wt_eq_singleton_of_isPadicAvatar (isPadicAvatar_twist t (isPadicAvatar_transport_of_rank_one c hN h)) hσ
  obtain ⟨τ, tτ, -, wτ⟩ := PadicHeckeCharacter.exists_twist π (alg_conj hm a fun g => (c.field g).symm)
  refine ⟨τ, tτ, fun g l hl => ?_⟩
  have e : l = k g + m (g * a⁻¹) := by simpa [wτ, wk] using hl
  have := crit (g * a⁻¹) (k g + m (g * a⁻¹)) (by simp [wσ])
  rw [e, this]
  have two : g * a⁻¹ ∈ B.E ↔ g ∉ B.E :=
    (Subgroup.mul_mem_iff_of_index_two B.index).trans (iff_false_right (mt (Subgroup.inv_mem_iff _).1 ha))
  cases star <;> simp [Base.type, two]

theorem uniqueT_of (hK : ArtinAllFieldsProofs.C.KatzMeasureRankOne.IsKatzAtPrimesOverP) (hU : ArtinAllFieldsProofs.C.KatzMeasureRankOne.UniqueF) : ArtinAllFieldsProofs.C.KatzMeasureRankOne.UniqueT := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.UniqueT
  intro p _ B std z llc triv av div cj π S hN le md θ hθ f hf
  have hθ' : B.IsKatz true π S (B.P true) (B.katz true π S) :=
    Classical.epsilon_spec (p := B.IsKatz true π S (B.P true)) ⟨θ, hθ⟩
  have ha : Qb.conj ∉ B.E := B.imaginary
  generalize Qb.conj = a at ha
  obtain ⟨π', c, hN'⟩ := cj llc π a hN
  obtain ⟨χ₀, hχ₀⟩ := av B.ι π hN
  have le' : π'.G ≤ B.E := fun g m => by
    have e : a⁻¹ * g * a ∈ B.E := le ((c.field _).1 (by simpa [mul_assoc] using m))
    simpa [mul_assoc] using (Subgroup.normal_of_index_eq_two B.index).conj_mem _ e a
  have mem : ∀ g ∈ π.G, a * g * a⁻¹ ∈ π'.G := fun g => (c.field g).2
  have hPt : a • B.P true = B.P false := B.smul_P (iff_of_false ha (by simp))
  have hPf : a • B.P false = B.P true := B.smul_P (iff_of_false ha (by simp))
  have md' : B.IsModulus false π'.G (a • S) (B.P false) := by
    refine B.isModulus false le' ⟨fun g m v hv => ?_, ?_⟩ fun v hv => ?_
    · rw [Set.mem_smul_set_iff_inv_smul_mem] at hv ⊢
      have := md.finS.stable (a⁻¹ * g * a) ((c.field _).1 (by simpa [mul_assoc] using m)) _ hv
      simpa only [mul_smul, smul_inv_smul] using this
    · refine md.finS.finite.subset ?_
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, by simp⟩
    · rw [Set.mem_smul_set_iff_inv_smul_mem]
      have h : a⁻¹ • v ∈ B.P true ∪ B.P false := by
        obtain ⟨g, hg⟩ := B.exists_inducedPlace (v := a⁻¹ • v) (by simpa using hv)
        rw [← hg]
        by_cases e : g ∈ B.E
        · exact .inr ((B.placesOf_eq _).ge ⟨g, by simp [Base.type, e], rfl⟩)
        · exact .inl ((B.placesOf_eq _).ge ⟨g, by simp [Base.type, e], rfl⟩)
      rcases h with h | h
      · exact md.sub (md.P_sub h)
      · exact (md.ConjugatePlaces_subset (by simpa using h)).1
  have hθ₀ := hK B std z llc triv av div π' (a • S) hN' le' md'
  let D : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := θ - B.katz true π S
  have bD : ∀ u, IsFn π.G S u → ∀ r : ℝ, (∀ g ∈ π.G, ‖u g‖ ≤ r) → ‖D u‖ ≤ r := fun u hu r hr => by
    simp only [D, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hθ.bound u hu r hr) ((norm_neg _).trans_le (hθ'.bound u hu r hr)))
  let θ₁ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] := B.katzThetaMeasure false π' (a • S) (B.P false) +
    D ∘ₗ LinearMap.funLeft ℂ_[p] ℂ_[p] fun g => a * g * a⁻¹
  have hθ₁ : B.IsKatz false π' (a • S) (B.P false) θ₁ := by
    refine ⟨fun u hu r hr => ?_, fun χ σ hχ t crit => ?_⟩
    · simp only [θ₁, LinearMap.add_apply, LinearMap.comp_apply]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hθ₀.bound u hu r hr) (bD _ (IsFn.conj hu mem) r fun g m => hr _ (mem g m)))
    · obtain ⟨τ, tτ, cτ⟩ := exists_crit c hN' ha hχ₀ t crit
      have hc : IsChar π.G S fun g => χ (a * g * a⁻¹) :=
        ⟨hχ.cont.comp (by fun_prop) mem, by simp [hχ.one],
          fun x hx y hy => by rw [← hχ.mul _ (mem x hx) _ (mem y hy), conj_mul],
          fun v hv i hi hI => hχ.unr (a • v) (by simpa using hv) _ (mem i hi)
            (QPlace.mem_I_smul.2 (by simpa [mul_assoc] using hI))⟩
      have z0 : D (fun g => χ (a * g * a⁻¹)) = 0 := by
        simp only [D, LinearMap.sub_apply]
        rw [(hθ.val _ τ hc tτ cτ).2, (hθ'.val _ τ hc tτ cτ).2, sub_self]
      refine ⟨(hθ₀.val χ σ hχ t crit).1, ?_⟩
      simp only [θ₁, LinearMap.add_apply, LinearMap.comp_apply]
      rw [show LinearMap.funLeft ℂ_[p] ℂ_[p] (fun g => a * g * a⁻¹) χ = fun g => χ (a * g * a⁻¹) from rfl, z0,
        add_zero]
      exact (hθ₀.val χ σ hχ t crit).2
  have hf' : IsFn π'.G (a • S) fun g => f (a⁻¹ * g * a⁻¹⁻¹) :=
    IsFn.conj (by simpa [smul_smul] using hf) fun g m => (c.field _).1 (by simpa [mul_assoc] using m)
  have key := hU B std z llc triv av div π' (a • S) hN' le' md' θ₁ hθ₁ _ hf'
  simp only [θ₁, LinearMap.add_apply, LinearMap.comp_apply, Base.katz, add_eq_left] at key
  have e : LinearMap.funLeft ℂ_[p] ℂ_[p] (fun g => a * g * a⁻¹) (fun g => f (a⁻¹ * g * a⁻¹⁻¹)) = f := by
    funext g; simp [LinearMap.funLeft, mul_assoc]
  rw [e] at key
  exact sub_eq_zero.1 key

end ArtinAllFieldsLemmas.KatzUniquenessTransport
