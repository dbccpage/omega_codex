import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Transfer
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzNormRelationTransport
open ArtinSoluble ArtinSoluble.Z Polynomial Pointwise

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {G G₁ : Subgroup GQ} {S T : Set QPlace} {a : GQ}
  {π π' : Form}

theorem mem_of_char (h : B.IsModulus star G S T) {v : QPlace} (hv : v.char = p) : v ∈ S := by
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace hv
  have hm : ∀ t, g ∈ B.type t → B.inducedPlace g ∈ B.P t := fun t ht => by
    rw [Base.P, B.placesOf_eq]; exact ⟨g, ht, rfl⟩
  by_cases e : g ∈ B.type star
  · exact h.sub (h.P_sub (hm _ e))
  · refine (h.ConjugatePlaces_subset (hm _ ?_)).1
    cases star <;> simp_all [Base.type]

theorem conj_le (hG : G ≤ B.E) (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) : G₁ ≤ B.E := by
  intro g hg
  have hg' : a⁻¹ * g * a ∈ G := (h _).1 (by simpa [mul_assoc] using hg)
  have := (Subgroup.normal_of_index_eq_two B.index).conj_mem _ (hG hg') a
  simpa [mul_assoc] using this

theorem conj_inv_mem (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) : ∀ g ∈ G₁, a⁻¹ * g * a⁻¹⁻¹ ∈ G := by
  intro g hg
  exact (h _).1 (by simpa [mul_assoc] using hg)

theorem smul_finitePrime (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (hS : IsFinitePlaceSet G S) : IsFinitePlaceSet G₁ (a • S) := by
  refine ⟨?_, hS.finite.subset ?_⟩
  · intro g hg v hv
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hv ⊢
    have := hS.stable _ (conj_inv_mem h g hg) _ hv
    simpa [mul_smul] using this
  · rintro _ ⟨v, hv, rfl⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hv
    exact ⟨_, hv, by simp⟩

theorem smul_modulus (hG : G₁ ≤ B.E) (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (hm : B.IsModulus star G S T)
    (star' : Bool) : B.IsModulus star' G₁ (a • S) (B.P star') :=
  B.isModulus star' hG (smul_finitePrime h hm.finS) fun v hv =>
    Set.mem_smul_set_iff_inv_smul_mem.2 (mem_of_char hm (by simpa using hv))

theorem smul_primeOf (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (v : QPlace) :
    a • primeOf G v = primeOf G₁ (a • v) := by
  ext w
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨g, hg, e⟩
    exact ⟨a * g * a⁻¹, (h g).2 hg, by simp [mul_smul, e]⟩
  · rintro ⟨g, hg, e⟩
    exact ⟨a⁻¹ * g * a, by simpa using conj_inv_mem h g hg, by rw [← e]; simp [mul_smul]⟩

theorem union_finitePrime (hS : IsFinitePlaceSet G S) (v : QPlace) : IsFinitePlaceSet G (S ∪ primeOf G v) := by
  refine ⟨?_, ?_⟩
  · rintro g hg w (hw | ⟨x, hx, rfl⟩)
    · exact Or.inl (hS.stable g hg w hw)
    · exact Or.inr ⟨g * x, mul_mem hg hx, mul_smul _ _ _⟩
  · rw [Set.image_union]
    refine hS.finite.union ((Set.finite_singleton v.char).subset ?_)
    rintro _ ⟨_, ⟨g, -, rfl⟩, rfl⟩
    simp

theorem fn_conj {f : GQ → ℂ_[p]} (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (hf : IsFn G S f) :
    IsFn G₁ (a • S) fun g => f (a⁻¹ * g * a) := by
  have := IsFn.conj (G := G₁) (S := a • S) (a := a⁻¹) (f := f) (by rwa [inv_smul_smul]) (conj_inv_mem h)
  simpa using this

theorem isPadicAvatar_conj_of_rank_one {ι : ℂ →+* ℂ_[p]} {χ : GQ → ℂ_[p]} (c : π.IsConj a π') (hN : π'.N = 1)
    (hχ : π.IsPadicAvatar ι χ) : π'.IsPadicAvatar ι fun g => χ (a⁻¹ * g * a) := by
  have m : ∀ g ∈ π'.G, a⁻¹ * g * a ∈ π.G := fun g hg => by simpa using conj_inv_mem c.field g hg
  refine ⟨hN, ⟨?_, by simp [hχ.char.one], fun x hx y hy => ?_, fun v hv => absurd (Set.mem_univ v) hv⟩, ?_⟩
  · exact hχ.char.cont.comp (by fun_prop) m
  · rw [← hχ.char.mul _ (m x hx) _ (m y hy)]; group
  · obtain ⟨n, hn⟩ := PartialLFunctionIdentity.ae_iff.1 (c.frob.and hχ.frob)
    refine PartialLFunctionIdentity.ae_iff.2 ⟨n, fun v hv φ hφ => ?_⟩
    have hv' : n ≤ (a⁻¹ • v).char := by simpa using hv
    have hi : ∀ g, a⁻¹ * g * a⁻¹⁻¹ ∈ π.G ↔ g ∈ π'.G := fun g => by rw [← c.field]; simp [mul_assoc]
    have hf : IsFrob π.G (a⁻¹ • v) (a⁻¹ * φ * a) := by simpa using PartialLFunctionIdentity.frob_smul hi hφ
    have h1 := (hn _ hv').1
    rw [smul_inv_smul] at h1
    simp only [Form.H, h1]
    exact (hn _ hv').2 _ hf

theorem H_conj {ι : ℂ →+* ℂ_[p]} {χ : GQ → ℂ_[p]} (c : π.IsConj a π') (hN : π'.N = 1)
    (hχ : π.IsPadicAvatar ι χ) {v : QPlace} (hv : v.char ≠ p) : π'.H ι (a • v) = π.H ι v := by
  obtain ⟨u, uf, ur⟩ := hχ.loc hv
  obtain ⟨u', uf', ur'⟩ := (isPadicAvatar_conj_of_rank_one c hN hχ).loc (v := a • v) (by simpa using hv)
  have e : π'.Unr (a • v) ↔ π.Unr v := by
    rw [u, u']
    constructor
    · intro H i hi hI
      have := H (a * i * a⁻¹) ((c.field i).2 hi) (by rw [QPlace.mem_I_smul]; simpa [mul_assoc] using hI)
      simpa [mul_assoc] using this
    · intro H i hi hI
      exact H _ (by simpa using conj_inv_mem c.field i hi) (by rwa [QPlace.mem_I_smul] at hI)
  by_cases hu : π.Unr v
  · obtain ⟨φ, hφ⟩ := PartialLFunctionIdentity.exists_frob π v
    rw [uf hu φ hφ, uf' (e.2 hu) _ (PartialLFunctionIdentity.frob_smul c.field hφ)]
    simp [mul_assoc]
  · simp [Form.H, ur hu, ur' (fun h => hu (e.1 h))]

theorem main (hNF : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzNormRelationSigma) (hC : ArtinAllFieldsProofs.C.KatzMeasureRankOne.Conj) : ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzNormRelationSigmaBar := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.KatzNormRelationSigmaBar
  intro p _ B hs hG hL hTr hAv hDv hCj π S hN hE hM v hv φ hφ f hf
  have hv' : v.char ≠ p := fun e => hv (mem_of_char hM e)
  obtain ⟨χ, hχ⟩ := hAv B.ι π hN
  have ha : Qb.conj ∉ B.E := B.imaginary
  obtain ⟨π', c, hN'⟩ := hCj hL π Qb.conj hN
  generalize Qb.conj = a at ha c
  have hs' : a ∈ B.E ↔ false = true := by simpa using ha
  have hE' : π'.G ≤ B.E := conj_le hE c.field
  have hM₁ : B.IsModulus true π.G (S ∪ primeOf π.G v) (B.P true) :=
    B.isModulus true hE (union_finitePrime hM.finS v) fun w hw => Or.inl (mem_of_char hM hw)
  have hM' : B.IsModulus false π'.G (a • S) (B.P false) := smul_modulus hE' c.field hM false
  have hf' : IsFn π'.G (a • S) fun g => f (a⁻¹ * g * a) := fn_conj c.field hf
  have key : ∀ (U : Set QPlace), B.IsModulus true π.G U (B.P true) → ∀ k : GQ → ℂ_[p], IsFn π.G U k →
      B.katz true π U k = B.katz false π' (a • U) fun g => k (a⁻¹ * g * a) := by
    intro U hU k hk
    rw [hC B hs hG hL hTr hAv hDv hCj true π U hN hE hU a π' false c hs' _ (fn_conj c.field hk)]
    simp [mul_assoc]
  rw [key _ hM₁ f (hf.mono le_rfl Set.subset_union_left), Set.smul_set_union, smul_primeOf c.field,
    hNF B hs hG hL hTr hAv hDv π' (a • S) hN' hE' hM' (a • v)
      (fun h => hv (Set.smul_mem_smul_set_iff.1 h)) (a * φ * a⁻¹) (PartialLFunctionIdentity.frob_smul c.field hφ) _ hf', hN', hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H_conj c hN' hχ hv', key S hM _ (hf.shift (pow_mem hφ.1 i))]
  congr 2
  funext g
  rw [conj_pow]
  simp [mul_assoc]

end ArtinAllFieldsLemmas.KatzNormRelationTransport
