import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.DerivationsLinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFields.Existence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.Generators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.CyclotomicCharacter

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime]

theorem etaEmbeddingNaturality_of_etaExistsUnique (hHy : EtaExistsUnique p) (hNat : GaussFieldAbelConverse.NaturalityStatement) (hEta : GaussFieldAbelConverse.EtaFormProperties) : EtaEmbeddingNaturality p := by
  intro g g' h G G' σ N φ hn hio hθ
  have hθFF : ∀ k, φ (G.θ k) ∈ G'.FF := fun k => by
    rw [hθ k]
    exact sum_mem fun l _ => mul_mem (theta_mem_FF₂ G' l) (mem_FF_of_mem_constants₃ G' _ ((G'.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩))
  have hFF : ∀ a ∈ G.FF, φ a ∈ G'.FF := map_mem_FF_of_isometry G' G φ hn (fun b => ⟨σ • b, hio b⟩) hθFF
  have hC : ∀ c ∈ G.C', φ c ∈ G'.C' := by
    intro c hc
    obtain ⟨b, rfl⟩ := (G.memIffMemRangeEmbedding c).1 hc
    rw [hio]; exact (G'.memIffMemRangeEmbedding _).2 ⟨_, rfl⟩
  refine ⟨(hNat p G.CC G'.CC (G.ext (genOver_FF_self_zero_X G)) (G'.ext (genOver_FF_self_zero_X G')) φ hn hC hFF).1, ?_⟩
  intro π hπ P hP
  obtain ⟨-, -, -, -, L, x, F, hL, j, hj, hjH⟩ := (hHy g h G).2.1 P hP
  have hxn : ‖x‖ ≤ 1 := norm_x_le_one (G.ext hL)
  have hx'alg : isAlgebraicOverSubfield G'.FF (φ x) :=
    ⟨F.map φ, (hL.1.map φ).ne_zero, fun n => by rw [coeff_map]; exact hFF _ (hL.2.1 n).1,
      by rw [eval_map, eval₂_at_apply, hL.2.2.1, map_zero]⟩
  let S1' := GaussFieldAbelConverse.ArithmeticForms₂.settingWithGenerator (G'.ext (genOver_FF_self_zero_X G')) (zero_mem G'.FF) (φ x) hx'alg (by rw [hn]; exact hxn)
  have hL' : GaussFieldAbelConverse.GenOver G'.FF (Subfield.closure ((G'.FF : Set G'.CC) ∪ {φ x})) (φ x)
      (GaussFieldAbelConverse.ArithmeticForms₂.ho_F (G'.ext (genOver_FF_self_zero_X G')) (φ x)) := GaussFieldAbelConverse.KummerKrasner.genOver_FF0_FF S1'
  set L' := Subfield.closure ((G'.FF : Set G'.CC) ∪ {φ x})
  have hFL' : ∀ a ∈ G'.FF, a ∈ L' := fun a ha => Subfield.subset_closure (Or.inl ha)
  have hLL' : ∀ a ∈ L, φ a ∈ L' := by
    intro a ha
    rw [hL.2.2.2.2] at ha
    have hle : Subfield.closure ((G.FF : Set G.CC) ∪ {x}) ≤ L'.comap φ := by
      refine Subfield.closure_le.2 ?_
      rintro y (hy | hy)
      · exact hFL' _ (hFF y hy)
      · rw [Set.mem_singleton_iff.1 hy]; exact Subfield.subset_closure (Or.inr rfl)
    exact hle ha
  let j' : isometricAutFixing (G'.ext hL').FF → G'.De := fun τ => ⟨τ.1, τ.2.1, fun a ha => τ.2.2 a (hFL' a ha)⟩
  let π' : isometricAutFixing (G'.ext hL').FF → isometricAutFixing (G.ext hL).FF := fun τ => ⟨(π (j' τ)).1, (π (j' τ)).2.1, fun a ha =>
    φ.injective (by rw [hπ (j' τ) a]; exact τ.2.2 _ (hLL' a ha))⟩
  have hπ' : ∀ τ a, φ ((π' τ).1 a) = τ.1 (φ a) := fun τ a => hπ (j' τ) a
  have hjπ : ∀ τ, j (π' τ) = π (j' τ) := fun τ => Subtype.ext (hj _)
  have hε : isCompatibleRootsOfUnity p (fun n => G.io (eps p n)) := GaussFieldAbelConverse.HiggsFieldBound.et_eps_map G.io (AbsoluteGrothendieck.W71.GaussFieldEmbeddings.isCompatibleRootsOfUnity_eps p)
  have hε' : isCompatibleRootsOfUnity p (fun n => G'.io (eps p n)) := GaussFieldAbelConverse.HiggsFieldBound.et_eps_map G'.io (AbsoluteGrothendieck.W71.GaussFieldEmbeddings.isCompatibleRootsOfUnity_eps p)
  obtain ⟨D, hD⟩ := ((hHy g h G).2.2 L x F hL).1
  obtain ⟨D', hD'⟩ := ((hHy g' h G').2.2 L' (φ x) _ hL').1
  have hN := hNat p G.CC G'.CC (G.ext hL) (G'.ext hL') φ hn hC hLL'
  have hQ : ∀ i, GaussFieldAbelConverse.Hom L' (fun τ => P (π (j' τ)) i) ∧ ∀ l,
      GaussFieldAbelConverse.eta (G'.ext hL') (fun n => φ (G.io (eps p n))) D' (fun τ => P (π (j' τ)) i) l =
        ∑ k, φ (GaussFieldAbelConverse.eta (G.ext hL) (fun n => G.io (eps p n)) D (fun τ => P (j τ) i) k) *
          (D' l (φ (G.θ k)) / φ (G.θ k)) := by
    intro i
    have h1 := hN.2 π' hπ' (fun n => G.io (eps p n)) D D' (fun τ => P (j τ) i) hε hD hD' (hjH i)
    have hfun : (fun σ : isometricAutFixing (G'.ext hL').FF => P (j (π' σ)) i) = fun σ => P (π (j' σ)) i :=
      funext fun σ => by rw [hjπ]
    rw [hfun] at h1
    exact h1
  obtain ⟨hG', hG'eq⟩ := ((hHy g' h G').2.2 L' (φ x) _ hL').2 j' (fun τ => P (π τ)) (fun τ => rfl)
    (fun i => (hQ i).1)
  obtain ⟨-, hGeq⟩ := ((hHy g h G).2.2 L x F hL).2 j P hj hjH
  refine ⟨hG', fun i l => ?_⟩
  have e1 := hG'eq D' hD' i l
  have e2 := hGeq D hD i
  have e3 := (hQ i).2 l
  have hφε : (fun n => φ (G.io (eps p n))) =
      fun n => G'.io (eps p n) ^ (PadicInt.toZModPow n (padicCyclotomicChar σ : ℤ_[p])).val := by
    funext n
    rw [hio, padicCyclotomicChar_cyc n (eps p n) (isCompatibleRootsOfUnity_pow_eq_one (AbsoluteGrothendieck.W71.GaussFieldEmbeddings.isCompatibleRootsOfUnity_eps p) n) σ, map_pow]
  choose r κ hk using fun k => AbsoluteGrothendieck.W71.GaussFieldEmbeddings.exists_compatibleRoots_isKummerMap p (G'.ext hL') hε' (G'.ext hL').FF rfl k
  have e4 := (hEta p G'.CC (G'.ext hL') (fun n => G'.io (eps p n)) r κ D' ⟨hε', hk⟩ hD').2.2.2
    (padicCyclotomicChar σ) _ (hQ i).1 l
  rw [hφε] at e3
  have e3' := e4.symm.trans e3
  have hDθ : ∀ k, D' l (φ (G.θ k)) = G'.θ l * G'.io (N l k) := fun k => by
    rw [hθ k]; exact gh_D_lin G' hL' D' hD' (fun m => N m k) l
  have hθ0 : ∀ k, φ (G.θ k) ≠ 0 := fun k => (map_ne_zero φ).2 (gh_θ_ne G k)
  apply mul_right_cancel₀ (gh_θ_ne G' l)
  have e5 : G'.io (chi p σ) * (G'.hy (fun τ => P (π τ)) i l * G'.θ l) =
      ∑ k, φ (GaussFieldAbelConverse.eta (G.ext hL) (fun n => G.io (eps p n)) D (fun τ => P (j τ) i) k) *
          (D' l (φ (G.θ k)) / φ (G.θ k)) := by
    rw [e1]; exact e3'
  rw [mul_assoc, e5, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← e2 k, hDθ k, map_mul]
  field_simp [hθ0 k]

end AbsoluteGrothendieck.W71.GaussFamilies
