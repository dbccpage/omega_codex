import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
section

open NumberField IsDedekindDomain Matrix

namespace AutomorphyLiftingStatement

theorem det_diag {R : Type} [CommRing R] {n : ℕ} (a : R) :
    (diagonal fun i : Fin (n + 1) => if i.val = 0 then a else 1).det = a := by
  simp [det_diagonal]

variable {n t₁ t₂ : ℕ} {ζ : ℂ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {C : AdConj E} {W : Finset (Pl E)} {B : Type} [DivisionRing B] [Algebra E B] [StarRing B]
  {G : Type} [Group G] [TopologicalSpace G] (D : Adelic (n + 1) t₁ t₂ ζ E C W B G)

def Adelic.FirstHeckeIndices : Set D.I := {i | ∃ w hw, i = D.idx w hw}

theorem ι_mem (w : Pl E) (hw : w ∈ W) (x) :
    D.ι w hw x ∈ Subgroup.closure ((D.K : Set G) ∪ D.g '' D.FirstHeckeIndices) := by
  obtain ⟨ϖ, y, h1, h2, h3⟩ := D.g_eq w hw
  have := CellEstimates.HeckeCongruences.main_glGen (w.adicCompletionIntegers E) (w.adicCompletion E)
    ⟨ϖ, h1.le.trans exp_lt.le⟩ (unif_irr w h1) n y (by rw [h3]; simp)
  have hx : x ∈ (⊤ : Subgroup _) := trivial
  rw [← this] at hx
  refine (Subgroup.closure_le ((Subgroup.closure ((D.K : Set G) ∪ D.g '' D.FirstHeckeIndices)).comap
    (D.ι w hw))).2 ?_ hx
  rintro z (hz | rfl)
  · exact Subgroup.subset_closure (Or.inl ((D.K_loc w hw z).2 hz))
  · exact Subgroup.subset_closure (Or.inr ⟨_, ⟨w, hw, rfl⟩, h2⟩)

theorem exists_reducedNorm_eq_of_norm_one (a : Eˣ) (ha : (a : E) * IsCMField.complexConj E a = 1) : ∃ b, D.reducedNorm₂ b = a := by
  refine D.hasse a ha fun φ => ⟨_, ?_, det_diag (φ a)⟩
  have h : φ a * star (φ (a : E)) = 1 := by
    have := congrArg φ ha
    rwa [map_mul, IsCMField.complexEmbedding_complexConj, map_one] at this
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1; ext i
  by_cases hi : i.val = 0
  · simp only [Pi.star_apply, if_pos hi, h]
  · simp only [Pi.star_apply, if_neg hi, star_one, mul_one]

theorem gen_v (hW : W.Nonempty) (hg : Generates C W) (x : G) :
    ∃ γ ∈ D.j.range, ∃ h ∈ Subgroup.closure ((D.K : Set G) ∪ D.g '' D.FirstHeckeIndices), x = γ * h := by
  have := D.top
  set H := Subgroup.closure ((D.K : Set G) ∪ D.g '' D.FirstHeckeIndices)
  have hKH : ∀ k ∈ D.K, k ∈ H := fun k hk => Subgroup.subset_closure (Or.inl hk)
  obtain ⟨a, ha, k, hk, hk', h, hh, hx⟩ := hg _ (D.Nrd_mem x)
  obtain ⟨b, hb⟩ := exists_reducedNorm_eq_of_norm_one D a ha
  obtain ⟨k', hk1, hk2⟩ := D.Nrd_K k hk hk'
  obtain ⟨h', hh1, hh2⟩ : h ∈ H.map D.Nrd := by
    refine (Subgroup.closure_le _).2 ?_ hh
    rintro _ ⟨w, hw, ϖ, y, h1, h2, rfl⟩
    have h0 : ϖ ≠ 0 := by rintro rfl; simp at h1; exact WithZero.exp_ne_zero h1.symm
    refine ⟨D.ι w hw (GeneralLinearGroup.mkOfDetNeZero _ ((det_diag (n := n) ϖ).trans_ne h0)),
      ι_mem D w hw _, D.Nrd_ι w hw _ y ?_⟩
    exact (det_diag (n := n) ϖ).symm ▸ h2
  obtain ⟨w, hw⟩ := hW
  set x₁ := (D.j b)⁻¹ * x * (h' * k')⁻¹ with hx₁
  have h1 : D.Nrd x₁ = 1 := by
    rw [hx₁, map_mul, map_mul, map_inv, map_inv, map_mul, D.Nrd_j, hb, hx, hh2, hk2]; group
  obtain ⟨z, hz, b', s, -, -, rfl⟩ := mem_closure_iff.1 (D.approx w hw x₁ h1)
    ((fun z => x₁⁻¹ * z) ⁻¹' D.K) (D.K_open.preimage (by fun_prop)) (by simp)
  refine ⟨D.j (b * b'), ⟨_, rfl⟩, D.ι w hw s * (x₁⁻¹ * (D.j b' * D.ι w hw s))⁻¹ * (h' * k'),
    mul_mem (mul_mem (ι_mem D w hw s) (inv_mem (hKH _ hz))) (mul_mem hh1 (hKH _ hk1)), ?_⟩
  rw [map_mul, hx₁]; group

theorem card_J (w : Pl E) (hw : w ∈ W) : (D.J (D.idx w hw)).card ≤
    (Ideal.absNorm w.asIdeal ^ (n + 1) - 1) / (Ideal.absNorm w.asIdeal - 1) := by
  obtain ⟨ϖ, y, h1, h2, h3⟩ := D.g_eq w hw
  obtain ⟨-, h4, h5, -⟩ := D.hecke (D.idx w hw)
  rw [h2] at h4 h5
  have hfin : Finite (IsLocalRing.ResidueField (w.adicCompletionIntegers E)) :=
    Nat.finite_of_card_ne_zero (by rw [card_res, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  rw [← card_res]
  refine card_le (FaithfulSMul.algebraMap_injective (w.adicCompletionIntegers E) (w.adicCompletion E))
    (IsLocalRing.residue _) ⟨ϖ, h1.le.trans exp_lt.le⟩
    (fun r hr => unif_dvd w h1 ((nonunit_iff w r).1 hr)) (D.ι w hw) y (by rw [h3]; simp)
    _ (fun g => ?_) _ h4 h5
  rw [D.loc_eq, Subgroup.mem_inf]
  constructor
  · rintro ⟨h, x, rfl⟩
    obtain ⟨M, rfl⟩ := (D.K_loc w hw x).1 h
    exact ⟨M, rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨(D.K_loc w hw _).2 ⟨M, rfl⟩, _, rfl⟩

theorem heckeCosetCountCongruence_holds : HeckeCosetCountCongruence := by
  intro m t₁ t₂ ζ E _ _ _ C W B _ _ _ G _ _ D hm h1 h2 h12 hζ ht hW _ hg
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have := D.central
  have ht1 := ht t₁ (by simp)
  have ht2 := ht t₂ (by simp)
  have ho : ∀ b : unitary B, orderOf (D.j b) = orderOf (b : B) := fun b => by
    rw [orderOf_injective D.j D.j_inj, orderOf_submonoid]
  let D' : CellEstimates.HeckeCongruences.Datum t₁ t₂ ζ G :=
    { Γ := D.j.range, K := D.K, θ := D.θ, θ_pow := D.θ_pow, finite_cosets := D.finite_cosets
      finite_stab := D.finite_stab
      no_order := by
        rintro _ ⟨b, rfl⟩
        rw [ho]
        exact ⟨noOrder E B _ t₁ hm D.dim h1 ht1.1 ht1.2.1 b,
          noOrder E B _ t₂ hm D.dim h2 ht2.1 ht2.2.1 b⟩
      I := D.I, p := D.p, g := D.g, J := D.J, T := D.T, hecke := D.hecke, comm := D.comm
      inv_mem := D.inv_mem, W := D.FirstHeckeIndices
      card_lt := by
        rintro _ ⟨w, hw, rfl⟩
        exact (card_J D w hw).trans_lt (lt_min (ht1.2.2 w hw) (ht2.2.2 w hw))
      gen := gen_v D hW hg }
  obtain ⟨a, b, c, d, -⟩ := CellEstimates.HeckeCongruences.main_thm62Group t₁ t₂ h1 h2 h12 ζ hζ G D'
  exact ⟨a, b, c, d, CellEstimates.HeckeCongruences.main_cor64Group t₁ t₂ h1 h2 h12 ζ hζ G D'⟩

end AutomorphyLiftingStatement
end
section

namespace AutomorphyLiftingStatement

theorem splitPlaces_noOrder_heckeCosetCount_adConjExists : (ClassCheb → ExistsSplitUniformiserPlaces) ∧ NoOrder ∧ HeckeCosetCountCongruence ∧ AdConjExists :=
  ⟨lemma61, noOrder, heckeCosetCountCongruence_holds, adConjExists⟩

end AutomorphyLiftingStatement

end
