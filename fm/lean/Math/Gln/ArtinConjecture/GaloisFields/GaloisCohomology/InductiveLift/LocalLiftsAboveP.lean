import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.CongruenceKernel
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.IdealFiltration
set_option autoImplicit false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.DeformationLinkStatements
noncomputable section
namespace ArtinGaloisProofs.LiftingIterationStep

section places

theorem mem_dec_smul {P : Ideal Zb} {g a : G} : a ∈ Dec (g • P) ↔ g⁻¹ * a * g ∈ Dec P := by
  unfold Dec
  simp only [MulAction.mem_stabilizer_iff, mul_smul]
  constructor
  · intro h; rw [h, inv_smul_smul]
  · intro h
    have := congrArg (g • ·) h
    simpa [smul_inv_smul] using this

theorem conj_fix {δ : Qb} {d : ℚ} (hd : δ ^ 2 = -(d : Qb)) {c x : G} (hx : x δ = δ) :
    (c * x * c⁻¹) δ = δ := by
  have h1 : c⁻¹ δ = δ ∨ c⁻¹ δ = -δ := sq_rat hd c⁻¹
  have h2 : x (c⁻¹ δ) = c⁻¹ δ := by
    rcases h1 with h1 | h1
    · rw [h1, hx]
    · rw [h1, map_neg, hx]
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

theorem conj_fix' {δ : Qb} {d : ℚ} (hd : δ ^ 2 = -(d : Qb)) {c x : G} (hx : x δ = δ) :
    (c⁻¹ * x * c) δ = δ := by
  simpa using conj_fix hd (c := c⁻¹) hx

end places

section lifts
variable {p : ℕ} [Fact p.Prime] (S : NewtonLiftingData p) (𝔟 : Ideal S.B.R)

theorem quotient_factor_comp_mk {I K : Ideal S.B.R} (h : I ≤ K) :
    (Ideal.Quotient.factor h).comp (Ideal.Quotient.mk I) = Ideal.Quotient.mk K := by ext; simp

def LL {k l : ℕ} (hkl : k ≤ l) (H : Subgroup G) (σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l))
    (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k)) : Prop :=
  LocHom S.δ H σ ∧ ∀ g ∈ H, push (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkl)) σ g = ρ g

theorem LL.mono {k l : ℕ} {hkl : k ≤ l} {H H' : Subgroup G} {σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l)}
    {ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k)} (h : LL S 𝔟 hkl H σ ρ) (hle : H' ≤ H) : LL S 𝔟 hkl H' σ ρ :=
  ⟨locHom_mono h.1 hle, fun g hg => h.2 g (hle hg)⟩

theorem ker_le (h𝔟 : 𝔟 ≠ ⊤) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    RingHom.ker (Ideal.Quotient.factor (filtrationIdeal_antitone S 𝔟 hkl)) ≤ Ring.jacobson (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l) :=
  ker_factor_le _ (Ik_ne_top_of_one_le S 𝔟 h𝔟 hk)

theorem adjoinField_mono {δ : Qb} {F₀ F : Fld} (h : F₀ ≤ F) : kF δ F₀ ≤ kF δ F := sup_le_sup_right h _

theorem lift_std (h𝔟 : 𝔟 ≠ ⊤) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (hstd : Std S.δ S.F₀ S.F S.V S.ρl (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 k)) ρ) {P : Ideal Zb} (hP : P ∈ S.V)
    {g : G} (hg : g ∈ Gal (kF S.δ S.F₀)) : ∃ X : GL (Fin p) (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l),
      LL S 𝔟 hkl (loc (kF S.δ S.F) (g • P))
        (fun h => X * push (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 l)) (S.ρl P) (g⁻¹ * h * g) * X⁻¹) ρ := by
  obtain ⟨X, hX⟩ := hstd P hP g hg
  obtain ⟨Y, hY⟩ := gl_lift _ (Ideal.Quotient.factor_surjective _) (ker_le S 𝔟 h𝔟 hk hkl) X
  have hmem : ∀ x ∈ loc (kF S.δ S.F) (g • P), g⁻¹ * x * g ∈ loc (kF S.δ S.F₀) P := by
    intro x hx
    refine ⟨mem_dec_smul.1 hx.1, ?_⟩
    have hx2 : x ∈ Gal (kF S.δ S.F₀) := gal_anti (adjoinField_mono S.le) hx.2
    exact (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hg) hx2) hg
  refine ⟨Y, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb
    rw [chi_one ((mem_gal_adjoinField_iff.1 ha.2).2), th_one]
    have hh := (S.loc P hP).1 _ (hmem a ha) _ (hmem b hb)
    have e : g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) := by group
    simp only [e, hh, push, map_mul]
    group
  · have c2 : Cont (loc (kF S.δ S.F₀) P) (Ring.jacobson (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l))
        (push (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 l)) (S.ρl P)) :=
      push_cont _ (map_jac_le _ Ideal.Quotient.mk_surjective) (S.loc P hP).2
    have c3 := cont_comp c2 (fun h => g⁻¹ * h * g) (conj_cont g) (by group) hmem
    exact cont_conj c3 Y
  · intro h hh
    simp only [push, map_mul, map_inv]
    rw [hY, hX h hh]
    congr 2

theorem lift_conj (h𝔟 : 𝔟 ≠ ⊤) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (hρ : IsTwistedGroupHom (chi S.δ) (Gal S.F) ρ) {d : ℚ} (hd : S.δ ^ 2 = -(d : Qb)) {P : Ideal Zb}
    (hloc : ∀ x ∈ loc S.F P, x S.δ = S.δ) {σ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 l)}
    (hσ : LL S 𝔟 hkl (loc S.F P) σ ρ) {c : G} (hc : c ∈ Gal S.F) :
    ∃ σ', LL S 𝔟 hkl (loc S.F (c • P)) σ' ρ := by
  obtain ⟨Y, hY⟩ := gl_lift _ (Ideal.Quotient.factor_surjective _) (ker_le S 𝔟 h𝔟 hk hkl) (ρ c)
  have hmem : ∀ x ∈ loc S.F (c • P), c⁻¹ * x * c ∈ loc S.F P := fun x hx =>
    ⟨mem_dec_smul.1 hx.1, (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hc) hx.2) hc⟩
  have hfix : ∀ x ∈ loc S.F (c • P), x S.δ = S.δ := by
    intro x hx
    have := conj_fix hd (c := c) (hloc _ (hmem x hx))
    rwa [show c * (c⁻¹ * x * c) * c⁻¹ = x by group] at this
  refine ⟨fun h => Y * th (chi S.δ c) (σ (c⁻¹ * h * c)) * Y⁻¹, ⟨?_, ?_⟩, ?_⟩
  · intro a ha b hb
    rw [chi_one (hfix a ha), th_one]
    have hh := hσ.1.1 _ (hmem a ha) _ (hmem b hb)
    rw [chi_one (hloc _ (hmem a ha)), th_one] at hh
    have e : c⁻¹ * (a * b) * c = (c⁻¹ * a * c) * (c⁻¹ * b * c) := by group
    simp only [e, hh, th_mul]
    group
  · have c3 := cont_comp hσ.1.2 (fun h => c⁻¹ * h * c) (conj_cont c) (by group) hmem
    exact cont_conj (cont_th c3 (fun _ => chi S.δ c)) Y
  · intro h hh
    simp only [push, map_mul, map_inv, map_th]
    rw [hY]
    have h2 := hσ.2 _ (hmem h hh)
    simp only [push] at h2
    rw [h2, ← twistedHom_conj hρ hc (hmem h hh).2 (hloc _ (hmem h hh))]
    congr 1; group

theorem spl_fix {P₀ : Ideal Zb} (hP₀ : P₀ ∈ S.V) {x : G} (hx : x ∈ loc S.F₀ P₀) : x S.δ = S.δ := by
  have h1 := S.pl.spl P₀ hP₀ hx
  have hδ : S.δ ∈ compositumField S.δ S.s S.F₀ :=
    le_sup_right (a := S.F₀) (IntermediateField.subset_adjoin ℚ _ (by simp))
  exact (mem_fixingSubgroup_iff _).1 h1 _ hδ

theorem fixes_generator_of_mem_loc_smul {P₀ : Ideal Zb} (hP₀ : P₀ ∈ S.V) {g : G} (hg : g ∈ Gal S.F₀) :
    ∀ x ∈ loc S.F (g • P₀), x S.δ = S.δ := by
  intro x hx
  obtain ⟨d, -, hd⟩ := S.mod.ok.im
  have h1 : g⁻¹ * x * g ∈ loc S.F₀ P₀ :=
    ⟨mem_dec_smul.1 hx.1, (Gal _).mul_mem ((Gal _).mul_mem ((Gal _).inv_mem hg) (gal_anti S.le hx.2)) hg⟩
  have := conj_fix hd (c := g) (spl_fix S hP₀ h1)
  rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this

theorem loc_le_loc_adjoinField {P₀ : Ideal Zb} (hP₀ : P₀ ∈ S.V) {g : G} (hg : g ∈ Gal S.F₀) :
    loc S.F (g • P₀) ≤ loc (kF S.δ S.F) (g • P₀) := fun x hx =>
  ⟨hx.1, mem_gal_adjoinField_iff.2 ⟨hx.2, fixes_generator_of_mem_loc_smul S hP₀ hg x hx⟩⟩

theorem inv_move {δ : Qb} {d : ℚ} (hd : δ ^ 2 = -(d : Qb)) {c : G} (hc : c δ ≠ δ) : c⁻¹ δ = -δ := by
  have h1 : c δ = -δ := (sq_rat hd c).resolve_left hc
  have : c (c⁻¹ δ) = c (-δ) := by
    rw [map_neg, h1, neg_neg, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl
  exact c.injective this

theorem lift_p (h𝔟 : 𝔟 ≠ ⊤) {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) (ρ : Rep p (S.B.R ⧸ FiltrationIdeal₂ S 𝔟 k))
    (hρ : IsTwistedGroupHom (chi S.δ) (Gal S.F) ρ)
    (hstd : Std S.δ S.F₀ S.F S.V S.ρl (Ideal.Quotient.mk (FiltrationIdeal₂ S 𝔟 k)) ρ) {P : Ideal Zb}
    (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : ∃ σ, LL S 𝔟 hkl (loc S.F P) σ ρ := by
  obtain ⟨d, hd0, hd⟩ := S.mod.ok.im
  obtain ⟨P₀, hP₀, g, hg, rfl⟩ := S.pl.cov P hP hp
  have case1 : ∀ g' ∈ Gal S.F₀, g' S.δ = S.δ → ∃ σ, LL S 𝔟 hkl (loc S.F (g' • P₀)) σ ρ := by
    intro g' hg' hgd
    obtain ⟨X, hX⟩ := lift_std S 𝔟 h𝔟 hk hkl ρ hstd hP₀ (mem_gal_adjoinField_iff.2 ⟨hg', hgd⟩)
    exact ⟨_, hX.mono S 𝔟 (loc_le_loc_adjoinField S hP₀ hg')⟩
  by_cases hgd : g S.δ = S.δ
  · exact case1 g hg hgd
  · obtain ⟨c, hc, hcd⟩ := exists_move (not_mem_tr S.mod.ok.tr hd0 hd)
    have hg' : c⁻¹ * g ∈ Gal S.F₀ := (Gal _).mul_mem ((Gal _).inv_mem (gal_anti S.le hc)) hg
    have hgd' : (c⁻¹ * g) S.δ = S.δ := by
      rw [AlgEquiv.mul_apply, (sq_rat hd g).resolve_left hgd, map_neg, inv_move hd hcd, neg_neg]
    obtain ⟨σ, hσ⟩ := case1 _ hg' hgd'
    obtain ⟨σ', hσ'⟩ := lift_conj S 𝔟 h𝔟 hk hkl ρ hρ hd (fixes_generator_of_mem_loc_smul S hP₀ hg') hσ hc
    refine ⟨σ', ?_⟩
    rwa [smul_smul, mul_inv_cancel_left] at hσ'

end lifts
end ArtinGaloisProofs.LiftingIterationStep
