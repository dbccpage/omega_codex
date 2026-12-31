import Gln.ArtinConjecture.GaloisFields.LFunctions.HighRankBound.SignTermBound
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Metric
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.A6High
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def laS {r : ℕ} (lg : Fin r → B.P → ℂ) (s : Finset (Fin r)) : List (B.P → ℂ) := (s.sort).map lg
def loS (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) (s : Finset (Fin r)) : List (B.P → ℂ) :=
  med ++ ((sᶜ).sort).map lg

def T0 (e₂ : ℝ) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (k : ℕ) (u : ℂ) : ℂ :=
  W.nu c i (W.ι i) fun cf => auxAt W c i (W.T i ^ e₂) (4 * W.ι i) (W.ι i) k fun gs =>
    HighRankIntegrand W c i a₀ la lo u (((0 : ℂ), cf) :: gs)

lemma main_eq (e₂ : ℝ) (a₀ : B.P → ℂ) (med : List (B.P → ℂ)) {r : ℕ} (lg : Fin r → B.P → ℂ) (u : ℂ) :
    main W c i e₂ (c.R < ·) (sh a₀ u) (med.map (sh · u)) (fun k => sh (lg k) u) =
      ∑ s : Finset (Fin r), (-1) ^ s.card * T0 (W := W) (c := c) (i := i) e₂ a₀ (laS lg s) (loS med lg s) s.card u := by
  unfold main T0
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  congr 1
  funext cf
  rw [aux_eq]
  congr 1
  funext gs
  simp only [HighRankIntegrand, laS, loS, List.map_map, List.map_append, Function.comp_def]
  split_ifs <;> rfl

section
variable {a₀ : B.P → ℂ} {la lo : List (B.P → ℂ)} {x M Km Mb : ℝ} {P₀ nla nlo : ℕ}
  (H : IntegrandHolomorphyHypotheses W c i a₀ la lo x M Km Mb P₀ nla nlo) {e₂ Lk Kν : ℝ}
  (hkc : Continuous (kY (W.T i ^ e₂) (4 * W.ι i))) (hLk : 0 ≤ Lk)
  (hkb : ∀ θ, ‖kY (W.T i ^ e₂) (4 * W.ι i) θ‖ ≤ Lk * (1 + θ ^ 2)⁻¹)
  (hρ : 2 * x + W.ι i / 2 ≤ 4 * W.ι i) (X : MeasureLineHypotheses W c i (W.ι i) Kν) (hσ : |W.ι i| ≤ x)
include H hkc hLk hkb hρ X hσ

theorem T0_reg (k : ℕ) (hlen : (1 + k) * c.R ≤ P₀) (UU : Set ℂ) (hUU : IsOpen UU)
    (hre : ∀ w ∈ UU, 0 ≤ w.re ∧ x ≤ w.re + 2 * W.ι i) :
    DifferentiableOn ℂ (fun u => T0 (W := W) (c := c) (i := i) e₂ a₀ la lo k u) UU ∧
      ∀ u ∈ UU, ‖T0 (W := W) (c := c) (i := i) e₂ a₀ la lo k u‖ ≤ Kν * (BdI Km M P₀ nla nlo * (Kν * Lk) ^ k) := by
  have hK := X.Kn
  have hBd := BdI_nonneg H
  have hAP : ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → m ≤ c.R →
      ContinuousOn (fun q : ℂ × (Fin m → ℝ) => auxAt W c i (W.T i ^ e₂) (4 * W.ι i) (W.ι i) k fun gs =>
        HighRankIntegrand W c i a₀ la lo q.1 (((0 : ℂ), lineConfiguration (W.ι i) π q.2) :: gs)) (UU ×ˢ box W c i m) ∧
      ∀ q ∈ UU ×ˢ box W c i m, ‖auxAt W c i (W.T i ^ e₂) (4 * W.ι i) (W.ι i) k fun gs =>
        HighRankIntegrand W c i a₀ la lo q.1 (((0 : ℂ), lineConfiguration (W.ι i) π q.2) :: gs)‖ ≤ BdI Km M P₀ nla nlo * (Kν * Lk) ^ k := by
    intro m π hπ hm
    have h1 := principal_group_continuousOn_and_norm_le H X hkc hLk hkb hρ hσ k (Fin m → ℝ) UU (box W c i m) (fun z => z.1)
      continuousOn_fst (fun z hz => hre z.1 hz.1) hπ hm (fun z a => ((W.ι i : ℝ) : ℂ) + z.2 a * I)
      (fun a => by fun_prop) (fun z _ a => by simpa using hσ) hlen
    simp only [lineConfiguration]
    exact h1
  refine ⟨?_, fun u hu => ?_⟩
  · apply nu_diff X UU hUU
    · exact fun m π hπ hm => (hAP m π hπ hm).1
    · intro m π hπ hm t ht
      have h1 := true_DP H X hkc hLk hkb hρ hσ k (Fin m → ℝ) UU (box W c i m) hUU (fun z => z.1)
        continuousOn_fst (fun _ _ => differentiableOn_id) (fun z hz => hre z.1 hz.1) hπ hm
        (fun z a => ((W.ι i : ℝ) : ℂ) + z.2 a * I) (fun a => by fun_prop)
        (fun a p _ => by simp only; exact differentiableOn_const _) (fun z _ a => by simpa using hσ) hlen t ht
      simp only [lineConfiguration]
      exact h1
    · exact ⟨_, fun w hw m π hπ hm t ht => (hAP m π hπ hm).2 (w, t) ⟨hw, ht⟩⟩
  · apply nu_le X _ _ (by positivity)
    intro m π hπ hm t ht
    exact (hAP m π hπ hm).2 (u, t) ⟨hu, ht⟩

end

end ArtinGaloisProofs.A6High
