import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Torus
noncomputable section
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.P.LubinTateResidues
open Phase Phase.LT
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : Cover B f κ} {n : ℕ}
  {d : Type} [Fintype d] [DecidableEq d]
local notation "𝕠" => WittVector p κ
variable {F G : (d → L.X) → C} {h : ℕ} {ρ σ : d → B.T} {a b c : d → WittVector p κ} {g : Matrix d d (WittVector p κ)}

@[simp] theorem cen_zero : L.cen (0 : d → 𝕠) = 0 := funext fun _ => zero_smul ..
theorem cen_add : L.cen (a + b) = L.cen a + L.cen b := funext fun _ => add_smul ..
theorem cen_neg : L.cen (-a) = -L.cen a := funext fun _ => neg_smul ..

variable (L d) in
abbrev rd (h : ℕ) : d → B.T := fun _ => L.rad h

theorem rad_rd : Rad (rd L d h) := rad_of_ann fun _ => ann_rad h
theorem admissible_radius_zero (b : d → 𝕠) : L.Adm (rd L d 0) 1 b := adm_one (fun _ => ann_rad 0) (by simp)

variable (L n) in
def Res (h : ℕ) (b : d → 𝕠) (F : (d → L.X) → C) : Idx p d → C :=
  L.op (B.teich n).tm (rd L d 0) (L.aff 1 (-b)) 1 (L.pp (B.teich n).tm (rd L d h) fun x => F (x + L.cen b))

variable (L n) in
abbrev IsAnalyticAtCoset (h : ℕ) (b : d → 𝕠) (F : (d → L.X) → C) : Prop :=
  L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus (rd L d h)) fun x => F (x + L.cen b)

theorem Holo.anAt_frac_of_holo {h'} (H : Holo L n ‖L.rad h‖ G) (l : h ≤ h') (k b) : IsAnalyticAtCoset L n h' b (frac L n G k) :=
  H.an (fun _ => ann_rad h') (fun _ => rad_anti l) k b

theorem converges_principalPart_radius_zero (hF : L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus (rd L d h)) F) : (B.teich n).Conv (rd L d 0) (L.pp (B.teich n).tm (rd L d h) F) :=
  (principalPart_converges rad_rd hF).mono (rad_rd (L := L)).1 fun _ => rad_anti h.zero_le

theorem res_conv (hF : IsAnalyticAtCoset L n h b F) : (B.teich n).Conv (rd L d 0) (Res L n h b F) := op_conv (admissible_radius_zero _) .one (converges_principalPart_radius_zero hF)

theorem res_congr (e : ∀ x ∈ L.torus (rd L d h), F (x + L.cen b) = G (x + L.cen b)) : Res L n h b F = Res L n h b G := by
  rw [Res, principalPart_congr₂ rad_rd e, Res]

theorem res_hol {i : d} (hF : L.IsLaurentAnalyticOn (B.teich n) {i}ᶜ (L.torus (rd L d h)) fun x => F (x + L.cen b)) (α) : Res L n h b F α = 0 := by
  simp [Res, Phase.LT.op, principalPart_eq_zero_of_holomorphic rad_rd hF (i := i)]

theorem res_sum {ι : Type} (s : Finset ι) (c : ι → C) {F : ι → (d → L.X) → C} (hF : ∀ i ∈ s, IsAnalyticAtCoset L n h b (F i)) (α) :
    Res L n h b (fun x => ∑ i ∈ s, c i * F i x) α = ∑ i ∈ s, c i * Res L n h b (F i) α := by
  rw [Res, funext (principalPart_sum₂ rad_rd s c hF)]
  exact op_sum (admissible_radius_zero _) .one s c (fun i hi => converges_principalPart_radius_zero (hF i hi)) α

theorem res_lin (s t : C) (hF : IsAnalyticAtCoset L n h b F) (hG : IsAnalyticAtCoset L n h b G) (α) :
    Res L n h b (fun x => s * F x + t * G x) α = s * Res L n h b F α + t * Res L n h b G α := by
  simpa using res_sum (n := n) (h := h) (b := b) .univ ![s, t] (F := ![F, G]) (by simp [hF, hG]) α

theorem res_le (hF : IsAnalyticAtCoset L n h b F) {M} (k : ∀ x ∈ L.torus (rd L d h), ‖F (x + L.cen b)‖ ≤ M) (α) :
    ‖Res L n h b F α‖ ≤ ‖(B.teich n).tm (mon (rd L d 0) α.1)‖ * M := by
  have := bound_nonneg rad_rd k
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β => (ker_mul_le (admissible_radius_zero _) .one α β _).trans ?_
  gcongr
  refine le_trans ?_ (norm_principalPart_mul_le₂ rad_rd hF k β)
  gcongr
  exact weight_anti (rad_rd (L := L)).1 (fun _ => rad_anti h.zero_le) β

theorem res_tendsto (hF : IsAnalyticAtCoset L n h b F) {u : ℕ → (d → L.X) → C} (hu : ∀ᶠ N in atTop, IsAnalyticAtCoset L n h b fun x => u N x * F x) {t : C}
    (k : ∀ δ > 0, ∀ᶠ N in atTop, ∀ x ∈ L.torus (rd L d h), ‖u N (x + L.cen b) - t‖ ≤ δ) (α) :
    Tendsto (fun N => Res L n h b (fun x => u N x * F x) α) atTop (𝓝 (t * Res L n h b F α)) := by
  obtain ⟨M, hM⟩ := IsLaurentAnalyticOn.bdd rad_rd.dom hF
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, e⟩ := exists_pos_mul_lt hε (‖(B.teich n).tm (mon (rd L d 0) α.1)‖ * M)
  filter_upwards [hu, k δ hδ] with N hu k
  have := res_le (n := n) (F := fun x => 1 * (u N x * F x) + -t * F x)
    (((IsLaurentAnalyticOn.const _).mul rad_rd.dom hu).add ((IsLaurentAnalyticOn.const _).mul rad_rd.dom hF)) (M := δ * M) (fun x hx => by
      rw [one_mul, ← add_mul, ← sub_eq_add_neg, norm_mul]; gcongr; exacts [k x hx, hM x hx]) α
  rw [res_lin _ _ hu hF, one_mul, neg_mul, ← sub_eq_add_neg] at this
  rw [dist_eq_norm]; linarith

theorem res_add (hF : IsAnalyticAtCoset L n h (a + b) F) : Res L n h (a + b) F =
    L.op (B.teich n).tm (rd L d 0) (L.aff 1 (-b)) 1 (Res L n h a fun x => F (x + L.cen b)) := by
  simp only [Res, add_assoc, ← cen_add]
  rw [op_op (admissible_radius_zero _) .one (admissible_radius_zero _) .one (converges_principalPart_radius_zero hF), op_fn (admissible_radius_zero _) .one (converges_principalPart_radius_zero hF)]
  simp [aff_one, cen_add, add_assoc]

theorem res_small (ha : ∀ i, (p : 𝕠) ^ h ∣ a i) (hF : IsAnalyticAtCoset L n h a F) : Res L n h a F = L.pp (B.teich n).tm (rd L d h) F := by
  have A : L.Adm (rd L d h) 1 (-a) := adm_one (fun _ => ann_rad h) (by simpa)
  rw [Res, op_indep (admissible_radius_zero _) .one A, op_principalPart₂ A .one hF]
  simp [aff_one, cen_neg]

theorem res_period (ha : ∀ i, (p : 𝕠) ^ h ∣ a i) (hF : IsAnalyticAtCoset L n h (a + b) F) : Res L n h (a + b) F = Res L n h b F := by
  rw [res_add hF, res_small ha (by simpa only [IsAnalyticAtCoset, cen_add, add_assoc] using hF)]; rfl

theorem op_res_self (hF : IsAnalyticAtCoset L n h b F) : L.op (B.teich n).tm (rd L d 0) (L.aff 1 b) 1 (Res L n h b F) =
    L.pp (B.teich n).tm (rd L d h) fun x => F (x + L.cen b) := by
  rw [Res, op_op (admissible_radius_zero _) .one (admissible_radius_zero _) .one (converges_principalPart_radius_zero hF)]
  simpa [aff_one, cen_neg] using principalPart_fn_eq_self (L := L.toLT) rad_rd (converges_principalPart_radius_zero hF)

theorem aff_add (x) : L.aff g c (x + L.cen b) = L.aff g 0 x + L.cen (g *ᵥ b + c) := by simp [← aff_one, aff_aff]

theorem op_shift {m : (d → L.X) → B.T} (hσ : ∀ b, L.Adm σ g b) (h1 : ∀ b, L.Adm σ 1 b) (hρ : L.Adm ρ g 0) (le : ∀ i, ‖ρ i‖ ≤ ‖σ i‖)
    (hm : L.IsMul m) (hm' : L.IsMul fun x => m (x + L.cen b)) (hF : L.IsLaurentAnalyticOn (B.teich n) .univ (L.torus ρ) F) :
    L.op (B.teich n).tm σ (L.aff g c) m (L.op (B.teich n).tm (rd L d 0) (L.aff 1 (-(g *ᵥ b + c))) 1 (L.pp (B.teich n).tm ρ F)) =
      L.op (B.teich n).tm (rd L d 0) (L.aff 1 (-b)) 1
        (L.pp (B.teich n).tm ρ fun x => (B.teich n).tm (m (x + L.cen b)) * F (L.aff g 0 x)) := by
  have t := (principalPart_converges hρ.rad hF).mono hρ.rad.1 le
  rw [← op_principalPart₂ hρ hm' hF, op_indep hρ hm' (hσ 0), op_indep (admissible_radius_zero _) .one (h1 _), op_indep (admissible_radius_zero _) .one (h1 _),
    op_op (hσ _) hm (h1 _) .one t, op_op (h1 _) .one (hσ _) hm' t]
  simp only [aff_aff]
  simp [aff_one, cen_neg, Matrix.mulVec_neg]

theorem res_mul {m : (d → L.X) → B.T} (hm : ∀ b, L.IsMul fun x => m (x + L.cen b)) (hF : IsAnalyticAtCoset L n h b F) :
    L.op (B.teich n).tm (rd L d 0) (L.aff 1 0) m (Res L n h b F) = Res L n h b fun x => (B.teich n).tm (m x) * F x := by
  simpa [Res] using op_shift (c := 0) (m := m) admissible_radius_zero admissible_radius_zero (adm_one (fun _ => ann_rad h) (by simp)) (fun _ => rad_anti h.zero_le)
    (by simpa using hm 0) (hm b) hF

end ArtinSoluble.P.LubinTateResidues
