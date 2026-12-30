import Gln.GaussianModel.Cohomology.Variety.FibreSquare
import Gln.GaussianModel.Cohomology.Variety.ZeroCycles
import Gln.GaussianModel.Cohomology.Variety.Bertini
import Gln.GaussianModel.Cohomology.CommutingProjectors.Main

noncomputable section

namespace GaussianCohomology.Spread

open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace

variable {k R S : Type} [Field k] [OpField R] [Algebra k R] [OpField S] [Algebra k S] {T X : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth]
  {h : X.G} (D : X.Double h) [D.cover.IsSmooth] {n : ℕ}

variable (R) in
def odd : CorrespondenceSpace D.cover D.cover R := (2⁻¹ : ℝ) • (Δ _ - graph D.inv)

omit [X.IsSmooth] [D.cover.IsSmooth] in
theorem push_inv (x : ClassSpace D.cover R) : push D.inv x = pull D.inv x := push_eq_pull D.inv_comp_inv D.inv_comp_inv x

section

omit [X.IsSmooth]

theorem transpose_inv : (graph D.inv : CorrespondenceSpace _ _ R)ᵀ = graph D.inv := by
  rw [CorrespondenceSpace.graph, transpose_push, Motive.push_iso _ D.inv D.inv]; simp

theorem pull_inv (φ : CorrespondenceSpace T D.cover R) : pull ((Map.id T).prodMap D.inv) φ = graph D.inv ⊚ φ := by rw [← transpose_graph_comp, transpose_inv]

theorem inv_comp_odd : graph D.inv ⊚ odd R D = -odd R D := by simp [odd, graph_comp_graph, ← smul_neg]

theorem isProj_odd : IsProj (odd R D) := ⟨by simp [odd, graph_comp_graph]; module, by simp [odd, transpose_inv]⟩

end

theorem mult_comp_inv (a : ClassSpace X R) : mult (pull D.proj a) ⊚ graph D.inv = graph D.inv ⊚ mult (pull D.proj a) := by rw [mult_comp_graph, pull_pull, D.proj_comp_inv]

theorem exists_pull_proj {b : ClassSpace D.cover R} (even : pull D.inv b = b) : ∃ a, pull D.proj a = b := by
  obtain ⟨u, hu⟩ : ∃ u : ClassSpace X R, u * (1 + twist (-h) 1) = 1 := by
    have pow (n : ℕ) : ((1 - twist (-h)) ^ n : ClassSpace X R →L[ℝ] _) 1 = (1 - twist (-h) 1) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => simp [pow_succ', ih, sub_mul, twist_mul]
    have nil : IsNilpotent (1 - twist (-h) 1 : ClassSpace X R) := ⟨X.dim + 1, by rw [← pow, one_sub_twist_pow _ (by simp)]; rfl⟩
    refine IsUnit.exists_left_inv ?_
    convert nil.neg.isUnit_add_left_of_commute ((two_ne_zero (α := ℝ)).isUnit.map (algebraMap ℝ (ClassSpace X R))) (.all ..) using 1
    rw [map_ofNat]; ring
  have := congr(app $(D.pull_diagonal (R := R)) b)
  simp only [← Δ_def, map_add, add_apply, pull_prodMap, app_comp, app_graph, app_Δ, app_transpose_graph, app_push, push_inv, pull_id, pull_mul, even, pull_twist, pull_one,
    D.inv_deg] at this
  replace hu := congr(pull D.proj $hu)
  simp only [pull_mul, map_add, pull_twist, pull_one, map_neg] at hu
  exact ⟨u * push D.proj b, by rw [pull_mul, this]; linear_combination b * hu⟩

theorem exists_odd (ψ : CorrespondenceSpace T D.cover R) (y : ClassSpace T R) :
    ∃ δ, pull D.inv δ = -δ ∧ ∀ a, (pull D.proj a * δ) ⬝ δ = (y ⊠ y) ⬝ ψᵀ ⊚ odd R D ⊚ mult (pull D.proj a) ⊚ ψ := by
  refine ⟨app (odd R D) (app ψ y), by rw [← push_inv, ← app_graph, ← app_comp, inv_comp_odd]; simp, fun a => ?_⟩
  have comm : odd R D ⊚ mult (pull D.proj a) = mult (pull D.proj a) ⊚ odd R D := by simp [odd, mult_comp_inv]
  rw [dot_comm (y ⊠ y), dot_box, app_comp, app_dot ψᵀ, transpose_transpose, ← app_mult, ← app_comp (odd R D), ← comm, dot_comm, app_dot, (isProj_odd D).symm,
    ← app_comp, (isProj_odd D).idem', dot_comm]
  simp only [app_comp]

variable [Infinite k]

theorem isCov_map [IsHard (lin R)] {e : CorrespondenceSpace X X R} (p : IsProj e) (cov : IsCov e) (j : R →ₒ[k] S) : IsCov (map j.alg e) := by
  obtain ⟨b, y, -, -, e⟩ := (p.map (toClosure k R)).exists_squares (one_mul 1) (by simpa using cov.closure)
  refine .of_map (toClosure k S) ?_
  rw [ClassSpace.map_map, ← Emb.alg_comp, ← j.closure_comp, Emb.alg_comp, ← ClassSpace.map_map, e, one_smul, map_sum]
  exact .sum fun i _ => by rw [map_cross]; exact .square _

theorem exists_zeroCycle (p : X.PureDim n) : ∃ z ∈ zeroCycles X R, ∀ a, odd R D ⬝ mult (pull D.proj a) = z ⬝ a := by
  let δ := (Map.id D.cover).pair (.id _)
  refine ⟨push D.proj (pull δ (odd R D)), ?_, fun a => by rw [mult_def, dot_push, push_dot]⟩
  have a := push_mem_zeroCycles D.proj (diagonal_mem_zeroCycles (R := R) (p.cover D))
  have b := diagonal_mem_zeroCycles (R := R) p
  simp only [odd, map_smul, map_sub, Δ_def]
  refine Submodule.smul_mem _ _ (sub_mem a ?_)
  have e := congr(push D.proj (pull δ $(D.pull_diagonal (R := R))))
  rw [pull_pull, show (D.proj.prodMap D.proj).comp δ = ((Map.id X).pair (.id X)).comp D.proj by simp [δ, Map.prodMap], ← pull_pull, push_pull_eq_mul,
    D.push_proj_one, mul_add, mul_twist, mul_one, twist_zeroCycle b, map_add, map_add, ← map_neg,
    show D.proj.deg (-h) = ((Map.id _).pair D.inv).deg ((D.proj.comp (fst ..)).deg (-h)) from congr(($(Map.fst_pair (.id _) D.inv)).deg (D.proj.deg (-h))).symm,
    push_twist, pull_twist, show δ.deg ((D.proj.comp (fst ..)).deg (-h)) = D.proj.deg (-h) from congr(($(Map.fst_pair (.id _) (.id D.cover))).deg (D.proj.deg (-h))),
    push_twist] at e
  have c := (Submodule.add_mem_iff_right _ a).1 (e ▸ add_mem b b)
  rwa [← twist_zeroCycle c h, twist_twist, add_neg_cancel, twist_zero] at c

theorem isCov_odd [IsHard (lin R)] (p : X.PureDim n) {g : X.G} (hg : X.Ample g)
    (dense : ∀ μ : CorrespondenceSpace D.cover D.cover R →L[ℝ] ℝ, (∀ G, μ (pull ((Map.id _).prodMap D.inv) G) = -μ G) → (∀ b, μ (mult b) = 0) → ∀ G, μ G = 0)
    (j : R →ₒ[k] S) {δ : ClassSpace D.cover S} (neg : pull D.inv δ = -δ) {c : ℝ} (pos : 0 < c)
    (square : ∀ a, (pull D.proj (map j.alg a) * δ) ⬝ δ = c * (logLine g ^ n) ⬝ a) : IsCov (odd R D) := by
  obtain ⟨z, mem, hz⟩ := exists_zeroCycle (R := R) D p
  obtain ⟨l, rfl⟩ := zeroCycle_eq_sum p hg mem
  have idem := idempotents_components X R
  rw [show odd R D = ∑ C : X.Component, mult (pull D.proj (ord R C.1.sheaf)) ⊚ odd R D by
    rw [← sum_apply, ← map_sum, ← map_sum, ← map_sum, idem.complete]; simp]
  refine .sum fun C _ => ?_
  have deg := chi_chern_pow_pos (R := R) p hg C
  have uu : _ = _ := idem.idem C
  replace hz (a) : odd R D ⬝ mult (pull D.proj (ord R C.1.sheaf * a)) = l C * (logLine g ^ n) ⬝ (ord R C.1.sheaf * a) := by
    rw [hz, map_sum, sum_apply, Fintype.sum_eq_single C fun B ne => ?_] <;>
      rw [chern_pow_eq_mul, dot_def, smul_mul_assoc, mul_assoc, ← mul_assoc (ord R _)]
    · rw [uu, map_smul, smul_eq_mul, dot_def]
    · simp [idem.ortho ne]
  beta_reduce at uu
  generalize ord R C.1.sheaf = u at *
  have comm : odd R D ⊚ mult (pull D.proj u) = mult (pull D.proj u) ⊚ odd R D := by simp [odd, mult_comp_inv]
  have proj : IsProj (mult (pull D.proj u) ⊚ odd R D) := ⟨by
    rw [CorrespondenceSpace.comp_assoc, ← CorrespondenceSpace.comp_assoc _ _ (odd R D), comm, CorrespondenceSpace.comp_assoc, (isProj_odd D).idem, ← CorrespondenceSpace.comp_assoc, ← mult_mul, ← pull_mul, uu],
    by simp [(isProj_odd D).symm, comm]⟩
  have left : graph D.inv ⊚ mult (pull D.proj u) ⊚ odd R D = -(mult (pull D.proj u) ⊚ odd R D) := by
    rw [← CorrespondenceSpace.comp_assoc, ← mult_comp_inv, CorrespondenceSpace.comp_assoc, inv_comp_odd, map_neg]
  replace hz (a) : mult (pull D.proj u) ⊚ odd R D ⬝ mult (pull D.proj a) = l C * (logLine g ^ n) ⬝ (u * a) := by
    rw [comp_dot, transpose_mult, ← mult_mul, ← pull_mul, hz]
  clear comm
  generalize mult (pull D.proj u) ⊚ odd R D = e at *
  have right : e ⊚ graph D.inv = -e := by simpa [proj.symm, transpose_inv] using congr($leftᵀ)
  obtain ⟨w, neg, square⟩ : ∃ w : ClassSpace D.cover S, pull D.inv w = -w ∧ ∀ a, (pull D.proj (map j.alg a) * w) ⬝ w = c * (logLine g ^ n) ⬝ (u * a) :=
    ⟨pull D.proj (map j.alg u) * δ, by simp [neg], fun a => by
      conv_rhs => rw [← square, ← uu]
      simp only [dot_def, ClassSpace.map_mul, pull_mul]; ring_nf⟩
  let μ := dot e - (l C / c) • dot (w ⊠ w) ∘L map j.alg
  have left (G) : μ (graph D.inv ⊚ G) = -μ G := by
    simp [μ, dot_comm e, dot_comm (w ⊠ w), comp_dot _ (graph D.inv), transpose_inv, left, push_inv, neg]; ring
  have right (G) : μ (G ⊚ graph D.inv) = -μ G := by
    simp [μ, dot_comm e, dot_comm (w ⊠ w), comp_dot' (graph D.inv), transpose_inv, right, push_inv, neg]; ring
  have imitate (G) : e ⬝ G = l C / c * (w ⊠ w) ⬝ map j.alg G := sub_eq_zero.1 <| dense μ (fun G => pull_inv D G ▸ left G) (fun b => by
    obtain ⟨a, ha⟩ := exists_pull_proj D (b := b + pull D.inv b) (by simp [add_comm])
    have same := congr(μ $(mult_comp_graph b D.inv))
    have zero : μ (mult (pull D.proj a)) = 0 := by simp [μ, hz, dot_comm (w ⊠ w), dot_box, square, field]
    simp only [left, right, ha, map_add] at same zero
    linarith) G
  have cov (ε : ℝ) (le : 0 ≤ ε * l C) : IsCov (ε • e) :=
    ((IsCov.square w).smul (div_nonneg le pos.le)).of_imitates j fun G => by simp [imitate]; ring
  refine one_smul ℝ e ▸ cov 1 (not_lt.1 fun lt => ?_)
  have := proj.trace_nonneg (by simp) (cov (-1) (by linarith))
  rw [← dot_Δ, ← mult_one, ← pull_one D.proj, hz, mul_one, dot_def, ← chern_pow_eq_mul] at this
  nlinarith

end GaussianCohomology.Spread
