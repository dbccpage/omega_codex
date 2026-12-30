import Gln.GaussianModel.Cohomology.Motive.Cohomology
import Gln.GaussianModel.Cohomology.Weil.HyperplaneSection

namespace GaussianCohomology.Weil

open RamanujanBound Variety GaussianFoundations.Laurent ClassSpace CorrespondenceSpace Motive

variable {k R : Type} [Field k] [Infinite k] [OpField R] [Algebra k R] [IsHard (lin R)] {T X : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth]
  {d : ℕ} {f : X.Form} (p : X.PureDim d) (v : X.Embeds f.deg) (tr : f.Transversal)
include p v tr

theorem pull_hyperplane {φ : CorrespondenceSpace T X R} (z : mult (logLine f.deg) ⊚ φ = 0) : pull ((Map.id T).prodMap (X.cutMap (.span {f.val}))) φ = 0 := by
  induction d generalizing X with
  | zero =>
    exact congr($(ext_sheaf (S := .id ℝ (ClassSpace (T.prod (X.cut (.span {f.val}))) R)) (T := 0) fun E _ => cl_of_null <| E.null_iff.2 <|
      Set.eq_empty_of_forall_notMem fun y _ => tr.notMem_of_pureDim p _ ((X.range_pt_cut _).le ⟨(snd ..).pt y, rfl⟩ (Ideal.mem_span_singleton_self _))) _)
  | succ d ih =>
    have := tr.isSmooth
    obtain ⟨G, e, trG⟩ := (v.cut (.span {f.val})).exists_transversal
    have := ih (tr.pureDim p) (e ▸ v.cut _) trG (φ := (graph (X.cutMap (.span {f.val})))ᵀ ⊚ φ) <| by
      have := congr(($(mult_comp_graph (logLine f.deg : ClassSpace X R) (X.cutMap (.span {f.val}))))ᵀ ⊚ φ)
      simp only [transpose_comp, transpose_mult, comp_assoc, z, map_zero, pull_logLine] at this
      exact e ▸ this.symm
    exact pull_of_axis tr e trG z (by simpa [transpose_graph_comp, Map.prodMap] using this)

variable [(X.cut (.span {f.val})).IsSmooth]

local notation "𝔦" => cutMap X (Ideal.span {Form.val f})

theorem restrict_tfae (φ : CorrespondenceSpace T X R) : [mult (logLine f.deg) ⊚ φ = 0, (graph 𝔦)ᵀ ⊚ φ = 0, graph 𝔦 ⊚ (graph 𝔦)ᵀ ⊚ φ = 0].TFAE := by
  tfae_have 1 → 2 := fun z => (transpose_graph_comp ..).trans (pull_hyperplane p v tr z)
  tfae_have 2 → 3 := fun z => by rw [z, map_zero]
  tfae_have 3 → 1 := fun z => by
    obtain ⟨u, e⟩ := dvd_logLine (R := R) f.deg
    rw [e, mul_comm, ← push_pull_divisor (Map.cuts_cutMap _) tr.regularSeq, pull_one, mult_mul, mult_push]
    simp [z]
  tfae_finish

theorem hyperplane_odd {o : ClassSpace T R} (O : IsOrigin o) (u : oddPart X o) :
    [mult (logLine f.deg) ⊚ u.1 = 0, (graph 𝔦)ᵀ ⊚ u.1 = 0, ∀ w : oddPart X o, (graph 𝔦)ᵀ ⊚ u.1 ⬝ (graph 𝔦)ᵀ ⊚ w.1 = 0].TFAE := by
  convert restrict_tfae p v tr u.1 using 4
  simp only [dot_comm ((graph 𝔦)ᵀ ⊚ u.1), comp_dot, transpose_transpose]
  exact ⟨fun h => congrArg Subtype.val (O.odd_eq_zero (u := appOdd o (graph 𝔦) (appOdd o (graph 𝔦)ᵀ u)) fun w => (dot_comm ..).trans (h w)),
    fun z _ => by rw [z, map_zero]⟩

theorem hyperplane_even (x : ClassSpace X R) : [logLine f.deg * x = 0, pull 𝔦 x = 0, ∀ y, pull 𝔦 x ⬝ pull 𝔦 y = 0].TFAE := by
  obtain ⟨t, e⟩ : ∃ t : ClassSpace (space k Unit) R, chi t = 1 := ⟨_, chi_chern_space_pow (n := 0) (by simp)⟩
  have zero {Y : Variety k} [Y.Projective] [Y.IsSmooth] (y : ClassSpace Y R) : t ⊠ y = 0 ↔ y = 0 :=
    ⟨fun z => by simpa [e] using congr(push (snd ..) $z), fun z => by rw [z, map_zero]⟩
  have := restrict_tfae p v tr (t ⊠ x)
  simp only [comp_box, zero, app_mult, app_graph, app_transpose_graph] at this
  convert this using 4
  simp only [← push_dot]
  exact ⟨eq_zero_of_dot _, fun z => by simp [z]⟩

end GaussianCohomology.Weil
