import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Completion

namespace ArthurParameters.Carrier.Flags
open TopologicalSpace Filter RamanujanBound Variety Formal Formal.Example
variable {k : Type} [Field k] {X : Variety k}
variable [IsAlgClosed k] [X.Projective] [X.Integral] (D : Data X) (p : ℕ) [hp : Fact p.Prime] [CharP k p]

theorem Data.exists_sum {U : Opens (Pt D.I)} {x} (h : x ∈ U) {n : ℤ} {f} (hf : f ∈ piece D.w U (p * n)) :
    ∃ (V : _) (l : V ≤ U) (_ : x ∈ V) (d : (Fin X.dim → Fin p) → X.G) (a : _ → X.A) (g : _ → Sec V),
      (∀ β, a β ∈ X.deg (p • d β)) ∧ (∀ β, g β ∈ piece D.w V (n - D.w (d β))) ∧ res l f = ∑ β, g β ^ p * toSec V (a β) := by
  obtain ⟨_, l, ⟨s, rfl, c, B, dvd⟩, m⟩ := (D.space p).exists_chart h
  obtain ⟨u, hu, v, hv, uv⟩ := (D.space p).exists_units ⟨s, rfl, c, B, dvd⟩ n
  obtain ⟨t, ht, st⟩ := exists_inv D.w (le_refl (opens D.I s))
  obtain ⟨z, b⟩ := exists_basis D.I D.w c B dvd.1
  obtain ⟨g, e⟩ := b.2 ⟨res l f * v ^ p, by simpa using SetLike.mul_mem_graded (res_mem D.w l hf) (SetLike.pow_mem_graded p hv)⟩
  choose j a ha ea using fun β : Fin X.dim → Fin p =>
    ((tendsto_id.const_mul_atTop' hp.out.pos).eventually (s.eventually_frac (∏ i, z i ^ (β i : ℕ)))).exists
  refine ⟨_, l, m, fun β => j β • s.deg, a, fun β => u * g β * t ^ j β, fun β => by simpa [mul_smul] using ha β, fun β => by
    simpa [sub_eq_add_neg] using SetLike.mul_mem_graded (SetLike.mul_mem_graded hu (g β).2) (SetLike.pow_mem_graded (j β) ht), ?_⟩
  simp only [← map_pow (chart D.I s D.w), ← map_prod, ea] at e
  have e := congrArg (u ^ p * algebraMap _ (Sec (opens D.I s)) ·) e
  simp only [map_sum, Finset.mul_sum, map_mul, map_pow] at e
  refine .trans (show _ = u ^ p * (res l f * v ^ p) by rw [mul_left_comm, ← mul_pow, uv]; simp) (e.symm.trans (Finset.sum_congr rfl fun β _ => ?_))
  rw [← chart_frac D.w (ha β), ← mul_one (u ^ p), ← one_pow (p * j β), ← st]
  simp only [SetLike.GradeZero.algebraMap_apply, id]
  ring

theorem Data.full : (D.space p).Full where
  generates x := (D.polarises.ample x.1 0).mono fun n ⟨a, m, h⟩ =>
    ⟨toSec ⊤ a, by simpa using toSec_mem (I := D.I) (U := ⊤) D.w m, by simpa [value_eq_zero m]⟩
  separates {x y} ne := by
    obtain ⟨s, a, b⟩ := exists_form (I := y.1.ideal) (J := x.1.ideal) fun l => ne (Subtype.ext (y.2.2.eq_of_ge l))
    obtain ⟨v, hv, n, -, e⟩ := D.exists_pos x.1 s
    exact ⟨n, _, e ▸ toSec_mem D.w (s * v).mem, by simp [value_eq_zero s.mem, value_eq_zero v.mem, a, b, hv]⟩
  exists_frame x := by
    classical
    obtain ⟨B, hB, -⟩ := D.exists_pBasis p x
    obtain ⟨v, hv, e, pos, he⟩ := D.exists_pos x.1 B.s
    have ne : ev (Opens.mem_top x) (toSec ⊤ (B.s * v).val) ≠ 0 := by rw [ev_toSec]; exact value_ne_zero.2 (x.1.isPrime.mul_notMem hB hv)
    refine (exists_frame (𝔛 := D.space p) (m := B.b) pos (he ▸ toSec_mem D.w (B.s * v).mem) (y := fun i => toSec ⊤ (B.u i * v.val))
      (fun i => he ▸ toSec_mem D.w (X.mul_mem (B.u_mem i) v.mem)) (fun z => ne (by rw [z, map_zero])) ?_).imp fun F e => by rwa [e]
    rintro n x F ⟨U, h, f, hf, eF⟩
    obtain ⟨V, l, m, d, a, g, ha, hg, sum⟩ := D.exists_sum p h hf
    choose θ hθ eθ using fun β => exists_roots B v (pow_one p).symm (ha β)
    refine ⟨fun α z => if h : z ∈ V then (D.space p).series h (∑ β, g β * toSec V (θ β α)) else 0, fun α =>
      ⟨V, m, ∑ β, g β * toSec V (θ β α), sum_mem fun β _ => ?_, fun y h => by simp only [h, dite_true]⟩,
      (V.2.eventually_mem m).mono fun z (h : z ∈ V) => ?_⟩
    · have := SetLike.mul_mem_graded (hg β) (toSec_mem D.w (hθ β α))
      rwa [map_add, map_nsmul, he, ← add_assoc, sub_add_cancel, nsmul_eq_mul] at this
    have t (a) : (D.space p).series h (toSec V a) = (D.space p).taylor z (toSec ⊤ a) := (D.space p).series_res le_top h (toSec ⊤ a)
    have eθ (β) := congrArg (fun a => (D.space p).taylor z (toSec ⊤ a)) (eθ β)
    have sum := ((eF z (l h)).symm.trans ((D.space p).series_res l h f).symm).trans (congrArg _ sum)
    have : CharP (D.space p).Series p := charP_of_injective_algebraMap (algebraMap k _).injective p
    simp only [sum, h, dite_true, Form.monomial, map_sum, map_prod, map_mul, map_pow, t] at eθ ⊢
    simp only [sum_pow_char p, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_left_comm, eθ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [← mul_assoc, ← mul_pow]

end ArthurParameters.Carrier.Flags
