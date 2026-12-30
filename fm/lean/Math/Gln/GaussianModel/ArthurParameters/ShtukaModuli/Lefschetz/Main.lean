import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Generation
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Powers
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Lefschetz.Veronese
import Gln.GaussianModel.Ramanujan.Laminations.Product.Pullback

namespace ArthurParameters.Carrier
open RamanujanBound Variety Flags
variable {k Γ : Type} [Field k] {X Y : Variety k} [Group Γ] {C : X.Covering Γ} {c : ℕ}

theorem Flags.IsVeronese.flag {f : Map X Y} {h : Y.G} (V : IsVeronese f h) (onto : f.pt.Surjective) {I : Ideal X.A} {J : Ideal Y.A}
    (zeros : ∀ x, f.pt x ∈ Y.zeros J ↔ x ∈ X.zeros I) (F : Flag X I (f.deg h) c) : Nonempty (Flag Y J h c) := by
  let ι := {i : F.ι × X.Form × Y.Form // f.form i.2.2 = i.2.1 * F.s i.1}
  choose t m e using fun (i : ι) j => V.onto (g := h + i.1.2.2.deg) (X.mul_mem i.1.2.1.mem (F.mem i.1.1 j)
    (by rw [map_add, ← f.form_deg, i.2]; exact add_left_comm ..))
  have max {x} (h : IsMax (f.pt x)) : IsMax x := fun y l => V.le_iff.1 (h (f.pt_mono l))
  have chart {i : ι} {x} := (mem_pt (x := x) i.2).not.trans not_or
  have zero {i : ι} {j x y} (h : i.1.2.2.val ∉ (f.pt x).ideal) (l : f.pt y ≤ f.pt x) : t i j ∈ (f.pt y).ideal ↔ F.t i.1.1 j ∈ y.ideal := by
    rw [f.mem_pt (m i j), e, y.isPrime.mul_mem_iff_mem_or_mem, or_iff_right (chart.1 (mt (@l _) h)).1]
  refine ⟨ι, (·.1.2.2), t, m, fun {x} z mx => ?_, fun {i x y} z mx h l => ?_, fun {i i' j x y} z mx h h' l lt => ?_⟩ <;> obtain ⟨x, rfl⟩ := onto x
  · obtain ⟨i, hi⟩ := F.cover ((zeros x).1 z) (max mx)
    obtain ⟨u, s, hu, e⟩ := V.exists_mul x (F.s i)
    exact ⟨⟨(i, u, s), e⟩, chart.2 ⟨hu, hi⟩⟩
  all_goals obtain ⟨y, rfl⟩ := onto y
  · simpa only [zeros, zero h l] using F.cut ((zeros x).1 z) (max mx) (chart.1 h).2 (V.le_iff.1 l)
  rw [f.mem_pt (sub_mem (Y.mul_mem i'.1.2.2.mem (m i j) rfl) (Y.mul_mem i.1.2.2.mem (m i' j)))]
  convert y.ideal.mul_mem_left (i.1.2.1.val * i'.1.2.1.val)
    (F.agree ((zeros x).1 z) (max mx) (chart.1 h).2 (chart.1 h').2 (V.le_iff.1 l) fun j hj => (zero h l).1 (lt j hj)) using 1
  simp only [map_sub, map_mul, e, ← f.form_val, i.2, i'.2, Form.val_mul]; ring

theorem Flags.lefschetz_of_arrow {D : Y.Covering Γ} (f : C.Arrow D) [f.Linear] (group : ∀ γ, f.group γ = γ) (L : D.Lefschetz) : C.Lefschetz := by
  refine ⟨fun φ ρ hp x z => ?_⟩
  obtain ⟨c, hc, ⟨F⟩⟩ := L.out φ ρ hp _ (f.mem_Z z)
  exact ⟨f.form c, (f.mem_pt c.mem).not.1 hc, F.n, f.deg F.deg, fun i => f.back (F.frame i), fun i => f.back (F.coord i),
    fun i => f.back_mem (F.frame_mem i), fun i => by simpa using f.back_mem (F.coord_mem i),
    fun γ i => by rw [f.shift_back, group, F.frame_shift, f.back_mul, f.back_toGerms, map_one],
    fun γ i => by rw [f.shift_back, group, F.coord_shift, f.back_mul, f.back_toGerms, map_one],
    by simp only [← f.back_mul, ← map_sum, F.frame_coord, f.back_toGerms, Map.form_val]⟩

theorem Flag.lefschetz [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] [Formal.IsLocallyFinite k p] [X.Projective] [X.Integral] [IsDomain X.A]
    {H : X.G} (F : Flag X C.I H c) (ample : X.Ample H) (smooth : X.SmoothAlong C.I) (lef : X.WeakLefschetz₃ C.I) (dim_eq : X.dim = 2 + c)
    (dim_le : ∀ x ∈ C.Z, x.dim ≤ 2) : C.Lefschetz := by
  obtain ⟨Y, f, w, _, linear, pol, rfl, V⟩ := exists_veronese ample (by omega)
  have := V.injective.isDomain
  have := Integral.of_point (f.pt X.generic)
  have zeros (x) : f.pt x ∈ Y.zeros (Y.vanishing (f.pt '' C.Z)) ↔ x ∈ C.Z := by
    rw [zeros_vanishing (f.isClosedMap _ (isClosed_zeros _))]; exact V.points.injective.mem_set_image
  obtain ⟨D, e⟩ := exists_data p (V.flag V.surjective zeros F).some pol (V.surjective.forall.2 fun x z => V.smooth (smooth x ((zeros x).1 z)))
    (V.weakLefschetz_of_map (lef.of_zeros_eq (Set.ext fun x => (zeros x).symm.trans f.le_pt))) (V.dim_eq.trans dim_eq)
    (V.surjective.forall.2 fun x z => (V.dim_pt x).trans_le (dim_le x ((zeros x).1 z)))
  rw [← e] at zeros
  have inv (x) : V.points.symm (f.pt x) = x := V.points.symm_apply_apply x
  let C' : Y.Covering Γ := ⟨D.I, fun x y => C.move (V.points.symm x) (V.points.symm y), fun {x _ _} z a b => C.move_mul
    (by obtain ⟨x, rfl⟩ := V.surjective x; exact (inv x).symm ▸ (zeros x).1 z) (V.points.symm.monotone a) (V.points.symm.monotone b)⟩
  obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (zeros_subset_iff.1 fun x z => f.le_pt.1 ((zeros x).2 z)) (Ideal.fg_of_isNoetherianRing _)
  let a : C.Arrow C' := ⟨f, .id Γ, n, le, fun _ _ => by simp [C', inv]⟩
  have : a.Linear := linear
  exact lefschetz_of_arrow a (fun _ => rfl) ((D.full p).lefschetz (D.model p) C' rfl)

end ArthurParameters.Carrier
