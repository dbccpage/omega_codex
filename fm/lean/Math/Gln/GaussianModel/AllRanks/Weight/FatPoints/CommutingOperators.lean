import Gln.GaussianModel.AllRanks.Weight.FatPoints.Limit
import Gln.GaussianModel.QuaternionForms.Rings.Action.CommutingActions
import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Measure

noncomputable section

namespace Grand.Weight

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms FunField MeasureTheory Set

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G} {z : Laurent.Frame} {γ : Type*} [MulAction 𝔖 γ] {x : γ}

section
variable (H : Act.Family (𝒪 E)) [Nominal γ]

theorem move_apart (x : γ) : move H.out x ⫫ H.f := apart_frame_iff.2 (by simpa [H.range_out] using lies_move H.out (Nominal.lies x))

theorem exists_move_of_apart (h : x ⫫ H.f) : ∃ y, move H.out y = x := by
  obtain ⟨a, o, l⟩ := h.exists_frame
  choose b e using fun n => H.range_out.ge (Frame.lies_iff.1 (apart_frame_iff.1 o) ⟨n, rfl⟩)
  obtain ⟨g, k⟩ := Frame.exists_smul_eq ⟨b, fun m n h => a.injective (by rw [← e, h, e])⟩ a
  refine ⟨g⁻¹ • x, (move_eq H.out (l.image g⁻¹) ?_).trans (smul_inv_smul g x)⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  simp [← Frame.smul_eq_iff.1 k, e]

theorem exists_spectrum (one : H.e = 1) (mem : ∀ c, c ⫫ H.f → c ∈ H.s) : ∃ (ι : 𝒪 E →ᵣ H.Hull) (μ : Measure (Pt H.Hull)), IsProbabilityMeasure μ ∧
    (∀ c, H.val (ι c) = move H.out c) ∧ (∀ᵐ x ∂μ, x ∈ Pt.above ι) ∧ ∀ q, len (H.val q : E) = ∫⁻ x, x.len q ∂μ := by
  choose i e using fun c => H.exists_val (mem _ (move_apart H c))
  have m := moveHom_apply (A := 𝒪 E) H.out
  let ι : 𝒪 E →ᵣ H.Hull := ⟨.mk' ⟨⟨i, H.injective (by rw [e, ← m, map_one, H.val_one, one])⟩, fun _ _ => H.injective (by simp only [map_mul, e, ← m])⟩
    fun _ _ => H.injective (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add, e, ← m]), fun g c => H.injective <|
      show H.val (i _) = H.val (g • i c) by rw [H.val_smul, e, e, move_smul _ fun s => (H.twist_out g s).symm]⟩
  obtain ⟨χ, p, j, -, -, o, c⟩ := H.exists_act (z := ()) apart_unit
  have : χ.Unital := ⟨by rw [c, H.val_one, one]; exact map_one (moveHom j)⟩
  refine ⟨ι, χ.measure, inferInstance, e, Act.ae_mem_above (z := p) fun a h => ?_, fun q => ?_⟩
  · rw [χ.map_one, mul_one, c, show H.val (ι a) = _ from e a, Act.move_move]; exact move_eq_self _ (apart_frame_iff.1 h) o
  obtain ⟨g, h⟩ := exists_apart_copy q χ
  obtain ⟨k, a⟩ := exists_move_eq j (H.val (g • q))
  have := Act.len_apply h
  rw [c, a] at this
  simpa only [H.val_smul, 𝒪.coe_smul, len_smul, ← Pt.len_hom, map_smul] using this

end

namespace Division

variable {X : (lin E).Sub Unit} {e π π' : 𝒪 E} (h : Division X e π)
include h

theorem smul (g : 𝔖) : Division (g • X) (g • e) (g • π) := ⟨h.along.smul g, by rw [← smul_mul', h.left], by rw [← smul_mul', h.right]⟩

theorem unique (k : Division X e π') : π' = π := by
  rw [← k.left, ← h.right, mul_assoc, k.left]; exact 𝒪.ext (k.along.mul_of_le h.along le_rfl)

theorem apart (a : X ⫫ x) (b : e ⫫ x) : π ⫫ x := a.of₂ b fun g p q => h.unique (by simpa only [p, q] using h.smul g)

theorem rank : ‖(e : E)‖ = 1 - rk X := h.along.rank ▸ le_antisymm
  (by simpa only [← 𝒪.coe_mul, h.right] using rank_mul_le_left (π : E) e) (by simpa only [← 𝒪.coe_mul, h.left] using rank_mul_le_left (e : E) π)

end Division

variable {φ : E →ᵥ E'} {Φ : F.FatPoint φ z}

theorem Exact.commute (h : Exact Φ) {A B e f π ρ} (a : F.var.Subbundle₃ A) (b : F.var.Subbundle₃ B) (p : Division (Φ.ker A) e π) (q : Division (Φ.ker B) f ρ)
    (o : (A, e) ⫫ (B, f)) (x : (A, e) ⫫ z) (y : (B, f) ⫫ z) : Commute π ρ := by
  simp only [prod_apart, apart_prod] at o x y
  have c := (p.apart (Φ.ker_apart x.1 o.2.1 y.2.symm) o.2.2).comm
  have d := (q.apart (Φ.ker_apart y.1 o.1.2.symm x.2.symm) o.2.2.symm).comm
  have i := sup_apart x.1 y.1
  obtain ⟨t, k⟩ := exists_projAlong (Φ.ker (A ⊔ B))
  have u := p.along.mul_of_le k (Φ.mono x.1 i le_sup_left)
  have w := q.along.mul_of_le k (Φ.mono y.1 i le_sup_right)
  have l : e * f * (π * ρ) = π * ρ := by rw [c.symm.mul_mul_mul_comm, p.left, q.left]
  have r : e * f * (ρ * π) = ρ * π := by rw [o.2.2.comm.eq, d.symm.mul_mul_mul_comm, p.left, q.left]
  replace l : (e * f * (π * ρ) : E') = π * ρ := congrArg 𝒪.val l
  replace r : (e * f * (ρ * π) : E') = ρ * π := congrArg 𝒪.val r
  obtain ⟨s, m⟩ := exists_mul_of_rank (a := (e * f : E')) (b := t) <| le_trans (by
    rw [mul_assoc, l, ← mul_assoc, u, w, k.rank, (h _ (Class.sup _ a b) i).1, corank_sup o.1.1, (𝒪.coe_apart (𝒪.coe_apart o.2.2.symm).symm).rank_mul,
      p.rank, q.rank, (h _ a x.1).1, (h _ b y.1).1]) (rank_mul_le_left _ (π * ρ : E'))
  refine 𝒪.ext (l.symm.trans (.trans ?_ r))
  rw [m, mul_assoc s, mul_assoc s, mul_assoc t, mul_assoc t, l, r]; simp only [← mul_assoc t, u, w]

theorem Exact.exists_family (h : Exact Φ) : ∃ H : Act.Family (𝒪 E'), H.f = z ∧ H.e = 1 ∧ (∀ c, c ⫫ z → c ∈ H.s) ∧
    ∀ B e π, F.var.Subbundle₃ B → B ⫫ z → e ⫫ z → Division (Φ.ker B) e π → π ∈ H.s := by
  let W (a : 𝒪 E') (d : F.K.Sub Unit × 𝒪 E') := d ⫫ z ∧ (a = d.2 ∨ F.var.Subbundle₃ d.1 ∧ Division (Φ.ker d.1) d.2 a)
  have copy {g : 𝔖} {a d} (e : g • z = z) (w : W a d) : W (g • a) (g • d) := ⟨e ▸ w.1.smul g, w.2.imp (congrArg _) fun k =>
    ⟨bundle_smul_iff.2 k.1, (Φ.map_smul e (prod_apart.1 w.1).1).symm ▸ k.2.smul g⟩⟩
  have const {c} (o : c ⫫ z) : ∃ d, W c d := ⟨(⊥, c), bot_apart.prod o, .inl rfl⟩
  refine ⟨⟨z, {a | ∃ d, W a d}, 1, lies_one, const one_apart, by simp, fun g e a ⟨d, w⟩ => ⟨_, copy e w⟩, fun S a ⟨d, u⟩ b w k l => ?_⟩,
    rfl, rfl, fun _ => const, fun B e π b x y k => ⟨(B, e), x.prod y, .inr ⟨b, k⟩⟩⟩
  obtain ⟨d, u, o⟩ : ∃ d, W a d ∧ (b, z) ⫫ d := by
    obtain ⟨T, s, c, l⟩ := l.exists_countable
    obtain ⟨g, e, m⟩ := Lies.exists_copy (T := T \ range z) (lies_pair (k.mono (by grind)) (z.lies.mono (by grind))) (c.mono sdiff_subset) (Nominal.lies d)
    simp only [Prod.smul_mk, Prod.mk.injEq] at e
    replace u := copy e.2 u
    exact ⟨_, e.1 ▸ u, .prod ⟨T, l, (m.inter (apart_frame_iff.1 u.1)).mono (by grind)⟩ u.1.symm⟩
  obtain ⟨⟨B, f⟩, w, o'⟩ := o.exists_fresh w fun g e d w => by
    simp only [Prod.smul_mk, Prod.mk.injEq] at e; exact e.1 ▸ copy e.2 w
  obtain ⟨A, e⟩ := d
  obtain ⟨x, rfl | ⟨i, p⟩⟩ := u
  · exact (apart_prod.1 (prod_apart.1 o).1).2.comm.symm
  obtain ⟨y, rfl | ⟨j, q⟩⟩ := w
  · have o := prod_apart.1 (prod_apart.1 o').2.symm
    exact (p.apart (Φ.ker_apart (prod_apart.1 x).1 o.1 (prod_apart.1 y).2.symm) o.2).comm
  exact h.commute i j p q o'.symm x y

end Grand.Weight
