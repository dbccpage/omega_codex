import Gln.GaussianModel.FormsAsCovers.FibrePowers.Defs
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeExponents
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.EvenBoxes
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeVolume

noncomputable section
namespace FormsAsCovers.Powers.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Finset Filter Topology
open Grand.Volume (IsUnits)
open Grand.Variety (late)
variable {Ω M : Lin} [Tensor Ω] [World M] {k : SubField Ω} {φ : Scaling k} {h : Maass.Height k ⊤} {H : Count.Sizes k} {v w : ℕ → InvertibleMatrixClass Ω} {D Λ : ℝ} {β : Type}

theorem emb_inv {Ω' : Lin} [Tensor Ω'] (σ : SitedFieldEmbedding Ω Ω') (X : InvertibleMatrixClass Ω) : InvertibleMatrixClass.emb σ X⁻¹ = (InvertibleMatrixClass.emb σ X)⁻¹ := by
  rw [← X.matrixClass_rep, ← matrixClass_inv, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, map_inv, matrixClass_inv]

theorem emb_div {Ω' : Lin} [Tensor Ω'] (σ : SitedFieldEmbedding Ω Ω') (X Y : InvertibleMatrixClass Ω) : InvertibleMatrixClass.emb σ (X / Y) = InvertibleMatrixClass.emb σ X / InvertibleMatrixClass.emb σ Y := by
  rw [div_eq_mul_inv, map_mul, emb_inv, div_eq_mul_inv]

structure IsRay (z : ℝ → InvertibleMatrixClass M) (D : ℝ) : Prop where
  zero : z 0 = 1
  add (s t) : disc (z s * z t) (z (s + t)) = 0
  size (t) : ∃ s, (z t).Size s 0
  tilt (t) {Λ} : 0 ≤ Λ → (z t).tilt Λ = min Λ (|t| * D)

theorem IsRay.one : IsRay (fun _ => (1 : InvertibleMatrixClass M)) 0 := ⟨rfl, by simp, fun _ => ⟨0, .one⟩, fun _ _ l => by simp [InvertibleMatrixClass.tilt_one l, l]⟩

variable (h) in
def seen : InvertibleMatrixClass Ω →* InvertibleMatrixClass h.L := InvertibleMatrixClass.emb (h.emb.after (.id _) fun _ _ _ => trivial)

theorem map_eq_seen (X : InvertibleMatrixClass Ω) : X.map h.emb = seen h X := InvertibleMatrixClass.map_toPartialFieldEmb (σ := h.emb.after (.id _) fun _ _ _ => trivial) ..

variable (h) in
def Sees (v : ℕ → InvertibleMatrixClass Ω) (X : InvertibleMatrixClass h.L) : Prop := Tendsto (fun i => disc (seen h (v i)) X) late (𝓝 0)

namespace Sees
variable {X Y : InvertibleMatrixClass h.L}

theorem one : Sees h 1 1 := by simp [Sees]

theorem congr (a : Sees h v X) (e : disc X Y = 0) : Sees h v Y :=
  squeeze_zero (by simp) (fun _ => (disc_triangle _ X _).trans_eq (by rw [e, add_zero])) a

theorem mul (a : Sees h v X) (b : Sees h w Y) : Sees h (fun i => v i * w i) (X * Y) :=
  squeeze_zero (by simp) (fun _ => by rw [map_mul]; exact disc_mul ..) (add_zero (0 : ℝ) ▸ Tendsto.add a b)

theorem div (a : Sees h v X) (b : Sees h w Y) : Sees h (fun i => v i / w i) (X / Y) := by
  simpa only [div_eq_mul_inv] using a.mul (w := fun i => (w i)⁻¹) (Y := Y⁻¹) (by simpa [Sees, seen, emb_inv] using b)

theorem prod {v : β → ℕ → InvertibleMatrixClass Ω} {X : β → InvertibleMatrixClass h.L} (a : ∀ j, Sees h (v j) (X j)) (s : Finset β) : Sees h (∏ j ∈ s, v j ·) (∏ j ∈ s, X j) := by
  induction s using cons_induction with
  | empty => exact .one
  | cons j s _ ih => simpa only [prod_cons] using (a j).mul ih

theorem agree' {I : Type} {l : Filter I} {f g : I → ℕ} (a : Sees h v X) (b : Sees h w X) (s : Tendsto f l late) (t : Tendsto g l late) :
    h.matrixSizes.Agree l (v <| f ·) (w <| g ·) := (Maass.Height.agree_matrixSizes (F := ⊤) (fun _ => trivial) fun _ => trivial).2 <|
  squeeze_zero (by simp) (fun _ => by rw [map_eq_seen, map_eq_seen]; exact (disc_triangle _ X _).trans_eq (congrArg _ (disc_comm ..)))
    (add_zero (0 : ℝ) ▸ (Tendsto.comp a s).add (Tendsto.comp b t))

theorem agree (a : Sees h v X) (b : Sees h w X) : h.matrixSizes.Agree late v w := a.agree' b tendsto_id tendsto_id

theorem bounded {s} (a : Sees h v X) (x : X.Size s 0) : h.matrixSizes.Bounded late v :=
  ⟨s, fun ε p => (Tendsto.eventually_le_const p a).mono fun i l => ⟨trivial, by simpa only [map_eq_seen, zero_add] using x.of_disc l⟩⟩

theorem tilt (a : Sees h v X) (l : 0 ≤ Λ) : Tendsto (fun i => tiltedCostHeight h Λ rfl (v i).graph) late (𝓝 (X.tilt Λ)) := by
  have := (agree_of_sizes (h := (⟨h.L, (SitedFieldEmbedding.id _).toPartialFieldEmb ⊤, le_top, id⟩ : Maass.Height (Integers.constants h.L) ⊤)) (l := late)
    (v := fun i => seen h (v i)) (w := fun _ => X) <| (Maass.Height.agree_matrixSizes (F := ⊤) (fun _ => trivial) fun _ => trivial).2 <| by
      simpa only [InvertibleMatrixClass.map_toPartialFieldEmb, InvertibleMatrixClass.emb_id] using! a).price Λ |>.tendsto tendsto_const_nhds
  simp only [tiltedCostHeight_toFun, abs_of_nonneg l] at this ⊢
  exact this.congr fun _ => InvertibleMatrixClass.tilt_emb (h.emb.after (.id _) fun _ _ _ => trivial) ..

end Sees

variable (φ h) in
def Follows (v : ℕ → InvertibleMatrixClass Ω) (D : ℝ) : Prop := ∃ z, IsRay z D ∧ ∀ t > 0, Sees h (fun i => InvertibleMatrixClass.emb (φ.emb t) (v i)) (z t)

section
variable [Fintype β] {x : β → ℕ → InvertibleMatrixClass Ω}

variable (φ x) in
def units (ψ : β → ℚ) (i : ℕ) : InvertibleMatrixClass Ω := ∏ j, InvertibleMatrixClass.emb (φ.emb (ψ j + (|(ψ j : ℝ)| + 1))) (x j i) / InvertibleMatrixClass.emb (φ.emb (|(ψ j : ℝ)| + 1)) (x j i)

theorem emb_flow_one (X : InvertibleMatrixClass Ω) : InvertibleMatrixClass.emb (φ.emb 1) X = X := by rw [show φ.emb 1 = .id _ from SitedFieldEmbedding.ext fun _ _ => φ.emb_one, InvertibleMatrixClass.emb_id]

theorem sees_units {z : β → ℝ → InvertibleMatrixClass h.L} {D : β → ℝ} (r : ∀ j, IsRay (z j) (D j)) (a : ∀ j, ∀ t > 0, Sees h (fun i => InvertibleMatrixClass.emb (φ.emb t) (x j i)) (z j t))
    (ψ) {t} (p : 0 < t) : Sees h (fun i => InvertibleMatrixClass.emb (φ.emb t) (units φ x ψ i)) (∏ j, z j (t * ψ j)) := by
  have b (j) {s} (q : 0 < s) : Sees h (fun i => InvertibleMatrixClass.emb (φ.emb t) (InvertibleMatrixClass.emb (φ.emb s) (x j i))) (z j (t * s)) := by
    simpa only [show φ.emb (t * s) = (φ.emb t).comp (φ.emb s) from SitedFieldEmbedding.ext fun _ _ => φ.emb_mul p q, InvertibleMatrixClass.emb_comp] using a j _ (mul_pos p q)
  simp only [units, map_prod, emb_div]
  refine .prod (fun j => ((b j (by linarith [neg_abs_le (ψ j : ℝ)])).div (b j (by positivity))).congr ?_) _
  rw [disc, div_div, ← disc, disc_comm, mul_comm, mul_add t (ψ j)]; exact (r j).add ..

theorem isUnits (f : ∀ h ∈ H, ∀ j, ∃ D, Follows φ h (x j) D) : IsUnits φ H late (units φ x) ∧
    ∀ h ∈ H, ∀ ψ, h.matrixSizes.Agree (late.toFilter ×ˢ late.toFilter) (units φ x ψ ·.1) (units φ x ψ ·.2) := by
  choose D z r a using f
  have b (h m ψ) := sees_units (r h m) (a h m) ψ one_pos
  simp only [emb_flow_one, one_mul] at b
  refine ⟨⟨fun {h} m ψ => ?_, fun {h} m ψ χ => (b h m _).agree (((b h m ψ).mul (b h m χ)).congr ?_), fun {h} m ψ t p => (b h m _).agree ?_⟩,
    fun h m ψ => (b h m ψ).agree' (b h m ψ) tendsto_fst tendsto_snd⟩
  · choose s size using fun j => (r h m j).size (ψ j)
    exact (b h m ψ).bounded (s := ∑ j, s j) (by simpa using InvertibleMatrixClass.Size.prod (A := univ) fun j _ => size j)
  · rw [← prod_mul_distrib]; exact le_antisymm ((disc_prod ..).trans (by simp [(r h m _).add])) (disc_nonneg ..)
  · simpa using sees_units (r h m) (a h m) ψ (Rat.cast_pos.2 p)

theorem follows_units [DecidableEq β] {D : β → ℝ} (f : ∀ j, Follows φ h (x j) (D j)) (j) : Follows φ h (units φ x (Pi.single j 1)) (D j) := by
  choose z r a using f
  refine ⟨z j, r j, fun t p => ?_⟩
  have := sees_units r a (Pi.single j 1) p
  rw [Fintype.prod_eq_single j fun l ne => by simp [ne, (r l).zero]] at this
  simpa using this

end

namespace Follows
variable [Complete Ω] (r : k.Rich)
include r

theorem gains (f : Follows φ h v D) (D0 : 0 < D) :
    ∃ N, ∀ a > (0 : ℕ), ∀ᶠ i in late, Count.Sizes.Gains {h} 1 N (φ.box (pairSys k (v i)) 0 a) (2 ^ a) := by
  obtain ⟨z, ray, sees⟩ := f
  have one : Sees h v (z 1) := by simpa only [emb_flow_one] using sees 1 one_pos
  have pow (j : ℕ) : Sees h (v ^ j) (z j) := by
    induction j with
    | zero => simpa [ray.zero] using .one
    | succ j ih => rw [pow_succ]; exact (ih.mul one).congr (by simp [ray.add])
  refine (Count.Sizes.Gains.of_even (k := k) (c := 4 * D + 2 / D) (by positivity)).imp fun N main a a0 => ?_
  have span := IsSpan.box (x := v) (fun j i => (isPair_pairSys r (v i)).flow φ (2 ^ j))
    (fun j => agree_of_sizes ((sees (2 ^ j) (by positivity)).agree (by simpa using pow (2 ^ j)))) a
  obtain ⟨p, e⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_two_pow a0.ne')
  rw [e] at span
  refine (span.even (p := p + 1) (η := (2 ^ a)⁻¹) r (agree_of_sizes (one.agree one)) (fun j Λ l => ?_) D0 (by positivity)).mono fun i h =>
    main _ _ _ _ ((p + 1 : ℕ) * D) r (mem_singleton_self _) (Scaling.over_box _ (over_pairSys r _) ..) (by positivity) ?_ ?_
  · simpa only [ray.tilt _ l, Nat.abs_cast] using (pow j).tilt l
  · rw [show (2 : ℝ) ^ a = p + 2 from mod_cast e]; push_cast; field_simp; nlinarith [sq_nonneg D, p.cast_nonneg (α := ℝ)]
  · rw [Finset.prod_apply, ← box_eq_prod] at h; exact h.mono (le_add_of_nonneg_right (by positivity)) le_rfl

theorem small (f : Follows φ h v 0) (sc : φ.Scales h) (a : ℕ) : ∀ᶠ i in late, Count.Sizes.tilt {h} (φ.box (pairSys k (v i)) 0 a) (2 ^ a) ≤ 1 := by
  obtain ⟨z, ray, sees⟩ := f
  have p : (0 : ℝ) ≤ 2 ^ a := by positivity
  have := ((sees 1 one_pos).tilt p).const_mul (2 * 2 ^ a)
  simp only [emb_flow_one, ray.tilt _ p, mul_zero, min_eq_right p] at this
  refine (this.eventually_le_const one_pos).mono fun i => le_trans ?_
  grw [Count.Sizes.tilt_box (by simpa only [mem_singleton, forall_eq]) (over_pairSys r _) _ _ p]
  simp only [Count.Sizes.tilt, sum_singleton, zpow_zero, div_one, zpow_natCast, ← sys_tiltedCostHeight h p rfl]
  rw [cost_sys_pairSys_eq_graph r]

end Follows
end FormsAsCovers.Powers.Cover
