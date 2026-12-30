import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LatticeShear
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameLimit
import Gln.GaussianModel.AllRanks.Heights.Pencil.ResidueField
import Gln.GaussianModel.AllRanks.Line.GenericFarLine

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Lin.Sub Function Far 𝔸 Matrix
open Finset hiding mem_inf
open scoped Pointwise

theorem card_relImage_le {k : Lin} [Tensor k] {P σ A : Type} [Countable P] [Fintype σ] [Countable A] {Λ : Pencil.Line k P} {T D h Y} {Z : P → k.Sub Unit}
    (m : Λ.Member T D h Z Y) (f : σ → A) (C : k.Sub σ) {N : ℕ} {R : σ → k.Sub (Fin N ⊕ Unit)} (o : ∀ s, On Tᶜ ((R s).comap .inl)) {ε : ℝ} (p : 0 < ε) (c₀)
    {S : Finset P} (l : ∀ c ∈ S, solCount f C (fun s => (R s).relImage ((Z c₀).pow _)) + ε ≤ solCount f C fun s => (R s).relImage ((Z c).pow _)) :
    #S * ε ^ 2 ≤ 4 * (Fintype.card σ * N) ^ 2 * (D * h) := by
  obtain ⟨g, e⟩ := (eventually_countable_forall.2 fun c => eventually_solCount f C fun s => (R s).relImage ((Z c).pow _)).exists
  let X : k.Sub (σ × Fin N ⊕ σ) := C.comap .snd ⊓ inter fun s => (perm (g (f s)) (R s)).comap (.pull (Sum.map (s, ·) fun _ => s))
  have rel x y : X.Rel x y ↔ y ∈ C ∧ ∀ s, (perm (g (f s)) (R s)).Rel (fun j => x (s, j)) fun _ => y s := by
    simp only [X, Lin.Sub.Rel, mem_inf, Lin.Sub.mem_inter, Lin.Sub.mem_comap]
    exact and_congr (by simp) (forall_congr' fun s => iff_of_eq (congrArg _ (funext (by simp))))
  clear_value X
  have count c : solCount f C (fun s => (R s).relImage ((Z c).pow _)) = rk ((directSumSub₂ fun q : σ × Fin N => perm (g (f q.1)) (Z c)) ⊓ X.map .fst) -
      ∑ s, rk ((R s).comap .inl) * rk Y + rk (X.comap .inr) := by
    convert rk_relImage X (directSumSub₂ fun q : σ × Fin N => perm (g (f q.1)) (Z c)) using 2
    · rw [← e]
      refine congrArg _ (SetLike.ext fun y => ?_)
      simp only [spread, mem_inf, mem_directSumSub₂, Hom.map_relImage, Lax.map_pow, mem_relImage, Lin.Sub.mem_pow, rel, Classical.skolem]
      exact ⟨fun ⟨⟨x, a⟩, b⟩ => ⟨uncurry x, fun _ => (a _).1 _, b, fun _ => (a _).2⟩, fun ⟨x, a, b⟩ => ⟨⟨curry x, fun _ => ⟨fun _ => a (_, _), b.2 _⟩⟩, b.1⟩⟩
    rw [show _ ⊓ X.comap .inl = .pi fun s => perm (g (f s)) ((R s).comap .inl ⊓ (Z c).pow _) by
      ext; simp [-Lin.Sub.mem_comap, mem_comap_inl, rel, forall_and, and_comm]; exact fun _ => .rfl]
    simp only [rk_pi, Emb.rk_eq, fun s => rk_inf_pow (On.indep_compl (m.on_value c) (o s)).symm, m.rk_eq c]
  refine ((Pencil.Line.Member.member_directSumSub fun q : σ × Fin N => (m.perm (g (f q.1))).mono (Set.subset_univ _) le_rfl le_rfl).card_le_of_point (X.map .fst) p c₀
    fun c i => by linarith [l c i, count c, count c₀]).trans_eq (by simp; ring)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {n : ℕ} [HasField n] [NeZero n] {ε : ℝ}

theorem first_pencil (t : FarTest L n) (pos : 0 < ε) : ∀ᶠ B in atTop, ∀ D, ∃ ν : ℝ, ∀ p (𝕜 : Residue W p) (c : Crossing n p) e (d : c.α ⬝ᵥ e = 0),
    c.Apart B → c.swap.Apart B → density c.h ≤ D → ∀ s : Finset (ZMod p), (∀ a ∈ s, (c.shear d a).swap.Apart B ∧
      t.value 𝕜.neutral (𝕜.farModel c.g c.α 1) + ε ≤ t.value 𝕜.neutral (𝕜.farModel (c.shear d a).g c.α 1)) → #s ≤ ν := by
  obtain ⟨η, η0, fine⟩ := exists_pos_mul_lt (div_pos pos three_pos) t.weight
  let E s := (t.label s).1.div
  obtain ⟨B, b, z⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  obtain ⟨K, k, supp⟩ : ∃ K, IsCompact K ∧ ∀ s u x, x - u ∈ B → (t.label s).1 x ≠ 0 → u ∈ K :=
    ⟨_, (isCompact_iUnion fun s => (t.label s).1.hasCompactSupport).add b.neg, fun s u x m h =>
      ⟨_, Set.mem_iUnion_of_mem s (subset_tsupport _ h), _, Set.neg_mem_neg.2 m, by simp⟩⟩
  have supp' s u := supp s u u (by simpa using mem_of_mem_nhds z)
  obtain ⟨A, card⟩ := exists_card_le k
  choose C le using fun s => (t.label s).1.hasCompactSupport.exists_bound_of_continuous (by fun_prop)
  obtain ⟨κ, k0, large⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun s => eventually_ge_atTop (C s))).exists
  have le s u : (t.label s).1 u ≤ κ := (le_abs_self _).trans ((le s u).trans (large s))
  obtain ⟨δ, d0, d1⟩ : ∃ δ > 0, ∀ f, δ * A / (t.kind f).1 < η / 6 :=
    Eventually.exists_gt (eventually_all.2 fun _ => ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
  obtain ⟨M, many⟩ := (eventually_all.2 fun f => eventually_all.2 fun s =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (t.kind f).2).eventually_gt_atTop ((∫ u, max ((t.label s).1 u) 0) + δ * A)).exists
  filter_upwards [Crossing.eventually_injOn k, Crossing.eventually_shear k
    (inter_mem z (eventually_abs_sub_le E d0)),
    Crossing.eventually_recedingFilter (card.and (eventually_all.2 fun f => ((tendsto_density.const_mul_atTop (t.kind f).2).eventually_ge_atTop κ).and
      (eventually_all.2 fun s => ((tendsto_degree _).add_const _).eventually_le_const (many f s))))] with B' inj follows good D
  obtain ⟨q, two, thin⟩ := ((eventually_ge_atTop 2).and (eventually_all.2 fun f =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos (half_pos η0) (t.kind f).2)).eventually_gt_atTop (3 * κ * D))).exists
  refine ⟨4 * (Fintype.card t.Slots * (q * M : ℕ)) ^ 2 * (2 / q) / (ε / 3) ^ 2, fun p 𝕜 c e d one other bound S bad => ?_⟩
  have p0 : (0 : ℝ) < p := mod_cast p.2.pos
  let F := 𝕜.frames.frame (3 * p * κ)
  have sc := 𝕜.frames.scale_width (l := 3 * p * κ) (by positivity)
  choose R off near using fun f => 𝕜.exists_lang_far c.g c.α one_pos (t.kind f) F two k0.le (by rw [sc]; nlinarith) (half_pos η0).le (fun s => (t.label s).2)
    (O := fun s k x => E s (c.row e k.val x)) (fun _ _ _ => max_le (le ..) k0.le) M
  have q0 : (0 : ℝ) < q := by positivity
  obtain ⟨Y, member⟩ := 𝕜.exists_member F (sc.ge.trans_lt' (by positivity)) 1 (inv_pos.2 q0).le
  have main a (apart : (c.shear d a).swap.Apart B') : |solCount t.frame (𝕜.neutral t.coeff)
      (fun s => (R (t.frame s) s).relImage ((F.kernel Unit 1 a.val (q : ℝ)⁻¹).pow _)) - t.value 𝕜.neutral (𝕜.farModel (c.shear d a).g c.α 1)| ≤ η * t.weight := by
    obtain ⟨card, good⟩ := good _ _ apart
    rw [Crossing.swap_h] at card good
    have akin f : Akin η (fun s => (R f s).relImage ((F.kernel Unit 1 a.val (q : ℝ)⁻¹).pow _)) fun s => 𝕜.farModel (c.shear d a).g c.α 1 (t.kind f) (t.label s) := by
      have sum : |(q : ℝ) * ∑ c, (Pi.single a (q : ℝ)⁻¹ : _ → ℝ) c - 1| = 0 := by simp [q0.ne']
      have cell {c} (h : 0 < (Pi.single a (q : ℝ)⁻¹ : _ → ℝ) c) : c = a := by contrapose! h; simp [h]
      have r := density_pos c.g
      have w := (t.kind f).2
      convert (near f _ (c.density_shear d a) (Pi.single a (q : ℝ)⁻¹) (finite_address (c.shear d a).g k).toFinset (fun s => (t.label s).1) δ (by simp)
        (sum.trans_lt one_pos) (fun x => ?_) d0.le (fun s x h => by simpa using supp' s _ (mem_vectors.1 h)) (by rw [Set.Finite.coe_toFinset]; exact inj _ _ (one.shear d a))
        (fun _ _ => (le ..).trans (good f).1) (fun s => le_trans (by gcongr) ((good f).2 s)) fun j => ?_).mono ?_ using 4
      · rw [Ordinary.Frame.residueOrderPolys, ← F.model_subset (subset_univ {a}) (by simp +contextual), F.kernel_eq (.nat _) (by simp), Acts.model]
        exact congrArg _ (by ext1; simp [Width.equation])
      · have low : (Pi.single a (q : ℝ)⁻¹ : _ → ℝ) x ≤ (q : ℝ)⁻¹ := by rw [Pi.single_apply]; split <;> simp
        rw [sc, c.density_shear, ← c.density_mul]
        have := density_pos c.h
        grw [low, bound]
        rw [inv_mul_lt_iff₀ q0]; nlinarith [thin f]
      · obtain ⟨σ, b, h⟩ := follows p c e d a apart j
        refine ⟨σ, b, fun x m => (h x (.inl (by simpa using m))).imp_right fun h s _ z => ?_, fun x s _ z pos => ?_⟩
        · simpa [cell z, E, -ZMod.natCast_val] using h.2 s (address (c.shear d a).g x)
        have pos := ((lt_max_iff.1 (cell z ▸ pos)).resolve_right (lt_irrefl _)).ne'
        simpa using supp s _ _ (h x (.inr (supp' s _ pos))).2.1 pos
      grw [sum, card]; linarith [d1 f]
    exact RankTest.abs_value_sub_le 𝕜.neutral (T := fun f s => (R f s).relImage ((F.kernel Unit 1 a.val (q : ℝ)⁻¹).pow _))
        (T' := fun f s => 𝕜.farModel (c.shear d a).g c.α 1 (t.kind f) (t.label s)) ⟨⟨t.Slots, t.Frames, t.frame, id, id⟩, t.coeff⟩ akin
  have zero := main 0 (by simpa)
  rw [c.shear_zero] at zero
  refine (le_div_iff₀ (by positivity)).2 ((card_relImage_le member t.frame (𝕜.neutral t.coeff) (fun s => off (t.frame s) s) (div_pos pos three_pos) 0
    fun a m => by linarith [(bad a m).2, (abs_le.1 zero).2, (abs_le.1 (main a (bad a m).1)).1]).trans_eq ?_)
  rw [sc]; field_simp

end Grand.Mirror
