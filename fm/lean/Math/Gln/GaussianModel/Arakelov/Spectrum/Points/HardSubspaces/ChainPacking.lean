import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.Stairs
import Gln.GaussianModel.Arakelov.Spectrum.Points.HardSubspaces.ShuffleRules
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.PackedSubspace
import Gln.GaussianModel.RationalPoints.Statement.HardConstants

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂.Permutations Finset Lin.Sub Equiv MeasureTheory
variable {L : Lin} [World L] {α : Type} [Fintype α] {F : ℕ → L.Sub α} {T R n : ℕ} {Φ : L.Sub (α ⊕ Unit)} {Q : Maass.Partition L α} {σ : α → Perm (Fin R)}
  (φ : IsPacking Φ) (q : ∀ A, span Q A = pack Φ (rows L A))
include φ q

theorem packed_proj (A : Set α) {x v} (r : Sum.elim x (fun _ => v) ∈ Φ) : Sum.elim (A.indicator x) (fun _ => proj Q A v) ∈ Φ := by
  obtain ⟨y, k⟩ := (φ.packs.source (A.indicator x)).2 <| Lin.Sub.mem_pow.2 fun a => by
    by_cases n : a ∈ A <;> simp [n, Lin.Sub.mem_pow.1 ((φ.packs.source x).1 ⟨_, r⟩) a]
  rwa [(proj_eq_iff Q (w := y ())).2]
  rw [q, q]; refine ⟨mem_pack.2 ⟨_, by simp +contextual, k⟩, mem_pack.2 ⟨x - A.indicator x, by simp +contextual, ?_⟩⟩
  convert sub_mem r k; ext (_ | _) <;> rfl

theorem packed_shuffle {X : L.Sub _} {B : L.Sub (Fin R → Bool)}
    (h : ∀ x, x ∈ pack (packAlong _ Φ) X ↔ (fun b => ∑ π, proj Q (σ ⁻¹' {π}) (x (b ∘ π))) ∈ B) : pack (packAlong _ Φ) (X.map (shuffle σ)) = B := by
  classical
  have key (τ : Perm (Fin R) → Perm (Fin R)) {x v} (m : Sum.elim x v ∈ packAlong (Fin R → Bool) Φ) :
      Sum.elim (fun p => x (p.1 ∘ τ (σ p.2), p.2)) (fun b => ∑ π, proj Q (σ ⁻¹' {π}) (v (b ∘ τ π))) ∈ packAlong (Fin R → Bool) Φ := mem_packAlong.2 fun b => by
    convert sum_mem (t := univ) fun π _ => packed_proj φ q (σ ⁻¹' {π}) (mem_packAlong.1 m (b ∘ τ π)); ext (a | _) <;> simp [Set.indicator_apply]
  refine (φ.along _).pack_eq fun x v m => ?_
  have k := key (·.symm) m
  rw [mem_shuffle, ← (φ.along _).mem_pack_iff k, h]
  exact congr($(((φ.along _).eq_iff (key id k) m).1 (by simp [Function.comp_def])) ∈ B).to_iff

theorem nonempty_hardFlag {C : ℝ} {S : Set Site} (c : Chain T F) (T0 : 0 < T) (n0 : 0 < n) (C0 : 0 < C) (le : n ≤ R) (nF : ∀ t, Neutral (F t)) (nΦ : Neutral Φ)
    (oF : ∀ t, On S (F t)) (oΦ : On Sᶜ Φ) (inv : ∀ a, (σ a).symm = σ a) (bits : 4 * n * squares T F (shuffle σ) ≤ 2 ^ R * Nat.card α * (T ^ 2 * C ^ 2))
    (low : ∀ i j, LowersOne F {a | σ a i = j}) (steps : √R ≤ C * T)
    (gap : T * (√n / C) ≤ ∑ t ∈ range T, ∫ ξ, peak Q (pack Φ (F t)) (fun a => (√R)⁻¹ * paired (n := n) ξ (σ a)) ∂gauss _) : Nonempty (HardFlag L C n) := by
  classical
  have R0 : 0 < R := by omega
  have := φ.nonempty
  have p := c.map (f := pack Φ) (fun _ _ => pack_mono) φ.packs.pack_bot
  have step {ι : Type} [Finite ι] {G : ℕ → L.Sub ι} (c : Chain T G) u : ((T : ℝ)⁻¹ • c.flag) u = withTop G ⌈u * T⌉₊ := by
    rw [Flag.smul_apply _ (by positivity), div_inv_eq_mul]; rfl
  refine ⟨{
    R, le, H := Q.map σ, const π := ?_, direct := (Q.map σ).sum_rk, proj π := proj Q (σ ⁻¹' {π}), F := (T : ℝ)⁻¹ • p.flag
    proj_mem π x := (map_eq_span Q σ π).ge (proj_apply_mem Q)
    sum_proj x := by simpa using congr($(sum_proj Q σ) x)
    const_F u := by rw [step]; cases ⌈u * T⌉₊; exacts [Neutral.top, Neutral.pack nΦ (nF _)]
    finite := p.isFinite.subset (Set.range_subset_iff.2 fun u => ⟨_, (step p u).symm⟩)
    levels := ?_, bits A B a b := ?_, lowers i j u x m := ?_, gap Ψ h := ?_ }⟩
  · rw [map_eq_span, q]; exact Neutral.pack nΦ (Neutral.comap Neutral.bot)
  · rw [Flag.smul_eq _ (by positivity)]
    exact p.lawSupportedIn_chain_flag.comp _ measurableSet_Icc fun x ⟨a, b⟩ => ⟨by positivity, inv_mul_le_one_of_le₀ b (by positivity)⟩
  · have cA := c.map (f := fun X => pack (packAlong (Fin R → Bool) Φ) (X.right _)) (fun _ _ _ => by beta_reduce; gcongr) (by simpa using (φ.along _).pack_bot)
    have cB := c.map (f := fun X => pack (packAlong _ Φ) ((X.right _).map (shuffle σ))) (fun _ _ _ => by beta_reduce; gcongr) (by simpa using (φ.along _).pack_bot)
    obtain rfl : A = (T : ℝ)⁻¹ • cA.flag := Flag.ext fun u => by rw [a, step, step]; cases ⌈u * T⌉₊ <;> simp [withTop, φ.pack_right]
    obtain rfl : (T : ℝ)⁻¹ • cB.flag = B := Flag.ext fun u => by
      have b := b u; simp only [step] at b ⊢; generalize ⌈u * T⌉₊ = t at b
      cases t; swap; exact packed_shuffle φ q b
      refine .trans ?_ (packed_shuffle φ q (X := ⊤) (by rwa [(φ.along _).pack_top]))
      exact (φ.along _).pack_top.symm.trans (congrArg _ (Lin.Sub.ext fun _ => by rw [mem_shuffle]; simp))
    have o t : On S ((F t).right (Fin R → Bool)) := Class.right _ (oF t)
    have i t := (On.indep_compl (o t) oΦ).base
    have j t := (On.indep_compl (Class.map (f := shuffle σ) _ (o t)) oΦ).base
    have e (X Y : L.Sub _) : exc X (Y.map (shuffle σ)) ≤ exc (X.map (shuffle σ)) Y :=
      le_trans (excess_mono₃ (fun x m => by exact mem_shuffle.2 ⟨x, m, by simp [shuffle, inv]⟩) le_rfl) (excess_map_le₃ (shuffle σ) ..)
    have d := cA.d2_sq_le cB
    simp only [drop, (φ.along _).excess_pack_eq_mul_rank (i _) (j _), (φ.along _).excess_pack_eq_mul_rank (j _) (i _), ← sum_mul, φ.rk_base] at d
    replace d : _ ≤ 2 * (squares T F (shuffle σ) * (Nat.card α : ℝ)⁻¹ + squares T F (shuffle σ) * (Nat.card α : ℝ)⁻¹) :=
      d.trans (by simp only [squares, drop]; gcongr _ * ((∑ _ ∈ _, ∑ _ ∈ _, ?_) * _ + _); exact e ..)
    refine le_of_sq_le_sq ?_ (by positivity)
    have : 0 < Nat.card α := Nat.card_pos
    grw [Flag.d2_smul _ _ (by positivity), div_pow, div_pow, mul_pow, d, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp; linarith
  · have e : ∑ π with π i = j, proj Q (σ ⁻¹' {π}) = proj Q {a | σ a i = j} := op_ext Q fun a v m => by simp [proj_apply Q m]
    suffices _ from SetLike.le_def.1 (Flag.step_le _ (sub_le_sub_left (show 1 / T ≤ C / √R from (div_le_div_iff₀ (by positivity) (by positivity)).2 (by simpa)) u)) this
    rw [step] at m ⊢; rw [sub_mul, one_div_mul_cancel (by positivity), Nat.ceil_sub_one]; generalize ⌈u * T⌉₊ = t at m
    obtain _ | _ | t := t; trivial; trivial
    obtain ⟨y, m, r⟩ := mem_pack.1 m
    exact mem_pack.2 ⟨_, low i j t y m, by simpa [← e] using packed_proj φ q {a | σ a i = j} (v := x ()) r⟩
  · have k (f : Perm (Fin R) → ℝ) := meanOn_eq_peak (Q := Q) (f := fun a => f (σ a)) (y := Ψ f) fun u => by rw [h, ← span_coe, span_map, ← span_coe]; simp
    have i s t (_ : t ∈ range T) := integrable_peak (n := n) Q (pack Φ (F t)) σ s
    have pos : 0 ≤ ∑ t ∈ range T, ∫ ξ, peak Q (pack Φ (F t)) (fun a => -(√R)⁻¹ * paired (n := n) ξ (σ a)) ∂gauss _ :=
      sum_nonneg fun t _ => (integral_nonneg fun _ => meanPeak_nonneg ..).trans (integral_paired ..).2.ge
    refine ((le_inv_mul_iff₀ (by positivity)).2 (le_add_of_nonneg_of_le pos gap)).trans_eq ?_
    rw [← integral_finsetSum _ (i _), ← integral_finsetSum _ (i _), ← integral_add (integrable_finsetSum _ (i _)) (integrable_finsetSum _ (i _)), ← integral_const_mul]
    congr 1; ext ξ; simp [Flag.pair_smul_left, p.pair_eq, k, Pi.neg_def, paired, div_eq_inv_mul, mul_add]

end GaussianFoundations.Points.Hardness
