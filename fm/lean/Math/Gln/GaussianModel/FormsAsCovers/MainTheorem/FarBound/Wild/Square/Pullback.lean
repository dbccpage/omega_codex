import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeFreeness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ThetaPolytopes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InverseImageDenominator

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open Robustness.Bridge (Widths Generates span₀)
open FormsAsCovers.Blur.True (Polarised)
open scoped Pointwise

variable {P P' K : Type} [Divisors P] [Divisors P'] [OpField K] {d d' e : ℕ} {X : Model P d} {X' : Model P' d'} {ε δ : ℝ} {D : P → ℝ}

variable (X X') in
structure Pull (π : P' → P) where
  hom : X.F →ₒ X'.F
  convex {D : P → ℝ} : IsConvex D → IsConvex (D ∘ π)
  cleared {D : P → ℝ} {ε : ℝ} : IsConvex D → 0 < ε →
    ∀ᶠ N in X.systems D, X'.self.IsCleared ε ((ε • X.first) ∘ π) ((D + ε • X.first) ∘ π) (X'.self.embed '' (hom '' N))

namespace Pull

def of {π : P' → P} (f : X.Hom X' (· ∘ π)) : Pull X X' π := 
  ⟨f.change.hom, f.isPull.convex, fun c p => f.eventually_cleared c (X.isBig_first.smul p) (smul_nonneg p.le X.first_nonneg) p⟩

variable {π : P' → P} (g : Pull X X' π) {Z : Widths X} {far : Bool} {Z' : Widths X' far}

variable (le : ∀ j, Z.W j ∘ π ≤ Z'.W j)
include le

theorem gen {N} (h : Z.Gen ε 0 (X.self.embed '' N)) (p : 0 < ε) : Z'.Gen (4 * ε) 0 (X'.self.embed '' (g.hom '' N)) :=
  have fin := h.1.of_finite_image X.self.embed.injective.injOn
  ⟨(fin.image _).image _, h.2.mono fun j ⟨σ, m, y, big, small, k⟩ => by
  have c := Divisors.smul_mem p.le (Z.convex j)
  rw [Pi.zero_apply, zero_add] at k
  obtain ⟨⟨σ, rfl⟩, y, rfl⟩ := And.intro (mk₂_surjective σ) (mk₂_surjective y)
  have this (a) (i : a ∈ N) : ∃ z : ℕ × ℕ → X.F, mk₂ (fun q => ev a * od (σ q) - y q * z q) ∈ X.self.secs (ε • Z.W j) := by
    obtain ⟨b, m, z, e⟩ := mem_share.1 (k _ ⟨a, i, rfl⟩)
    obtain ⟨z, rfl⟩ := mk₂_surjective z
    refine ⟨z, mem_of_eq_of_mem (.trans ?_ (sub_sub_cancel _ b ▸ congrArg (ev (X.self.embed a) * od (mk₂ σ) - ·) e.symm)) m⟩
    rw [← map_ev, show od (mk₂ σ) = mk₂ (od <| σ ·) from move_mk₂ .., show X.self.embed (ev a) = mk₂ fun _ => ev a from rfl, ← map_mul, ← map_mul, ← map_sub]; rfl
  choose! z sec using this
  have lim {s} (m : mk₂ s ∈ X.self.secs (ε • Z.W j)) := (mk_mem_secs_iff_tendsto c).1 (mem_secs_of_mem_self_secs c m)
  have all : Tendsto (fun q => insert (σ q) ((fun a => ev a * od (σ q) - y q * z a q) '' N)) iteratedPairUltrafilter (X.systems (ε • Z.W j)) :=
    fin.induction_on_subset _ (by simpa using lim m) fun i _ _ h => by simpa [image_insert_eq, insert_comm] using systems_union (lim (sec _ i)) h
  obtain ⟨q, ⟨τ, -, w, large, tiny, k⟩, big, small⟩ := ((all.eventually (g.cleared c p)).and
    (((tendsto_mk₂ σ).eventually_const_lt (show 1 - 2 * ε < _ by linarith)).and ((tendsto_mk₂ y).eventually_lt_const (show _ < 2 * ε by linarith)))).exists
  let φ := X'.self.embed.comp g.hom
  replace k (a m) : ev (φ a) * od τ ∈ _ := k _ ⟨_, ⟨a, m, rfl⟩, rfl⟩
  obtain ⟨⟨ρ, m, near⟩, α, assoc⟩ := And.intro (mem_share.1 (k _ (.inl rfl))) exists_assoc
  have l : (ε • Z.W j + ε • X.first) ∘ π ≤ (4 * ε) • Z'.W j := fun x => by
    have := le j x; dsimp at this ⊢; nlinarith [Z.le j (π x), show 0 ≤ Z'.W j x from Z'.nonneg j x]
  obtain ⟨u, l₁, l₂, n₁⟩ := exists_ideal_sup X'.self.C (α • ev (φ (y q))) (α • w)
  obtain ⟨v, l₃, l₄, n₂⟩ := exists_ideal_sup X'.self.C u (od w)
  refine ⟨ρ, Over.IsCleared.sections_le_of_le l m, v, ?_, by simp only [show ∀ a : X'.self.Fn, ‖α • a‖ = ‖a‖ by simp, norm_hom, show ‖φ (y q)‖ = ‖y q‖ from φ.rank_map _] at n₁ n₂; linarith, forall_mem_image.2 (forall_mem_image.2 fun a i => show ev (φ a) * _ ∈ _ from ?_)⟩
  · have := (norm_sub_norm_le ..).trans (norm_le_of_dvd near)
    have low := Apart.rank_mul (evenEmbedding_apart_oddEmbedding (φ (σ q)) τ)
    simp only [norm_hom, show ‖φ (σ q)‖ = ‖σ q‖ from φ.rank_map _] at low
    nlinarith [rank_le_one (σ q), rank_le_one τ]
  obtain ⟨β, m, share⟩ := mem_share.1 (k _ (.inr ⟨a, i, rfl⟩))
  refine Submodule.mem_sup.2 ⟨α • β, Over.IsCleared.sections_le_of_le (l.trans (zero_add _).ge) (by simpa using Over.IsCleared.copy_mem α (y := 0) (Submodule.mem_sup_left m)), _,
    sub_mem (l₃ (add_mem (l₁ (map_dvd (MulSemiringAction.toRingHom 𝔖 _ α) ((map_dvd ev (map_dvd φ (dvd_mul_right (y q) (z a q)))).mul_right (od τ))))
      (l₂ (map_dvd (MulSemiringAction.toRingHom 𝔖 _ α) share)))) (l₄ ((map_dvd od near).mul_right (ev (φ a)))), ?_⟩
  rw [← (commute_evenEmbedding_oddEmbedding (φ a) _).eq]
  simp only [map_sub, map_mul, map_ev φ, map_oddEmbedding φ, MulSemiringAction.toRingHom_apply, smul_mul', smul_sub, sub_mul, assoc, mul_sub, mul_assoc]
  abel⟩

theorem holds {Y : Polarised K Unit e} {f : Y.F →ₒ X.F} {Q} (h : Z.Holds (X.self.embed.comp f) Y.tower Q)
    (scalars : ∀ {a : ℚ} {c}, 0 < a → c ∈ Y.tower.scalars (fun _ => a) → ∀ᶠ j in atTop, X'.self.embed (g.hom (f c)) ∈ X'.self.secs ((a : ℝ) • Q j ∘ π)) :
    Z'.Holds (X'.self.embed.comp (g.hom.comp f)) Y.tower (Q · ∘ π) :=
  have this {ε N} (p : 0 < ε) (h : Z.Gen (ε / 4) 0 (X.self.embed.comp f '' N)) : Z'.Gen ε 0 (X'.self.embed.comp (g.hom.comp f) '' N) :=
    ((g.gen le (N := f '' N) (h.subset (image_comp ..).ge) (by positivity)).mono (by linarith)).subset (by simp only [image_image]; rfl)
  ⟨fun c _ p => image_singleton ▸ this p (image_singleton.symm ▸ h.base c _ (by positivity)), fun j _ => h.nonneg j _, fun _ _ l _ => h.mono l _,
    fun j x => (h.le j _).trans (le j x), scalars, fun _ p => (h.pads _ (by positivity)).mono fun _ => .imp fun _ => .imp_left (this p)⟩

end Pull

open GaussianFoundations.Galois FormsAsCovers.Blur.True Robustness Robustness.Bridge Model.Over FormsAsCovers.Graph in
open scoped Grand.Volume in
theorem generates_of_scalars {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
    {𝔾 : Subgroup (GL (Fin n) 𝔸)} {stable A₀} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} (Θ : Polytopes.Thetas n) (all : ⋃ j, Θ.Φ j = ↑V ∩ thetas n) {c : P → Chain n}
    {f : M.X.F →ₒ X.self.Fn} (convex : ∀ v : V, v.1 ∈ thetas n → IsConvex fun p => (c p).G (Θ.γ 0) - (c p).G v.1)
    (scalar : ∀ (a : ℚ) {v : V}, v.1 ∈ thetas n → f (M.x (a • v)) ∈ X.self.secs ((a : ℝ) • fun p => (c p).G (Θ.γ 0) - (c p).G v.1)) :
    Generates (Θ.Q c) f ∧ ∀ {a : ℚ} {s}, 0 < a → s ∈ M.X.tower.scalars (fun _ => a) → ∀ᶠ j in atTop, f s ∈ X.self.secs ((a : ℝ) • Θ.Q c j) := by
  classical
  refine ⟨fun j a ε pa pε => ?_, fun {a s} p mem => ?_⟩; swap
  · obtain ⟨_, ⟨v, m, rfl⟩, rfl⟩ := (M.scalars p.le).subset mem
    obtain ⟨i, k⟩ := Set.mem_iUnion.1 (all.ge ⟨v.2, m⟩)
    exact (eventually_ge_atTop i).mono fun j l => IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_left (Polytopes.le_hull (Θ.finite j) (Θ.mono l k) _) (by positivity)) (scalar a m)
  let u (v : V) : P → ℝ := if v.1 ∈ thetas n then fun p => (c p).G (Θ.γ 0) - (c p).G v.1 else 0
  obtain ⟨k, key⟩ := exists_monomials (Y := X.self) u (fun v => by dsimp only [u]; split_ifs with m; exacts [convex v m, convex_zero])
    ((Θ.finite j).preimage Subtype.val_injective.injOn).toFinset
  have value {v : V} (m : v.1 ∈ Θ.Φ j) (p) : u v p = (c p).G (Θ.γ 0) - (c p).G v.1 := by
    simp only [u, ite_eq_left (Θ.subset j m)]
  have inV {φ} (m : φ ∈ Θ.Φ j) : φ ∈ V := (all.le (Set.mem_iUnion.2 ⟨j, m⟩)).1
  rw [show span₀ _ _ = Θ.Q c j from eq_of_forall_ge_iff fun D => (Finset.fold_op_rel_iff_and (r := (· ≥ ·)) (by simp)).trans ⟨fun k p =>
    let ⟨φ, m, e⟩ := Polytopes.exists_vertex (c := c) (Θ.finite j) (Θ.nonempty j) (Θ.γ 0) p; (e.symm.trans (value (v := ⟨φ, inV m⟩) m p).symm).trans_le (k.2 _ (by simpa) p),
    fun l => ⟨(Θ.Q_nonneg c j).trans l, fun v m p => (value (by simpa using m) p).trans_le ((Polytopes.le_hull (Θ.finite j) (by simpa using m) _ p).trans (l p))⟩⟩] at key
  obtain ⟨N, small, pos⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (k * a : ℝ)).eventually_le_const pε).and (eventually_gt_atTop 0)).exists
  let S := M.x '' ((a / N) • Subtype.val ⁻¹' Θ.Φ j)
  have unit {v : V} (m : v.1 ∈ Θ.Φ j) : ∃ s ∈ f '' S, ∃ b ∈ X.self.secs (-((a / N : ℝ) • fun p => u v p)), s * b = 1 :=
    ⟨_, ⟨_, ⟨_, ⟨v, m, rfl⟩, rfl⟩, rfl⟩, _, by simpa only [value m, Rat.cast_neg, Rat.cast_div, Rat.cast_natCast, neg_smul] using scalar (-(a / N)) (Θ.subset j m),
      by rw [← map_mul, ← AddChar.map_add_eq_mul, add_neg_cancel]; simp⟩
  have origin := Θ.mono j.zero_le Θ.origin
  replace key := key (a / N) (by positivity) (f '' S) (by simpa [value (v := ⟨_, inV origin⟩) origin, ← Pi.zero_def] using unit (v := ⟨_, inV origin⟩) origin)
    (fun v m => unit (by simpa using m)) N 0 (Divisors.unit_mem (zero_mem _))
  rw [add_zero, add_zero, mul_div_cancel₀ _ (by positivity), ← Set.image_pow, iSup_image, ← mul_div_assoc] at key
  have powers (i : ℕ) : (S ^ (i + 1)).Finite ∧ S ^ (i + 1) ⊆ M.x '' (((i + 1 : ℕ) * (a / N)) • Subtype.val ⁻¹' thetas n) := by
    have one : S.Finite ∧ _ := ⟨((Θ.finite j).preimage Subtype.val_injective.injOn).smul_set.image _,
      Set.image_mono (f := M.x) (Set.smul_set_mono (a := a / N) (Set.preimage_mono (f := Subtype.val) (Θ.subset j)))⟩
    induction i with
    | zero => simpa only [zero_add, pow_one, Nat.cast_one, one_mul] using one
    | succ i k =>
      rw [pow_succ, Nat.cast_succ, add_one_mul, Convex.add_smul (s := Subtype.val ⁻¹' _) (convex_thetas.linear_preimage V.subtype) (by positivity) (by positivity)]
      refine ⟨k.1.mul one.1, (Set.mul_subset_mul k.2 one.2).trans ?_⟩
      rintro _ ⟨_, ⟨u, x, rfl⟩, _, ⟨v, y, rfl⟩, rfl⟩; exact ⟨_, Set.add_mem_add x y, M.x.map_add_eq_mul u v⟩
  obtain ⟨fin, sub⟩ := Nat.sub_add_cancel pos ▸ powers (N - 1)
  rw [mul_div_cancel₀ _ (by positivity)] at sub
  exact ⟨_, sub.trans (M.scalars pa.le).ge, fin, key.trans (iSup₂_mono fun _ _ => Submodule.map_mono (IsCleared.sections_le_of_le (smul_le_smul_of_nonneg_right small (Θ.Q_nonneg c j))))⟩

end FormsAsCovers.Summit.Far.Halves
