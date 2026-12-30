import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.FiniteScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ApproximateInclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.MatrixBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Laurent Grand.Limit Set Filter Diagonal Robustness.Compare
open Grand.Variety (emb Serves ev od tens commute_evenEmbedding_oddEmbedding)
open Submodule (span subset_span span_le span_mono)
open scoped ENNReal NNReal Pointwise

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {ε η : ℝ} {𝔅 𝔅' : Set X.self.Fn} {S N M : Set X.F}

local notation "𝔽" => X.self.Fn

variable (X) in
theorem exists_share (a b : 𝔽) : ∃ c, c ∣ a ∧ c ∣ b ∧ ‖c‖ ≤ ‖a‖ + ‖b‖ :=
  let ⟨c, l, r, le⟩ := Grand.Variety.exists_ideal_sup X.self.C a b; ⟨c, l (dvd_refl a), r (dvd_refl b), le⟩

def Left (ε : ℝ) (𝔅 : Set 𝔽) (N : Set X.F) : Prop := ∃ τ w : 𝔽, IsUnit τ ∧ ‖w‖ ≤ ε ∧ ∀ a ∈ N, ∃ b ∈ 𝔅, w ∣ τ * X.self.embed a - b

theorem Left.mono (l : ε ≤ η) (sub : 𝔅 ⊆ 𝔅') : Left ε 𝔅 N → Left η 𝔅' N
  | ⟨τ, w, u, n, h⟩ => ⟨τ, w, u, n.trans l, fun a m => (h a m).imp fun _ => .imp_left (sub ·)⟩

theorem Left.tens : Left ε 𝔅 N → Left η 𝔅' M → Left (ε + η) (tens 𝔅 𝔅') (tens N M) := by
  rintro ⟨σ, y, u, n, h⟩ ⟨τ, z, v, m, k⟩
  obtain ⟨w, first, second, small⟩ := exists_share X (ev y) (od z)
  refine ⟨ev σ * od τ, w, (u.map ev).mul (v.map od), small.trans (by simpa using add_le_add n m), ?_⟩
  rintro _ ⟨_, ⟨a, i, rfl⟩, _, ⟨b, j, rfl⟩, rfl⟩
  obtain ⟨⟨p, i, h⟩, q, j, k⟩ := And.intro (h a i) (k b j)
  refine ⟨_, Grand.Variety.mul_mem_tens i j, (((first.trans (map_dvd ev h)).mul_right (od (τ * X.self.embed b))).add ((second.trans (map_dvd od k)).mul_right (ev p))).trans (dvd_of_eq ?_)⟩
  rw [← (commute_evenEmbedding_oddEmbedding p _).eq, map_sub, map_sub, sub_mul, mul_sub, sub_add_sub_cancel]
  simp only [map_mul, hom_ev X.self.embed, map_odd₂ X.self.embed, (commute_evenEmbedding_oddEmbedding _ τ).mul_mul_mul_comm]

theorem lies_range {F : Type} [OpField F] (J : Site ↪ Site) (a : F) : Lies (range J) (QuaternionForms.move J a) := (QuaternionForms.lies_move J (OpField.lies a)).mono (image_subset_range ..)

abbrev far : Set Site := range (TestsBoundedBy.even.trans TestsBoundedBy.even)

def mixed (𝔅 : Set 𝔽) (S : Set X.F) : AddSubmonoid 𝔽 := .closure {a | ∃ b ∈ 𝔅, ∃ s ∈ S, Lies farᶜ s ∧ ∃ k, ev (ev b) * X.self.embed (s * emb X.k X.F k) = a}

theorem mul_mem_mixed {a} (m : a ∈ mixed 𝔅 S) (k) : a * X.self.embed (emb X.k X.F k) ∈ mixed 𝔅 S :=
  (AddSubmonoid.closure_le (S := (mixed 𝔅 S).comap (AddMonoidHom.mulRight (X.self.embed (emb X.k X.F k))))).2 (by
    rintro _ ⟨b, i, s, j, l, c, e⟩
    exact AddSubmonoid.subset_closure ⟨b, i, s, j, l, c * k, by simp [← e, mul_assoc]⟩) m

theorem exists_mixed {θ : X.F →+* X.F} (const : ∀ k, θ (emb X.k X.F k) = ev (emb X.k X.F k)) {τ w : 𝔽} {q : X.F}
    (h : ∀ a ∈ N, ∃ b ∈ mixed 𝔅 S, w ∣ τ * X.self.embed (θ a * od q) - b) {a} (m : a ∈ span X.kᵐᵒᵖ N) : ∃ b ∈ mixed 𝔅 S, w ∣ τ * X.self.embed (θ a * od q) - b := by
  induction m using Submodule.span_induction with
  | mem a m => exact h a m
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add _ _ _ _ x y =>
    obtain ⟨⟨a, i, x⟩, b, j, y⟩ := And.intro x y
    exact ⟨_, add_mem i j, by simpa only [map_add, add_mul, mul_add, add_sub_add_comm] using x.add y⟩
  | smul k a _ x =>
    obtain ⟨b, i, x⟩ := x
    refine ⟨_, mul_mem_mixed i (ev k.unop), (x.mul_right (X.self.embed (emb X.k X.F (ev k.unop)))).trans (dvd_of_eq ?_)⟩
    rw [show k • a = a * emb X.k X.F k.unop from rfl, map_mul θ, const, (commute_evenEmbedding_oddEmbedding _ q).right_comm, sub_mul, mul_assoc, ← map_mul, hom_ev]

theorem exists_scaled : True.Under X.k ε N M → ∃ τ, IsUnit τ ∧ ∀ ⦃C : Set X.F⦄, (∀ m ∈ C, ∀ s, Commute m s) → ∀ a ∈ span X.kᵐᵒᵖ (C * N),
    ∃ b ∈ span X.kᵐᵒᵖ (C * M), ‖τ * a - b‖ ≤ ε | ⟨τ, w, unit, small, h⟩ => ⟨τ, unit, fun C central a m => by
  obtain ⟨b, i, _, e⟩ := True.mem_sup_ideal.1 ((span_le (p := (span _ (C * M) ⊔ Grand.Variety.ideal X.k w).comap (Grand.Variety.lmul X.k τ))).2 (mul_subset_iff.2 fun c i a j =>
    let ⟨b, j, r, e⟩ := h a j
    True.mem_sup_ideal.2 ⟨c * b, (span_le (p := (span _ (C * M)).comap (Grand.Variety.lmul X.k c))).2 (fun _ o => subset_span (mul_mem_mul i o)) j, c * r,
      show τ * (c * a) - _ = _ by rw [← (central c i τ).left_comm, ← mul_sub, e, (central c i w).left_comm]⟩) m)
  exact ⟨b, i, (congrArg _ e).trans_le ((rank_mul_le_left ..).trans small)⟩⟩

variable (l : Filter ι) (A : ι → Native X) {δ : ℝ≥0∞}

structure Steps (𝔅 : Set 𝔽) (U : Bool → ∀ i, (A i).Sub) : Prop where
  full (b i) : (A i).Full (U b i)
  out (g : Laurent.Sym) : ∀ s ∈ 𝔅, ∀ᶠ i in l, U false i ≤ (U true i).comap ((A i).y (g • s))

variable {l A}

theorem Tames.within {U W : Bool → ∀ i, (A i).Sub} (h : ∀ b, Tames l A ε δ (U b) (W b) S) (pos : δ ≠ 0) (fin : δ ≠ ∞) (u : Steps l A 𝔅 U) (w : Steps l A 𝔅 W) {a}
    (m : a ∈ Kept.mixed 𝔅 S) : ∀ᶠ i in l, Within (A i) (ε + ε) (3 * δ) ((U false i).map ((A i).y a)) (W true i) := by
  obtain ⟨t, mem, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure m
  choose b i s j off k e using fun j : Fin t.length => mem _ (t.get_mem j)
  have two (b : 𝔽) : ev (ev b) = QuaternionForms.move (TestsBoundedBy.even.trans TestsBoundedBy.even) b := Grand.Variety.move_move' ..
  simpa only [e, List.get_eq_getElem, Fin.sum_univ_getElem] using Tames.mixed h pos fin (fun i => ⟨u.full _ i, (w.full · i)⟩) j (u := fun j => ev (ev (b j))) (V := far)
    (fun j => ⟨two _ ▸ lies_range .., off j⟩) (fun g j => let ⟨γ, e⟩ := QuaternionForms.exists_move_eq (TestsBoundedBy.even.trans TestsBoundedBy.even) (b j); by
      simpa only [two, e, smul_smul] using (u.out (g * γ) _ (i j)).and (w.out (g * γ) _ (i j))) k

theorem within_copy {A : Native X} {U W : A.Sub} (u : A.Full U) (w : A.Full W) {g : Laurent.Sym} {a : 𝔽} (h : Within A ε δ (U.map (A.y (g • a))) W) :
    Within A ε δ (U.map (A.y a)) W := by
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := Serves.out (K := X.self.C) g ∅ (fun _ => a) countable_empty nofun
  refine (h.map (emb X.self.C 𝔽 θ⁻¹.1)).imp fun _ => .imp_right (QuaternionForms.Gauge.mono _ ?_ (sup_le_sup_right (Submodule.map_le_iff_le_comap.2 (w _)) _)).trans
  rintro _ ⟨v, m, rfl⟩
  refine ⟨_, ⟨_, u θ m, rfl⟩, ?_⟩
  simp only [← Module.End.mul_apply, ← map_mul A.y]
  rw [← show emb X.self.C 𝔽 θ * a = g • a * emb X.self.C 𝔽 θ from e 0, ← mul_assoc, ← map_mul, θ.inv_mul, map_one, one_mul]

theorem within_fraction {A : Native X} {U W W' : A.Sub} {σ a β : 𝔽} {m : ℝ≥0} {γ} (full : A.Full W) (le : 𝔤 W ⊥ ≤ m) (near : 𝔤 W' W ≤ γ) (large : 1 - η ≤ ‖σ‖) (eq : ‖σ * a - β‖ ≤ η)
    (den : Within A ε δ (W.map (A.y σ)) W') (num : Within A ε δ (U.map (A.y β)) W') :
    letI ε := ε + (η + η); Within A (ε + ε) (δ + γ + (δ + γ + .ofReal (ε + ε) * m)) (U.map (A.y a)) W := by
  obtain ⟨y, -, rank⟩ := exists_idempotent X.self.C (sub_nonneg.2 (rank_le_one σ)) (sub_le_self _ (norm_nonneg _))
  obtain ⟨p, q, unit⟩ := exists_add X.self.C (x := σ) (y := emb X.self.C 𝔽 y) (by simp [rank])
  obtain ⟨u, e⟩ := isUnit_iff_rank.2 (unit.trans (by simp [rank]))
  have small : ‖u - σ‖ ≤ η := by rw [e, add_sub_cancel_left]; exact (rank_mul_le_mid ..).trans (by simpa [rank, add_comm] using large)
  have down {U} (h : Within A ε δ U W') : Within A ε (δ + γ) U W := h.imp fun w => .imp_right fun h =>
    (QuaternionForms.Gauge.triangle ..).trans (add_le_add h ((QuaternionForms.Gauge.sup_sup ..).trans (by rwa [QuaternionForms.Gauge.self, add_zero])))
  exact within_div (σ := u) full le ((down den).near (by linarith [norm_nonneg (u - σ)])) ((down num).near ((norm_sub_le_norm_sub_add_norm_sub _ (σ * a) _).trans
    (add_le_add (sub_mul u.1 σ a ▸ (rank_mul_le_left ..).trans small) eq)))

end FormsAsCovers.Summit.Far.Halves.Kept
