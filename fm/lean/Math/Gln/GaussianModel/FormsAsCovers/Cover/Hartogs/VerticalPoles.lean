import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.OrderLowerBounds
import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.MonomialRelations

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Grand Grand.Place FormsAsCovers.Powers FormsAsCovers.Powers.Bands
open GaussianFoundations.Laurent (Op Products)
open QuaternionForms (rks)
open scoped GaussianFoundations.Laurent

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω']

theorem Poly.emb {k : Class Ω} {k' : Class Ω'} {x n a} (h : Poly k x n a) (σ : SitedFieldEmbedding Ω Ω') (l : ∀ {a : Ω.Sub (Unit ⊕ Unit)}, k a → k' (σ a)) : Poly k' (σ x) n (σ a) := by
  induction h with
  | const a b => exact .const (l a) (b.hom σ.toHom)
  | copy g => simpa using .copy g
  | mul _ _ a b => simpa using a.mul b
  | add _ _ a b => simpa [relAdd] using a.add b

variable [Complete Ω] [Products Ω] {k : SubField Ω} {β : Type} [Finite β] {h : β → Maass.Height k ⊤} {𝒰 : Ultrafilter ℕ} (𝓢 : ModeratePlaces h 𝒰) {δ ε η σ τ : ℝ}

def Margin (δ σ : ℝ) : Prop := 0 < σ ∧ ∀ (a : Op Ω) {r}, 0 < r → (∀ b, HasSize ((h b).emb a.graph) (2 * δ * r) 0) → Most 𝓢.μ σ fun x => rks (-σ) (valueAt 𝓢 x a) ≤ σ * r

theorem eventually_margin (pos : 0 < σ) : ∀ᶠ δ in 𝓝 0, Margin 𝓢 δ σ := by
  obtain ⟨C, m⟩ := exists_markov 𝓢
  filter_upwards [(Continuous.tendsto' (f := fun δ => C * (2 * δ)) (by fun_prop) 0 0 (by simp)).eventually_le_const (pow_pos pos 3)] with δ l
  exact ⟨pos, fun a r p => m a _ σ _ pos (mul_pos pos p) (by nlinarith)⟩

variable {𝓢} in
theorem Margin.low [Volume.Exact k] (margin : Margin 𝓢 δ σ) {f Φ d} {K S Q C I : Ω.Sub Unit} {T U : Set Site} (m : IsMatrix f) (cK : IsCompl K S) (cQ : IsCompl Q S)
    (kS : k S) (kQ : k Q) (kΦ : k Φ) (kI : k I) (p : IsPacking Φ) (iQ : Indep Q Φ) (of : On U f) (oK : On T K) (oS : On T S) (oQ : On T Q) (oΦ : On T Φ)
    (dis : Disjoint U T) (count : (U ∪ T).Countable) (oC : On (U ∪ T)ᶜ C) (lt : rk C < 1)
    (size : ∀ P, k P → On T P → ∀ b, HasSize ((h b).emb (C ⊔ P)) (2 * δ * (1 - rk (C ⊔ P))) 0) (near : exc I (C ⊔ pack Φ (glue f K S Q)) ≤ η * (1 - rk C))
    (onto : exc ⊤ (I ⊔ (C ⊔ pack Φ vertical)) ≤ η * (1 - rk C)) (low : Low 𝓢 (proj K S) d ε) (le : ε ≤ τ) (u : 0 < rk S) (small : 4 * ε + 8 * η ≤ τ * rk S) :
    Low 𝓢 f d (2 * σ + τ) := by
  have inv : IsMatrix Φ.relSymm := isMatrix_iff.2 ⟨fun w => by simpa using mem_map_snd.1 (p.target.ge (show w ∈ _ by simp)),
    fun u r => (p.packs.eq_iff (rel_relSymm.1 r) (Rel.zero (R := Φ))).2 rfl⟩
  have row {K} (c : IsCompl K S) (g : Mat _ Unit) : ∃ e : Op Ω, e.graph = (proj K S).relComp ((relOfMat g).relComp Φ.relSymm) ∧
      (∀ P : Class Ω, P K → P S → P Φ → P e.graph) ∧ ∀ {u w s}, Φ.Rel u w → (e (w ()) = s () ↔ s ∈ S ∧ g.app u - s ∈ K) :=
    (Op.exists_graph.2 ((isMatrix_proj c).relComp (.relComp (A := relOfMat g) (by simp [isMatrix_iff]) inv))).imp fun e eq => ⟨eq, fun P a b c =>
      eq ▸ Class.relComp _ (link_mem a (Class.top _) b) (Class.relComp _ (by simp) (Class.relSymm _ c)), fun {u w s} r => by
        have this (v) : Φ.Rel v w ↔ v = u := ⟨fun t => (p.packs.eq_iff t r).2 rfl, (· ▸ r)⟩
        rw [← Op.rel_graph, eq]; simp [this]⟩
  obtain ⟨⟨j, -, mj, vj⟩, e, ge, me, ve⟩ := And.intro (row cQ .fst) (row cK .snd)
  obtain ⟨f, rfl⟩ := Op.exists_graph.2 m
  have ker (w) : w ∈ pack Φ (Q.prod ⊤) ↔ j (w ()) = 0 := by
    obtain ⟨u, r⟩ := mem_map_snd.1 (p.target.ge (show w ∈ _ by simp))
    exact (p.packs.mem_pack_iff r).trans (.trans (by simp) (vj (s := 0) r).symm)
  have oP : On T (pack Φ (Q.prod ⊤)) := Class.pack _ oΦ (by in_class)
  have rP : 1 - rk (pack Φ (Q.prod ⊤)) = rk S / 2 := by rw [p.rk_pack (by indep), eq_sub_of_add_eq' (isCompl_iff_rk.1 cQ).2]; simp; ring
  have nj : ‖j‖ = rk S / 2 := by
    have := rk_map_snd_add (R := j.graph)
    rw [show j.graph.comap .inl = pack Φ (Q.prod ⊤) by ext; simp [ker, ← relPreimage_bot], IsMatrix.rk_eq (Op.exists_graph.1 ⟨j, rfl⟩)] at this
    exact (eq_sub_of_add_eq this).trans (by simpa using rP)
  obtain ⟨t, tiny, main⟩ := exists_transfer 𝓢 (b := f * j) (e := e) (E := pack Φ (glue f.graph K S Q)) count
    (Op.graph_mul ▸ Class.relComp _ (On.mono of (by simp)) (On.mono (mj _ oQ oS oΦ) (by simp))) (On.mono (me _ oK oS oΦ) (by simp)) oC lt (fun w m => by
      obtain ⟨_, n, r⟩ := mem_pack.1 m
      obtain ⟨a, x, b, y, rfl⟩ := Lin.Sub.mem_sup.1 n
      obtain ⟨⟨x, s⟩, y⟩ := And.intro (rel_inf.1 (mem_iff_rel.1 x)) (Lin.Sub.mem_prod.1 y)
      rw [Op.mul_apply, (vj r).2 ⟨(rel_pow.1 s).1, by convert y.1 using 1; ext; simp⟩, (ve r).2 ⟨(rel_pow.1 s).2, by convert y.2 using 1; ext; simp⟩]
      exact Op.rel_graph.1 x) (fun w m => by simp [(ker w).1 m]) kI (size _ (Class.pack _ kΦ (Class.prod _ kQ (Class.top _))) oP)
  have q := sub_pos.2 lt; have ε0 := dist_nonneg.trans low.choose_spec.1; have σ0 := margin.1
  have τ0 := ε0.trans le
  obtain ⟨w, kw, quasi⟩ : ∃ w : Op Ω, k w.graph ∧ j * w * j = j := by
    obtain ⟨a, rfl⟩ := (Volume.const_iff k).1 (mj _ kQ kS kΦ)
    obtain ⟨b, e⟩ := Op.regular a
    exact ⟨_, (Volume.const_iff k).2 ⟨b, rfl⟩, by rw [← map_mul, ← map_mul, e]⟩
  rw [(On.indep oC (On.mono oP (by simp)) disjoint_compl_left).rk_sup, sub_sub_cancel, rP] at tiny
  replace onto : 1 - rk (I ⊔ (C ⊔ pack Φ (Q.prod ⊤))) ≤ η * (1 - rk C) := le_trans (by
    simp only [exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one]; gcongr; exact rel_le_iff.2 fun _ _ r => rel_prod.2 ⟨bot_le (a := Q) (rel_prod.1 r).1, by simp⟩) onto
  refine ⟨f, by rw [dist_self]; positivity, ((margin.2 t (by positivity) tiny).and (Low.most (a := e) (d := d) (ε := ε) ?_)).mono (by linarith) ?_⟩
  · obtain ⟨a, eq⟩ := Op.exists_graph.2 (IsMatrix.relComp (A := relOfMat .snd) (by simp [isMatrix_iff, Pi.zero_def]) inv)
    obtain ⟨b, near, most⟩ := low
    refine ⟨b * a, by grw [ge, Op.graph_mul, eq, dist_relComp, dist_self, add_zero, near], most.mono le_rfl ((ae_value 𝓢 b a).mono fun x e l => ?_)⟩
    exact e.2.1 ▸ (QuaternionForms.rks_mul_int_le (value_const 𝓢 (eq ▸ Class.relComp _ (by simp) (Class.relSymm _ kΦ)) x) ..).trans l
  filter_upwards [main, ae_value 𝓢 f j, ae_value 𝓢 j w, ae_value 𝓢 (j * w) j] with x main a b c ⟨l, l'⟩
  specialize main (d x - ε) (-σ)
  have mul := QuaternionForms.mul_le_rks_mul (value_apart 𝓢 (On.indep of (mj _ oQ oS oΦ) dis) x) (d x - ε + -σ) 0
  rw [QuaternionForms.rks_of_regular (s := 0) (value_const 𝓢 kw x) (by rw [← b.2.1, ← c.2.1, quasi]) le_rfl, b.1, nj, add_zero, ← a.2.1] at mul
  grw [← mul, l, l', onto, near] at main
  refine (QuaternionForms.rks_mono _ (show _ ≤ d x - ε + -σ by linarith)).trans (le_of_mul_le_mul_left ?_ (mul_pos q u))
  linarith [mul_le_mul_of_nonneg_left small q.le]

end

end FormsAsCovers.Cover.Hartogs
