import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.CyclicQuotients

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Roots
open Carrier Index Model Model.Noise

variable {I : Index} {X : Primes} {M : Model I} {t : I.K} {d k : I.N}

abbrev Rel (M : Model I) := M.Noise ((int I).prod (int I))

abbrev term (d j : I.N) : ((int I).pow (d + 1)).Hom (int I) := .eval _ _ j

def links (d : I.N) : ((int I).pow (d + 1)).Hom (((int I).prod (int I)).pow d) := .pi d fun j => (term d j).prod (term d (j + 1))

def chain (t : I.K) (d : I.N) (Γ : Rel M) : M.Noise ((int I).pow (d + 1)) :=
  (Noise.pi _ fun _ => M.β t).pull (links d) (.pi d fun _ => Γ)

def stuck (r : M.Rank) (t : I.K) (Γ : Rel M) : I.K := r.gap (M.β t) (Γ.map (.fst _ _))

def form (d : I.N) (a : I.N → I.Z) : ((int I).pow (d + 1)).Hom (int I) := .sum (d + 1) fun k => a k • term d k

def value (d : I.N) (a : I.N → I.Z) (A₀ A₁ : I.Z) : I.Z := Z.sum (d + 1) fun k => a k * A₁.npow k * A₀.npow (d - k)

variable {Γ Γ' : Rel M} (r : M.Rank)

theorem mem_chain {x} : x ∈ chain t d Γ ↔ (∀ j ≤ d, term d j x ∈ M.β t) ∧ ∀ j < d, couple (term d j x) (term d (j + 1) x) ∈ Γ := by
  rw [chain, Noise.mem_pull, Noise.mem_pi, Noise.mem_pi]
  exact and_congr (by simp only [N.lt_add_one_iff]) (forall₂_congr fun j lt => by rw [links, Hom.eval_pi lt, Hom.prod_app])

theorem chain_mono (h : Γ ≤ Γ') : chain t d Γ ≤ chain t d Γ' :=
  le_iff.2 fun _ m => mem_chain.2 ((mem_chain.1 m).imp_right fun k j lt => h (k j lt))

theorem map_term_le (le : k ≤ d) : (chain t d Γ).map (term d k) ≤ M.β t := map_le_iff.2 fun _ m => (mem_chain.1 m).1 k le

theorem map_form_le {a : I.N → I.Z} {W} (ha : Internal a) (h : ∀ k, (a k).size ≤ W) :
    (chain t d Γ).map (form d a) ≤ M.β (t + W) := map_le_iff.2 fun _ m => Noise.sum_mem fun j lt => by
  rw [Hom.smul_app]
  exact smul_mem ((mem_chain.1 m).1 j (N.lt_add_one_iff.1 lt)) (by linarith [h j])

theorem gap_chain_le : r.gap (chain t d Γ) (chain t d Γ') ≤ d.val * r.gap Γ Γ' := by
  refine (r.gap_pull_le ..).trans ?_
  have : (Noise.pi d fun _ => Γ) ⊓ Noise.pi d (fun _ => Γ') = Noise.pi d fun _ => Γ ⊓ Γ' := by
    ext x
    rw [mem_inf, Noise.mem_pi, Noise.mem_pi, Noise.mem_pi]
    simp [imp_and, forall_and]
  rw [r.gap_self, r.gap_eq, this, r.dim_pi d fun _ => Γ, r.dim_pi d fun _ => Γ ⊓ Γ', r.gap_eq]
  simp [mul_sub]

theorem le_dim_chain (pos : 0 ≤ t) (le : Γ ≤ (M.β t).prod (M.β t)) : t + d.val * (r.dim Γ - t) ≤ r.dim (chain t d Γ) := by
  have h : (Noise.pi (d + 1) fun _ => M.β t) ≤ chain t d ((M.β t).prod (M.β t)) := le_iff.2 fun x m => by
    rw [Noise.mem_pi] at m
    exact mem_chain.2 ⟨fun j le => m j (N.lt_add_one_iff.2 le), fun j lt => by
      simpa using ⟨m j (N.lt_add_one_iff.2 lt.le), m (j + 1) (by simpa)⟩⟩
  have h₁ := r.dim_mono h
  have h₂ := gap_chain_le r (t := t) (d := d) (Γ := (M.β t).prod (M.β t)) (Γ' := Γ)
  rw [r.gap_of_ge le, r.gap_of_ge (chain_mono le), r.dim_prod, r.dim_β pos] at h₂
  rw [r.dim_pi _ fun _ => M.β t, N.sum_const, r.dim_β pos] at h₁
  push_cast at h₁
  linarith

theorem dim_ker_le (pos : 0 ≤ t) : r.dim ((chain t d Γ).pull (term d 0) ⊥) ≤ d.val * (r.dim Γ - t + stuck r t Γ) := by
  set Z := (chain t d Γ).pull (term d 0) ⊥ with hZ
  let Y (j : I.N) := Z.pull (term d (j + 1)) ⊥
  have hY : Internal Y := by fun_prop
  have zero {j x} (m : x ∈ Z.iInf j Y) : x ∈ chain t d Γ ∧ ∀ k ≤ j, term d k x = 0 := by
    obtain ⟨m, h⟩ := (mem_iInf hY).1 m
    refine ⟨pull_le m, fun k le => ?_⟩
    rcases eq_zero_or_pos k with rfl | p
    · simpa using (Noise.mem_pull.1 m).2
    · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 (by simpa using N.add_one_le_iff.2 p : 1 ≤ k)
      simpa using (Noise.mem_pull.1 (h k (N.add_one_le_iff.1 le))).2
  have last : Z.iInf d Y = ⊥ := le_bot_iff.1 <| le_iff.2 fun x m => mem_bot.2 <| pow_ext fun j lt => by
    simpa using (zero m).2 j (N.lt_add_one_iff.1 lt)
  rw [← r.dim_iInf d Y Z, last, r.dim_bot, zero_add]
  refine N.sum_le _ fun j lt => ?_
  have h₁ : r.gap (Z.iInf j Y) (Y j) ≤ r.dim ((Z.iInf j Y).map (term d (j + 1))) := r.nearly_mem.1 <|
    ((r.nearly_app_mem (V := ⊥)).2 (r.gap_bot _).le).mono le_rfl fun x m h => Noise.mem_pull.2 ⟨iInf_le_left m, h⟩
  have h₂ : (Z.iInf j Y).map (term d (j + 1)) ≤ (Γ.pull (.fst _ _) ⊥).map (.snd _ _) := map_le_iff.2 fun x m =>
    Noise.mem_map.2 ⟨_, Noise.mem_pull.2 ⟨(mem_chain.1 (zero m).1).2 j lt, by simpa using (zero m).2 j le_rfl⟩, by simp⟩
  unfold stuck
  linarith [r.dim_mono h₂, r.dim_map_le (Γ.pull (.fst _ _) ⊥) (.snd _ _), r.dim_map Γ (.fst _ _),
    r.dim_le_add_gap (M.β t) (Γ.map (.fst _ _)), r.dim_β pos]

theorem gap_first_le (pos : 0 ≤ t) (le : Γ ≤ (M.β t).prod (M.β t)) :
    r.gap (M.β t) ((chain t d Γ).map (term d 0)) ≤ d.val * stuck r t Γ := by
  rw [r.gap_of_ge (map_term_le (by simp)), r.dim_β pos]
  linarith [dim_ker_le r (d := d) (Γ := Γ) pos, le_dim_chain r (d := d) pos le, r.dim_map (chain t d Γ) (term d 0)]

theorem dim_chain_le (pos : 0 ≤ t) : r.dim (chain t d Γ) ≤ t + d.val * (r.dim Γ - t + stuck r t Γ) := by
  linarith [dim_ker_le r (d := d) (Γ := Γ) pos, r.dim_map (chain t d Γ) (term d 0), r.dim_β pos,
    r.dim_mono (map_term_le (t := t) (Γ := Γ) (by simp : 0 ≤ d))]

def HasResidue (Q : M.Quot) (Γ : Rel M) (A₀ A₁ : I.Z) : Prop := ∀ z y, couple z y ∈ Γ → A₀ • y - A₁ • z ∈ Q.ideal

variable {Q : M.Quot} {A₀ A₁ : I.Z}

theorem HasResidue.mul (h : HasResidue Q Γ A₀ A₁) (c : I.Z) : HasResidue Q Γ (c * A₀) (c * A₁) := fun z y m => by
  simpa [mul_smul, smul_sub] using Q.ideal.smul_mem c (h z y m)

theorem HasResidue.sup (h : HasResidue Q Γ A₀ A₁) {K : M.Noise (int I)} (ker : ∀ x ∈ K, x ∈ Q.ideal) :
    HasResidue Q (Γ ⊔ K.prod K) A₀ A₁ := fun z y m => by
  obtain ⟨a, ha, b, hb, e⟩ := Noise.mem_sup.1 m
  obtain ⟨a, a', rfl⟩ := exists_couple a
  obtain ⟨b, b', rfl⟩ := exists_couple b
  simp only [mem_prod, fst_couple, snd_couple, couple_add, couple_inj] at hb e
  convert add_mem (h _ _ ha) (sub_mem (Q.ideal.smul_mem A₀ (ker _ hb.2)) (Q.ideal.smul_mem A₁ (ker _ hb.1))) using 1
  rw [← e.1, ← e.2]; module

theorem HasResidue.term (h : HasResidue Q Γ A₀ A₁) (le : k ≤ d) :
    ∀ x ∈ chain t d Γ, A₀.npow k • term d k x - A₁.npow k • term d 0 x ∈ Q.ideal := fun x m => by
  have := Q.induction m (fun j => (A₀.npow j * A₁.npow (k - j)) • Roots.term d j - A₁.npow k • Roots.term d 0) k (by simp)
    fun j lt x m => by
      convert Q.ideal.smul_mem (A₀.npow j * A₁.npow (k - (j + 1))) (h _ _ ((mem_chain.1 m).2 j (lt.trans_le le))) using 1
      have : k - j = k - (j + 1) + 1 := N.val_inj.1 (by simp [lt.le, N.add_one_le_iff.2 lt]; ring)
      simp only [Hom.sub_app, Hom.smul_app, this, Z.npow_succ]; module
  simpa using this

theorem HasResidue.form (h : HasResidue Q Γ A₀ A₁) {a : I.N → I.Z} (ha : Internal a) :
    ∀ x ∈ chain t d Γ, A₀.npow d • form d a x - value d a A₀ A₁ • Roots.term d 0 x ∈ Q.ideal := fun x m => by
  have := Q.induction m (fun j => A₀.npow d • Hom.sum j (fun k => a k • Roots.term d k) -
      (Z.sum j fun k => a k * A₁.npow k * A₀.npow (d - k)) • Roots.term d 0) (d + 1) (by simp) fun j lt x m => by
    have le := N.lt_add_one_iff.1 lt
    convert Q.ideal.smul_mem (a j * A₀.npow (d - j)) (h.term le x m) using 1
    have : A₀.npow d = A₀.npow (d - j) * A₀.npow j := by rw [← Z.npow_add, tsub_add_cancel_of_le le]
    simp only [Hom.sub_app, Hom.smul_app]
    rw [Hom.sum_succ, Z.sum_succ, this, Hom.smul_app]; module
  simpa [Roots.form, value] using this

variable {T : Theory I X} {Γ : Rel T.gen} {Γ' : Rel T.loc} {Q : T.loc.Quot} (p : I.P) (γ : Option X.G) (δ : I.K)
  {f : ((int I).pow (d + 1)).Hom (int I)} {c v : I.Z} {Z : T.loc.Noise (int I)}

theorem ht_chain {H} (h : T.Ht 0 Γ H) : T.Ht 0 (chain t d Γ) (d.val * H) :=
  (((Pretheory.Neutral.β t).pi _ 0).pull _ (Pretheory.Ht.pi (H := fun _ => H) fun _ _ => h)).mono (by simp)

theorem hat_chain_le : T.hat (chain t d Γ) ≤ chain t d (T.hat Γ) :=
  (T.hat_pull_le ..).trans (by rw [T.hat_pi, T.hat_pi, T.hat_beta]; rfl)

theorem image_le_gap (h : ∀ x ∈ chain t d Γ', c • f x - v • term d 0 x ∈ Q.ideal) (ker : ∀ x ∈ Z, x ∈ Q.ideal)
    (size : Q.N.size ≤ t) (box : Γ ≤ (T.gen.β t).prod (T.gen.β t)) (le : Γ' ≤ T.hat Γ) :
    Q.image (T.marking₂ p γ δ) v ≤ (T.marking₂ p γ δ).gap ((T.hat (chain t d Γ)).map f) Z + 2 * d.val * stuck (T.marking₂ p γ δ) t Γ' := by
  set r := T.marking₂ p γ δ
  have pos := Q.N.size_nonneg.trans size
  have h₁ : stuck r t (T.hat Γ) ≤ stuck r t Γ' := r.gap_mono le_rfl (map_mono le)
  have h₂ := r.gap_mono (chain_mono (t := t) (d := d) le) (le_refl (T.hat (chain t d Γ)))
  have h₃ := dim_chain_le r (d := d) (Γ := T.hat Γ) pos
  rw [r.gap_of_ge hat_chain_le, T.dim_hat] at h₂
  rw [T.dim_hat] at h₃
  linarith [Q.image_le_gap r h ker size, gap_first_le r (d := d) pos (le.trans (by simpa using T.hat_mono box)),
    le_dim_chain T.rk (d := d) pos box, r.gap_triangle ((chain t d Γ').map f) ((T.hat (chain t d Γ)).map f) Z,
    r.gap_map_le (chain t d Γ') (T.hat (chain t d Γ)) f, mul_le_mul_of_nonneg_left h₁ d.val_nonneg]

theorem gap_le_image {W} (h : ∀ x ∈ chain t d Γ', c • f x - v • term d 0 x ∈ Q.ideal) (ker : ∀ x ∈ Z, x ∈ Q.ideal)
    (size : Q.N.size ≤ W) (box : (chain t d Γ').map f ≤ T.loc.β W) (same : (T.marking₂ p γ δ).gap (T.hat Γ) Γ' = 0) :
    (T.marking₂ p γ δ).gap ((T.hat (chain t d Γ)).map f) Z + Q.image (T.marking₂ p γ δ) c ≤
      Q.image (T.marking₂ p γ δ) v + (T.marking₂ p γ δ).gap (T.loc.β W) Z := by
  set r := T.marking₂ p γ δ
  have := (r.gap_mono (hat_chain_le (t := t) (d := d) (Γ := Γ)) le_rfl).trans (gap_chain_le r (Γ' := Γ'))
  rw [same] at this
  linarith [Q.gap_le_image r h ker size box, r.gap_triangle ((T.hat (chain t d Γ)).map f) ((chain t d Γ').map f) Z,
    r.gap_map_le (T.hat (chain t d Γ)) (chain t d Γ') f]

end FiniteCoverTheory.DivisibilityMarkings.Roots
