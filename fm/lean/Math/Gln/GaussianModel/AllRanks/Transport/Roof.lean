import Gln.GaussianModel.AllRanks.Transport.Matching

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Filter
open Variety (Consts)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

attribute [local irreducible] spread

variable {K F Γ ι : Type} [OpField K] [OpField F] [Consts K F] [AddCommMonoid Γ] [Finite ι] {L : Lin} [Tensor L] [Complete L] [Products L] {s d d' : ℕ}
  {N V : Set F} {ε : ℝ} {Box : Set Γ}

def gr (q : Op L) : L.Sub Bool := q.graph.comap (.pair (.pull fun _ => true) (.pull fun _ => false))

@[simp] theorem mem_gr {q : Op L} {x} : x ∈ gr q ↔ q (x true) = x false := by
  rw [gr, Lin.Sub.mem_comap, Mat.pair_app]; exact Op.rel_graph.trans (by simp)

theorem map_gr (q : Op L) : (gr q).map (.pull fun _ : Unit => true) = ⊤ :=
  top_unique fun x _ => Lin.Sub.mem_map.2 ⟨(cond · (x ()) (q (x ()))), by simp, by simp⟩

theorem Carries.excess_image_diag_le {Z : L.Sub Bool} {q : Op L} (h : Carries (fun _ => Z) (gr q) ε) (r : rk Z ≤ 1 + ε) : exc ((diag fun _ => q).image Z) Z ≤ 2 * ε := by
  have a : (paired (fun _ => Z) (gr q) true).map (.pull fun _ : Unit => true) ≤ (Z ⊓ (diag fun _ => q).preimage Z).map (.pull fun _ => true) := map_le_iff.2 fun x m => by
    obtain ⟨z, p, e, rfl⟩ := mem_paired.1 m
    exact Lin.Sub.mem_map.2 ⟨(z · true), mem_inf.2 ⟨p true, by simpa [mem_gr.1 (e _)] using p false⟩, by simp⟩
  have b := ((excess_mono₃ le_rfl a).trans (excess_map_le₃ _ (gr q) _)).trans (h true)
  rw [map_gr, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at b
  refine (excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 (inf_le_right (a := Z)))).trans ((Lin.Map.excess_image_le₄ ..).trans ?_)
  rw [excess_of_ge₂ inf_le_left]; linarith [rk_map_le (.pull fun _ : Unit => true) (Z ⊓ (diag fun _ => q).preimage Z)]

def Within (Box : Set Γ) (n : Shape F (Γ × (Fin s → ℕ))) (N : Set F) (d : ℕ) : Prop :=
  ∃ U, n ≤ shape U ∧ ∀ t ∈ U, t.l.1 ∈ Box → t.f ∈ N ∧ ∀ i, t.l.2 i ≤ d

variable (Γ s) in
def narrow (f : V.Finite) (d : ℕ) : Finset (Term F (Γ × (Fin s → ℕ))) := (finite_pol (d := d) f).toFinset.image fun t => ⟨t.f, 0, t.l⟩

theorem mem_narrow {f : V.Finite} {t} : t ∈ narrow Γ s f d ↔ t.l.1 = 0 ∧ t.f ∈ V ∧ ∀ i, t.l.2 i ≤ d := by
  simp only [narrow, Finset.mem_image, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨_, m, e⟩ => e ▸ ⟨rfl, m⟩, fun ⟨e, m⟩ => ⟨⟨t.f, t.l.2⟩, m, by rw [← e]⟩⟩

theorem Within.mul {n : Shape F (Γ × (Fin s → ℕ))} (h : Within Box n N d) (f : V.Finite) : Within Box (shape (narrow Γ s f d') * n) (Variety.tens V N) (d' + d) := by
  obtain ⟨U, l, h⟩ := h
  refine ⟨Term.tens (narrow Γ s f d') U, mul_le_mul' le_rfl l, Finset.forall_mem_image₂.2 (Finset.forall_mem_image.2 fun a m => Finset.forall_mem_image.2 fun b n k => ?_)⟩
  rw [mem_narrow] at m
  have := h b n (by simpa [m.1] using k)
  exact ⟨Set.mul_mem_mul ⟨_, m.2.1, rfl⟩ ⟨_, this.1, rfl⟩, fun i => add_le_add (m.2.2 i) (this.2 i)⟩

variable (Γ) in
structure Labels (𝒢 : Space K F L s) where
  γ : AddChar Γ (Op L)
  lies : ∀ l, Lies 𝒢.S (γ l)
  commute_ρ : ∀ l f, Commute (γ l) (𝒢.ρ f)
  commute_c : ∀ l q, Commute (γ l) (𝒢.c q)

theorem Space.commute_op (𝒢 : Space K F L s) {Θ : Fin s → Op L} {q} (o : Lies (Set.range odd \ 𝒢.S) q) (h : ∀ j, Commute q (Θ j)) (t) : Commute q (𝒢.op Θ t) :=
  (𝒢.commute_ρ o _).mul_right ((Space.commute_of_lies (𝒢.lies_c _) o).symm.mul_right (commute_power h))

namespace Labels
variable {𝒢 : Space K F L s} (ℓ : Labels Γ 𝒢)

def act (Θ : Fin s → Op L) (t : Term F (Γ × (Fin s → ℕ))) : Op L := ℓ.γ t.l.1 * 𝒢.op Θ ⟨t.f, t.l.2⟩

theorem commute_op {Θ} (h : 𝒢.Mean Θ) (l t) : Commute (ℓ.γ l) (𝒢.op Θ t) :=
  (ℓ.commute_ρ ..).mul_right ((ℓ.commute_c ..).mul_right (commute_power fun j => Space.commute_of_lies (ℓ.lies l) (h.lies j)))

theorem act_mul {Θ} (h : 𝒢.Mean Θ) (a b) : ℓ.act Θ (a * b) = ℓ.act Θ a * ℓ.act Θ b := by
  rw [act, act, act, (ℓ.commute_op h ..).symm.mul_mul_mul_comm, ← ℓ.γ.map_add_eq_mul, Space.op, Space.op, Space.op,
    ((𝒢.commute ..).mul_left (commute_power fun j => (𝒢.commute_ρ (h.lies j) _).symm).symm).mul_mul_mul_comm,
    (commute_power fun j => Space.commute_of_lies (𝒢.lies_c _) (h.lies j)).symm.mul_mul_mul_comm]
  simp [power_add h.comm, mono.map_add_eq_mul]

def Smooth (Θ : Bool → Fin s → Op L) (𝒳 : Set Γ → L.Sub Bool) (𝒯 : Finset (Set Γ)) (x : Finset (Term F (Γ × (Fin s → ℕ))) × ℕ) : Prop :=
  ∀ᶠ g in away (x.1 : Set (Term F (Γ × (Fin s → ℕ)))), ∀ B ∈ 𝒯, ∀ B' ∈ 𝒯,
    exc (spread (fun t b => ℓ.act (Θ b) (g • t)) {t | t ∈ x.1 ∧ ∀ l ∈ B, t.l.1 + l ∈ B'} (𝒳 B)) (𝒳 B') ≤ 4 * 𝒯.card / (x.2 + 1)

theorem exists_smooth {Θ : Bool → Fin s → Op L} (mean : ∀ b, 𝒢.Mean (Θ b)) (𝒯 : Bool → Finset (Set Γ)) (𝒟 : Finset _) (one : ∀ x ∈ 𝒟, 1 ∈ Prod.fst x) (Y : L.Sub Bool)
    {A : Set Site} (c : A.Countable) : ∃ U, 1 ∈ U ∧ (∀ t ∈ U, Lies Aᶜ t.f) ∧ shape U ≤ cost 𝒟 ∧
      ∀ a, ∀ x ∈ 𝒟, ℓ.Smooth Θ (fun B => spread (fun t b => ℓ.act (Θ b) t) {t | t ∈ U ∧ t.l.1 ∈ B} Y) (𝒯 a) x := by
  let 𝒳 (U : Finset (Term F (Γ × (Fin s → ℕ)))) (B : Set Γ) := spread (fun t b => ℓ.act (Θ b) t) {t | t ∈ U ∧ t.l.1 ∈ B} Y
  obtain ⟨U, o, off, l, h⟩ := Transport.exists_smooth 𝒟 one (fun U => ∑ a, ∑ B ∈ 𝒯 a, rk (𝒳 U B) / (4 * (𝒯 a).card)) (fun U =>
    ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => div_nonneg (rk_nonneg _) (by positivity), (Finset.sum_le_sum (g := fun _ => 1 / 2) fun a _ => by
      rw [← Finset.sum_div]
      exact div_le_of_le_mul₀ (by positivity) (by simp) ((Finset.sum_le_sum fun _ _ => rk_le_card _).trans (by simp; linarith))).trans (by simp)⟩) c
  refine ⟨U, o, off, l, fun a x m => (h x m).mono fun g h B _ B' n => ?_⟩
  have le B : 𝒳 U B ≤ 𝒳 (g • x.1 * U) B := spread_mono (fun t k => ⟨Finset.subset_mul_right _ (Finset.mem_smul_finset.2 ⟨1, one x m, smul_one g⟩) k.1, k.2⟩) le_rfl
  have sum : ∑ a, ∑ B ∈ 𝒯 a, exc (𝒳 (g • x.1 * U) B) (𝒳 U B) / (4 * (𝒯 a).card) ≤ (x.2 + 1 : ℝ)⁻¹ := by
    simp only [excess_of_ge₂ (le _), sub_div, Finset.sum_sub_distrib]; linarith
  have z a B : 0 ≤ exc (𝒳 (g • x.1 * U) B) (𝒳 U B) / (4 * (𝒯 a).card) := div_nonneg (exc_nonneg ..) (by positivity)
  refine le_trans (excess_mono₃ (spread_le_iff.2 fun t k y p => ?_) le_rfl) ((div_le_iff₀' (by have := Finset.card_pos.2 ⟨_, n⟩; positivity)).1
    (((Finset.single_le_sum (fun B _ => z a B) n).trans (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (s := 𝒯 a) fun B _ => z a B) (Finset.mem_univ a))).trans sum))
  suffices 𝒳 U B ≤ (diag fun b => ℓ.act (Θ b) (g • t)).preimage (𝒳 (g • x.1 * U) B') by simpa using this p
  refine spread_le_iff.2 fun u j y p => Lin.Map.mem_preimage.2 ?_
  simp only [diag_apply, ← Op.mul_apply, ← ℓ.act_mul (mean _)]
  exact mem_spread (ρ := fun t b => ℓ.act (Θ b) t) ⟨Finset.mul_mem_mul (Finset.smul_mem_smul_finset k.1) j.1, k.2 _ j.2⟩ p

theorem exists_invariant_roof {Θ : Bool → Fin s → Op L} {α : Type} [Fintype α] {q : α → Op L} {I : Submonoid (Op L)} {Y : L.Sub Bool} (mean : ∀ b, 𝒢.Mean (Θ b))
    (𝒯 : Bool → Finset (Set Γ)) {𝒟 : Finset _} (one : ∀ x ∈ 𝒟, 1 ∈ Prod.fst x) (wide : Within (s := s) Box (cost 𝒟) N d) (fN : N.Finite) (zero : 0 ∈ Box)
    (lies : ∀ r ∈ I, Lies (Set.range odd \ 𝒢.S) r) (com : ∀ r ∈ I, ∀ b j, Commute r (Θ b j))
    (all : ∀ l ∈ Box, ∀ r ∈ I, ∃ k, q k = ℓ.γ l * r) (car : ∀ k, Carries (fun _ => Y) (gr (q k)) ε)
    (near : ∀ᶠ g in away N, rk (spread (fun t b => 𝒢.op (Θ b) (g • t)) (pol N s d) Y) ≤ 1 + ε) :
    ∃ 𝒳 : Set Γ → L.Sub Bool, (∀ B, 0 ∈ B → Y ≤ 𝒳 B) ∧ (∀ B ⊆ Box, rk (𝒳 B) ≤ 1 + (1 + 2 * Fintype.card α) * ε) ∧
      (∀ r ∈ I, ∀ B, ∀ x ∈ 𝒳 B, (fun b => r (x b)) ∈ 𝒳 B) ∧ ∀ a, ∀ x ∈ 𝒟, ℓ.Smooth Θ 𝒳 (𝒯 a) x := by
  obtain ⟨A, cA, near⟩ := near
  obtain ⟨U, o, off, l, smooth⟩ := ℓ.exists_smooth mean 𝒯 𝒟 one (spread (fun r _ => r) (I : Set (Op L)) Y) cA
  have swap r (m : r ∈ I) b t x : r (𝒢.op (Θ b) t x) = 𝒢.op (Θ b) t (r x) := congr($((𝒢.commute_op (lies r m) (com r m b) t).eq) x)
  refine ⟨_, fun B z y m => ?_, fun B sub => ?_, fun r m B => ?_, smooth⟩
  · simpa [act, Space.op] using mem_spread (ρ := fun t b => ℓ.act (Θ b) t) (S := {t | t ∈ U ∧ t.l.1 ∈ B}) ⟨o, z⟩ (mem_spread (ρ := fun r _ => r) (S := I) I.one_mem m)
  · obtain ⟨U', l', wide⟩ := wide
    obtain ⟨g, fit⟩ := shape_le.1 (l.trans l')
    obtain ⟨h, fix, far⟩ := exists_off (fN.smul_set (a := g⁻¹)) (U.finite_toSet.image Term.f) cA (Set.forall_mem_image.2 off)
    have r : rk _ ≤ _ := near (h * g⁻¹) fun a m => mul_smul h g⁻¹ a ▸ far _ ⟨a, m, rfl⟩
    have mem t (m : t ∈ U) (n : t.l.1 ∈ Box) y (k : y ∈ Y) :
        (fun b => 𝒢.op (Θ b) ⟨t.f, t.l.2⟩ (y b)) ∈ spread (fun t b => 𝒢.op (Θ b) ((h * g⁻¹) • t)) (pol N s d) Y := by
      simpa [Space.op, mul_smul, fix _ ⟨t, m, rfl⟩] using
        mem_spread (ρ := fun t b => 𝒢.op (Θ b) ((h * g⁻¹) • t)) (S := pol N s d) (f := ⟨g • t.f, t.l.2⟩) (wide _ (fit t m) n) k
    generalize spread _ (pol N s d) Y = Z at r mem
    have yz : Y ≤ Z := fun y m => by simpa [Space.op] using mem 1 o zero y m
    refine (rk_mono (b := ⨆ k, (diag fun _ => q k).image Z) (spread_le_iff.2 fun t m y p => ?_)).trans ((rk_le_rk_add_excess _ Z).trans ?_)
    · suffices spread (fun r _ => r) (I : Set (Op L)) Y ≤ (diag fun b => ℓ.act (Θ b) t).preimage (⨆ k, (diag fun _ => q k).image Z) by simpa using this p
      refine spread_le_iff.2 fun r n y p => Lin.Map.mem_preimage.2 ?_
      obtain ⟨k, e⟩ := all _ (sub m.2) r n
      exact le_iSup (fun k => (diag fun _ => q k).image Z) k (Lin.Map.mem_image.2 ⟨_, mem t m.1 (sub m.2) y p, by simp [e, act, swap r n]⟩)
    have := (Finset.sum_le_sum (s := .univ) fun k _ => ((car k).mono (Y := fun _ => Z) (fun _ => yz) le_rfl).excess_image_diag_le r).trans'
      (Finset.apply_sup_le_sum (f := (exc · Z)) (by simp) (excess_sup_le₂ ..) _)
    rw [Finset.sup_univ_eq_iSup, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; linarith
  have keep {Φ : Type} {ρ : Φ → Bool → Op L} {S X} (h : ∀ f ∈ S, ∀ x ∈ X, (fun b => r (ρ f b (x b))) ∈ spread ρ S X) x (k : x ∈ spread ρ S X) :
      (fun b => r (x b)) ∈ spread ρ S X := by
    simpa using spread_le_iff (Y := (diag fun _ => r).preimage (spread ρ S X)).2 (by simpa using h) k
  refine keep fun t k y p => ?_
  have e l x : r (ℓ.γ l x) = ℓ.γ l (r x) := congr($((Space.commute_of_lies (ℓ.lies l) (lies r m)).eq.symm) x)
  simpa [act, e, swap r m] using mem_spread (ρ := fun t b => ℓ.act (Θ b) t) k (keep (fun r' n _ => mem_spread (ρ := fun r _ => r) (I.mul_mem m n)) y p)

end Labels

variable {E : Type} [AddCommGroup E] [Module ℚ E] {dim : ℕ} (X : Variety K E dim) {D : Val E → ℝ}

theorem exists_narrow {𝒮} (h : 𝒮 ∈ X.sections D) (k : ℕ) : ∃ 𝒩 ∈ X.sections 0, ∃ 𝒮' ∈ X.sections D, ∀ V ∈ 𝒩, ∀ N ∈ 𝒮', ∀ (f : V.Finite) d d' n,
    Within Box n N d → ∃ N ∈ 𝒮, ∃ d, Within Box (shape (narrow Γ s f d') ^ k * n) N d := by
  induction k with
  | zero => exact ⟨_, univ_mem, _, h, fun _ _ N m _ d _ n w => ⟨N, m, d, by simpa⟩⟩
  | succ k ih =>
    obtain ⟨𝒩, a, 𝒮, b, h⟩ := ih
    obtain ⟨𝒩', a', 𝒮', b', l⟩ := mem_prod_iff.1 (X.tendsto_tens (D := 0) ((zero_add D).symm ▸ b))
    exact ⟨_, inter_mem a a', _, b', fun V v N m f d d' n w => by rw [pow_succ, mul_assoc]; exact h V v.1 _ (@l (V, N) ⟨v.2, m⟩) f _ d' _ (w.mul f)⟩

theorem Space.rim_sigma_le_card_mul (𝒢 : Space K F L s) {J : Type} [Finite J] {ι : J → Type} [∀ j, Finite (ι j)] {Θ : ∀ j, ι j → Fin s → Op L} {M : ∀ j, L.Sub (ι j)}
    (h : ∀ j, 𝒢.enlargement₂ V d (Θ j) (M j) ≤ ε) : 𝒢.enlargement₂ V d (fun k : Σ j, ι j => Θ k.1 k.2) (.sigma M) ≤ Nat.card J * ε := by
  refine le_trans (excess_mono₃ (c := Lin.Sub.sigma fun j => spread (fun t k => 𝒢.op (Θ j k) t) (pol V s d) (M j)) (spread_le_iff.2 fun t m x k =>
    mem_sigma.2 fun j => mem_spread (ρ := fun t k => 𝒢.op (Θ j k) t) m (mem_sigma.1 k j)) le_rfl) ?_
  rw [Lin.Sub.sigma, Lin.Sub.sigma]; exact excess_inter_le fun j => (excess_comap_le₄ ..).trans (h j)

theorem Carries.of_sigma {J : Type} [Finite J] {ι : J → Type} [∀ j, Finite (ι j)] {M : ∀ j, L.Sub (ι j)} {Y} (h : Carries Y (.sigma M) ε) (j) :
    Carries (fun k => Y ⟨j, k⟩) (M j) ε := by
  classical
  have := h.map (Sigma.mk j)
  rwa [show (Lin.Sub.sigma M).map (.pull (Sigma.mk j)) = M j from le_antisymm (map_le_iff.2 fun x m => by simpa using mem_sigma.1 m j) fun x m =>
    Lin.Sub.mem_map.2 ⟨fun k => Pi.single (M := fun j => ι j → L.M) j x k.1 k.2, mem_sigma.2 fun k => by obtain rfl | n := eq_or_ne k j <;> simp [*], by simp⟩] at this

theorem exists_steps {k : ℝ} (hard : RamanujanBound.HardWith L k) {𝒢 : Space K X.F L s} (gen : 𝒢.Generated (X.sections 0)) (i : Fin s) {J : Type} [Finite J] (ι : J → Type)
    [∀ j, Finite (ι j)] (pos : 0 ≤ D) (hε : 0 < ε) : ∃ δ > 0, ∀ 𝒩 ∈ X.sections 0, ∃ R, ∀ᶠ N in X.sections D, ∃ V ∈ 𝒩, 1 ∈ V ∧ V.Finite ∧
      ∀ d (Θ : ∀ j, ι j → Fin s → Op L) (M : ∀ j, L.Sub (ι j)) (A : Set Site), A.Countable → (∀ j k, 𝒢.Mean (Θ j k)) →
        (∀ j, ∀ᶠ g in away V, 𝒢.enlargement₂ (g • V) d (Θ j) (M j) ≤ δ) → ∃ (w : Twist L R) (Y : (Fin s → Op L) → L.Sub Bool),
          w.I ≤ (lying (Op L) (Set.range odd \ A)).toSubmonoid ∧ (∀ j, Carries (Y ∘ Θ j) (M j) ε) ∧
          ∀ j k, ∀ᶠ g in away N, rk (spread (fun t b => 𝒢.op (Θ j k) (g • t) * w.Λ b ^ t.l i) (pol N s d) (Y (Θ j k))) ≤ 1 + ε := by
  classical
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > (0 : ℝ), (9 * Nat.card (Σ j, ι j) + 10) * δ = ε := ⟨_, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨θ, hθ, l⟩ := exists_pos_mul_lt hδ (Nat.card J)
  refine ⟨θ, hθ, fun 𝒩 m => (exists_step X hard gen i (Σ j, ι j) pos hδ m).imp fun R h => h.mono fun N ⟨V, m, o, f, h⟩ => ⟨V, m, o, f, fun d Θ M A c mean fol => ?_⟩⟩
  obtain ⟨w, Y, lies, car, near⟩ := h d (fun k => Θ k.1 k.2) (.sigma M) A c (fun _ => mean ..) <|
    (eventually_all.2 fol).mono fun g h => (𝒢.rim_sigma_le_card_mul h).trans l.le
  exact ⟨w, Y, lies, car.of_sigma, fun j k => near ⟨j, k⟩⟩

end Grand.Transport
