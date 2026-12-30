import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.RuleSequences

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds Diagonal.Pairing
open Submodule (span map_le_iff_le_comap)
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {S : Pairing X} {C : S.Contacts} {𝒞 : Alphabet X} {D D' E w : P → ℝ} {κ ε δ : ℝ} {p q : S.Rule} {b N : Set S.E}
  {M : Set X.self.Fn} {r : ℝ≥0∞}

local notation "𝔽" => X.self.Fn
local notation "I" => ℕ × ℕ × ℕ

theorem seed_le : span S.Φᵐᵒᵖ S.seed ≤ S.gen 0 := Submodule.span_le.2 fun u m => lat_subset ⟨1, one_mem_secs_of_nonneg le_rfl, u, m, by simp⟩

theorem exists_multiples {W} (fin : Rk W ⊥ ≠ ∞) (h : Rk W (S.image N (S.gen D)) < r) :
    ∃ M ⊆ (secs X D : Set 𝔽), M.Finite ∧ Rk W (⨆ j : M × N, (span _ S.seed).map (S.act (j.2 * S.x j.1))) < r := by
  simp only [iSup_prod, iSup_subtype]
  refine exists_finite_right Rk fin (((Rk.closure_right ..).ge.trans (Rk.anti_right (iSup₂_le fun f m => Rk.le_closure_iff.2 (Rk_map_gen (forall_mem_image2.2 ?_))))).trans_lt h)
  exact fun s i u k => Submodule.mem_iSup_of_mem s <| Submodule.mem_iSup_of_mem i <| Submodule.mem_iSup_of_mem f <| Submodule.mem_iSup_of_mem m ⟨u, Submodule.subset_span k, mul_smul ..⟩

structure NearExchange (q : S.Rule) (D w D' E : P → ℝ) (r : ℝ≥0∞) (δ : ℝ) where
  σ : 𝔽
  (f v : S.E)
  A : Set 𝔽
  b : Set S.E
  finite : A.Finite ∧ b.Finite
  den : q.den.1 = f * S.x σ
  sec : insert σ A ⊆ secs X E
  poly : insert f (b ∪ q.B) ⊆ S.poly E E
  narrow : b ⊆ S.poly w D'
  small : ‖v‖ ≤ δ
  spans : Rk ((S.gen D).map (S.act (S.x σ))) (S.image (S.x '' A) (S.gen 0)) ≤ r
  trades : ∀ s ∈ A, ∃ g ∈ AddSubmonoid.closure (image2 (· * S.x ·) (b ∪ q.B) (secs X w)), v ∣ f * S.x s - g

def NearExchange.copy (t : NearExchange q D w D' E r δ) (Θ : Thaws C) (γ : 𝔖) : NearExchange (q.copy γ) D w D' E r δ where
  σ := γ • t.σ
  f := γ • t.f
  v := γ • t.v
  A := (γ • ·) '' t.A
  b := (γ • ·) '' t.b
  finite := t.finite.imp (.image _) (.image _)
  den := by rw [q.den_copy, t.den, smul_mul', map_smul]
  sec := image_insert_eq.ge.trans (image_subset_iff.2 fun _ m => smul_mem_sections₃ γ (t.sec m))
  poly := by
    rw [show (q.copy γ).B = (γ • ·) '' q.B from rfl, ← image_union]; exact image_insert_eq.ge.trans (image_subset_iff.2 fun _ m => copy_mem_poly γ (t.poly m))
  narrow := image_subset_iff.2 fun _ m => copy_mem_poly γ (t.narrow m)
  small := by simpa using t.small
  spans := by simpa only [image_image, map_smul] using (Θ.copy γ _ D 0 (t.finite.1.image _)).trans t.spans
  trades := forall_mem_image.2 fun s m => let ⟨g, k, e, h⟩ := t.trades s m
    ⟨_, smul_mem_closure γ (forall_mem_image2.2 fun f a s b => ⟨γ • f, a.imp (⟨f, ·, rfl⟩) (⟨f, ·, rfl⟩), _, smul_mem_sections₃ γ b, by simp only [smul_mul', map_smul]⟩) k,
      γ • e, by simpa only [smul_sub, smul_mul', map_smul] using congr(γ • $h)⟩

variable (C 𝒞) in
def HasNearExchanges (D w D' : P → ℝ) : Prop := ∀ ε > 0, ∀ r > 0, ∃ E, IsConvex E ∧ ∀ δ > 0, ∃ Z q, 𝒞.Spells Z q ∧
  ∀ᶠ j in tripleUltrafilter, C.Slight ε (q j).B ∧ Nonempty (NearExchange (q j) D w D' E r δ)

theorem Alphabet.exists_family (𝒞 : Alphabet X) {T : Set Site} {σ υ : 𝔽} {α : 𝔽 → 𝔽} (f : M.Finite) (c : T.Countable) (pos : 0 < κ) (z : 0 ≤ D) (le : w ≤ D)
    (hσ : IsUnit σ ∧ σ ∈ 𝒞.sec ((κ / 2) • X.first) ∧ Lies Tᶜ σ) (unit : IsUnit υ) (mυ : υ ∈ 𝒞.sec (D + (κ / 2) • X.first))
    (mα : ∀ s ∈ M, α s ∈ 𝒞.sec (D + (κ / 2) • X.first) ∧ (s ∈ secs X w → α s ∈ 𝒞.sec (w + (κ / 2) • X.first))) : ∃ Z ⊆ Tᶜ, ∃ (ρ σ' υ' : I → 𝔽) (α' : 𝔽 → I → 𝔽),
      (σ' ∈ 𝒞.ring Z ∧ lim₃ σ' = lim₃ ρ * diagonalUltrapowerEmbedding σ ∧ ∀ j, IsUnit (σ' j) ∧ σ' j ∈ 𝒞.sec (κ • X.first) ∧ Lies Tᶜ (σ' j)) ∧
      (υ' ∈ 𝒞.ring Z ∧ lim₃ υ' = lim₃ ρ * diagonalUltrapowerEmbedding υ ∧ ∀ j, IsUnit (υ' j) ∧ υ' j ∈ 𝒞.sec (D + κ • X.first)) ∧
      ∀ s ∈ M, α' s ∈ 𝒞.ring Z ∧ lim₃ (α' s) = lim₃ ρ * diagonalUltrapowerEmbedding (α s) ∧ ∀ j, α' s j ∈ 𝒞.sec (D + κ • X.first) ∧ (s ∈ secs X w → α' s j ∈ 𝒞.sec (w + κ • X.first)) := by
  obtain ⟨Z, sub, ρ, h⟩ := 𝒞.exists_again ((((f.image α).insert υ).insert σ).prod (toFinite {(κ / 2) • X.first, D + (κ / 2) • X.first, w + (κ / 2) • X.first})) c (half_pos pos)
  have all (s : 𝔽) : Lies ∅ᶜ s := by simpa using Nominal.lies s
  have half : (κ / 2) • X.first + (κ / 2) • X.first = κ • X.first := by module
  have this (s) (m : s ∈ M) : ∃ a ∈ 𝒞.ring Z, lim₃ a = lim₃ ρ * diagonalUltrapowerEmbedding (α s) ∧ ∀ j, a j ∈ 𝒞.sec (D + κ • X.first) ∧ (s ∈ secs X w → a j ∈ 𝒞.sec (w + κ • X.first)) := by
    simp only [← half, ← add_assoc]
    by_cases n : s ∈ secs X w
    · obtain ⟨a, r, e, k⟩ := h ⟨.inr (.inr ⟨s, m, rfl⟩), .inr (.inr rfl)⟩ ((mα s m).2 n) (empty_subset _) (all _)
      exact ⟨a, r, e, fun j => ⟨𝒞.mono (by gcongr) (k j).2.1, fun _ => (k j).2.1⟩⟩
    · obtain ⟨a, r, e, k⟩ := h ⟨.inr (.inr ⟨s, m, rfl⟩), .inr (.inl rfl)⟩ (mα s m).1 (empty_subset _) (all _)
      exact ⟨a, r, e, fun j => ⟨(k j).2.1, (absurd · n)⟩⟩
  choose! α' hα using this
  obtain ⟨a, r, e, k⟩ := h ⟨.inl rfl, .inl rfl⟩ hσ.2.1 le_rfl hσ.2.2
  obtain ⟨b, r', e', k'⟩ := h ⟨.inr (.inl rfl), .inr (.inl rfl)⟩ mυ (empty_subset _) (all _)
  rw [add_assoc, half] at k'
  have z' := (X.isBig_first.smul (half_pos pos)).2
  exact ⟨Z, sub, ρ, a, b, α', ⟨r, e, fun j => half ▸ (k j).imp_left (· ⟨hσ.1, z'⟩)⟩, ⟨r', e', fun j => (k' j).imp (· ⟨unit, add_nonneg z z'⟩) And.left⟩, hα⟩

namespace Thaws

variable (Θ : Thaws C)

theorem spread {T : Set Site} {σ τ : I → 𝔽} (x : ∀ i, Lies Tᶜ (σ i)) (y : ∀ i, Lies Tᶜ (τ i)) {α β : 𝔽 → I → 𝔽} {a : I → 𝔽} {s} (e : lim₃ a = lim₃ σ * diagonalUltrapowerEmbedding s) :
    ∀ L : List (𝔽 × 𝔽), (∀ p ∈ L, (Lies T p.1 ∧ lim₃ (α p.1) = lim₃ σ * diagonalUltrapowerEmbedding p.1) ∧ Lies T p.2 ∧ lim₃ (β p.2) = lim₃ τ * diagonalUltrapowerEmbedding p.2) →
      lim₃ (fun i => (L.map fun p => S.x (α p.1 i) * S.y (β p.2 i)).sum * S.x (a i)) = lim₃ (fun i => S.x (σ i) * S.y (τ i) * S.x (σ i)) * Θ.hom (total S L * S.x s)
  | [], _ => by simp [total]
  | p :: L, h => by
    obtain ⟨⟨⟨l, f⟩, k, g⟩, h⟩ := List.forall_mem_cons.1 h
    have add (f g : I → S.E) : lim₃ (fun i => f i + g i) = lim₃ f + lim₃ g := map_add lim₃ f g
    have mul (f g : I → S.E) : lim₃ (fun i => f i * g i) = lim₃ f * lim₃ g := map_mul lim₃ f g
    have comm (φ ψ : 𝔽 →ₒ S.E) {t : 𝔽} {σ : I → 𝔽} (l : Lies T t) (x : ∀ i, Lies Tᶜ (σ i)) :=
      (commute_of_lies ((UltraPower.map tripleUltrafilter φ).lies_iff.2 (diagonalUltrapowerEmbedding.lies_iff.2 l)) ((UltraPower.map tripleUltrafilter ψ).lies_iff.2 (UltraPower.lies_mk tripleUltrafilter x))).left_comm
    simp only [total, List.map_cons, List.sum_cons, add_mul, add, map_add, mul_add]
    refine congrArg₂ _ ?_ (spread x y e L h)
    simp only [mul, ← UltraPower.map_mk]
    simp only [e, f, g, map_mul, Θ.x, Θ.y, mul_assoc, comm _ _ l y, comm _ _ k x, comm _ _ l x]

variable (𝒞) in
theorem exists_spells (p : S.Rule) (fb : b.Finite) (narrow : b ⊆ S.poly w D') (cw : w ∈ 𝒞.degs) (cv : IsConvex D') (fM : M.Finite) (sub : M ⊆ secs X D) (cD : IsConvex D)
    (pos : 0 < κ) : ∃ E, IsConvex E ∧ ∀ Q : S.Rule → Prop, (∀ t : Θ.Terms 𝒞.toLetters p b M κ w D' E, ∃ i, Q (t.q i)) → ∃ Z q, 𝒞.Spells Z q ∧ ∀ᶠ j in tripleUltrafilter, Q (q j) := by
  obtain ⟨G, cG, mσ, mτ, poly⟩ := p.deg
  obtain ⟨H, cH, le⟩ := 𝒞.above (Divisors.sup_mem cG (Divisors.sup_mem (𝒞.convex cw) (Divisors.sup_mem cv (Divisors.sup_mem cD convex_zero))))
  simp only [sup_le_iff] at le
  obtain ⟨GH, wH, DH', DH, z⟩ := le
  have big := X.isBig_first.smul pos
  have this (g) (m : g ∈ b ∪ p.B) : ∃ L, total S L = g ∧ ∀ x ∈ L, (x.1 ∈ secs X H ∧ x.2 ∈ secs X H) ∧ (g ∈ b → x.1 ∈ secs X w ∧ x.2 ∈ secs X D') := by
    by_cases k : g ∈ b
    · exact (exists_terms (narrow k)).imp fun _ h => ⟨h.2, fun x m => ⟨(h.1 x m).imp (sections_mono₂ wH ·) (sections_mono₂ DH' ·), fun _ => h.1 x m⟩⟩
    · exact (exists_terms (poly_mono GH GH (poly (m.resolve_left k)))).imp fun _ h => ⟨h.2, fun x m => ⟨h.1 x m, (absurd · k)⟩⟩
  choose! L sum deg using this
  obtain ⟨A, fA, all, iσ, iτ, iM, iL⟩ : ∃ A : Set 𝔽, A.Finite ∧ A ⊆ secs X H ∧ p.σ.1 ∈ A ∧ p.τ.1 ∈ A ∧ M ⊆ A ∧ ∀ g ∈ b ∪ p.B, ∀ x ∈ L g, x.1 ∈ A ∧ x.2 ∈ A :=
    ⟨_, (((fM.union ((fb.union p.finite).biUnion fun g _ => (L g).finite_toSet.biUnion fun x _ => toFinite {x.1, x.2})).insert p.τ.1).insert p.σ.1).inter_of_left _,
      inter_subset_right, ⟨.inl rfl, sections_mono₂ GH mσ⟩, ⟨.inr (.inl rfl), sections_mono₂ GH mτ⟩, fun _ m => ⟨.inr (.inr (.inl m)), sections_mono₂ DH (sub m)⟩, fun g m x k =>
      ⟨⟨.inr (.inr (.inr (mem_biUnion m (mem_biUnion k (.inl rfl))))), (deg g m x k).1.1⟩, .inr (.inr (.inr (mem_biUnion m (mem_biUnion k (.inr rfl))))), (deg g m x k).1.2⟩⟩
  obtain ⟨T, cT, lies⟩ := exists_lies_all fA.countable
  have unit {σ : I → 𝔽} (u : ∀ i, IsUnit (σ i)) (s : 𝔽ˣ) : IsUnit (lim₃ σ * diagonalUltrapowerEmbedding s.1) := ((Pi.isUnit_iff.2 u).map _).mul (s.isUnit.map _)
  obtain ⟨τ, β, hτ, eβ, mβ⟩ := (Letters.all X).exists_pair fA all cv (𝒞.convex cH) DH' pos cT
  obtain ⟨τ', hτ', eτ, -⟩ := (Letters.all X).exists_units (mβ _ iτ · |>.1) (add_nonneg z big.2) (eβ _ iτ ▸ unit (hτ · |>.1) p.τ) countable_empty fun _ => by simpa using Nominal.lies _
  have := fA.to_subtype
  obtain ⟨U, cU, on⟩ := exists_lies (τ', fun s : A => β s)
  rw [lies_prod] at on
  have z' := (X.isBig_first.smul (half_pos pos)).2
  obtain ⟨σ₁, α₁, hσ, eα, mα⟩ := 𝒞.exists_pair fA all cw cH wH (half_pos pos) (cT.union cU)
  obtain ⟨υ₁, hυ, eυ, -⟩ := 𝒞.exists_units (mα _ iσ · |>.1) (add_nonneg z z') (eα _ iσ ▸ unit (hσ · |>.1) p.σ) countable_empty fun _ => by simpa using Nominal.lies _
  choose Z zone ρ σ₂ υ₂ α₂ rσ rυ rα using fun i => 𝒞.exists_family fA (cT.union cU) pos z wH (hσ i) (hυ i).1 (hυ i).2.1 (mα · · i)
  let F₂ (g i j) := ((L g).map fun p => S.x (α₂ i p.1 j) * S.y (β p.2 i)).sum
  have mem (g) (m : g ∈ b ∪ p.B) (i j) : F₂ g i j ∈ S.poly (H + κ • X.first) (H + κ • X.first) :=
    list_sum_mem (List.forall_mem_map.2 fun x k => AddSubmonoid.subset_closure ⟨_, 𝒞.le _ ((rα i _ (iL g m x k).1).2.2 j).1, _, (mβ _ (iL g m x k).2 i).1, rfl⟩)
  have cE := Divisors.add_mem (𝒞.convex cH) big.1
  have up := le_add_of_nonneg_right (a := H + κ • X.first) big.2
  let q (i j) : S.Rule := ⟨(((rυ i).2.2 j).1.mul ((rσ i).2.2 j).1).unit, (hτ' i).1.unit, (F₂ · i j) '' p.B, p.finite.image _, _, Divisors.add_mem cE big.1,
    𝒞.le _ (𝒞.mul ((rυ i).2.2 j).2 ((rσ i).2.2 j).2.1), sections_mono₂ up (hτ' i).2.1, image_subset_iff.2 fun g m => poly_mono up up (mem g (.inr m) i j)⟩
  have wild (i) {t} (m : t ∈ secs X (H + κ • X.first)) (l : Lies U t) : (fun _ => t) ∈ wilds X (Z i) := ⟨⟨_, cE, fun _ => m⟩, fun _ _ => l.mono fun _ a b => zone i b (.inr a)⟩
  have spells (i) : 𝒞.Spells (Z i) (q i) := by
    refine ⟨mul_mem (rυ i).1 (rσ i).1, wild i (hτ' i).2.1 (on.1.apply i), _, image_subset_iff.2 fun g m => ?_, p.finite.image (F₂ · i), fun j => (image_image (· j) (F₂ · i) _).symm⟩
    rw [mem_preimage, show F₂ g i = ((L g).map fun p j => S.x (α₂ i p.1 j) * S.y (β p.2 i)).sum by ext; simp only [Pi.list_sum_apply, List.map_map]; rfl]
    exact list_sum_mem (List.forall_mem_map.2 fun x k => let ⟨a, b⟩ := iL g (.inr m) x k
      AddSubmonoid.subset_closure ⟨_, (rα i _ a).1, _, wild i (mβ _ b i).1 ((on.2.apply ⟨_, b⟩).apply i), rfl⟩)
  refine ⟨_, cE, fun Q h => (of_choices (p := (Q <| q · ·)) ?_).elim fun i h => ⟨_, _, spells i, h⟩⟩
  filter_upwards [eventually_choice (eυ.trans (eα _ iσ)) (rσ · |>.2.1) (rυ · |>.2.1),
    fA.eventually_all.2 fun s m => eventually_choice (eα s m) (rσ · |>.2.1) (rα · s m |>.2.1)] with j eυ eα
  replace hσ (i) := (rσ i).2.2 (j i)
  replace mα (s m i) := (rα i s m).2.2 (j i)
  let σ (i) := σ₂ i (j i)
  let α (s i) := α₂ i s (j i)
  have off (i) : Lies Tᶜ (σ i) := (hσ i).2.2.mono (by simp)
  have den (i) : (q i (j i)).den.1 = S.x (υ₂ i (j i)) * S.y (τ' i) * S.x (σ i) := (congrArg (· * _) (map_mul S.x ..)).trans
    ((commute_of_lies (S.y.lies_iff.2 (on.1.apply i)) (S.x.lies_iff.2 ((hσ i).2.2.mono (by simp)))).symm.right_comm _)
  have first {a s} (e : lim₃ a = lim₃ σ * diagonalUltrapowerEmbedding s) := Θ.spread (α := fun _ i => υ₂ i (j i)) (β := fun _ => τ') off (hτ · |>.2.2) e [(p.σ.1, p.τ.1)]
    (List.forall_mem_singleton.2 ⟨⟨lies _ iσ, eυ⟩, lies _ iτ, eτ.trans (eβ _ iτ)⟩)
  simp only [total, List.map_singleton, List.sum_singleton] at first
  refine h ⟨fun i => q i (j i), σ, _, fun i => S.x (σ i) * S.y (τ i) * S.x (σ i), α, fun g i => F₂ g i (j i), den, fun _ => rfl,
    fun i => ⟨(hσ i).1, 𝒞.le _ (hσ i).2.1⟩, fun i => AddSubmonoid.subset_closure ⟨_, 𝒞.le _ ((rυ i).2.2 _).2, _, (hτ' i).2.1, rfl⟩, fun s m i => (mα s (iM m) i).imp_left (𝒞.le _ ·),
    fun g m i => ⟨mem g m i _, fun j => list_sum_mem (List.forall_mem_map.2 fun x k => AddSubmonoid.subset_closure
      ⟨_, 𝒞.le _ ((mα _ (iL g m x k).1 i).2 ((deg g m x k).2 j).1), _, (mβ _ (iL g m x k).2 i).2 ((deg g m x k).2 j).2, rfl⟩)⟩,
    fun s m => ?_, ?_, fun s m => first (eα s (iM m)), fun g m s k => ?_, fun {ε δ} s l => ?_⟩
  · simp only [α, σ, ← UltraPower.map_mk, eα s (iM m), map_mul, Θ.x]
  · simpa only [den, map_one, mul_one] using! first (a := σ) (s := 1) (by rw [map_one, mul_one])
  · simpa only [sum g m] using Θ.spread (α := α) off (hτ · |>.2.2) (eα s (iM k)) (L g) fun x k => (iL g m x k).imp (fun m => ⟨lies _ m, eα _ m⟩) fun m => ⟨lies _ m, eβ _ m⟩
  have := p.finite.to_subtype
  refine (Θ.slight (L := fun g : p.B => L g) (σ := σ) (τ := τ) (a := fun _ x => α x.1) (b := fun _ x => β x.2)
    (C.mono le_rfl (range_subset_iff.2 fun g => (sum g (.inr g.2)).symm ▸ g.2) s) l fun g x k => (iL g (.inr g.2) x k).imp (eα _) fun m => ?_).mono
      fun i => C.mono le_rfl (image_eq_range ..).le
  exact (eβ _ m).trans (commute_of_lies (diagonalUltrapowerEmbedding.lies_iff.2 (lies _ m)) (UltraPower.lies_mk tripleUltrafilter (hτ · |>.2.2))).symm

variable {Θ} in
theorem Terms.spans (t : Θ.Terms 𝒞.toLetters p b M κ w D' E) (cE : IsConvex E) (pos : 0 < κ) (cD : IsConvex D) {A} (sub : A ⊆ M) (f : A.Finite)
    (h : Rk (S.gen D) (⨆ j : A × ({1} : Set S.E), (span _ S.seed).map (S.act (j.2 * S.x j.1))) < r) :
    ∀ᶠ i in tripleUltrafilter, Rk ((S.gen D).map (S.act (S.x (t.σ i)))) (S.image (S.x '' ((t.α · i) '' A)) (span _ S.seed)) < r := by
  have := f.to_subtype
  simp only [image_image, image_eq_range _ A, ← range_comp']
  exact Θ.rank (f := 1) (g := fun s : A => S.x s) cD (Divisors.sup_mem (Divisors.add_mem (convex_first X pos.le) cD) (Divisors.add_mem cE convex_zero)) (by rw [map_one, mul_one])
    (fun s => t.lim_α s (sub s.2)) (fun i => (map_gen (t.unit i).2 D).trans (gen_mono le_sup_left))
    (fun i s u m => gen_mono le_sup_right (map_gen (t.α_mem s (sub s.2) i).1 0 ⟨u, m, rfl⟩)) (by simpa [iSup_prod] using h)

variable (𝒞) (free : S.IsFree)
include Θ free

theorem exists_bottom (cD : IsConvex D) (s : C.Slight ε p.B) (l : ε < δ) (h : Rk (S.gen D) p.ker < r) : ∃ E, IsConvex E ∧ ∃ Z q, 𝒞.Spells Z q ∧
    ∀ᶠ j in tripleUltrafilter, C.Slight δ (q j).B ∧ (q j).B ⊆ S.poly E E ∧ Rk ((S.gen D).map (S.act (q j).den)) (S.image (q j).B (S.gen E)) < r := by
  obtain ⟨G, cG, -, -, h⟩ := p.exists_bottom (free.finite cD) h
  obtain ⟨M, sub, f, h⟩ := exists_multiples ((Rk.map_left ..).trans_ne (free.ne_top cD _)) h
  obtain ⟨E, cE, k⟩ := Θ.exists_spells 𝒞 p finite_empty (empty_subset _) (𝒞.first le_rfl) cD f sub cG one_pos
  refine ⟨E, cE, k (fun q => C.Slight δ q.B ∧ q.B ⊆ S.poly E E ∧ Rk ((S.gen D).map (S.act q.den)) (S.image q.B (S.gen E)) < r) fun t => ?_⟩
  have := f.to_subtype; have := p.finite.to_subtype
  obtain ⟨i, s, h⟩ := ((t.slight s l).and (Θ.rank cD (Divisors.sup_mem (Divisors.add_mem cE (Divisors.add_mem (convex_first X zero_le_one) cD))
    (Divisors.add_mem cE (Divisors.add_mem cE convex_zero))) t.lim_den (fun j : M × p.B => t.lim_F j.2 (.inr j.2.2) j.1 j.1.2)
    (fun i => map_le_iff_le_comap.2 fun u m => gen_mono le_sup_left (by simpa only [t.den, ← mul_smul] using! free.poly_gen (t.f_mem i) (u := S.x (t.σ i) • u) (map_gen (t.unit i).2 D ⟨u, m, rfl⟩)))
    (fun i j u m => gen_mono le_sup_right (by rw [mul_smul]; exact free.poly_gen (t.F_mem _ (.inr j.2.2) i).1 (map_gen (t.α_mem _ j.1.2 i).1 0 ⟨u, m, rfl⟩))) h)).exists
  refine ⟨i, s, (t.rel i).trans_le (image_subset_iff.2 fun g m => (t.F_mem g (.inr m) i).1), lt_of_le_of_lt ?_ h⟩
  rw [t.rel]
  refine Rk.anti_right (iSup₂_le (forall_mem_range.2 fun j => ?_))
  grw [map_mul_act, seed_le, map_gen (t.α_mem _ j.1.2 i).1, add_zero]
  exact le_image ⟨_, j.2.2, rfl⟩

theorem Rk_gen_le (cD : D ∈ 𝒞.degs) (pos : 0 < κ) : Rk (S.gen D) ⊥ ≤ Rk (S.image (S.x '' 𝒞.sec (D + κ • X.first)) (span _ S.seed)) ⊥ := by
  refine ENNReal.le_of_forall_pos_le_add fun r z _ => ?_
  obtain ⟨M, sub, f, h⟩ := exists_multiples (N := {1}) (D := D) (r := r) (free.finite (𝒞.convex cD)) (by simpa)
  obtain ⟨E, cE, k⟩ := Θ.exists_spells 𝒞 1 finite_empty (empty_subset _) cD convex_zero f sub (𝒞.convex cD) pos
  obtain ⟨_, _, -, k⟩ := k (fun _ => Nonempty _) fun t => ⟨0, ⟨t⟩⟩
  obtain ⟨t⟩ := Filter.eventually_const.1 k
  obtain ⟨i, h⟩ := (t.spans cE pos (𝒞.convex cD) le_rfl f h).exists
  rw [← Rk.map_eq (injective_act ((t.unit i).1.map S.x).unit), Submodule.map_bot, add_comm]
  exact (Rk.triangle ..).trans (add_le_add h.le (Rk.mono_left (Pairing.image_mono (Set.image_mono (image_subset_iff.2 fun s m => (t.α_mem s m i).2 (sub m))) le_rfl)))

theorem nearTrades (h : ∀ ε > 0, ∃ (p : S.Rule) (b : Set S.E), b.Finite ∧ b ⊆ S.poly w D' ∧ p.GeneratesSectionsModulo D w b ∧ C.Slight ε p.B) (cD : IsConvex D) (cw : w ∈ 𝒞.degs)
    (cv : IsConvex D') (pos : 0 < κ) : HasNearExchanges C 𝒞 D (w + κ • X.first) (D' + κ • X.first) := fun ε z r r0 => by
  obtain ⟨p, b, fb, narrow, trades, slight⟩ := h _ (half_pos z)
  obtain ⟨A, sub, fA, h⟩ := exists_multiples (N := {1}) (D := D) (r := r) (free.finite cD) (by simpa)
  have this (s : A) : ∃ (n : ℕ) (g : Fin n → ↥(b ∪ p.B) × secs X w), ∑ j, (g j).1 * S.x (g j).2 = p.den * S.x s :=
    AddSubmonoid.closure_induction (forall_mem_image2.2 fun f m s k => ⟨1, fun _ => (⟨f, m⟩, ⟨s, k⟩), by simp⟩) ⟨0, nofun, rfl⟩
      (fun _ _ _ _ ⟨_, g, e⟩ ⟨_, k, f⟩ => ⟨_, Fin.append g k, by simp [Fin.sum_univ_add, e, f]⟩) (trades s (sub s.2))
  choose n g sum using this
  have := fA.fintype
  obtain ⟨E, cE, k⟩ := Θ.exists_spells 𝒞 p fb narrow cw cv (fA.union (finite_range fun j : Σ s, Fin (n s) => (g j.1 j.2).2.1))
    (union_subset (sub.trans (sections_mono₂ le_sup_left)) (range_subset_iff.2 fun j => sections_mono₂ le_sup_right (g _ j.2).2.2)) (Divisors.sup_mem cD (𝒞.convex cw)) pos
  refine ⟨_, Divisors.sup_mem cE (convex_first X pos.le), fun δ δ0 =>
    k (fun q => C.Slight ε q.B ∧ Nonempty (NearExchange q D (w + κ • X.first) (D' + κ • X.first) (E ⊔ κ • X.first) r δ)) fun t => ?_⟩
  let e (s : A) : I → S.E := (fun i => t.f i * S.x (t.α s i)) - ∑ j, fun i => t.F (g s j).1 i * S.x (t.α (g s j).2 i)
  have null (s) : lim₃ (e s) = 0 := by
    rw [map_sub, t.lim_f s (.inl s.2), ← sum, map_sum, map_sum, Finset.mul_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => (t.lim_F _ (g s j).1.2 _ (.inr ⟨⟨s, j⟩, rfl⟩)).symm
  obtain ⟨i, s, h, small⟩ := ((t.slight slight (half_lt_self z)).and ((t.spans cE pos cD subset_union_left fA h).and
    ((tendsto_finsetSum .univ fun s _ => UltraPower.tendsto_rank tripleUltrafilter (e s)).eventually_le_const (u := δ) (by simpa [null])))).exists
  obtain ⟨v, dvd, le⟩ := exists_dvd_all .univ (e · i)
  have eq : (t.F · i) '' b ∪ (t.q i).B = (t.F · i) '' (b ∪ p.B) := by rw [t.rel, image_union]
  refine ⟨i, s, t.σ i, t.f i, v, _, (t.F · i) '' b, ⟨fA.image (t.α · i), fb.image _⟩, t.den i,
    insert_subset (sections_mono₂ le_sup_right (t.unit i).2) (image_subset_iff.2 fun s m => sections_mono₂ le_sup_left (t.α_mem s (.inl m) i).1),
    (insert_subset (t.f_mem i) (eq.trans_le (image_subset_iff.2 fun g m => (t.F_mem g m i).1))).trans (Pairing.poly_mono le_sup_left le_sup_left),
    image_subset_iff.2 fun g m => (t.F_mem g (.inl m) i).2 m, le.trans small, (Rk.anti_right (Pairing.image_mono le_rfl seed_le)).trans h.le,
    forall_mem_image.2 fun s m => ⟨_, ?_, dvd ⟨s, m⟩ (Finset.mem_univ _)⟩⟩
  rw [Finset.sum_apply, eq]
  exact sum_mem fun j _ => AddSubmonoid.subset_closure ⟨_, ⟨_, (g _ j).1.2, rfl⟩, _, 𝒞.le _ ((t.α_mem _ (.inr ⟨⟨_, j⟩, rfl⟩) i).2 (g _ j).2.2), rfl⟩

end Thaws

end FormsAsCovers.Summit.Far
