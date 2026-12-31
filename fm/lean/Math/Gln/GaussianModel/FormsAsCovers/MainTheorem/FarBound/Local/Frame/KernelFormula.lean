import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.DeepLatticeWords
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.ClearingPolynomials

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds Diagonal.Pairing
open Submodule (map_le_iff_le_comap mem_iSup_of_mem)
open scoped ENNReal

variable {P P₀ K Ψ V I ι : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} [OpField K] [OpField Ψ] [Consts K Ψ] [Fintype V] [Fintype ι]
  {S : Pairing X} {C : S.Contacts} {B : Degrees K Ψ} {E : Base X} {c : (P → ℝ) → ℝ → E.cone} {A D₀ : P₀ → ℝ} {H : P → ℝ} {q : S.Rule}

local notation "𝔽" => X.self.Fn
local notation "𝔽₀" => X₀.self.Fn

theorem gauge_images {R M N α : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (G : Gauge R) {s : Set α} (fin : s.Finite) (f : α → M →ₗ[R] N)
    (U W : Submodule R M) : G (⨆ a ∈ s, U.map (f a)) (⨆ a ∈ s, W.map (f a)) ≤ s.ncard * G U W := by
  induction s, fin using Finite.induction_on with
  | empty => simp
  | insert n fin ih => grw [iSup_insert, iSup_insert, G.sup_sup, ih, G.map_le, ncard_insert_of_notMem n fin, Nat.cast_succ, add_one_mul, add_comm]

abbrev entries (q : S.Rule) : Set S.E := insert q.den.1 q.B

theorem entries_poly {f} (m : f ∈ entries q) : ∃ D, f ∈ S.poly D D :=
  q.deg.imp fun _ ⟨_, s, t, l⟩ => insert_subset (AddSubmonoid.subset_closure (mem_image2_of_mem s t)) l m

theorem Descent.gauge_copy {ℓ : Link X₀ X} (δ : Descent (ℓ.under S) B) (𝓢 : S.Scene c) (γ : 𝔖) (p q : S.Rule) (D Y D' Y') :
    𝓢.G (𝓢.row D Y ⊓ kernel 𝓢 (p.copy γ)) ((plain 𝓢 (q.copy γ).B D' Y').comap (𝓢.T.act (q.copy γ).den)) ≤
      𝓢.G (𝓢.row D Y ⊓ kernel 𝓢 p) ((plain 𝓢 q.B D' Y').comap (𝓢.T.act q.den)) := by
  obtain ⟨θ, h⟩ := δ.exists_undo γ.toEmbedding (A := entries p ∪ entries q) ((p.finite.insert _).union (q.finite.insert _)).countable fun _ m => m.elim entries_poly entries_poly
  replace h {f} (m : f ∈ entries p ∪ entries q) : SemiconjBy (cst S ℓ θ) (γ • f) f := move_eq γ.toEmbedding (Nominal.lies f) (g := γ) (fun _ _ => rfl) ▸ h f m
  have back {f} (m) : cst S ℓ ↑θ⁻¹ * f = γ • f * cst S ℓ ↑θ⁻¹ := SemiconjBy.units_inv_symm_left (a := θ.map (cst S ℓ).toMonoidHom) (h m)
  refine (𝓢.G.comap_le (𝓢.T.act (cst S ℓ θ)) ..).trans' (𝓢.G.mono (fun x ⟨a, b⟩ => ⟨?_, ?_⟩) fun x m => ?_)
  · simpa only [zero_add] using! 𝓢.T.map_lat (D := 0) (ℓ.mem (emb_mem_sections_zero θ.1)) D Y ⟨x, a, rfl⟩
  · rw [kernel_eq] at b ⊢
    show p.den.1 • cst S ℓ θ • x ∈ 𝓢.G.closure _
    rw [smul_smul, ← (h (.inl (.inl rfl))).eq, mul_smul, ← p.den_copy]
    suffices le : (S.ideal (p.copy γ).B).map (S.act (cst S ℓ θ)) ≤ S.ideal p.B from
      closure_le_comap (Gauge.eq_zero _ ((𝓢.T.map_whole (cst S ℓ θ) _).trans_le (𝓢.T.prod_mono le le_rfl))) b
    refine map_le_iff_le_comap.2 (iSup₂_le ?_)
    rintro _ ⟨f, m, rfl⟩
    exact map_le_iff_le_comap.2 fun u k => le_image m ⟨_, x_ring convex_zero (ℓ.mem (emb_mem_sections_zero θ.1)) u k, by simpa only [mul_smul] using! congr($((h (.inl (.inr m))).eq.symm) • u)⟩
  have le : plain 𝓢 q.B D' Y' ≤ (plain 𝓢 (q.copy γ).B D' Y').comap (𝓢.T.act (cst S ℓ ↑θ⁻¹)) := iSup₂_le fun f m => map_le_iff_le_comap.2 fun v k =>
    mem_iSup_of_mem (γ • f) (mem_iSup_of_mem ⟨f, m, rfl⟩ ⟨_, shut_le_comap_act_cst (ℓ := ℓ) 𝓢 θ⁻¹.1 D' Y' k, by simpa only [mul_smul] using! congr($((back (.inr (.inr m))).symm) • v)⟩)
  replace m : cst S ℓ ↑θ⁻¹ • q.den.1 • cst S ℓ θ • x ∈ plain .. := le m
  rwa [smul_smul, back (.inr (.inl rfl)), smul_smul, mul_assoc, ← map_mul, θ.inv_mul, map_one, mul_one, ← q.den_copy] at m

namespace Lattices.Basis

variable {ℓ : Link X₀ X} {δ : ℓ.Lowering S B} {deg : V → P₀ → ℝ} {cv : ∀ v, IsConvex (deg v + D₀)} (b : (δ.lattices cv).Basis) (𝓢 : S.Scene c) {u v w : V}
  {L : S.E → List (X₀.self.Fn × X.self.Fn)} {θ : X₀.self.Cˣ}

def rows (Y : Submodule 𝓢.R 𝓢.N) : Submodule 𝓢.R 𝓢.N := ⨅ p, (closedRow 𝓢 ((deg p.1 + D₀) ∘ ℓ.fst) Y).comap (b.coord 𝓢 p)

def formula (q : S.Rule) (L : S.E → List (𝔽₀ × 𝔽)) (u v w : V) (Y : Submodule 𝓢.R 𝓢.N) : Submodule 𝓢.R 𝓢.N :=
  (⨆ f ∈ q.B, Y.map (b.poly 𝓢 u w (L f))).comap (b.poly 𝓢 v w (L q.den))

theorem wild_mem {D t} (m : t ∈ secs X D) {Y : Submodule 𝓢.R 𝓢.N} {ξ} (k : ξ ∈ Y) : b.wild 𝓢 t ξ ∈ S.times (secs X D) Y :=
  mem_iSup_of_mem _ (mem_iSup_of_mem (smul_mem_sections₃ b.g⁻¹ (smul_mem_sections₃ _ m)) ⟨ξ, k, rfl⟩)

theorem commute_cut (f : S.E) : Commute (cst S ℓ b.e) (moveHom b.J f) :=
  (commute_of_lies (lies_move b.J (Nominal.lies f)) ((S.x.comp ℓ.fn).lies_iff.2 (lies_emb (b.off.mono (by simp))))).symm

theorem sum_pos (b : (δ.lattices cv).Basis) : 0 < ∑ v, (δ.lattices cv).rank v := by
  obtain ⟨p, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (b.sum.trans_ne one_ne_zero)
  exact Finset.sum_pos' (fun _ _ => ENNReal.toReal_nonneg) ⟨p.1, Finset.mem_univ _, pos_of_mul_pos_left (ENNReal.ofReal_ne_zero_iff.1 (by rwa [Rk_row] at h)) (norm_nonneg b.e)⟩

theorem pull_mono : Monotone (b.pull 𝓢 θ v) := fun _ _ l => iInf_mono fun _ _ m => l m

theorem gauge_kernel {r : S.Rule} {D Y Y'} (undo : ∀ f ∈ entries q ∪ entries r, SemiconjBy (cst S ℓ θ) (moveHom b.J f) f) (fin : 𝓢.G (𝓢.row ((deg v + D₀) ∘ ℓ.fst) Y) ⊥ ≠ ∞) :
    𝓢.G (b.rows 𝓢 Y ⊓ b.pull 𝓢 θ v (kernel 𝓢 r)) (b.pull 𝓢 θ v ((plain 𝓢 q.B D Y').comap (𝓢.T.act q.den))) ≤
      .ofReal (∑ v, (δ.lattices cv).rank v)⁻¹ * 𝓢.G (closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y ⊓ kernel 𝓢 r) ((plain 𝓢 q.B D Y').comap (𝓢.T.act q.den)) := by
  have s : IsStable ℓ 𝓢 (entries q ∪ entries r) (closedRow 𝓢 ((deg v + D₀) ∘ ℓ.fst) Y ⊓ kernel 𝓢 r) := fun a h =>
    inf_le_inf (shut_le_comap_act_cst 𝓢 a _ Y) (isStable_kernel 𝓢 (.inr (.inl rfl)) (fun _ m => .inr (.inr m)) a h)
  rw [← 𝓢.G.self_inf (closedRow .. ⊓ _)]
  exact (b.gauge_pull_le 𝓢 ((q.finite.insert _).union (r.finite.insert _)).countable undo s
    (fun a h => inf_le_inf (s a h) (isStable_formula 𝓢 (.inl (.inl rfl)) (fun _ m => .inl (.inr m)) D Y' a h)) inf_le_left
    (ne_top_of_le_ne_top fin ((𝓢.G.mono_left inf_le_left).trans (Gauge.closure_left ..).le)) v).trans'
    (𝓢.G.mono (le_iInf fun i _ m => ⟨shut_le_comap_act_cst 𝓢 θ.1 _ Y ((Submodule.mem_iInf _).1 m.1 (v, i)), (Submodule.mem_iInf _).1 m.2 i⟩) (b.pull_mono 𝓢 inf_le_right))

variable (sum : ∀ f ∈ entries q, total S ((L f).map (Prod.map ℓ.fn id)) = f) (undo : ∀ f ∈ entries q, SemiconjBy (cst S ℓ θ) (moveHom b.J f) f)
  (den : ∀ p ∈ L q.den, p.1 ∈ secs X₀ (deg w - deg v)) (rel : ∀ f ∈ q.B, ∀ p ∈ L f, p.1 ∈ secs X₀ (deg w - deg u))
include sum undo den rel

theorem formula_le_pull (Y) : b.formula 𝓢 q L u v w (b.rows 𝓢 Y) ≤ b.pull 𝓢 θ v ((plain 𝓢 q.B ((deg u + D₀) ∘ ℓ.fst) Y).comap (𝓢.T.act q.den)) := le_iInf fun i ξ k => by
  classical
  have e {f v} (m : f ∈ entries q) (h : ∀ p ∈ L f, p.1 ∈ secs X₀ (deg w - deg v)) (ξ) :
      f • cst S ℓ θ • b.coord 𝓢 (v, i) ξ = cst S ℓ θ • b.coord 𝓢 (w, i) (b.poly 𝓢 v w (L f) ξ) := by
    simp only [b.coord_poly 𝓢 h, ite_true, sum f m, smul_smul, (undo f m).eq]
  show q.den.1 • cst S ℓ θ • b.coord 𝓢 (v, i) ξ ∈ plain ..
  rw [e (.inl rfl) den]
  refine (iSup₂_le fun f m => map_le_iff_le_comap.2 fun η h => ?_ : (⨆ f ∈ q.B, (b.rows 𝓢 Y).map (b.poly 𝓢 u w (L f))) ≤
    ((plain 𝓢 q.B ((deg u + D₀) ∘ ℓ.fst) Y).comap (𝓢.T.act (cst S ℓ θ))).comap (b.coord 𝓢 (w, i))) k
  exact mem_iSup_of_mem f (mem_iSup_of_mem m ⟨_, shut_le_comap_act_cst 𝓢 θ.1 _ Y ((Submodule.mem_iInf _).1 h (u, i)), e (.inr m) (rel f m) η⟩)

theorem gauge_formula (k : Contracts 𝓢) (Y) : 𝓢.G (b.pull 𝓢 θ v ((plain 𝓢 q.B ((deg u + D₀) ∘ ℓ.fst) Y).comap (𝓢.T.act q.den))) (b.formula 𝓢 q L u v w Y) ≤
    q.B.ncard * 𝓢.G (b.corners 𝓢 Y) (Y.map (.pi (b.coord 𝓢))) := by
  classical
  let F (f : S.E) : Module.End 𝓢.R (V × Fin b.n → 𝓢.T.A) := ∑ i, .single _ (fun _ => 𝓢.T.A) (w, i) ∘ₗ 𝓢.T.act (moveHom b.J f) ∘ₗ .proj (u, i)
  have e {f v} (m : f ∈ entries q) (h : ∀ p ∈ L f, p.1 ∈ secs X₀ (deg w - deg v)) (ξ) :
      LinearMap.pi (b.coord 𝓢) (b.poly 𝓢 v w (L f) ξ) = ∑ i, Pi.single (w, i) (moveHom b.J f • b.coord 𝓢 (v, i) ξ) := funext fun p => by
    by_cases e : p.1 = w <;> simp [b.coord_poly 𝓢 h, sum f m, Pi.single_apply, Prod.ext_iff, e]
  refine le_trans (Gauge.mono _ (fun ξ m => ?_) ?_) ((𝓢.G.comap_le (.pi (b.coord 𝓢) ∘ₗ b.poly 𝓢 v w (L q.den)) ..).trans (gauge_images _ q.finite F ..))
  · rw [Submodule.mem_comap, LinearMap.comp_apply, e (.inl rfl) den]
    refine sum_mem fun i _ => ?_
    have back {f} (m : f ∈ entries q) (x : 𝓢.T.A) : cst S ℓ b.e • cst S ℓ ↑θ⁻¹ • f • x = moveHom b.J f • cst S ℓ b.e • cst S ℓ ↑θ⁻¹ • x := by
      simpa only [mul_smul] using! congr($(((b.commute_cut f).semiconjBy.mul_left (SemiconjBy.units_inv_symm_left (a := θ.map (cst S ℓ).toMonoidHom) (undo f m))).eq) • x)
    have le : plain 𝓢 q.B ((deg u + D₀) ∘ ℓ.fst) Y ≤ (⨆ f ∈ q.B, (b.corners 𝓢 Y).map (F f)).comap
        (.single _ (fun _ => 𝓢.T.A) (w, i) ∘ₗ 𝓢.T.act (cst S ℓ b.e) ∘ₗ 𝓢.T.act (cst S ℓ ↑θ⁻¹)) := iSup₂_le fun f m => map_le_iff_le_comap.2 fun x h =>
      mem_iSup_of_mem f (mem_iSup_of_mem m ⟨_, Submodule.le_comap_single_pi _ (i := (u, i)) ⟨_, shut_le_comap_act_cst (ℓ := ℓ) 𝓢 θ⁻¹.1 _ Y h, rfl⟩, by
        simp only [F, LinearMap.sum_apply, LinearMap.comp_apply, DistribSMul.toLinearMap_apply, back (.inr m)]
        rw [Fintype.sum_eq_single i (by simp +contextual)]; simp⟩)
    have := le ((Submodule.mem_iInf _).1 m i)
    simp only [Submodule.mem_comap, LinearMap.comp_apply, DistribSMul.toLinearMap_apply, back (.inl rfl)] at this
    rwa [smul_smul (cst S ℓ ↑θ⁻¹), ← map_mul, θ.inv_mul, map_one, one_smul, b.cut_coord] at this
  rw [Submodule.comap_comp, formula]
  refine Submodule.comap_mono ((Submodule.comap_mono ?_).trans (Submodule.comap_map_eq_of_injective (b.coord_injective k) _).le)
  exact iSup₂_le fun f m => map_le_iff_le_comap.2 (map_le_iff_le_comap.2 fun ξ h =>
    ⟨_, mem_iSup_of_mem f (mem_iSup_of_mem m ⟨ξ, h, rfl⟩), (e (.inr m) (rel f m) ξ).trans (by simp only [F, LinearMap.sum_apply]; rfl)⟩)

end Lattices.Basis

namespace Lined

variable (f : Lined ι X₀ X)

variable (S) in
def IsFull (A : P₀ → ℝ) : Prop := ∀ t ≥ 0, Rk (S.gen (f.up A t)) ⊥ = Rk ((f.link.under S).gen A) ⊥

theorem up_zero : f.up A 0 = A ∘ f.fst := by simp [up]

variable (agree : ∀ w, S.x (X.self.embed (f.x w)) = S.y (X.self.embed (f.x w)))
include agree

theorem exists_spelling {Z q} (h : f.alphabet.Spells (S := S) Z q) : ∃ B : Set (ℕ × ℕ × ℕ → S.E), B.Finite ∧ (∀ j, (q j).B = (· j) '' B) ∧ insert (q · |>.den.1) B ⊆ f.sums S Z :=
  h.B.imp fun _ ⟨sub, fin, e⟩ => ⟨fin, e, insert_subset (f.polys_le agree Z (AddSubmonoid.subset_closure ⟨_, h.σ, _, h.τ, rfl⟩)) (sub.trans (f.polys_le agree Z))⟩

theorem exists_lists {Z q} (h : f.alphabet.Spells (S := S) Z q) (j) : ∃ L : S.E → List (𝔽₀ × 𝔽), (∀ g ∈ entries (q j), total S ((L g).map (Prod.map f.link.fn id)) = g) ∧
    ∀ g ∈ entries (q j), ∀ p ∈ L g, p.1 ∈ allDegreeSections X₀ ∧ p.2 ∈ allDegreeSections X := by
  obtain ⟨B, -, e, sub⟩ := f.exists_spelling agree h
  have : ∀ g ∈ entries (q j), ∃ L : List (𝔽₀ × 𝔽), total S (L.map (Prod.map f.link.fn id)) = g ∧ ∀ p ∈ L, p.1 ∈ allDegreeSections X₀ ∧ p.2 ∈ allDegreeSections X := by
    rw [entries, e, ← image_insert_eq (f := (· j)) (a := (q · |>.den.1))]
    exact forall_mem_image.2 fun g m => let ⟨L, h, e⟩ := sub m
      ⟨_, e j, List.forall_mem_map.2 fun p m => ⟨(h p m).1.1.imp fun _ => .imp_right (· j), (h p m).2.1.imp fun _ => .imp_right (· j)⟩⟩
  choose! L e m using this
  exact ⟨L, e, m⟩

variable (δ : f.link.Lowering S B) (Θ : Thaws C) (free : S.IsFree)
include δ Θ free

theorem countable_not_full {M : P₀ → ℝ} (large : IsLarge M) (A : P₀ → ℝ) : {t : ℝ | IsConvex (A + t • M) ∧ ¬f.IsFull S (A + t • M)}.Countable := by
  have mono : Monotone fun t : ℝ => Rk ((f.link.under S).gen (A + t • M)) ⊥ := fun _ _ l =>
    Rk.mono_left (gen_mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right l large.nonneg)))
  obtain ⟨κ, pos, le⟩ := ((eventually_gt_atTop 0).and (large.eventually_le X₀.isConvex_first)).exists
  refine Countable.mono ?_ mono.countable_not_continuousAt
  refine fun t ⟨cv, no⟩ k => no fun r z => le_antisymm ?_
    (Rk.mono_left ((f.link.gen_le S _).trans (gen_mono (f.up_zero.ge.trans (f.up_mono le_rfl z)))))
  refine ge_of_tendsto (x := 𝓝[>] t) (tendsto_nhdsWithin_of_tendsto_nhds k) (eventually_nhdsWithin_of_forall fun s l => ?_)
  have p := div_pos (sub_pos.2 l.out) pos
  refine (f.Rk_gen_le agree δ Θ free cv z p).trans (Rk.mono_left (gen_mono ?_))
  grw [le, smul_smul, div_mul_cancel₀ _ pos.ne']; exact le_of_eq (by module)

theorem exists_words_seq (cH : IsConvex H) (large : IsLarge H) (halves : C.EventuallyExchanges X.first 4⁻¹) (far : C.EventuallyExchanges majorant 1) :
    ∃ κ > (0 : ℝ), ∀ θ > 0, ∃ ζ > 0, ∀ η > 0, ∃ e > (0 : ℝ), ∃ M ≠ ∞, ∀ᶠ t : ℝ in atTop, ∀ ⦃c⦄ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene (B := E) c⦄ ⦃Z⦄,
      IsRows (𝓢 := 𝓢) H l Z → (∀ i, Contracts (𝓢 i)) → ∀ ε > 0, ∀ ⦃T₀ : Set Site⦄, T₀.Countable →
      ∃ T q, f.alphabet.Shaped (S := S) T q ∧ T ⊆ range TestsBoundedBy.odd \ T₀ ∧ ∃ a₀ : ℝ, ∀ᶠ j in tripleUltrafilter, letI q := q j
        C.Slight η q.B ∧ ∀ a ≥ a₀, ∀ L : S.E → List (𝔽₀ × 𝔽), (∀ g ∈ entries q, total S ((L g).map (Prod.map f.link.fn id)) = g) →
          (∀ g ∈ entries q, ∀ p ∈ L g, p.1 ∈ secs X₀ (a • majorant)) →
          ∀ ⦃V : Type⦄ [Fintype V] ⦃deg : V → P₀ → ℝ⦄ ⦃D₀⦄ ⦃cv : ∀ v, IsConvex (deg v + D₀)⦄ (b : (δ.lattices cv).Basis) (u v w : V), (∀ v, f.IsFull S (deg v + D₀)) →
            (∃ s ≥ 0, a • H ≤ f.up (deg u + D₀) s) → a • majorant ≤ (deg w - deg u) ⊓ (deg w - deg v) → deg v + D₀ ≤ t • majorant →
              ∀ᶠ i in l, ∀ r : S.Rule, r.RuleLiesOnSites Tᶜ → C.Slight ζ r.B → ∀ τ : X₀.self.Cˣ, (∀ g ∈ entries q ∪ entries (r * q), SemiconjBy (cst S f.link τ) (moveHom b.J g) g) →
                b.formula (𝓢 i) q L u v w (b.rows (𝓢 i) (Z a i)) ≤ b.pull (𝓢 i) τ v (kernel (𝓢 i) (r * q)) ∧
                (𝓢 i).G (b.rows (𝓢 i) (Z 0 i) ⊓ b.pull (𝓢 i) τ v (kernel (𝓢 i) (r * q))) (b.formula (𝓢 i) q L u v w (Z a i)) ≤
                  .ofReal (∑ v, (δ.lattices cv).rank v)⁻¹ * (θ * (𝓢 i).G (Z (κ * t) i) ⊥ + M * (𝓢 i).G (Z (κ * t + e) i) (Z (κ * t) i) + ε) := by
  refine (exists_formula (B := E) f.alphabet Θ free cH large (halves.mono fun _ => .of) (far.mono fun t h => by simpa using HasSectionExchange.of h)).imp fun κ =>
    .imp_right fun h θ z => (h θ z).imp fun ζ => .imp_right fun h η z => (h η z).imp fun e => .imp_right <| .imp fun M => .imp_right fun h => ?_
  filter_upwards [h, eventually_ge_atTop 0] with t k t0 c I l 𝓢 Z h contracts ε pos T₀ c₀
  have half := ENNReal.half_pos pos.ne'
  have quarter := ENNReal.half_pos half.ne'
  obtain ⟨T, p, shaped, k⟩ := k h _ half
  obtain ⟨⟨γ, sub⟩, a₀, z, k⟩ := And.intro (shaped.exists_odd c₀) ((eventually_ge_atTop 0).and k).exists
  refine ⟨_, _, shaped.copy γ, sub, a₀, k.mono fun j ⟨slight, k⟩ => ⟨C.copy γ slight, ?_⟩⟩
  have on := (shaped.2.1 j).copy γ
  generalize p j = p at k on ⊢
  let q := p.copy γ
  intro a above L sum mem V _ deg D₀ cv b u v w full ⟨s, s0, top⟩ room low
  have a0 := z.trans above
  have den (p m) := sections_mono₂ (room.trans inf_le_right) (mem _ (.inl rfl) p m)
  have rel (g k p m) := sections_mono₂ (room.trans inf_le_left) (mem g (.inr k) p m)
  have scale : ENNReal.ofReal (∑ v, (δ.lattices cv).rank v)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 b.sum_pos)).ne'
  obtain ⟨m, bound⟩ := (h.deep a0).bounded
  filter_upwards [k, bound, (h.deep le_rfl).finite free (f.link.convex (cv v)),
    Below.iff.1 ((h.deep a0).below free (f.up_convex (cv u) s0)) (ε / 2 / 2 / q.B.ncard) (by simpa using pos.ne'),
    (ENNReal.Tendsto.const_mul (b.tendsto_corners free contracts (h.deep a0) fun v => f.up_zero ▸ full v 0 le_rfl) (.inr (ENNReal.natCast_ne_top q.B.ncard))).eventually_le_const
      ((mul_zero _).trans_lt (ENNReal.mul_pos scale quarter.ne'))] with i k bound fin len small r off thin τ undo
  replace k := (δ.gauge_copy (𝓢 i) γ ..).trans (k (r.copy γ⁻¹) ((off.copy γ⁻¹).mono (image_subset_iff.2 fun x n m => n ⟨_, m, by simp⟩)) (C.copy γ⁻¹ thin))
  rw [show (r.copy γ⁻¹ * p).copy γ = r * q from Rule.ext (Units.ext ((smul_mul' ..).trans (congrArg (· * _) (smul_inv_smul ..))))
    (Units.ext ((smul_mul' ..).trans (congrArg (· * _) (smul_inv_smul ..)))) ((image_union ..).trans (congrArg (· ∪ _) (Function.LeftInverse.image_image (smul_inv_smul γ) _)))] at k
  replace k := (Gauge.anti_right _ (Submodule.comap_mono (plain_mono _ le_rfl (Gauge.closure_mono _
    ((𝓢 i).T.prod_mono (lat_mono (smul_le_smul_of_nonneg_right above large.nonneg)) (h.mono z above i)))))).trans k
  refine ⟨(b.formula_le_pull _ sum (undo · <| .inl ·) den rel _).trans (b.pull_mono _ (formula_le _ (f.link.convex (cv u)) (Rule.le_ker_mul free off (by simpa)) _)), ?_⟩
  rw [← ε.add_halves, ← add_assoc]; nth_rw 2 [← (ε / 2).add_halves]; rw [← add_assoc, mul_add]
  refine (Gauge.triangle ..).trans (add_le_add ((b.gauge_kernel _ undo fin).trans (mul_le_mul' le_rfl ?_)) ((b.gauge_formula _ sum (undo · <| .inl ·) den rel (contracts i) _).trans small))
  refine (Gauge.triangle _ _ ((plain (𝓢 i) q.B (a • H) (Z a i)).comap ((𝓢 i).T.act q.den)) _).trans
    (add_le_add (le_trans ?_ k) ((Gauge.comap_le ..).trans ((gauge_images _ q.finite ..).trans (ENNReal.mul_le_of_le_div' ?_))))
  · refine (Gauge.triangle ..).trans (add_le_of_nonpos_left ?_)
    grw [Gauge.inf_inf, Gauge.self, add_zero, Gauge.closure_left]
    exact (Gauge.eq_zero _ ((𝓢 i).T.prod_mono (lat_mono fun p => (low _).trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (f.major p).ge) t0)) le_rfl)).le
  rw [Gauge.closure_left, Gauge.closure_right]
  refine (Gauge.mono_left _ ((𝓢 i).T.prod_mono (lat_mono top) le_rfl)).trans (ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (free.finite (f.up_convex (cv u) s0))
    (ne_top_of_le_ne_top ENNReal.coe_ne_top bound)) (le_trans ?_ len))
  grw [full u s s0, ← full u 0 le_rfl, f.up_zero, Rk_gen, (𝓢 i).le_row _ ((h.deep a0).full i), add_comm]
  exact (Gauge.add_of_le _ ((𝓢 i).T.prod_mono (lat_mono (f.up_zero.ge.trans (f.up_mono le_rfl s0))) le_rfl) bot_le).le

theorem exists_words (cH : IsConvex H) (large : IsLarge H) (halves : C.EventuallyExchanges X.first 4⁻¹) (far : C.EventuallyExchanges majorant 1) :
    ∃ κ > (0 : ℝ), ∀ θ > 0, ∃ ζ > 0, ∀ η > 0, ∃ e > (0 : ℝ), ∃ M ≠ ∞, ∀ᶠ t : ℝ in atTop, ∀ ⦃c⦄ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃𝓢 : I → S.Scene (B := E) c⦄ ⦃Z⦄,
      IsRows (𝓢 := 𝓢) H l Z → (∀ i, Contracts (𝓢 i)) → ∀ ε > 0, ∀ ⦃T₀ : Set Site⦄, T₀.Countable →
      ∃ (T : Set Site) (q : S.Rule) (L : S.E → List (𝔽₀ × 𝔽)), T.Countable ∧ T ⊆ range TestsBoundedBy.odd \ T₀ ∧ q.RuleLiesOnSites T ∧ C.Slight η q.B ∧
        (∀ g ∈ entries q, total S ((L g).map (Prod.map f.link.fn id)) = g) ∧ ∀ᶠ a : ℝ in atTop,
          (∀ g ∈ entries q, ∀ p ∈ L g, p.1 ∈ secs X₀ (a • majorant) ∧ p.2 ∈ secs X (a • H)) ∧
          ∀ ⦃V : Type⦄ [Fintype V] ⦃deg : V → P₀ → ℝ⦄ ⦃D₀⦄ ⦃cv : ∀ v, IsConvex (deg v + D₀)⦄ (b : (δ.lattices cv).Basis) (u v w : V), (∀ v, f.IsFull S (deg v + D₀)) →
            (∃ s ≥ 0, a • H ≤ f.up (deg u + D₀) s) → a • majorant ≤ (deg w - deg u) ⊓ (deg w - deg v) → deg v + D₀ ≤ t • majorant →
              ∀ᶠ i in l, ∀ r : S.Rule, r.RuleLiesOnSites Tᶜ → C.Slight ζ r.B → ∀ τ : X₀.self.Cˣ, (∀ g ∈ entries q ∪ entries (r * q), SemiconjBy (cst S f.link τ) (moveHom b.J g) g) →
                b.formula (𝓢 i) q L u v w (b.rows (𝓢 i) (Z a i)) ≤ b.pull (𝓢 i) τ v (kernel (𝓢 i) (r * q)) ∧
                (𝓢 i).G (b.rows (𝓢 i) (Z 0 i) ⊓ b.pull (𝓢 i) τ v (kernel (𝓢 i) (r * q))) (b.formula (𝓢 i) q L u v w (Z a i)) ≤
                  .ofReal (∑ v, (δ.lattices cv).rank v)⁻¹ * (θ * (𝓢 i).G (Z (κ * t) i) ⊥ + M * (𝓢 i).G (Z (κ * t + e) i) (Z (κ * t) i) + ε) := by
  refine (f.exists_words_seq (E := E) agree δ Θ free cH large halves far).imp fun κ =>
    .imp_right fun h θ z => (h θ z).imp fun ζ => .imp_right fun h η z => (h η z).imp fun e => .imp_right <| .imp fun M => .imp_right fun h => ?_
  filter_upwards [h] with t k c I l 𝓢 Z h contracts ε pos T₀ c₀
  obtain ⟨T, q, shaped, sub, a₀, k⟩ := k h contracts ε pos c₀
  obtain ⟨j, slight, k⟩ := k.exists
  obtain ⟨L, sum, mem⟩ := f.exists_lists agree shaped.spells.choose_spec j
  refine ⟨T, q j, L, shaped.1, sub, shaped.2.1 j, slight, sum, ?_⟩
  filter_upwards [eventually_ge_atTop a₀, ((q j).finite.insert _).eventually_all.2 fun g m => (L g).finite_toSet.eventually_all.2 fun p k =>
    show ∀ᶠ a : ℝ in atTop, p.1 ∈ secs X₀ (a • majorant) ∧ p.2 ∈ secs X (a • H) from let ⟨⟨_, c, x⟩, _, e, y⟩ := mem g m p k
      ((IsLarge.eventually_le ⟨1, one_pos, (one_smul ..).ge⟩ c).and (large.eventually_le e)).mono fun _ => .imp (sections_mono₂ · x) (sections_mono₂ · y)] with a le mem
  exact ⟨mem, k a le L sum fun g m p k => (mem g m p k).1⟩

end Lined

end FormsAsCovers.Summit.Far
