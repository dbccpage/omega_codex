import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatelyExactProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open QuaternionForms Submodule Diagonal Diagonal.Pairing
open Grand.Limit (Divisors)
open scoped ENNReal Pointwise

section
variable {R M B : Type} [Ring R] [AddCommGroup M] [Module R M] [Ring B] (G : Gauge R) {y : B →+* Module.End R M} {S : Set B} {n : ℕ} {ε : ℝ≥0∞} {Γ Γ' K W W' V : Submodule R M}
  {c π τ f : Module.End R M} {Y N : ℕ → Submodule R M}

variable (Γ K W c) in
def envelope : Submodule R M := Γ ⊓ ((Γ ⊓ K).map c ⊔ (Γ ⊓ K ⊔ W))

theorem sup_comap (a : Γ ≤ Γ'.comap f) (b : W ≤ W'.comap f) : Γ ⊔ W ≤ (Γ' ⊔ W').comap f := sup_le (a.trans (comap_mono le_sup_left)) (b.trans (comap_mono le_sup_right))

theorem envelope_keeps (comm : Commute c f) (a : Γ ≤ Γ'.comap f) (b : K ≤ K.comap f) (w : W ≤ W'.comap f) : envelope Γ K W c ≤ (envelope Γ' K W' c).comap f :=
  have meet : Γ ⊓ K ≤ (Γ' ⊓ K).comap f := inf_le_inf a b
  have image : (Γ ⊓ K).map c ≤ ((Γ' ⊓ K).map c).comap f := fun _ ⟨v, m, e⟩ => ⟨f v, meet m, e ▸ LinearMap.congr_fun comm.eq v⟩
  inf_le_inf a (sup_comap image (sup_comap meet w))

theorem envelope_mono (a : Γ ≤ Γ') (w : W ≤ W') : envelope Γ K W c ≤ envelope Γ' K W' c := envelope_keeps (f := 1) (.one_right _) a le_rfl w

theorem le_envelope (le : V ≤ Γ ⊓ W) : Γ ⊓ (K ⊔ V) ≤ envelope Γ K W c :=
  le_inf inf_le_left ((inf_sup_assoc_of_le _ (le.trans inf_le_left)).ge.trans (le_sup_of_le_right (sup_le_sup_left (le.trans inf_le_right) _)))

theorem envelope_le (left : ∀ v ∈ Γ, v ∈ Γ' ∧ τ v = v) (right : ∀ v ∈ Γ, π v ∈ Γ' ∧ τ (π v) = c v) (keeps : K ≤ K.comap π) : envelope Γ K W c ≤ K ⊔ Γ' ⊓ W.comap τ := by
  rintro _ ⟨top, m⟩
  obtain ⟨_, ⟨u, a, rfl⟩, _, rest, rfl⟩ := mem_sup.1 m
  obtain ⟨v, b, w, null, rfl⟩ := mem_sup.1 rest
  refine mem_sup.2 ⟨π u + v, K.add_mem (keeps a.2) b.2, _, ⟨Γ'.sub_mem (left _ top).1 (add_mem (right u a.1).1 (left v b.1).1), mem_comap.2 ?_⟩, add_sub_cancel ..⟩
  rwa [map_sub, (left _ top).2, map_add, (right u a.1).2, (left v b.1).2, ← add_assoc, add_sub_cancel_left]

theorem exists_second [Algebra ℚ R] (few : S.Finite) (one : 1 ∈ S) (ladder : IsLadder y S n Y N) (up : Raises y S N) (top : Y n ≤ Γ) (low : V ≤ Y 0 ⊓ N 0) (fin : G (Y 0) ⊥ ≠ ∞) (pos : ε ≠ 0) :
    ∃ c ∈ AddSubmonoid.closure (S ^ n), ∃ X ≤ Y, IsLadder y S n X N ∧ X n ≤ envelope Γ K (N n) (y c) ∧
      G (Y 0 ⊓ (K ⊔ V)) (X 0) ≤ G (Y n) (Y 0) + G (Y 0 ⊓ envelope Γ K (N n) (y c)) (K ⊔ V) + ε ∧
      ∀ f, (∀ s ∈ S, Commute (y s) f) → K ≤ K.comap f → (∀ k, Y k ≤ (Y k).comap f ∧ N k ≤ (N k).comap f) → ∀ k, X k ≤ (X k).comap f := by
  obtain ⟨c, m, core⟩ := exists_core G y (ι := Unit) (X := fun _ => Y 0 ⊓ K) (S := S ^ n) (by clear * - few; induction n; exacts [by simp, pow_succ S _ ▸ .mul ‹_› few])
    (fun _ => Y 0 ⊓ K ⊔ N n) (fun _ => ne_top_of_le_ne_top fin (G.mono_left inf_le_left)) pos
  have sub : Y 0 ⊓ K ≤ Γ ⊓ K := inf_le_inf_right _ ((ladder.mono n.zero_le).trans top)
  have rungs k (l : k ≤ n) s (i : s ∈ S ^ k) := (map_mono (f := y s) (inf_le_left : Y 0 ⊓ K ≤ _)).trans (ladder.power up l s i)
  let U := Y 0 ⊓ K ⊓ ⨅ s ∈ S ^ n, ((Y 0 ⊓ K).map (y c) ⊔ (Y 0 ⊓ K ⊔ N n)).comap (y s)
  refine ⟨c, m, _, fun _ => inf_le_left, exists_ladder (V := U) one up ladder.mono fun k l s i => (map_mono inf_le_left).trans (rungs k l s i),
    inf_le_inf top (le_trans (sup_le (iSup₂_le fun s i => map_le_iff_le_comap.2 (inf_le_right.trans (iInf₂_le s i))) (le_sup_of_le_right le_sup_right))
      (sup_le_sup (map_mono sub) (sup_le_sup_right sub _))), ?_, fun f comm keeps each k => ?_⟩
  · have first : U ⊔ V ≤ Y 0 ⊓ ((⨆ s ∈ S ^ 0, U.map (y s)) ⊔ N 0) :=
      le_inf (sup_le (inf_le_left.trans inf_le_left) (low.trans inf_le_left)) (sup_le_sup (by simp [Module.End.one_eq_id]) (low.trans inf_le_right))
    rw [← inf_sup_assoc_of_le _ (low.trans inf_le_left)]
    refine (G.anti_right first).trans ((G.sup_sup ..).trans (add_le_of_le_of_nonpos ((G.self_inf ..).trans_le ((core ()).trans (add_le_add_left ?_ _))) (G.self _).le))
    refine (G.triangle _ ((Y 0 ⊓ K).map (y c) ⊓ (Y 0 ⊔ N n)) _).trans (add_le_add ((G.self_inf ..).trans_le ((G.mono_left (map_closure (rungs n le_rfl) m)).trans
      ((G.sup_sup ..).trans (by simp)))) (le_trans (G.mono (X' := Y 0 ⊓ envelope Γ K (N n) (y c) ⊔ N n) (Y' := Y 0 ⊓ envelope Γ K (N n) (y c) ⊓ (K ⊔ V) ⊔ N n) ?_ ?_) ((G.sup_sup ..).trans (by simp))))
    · rintro x ⟨a, b⟩
      obtain ⟨u, p, w, q, e⟩ := mem_sup.1 b
      exact mem_sup.2 ⟨u, ⟨p, top (ladder.mono n.zero_le p), eq_sub_of_add_eq e ▸ sub_mem_sup (map_mono sub a) (mem_sup_right q)⟩, w, q, e⟩
    exact sup_le ((inf_le_inf_right _ inf_le_left).trans ((inf_sup_assoc_of_le _ (low.trans inf_le_left)).ge.trans
      (sup_le_sup_left ((low.trans inf_le_right).trans (up.mono one n.zero_le)) _))) le_sup_right
  have all j : S ^ j ⊆ (Subring.centralizer {f}).comap y := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; exact Set.mul_subset_iff.2 fun _ a s b => Subring.mul_mem _ (ih a) (by rintro _ rfl; exact (comm s b).symm)
  have map {s} (i : s ∈ (Subring.centralizer {f}).comap y) {A : Submodule R M} (a : A ≤ A.comap f) : A.map (y s) ≤ (A.map (y s)).comap f :=
    fun _ ⟨v, p, e⟩ => ⟨_, a p, e ▸ LinearMap.congr_fun (i f rfl).symm v⟩
  have base : Y 0 ⊓ K ≤ (Y 0 ⊓ K).comap f := inf_le_inf (each 0).1 keeps
  have inner : U ≤ U.comap f := fun v p => ⟨base p.1, (mem_iInf _).2 fun s => (mem_iInf _).2 fun i => mem_comap.2 <| by
    rw [← show f (y s v) = y s (f v) from LinearMap.congr_fun (all n i f rfl) v]
    exact sup_comap (map (AddSubmonoid.closure_le (S := ((Subring.centralizer {f}).comap y).toAddSubmonoid) |>.2 (all n) m) base) (sup_comap base (each n).2) ((mem_iInf _).1 ((mem_iInf _).1 p.2 s) i)⟩
  exact inf_le_inf (each k).1 (sup_comap (iSup₂_le fun s i => (map (all k i) inner).trans (comap_mono (le_iSup₂_of_le s i le_rfl))) (each k).2)

end

variable {P B₀ : Type} [Divisors P] [Ring B₀] {d n : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {b : (P → ℝ) → ℝ → B.cone} {S : Pairing X} {D : P → ℝ} {ε δ : ℝ≥0∞} {𝓢 : S.Scene b}
  {c π τ : Module.End 𝓢.R 𝓢.N} {c' π' τ' : Module.End 𝓢.R 𝓢.T.A} {Γ Γ' W : Submodule 𝓢.R 𝓢.N} {w : B₀ →+* Module.End 𝓢.R 𝓢.N} {x : B₀ →+* Module.End 𝓢.R 𝓢.T.A} {T : Set B₀}
  {F N : ℕ → Submodule 𝓢.R 𝓢.N}

theorem IsLadder.row (h : IsLadder w T n F N) (lies : ∀ s ∈ T, Over 𝓢 (w s) (x s)) : IsLadder x T n (𝓢.row D <| F ·) (𝓢.row D <| N ·) :=
  ⟨fun _ _ l => 𝓢.T.prod_mono le_rfl (h.mono l), fun _ s l m => ((lies s m).map ..).trans_le ((𝓢.T.prod_mono le_rfl (h.step l m)).trans_eq (prod_sup ..))⟩

theorem Raises.row (h : Raises w T N) (lies : ∀ s ∈ T, Over 𝓢 (w s) (x s)) : Raises x T (𝓢.row D <| N ·) := fun k s m => ((lies s m).map ..).trans_le (𝓢.T.prod_mono le_rfl (h k s m))

theorem Over.keeps (h : Over 𝓢 π π') (U) : 𝓢.G.closure (𝓢.T.whole U) ≤ (𝓢.G.closure (𝓢.T.whole U)).comap π' := by
  rw [← Gauge.closure_comap]; exact Gauge.closure_mono _ (map_le_iff_le_comap.1 ((h.map ..).trans_le (𝓢.T.prod_mono le_rfl le_top)))

theorem envelope_near (first : Over 𝓢 c c') (second : Over 𝓢 π π') (third : Over 𝓢 τ τ') (left : ∀ v ∈ Γ, v ∈ Γ' ∧ τ v = v) (right : ∀ v ∈ Γ, π v ∈ Γ' ∧ τ (π v) = c v)
    (a : IsNearlyExactOn D ε 𝓢 Γ') (b : IsNearlyExactOn D δ 𝓢 W) (U) : letI K := 𝓢.G.closure (𝓢.T.whole U)
    𝓢.G (envelope (𝓢.row D Γ) K (𝓢.row D W) c') (K ⊔ 𝓢.row D (Γ' ⊓ W.comap τ)) ≤ ε + δ := by
  have x : 𝓢.row D Γ ≤ 𝓢.row D Γ' ⊓ LinearMap.eqLocus τ' .id := 𝓢.T.prod_le.2 fun u m v i => ⟨𝓢.T.mul_mem m (left v i).1, (third.mul ..).trans (congrArg _ (left v i).2)⟩
  have y : 𝓢.row D Γ ≤ (𝓢.row D Γ').comap π' ⊓ LinearMap.eqLocus (τ' ∘ₗ π') c' := 𝓢.T.prod_le.2 fun u m v i =>
    ⟨mem_comap.2 (second.mul u v ▸ 𝓢.T.mul_mem m (right v i).1), show τ' (π' _) = _ by rw [second.mul, third.mul, first.mul, (right v i).2]⟩
  exact (𝓢.G.mono_left (envelope_le (fun _ m => x m) (fun _ m => y m) (second.keeps U))).trans ((𝓢.G.sup_sup ..).trans (add_le_of_nonpos_of_le (𝓢.G.self _).le (a.square b third).2.2))

end FormsAsCovers.Summit.Far.Wide
