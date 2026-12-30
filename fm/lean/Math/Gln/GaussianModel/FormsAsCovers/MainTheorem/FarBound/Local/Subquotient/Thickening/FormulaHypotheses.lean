import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.CornerModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Formula.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open FormsAsCovers.Summit.Far.Line (twists)
open scoped ENNReal NNReal

variable {P P₀ I J ι α K Ψ : Type} [Divisors P] [Divisors P₀] {d d₀ n N o : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {B : Diagonal.Base X}
  {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {H : P → ℝ} {l : Filter I} {t θ : ℝ}
  {𝓓 : Deep B H l} {H₀ : (Summit.convex P₀).Convex} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] {Λ : Degrees K Ψ}

theorem ScaledKernel.contracts (f : ScaledKernel κ t) (A : MatrixSequenceModule X) : Contracts (f.scene A) := fun π => ⟨AddMonoidHom.eval π, fun _ _ => rfl⟩

theorem ScaledKernel.isRows (f : ScaledKernel κ t) (pos : 0 < t) (cv : IsConvex H) (large : IsLarge H) {Z : ∀ i, (P → ℝ) → (𝓓.A i).Sub} {F}
    (keeps : ∀ i ⦃D D'⦄, ∀ s ∈ secs X (D' - D), Z i D ≤ (Z i D').comap ((𝓓.A i).y (Seeds.raise s)))
    (rows : ∀ τ, ∃ m ω, Tendsto ω (𝓝 0) (𝓝 0) ∧ 𝓓.Rows wide τ m ω (Subquotient₃.family 𝓓 Z F)) :
    IsRows (𝓢 := (f.scene <| 𝓓.A ·)) H l fun a i => Z i (F i + (a / t) • H) := by
  refine ⟨κ.free, cv, large, fun {a} a0 => ?_, fun {a e D} i _ _ le => f.times_le (A := 𝓓.A i) fun s m =>
    keeps i s (f.flows.secs.1 (sections_mono₂ (le.trans_eq (by match_scalars <;> field_simp <;> ring)) m))⟩
  obtain ⟨m, ω, lim, rows⟩ := rows (a / t + 1)
  simpa only [Subquotient₃.family, zero_smul, add_zero] using show Pairing.IsDeep (𝓢 := (f.scene <| 𝓓.A ·)) l fun i => Subquotient₃.family 𝓓 Z F (a / t, 0) i from
    (f.family cv rows).isDeep lim ⟨by positivity, by simp⟩ ⟨le_rfl, by positivity⟩

section
variable {S : Pairing X} {c : (P → ℝ) → ℝ → B.cone} {𝓢 : I → S.Scene c}

theorem isRows_prod [Fintype J] [Nonempty J] {Z : J → _} (h : ∀ j, IsRows (𝓢 := 𝓢) H l (Z j)) :
    IsRows (𝓢 := fun p : I × J => 𝓢 p.1) H (l ×ˢ ⊤) fun a p => Z p.2 a p.1 := by
  have all {p : I × J → Prop} (k : ∀ j, ∀ᶠ i in l, p (i, j)) : ∀ᶠ x in l ×ˢ ⊤, p x := ((eventually_all.2 k).prod_inl _).mono fun x k => k x.2
  obtain ⟨j⟩ := ‹Nonempty J›
  refine ⟨(h j).1, (h j).2, (h j).3, fun a0 => ⟨fun p => ((h p.2).deep a0).full p.1, ?_, fun E _ m => all fun j => ((h j).deep a0).base E m⟩, fun p => (h p.2).times p.1⟩
  choose m le using fun j => ((h j).deep a0).bounded
  exact ⟨Finset.univ.sup m, all fun j => (le j).mono fun _ k => k.trans (ENNReal.coe_le_coe.2 (Finset.le_sup (Finset.mem_univ j)))⟩

end

variable [Nonempty P₀] [Fintype ι] [DecidableEq ι] [NeZero d] [Fintype α] [DecidableEq α] {π : Lined ι X₀ X} {δ : π.link.Lowering κ.S Λ} {list : Option α → Terms X₀ X} {g : Deg H₀}
  (s : Script list δ n g H) {f : ScaledKernel κ t} {A : P₀ → ℝ}

def Block.level : Block α → ℕ | .rel _ => 1 | .top => 2 | _ => 0

def Block.isTop : Block α → Bool | .sub => false | _ => true

def Script.blocks {V : Type*} (t : ℝ) (Z : Bool → (P → ℝ) → V) (F : P → ℝ) (k : Block α) : V := Z k.isTop (F + (k.level * s.a / t) • H)

def Script.unlifted {c} (𝓢 : κ.S.Scene (B := B) c) (Y : Block α → Submodule 𝓢.R 𝓢.N) (Y' Z : Submodule 𝓢.R 𝓢.N) (r : Fin (4 * n + 1)) : ℝ≥0∞ :=
  letI W := word 𝓢.G (s.b.base 𝓢) s.b.frame.ring; letI den := s.b.poly 𝓢 (0, r) (2, r) (s.lists s.q.den)
  letI S := ⨆ a, (W (Y (.rel a))).map (s.b.poly 𝓢 (1, r) (2, r) (s.lists (s.rel (some a))))
  𝓢.G (W (Y .main) ⊓ (S ⊔ W Y').comap den) (S.comap den ⊔ W Z)

set_option maxHeartbeats 1600000 in
theorem Script.eventually_spelt (fits : s.Fits A) (contracts : ∀ i, Contracts (f.scene (𝓓.A i))) {Z : Bool → ∀ i, (P → ℝ) → (𝓓.A i).Sub} {c : I → P → ℝ}
    {Y' : ∀ i, Block α → (𝓓.A i).Sub} (x : J → Spot 𝓓 N o θ) {μ : X₀.self.Fn →+* X₀.self.Fn} (flow : ∀ s, π.link.fn (μ s) = f.zone.hom (π.link.fn s)) {ε : ℝ≥0} (pos : 0 < ε)
    (le : ∀ j, Z j ≤ Z true) :
    letI 𝓢 i := f.scene (𝓓.A i); letI F i := (o : ℝ) • (𝓓.E i).1 + c i; letI Y i := s.blocks t (Z · i) (F i); letI W i := word (𝓢 i).G (s.b.base (𝓢 i)) s.b.frame.ring
    (∀ j, IsRows (𝓢 := 𝓢) H l fun a i => Z j i (F i + (a / t) • H)) → (∀ r, Tendsto (fun i => s.unlifted (𝓢 i) (Y i) (Y' i .top) (Y i .sub) r) l (𝓝 0)) →
    (∀ᶠ i in l, ∀ k, (𝓢 i).G (W i (Y i k)) ⊥ ≠ ∞) → ∀ᶠ i in l, (∀ k, κ.S.IsFull (N := (𝓢 i).N) (Y i k) ∧ (𝓢 i).G (W i (Y i k)) ⊥ ≠ ∞) ∧ (∀ k ≠ .top, κ.S.times (N := (𝓢 i).N) (secs X (s.a • H)) (Y i k) ≤ Y i .top) ∧
      ∀ ⦃p M e⦄ ⦃e' : ℝ≥0⦄, p.RuleLiesOnSites (.range TestsBoundedBy.odd) → ContainsRowsAtPoints f p x i (Z · i) M e → s.Finds (𝓢 i) p (Y i .main) (Z true i (F i + (s.a / t) • H)) e' →
      ∀ (k : π.lines.Fits H₀ (𝓓.h i)) (u v), letI 𝓐 := entries s.q ∪ entries p
      ∃ (R : Sheet (𝓢 i).T.A X₀ H₀ (valuesOf (𝓢 i))) (τ : X₀.self.Cˣ), IsBlur π.link (𝓢 i) R μ s.b.J 𝓐 ∧ (∀ a ∈ 𝓐, SemiconjBy (cst κ.S π.link τ) (moveHom s.b.J a) a) ∧
        IsStable π.link (𝓢 i) 𝓐 (kernel (𝓢 i) p) ∧ (∀ ⦃x y⦄ (a : x ⟶ y), R.rank a = (M.onCorner k u v).rank a) ∧
        (∀ j a r, (k.up a + u + v).1 = (x j).s + (x j).c i → π.up (twists n s.D g (0, r) + 0) 1 ∈ (x j).degrees t →
          closedRow (𝓢 i) ((twists n s.D g (0, r) + 0) ∘ π.fst) (Z false i ((o : ℝ) • (𝓓.E i).1 + (x j).c i)) ≤ (R.row a).lo) ∧
        ∀ j a r, (x j).c = c → (k.up a + u + v).1 = (x j).s + c i → π.up (twists n s.D g (0, r) + 0) 1 ∈ (x j).degrees t →
          IsSpelt τ (Y i .main) (Y i .sub) s.b s.q (s.rel <| some ·) s.lists (W i <| Y i ·) (W i <| Y' i ·) (kernel (𝓢 i) p)
            ((s.b.n * ‖s.b.e‖).toNNReal * (e + e') + ε) r (R.row a) := fun rows lifts finite => by
  have a0 := fits.nonneg
  have deep (k : Block α) := (rows k.isTop).deep (a := k.level * s.a) (by positivity)
  have small (k : Block α) r := (ENNReal.Tendsto.const_mul (a := .ofReal (s.b.n * ‖s.b.e‖)) (tendsto_full π κ.free (deep k) (π.up_convex (s.convex (0, r)) zero_le_one) (fits.full _))
    (.inr ENNReal.ofReal_ne_top)).add (s.b.tendsto_corners κ.free contracts (deep k) fun v => π.up_zero ▸ fits.full v 0 le_rfl)
  simp only [mul_zero, add_zero (0 : ℝ≥0∞)] at small
  filter_upwards [finite, eventually_all.2 fun r => ((lifts r).eventually_le_const (ENNReal.coe_pos.2 pos)).and
    (((deep .main).finite κ.free (π.link.convex (s.convex (0, r)))).and (eventually_all.2 fun k => (small k r).eventually_le_const (ENNReal.coe_pos.2 pos)))] with i finite each
  refine ⟨fun k => ⟨(deep k).full i, finite k⟩, fun k ne => ?_, fun p M e e' on spots finds k u v => ?_⟩
  · have low : (k.level : ℝ) ≤ 1 := by cases k <;> simp_all [Block.level]
    exact (iSup₂_mono fun _ _ => Submodule.map_mono (le k.isTop i _)).trans ((rows true).times (a := k.level * s.a) (e := (2 : ℕ) * s.a) i (by positivity)
      (by push_cast; nlinarith) (smul_le_smul_of_nonneg_right (by push_cast; nlinarith) (rows true).large.nonneg))
  have count : (entries s.q ∪ entries p).Countable := ((s.q.finite.insert _).union (p.finite.insert _)).countable
  have poly (p : κ.S.Rule) : ∀ a ∈ entries p, ∃ D, a ∈ κ.S.poly D D := let ⟨D, _, x, y, z⟩ := p.deg
    Set.forall_mem_insert.2 ⟨⟨D, AddSubmonoid.subset_closure ⟨_, x, _, y, p.val_den.symm⟩⟩, fun _ m => ⟨D, z m⟩⟩
  replace poly a (m : a ∈ entries s.q ∪ entries p) := Or.elim m (poly s.q a) (poly p a)
  obtain ⟨R, -, blur, ranks, near⟩ := spots.exists_corner π on δ flow count poly Set.subset_union_right k u v
  obtain ⟨τ, undo⟩ := δ.toDescent.exists_undo s.b.J count poly
  refine ⟨R, τ, blur _, undo, isStable_kernel _ (.inr (.inl rfl)) fun _ m => .inr (.inr m), ranks,
    fun j a r eq mem => le_sup_right.trans (near j a eq _ mem _ (le_add_of_nonneg_right fun _ => by dsimp; positivity)).1.2, ?_⟩
  rintro j a r rfl eq mem
  have first (k : Block α) (z : k.level = 0) : Z k.isTop i ((o : ℝ) • (𝓓.E i).1 + (x j).c i) = s.blocks t (Z · i) ((o : ℝ) • (𝓓.E i).1 + (x j).c i) k := by simp [Script.blocks, z]
  replace near := near j a eq _ mem ((twists n s.D g (0, r) + 0) ∘ π.fst) (le_add_of_nonneg_right fun _ => by dsimp; positivity)
  dsimp only at near
  rw [show Z true i _ = _ from first .main rfl, show Z false i _ = _ from first .sub rfl] at near
  obtain ⟨⟨inside, hi, lo⟩, ⟨sound, whole⟩, lifted, fin, small⟩ := And.intro near (And.intro (finds r τ undo) (each r))
  have word k := s.b.word_le_iInf_comap_shut (f.scene (𝓓.A i)) ((deep k).full i) (finite k)
  have rel (a : α) := (word (.rel a)).trans (congrArg (s.b.rows (f.scene (𝓓.A i)))
    (show Z true i (_ + (((1 : ℕ) : ℝ) * s.a / t) • H) = Z true i ((o : ℝ) • (𝓓.E i).1 + (x j).c i + (s.a / t) • H) by rw [Nat.cast_one, one_mul])).le
  have sum {x y z : ℝ≥0∞} (l : x ≤ e + y) (k : .ofReal (s.b.n * ‖s.b.e‖) * y + z ≤ ε) : .ofReal (s.b.n * ‖s.b.e‖) * x + z ≤ ↑((s.b.n * ‖s.b.e‖).toNNReal * (e + e') + ε) := by
    grw [l, mul_add, add_assoc, k, ← le_self_add (a := e)]; rfl
  exact ⟨(Gauge.closure_left ..).trans_ne fin, inside, sum hi (small .main), sum ((Gauge.mono_left _ inf_le_right).trans lo) (small .sub),
    ⟨_, fun a => le_trans (by simp [Script.blocks, Block.level, Block.isTop]) le_word, whole.trans (ENNReal.coe_le_coe.2 (le_add_right (mul_le_mul' le_rfl le_add_self)))⟩,
    (Gauge.anti_right _ (sup_le_sup (sound.trans' (Submodule.comap_mono (iSup_le fun a => le_iSup₂_of_le _ (s.eq.2.ge ⟨a, rfl⟩) (Submodule.map_mono (rel a)))))
      (word .sub))).trans (lifted.trans (ENNReal.coe_le_coe.2 le_add_self))⟩

end FormsAsCovers.Summit.Far.Subquotient₃
