import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.SmallHeightSpan

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Values Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass)

variable {L : Lin} [World L] {Z : Flow} {w : ℕ} {τ η : ℝ} {φ : Z → ℝ} {X X₁ Y Y₁ N : L.Sub Unit} {B : Board L Z}

theorem Board.Span.mem {K P} (s : B.Span K w τ X) (l : IsLat P) (m : ∀ i, (B.mark i).In P) (k : ∀ ψ, P (K ψ)) : P X := by
  induction s with
  | bot => exact l.bot
  | piece => exact l.inf (Finset.inf_induction l.top (fun _ a _ => l.inf a) fun i _ =>
      Finset.inf_induction l.top (fun _ a _ => l.inf a) fun _ _ => l.sup (m i _) (k _)) (k _)
  | sup _ _ a b => exact l.sup a b

variable (L w) in
structure Widening where
  pos : 0 < w
  (W S : Set Site)
  disjoint : Disjoint W S
  Dom : L.Sub Unit → Prop
  lat : IsLat Dom
  e : L.Sub Unit → L.Sub Unit
  map_inf {X Y : L.Sub Unit} : Dom X → Dom Y → e (X ⊓ Y) = e X ⊓ e Y
  map_sup {X Y : L.Sub Unit} : Dom X → Dom Y → e (X ⊔ Y) = e X ⊔ e Y
  rk_eq {X : L.Sub Unit} : Dom X → w * rk (e X) = rk X
  isBundleMapAndHeightLe {X : L.Sub Unit} : Dom X → Bdl X → Bdl (e X) ∧ ht (e X) ≤ ht X
  on_top : On S (e ⊤)
  map_W {N : L.Sub Unit} : On W N → Dom N ∧ e N = N ⊓ e ⊤

namespace Widening
variable (E : Widening L w)

def Rel (X₁ X : L.Sub Unit) : Prop := E.Dom X₁ ∧ E.e X₁ = X ⊓ E.e ⊤

theorem le_top (d : E.Dom X) : E.e X ≤ E.e ⊤ := inf_eq_left.1 (by simpa using (E.map_inf d E.lat.top).symm)

@[simp] theorem map_bot : E.e ⊥ = ⊥ := by simpa using (E.map_W (Class.bot _)).2

variable {E}

theorem Rel.inf (h : E.Rel X₁ X) (k : E.Rel Y₁ Y) : E.Rel (X₁ ⊓ Y₁) (X ⊓ Y) :=
  ⟨E.lat.inf h.1 k.1, by rw [E.map_inf h.1 k.1, h.2, k.2, ← inf_inf_distrib_right]⟩

theorem Rel.mul_excess_eq_of_rel (h : E.Rel Y₁ Y) (d : E.Dom X) : w * exc (E.e X) Y = exc X Y₁ := by
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← E.rk_eq d, ← E.rk_eq (E.lat.inf d h.1), E.map_inf d h.1, h.2, ← inf_assoc,
    inf_eq_left.2 (inf_le_of_left_le (E.le_top d)), mul_sub]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : Motives.Curve D Z}

structure Suits (E : Widening L w) (C : Motives.Curve D Z) : Prop where
  sites : C.sites = E.S
  rel (ψ) : E.Rel (C.K 1 ψ) (C.K w ψ)
  isPart (p U) : MeasurableSet U → IsPart D p {v | C.frob (p, v) ∈ U}

def IsThinOnCovers (E : Widening L w) (C : Motives.Curve D Z) (n : ℕ) (ρ : ℝ) (X : L.Sub Unit) : Prop :=
  ∀ (Z' : Flow) (f : Onto Z' Z) (C' : Motives.Curve D Z'), E.Suits C' → (∀ w ψ, C'.K w (ψ ∘ f) = C.K w ψ) → Thin (C'.K n) n ρ X

theorem IsThinOnCovers.mono {n ρ ρ'} (h : E.IsThinOnCovers C n ρ X) (l : ρ ≤ ρ') : E.IsThinOnCovers C n ρ' X := fun _ f _ s e => (h _ f _ s e).mono le_rfl l

theorem gaunt_const {n} (o : On E.W N) : E.IsThinOnCovers C n (rk N) N := fun _ _ C' s _ φ p m => by
  have := (Rules.mass_nonneg p.profile).trans_lt m
  rw [excess_eq_rank_sub_rank_inf₂, (On.indep o (C'.on_K n φ) (s.sites ▸ E.disjoint)).rk_inf, C'.rk_K p m]; apply le_of_eq; field_simp; ring

namespace Suits
variable (s : E.Suits C)
include s

theorem rel_sup (ψ) (o : On E.W N) : E.Rel (C.K 1 ψ ⊔ N) (C.K w ψ ⊔ N) := ⟨E.lat.sup (s.rel ψ).1 (E.map_W o).1, by
  rw [E.map_sup (s.rel ψ).1 (E.map_W o).1, (s.rel ψ).2, (E.map_W o).2,
    Cross.sup_inf_layer (On.indep (C.on_K w ψ) o (s.sites ▸ E.disjoint.symm)) (On.indep E.on_top o E.disjoint.symm)]⟩

theorem mul_excess_le_of_isOpenProfile (o : On E.W N) (d : E.Dom X) (p : IsOpenProfile φ) (m : mass φ < (1 : ℕ)) : w * exc N (C.K w φ ⊔ E.e X) ≤ exc N (C.K 1 φ ⊔ X) := by
  have w1 : (1 : ℝ) ≤ w := mod_cast E.pos
  have ⟨⟨k, ek⟩, n, en⟩ := And.intro (s.rel φ) (E.map_W o)
  have top : E.e ⊤ ⊔ C.K w φ = ⊤ := eq_of_le_of_rk_le _root_.le_top <| le_of_mul_le_mul_left (a := (w : ℝ)) (by
    have := congrArg ((w : ℝ) * ·) (rk_sup_add_inf (C.K w φ) (E.e ⊤))
    simp only [mul_add] at this
    rw [← ek, E.rk_eq k, E.rk_eq E.lat.top, C.rk_K p m, C.rk_K p (m.trans_le (by simpa using w1)), mul_sub, mul_div_cancel₀ _ (by positivity), sup_comm] at this
    simp at this ⊢; linarith) (by positivity)
  have le : N ≤ E.e N ⊔ C.K w φ := by
    have := Indep.sup_inf (On.indep E.on_top o E.disjoint.symm) (On.indep (C.on_K w φ) o (s.sites ▸ E.disjoint.symm))
    rw [top, top_inf_eq] at this; rw [en]; exact this.le.trans (by order)
  have k' := E.lat.sup k d
  rw [← Rel.mul_excess_eq_of_rel ⟨k', (inf_eq_left.2 (E.le_top k')).symm⟩ n, E.map_sup k d, ek]
  exact mul_le_mul_of_nonneg_left ((excess_mono₃ le (by order)).trans (excess_sup_right_le ..)) w.cast_nonneg

variable (on : ∀ i, (B.mark i).In (On E.W ·))
include on

theorem dom (h : B.Span (C.K 1) 1 τ X) : E.Dom X := h.mem E.lat (fun i t => (E.map_W (on i t)).1) fun ψ => (s.rel ψ).1

theorem made {P} (h : B.Span (C.K 1) 1 τ X) (l : IsLat P) (k : ∀ X, On E.S X → P X) (m : ∀ i, (B.mark i).In P) : P (E.e X) :=
  have r {X₁ X} (h : E.Rel X₁ X) (p : P X) : E.Dom X₁ ∧ P (E.e X₁) := ⟨h.1, h.2 ▸ l.inf p (k _ E.on_top)⟩
  (h.mem (P := fun X => E.Dom X ∧ P (E.e X)) {
    bot := r (E.map_W (Class.bot _)) l.bot
    top := r (E.map_W (Class.top _)) l.top
    inf a b := ⟨E.lat.inf a.1 b.1, E.map_inf a.1 b.1 ▸ l.inf a.2 b.2⟩
    sup a b := ⟨E.lat.sup a.1 b.1, E.map_sup a.1 b.1 ▸ l.sup a.2 b.2⟩ }
    (fun i t => r (E.map_W (on i t)) (m i t)) fun ψ => r (s.rel ψ) (k _ (s.sites ▸ C.on_K ..))).2

end Suits
end Widening

namespace Board
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {C : Motives.Curve D Z} {E : Widening L w} {r : ℝ → ℝ}

theorem Fits.isAvg (h : B.Fits C) (ξ ε z) : Avg D (B.μ • B.load ξ ε) (exp ξ) fun ω => B.markAt (z * (C.frob ω)⁻¹) :=
  ⟨fun _ => mul_nonneg B.μ_pos.le (B.load_nonneg ..), exp_pos _, fun _ => B.markAt.finite_range.subset (range_comp_subset_range _ B.markAt),
    fun p U => h.isPart p _ ((B.markAt.measurableSet_preimage U).preimage (measurable_inv.const_mul z))⟩

theorem Fits.on_avg {W} (h : B.Fits C) (on : ∀ i, (B.mark i).In (On W ·)) (ξ ε z) : (B.avg C ξ ε z).In (On W ·) := on_average (h.isAvg ..) fun ω => by
  obtain ⟨i, -, e⟩ | ⟨-, e⟩ := B.markAt_cases (z * (C.frob ω)⁻¹) <;> rw [e]
  exacts [on i, (isLat_class _).zero]

theorem Fits.comap {Z'} {f : Onto Z' Z} {C' : Motives.Curve D Z'} (h : B.Fits C) (s : E.Suits C) (s' : E.Suits C')
    (e : ∀ ψ, C'.K 1 (ψ ∘ f) = C.K 1 ψ) : (B.comap f).Fits C' := by
  refine ⟨fun i => ?_, s'.sites ▸ s.sites ▸ h.on, s'.isPart⟩
  obtain ⟨c, p, l⟩ := exists_pos_mul_lt one_pos (mass (B.ψ i))
  have o := (B.isOpen_ψ i).smul p.le
  have : C'.energy (c • (B.comap f).ψ i) ≠ ⊤ := (C'.bdl_K (w := 1) (f.isOpenProfile o) (by
    rw [f.mass_comp o.lsc.measurable]; simpa [mul_comm] using l)).1
      (e _ ▸ (C.K_smul (B.isOpen_ψ i) (h.finite i) ⟨p.le, le_rfl⟩ (by simpa [mul_comm] using l)).1)
  rw [C'.energy_const_smul ((B.comap f).isOpen_ψ i) p] at this
  exact fun k => this (by rw [k, ENNReal.mul_top (by positivity)])

theorem Span.under (x : B.Span (C.K w) w τ X) (h : B.Fits C) (n : 0 < w) (t : τ ∈ Ico (-B.top) B.top) : B.Under C w τ X := by
  induction x with
  | bot => exact .bot
  | piece l b => exact h.under_piece n t l b
  | sup _ _ a b => exact a.sup b

variable (h : B.Fits C) (s : E.Suits C) (on : ∀ i, (B.mark i).In (On E.W ·))
include h s on

theorem Span.widen (x : B.Span (C.K 1) 1 τ X) (t : τ ∈ Ico (-B.top) B.top) : Bdl (E.e X) ∧ B.Under C w τ (E.e X) :=
  ⟨(E.isBundleMapAndHeightLe (s.dom on x) (x.bundle_of_span h one_pos)).1, fun σ l ε p => (x.under h one_pos t σ l ε p).mono fun _ k => by
    rw [(s.rel_sup _ (h.on_avg on ..)).mul_excess_eq_of_rel (s.dom on x)]; simpa using k⟩

variable (slope : IsSlope B.top (B.count (C.K 1) 1) r) (p : 0 < η)
include slope p

theorem Span.gaunt (x : B.Span (C.K w) w τ X) (x₁ : B.Span (C.K 1) 1 τ X₁) (l : -B.top ≤ τ - 2 * η) (l' : τ < B.top) :
    E.IsThinOnCovers C 1 (r (τ - 2 * η)) X₁ ∧ E.IsThinOnCovers C w (r (τ - 2 * η)) (X ⊔ E.e X₁) := by
  simp only [Widening.IsThinOnCovers, ← forall_and]
  intro Z' f C' s' e
  have h' := h.comap s s' (e 1)
  have t : τ ∈ Ico (-B.top) B.top := ⟨by linarith, l'⟩
  have up {w X} (x : B.Span (C.K w) w τ X) : (B.comap f).Span (C'.K w) w τ X := by
    induction x with
    | bot => exact .bot
    | piece l b =>
      rw [← B.poly_comap f (e w)]; rw [← e] at b ⊢
      exact .piece ⟨f.isOpenProfile l.1, fun z p => f.pos_hom z ▸ l.2 _ p, (f.mass_comp l.1.lsc.measurable).trans l.3⟩ b
    | sup _ _ a b => exact a.sup b
  have k : (B.comap f).count (C'.K 1) 1 (τ - 2 * η) - (B.comap f).count (C'.K 1) 1 (τ - η) ≤ η * r (τ - 2 * η) := by
    rw [B.count_comap f (e 1)]; linarith [slope.le _ ⟨l, by linarith⟩ (τ - η) ⟨by linarith, by linarith⟩]
  have ⟨b, u⟩ := (up x₁).widen h' s' on t
  exact ⟨h'.thin_of_under one_pos (x₁.bundle_of_span h one_pos) ((up x₁).under h' one_pos t) p l l'.le k,
    h'.thin_of_under E.pos (Bdl.sup (x.bundle_of_span h E.pos) b) (((up x).under h' E.pos t).sup u) p l l'.le k⟩

theorem Under.near {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {z : ι → Z} {ξ ε δ : ℝ} (u : B.Under C w τ X) (b : Bdl X) (l : -B.top ≤ τ - 3 * η)
    (l' : τ < B.top) (sees : (h.back one_pos).Sees ξ δ α (B.μ • B.load ξ ε) fun g ω => B.markAt (z g * (C.frob ω)⁻¹))
    (P : C.IsLocalizedTestProfile ξ (δ ^ 2 / 4) α) (cost : (h.back one_pos).cost ≤ δ ^ 4 * (∑ g, mass (α g)) * exp ξ) :
    ∑ g, w * exc X (C.K w (α g) ⊔ B.avg C ξ ε (z g) (τ - η)) ≤ (r (τ - 3 * η) - r τ + 3000 * δ / η) * ∑ g, mass (α g) := by
  obtain ⟨ϑ, o, one, low, Y, anti, k, fill⟩ := exists_filling sees P cost (B.a - 1)
  simp only [h.top_eq, h.sections_eq, ← avg.eq_1] at anti k fill
  have le : τ - η ≤ τ := by linarith
  have mem {σ} (m : σ ∈ Icc (τ - η) τ) : σ ∈ Ico (-B.top) B.top := ⟨by linarith [m.1], m.2.trans_lt l'⟩
  have cell g : η * (w * exc X (C.K w (α g) ⊔ B.avg C ξ ε (z g) (τ - η)) - r (τ - 3 * η) * mass (α g)) +
      mass (α g) * (surplus (B.avg C ξ ε (z g)) (τ - η) - surplus (B.avg C ξ ε (z g)) τ) ≤
        ∫ σ in -B.top..B.top, dist (C.K 1 (α g) ⊔ Y σ) (C.K 1 (α g) ⊔ B.avg C ξ ε (z g) σ) := by
    have a := h.on_avg on ξ ε (z g)
    generalize B.avg C ξ ε (z g) = A at a
    have m {w : ℕ} (n : 0 < w) := (P.mass_le g).trans_lt (P.mass_lt n)
    have i := intervalIntegrable_dist (X := (C.K 1 (α g) ⊔ Y ·)) (Y := (C.K 1 (α g) ⊔ A ·)) (by linarith : -B.top ≤ B.top)
      (antitoneOn_const.sup anti) (antitoneOn_const.sup (A.antitone.antitoneOn _))
    have j := ((antitone_rk A).intervalIntegrable (μ := volume) (a := τ - η) (b := τ)).const_mul (mass (α g))
    refine le_trans (le_of_eq ?_) <| (intervalIntegral.integral_mono_on le ((intervalIntegrable_const
      (c := w * exc X (C.K w (α g) ⊔ A (τ - η)) - r (τ - 3 * η) * mass (α g))).add j)
      (i.mono_set (by rw [uIcc_of_le le]; exact fun _ m => Icc_subset_uIcc (Ico_subset_Icc_self (mem m)))) fun σ t => ?_).trans
      (intervalIntegral.integral_mono_interval (by linarith) le l'.le (.of_forall fun _ => dist_nonneg) i)
    · rw [intervalIntegral.integral_add intervalIntegrable_const j, intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_rk]; simp
    obtain ⟨bK, sub, -⟩ := k σ (mem t)
    have x := Span.piece (K := C.K 1) (B.low_smul one_pos (mem t).1 o one low) bK
    generalize B.poly (C.K 1) ⊓ _ = X₁ at x sub
    have ⟨b₁, u₁⟩ := x.widen h s on (mem t)
    have thin := h.thin_of_under (τ := τ - η) (ρ := r (τ - 3 * η)) E.pos (Bdl.sup b b₁)
      (.sup (fun _ l => u _ (l.trans_le le)) fun _ l => u₁ _ (l.trans_le t.1)) p (by linarith) (by linarith) (by
        rw [show τ - η - 2 * η = τ - 3 * η by ring]; linarith [slope.le _ ⟨l, by linarith⟩ (τ - η - η) ⟨by linarith, by linarith⟩]) (P.isOpen g) (m E.pos)
    have e1 := (s.mul_excess_le_of_isOpenProfile (a σ) (s.dom on x) (P.isOpen g) (m one_pos)).trans ((excess_mono₃ (le_sup_right (a := C.K 1 (α g)))
      (sup_le_sup_left sub _)).trans ((excess_le_dist₂ ..).trans_eq (dist_comm ..)))
    have e2 : w * exc (A σ) (C.K w (α g)) = mass (α g) * rk (A σ) := by
      have := E.pos
      rw [excess_eq_rank_sub_rank_inf₂, (On.indep (a σ) (C.on_K ..) (s.sites ▸ E.disjoint)).rk_inf, C.rk_K (P.isOpen g) (m E.pos)]; field_simp; ring
    have e3 : exc X (C.K w (α g) ⊔ A (τ - η)) + exc (A σ) (C.K w (α g)) ≤ exc (X ⊔ E.e X₁) (C.K w (α g)) + exc (A σ) (C.K w (α g) ⊔ E.e X₁) := by
      generalize C.K w (α g) = K
      grw [excess_mono₃ (le_refl X) (sup_le_sup_left (A.step_le t.1) K), ← excess_mono₃ (le_refl (A σ)) (by order : K ⊔ E.e X₁ ≤ X ⊔ E.e X₁ ⊔ K)]
      simp only [exc, sup_comm (A σ) K]; linarith [rk_mono (by order : X ⊔ (K ⊔ A σ) ≤ A σ ⊔ (X ⊔ E.e X₁ ⊔ K))]
    linarith [mul_le_mul_of_nonneg_left e3 w.cast_nonneg]
  have near {σ} (m : σ ∈ Icc (τ - η) τ) := abs_le.1 (h.rk_piece one_pos (mem m) (B.low_smul one_pos (mem m).1 o one low) ▸ (k σ (mem m)).2.2)
  have n1 := (le_div_iff₀ P.mass_pos).1 (sub_le_comm.1 (near ⟨le_rfl, le⟩).2)
  have n2 := (div_le_iff₀ P.mass_pos).1 (le_sub_comm.1 (near ⟨le, le_rfl⟩).1)
  have total := (Finset.sum_le_sum fun g _ => cell g).trans fill
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, surplus, Nat.cast_one] at total n1 n2 ⊢
  refine le_of_mul_le_mul_left ?_ p
  rw [← mul_assoc η (_ + _), mul_add, mul_div_cancel₀ _ p.ne']
  linarith [mul_le_mul_of_nonneg_right (slope.le τ (mem ⟨le, le_rfl⟩) _ (mem ⟨le_rfl, le⟩)) P.mass_pos.le]

end Board
end FiniteCoverTheory.Converse.Global
