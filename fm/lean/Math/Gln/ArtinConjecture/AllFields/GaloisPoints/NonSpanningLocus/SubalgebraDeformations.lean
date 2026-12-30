import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.DimensionCount
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.Gal.NonSpan
open ArtinSoluble ArtinSoluble.CA Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {ψ : F.G → ZMod p}
  {A k R : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] [Ring R] [Algebra k R] [Algebra A R] [IsScalarTower A k R] {N : ℕ}

def Gam (ψ : F.G → ZMod p) : Set F.G := {g | F.ε g = 1 ∧ ψ g = 0}

def Gens (ψ : F.G → ZMod p) (s : Finset F.G) : Prop :=
  s.card ≤ 2 ∧ ∀ H : Submonoid F.G, IsClosed (H : Set F.G) → (∀ g ∈ Gam ψ, g ∈ H) → (∀ g ∈ s, g ∈ H) → ∀ g, g ∈ H

theorem hom_pow {G B : Type} [Group G] [CommRing B] {c : G → B} (h : ∀ g g', c (g * g') = c g + c g') (g) (i : ℕ) : c (g ^ i) = i * c g := by
  induction i with
  | zero => simpa using h 1 1
  | succ i ih => rw [pow_succ, h, ih]; push_cast; ring

theorem exists_gens (hψ : ψ ∈ S.homs (ZMod p)) : ∃ s, Gens ψ s := by
  classical
  obtain ⟨c, hc, sur, -, c0, -⟩ := F.exists_cyc
  obtain ⟨cm, cc, -⟩ := S.mem_homs_padic.1 (hc S)
  obtain ⟨a, ha⟩ := sur 1
  obtain ⟨b, eb, hb⟩ : ∃ b, F.ε b = 1 ∧ ∀ g, F.ε g = 1 → ∃ i : ℕ, ψ g = i * ψ b := by
    by_cases! h : ∃ b, F.ε b = 1 ∧ ψ b ≠ 0
    · exact h.imp fun b h => ⟨h.1, fun g _ => ⟨(ψ g / ψ b).val, by simp [h.2]⟩⟩
    · exact ⟨1, map_one _, fun g e => ⟨0, by simp [h g e]⟩⟩
  refine ⟨{a, b}, Finset.card_le_two, fun H cl h1 h2 g => ?_⟩
  have h (g) (e : F.ε g = 1) : g ∈ H := by
    obtain ⟨i, hi⟩ := hb g e
    obtain ⟨g, rfl⟩ := mul_left_surjective (b ^ i) g
    exact mul_mem (pow_mem (h2 b (by simp)) i) (h1 g ⟨by simpa [eb] using e, by simpa [hψ.1, hom_pow hψ.1] using hi⟩)
  obtain ⟨u, m, e⟩ : c g ∈ c '' H := PadicInt.denseRange_natCast.induction_on (p := (· ∈ c '' H)) _ (cl.isCompact.image cc).isClosed
    fun i => ⟨a ^ i, pow_mem (h2 a (by simp)) i, by rw [hom_pow cm, ha, mul_one]⟩
  obtain ⟨g, rfl⟩ := mul_left_surjective u g
  exact mul_mem m (h g ((c0 g).1 (by simpa [cm] using e)))

variable (k) in
def spanOf (ψ : F.G → ZMod p) (x : F.G →* R) : Submodule k R := .span k (x '' Gam ψ)

variable {x : F.G →* R}

theorem one_mem_spanOf (hψ : ψ ∈ S.homs (ZMod p)) : 1 ∈ spanOf k ψ x :=
  Submodule.subset_span ⟨1, ⟨map_one _, by simpa using hψ.1 1 1⟩, map_one _⟩

theorem mul_mem_spanOf (hψ : ψ ∈ S.homs (ZMod p)) {a b} (ha : a ∈ spanOf k ψ x) (hb : b ∈ spanOf k ψ x) : a * b ∈ spanOf k ψ x := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span k _ _).le (Submodule.mul_mem_mul ha hb))
  rintro _ ⟨_, ⟨g, a, rfl⟩, _, ⟨h, b, rfl⟩, rfl⟩
  exact ⟨g * h, ⟨by simp [a.1, b.1], by simp [hψ.1, a.2, b.2]⟩, map_mul ..⟩

theorem Gens.mem {s} (h : Gens ψ s) (hψ : ψ ∈ S.homs (ZMod p)) (c : IsCont A x) (e : ∀ g ∈ s, x g = 1) (g) : x g ∈ spanOf k ψ x :=
  h.2 (Submonoid.comap (N := R) x ⟨⟨(spanOf k ψ x : Set R), mul_mem_spanOf hψ⟩, one_mem_spanOf hψ⟩) (c.isClosed_mem ((spanOf k ψ x).restrictScalars A))
    (fun g m => Submodule.subset_span ⟨g, m, rfl⟩) (fun g m => show x g ∈ spanOf k ψ x from e g m ▸ one_mem_spanOf hψ) g

variable (A k S ψ x N) in
structure Setup where
  p_zero : (p : k) = 0
  lev : F.Lev
  le : S ≤ lev
  homs : ψ ∈ lev.homs (ZMod p)
  cont : IsCont A x
  unr : ∀ g ∈ inertiaOff F.G S.set, x g = 1
  mem : ∀ g, x g ∈ spanOf k ψ x
  B : F.Prime → Submodule k R
  mul_mem : ∀ w {a b}, a ∈ B w → b ∈ B w → a * b ∈ B w
  mem_B : ∀ w, Wild w → ∀ g ∈ Dec w, x g ∈ B w
  e : F.Prime → ℕ
  U : F.Prime → (Fin N → k) →ₗ[k] R
  Θ : F.Prime → R → R
  hits : ∀ w, ψ (frob w) = 0 → ∃ a, U w a = x (frob w)
  new : ∀ w ∉ S.primes, ∀ a, Θ w a = 0
  inner : ∀ w, Deep w → ∀ a, Θ w (a * x (frob w ^ e w) - x (frob w ^ e w) * a) = a * x (tau w) - x (tau w) * a

namespace Setup
variable (D : Setup S ψ A k N x)

structure IsTan (T : F.Lev) (X : F.G → R) (η : F.Prime → Fin N → k) : Prop where
  mul : ∀ g h, X (g * h) = X g * x h + x g * X h
  cont : IsCont A X
  unr : ∀ g ∈ inertiaOff F.G T.set, X g = 0
  mem : ∀ g, X g ∈ spanOf k ψ x
  mem_B : ∀ w, Wild w → ∀ g ∈ Dec w, X g ∈ D.B w
  chart : ∀ w, Deep w → X (tau w) = D.U w (η w) + D.Θ w (X (frob w ^ D.e w))

variable [FiniteDimensional k R]

theorem exists_test : ∃ s : Finset F.G, s.card ≤ finrank k (spanOf k ψ x) + 2 ∧ ∀ y : F.G → R →ₗ[k] k,
    (∀ g h a, y (g * h) (x a) = y g (x a) + y h (x (g⁻¹ * a * g))) → (∀ f : F.G → R, IsCont A f → IsCont A fun g => y g (f g)) →
    (∀ g ∈ inertiaOff F.G S.set, y g = 0) → (∀ g ∈ s, y g = 0) →
    IsTest D.lev {g | ψ g = 0 ∧ y g (x g) ≠ 0} ∨ ∀ g, spanOf k ψ x ≤ LinearMap.ker (y g) := by
  classical
  obtain ⟨s, hs⟩ := exists_gens D.homs
  obtain ⟨ψm, ψc, ψu⟩ := D.lev.mem_homs_zmod.1 D.homs
  obtain ⟨κ, a, -, e, li⟩ := exists_linearIndependent' k fun g : Gam ψ => x g
  rw [← Set.image_eq_range, ← spanOf] at e
  have := li.finite
  let _ := Fintype.ofFinite κ
  refine ⟨Finset.univ.image (fun i => (a i).1) ∪ s, (Finset.card_union_le _ _).trans (add_le_add (Finset.card_image_le.trans ?_) hs.1),
    fun y ym yc yu ys => ?_⟩
  · rw [← e, finrank_span_eq_card li]; rfl
  have θ (g h) : y (g * h) (x (g * h)) = y g (x (g * h)) + y h (x (h * g)) := by rw [ym, inv_mul_cancel_left]
  by_cases! H : ∃ g ∈ Gam ψ, y g (x g) ≠ 0
  · refine .inl ⟨((isOpen_discrete {0}).preimage ψc).inter ((yc x D.cont).isOpen_ne 0), fun g m h => ?_, fun g m h u => ?_,
      H.imp fun g h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩⟩
    · change _ ∧ _
      rwa [ψm, add_comm, ← ψm, θ, add_comm, ← θ, inv_mul_cancel_left]
    · change _ ∧ _
      rwa [ψm, u.elim fun w a => ψu w a.1 h a.2, θ, yu h (inertiaOff_anti D.le u), map_mul, D.unr h (inertiaOff_anti D.le u), mul_one,
        LinearMap.zero_apply, add_zero, add_zero]
  let M : Submonoid F.G := ⟨⟨{g | ∀ a, y g (x a) = 0}, fun {g h} u v a => by rw [ym, u, v, add_zero]⟩, fun a => by simpa using ym 1 1 a⟩
  refine .inr fun g => Submodule.span_le.2 (Set.forall_mem_image.2 fun u _ => hs.2 M ?_ (fun g m b => ?_)
    (fun g m a => by rw [ys g (by simp [m])]; rfl) g u)
  · convert isClosed_iInter fun a => (yc _ (.const (x a))).isClosed_zero
    ext; rw [Set.mem_iInter]; rfl
  have : spanOf k ψ x ≤ LinearMap.ker (y g ∘ₗ LinearMap.mulLeft k (x g)) := by
    rw [← e, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have := H (g * a i) ⟨by rw [map_mul, m.1, (a i).2.1, mul_one], by rw [ψm, m.2, (a i).2.2, add_zero]⟩
    rwa [θ, ys (a i) (by simp), LinearMap.zero_apply, add_zero, map_mul] at this
  simpa [← map_mul] using this (D.mem (g⁻¹ * b))

theorem eventually_cuts : ∀ᶠ T in big F, S ≤ T → ∀ (Z : Type) [AddCommGroup Z] [Module k Z] (V : Submodule k Z) [FiniteDimensional k V]
    (X : Z →ₗ[k] F.G → R) (η : F.Prime → Z →ₗ[k] Fin N → k), (∀ v ∈ V, D.IsTan T (X v) (η · v)) →
    Cuts V (fun v => X v = 0 ∧ ∀ w ∈ T.primes, ¬ Wild w → η w v = 0)
      ((∑ w ∈ (wildLev F).primes, (w.place.locDeg F.G + 2) * finrank k ↥(spanOf k ψ x ⊓ D.B w) : ℕ) + tamePrimeCount T.primes * N +
        (finrank k (spanOf k ψ x) + 2 - F.d) * finrank k (spanOf k ψ x)) := by
  have i1 (g) : x g * x g⁻¹ = 1 := by simp [← map_mul]
  have i2 (g) : x g⁻¹ * x g = 1 := by simp [← map_mul]
  have mul {a b} := mul_mem_spanOf (k := k) (x := x) (a := a) (b := b) D.homs
  have ci := D.cont.comp continuous_inv
  let π : Representation k F.G R := ⟨⟨fun g => LinearMap.mulRight k (x g⁻¹) ∘ₗ LinearMap.mulLeft k (x g), by ext; simp⟩,
    fun g h => by ext; simp [mul_assoc]⟩
  have hπ (g a) : π g a = x g * a * x g⁻¹ := rfl
  obtain ⟨m, ρ, em, co, hm, h1, h2, h3, e, c, cc⟩ := exists_subrep (A := A) π (fun a => (D.cont.mul (.const a)).mul ci) (spanOf k ψ x)
    fun g a h => mul (mul (D.mem _) h) (D.mem _)
  have ee (g a) : em (ρ.lin g a) = x g * em a * x g⁻¹ := by rw [e]; exact h3 _ (mul (mul (D.mem _) (h2 a)) (D.mem _))
  have inj := Function.LeftInverse.injective h1
  have hρ : ρ.IsRep A S.set := ⟨fun u => (u.map (algebraMap A k)).ne_zero (by simpa using D.p_zero), c, fun g u =>
    Matrix.ext_iff_mulVec.2 fun a => inj <| (ee g a).trans <| by
      rw [show x g⁻¹ = 1 by simpa [D.unr g u] using i1 g, D.unr g u]; simp⟩
  obtain ⟨s, hs, test⟩ := D.exists_test
  have det : ∀ᶠ T in big F, ∀ y ∈ (ρ.tate A).cocycles A S.set, (∀ g ∈ s, y g = 0) →
      (∀ w ∈ T.primes, Fresh w S → ∀ a, (co ∘ₗ D.U w) a ⬝ᵥ y (frob w) = 0) → y = 0 := by
    have := Selmer.finite_cocycles (K := F.K) (complex F) S.isLevel (hρ.tate S.isLevel.2)
    let W := (ρ.tate A).cocycles A S.set ⊓ Submodule.pi (s : Set F.G) fun _ => ⊥
    refine (eventually_detects (S := D.lev) (k := k) (V := W) (fun g => ⨅ _ : ψ g = 0,
      LinearMap.ker (dotProductBilin k k (co (x g)) ∘ₗ LinearMap.proj g ∘ₗ W.subtype)) ?_).mono fun T H y a b h =>
        congrArg Subtype.val (H ⟨y, a, b⟩ fun w t f => (Submodule.mem_iInf _).2 fun z => ?_)
    swap
    · obtain ⟨a, e⟩ := D.hits w z
      rw [← e]; exact h w t ⟨fun e => f.1 (primes_subset.2 D.le e), f.2, f.3⟩ a
    rintro ⟨y, a, b⟩ ne
    refine ⟨_, (test (fun g => (dotProductBilin k k).flip (y g) ∘ₗ co) (fun g h u => ?_) (fun f c => ?_)
      (fun g u => by simp [IsContCocycle.unr a g u]) fun g u => by simp [show y g = 0 from b g u]).resolve_right fun H => ne ?_,
      fun g u _ h => u.2 ((Submodule.mem_iInf _).1 h u.1)⟩
    · change co _ ⬝ᵥ y _ = co _ ⬝ᵥ y _ + co _ ⬝ᵥ y _
      rw [IsContCocycle.mul a, dotProduct_add, MatRep.tate_eq_dual D.p_zero F.mu, MatRep.lin_apply, MatRep.dual_apply, dotProduct_mulVec,
        vecMul_transpose, ← MatRep.lin_apply, e, h3 _ (D.mem u), hπ, inv_inv, x.map_mul, x.map_mul]
    · exact IsCont.sum .univ fun i _ => ((c.map (co.restrictScalars A)).apply i).mul ((IsContCocycle.cont a).apply i)
    · ext g i
      simpa [h1] using H g (h2 (Pi.single i 1))
  filter_upwards [det, eventually_deep] with T det hT le Z _ _ V _ X η tan
  let c : Z →ₗ[k] F.G → Fin m → k := .pi fun g => co ∘ₗ LinearMap.mulRight k (x g⁻¹) ∘ₗ LinearMap.proj g ∘ₗ X
  have ec {v} (h : v ∈ V) (g) : em (c v g) = X v g * x g⁻¹ := h3 _ (mul ((tan v h).mem g) (D.mem _))
  have inn {v} (h : v ∈ V) (a g) : c v g + cobd ρ.lin a g = 0 ↔ X v g = em a * x g - x g * em a := by
    rw [← map_eq_zero_iff em inj, ← ((Group.isUnit g).map x).mul_left_eq_zero, cobd_apply, map_add, map_sub, ee, ec h, add_mul, sub_mul,
      mul_assoc, mul_assoc, i2, mul_one, mul_one, add_eq_zero_iff_eq_neg, neg_sub]
  have hc {V₁} (l : V₁ ≤ V) : V₁.map c ≤ ρ.cocycles A T.set := by
    rintro _ ⟨v, h, rfl⟩
    have t := tan v (l h)
    refine cc _ (fun g => X v g * x g⁻¹) ⟨fun g h => ?_, t.cont.mul ci, fun g u => by simp [t.unr g u]⟩ fun g => mul (t.mem g) (D.mem _)
    simp only [t.mul, hπ, _root_.mul_inv_rev, map_mul, add_mul, mul_assoc]
    rw [← mul_assoc (x h), i1, one_mul]
  have sub := primes_subset.2 le
  refine ((cuts_all V (S.primes.filter (¬ Wild ·)) η).trans fun V₁ l _ H => cuts_count hρ le hT V₁ c (hc l) η (co ∘ₗ D.U ·) (fun w t n v h => ?_)
    (fun w => if Wild w then (w.place.locDeg F.G + 2) * finrank k ↥(spanOf k ψ x ⊓ D.B w) else 0) (fun w mw => ?_) s det).mono
    (fun v h a => ⟨funext fun g => ?_, fun w t n => ?_⟩) ?_
  · refine congrArg co (?_ : X v (tau w) * x (tau w)⁻¹ = _)
    rw [(tan v (l h)).chart w (deep_of_mem hT t fun e => n (e.mem _)), D.new w n,
      show x (tau w)⁻¹ = 1 by simpa [D.unr _ (tau_off n)] using i1 (tau w), mul_one, add_zero]
  · split_ifs with hw
    · refine locLe_wild hρ (hc l) hw ((D.B w).comap em) (fun g d a h => ?_) ?_ ?_
      · rw [Submodule.mem_comap, ee]; exact D.mul_mem w (D.mul_mem w (D.mem_B w hw g d) h) (D.mem_B w hw _ (inv_mem d))
      · rintro _ ⟨v, h, rfl⟩ g d
        rw [Submodule.mem_comap, ec (l h)]; exact D.mul_mem w ((tan v (l h)).mem_B w hw g d) (D.mem_B w hw _ (inv_mem d))
      · exact (Submodule.finrank_mono (t := (spanOf k ψ x ⊓ D.B w).map co) fun a h => ⟨em a, ⟨h2 a, h⟩, h1 a⟩).trans (Submodule.finrank_map_le _ _)
    have d := deep_of_mem hT (sub mw) hw
    refine locLe_deep hρ (hc l) d ?_
    rintro _ ⟨v, h, rfl⟩ a q
    have t := tan v (l h)
    rw [inn (l h)] at q ⊢
    rw [t.chart w d, H v h w (Finset.mem_filter.2 ⟨mw, hw⟩), map_zero, zero_add, ← D.inner w d]
    congr 1
    induction D.e w with
    | zero => simpa using t.mul 1 1
    | succ i ih => rw [pow_succ, t.mul, ih, q, map_mul]; simp only [sub_mul, mul_sub, mul_assoc]; abel
  · simpa using (inn h 0 g).1 (by simp [a.2.1])
  · by_cases e : w ∈ S.primes
    exacts [a.1 w (Finset.mem_filter.2 ⟨e, n⟩), a.2.2 w (Finset.mem_sdiff.2 ⟨t, e⟩)]
  have : tamePrimeCount T.primes = (S.primes.filter (¬ Wild ·)).card + (T.primes \ S.primes).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left (Finset.filter_subset _ _)), tamePrimeCount]
    congr 1; ext w
    have := @sub w; have (h : Wild w) := h.mem S
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => (em' (w ∈ S.primes)).symm.imp (⟨·, h.2⟩) (⟨h.1, ·⟩), fun h => h.elim (·.imp_left (sub ·)) (·.imp_right (mt this))⟩
  rw [← Finset.sum_filter, show S.primes.filter (Wild ·) = (wildLev F).primes by
    ext w; rw [Finset.mem_filter, mem_wildLev]; exact and_iff_right_of_imp (·.mem S), this, Fintype.card_fin, finrank_fin_fun]
  rw [hm] at hs ⊢
  have := Nat.mul_le_mul_right m hs
  zify at this; push_cast; linarith

end Setup
end ArtinAllFields.Gal.NonSpan
