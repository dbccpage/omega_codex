import Gln.GaussianModel.AllRanks.LefschetzLift.LiftSections
import Gln.GaussianModel.AllRanks.LefschetzLift.Tensor.Main

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Chow
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)

variable {U K K' ι : Type} [AddCommGroup U] {𝒜 : ToricAlg U} [OpField K] [OpField K'] {O S T : Set Site}

theorem exists_fix (c : T.Countable) (d : S.Countable) : ∃ w : Site ↪ Site, (∀ t ∈ T, w t = t) ∧ ∀ t ∉ T, w t ∈ range odd \ S := by
  classical
  obtain ⟨j, out⟩ := exists_sites_embedding ((c.union d).preimage odd.injective)
  obtain ⟨w, e⟩ : ∃ w : Site ↪ Site, ∀ u, w u = if u ∈ T then u else odd (j (0, u)) := ⟨⟨fun u => if u ∈ T then u else odd (j (0, u)), fun u v => by
    dsimp only; have := out (0, u); have := out (0, v); split_ifs <;> grind [Function.Embedding.apply_eq_iff_eq]⟩, fun _ => rfl⟩
  exact ⟨w, by simp +contextual [e], fun t n => by simpa [e, n] using fun m => out (0, t) (.inr m)⟩

variable (K) in
theorem exists_spare (c : S.Countable) : ∃ m : K →+* K, ∀ a, Lies (range odd \ S) (m a) :=
  let ⟨w, _, h⟩ := exists_fix countable_empty c; ⟨moveHom w, fun a => (lies_range w a).mono (range_subset_iff.2 (h · id))⟩

theorem commute_spare {x y : K} (a : Lies (range odd \ S) x) (b : Lies (S ∪ (range odd)ᶜ) y) : Commute x y := (a.apart b (by grind)).commute

theorem move_congr {e f : Site ↪ Site} {x : K} (o : Lies O x) (h : ∀ t ∈ O, e t = f t) : move e x = move f x := (one_smul 𝔖 _).symm.trans (smul_move o h)

theorem across_of_lies {x y : K} (o : Lies O x) (c : Commute x y) : Across O x y := fun _ f h _ => move_congr o h ▸ c.map (moveHom f)

theorem norm_eq_of_img {x y : K} (h : QuaternionForms.img x = QuaternionForms.img y) : ‖x‖ = ‖y‖ := by simpa using congrArg (Rk.real · ⊥) h

theorem eq_zero_of_norm {e z y : K} (h : ‖e * z‖ = ‖z‖) (m : y ∈ QuaternionForms.img z) (k : e * y = 0) : y = 0 := by
  have a := Rk.map_add_ker (DistribSMul.toLinearMap Kᵐᵒᵖ K e) (QuaternionForms.img z)
  rw [show (QuaternionForms.img z).map _ = _ from smul_img e z, Rk_img, Rk_img, show rkOf (e * z) = rkOf z from h] at a
  have b := Rk.mono_left (Y := ⊥) (img_le.2 (show y ∈ QuaternionForms.img z ⊓ (DistribSMul.toLinearMap Kᵐᵒᵖ K e).ker from ⟨m, k⟩))
  simpa [(ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (a.trans (add_zero _).symm)] using b

def Fixed (S : Set Site) (N : Submodule Kᵐᵒᵖ (ι → K)) : Prop := ∀ g : 𝔖, (∀ t ∈ S, g t = t) → ∀ ξ ∈ N, g • ξ ∈ N

namespace Source
variable {ρ : ι → 𝒜.A →+* K} (N : Source S ρ) {P : Val U → ℝ}

theorem fixed (p : IsPolytope P) : Fixed S (N.sec P) := fun g f ξ m => by
  obtain ⟨s, e, o⟩ := N.generators p
  rw [← e] at m ⊢
  induction m using Submodule.span_induction with
  | mem x m => rw [show g • x = x from funext fun i => (o x m i).fixed f]; exact Submodule.subset_span m
  | zero => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | smul c _ _ a => convert Submodule.smul_mem _ (.op (g • c.unop)) a using 1; ext; simp

theorem smul_mem (p : IsPolytope P) {x : K} (l : Lies Sᶜ x) : ∀ ξ ∈ N.sec P, x • ξ ∈ N.sec P := by
  obtain ⟨s, e, o⟩ := N.generators p
  rw [← e]
  refine Submodule.span_le (p := .comap (DistribSMul.toLinearMap Kᵐᵒᵖ _ x) (span Kᵐᵒᵖ (s : Set (ι → K)))).2 fun ξ m => Submodule.mem_comap.2 ?_
  convert Submodule.smul_mem (span Kᵐᵒᵖ (s : Set (ι → K))) (.op x) (Submodule.subset_span m) using 1
  exact funext fun i => (l.apart (o ξ m i) disjoint_compl_left).commute

theorem Rk_smul (p : IsPolytope P) {m : K →+* K} (o : ∀ a, Lies Sᶜ (m a)) (u : K) :
    Rk ((N.sec P).map (DistribSMul.toLinearMap Kᵐᵒᵖ _ (m u))) ⊥ = .ofReal ‖u‖ * Rk (N.sec P) ⊥ :=
  gauge_map Rk (Rk_ne_top (N.fg p) ⊥) ((Module.toModuleEnd Kᵐᵒᵖ (ι → K)).comp m) (fun a => N.smul_mem p (o a)) u

abbrev scale {m : K →+* K} {u : K} (o' : ∀ a, Lies Sᶜ (m a)) (o : Lies O (m u)) (l : S ⊆ O) (i : u * u = u) (c : ∀ i a, Commute (m u) (ρ i a)) :
    Source O ρ :=
  { sec P := (N.sec P).map (DistribSMul.toLinearMap Kᵐᵒᵖ _ (m u))
    act_mem p q a := by rintro ⟨ξ, n, rfl⟩; exact ⟨_, N.act_mem p q a n, funext fun i => (c i _).left_comm _⟩
    exact := by
      refine ⟨.zero, fun p q l => Submodule.map_mono (N.exact.mono p q l), fun p q r => (Submodule.map_mono (N.exact.sup p q r)).trans (Submodule.map_sup ..).le, ?_⟩
      rintro P Q p q r _ ⟨⟨ξ, a, rfl⟩, η, b, e⟩
      exact ⟨_, N.exact.inf p q r ⟨N.smul_mem (.add .zero p) (o' u) ξ a, (congrArg (· ∈ _) e).mp (N.smul_mem (.add .zero q) (o' u) η b)⟩,
        by simp [smul_smul, ← map_mul, i]⟩
    chi := ‖u‖ • N.chi
    generators p := by
      classical
      obtain ⟨s, e, h⟩ := N.generators p
      exact ⟨s.image (DistribSMul.toLinearMap Kᵐᵒᵖ _ (m u)), by rw [Finset.coe_image, Submodule.span_image, e],
        Finset.forall_mem_image.2 fun ξ n i => lies_mul o ((h ξ n i).mono l)⟩
    rank p := by simp [N.Rk_smul p o', N.rank p]
    seen p := (N.seen p).imp fun _ h => h.mono (Submodule.map_le_iff_le_comap.2 (N.smul_mem p (o' u))) }

end Source

def home : Site := odd (Classical.arbitrary _)

structure Like {A : Type} [Ring A] (j : K →ₒ K') (σ : A →+* K) (σ' : A →+* K') : Prop where
  const (a) : Lies (range odd)ᶜ (σ a) → σ' a = j (σ a)
  smul {g : 𝔖} (a b) : (∀ t, g (odd t) = odd t) → g • σ a = σ b → g • σ' a = σ' b
  lies (a) {S : Set Site} : Lies (range odd ∪ S) (σ a) → Lies (insert home S) (σ' a)
  rk {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → Site) (v : κ → A) :
    Mx.rk (.of fun i k => open Classical in Equiv.swap home (odd (u i)) • σ' (v k)) = Mx.rk (.of fun i k => move (mixed (range odd) (odd (u i))) (σ (v k)))

def Parts (N : Submodule Kᵐᵒᵖ (ι → K)) (F : Finset ι) (π : ℕ → ι → K) (k : ℕ) : Prop := ∀ ξ ∈ N, (∀ l < k, ∑ i ∈ F, π l i * ξ i = 0) → ξ = 0

structure Lifted (σ : 𝒜.A →+* K) (z : (Val U → ℝ) → ℝ) (Good : (Val U → ℝ) → ℕ → Prop) where
  K' : Type
  [field : OpField K']
  j : K →ₒ K'
  act : 𝒜.A →+* K'
  like : Like j σ act
  M : (Val U → ℝ) → Submodule K'ᵐᵒᵖ (ℕ → K')
  fg (P) : (M P).FG
  fixed (P) : Fixed {home} (M P)
  seen {P k} : IsPolytope P → Good P k → Seen (M P) (.range k)
  rank {P k} : IsPolytope P → Good P k → (Rk (M P) ⊥).toReal = z P
  act_mem {D P Q : Val U → ℝ} {k l a ξ} : IsPolytope D → IsPolytope P → IsPolytope Q → D + P ≤ Q → Good P k → Good Q l →
    a ∈ 𝒜.sec D → ξ ∈ M P → act a • ξ ∈ M Q
  sup {P Q : Val U → ℝ} {k} : IsPolytope P → IsPolytope Q → IsPolytope (P ⊓ Q) → Good (P ⊔ Q) k → M (P ⊔ Q) ≤ M P ⊔ M Q

attribute [instance] Lifted.field

theorem Realised.lifted [Algebra ℚ K] {ν : Chow U} {B : Val U → ℝ} (h : Realised 𝒜 ν B) (box : IsPolytope B) {ε : Chow U →ₗ[ℝ] ℝ}
    (aug : ∀ P, IsPolytope P → ε (ch P) = 1) (pos : 0 < ε ν) {ρ : ι → 𝒜.A →+* K} (N : Source S ρ) (c : S.Countable) (l : S ⊆ range odd) {σ : 𝒜.A →+* K}
    (sites : ∀ r ∈ insert σ (range ρ), ∀ a, Lies (S ∪ (range odd)ᶜ) (r a) ∧ ∀ b, Across (range odd) (r a) (r b)) (F : Finset ι) {π : ℕ → ι → K}
    (on : ∀ k i, Lies S (π k i)) (comm : ∀ k a i, π k i * ρ i a = σ a * π k i) (n : ℕ) [NeZero n] :
    Nonempty (Lifted σ (fun P => N.chi (ch P * ν) / ε ν) fun P k => k ≤ n ∧ Parts (N.sec (P + B)) F π k) := by
  classical
  obtain ⟨hσ, hρ⟩ := forall_mem_insert.1 sites
  rw [forall_mem_range] at hρ
  obtain ⟨m, o⟩ := exists_spare K c
  obtain ⟨u, Q, idem, size, full, -⟩ := Mx.exists_full K (Fin n) (0 : K)
  have cσ (x a) := commute_spare (o x) (hσ a).1
  let N' := N.scale (fun a => (o a).mono fun _ => And.right) ((o u).mono sdiff_subset) l idem fun i a => commute_spare (o u) (hρ i a).1
  obtain ⟨X⟩ := nonempty_extension fun W ψ => (h.step N' σ F aug box pos (fun i a => (hρ i a).2) W ψ).some
  let m' := m.codRestrict (across (range σ) (range odd)) fun x => forall_mem_range.2 fun a => across_of_lies ((o x).mono sdiff_subset) (cσ x a)
  let σ' := σ.codRestrict (across (range σ) (range odd)) fun a => forall_mem_range.2 (hσ a).2
  let φ := (X.T home).comp m'
  let place {P k} (p : IsPolytope P) (g : k ≤ n ∧ Parts (N.sec (P + B)) F π k) (x : K) (e : ∀ l : Fin n, l < k → Q.proj l * x = Q.proj l) : Place N' σ F B := {
    P
    π := m x • fun i => ∑ l, m (Q.inj l) * π l i
    polytope := p
    lies i := lies_mul ((o _).mono sdiff_subset) (lies_sum fun _ _ => lies_mul ((o _).mono sdiff_subset) ((on ..).mono l))
    comm a i := by simp [Finset.sum_mul, Finset.mul_sum, mul_assoc, comm, (cσ _ a).left_comm]
    inj := by
      rintro _ ⟨ξ, n', rfl⟩ z
      refine g.2 _ (N.smul_mem (p.add box) ((o u).mono fun _ => And.right) ξ n') fun l lt => ?_
      have k (y) : m (Q.proj ⟨l, by omega⟩) * (m x * y) = m (Q.proj ⟨l, by omega⟩) * y := by rw [← mul_assoc, ← map_mul, e _ lt]
      refine .trans ?_ (mul_eq_zero_of_right (m (Q.proj ⟨l, by omega⟩)) z)
      rw [Finset.mul_sum]; congr! 1 with i
      simp only [Pi.smul_apply, smul_eq_mul, DistribSMul.toLinearMap_apply, mul_assoc, k]
      simp [← mul_assoc, Finset.mul_sum, ← map_mul, Q.proj_mul_inj, apply_ite m]
      rw [(commute_spare (o u) ((on l i).mono subset_union_left)).eq, mul_assoc (π l i) _ (m u), ← map_mul, idem] }
  obtain ⟨Z, hZ, site⟩ : ∃ Z : (Val U → ℝ) → X.K', (∀ {P k} p g, Z P = X.e home (some (@place P k p g 1 (by simp)))) ∧ ∀ P, Lies {home} (QuaternionForms.img (Z P)) :=
    ⟨fun P => X.e home (if g : IsPolytope P ∧ n ≤ n ∧ Parts (N.sec (P + B)) F π n then some (place g.1 g.2 1 (by simp)) else none),
      fun p g => congrArg _ (dite_eq_left ⟨p, le_rfl, fun ξ a b => g.2 ξ a fun l c => b l (by omega)⟩), fun _ => X.lies_e ..⟩
  let W := (Q.map φ).swap
  have ww : W * W = 1 := (full.map φ).swap_swap
  have w (i k) : W i k = φ (Q.inj k * Q.proj i) := (map_mul φ ..).symm
  let f := LinearMap.funLeft X.K'ᵐᵒᵖ X.K' (Fin.ofNat n)
  have onto : Function.Surjective (Fin.ofNat n) := fun i => ⟨i, by simp⟩
  refine ⟨X.K', X.j, (X.T home).comp σ', ⟨fun a => X.const _ (σ' a), fun {g} a b k e => ?_, fun a _ => X.lies _ (σ' a), fun u v => ?_⟩,
    fun P => (Mx.spread W (QuaternionForms.img (Z P))).map f, fun P => .map _ (by simp [Mx.spread_img]), ?_, ?_, fun p g => ?_, ?_, fun {P P' k} p q r g => ?_⟩
  · exact (X.smul home (σ' a) (σ' b) e.symm (forall_mem_range.2 k) fun _ _ => rfl).trans (congrArg (X.T · _) (k _))
  · refine .trans ?_ (X.rk (odd <| u ·) (σ' <| v ·))
    congr 2; ext i k
    exact (X.smul (g := 1) home (σ' _) (σ' _) (one_smul ..).symm (fun _ _ => rfl) fun t n =>
      Equiv.swap_apply_of_ne_of_ne (fun e => n ⟨_, e.symm⟩) fun e => n ⟨_, e.symm⟩).trans (congrArg (X.T · _) (Equiv.swap_apply_left ..))
  · rintro P g k _ ⟨x, a, rfl⟩
    refine ⟨g • x, (Mx.mem_spread ww).2 fun i => ?_, rfl⟩
    have fix (y) : g • φ y = φ y := (X.lies home (m' y) (S := ∅) ((o y).mono fun _ h => .inl h.1)).fixed (by simpa using k)
    simpa [(site P).fixed k, Matrix.mulVec, dotProduct, Finset.smul_sum, w, fix] using (RIdeal.smul_mem_copy (g := g)).2 ((Mx.mem_spread ww).1 a i)
  · rintro P k p g _ ⟨_, ⟨z, a, rfl⟩, rfl⟩ zero
    let x := ∑ i : Fin n with i.1 < k, Q.inj i * Q.proj i
    have := X.rule home (x := m' x) (.iso (place p g 1 (by simp)) (place p g x fun l lt => by simp [x, Finset.mul_sum, ← mul_assoc, Q.proj_mul_inj, lt])
      ((o x).mono sdiff_subset) rfl (by simp [place]; rfl))
    rw [norm_eq_zero.1 (X.norm_e home none), img_zero, sup_bot_eq] at this
    suffices z = 0 by simp [this]
    refine funext fun l => eq_zero_of_norm ((norm_eq_of_img this).trans (by simp [X.norm_e, place])) (hZ p g ▸ a l trivial) ?_
    change φ x * _ = 0
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i lt => .trans ?_ (mul_eq_zero_of_right (φ (Q.inj i * Q.proj l)) (zero i (by simpa using lt)))
    change _ = _ * ∑ l, W (Fin.ofNat n i) l * z l
    simp only [Finset.mul_sum, w, ← mul_assoc, ← map_mul φ]
    rw [Fintype.sum_eq_single l fun k e => by simp [-map_mul, mul_assoc (Q.inj i) (Q.proj l), Q.proj_mul_inj, e.symm]]
    simp [-map_mul, mul_assoc (Q.inj i) (Q.proj l)]
  · rw [← Submodule.map_bot f, Rk.map_eq (LinearMap.funLeft_injective_of_surjective _ _ _ onto), Mx.gauge_spread_bot ww, ENNReal.toReal_mul, Rk_img,
      ENNReal.toReal_ofReal (by simp), hZ p g]
    simp [X.norm_e, place, N', size, mul_div_assoc, NeZero.ne n]
  · rintro D P P' k k' a _ d p q le g g' sec ⟨_, ⟨z, b, rfl⟩, rfl⟩
    have := X.rule home (x := σ' a) (.act (place p g 1 (by simp)) (place q g' 1 (by simp)) rfl d sec le)
    rw [← hZ p g, ← hZ q g', sup_eq_right, ← smul_img] at this
    refine ⟨_, ⟨X.T home (σ' a) • z, fun i _ => this (RIdeal.mul_mem_smul _ (b i trivial)), rfl⟩, funext fun i => ?_⟩
    change ∑ l, W _ l * (_ * z l) = _ * ∑ l, W _ l * z l
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => (w .. ▸ (show Commute (m' _) (σ' a) from Subtype.ext (cσ ..)).map (X.T home) : Commute (W _ l) _).left_comm _
  have le {T} (t : IsPolytope T) (l : T ≤ P ⊔ P') : k ≤ n ∧ Parts (N.sec (T + B)) F π k :=
    g.imp_right fun h ξ m => h ξ (N.exact.mono (t.add box) ((p.sup q).add box) (by gcongr) m)
  have := X.rule home (x := 1) (.square (place p (le p le_sup_left) 1 (by simp)) (place q (le q le_sup_right) 1 (by simp)) (place r (le r inf_le_sup) 1 (by simp))
    (place (p.sup q) g 1 (by simp)) rfl rfl rfl rfl rfl)
  rw [← hZ p (le p le_sup_left), ← hZ q (le q le_sup_right), ← hZ (p.sup q) g, map_one, one_mul] at this
  rw [← this, Mx.spread_sup, Submodule.map_sup]

end Grand.Lift
