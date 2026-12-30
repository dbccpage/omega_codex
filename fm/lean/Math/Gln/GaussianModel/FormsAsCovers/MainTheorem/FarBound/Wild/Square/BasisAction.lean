import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeFreeModules

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Diagonal Diagonal.Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P P' F : Type} [Divisors P] [Divisors P'] [OpField F] {d d' n b : ℕ} {X : Model P d} {X' : Model P' d'} {D : P → ℝ} {E : P' → ℝ} {ε s : ℝ}

def own : Set Site := even '' (even '' range even)

theorem lies_ev_ev_ev (a : F) : Lies own (ev (ev (ev a))) := lies_move even (lies_move even (lies_ev a))

theorem lies_off (a c : F) : Lies ownᶜ (ev (ev (od a) * od c)) := by
  rw [map_mul]
  refine (lying F _).mul_mem ((lies_move even (lies_move even (lies_range_odd_oddEmbedding a))).mono ?_) ((lies_move even (lies_range_odd_oddEmbedding c)).mono ?_)
  · rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩; simp [own]
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; simp [own]

theorem span_tensor_le_span_mul {K : Type} [OpField K] [Consts K F] {M N V A B : Set F} (sub : N ⊆ V) (le : B ⊆ span Kᵐᵒᵖ (tens M N)) :
    span Kᵐᵒᵖ (ev '' tens B A) ≤ span Kᵐᵒᵖ (ev '' tens (od '' V) A * ev '' (ev '' (ev '' M))) := by
  refine span_le.2 (image_subset_iff.2 fun z i => span_le.2 (image_subset_iff.2 (tens_subset.2 fun _ i c j => ?_)) (ev_mem_span (tens_subset_span le subset_span i)))
  obtain ⟨a, k, b, l, rfl⟩ := mem_tens.1 i
  refine subset_span ⟨_, ⟨_, mul_mem_tens ⟨b, sub l, rfl⟩ j, rfl⟩, ev (ev (ev a)), ⟨_, ⟨_, ⟨a, k, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  exact (commute_of_lies (lies_ev_ev_ev a) (lies_off b c)).eq.symm.trans (by simp only [map_mul, mul_assoc])

theorem exists_both (A B : Site ↪ Site) (h : ∀ a b, A a ≠ B b) : ∃ J : Site ↪ Site, (∀ t, J (even t) = A t) ∧ ∀ t, J (odd t) = B t :=
  ⟨TestsBoundedBy.halves.symm.toEmbedding.trans ⟨_, A.injective.sumElim B.injective h⟩, fun t => congrArg (Sum.elim A B) (TestsBoundedBy.halves.symm_apply_apply (.inl t)),
    fun t => congrArg (Sum.elim A B) (TestsBoundedBy.halves.symm_apply_apply (.inr t))⟩

variable (F) in
theorem exists_shuffle : ∃ J, (∀ a : F, Lies ownᶜ (ev (move J a))) ∧ ∀ a b c : F, move J (ev (ev a * od b) * od c) = ev (od a) * od (ev b * od c) := by
  obtain ⟨A, a, b⟩ := exists_both (odd.trans even) (even.trans odd) (by simp)
  have off (t u) : A t ≠ odd (odd u) ∧ even (even u) ≠ A t := by obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp [a, b]
  obtain ⟨J, c, e⟩ := exists_both A (odd.trans odd) (off · · |>.1)
  refine ⟨J, fun z => (lies_move even (lies_move J (Nominal.lies z))).mono ?_, fun x y z => ?_⟩
  · rintro _ ⟨_, ⟨t, -, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp [own, c, e, off]
  · change moveHom J _ = _
    simp only [map_mul, mul_assoc]
    change move J (move even (move even x)) * (move J (move even (move odd y)) * move J (move odd z)) = move even (move odd x) * (move odd (move even y) * move odd (move odd z))
    simp only [move_move']
    refine congr(move $(?_) x * (move $(?_) y * move $(?_) z)) <;> exact DFunLike.ext _ _ fun t => by simp [a, b, c, e]

theorem exists_spare {α β : Type} [MulAction 𝔖 α] [MulAction 𝔖 β] [Nominal α] [Nominal β] {a : α} (l : Lies ownᶜ a) (z : β) :
    ∃ γ : 𝔖, spare γ • a = a ∧ Lies ownᶜ (spare γ • z) := by
  classical
  obtain ⟨⟨S, off, cS, l⟩, T, cT, k⟩ := And.intro l.exists_countable (exists_lies z)
  have count := (cS.union cT).preimage even.injective
  obtain ⟨J, avoid⟩ := exists_avoid (count.preimage odd.injective)
  obtain ⟨γ, e⟩ := Site.exists_extend (f := fun t => if even t ∈ own then odd (J t) else t) count fun t m u i e => by
    dsimp only at e
    split_ifs at e
    exacts [J.injective (odd.injective e), (avoid ⟨t, rfl⟩ (mem_of_eq_of_mem (s := even ⁻¹' (S ∪ T)) e i)).elim,
      (avoid ⟨u, rfl⟩ (mem_of_eq_of_mem (s := even ⁻¹' (S ∪ T)) e.symm m)).elim, e]
  refine ⟨γ, l.fixed fun t m => ?_, (k.image _).mono (image_subset_iff.2 fun t m => ?_)⟩ <;> obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t
  · simp [e t (.inl m), show even t ∉ own from off m]
  · simp
  · by_cases i : even t ∈ own
    · simp [(e t (.inr m)).trans (ite_eq_left i), own]
    · simp [e t (.inr m), i]
  · simp [own]

section
variable {B : Fibration X} (S : B.Square) {κ : ℕ} {x : B.Packing n} {V C M : Set X.F}

theorem exists_off (fin : V.Finite) (lies : ∀ v ∈ V, Lies ownᶜ v) (h : ∀ v ∈ V, ∃ c : Fin n → span X.kᵐᵒᵖ x.N, S.Solves x κ (S.x v) (emb B.Ω X.F <| c ·)) :
    ∃ (y : B.Packing n) (γ : 𝔖) (C : Set X.F), (∀ j, ‖y.e j‖ = ‖x.e j‖) ∧ ‖y.y‖ = ‖x.y‖ ∧ C.Finite ∧ C ⊆ span X.kᵐᵒᵖ ((γ • ·) '' (emb B.Ω X.F '' x.N)) ∧
      (∀ c ∈ C, Lies ownᶜ c) ∧ ∀ v ∈ V, ∃ c, (∀ j, c j ∈ C) ∧ S.Solves y κ (S.x v) c := by
  have := fin.to_subtype
  choose c h using fun v : V => h v v.2
  obtain ⟨γ, fix, off⟩ := exists_spare (lies_pi.2 fun v : V => lies v v.2) fun p : V × Fin n => emb B.Ω X.F (c p.1 p.2)
  refine ⟨⟨(spare γ • x.u ·), (spare γ • x.e ·), γ • x.y, ∅⟩, spare γ, _, by simp, by simp, finite_range fun p : V × Fin n => spare γ • emb B.Ω X.F (c p.1 p.2),
    range_subset_iff.2 fun p => copy_mem_span _ (map_mem_span (.id X.k) (emb B.Ω X.F).toRingHom.toAddMonoidHom (by simp [B.tower]) (c p.1 p.2).2),
    forall_mem_range.2 off.apply, fun v m => ⟨_, fun j => ⟨(⟨v, m⟩, j), rfl⟩, ?_⟩⟩
  have := map_dvd (MulSemiringAction.toRingHom 𝔖 S.G (spare γ)) (h ⟨v, m⟩)
  simpa only [Fibration.Square.Solves, MulSemiringAction.toRingHom_apply, smul_mul', smul_sub, Finset.smul_sum, (spare_smul γ _).1, ← map_smul S.x, ← map_smul S.y,
    ← map_smul (emb X.k X.F), show spare γ • v = v from congrFun fix ⟨v, m⟩, show spare γ • cut X.k X.F κ = cut X.k X.F κ from (spare_smul γ _).2] using this

theorem solves_mul (lies : ∀ v ∈ V, ∃ c, (∀ j, c j ∈ C) ∧ S.Solves x κ (S.x v) c) (base : M ⊆ range (emb B.L X.F)) {w} (m : w ∈ span X.kᵐᵒᵖ (V * M)) :
    ∃ c, (∀ j, c j ∈ span X.kᵐᵒᵖ (C * M)) ∧ S.Solves x κ (S.x w) c := by
  have mul {v c a} (e : S.x a = S.y a) (h : S.Solves x κ (S.x v) c) : S.Solves x κ (S.x (v * a)) (c · * a) := by
    simpa only [Fibration.Square.Solves, mul_assoc, sub_mul, Finset.sum_mul, map_mul, e] using Dvd.dvd.mul_right h (S.y a)
  refine Submodule.span_induction ?_ ⟨0, by simp [Fibration.Square.Solves]⟩ (fun _ _ _ _ ⟨c, a, i⟩ ⟨e, b, j⟩ => ⟨c + e, fun j => add_mem (a j) (b j), ?_⟩)
    (fun t _ _ ⟨c, m, h⟩ => ⟨_, fun j => Submodule.smul_mem _ t (m j), mul (S.x_emb t.unop) h⟩) m
  · rintro _ ⟨v, i, a, k, rfl⟩
    obtain ⟨⟨c, m, h⟩, a, rfl⟩ := And.intro (lies v i) (base k)
    exact ⟨_, fun j => subset_span (mul_mem_mul (m j) k), mul (S.agree a) h⟩
  · simpa only [Fibration.Square.Solves, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib, add_sub_add_comm] using dvd_add i j

end

section
variable {B : Fibration X} (Z : B.Seed) (S : B.Square)

def gens (A : I → Set X.F) : Set (Z.AmbientModule₂ S) := (fun z => Z.vec S (S.x <| Free.rest <| z ·)) '' {z : I → X.F | ∀ q, z q ∈ span X.kᵐᵒᵖ (ev '' A q)}

theorem exists_terms {A v} (β : ℕ × ℕ → X.F) : v ∈ gens Z S A →
    ∃ w : I → X.F, (∀ q, w q ∈ span X.kᵐᵒᵖ (ev '' tens {β (outer q)} (A q))) ∧ Z.vec S (S.x <| w ·) = twice S.x (mk₂ β) • v := by
  rintro ⟨z, m, rfl⟩
  refine ⟨fun q => ev (ev (β (outer q))) * Free.rest (z q), fun q => Submodule.span_mono ?_ (mul_mem_span _ (Free.rest_mem (m q))), by simp [twice_mk, Z.smul_vec]⟩
  rintro _ ⟨_, ⟨_, ⟨b, j, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, mul_mem_tens rfl j, by rw [map_mul, (Free.rest_spec b 0).1]⟩

end

namespace Half

variable {π : (P → ℝ) →ₗ[ℝ] P' → ℝ} (h : Half X X' π) (Z : h.B.Seed)

local notation "Φ" => UltraPower X'.F tripleUltrafilter
local notation "𝕂" => UltraPower X'.k tripleUltrafilter

theorem span_subset {N : Set X'.F} (l : N ⊆ range (emb h.B.L (moved X X' h.change).F)) : (span X'.kᵐᵒᵖ N : Set X'.F) ⊆ range (emb h.B.L (moved X X' h.change).F) :=
  let L : Subring X'.F := (emb h.B.L (moved X X' h.change).F).toRingHom.range
  span_le (p := ⟨L.toAddSubmonoid, fun (c : X'.kᵐᵒᵖ) _ m => L.mul_mem m (h.B.ground_le ⟨c.unop, rfl⟩)⟩) |>.2 l

theorem exists_free {κ : I → ℕ} {V : I → Set (moved X X' h.change).F} (pos : ∀ q, 0 < κ q) (fin : ∀ q, (V q).Finite) (lies : ∀ q, ∀ v ∈ V q, Lies ownᶜ (ev v))
    (bound : ∀ η > 0, ∀ W ∈ h.B.chart.variety.sections ((b : ℝ) • h.B.cube), ∀ᶠ q in tripleUltrafilter, h.B.Bounded W η (s * κ q) (V q)) :
    ∃ (n : ℕ) (u : Fin n → _) (e : Fin n → 𝕂), ∑ j, ‖e j‖ ≤ s ∧
      Ambient.of (moved X X' h.change).F tripleUltrafilter κ (h.square.x '' V ·) ≤ span _ (range fun j => op (emb 𝕂 Φ (e j)) • u j) ∧
      ∀ ⦃E M⦄ ⦃w : I → X'.F⦄, Tendsto M tripleUltrafilter (X'.systems E) →
        (∀ᶠ q in tripleUltrafilter, M q ⊆ range (emb h.B.L (moved X X' h.change).F) ∧ (∀ a ∈ M q, Lies own a) ∧ w q ∈ span X'.kᵐᵒᵖ (ev '' V q * M q)) →
        ∃ c : Fin n → Φ, (∀ j, c j ∈ within X' (range (emb h.B.L (moved X X' h.change).F)) ((b : ℝ) • π h.B.Z + E)) ∧ h.square.vec κ (h.square.x <| w ·) = ∑ j, op (emb 𝕂 Φ (e j) * c j) • u j := by
  obtain ⟨n, n0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop s)).exists
  have : Nonempty (h.B.Packing n) := ⟨0, 0, 0, ∅⟩
  obtain ⟨x, k⟩ := exists_diagonal_choice_eventually (p := fun k q (x : h.B.Packing n × Set X'.F) => (‖x.1.y‖ ≤ 1 / (k + 1) ∧ X'.IsSystem (1 / (k + 1)) ((b : ℝ) • π h.B.Z) x.2 ∧
      x.2 ⊆ range (emb h.B.L (moved X X' h.change).F)) ∧
      ∑ j, ‖x.1.e j‖ ≤ s ∧ (∀ c ∈ x.2, Lies ownᶜ c) ∧ ∀ v ∈ ev '' V q, ∃ c, (∀ j, c j ∈ x.2) ∧ h.square.Solves x.1 (κ q) (h.square.x v) c) fun j => by
    obtain ⟨U, m, k⟩ := h.square.exists_packing (h.base b (eventually_isSystem _ (Nat.one_div_pos_of_nat (n := j)))) n0 large
    filter_upwards [bound _ (Nat.one_div_pos_of_nat (n := j)) U m] with q bound
    obtain ⟨x, sum, small, sys, k⟩ := k (pos q) bound
    obtain ⟨y, γ, C, e, same, f, sub, k⟩ := exists_off h.square ((fin q).image ev) (forall_mem_image.2 (lies q)) fun v m => k v (subset_span m)
    exact ⟨(y, C), fun _ l => ⟨⟨(same.trans_le small).trans (Nat.one_div_le_one_div l), ((IsSystem.copy (X := X') sys γ).of_span f sub).mono (Nat.one_div_le_one_div l),
      sub.trans (h.span_subset (by rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩; exact h.B.le ⟨γ • a, map_smul ..⟩))⟩,
      by simpa only [e], k⟩⟩
  have small : Tendsto (fun q => ‖(x q).1.y‖) tripleUltrafilter (𝓝 0) := Metric.tendsto_nhds.2 fun ε p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k j).mono fun _ h => by simpa using h.1.1.trans_lt l
  refine ⟨n, fun j => h.square.vec κ fun q => h.square.x ((x q).1.u j), fun j => .mk tripleUltrafilter (x · |>.1.e j),
    le_of_tendsto (tendsto_finsetSum _ fun _ _ => UltraPower.tendsto_rank ..) ((k 0).mono fun _ h => h.2.1), fun v i => ?_, fun E M w lim mem => ?_⟩
  · obtain ⟨z, m, rfl⟩ := h.square.mem_of.1 i
    obtain ⟨c, e⟩ := ((k 0).mono fun q k => h.square.exists_solves (x := (x q).1) (κ := κ q) (forall_mem_image.2 (forall_mem_image.2 fun v i =>
      let ⟨_, d⟩ := k.2.2.2 _ ⟨v, i, rfl⟩; ⟨_, map_ev h.square.x v ▸ d.2⟩)) (m q)).choice
    rw [h.square.vec_of_solves small e]
    exact Submodule.sum_mem _ fun j _ => by rw [MulOpposite.op_mul, mul_smul]; exact Submodule.smul_mem _ _ (subset_span ⟨j, rfl⟩)
  obtain ⟨c, e⟩ := (((k 0).and mem).mono fun q k => solves_mul h.square k.1.2.2.2 k.2.1 k.2.2.2).choice
  refine ⟨_, fun j => ⟨(c · j), ⟨tendsto_systems.2 fun ε p => ?_, (((k 0).and mem).and e).mono fun q ⟨⟨k, mem⟩, e⟩ =>
    h.span_subset (mul_subset_iff.2 fun _ a _ b => (emb h.B.L (moved X X' h.change).F).toRingHom.range.mul_mem (k.1.2.2 a) (mem.1 b)) (e.1 j)⟩, rfl⟩,
    h.square.vec_of_solves small (e.mono fun _ => And.right)⟩
  obtain ⟨i, l⟩ := exists_nat_one_div_lt (half_pos p)
  filter_upwards [k i, tendsto_systems.1 lim _ (half_pos p), mem, e] with q k sys mem e
  exact ((k.1.2.1.mul sys fun a i b j => .symm ⟨own, mem.2.1 b j, k.2.2.1 a i⟩).of_span (finite_singleton _) (singleton_subset_iff.2 (e.1 j))).mono (by linarith)

variable {R N : ℕ × ℕ → Set X'.F}

def part (R N : ℕ × ℕ → Set X'.F) (E : P' → ℝ) : Set (Z.AmbientModule₂ h.square) :=
  image2 (twice h.square.x · • ·) (mixed X' (range (emb h.B.L (moved X X' h.change).F)) N E) (gens Z h.square (Z.times R))

theorem exists_mem_span_tensor_mul {v} : v ∈ h.part Z R N E → ∃ (w : I → X'.F) (M : _), Z.vec h.square (h.square.x <| w ·) = v ∧ Tendsto M tripleUltrafilter (X'.systems E) ∧ ∀ᶠ q in tripleUltrafilter,
    M q ⊆ range (emb h.B.L (moved X X' h.change).F) ∧ (∀ a ∈ M q, Lies own a) ∧ w q ∈ span X'.kᵐᵒᵖ (ev '' tens (od '' N (outer q)) (Z.times R q) * M q) := by
  rintro ⟨_, ⟨β, ⟨M, lim, mem⟩, rfl⟩, v, i, rfl⟩
  obtain ⟨w, m, e⟩ := exists_terms Z h.square β i
  refine ⟨w, _, e, systems_move (systems_move (systems_move (lim.comp tendsto_outer) even) even) even, (tendsto_outer.eventually mem).mono fun q mem =>
    ⟨?_, by rintro _ ⟨_, ⟨_, ⟨a, -, rfl⟩, rfl⟩, rfl⟩; exact lies_ev_ev_ev a, span_tensor_le_span_mul (F := X'.F) le_rfl (singleton_subset_iff.2 mem.2) (m q)⟩⟩
  rintro _ ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨a, rfl⟩ := mem.1 i
  exact ⟨ev (ev (ev a)), by simp only [map_ev]; rfl⟩

theorem exists_mixed (cv : IsConvex D) (p : 0 < ε) : ∃ b : ℕ, ∀ ⦃R N : ℕ × ℕ → Set X'.F⦄, Tendsto (fun i => tens (N i) (R i)) iteratedPairUltrafilter ((moved X X' h.change).systems D) →
    ∀ W : Submodule Φᵐᵒᵖ (Z.AmbientModule₂ h.square), ∃ (n : ℕ) (u : Fin n → Z.AmbientModule₂ h.square) (e : Fin n → 𝕂), .ofReal (∑ j, ‖e j‖) ≤ Rk W ⊥ + .ofReal ε ∧
      ∀ E, ∀ v ∈ h.part Z R N E, v ∈ W → ∃ c : Fin n → Φ, (∀ j, c j ∈ within X' (range (emb h.B.L (moved X X' h.change).F)) ((b : ℝ) • π h.B.Z + E)) ∧ v = ∑ j, op (emb 𝕂 Φ (e j) * c j) • u j := by
  obtain ⟨⟨b, s, δ, δ0, sharp⟩, J, off, shuffle⟩ := And.intro (Z.sharp cv p) (exists_shuffle X'.F)
  refine ⟨b, fun R N lim W₀ => ?_⟩
  have (C : Pads X'.k h.B.V) (D) : (C.sections D).IsCountablyGenerated := inferInstance
  obtain ⟨W, basis⟩ := @exists_antitone_basis _ _ (this h.B.chart.variety.toPads ((b : ℝ) • h.B.cube))
  obtain ⟨V, k⟩ := exists_diagonal_choice_eventually (p := fun k q (V : Finset X'.F) => tens (N (outer q)) (R (outer q)) ⊆ V ∧
    h.B.Bounded (W k) (1 / (k + 1)) (s * Z.κ q.2.2) (tens V (Z.A q.2.2)) ∧ ¬HasFewFunctions h.B.L δ ((s - ε) * Z.κ q.2.2) (tens V (Z.A q.2.2))) fun j =>
    eventually_outer.2 ((lim.eventually (sharp _ (Nat.one_div_pos_of_nat (n := j)))).mono fun i h => (h _ (basis.mem j)).mono fun m ⟨N, sub, f, b, no⟩ =>
      ⟨f.toFinset, fun k l => by rw [f.coe_toFinset]; exact ⟨sub, b.under (.of_subset le_rfl) ((zero_add _).trans_le (Nat.one_div_le_one_div l)) (basis.2 l), no⟩⟩)
  have fin (q : I) := finite_tens (V q).finite_toSet (Z.finite q.2.2)
  have bound (η : ℝ) (z : η > 0) (U) (m : U ∈ h.B.chart.variety.sections ((b : ℝ) • h.B.cube)) :
      ∀ᶠ q in tripleUltrafilter, h.B.Bounded U η (s * Z.κ q.2.2) (move J '' tens (V q : Set X'.F) (Z.A q.2.2)) :=
    let ⟨j, l, sub⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).and (basis.eventually_subset m)).exists
    (k j).mono fun q h => h.2.1.under (.move J (fin q)) ((zero_add _).trans_le l) sub
  obtain ⟨n, u, e, sum, le, coef⟩ := h.exists_free (Z.pos ·.2.2) (fin · |>.image _) (fun _ => forall_mem_image.2 fun _ _ => off _) bound
  have low := (h.square.le_Rk (Z.pos ·.2.2) (fin · |>.image _) (h.square.dimLe (Z.pos ·.2.2) fun η z => (bound η z _ univ_mem).mono fun _ => Fibration.Bounded.hasFewFunctions_of_bounded) δ0
    ((k 0).mono fun q k few => k.2.2 (few.of (.under_move_image J (fin q))))).trans (Rk.mono_left le)
  obtain ⟨v, a, sum, same⟩ := exists_sharp («Φ» := Φ) u e (δ := .ofReal ε) (by grw [sum, ← low, ← ENNReal.ofReal_add_le, sub_add_cancel]) W₀
  refine ⟨n, v, a, sum, fun E x m i => ?_⟩
  obtain ⟨w, M, rfl, lim, mem⟩ := h.exists_mem_span_tensor_mul Z m
  obtain ⟨c, wide, eq⟩ := coef (w := w) lim <| (mem.and (k 0)).mono fun q ⟨mem, k⟩ => ⟨mem.1, mem.2.1, Submodule.span_mono (mul_subset_mul_right (image_mono
    (tens_subset.2 (forall_mem_image.2 fun a i _ m => by
      obtain ⟨b, j, c, l, rfl⟩ := mem_tens.1 m; exact ⟨_, mul_mem_tens (k.1 (mul_mem_tens i j)) l, shuffle a b c⟩)))) mem.2.2⟩
  exact ⟨c, wide, eq.trans (same c (eq ▸ i))⟩

theorem part_subset : h.part Z R N E ⊆ Z.lim h.square fun q => tens (od '' N (outer q)) (Z.times R q) := fun _ m => by
  obtain ⟨w, M, rfl, -, mem⟩ := h.exists_mem_span_tensor_mul Z m
  obtain ⟨z, e⟩ := (Filter.skolem (α := fun q => span h.B.Lᵐᵒᵖ (ev '' tens (F := (moved X X' h.change).F) (od '' N (outer q)) (Z.times R q))) (P := fun q z => z.1 = w q)).1
    (mem.mono fun q k => ⟨⟨w q, span_le.2 (mul_subset_iff.2 fun x i _ m => let ⟨a, e⟩ := k.1 m; e ▸ Submodule.smul_mem _ (op a) (subset_span i))
      (span_tower h.B.ground_le k.2.2)⟩, rfl⟩)
  exact h.square.mem_of.2 ⟨fun q => h.square.x (z q), fun q => by simpa only [image_image, map_ev] using h.square.mem_span (z q).2,
    h.square.vec_eq (y := 0) (by simp) (e.mono fun _ e => by simp [e])⟩

end Half

end FormsAsCovers.Summit.Far.Halves
