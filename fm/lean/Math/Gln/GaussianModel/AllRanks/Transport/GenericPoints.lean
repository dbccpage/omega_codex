import Gln.GaussianModel.AllRanks.Transport.FieldExtension
import Gln.GaussianModel.AllRanks.Transport.Matching

noncomputable section
namespace Grand.Transport
open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub
open Variety (Consts excess IsAmbient ev late)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Rk)
open scoped Pointwise

attribute [local irreducible] spread

section
variable {L : Lin} [Tensor L] [Complete L] [Products L] {Φ : Type} {T : Set Site} {n : ℕ}

theorem exists_generator [NeZero n] {U : Set Φ} (cU : U.Countable) (ρ : Φ → Op L) (cT : T.Countable) (g : Fin n → Laurent.Sym) (fix : ∀ k, ∀ t ∈ T, g k t = t) :
    ∃ G : L.Sub Unit, On Tᶜ G ∧ n * rk G ≤ 1 ∧ n * rk (spread (fun f _ => ρ f) U G) = rk (spread (fun f k => g k • ρ f) U (consts L (Fin n))) := by
  obtain ⟨x, sub⟩ := Set.countable_iff_exists_subset_range.1 (cU.image ρ)
  choose θ unit lies eq using fun k => OpField.swaps (g k)⁻¹ T (g k • x ·) cT fun t m => by rw [Equiv.Perm.inv_eq_iff_eq, fix k t m]
  obtain ⟨A, cA, oA⟩ := exists_lies (x, θ)
  rw [lies_prod] at oA
  have oρ f (m : f ∈ U) : Lies A (ρ f) := (sub ⟨f, m, rfl⟩).elim fun k e => e ▸ oA.1.apply k
  obtain ⟨E, mul, rank, off⟩ : ∃ E : Fin n → Fin n → Op L, (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ‖E 0 0‖ = (n : ℝ)⁻¹ ∧ ∀ i, Lies (A ∪ T)ᶜ (E i 0) := by
    obtain ⟨E, mul, -, rank⟩ := exists_matrix_units (Op L) (Fin n)
    obtain ⟨g, -, o⟩ := exists_off (Set.finite_range (E · 0)) Set.finite_empty (cA.union cT) (by simp)
    exact ⟨(g • E · ·), by simp [← smul_mul', mul], by simp [rank], fun i => o _ ⟨i, rfl⟩⟩
  obtain ⟨u, val, ou⟩ : ∃ u : L.Map (Fin n) Unit, (∀ y, u y = fun _ => ∑ k, E k 0 (y k)) ∧ On Tᶜ u.graph :=
    ⟨(Lin.Map.ofMat (.of fun y _ => ∑ k, y k)).comp (diag (E · 0)), by simp, by
      rw [Lin.Map.graph_comp, Lin.Map.graph_ofMat]; exact (On Tᶜ).relComp (by simp) (on_diag fun i => (off i).mono (by simp))⟩
  have pack {Z} (o : On A Z) : n * rk (u.image Z) = rk Z := by
    have : u.ker = (E 0 0).ker.pow _ := by
      ext y; simp only [Lin.Map.mem_preimage, val, mem_bot, funext_iff, mem_pow, Op.mem_ker]
      exact ⟨fun h k => by simpa [← Op.mul_apply, mul, DFunLike.ite_apply] using congrArg (E 0 k) (h ()),
        fun h _ => Finset.sum_eq_zero fun k _ => by simpa [← Op.mul_apply, mul] using congrArg (E k 0) (h k)⟩
    have k := Op.lies_iff.1 ((off 0).mono (T := Aᶜ) (by simp))
    rw [u.rk_image, this, exc_pow_eq_rk_mul_one_sub (On.indep_compl o (by rw [Op.ker]; in_class)), Op.rk_ker, rank, sub_sub_cancel, mul_comm, inv_mul_cancel_right₀ (NeZero.ne _)]
  have oG {A} (h : ∀ k, Lies A (θ k)) : On A ((diag θ).image (consts L (Fin n))) := (On A).relImage (on_diag h) (by rw [consts]; in_class)
  refine ⟨u.image ((diag θ).image (consts L _)), (On Tᶜ).relImage ou (oG lies), ?_, ?_⟩
  · rw [pack (oG oA.2.apply)]; exact (Lin.Map.rk_image_le ..).trans ((rk_map_le ..).trans (rk_le_one _))
  rw [← image_spread (ρ := fun f _ => ρ f) u, pack (on_spread (fun f m _ => oρ f m) (oG oA.2.apply)), ← image_spread (ρ := fun f k => g k • ρ f)]
  · exact Lin.Map.rk_image_eq _ _ fun y z e => funext fun k => (Op.isUnit_iff_bijective.1 (unit k)).1 (congrFun e k)
  · exact fun f m y => (sub ⟨f, m, rfl⟩).elim fun i e => funext fun k => by simpa [e] using congr($(eq k i) (y k))
  · intro f m y
    simp only [val, map_sum, ← Op.mul_apply, fun k => ((oρ f m).apart (off k) (disjoint_compl_right.mono_left Set.subset_union_left)).commute.eq]

theorem Space.exists_generator {K F : Type} [OpField K] [OpField F] [Consts K F] {s} (𝒢 : Space K F L s) [NeZero n] {N : Set F} (f : N.Finite) (d) {A : Set Site}
    (cA : A.Countable) (g : Fin n → Laurent.Sym) (fix : ∀ k t, g k (even t) = even t) : ∃ G : L.Sub Unit, On (𝒢.S ∪ Set.range odd \ A) G ∧ n * rk G ≤ 1 ∧
      n * rk (spread (fun t _ => 𝒢.ρ t.f * 𝒢.c (mono t.l)) (pol N s d) G) = rk (spread (fun t k => g k • (𝒢.ρ t.f * 𝒢.c (mono t.l))) (pol N s d) (consts L (Fin n))) := by
  obtain ⟨T, cT, oT⟩ := exists_sites f
  obtain ⟨G, o, a, b⟩ := Transport.exists_generator (finite_pol (s := s) (d := d) f).countable (fun t => 𝒢.ρ t.f * 𝒢.c (mono t.l)) (cT.image even) g
    fun k => Set.forall_mem_image.2 fun t _ => fix k t
  obtain ⟨B, sub, cB, o⟩ := On.exists_countable o
  obtain ⟨h, fix, into⟩ := exists_perm_into (O := Set.range odd \ A) (𝒢.ambient.countable.union (cT.image even)) cB fun c => odd_large (c.of_sdiff cA)
  refine ⟨perm h G, On.mono (On.image o h) (Set.image_subset_iff.2 fun t m => ?_), by simpa, ?_⟩
  · by_cases k : t ∈ 𝒢.S
    exacts [.inl ((fix t (.inl k)).symm ▸ k), .inr (into ⟨t, ⟨m, not_or.2 ⟨k, sub m⟩⟩, rfl⟩).1]
  rw [← b, ← (perm h).rk_eq (spread _ _ G), perm_spread]; congr 2
  exact spread_congr fun t m _ => by rw [smul_mul', (𝒢.ambient.lies (oT _ m.1)).fixed fix, (𝒢.lies_c _).fixed fun t m => fix t (.inl m)]
end

variable {K F R Ω : Type} [OpField K] [OpField F] [OpField R] [OpField Ω] [Consts K F] {S : Set Site} {s : ℕ}

theorem lies_rat (k : ℚ →+* R) (q) : Lies S (k q) := .of_fixed fun g => congr($(Subsingleton.elim ((MulSemiringAction.toRingHom _ _ g).comp k) k) q)

theorem polynomial_mem {R : Type} [Ring R] (c : MvPolynomial (Fin s) ℚ →+* R) (C : Subring R) (a : ∀ q, c (.C q) ∈ C) (b : ∀ i, c (.X i) ∈ C) (q) : c q ∈ C :=
  MvPolynomial.induction_on (motive := (· ∈ C.comap c)) q a (fun _ _ => add_mem) fun _ i h => mul_mem h (b i)

theorem commute_polynomial (c : MvPolynomial (Fin s) ℚ →+* R) {z} (h : ∀ i, Commute z (c (.X i))) (q) : Commute z (c q) :=
  polynomial_mem c (.centralizer {z}) (fun q z _ => ((Nominal.lies z).apart (lies_rat (S := ∅) (c.comp MvPolynomial.C) q) (by simp)).commute) (fun i _ e => e ▸ h i) q z rfl

theorem rankAt_eq (p : ℕ → F →ₒ Ω) {n : ℕ} {V : Set F} (f : V.Finite) (B : Finset (Fin n)) :
    rankAt (fun f (k : Fin n) => toOp Ω (p k (ev f))) V B = Variety.rankAt p (B.map Fin.valEmbedding) (ev '' V) := by
  have : (consts (lin Ω) (Fin n)).map (.pull (Subtype.val : B → _)) = consts _ _ := by ext; simp [consts]
  rw [rankAt, map_spread, this, ← toReal_Rk_mod, consts, mod_spread f, Variety.rankAt, Variety.values,
    ← Rk.map_eq (LinearMap.funLeft_injective_of_surjective Ωᵐᵒᵖ Ω _ (B.equivMap Fin.valEmbedding).surjective)]
  simp only [Submodule.map_span, Set.image_image, Submodule.map_bot, ofOp_toOp]; rfl

theorem excess_ev {V : Set F} (f : V.Finite) (Λ) : excess K Λ (ev '' V) ∅ = excess K Λ V ∅ :=
  (exists_move_on even f).elim fun g h => congr(excess K Λ $(Set.image_congr h) ∅).trans (excess_smul g Λ)

theorem exists_space [Variety.HasPoints K F] {j : K →ₒ R} {ρ : F →+* R} (amb : IsAmbient j ρ S) (c : MvPolynomial (Fin s) ℚ →+* R) (lies : ∀ i, Lies S (c (.X i))) (com : ∀ f i, Commute (ρ f) (c (.X i))) :
    ∃ (Ω : Type) (_ : OpField Ω) (i : R →ₒ Ω) (𝒢 : Space K F (lin Ω) s), 𝒢.S = S ∧ (∀ f, 𝒢.ρ f = toOp Ω (i (ρ f))) ∧ ∀ q, 𝒢.c q = toOp Ω (i (c q)) := by
  obtain ⟨Ω, _, i, p, gen, ker⟩ := Variety.exists_generic_over F j
  let φ := (toOp Ω).comp i
  refine ⟨Ω, _, i, {
    j := φ.comp j, ρ := φ.toRingHom.comp ρ, S, c := φ.toRingHom.comp c, p k := ((toOp Ω).comp (p k)).toRingHom.comp ev
    ambient := ⟨amb.countable, amb.subset, fun a => by simp [amb.const], fun a b f => (map_smul φ ..).symm.trans (congrArg φ (amb.smul a b f)),
      fun h => φ.lies_iff.2 (amb.lies h)⟩
    lies_c q := φ.lies_iff.2 (polynomial_mem c (lying R S) (lies_rat (c.comp MvPolynomial.C)) lies q)
    commute q f := (commute_polynomial c (com f) q).symm.map φ
    lies_p k h := ((toOp Ω).comp (p k)).lies_iff.2 (QuaternionForms.lies_move even h)
    generic n := ⟨fun {f g} v w ⟨T, a, b⟩ => ⟨even '' T, ((toOp Ω).comp (p v)).lies_iff.2 (QuaternionForms.lies_move even a),
        ((toOp Ω).comp (p w)).lies_iff.2 ((QuaternionForms.lies_move even b).mono (Set.image_compl_subset even.injective))⟩,
      fun f e => (rankAt_eq p f _).trans ((gen.even (f.image _) (by simpa)).trans (rankAt_eq p f _).symm), fun {V B Λ} f n l => ?_⟩
    few n V f := (rankAt_eq p f _).trans_le (gen.rankAt_le.trans (by simp [excess_ev f]))
    kernel := fun {n V} l f => ?_ }, rfl, fun _ => rfl, fun _ => rfl⟩
  · have := gen.le (n.map (f := Fin.valEmbedding)) (f.image ev) l
    rw [← rankAt_eq p f, Finset.card_map, add_mul, inv_mul_eq_div, inv_mul_eq_div] at this
    exact (excess_ev f Λ).ge.trans ((Variety.excess_le_of_span Submodule.subset_span (by simp)).trans this)
  have := f.fintype
  obtain ⟨y, r, h⟩ := ker ρ amb.const V Subtype.val n l
  refine le_trans ((rk_mono fun x m => ?_).trans (Converse.rk_line fun _ => y).le) (by simpa using r)
  obtain ⟨z, e, m⟩ := mem_relImage.1 m
  rw [mem_bot.1 e, Lin.Sub.Rel, ← Converse.mem_mod, graph, code, mod_spread f, Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at m
  obtain ⟨a, e⟩ := m
  obtain ⟨b, h⟩ := h (fun f => (a f).unop) fun k l => by simpa using congrFun e (.inl ⟨k, l⟩)
  exact Converse.mem_line.2 ⟨b, fun u => h.symm.trans (by simpa [φ] using congrFun e (.inr u))⟩

variable {E : Type} [AddCommGroup E] [Module ℚ E] {dim : ℕ} {X : Variety K E dim} {V : Blocks} {τ : Fin s → E × V.Lat} {χ : Chow (E × V.Lat) →ₗ[ℝ] ℝ}

theorem generated (T : Thick X.toPads V τ χ) (i : T.K' →ₒ Ω) {𝒢 : Space K X.F (lin Ω) s} (hρ : ∀ f, 𝒢.ρ f = toOp Ω (i (T.ρ (UltraPower.diag late f))))
    (hc : ∀ q, 𝒢.c q = toOp Ω (i (T.c q))) : 𝒢.Generated (X.sections 0) := fun ε pos => by
  obtain ⟨δ, hδ, h⟩ := T.diffuse ε pos
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [h, eventually_finite X] with N h f μ d A cA one hμ rich
  have big := Nat.lt_floor_add_one (δ * (μ * (d + 1) ^ s))
  have small := Nat.floor_le (a := δ * (μ * (d + 1) ^ s)) (by positivity)
  generalize ⌊δ * (μ * (d + 1) ^ s)⌋₊ = n at big small
  obtain rfl | hn := n.eq_zero_or_pos
  · have := rk_mono (a := ⊤) (b := spread (fun t (_ : Unit) => 𝒢.ρ t.f * 𝒢.c (mono t.l)) (pol N s d) ⊤) fun x m =>
      Set.mem_of_eq_of_mem (by simp; rfl) (mem_spread (ρ := fun t _ => 𝒢.ρ t.f * 𝒢.c (mono t.l)) (S := pol N s d) (f := 1) ⟨one, by simp⟩ m)
    rw [rk_top] at this
    exact ⟨⊤, (On _).top, by rw [rk_top]; simp at big ⊢; linarith, le_trans (by simpa using pos.le) this⟩
  have := NeZero.of_pos hn
  obtain ⟨g, fix, rank⟩ := h μ d n one hμ (by linarith) hn small
  obtain ⟨G, o, size, eq⟩ := 𝒢.exists_generator f d cA g fix
  have l : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  refine ⟨G, o, le_trans (mul_le_mul_of_nonneg_right (by linarith) (rk_nonneg _)) size, le_of_mul_le_mul_left ?_ (one_pos.trans_le l)⟩
  rw [eq, mul_comm, ← toReal_Rk_mod, consts, mod_spread (finite_pol f)]
  rw [← Rk_push i.toRingHom, push_span] at rank
  refine rank.trans (Rk.real_mono' (Submodule.span_mono ?_) le_rfl)
  rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩
  exact ⟨⟨t.1, t.2⟩, m, by simp only [hρ, hc, mono_apply, map_smul, map_mul, ofOp_toOp, OpHom.coe_toRingHom]⟩

end Grand.Transport
