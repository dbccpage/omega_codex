import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Towers
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Unfolding
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix
open TwistRankBound (Sp)
attribute [local irreducible] Ctx.coef deg

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions}
  {ι σ : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p} {c : ι → ι} {B L : BundledLayer D}

variable (C) in
theorem two_ne : (2 : C.κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq C.κ p]; exact D.p_ne_two)

variable (C) in
theorem exists_red : ∃ S : Sp C.Ω C.κ, ∀ a, S.R (C.inc a) (C.red a) :=
  Sp.of_spec (Spec.of_hom C.inc C.red (fun a h => by rw [(map_eq_zero_iff _ C.inc_injective).1 h, map_zero]) id)

variable (C) in
theorem exists_general (hc : Function.Involutive c) (en : enough (rk D D.K) ≤ Fintype.card {i // c i = i}) :
    ∃ U : Pair ι C.κ, IsUniv c (rk D D.K) U ∧ General (rk D D.K) U :=
  (exists_univ (two_ne C) hc _).imp fun _ h => ⟨h, h.general (two_ne C) hc (even_rk le_rfl) en⟩

theorem exists_skewPair (hw : Lines D D.K w c) (ps : C.Passes D.K χ w) (an : C.Anti D.K χ)
    (full : Full c (rk D D.K) (C.P D.K C.red χ w).uncurry) (en : enough (rk D D.K) ≤ Fintype.card {i // c i = i}) :
    ∃ (G : Pair ι C.Ω) (U : Pair ι C.κ), IsUniv c (rk D D.K) U ∧ SkewPair c (rk D D.K) G ∧ General (rk D D.K) G ∧
      Spec (ents G) (ents U) ∧ ∀ t, pminor (G t) = C.P D.K C.inc χ w t := by
  have hK := (K D).is
  have hc := hw.invol hK.isFld
  obtain ⟨U, hU, gen⟩ := exists_general C hc en
  have : IsLocalHom C.red := ⟨fun a h => (C.isUnit_iff a).2 h.ne_zero⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := gen.exists_skew C.Ω C.red C.red_surjective hc hU.skew
    ((C.ample hK).inC hK hw (fun _ => inf_le_right) ps) (ps.fe hK.isFld hw an).2 (full U hU.toSkewPair)
  obtain ⟨S, hS⟩ := exists_red C
  rw [← Gauge.diff_pmap] at h3
  have sp : Spec (ents (Gauge.pmap C.inc G)) (ents U) := (S.spec fun x => hS (ents G x)).trans h4
  refine ⟨_, U, hU, ⟨fun t a b => ?_, h3⟩, gen.of_spec sp h3, sp, fun t => funext fun J => ?_⟩
  · simp [h2 t a b]
  · exact (congrFun (Gauge.polys_pmap C.inc G) (t, J)).trans (by rw [h1]; rfl)

omit [DecidableEq ι] in
theorem exists_slopes (hw : Lines D D.K w c) (t : ι → C.Ω) (ht : ∀ i, t (c i) = -t i) (Z : Set (Place p))
    (hZ : ∀ i, ∀ v ∈ (w i).prime D.K, v ∉ Z → t i = 0) : ∃ T, Slopes D D.K True Z T ∧ ∀ i, T (w i) = t i := by
  classical
  have hK := (K D).is.isFld
  have cj (v i) : D.c • v ∈ (w (c i)).prime D.K ↔ v ∈ (w i).prime D.K :=
    ⟨fun a => by
      simpa only [inv_smul_smul] using PlaceDescent.psmul ((K D).is.conj_mem _ (inv_mem D.conjugation_mem_conjugationFixedField)) (PlaceDescent.mem_prime_trans a (PlaceDescent.mem_prime_symm (hw.conj i))),
      fun a => PlaceDescent.mem_prime_trans (PlaceDescent.psmul hK.conj_mem a) (hw.conj _)⟩
  refine ⟨fun v => ∑ i, if v ∈ (w i).prime D.K then t i else 0, ⟨fun v hv => ?_, fun g hg v => ?_, fun _ v => ?_⟩,
    fun i => ?_⟩
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => hZ i v h hv
  · exact Finset.sum_congr rfl fun i _ =>
      if_congr ⟨PlaceDescent.mem_prime_trans (PlaceDescent.mem_prime_symm (PlaceDescent.smul_mem_prime hg v)), PlaceDescent.mem_prime_trans (PlaceDescent.smul_mem_prime hg v)⟩ rfl rfl
  · rw [← (hw.invol hK).bijective.sum_comp, ← Finset.sum_neg_distrib]
    simp only [cj, ht, neg_ite, neg_zero]
  · exact (Fintype.sum_eq_single i fun j n => if_neg (mt (hw.distinct j i) n)).trans (if_pos (Place.mem_prime_self _ _))

theorem spec_two {κ τ : Type} [Fintype κ] [DecidableEq κ] {F F₁ F₂ : LimitField p} {W Z} {ψ ν : C.UnitValuedFunctions} {η : σ → C.UnitValuedFunctions}
    {v : κ → Place p} (unf : C.Unfolds F True W Z ψ χ) {T : Place p → C.Ω} (sT : Slopes D F True Z T) (e : Bool)
    (s1 : C.SlopeHypotheses F F₁ W Z χ ν w) (s2 : ∀ s, C.SlopeHypotheses F F₂ W Z χ (η s) v)
    (n1 : ev (C.P F₁ C.inc (χ * ν) w e) (fun i => T (w i) / deg F F₁ (w i)) ≠ 0)
    (n2 : ∀ s, ev (C.P F₂ C.inc (χ * η s) v e) (fun i => T (v i) / deg F F₂ (v i)) ≠ 0)
    (J : τ → Finset ι) (m1 : ∀ s, ∀ i ∈ J s, w i ∈ W) (m2 : ∀ i, v i ∈ W) :
    Spec (Sum.elim (fun s => C.P F₁ C.inc (ψ * ν) w e (J s)) fun x : σ × Finset κ => C.P F₂ C.inc (ψ * η x.1) v e x.2)
      (Sum.elim (fun s => slope (C.P F₁ C.inc (χ * ν) w e) (fun i => T (w i) / deg F F₁ (w i)) (J s))
        fun x => slope (C.P F₂ C.inc (χ * η x.1) v e) (fun i => T (v i) / deg F F₂ (v i)) x.2) := by
  have H := unf.spec T sT (τ ⊕ σ × Finset κ) (Sum.rec (fun _ => F₁) fun _ => F₂) (Sum.elim (fun _ => ν) (η ·.1)) fun _ => e
  obtain ⟨S, hS⟩ := Sp.of_spec <| @H (Sum.rec (fun _ => ι) fun _ => κ)
    (by rintro (_ | _) <;> dsimp only <;> infer_instance) (by rintro (_ | _) <;> dsimp only <;> infer_instance)
    (by rintro (_ | _); exacts [w, v]) (Sum.rec J (·.2))
    (by rintro (_ | x) <;> dsimp only [Sum.elim]; exacts [s1, s2 x.1])
    (by rintro (s | x) <;> dsimp only; exacts [m1 s, fun i _ => m2 i])
    (by rintro (_ | x) <;> dsimp only [Sum.elim]; exacts [n1, n2 x.1])
  refine S.spec fun s => ?_
  have := hS s
  cases s <;> dsimp only [Sum.elim] at this ⊢ <;> exact this

variable (st : Step D B.U L.U) (h : L.Splits Q) (en : enough (rk D D.K) ≤ Q.card) {η : σ → C.UnitValuedFunctions}
  (fin : ∀ s, C.IsFin B.U (η s)) (ker : ∀ s, ∀ g ∈ B.U, η s g = 1 ↔ g ∈ L.U)
  (reg : ∀ χ, L.Up χ → ∀ s, C.Reg B.U (χ * η s) ∧ ∀ z, C.Through B.U (χ * η s) (B.pl Q z)) (e : Bool)

variable (B Q η) in
def twistPolyFamily (χ : C.UnitValuedFunctions) : Finset Q ⊕ σ × Finset (Q × B.Gal) → C.Ω :=
  Sum.elim (groundTwistPolynomial C χ Q e) fun x => B.poly Q (χ * η x.1) e x.2

include st h en fin ker reg

set_option maxHeartbeats 600000 in
theorem exists_frozen : ∃ χ ψ : C.UnitValuedFunctions, L.Up ψ ∧ ∀ N : Matrix Q Q C.Ω, IsSkew id N →
    Spec (twistPolyFamily Q B η e ψ) (Sum.elim (pminor N) fun x => B.poly Q (χ * η x.1) e x.2) := by
  have hK := (K D).is.isFld
  obtain ⟨n, hn⟩ : ∃ n, 8 * Fintype.card Q ^ 2 ≤ n := ⟨_, le_rfl⟩
  obtain ⟨z, lz, hz⟩ := exists_new_split_hubs B.is L.is st (PlaceDescent.bdd_range fun q : Q => q.1.w) (Fin n)
  have lK := lz _ hK L.le_K
  have zI := (lz _ L.is.isFld le_rfl).unram
  have hw := h.linesK.sum lK fun i => (hz i).2.1
  obtain ⟨χ, u, ps, full⟩ := L.exists_up C hw (Sum.rec (fun q => h.I_le ⟨_, q.2, Place.mem_prime_self _ _⟩) zI)
  obtain ⟨G, U, hU, sk, -, sp, hG⟩ := exists_skewPair hw ps u.nice.anti full (en.trans (Fintype.card_coe Q ▸
    Fintype.card_le_of_injective (fun q => ⟨.inl q, rfl⟩) fun _ _ k => Sum.inl_injective (congrArg Subtype.val k)))
  let W := primesOf D.K (Set.range fun q : Q => q.1.w)
  let Z := primesOf D.K (Set.range z)
  have dj : Disjoint W Z := Set.disjoint_left.2 (by
    rintro v ⟨_, ⟨q, rfl⟩, a⟩ ⟨_, ⟨i, rfl⟩, b⟩
    cases hw.distinct (.inl q) (.inr i) (PlaceDescent.mem_prime_trans (PlaceDescent.mem_prime_symm b) a))
  obtain ⟨ψ, tw, unf, an, gd, -⟩ := Ctx.exists_unfolds True hK (h.linesK.cSet hK) (lK.cSet hK) dj
    (by rintro v ⟨_, ⟨i, rfl⟩, a⟩ k; exact not_inert le_rfl (.inr (hz i).1) (PlaceDescent.inert_prime hK (PlaceDescent.mem_prime_symm a) k))
    ps.twist ps.reg (by
      rintro v (⟨_, ⟨i, rfl⟩, a⟩ | ⟨_, ⟨i, rfl⟩, a⟩)
      exacts [PlaceDescent.through_prime ps.reg a (ps.through (.inl i)), PlaceDescent.through_prime ps.reg a (ps.through (.inr i))])
    (fun _ => u.nice.anti) PlaceDescent.bdd_empty
  have d := unf.dominates
  refine ⟨χ, ψ, ⟨nice_all ⟨(PlaceDescent.passes_of_dominates d tw ⟨ps.twist, ps.reg, fun q => ps.through (.inl q)⟩).1,
    gd u.nice.good ?_, an trivial⟩, d.reg _ le_rfl _ Ctx.isFin_omega u.om, fun v hv => d.moves v (u.moves v hv)⟩, ?_⟩
  · rintro v ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩; exact (D.good_smul (D.K_le_F hg)).2 (hz i).1
  have qW (q : Q) : q.1.w ∈ W := PlaceDescent.mem_primesOf (i := q) (Place.mem_prime_self _ _)
  have plW (a) : B.pl Q a ∈ W := PlaceDescent.mem_primesOf (i := a.1) (PlaceDescent.smul_mem_prime (B.lift a.2).2 _)
  have s1 : C.SlopeHypotheses D.K D.K W Z χ 1 (Sum.elim (fun q : Q => q.1.w) z) :=
    ⟨le_rfl, Ctx.isFin_one le_rfl, by rw [mul_one]; exact ps.reg,
      by rintro v ⟨_, ⟨i, rfl⟩, a⟩; exact ⟨PlaceDescent.I_le_prime (K D).gal a (lK.unram i), fun _ _ _ => rfl⟩, hw.distinct,
      Sum.rec (fun q => .inl (qW q)) fun i => .inr (PlaceDescent.mem_primesOf (i := i) (Place.mem_prime_self _ _)),
      by rw [mul_one]; exact ps.through, by rintro v ⟨_, ⟨i, rfl⟩, a⟩ -; exact ⟨.inr i, a⟩⟩
  have s2 (s) : C.SlopeHypotheses D.K B.U W Z χ (η s) (B.pl Q) := by
    refine ⟨B.le_K, fin s, (reg χ u s).1, ?_, (h.mono st.galois.le).lines.distinct, fun a => .inl (plW a),
      (reg χ u s).2, ?_⟩ <;> rintro v ⟨_, ⟨i, rfl⟩, a⟩ <;> have I := PlaceDescent.I_le_prime L.gal a (zI i)
    · exact ⟨I.trans st.galois.le, fun g h1 h2 => (ker s g h2).2 (I h1)⟩
    · intro th
      rw [(PlaceDescent.through_up ps.reg B.le_K a (ps.through (.inr i)) (I.trans st.galois.le)).mul_iff B.le_K (fin s).1] at th
      have : deg B.U L.U v = 1 := PlaceDescent.deg_eq_one.2 fun g hg => (ker s g hg.2).1 (th g hg.1 hg.2)
      obtain ⟨g, hg, rfl⟩ := a
      rw [PlaceDescent.deg_smul (B.gal.conj_mem g hg) (L.gal.conj_mem g hg), (hz i).2.2.2] at this
      exact ((step_prime st).ne_one this).elim
  have key (t : Fin n ⊕ Fin n → C.Ω) (ht : ∀ i, t i.swap = -t i) (ne : ev (pminor (G e)) (Sum.elim 0 t) ≠ 0) :
      Spec (twistPolyFamily Q B η e ψ)
        (Sum.elim (pminor (matrixResolventSlope (G e) (Sum.elim 0 t)).toBlocks₁₁) fun x => B.poly Q (χ * η x.1) e x.2) := by
    obtain ⟨T, sT, hT⟩ := exists_slopes hw (Sum.elim 0 t) (Sum.rec (by simp) ht) Z
      (Sum.rec (fun _ _ _ _ => rfl) fun i v a k => (k (PlaceDescent.mem_primesOf (i := i) a)).elim)
    have t1 : (fun i => T (Sum.elim (fun q : Q => q.1.w) z i) / deg D.K D.K (Sum.elim (fun q : Q => q.1.w) z i)) =
        Sum.elim (0 : Q → C.Ω) t := funext fun i => by rw [hT, PlaceDescent.deg_eq_one.2 inf_le_right]; simp
    have t2 : (fun i => T (B.pl Q i) / deg D.K B.U (B.pl Q i)) = 0 :=
      funext fun i => by simp [sT.zero _ (Set.disjoint_left.1 dj (plW i))]
    have one (s) : B.poly Q (χ * η s) e ∅ = 1 := (congrArg C.inc ((reg χ u s).1.A_empty _ e)).trans (map_one _)
    have ne2 (s) : ev (B.poly Q (χ * η s) e) 0 ≠ 0 := by simp [ev, zero_pow_eq, one]
    have := spec_two unf sT e s1 s2 (by rw [t1, mul_one, ← hG]; exact ne) (by rw [t2]; exact ne2) (fun J : Finset Q => J.image Sum.inl)
      (fun J => Finset.forall_mem_image.2 fun q _ => qW q) plW
    simp only [t1, t2, mul_one, ← hG, slope_pminor ne.isUnit, slope_zero (one _)] at this
    have k (a : Finset (Q ⊕ Fin n ⊕ Fin n) → C.Ω) : (fun J : Finset Q => a (J.image Sum.inl)) = part Sum.inl a := rfl
    rw [k, k, part_pminor_eq_pminor_submatrix Sum.inl_injective, ← Ctx.P_comp, Sum.elim_comp_inl] at this
    unfold twistPolyFamily poly groundTwistPolynomial
    exact this
  intro N hN f hf
  obtain ⟨F, hF⟩ : ∃ F : MvPolynomial (Bool × Q × Q) C.Ω, ∀ P : Pair Q C.Ω, F.eval (ents P) =
      MvPolynomial.aeval (Sum.elim (pminor (P e)) fun x => B.poly Q (χ * η x.1) e x.2) f := by
    refine ⟨MvPolynomial.aeval (Sum.elim (pminor (Gauge.pairOfEntries MvPolynomial.X e))
      fun x => MvPolynomial.C (B.poly Q (χ * η x.1) e x.2)) f, fun P => ?_⟩
    rw [MvPolynomial.map_aeval, Subsingleton.elim (RingHom.comp _ _) (algebraMap ℤ C.Ω), ← MvPolynomial.aeval_eq_eval₂Hom]
    refine congrArg (MvPolynomial.aeval · f) (funext (Sum.rec (fun J => ?_) fun x => MvPolynomial.eval_C _))
    refine (congrFun (Gauge.polys_pmap _ _) (e, J)).symm.trans ?_
    rw [Gauge.pmap_pairOfEntries MvPolynomial.eval_X]; rfl
  rw [← hF fun _ => N]
  exact (dominant_univ (two_ne C) (c := id) (fun _ => rfl) Sum.swap_swap (by simp) (even_rk le_rfl)
    (by unfold enough at en; simp; omega) (hn.trans (by simp)) sk hU sp).2 F
    (fun t ht ne => (hF _).trans (key t ht (ne e) f hf)) _ ⟨fun _ => hN, by simp [diff]⟩

theorem eventually_huge : ∀ᶠ χ in big C, ∀ g : Matrix Q Q C.Ω, (∀ a b, g b a = -g a b) → pminor g = groundTwistPolynomial C χ Q e →
    ∃ V : ValuationSubring C.Ω, Huge V.valuation g ∧ ∀ s J, B.poly Q (χ * η s) e J ∈ V := by
  obtain ⟨χ₁, ψ, u, H⟩ := exists_frozen st h en fin ker reg e
  filter_upwards [eventually_dominates u.nice Q] with χ ⟨_, d⟩ g alt hg
  have sp : Spec (twistPolyFamily Q B η e χ) (twistPolyFamily Q B η e ψ) := by
    obtain ⟨S, hS⟩ := Sp.of_spec <| (d.dom (Finset Q ⊕ σ × Finset (Q × B.Gal)) (Sum.elim (fun _ => D.K) fun _ => B.U)
      (Sum.elim 1 (η ·.1)) (fun _ => e) (Sum.elim (fun J => (fun q : Q => q.1.w) '' J) (B.pl Q '' ·.2))
      (Sum.rec (fun J => ⟨le_rfl, Ctx.isFin_one le_rfl, by simpa using u.nice.reg, J.finite_toSet.image _,
          Set.forall_mem_image.2 fun q _ => ⟨⟨_, q.2, Place.mem_prime_self _ _⟩, by simpa using u.nice.through q⟩⟩)
        fun x => ⟨B.le_K, fin _, (reg ψ u _).1, x.2.finite_toSet.image _,
          Set.forall_mem_image.2 fun a _ => ⟨B.place_mem_primesUnderProbes a, (reg ψ u _).2 a⟩⟩)).spec C.inc
    refine S.spec (Sum.rec (fun J => ?_) fun x => hS (.inr x))
    rw [← mul_one χ, ← mul_one ψ]; exact hS (.inl J)
  obtain ⟨U, hU, gen⟩ := exists_general C (c := (id : Q → Q)) (fun _ => rfl) (by simpa using en)
  choose E hE using fun a b => C.red_surjective (U e a b / 2)
  let N : Matrix Q Q C.Ω := of fun a b => C.inc (E a b - E b a) / p
  obtain ⟨S, hS⟩ := Sp.of_spec (sp.trans (H N fun a b => by simp [N]; ring))
  obtain ⟨S₀, h₀⟩ := exists_red C
  obtain ⟨T, hT⟩ := sp_comp S S₀
  have m : S₀.M ((p : C.Ω) • N) (U e) := fun a b => by
    have k : U e b a = -U e a b := hU.skew e a b
    have := two_ne C
    convert h₀ (E a b - E b a) using 1
    · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.1.ne_zero)
    · rw [map_sub, hE, hE, k]; field_simp; ring
  have sm (M : Matrix Q Q C.Ω) (J) : pminor ((p : C.Ω) • M) J = (p ^ J.card : ℤ) * pminor M J := by
    simp [pminor, submatrix_smul]
  obtain ⟨V, h1, h2⟩ := exists_huge alt hU (gen.rigid e) (ε := p) (S := T)
    (by simpa using Sp.R.int (S := T) p) fun J => hT (by rw [sm, sm, hg]; exact (Sp.R.int _).mul (hS (.inl J))) (m.pminor J)
  exact ⟨V, h1, fun s J => h2 (hT (hS (.inr (s, J))) (h₀ _))⟩

end ArtinSoluble.G.Can.BundledLayer
