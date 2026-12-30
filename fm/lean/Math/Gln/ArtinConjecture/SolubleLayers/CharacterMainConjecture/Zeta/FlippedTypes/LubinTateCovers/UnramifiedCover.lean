import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Conjugation
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Residues.Taylor
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.UnramifiedCover
open Rec Filter Topology Function
variable {p f : ℕ} [hp : Fact p.Prime] {K κ : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [Field κ] [Fintype κ] [CharP κ p]

theorem reindex {ι ι' X : Type} [Fintype ι] [Fintype ι'] (D : Rec.Disc p ι X) (E : Rec.Disc p ι' X) (e : ι' ≃ ι)
    (h : ∀ x i, E.T x i = D.T x (e i)) : E.rad = D.rad ∧ ∀ R, E.holIn R = D.holIn R := by
  have r : E.rad = D.rad := funext fun x => by
    simp only [Rec.Disc.rad, h]; exact e.surjective.pi_norm_comp fun i => D.T x i 1
  have m : E.mon = D.mon ∘ e.arrowCongr (.refl _) := funext₂ fun a x => Fintype.prod_equiv e _ _ (by simp [h])
  exact ⟨r, fun R => by simp only [Rec.Disc.holIn, Rec.Disc.Approx, Rec.Disc.poly, r, m, EquivLike.range_comp]⟩

variable (U : Unr p f K)
include U

theorem rank : Module.finrank ℚ_[p] K = f := by simpa using Module.finrank_eq_card_basis U.basis.choose

theorem e_digit (hf : f ≠ 0) {s : K} (h : s ^ p ^ f = s) (n : ℕ) : U.e n s = U.e 0 s ^ p ^ n := by
  rcases eq_or_ne s 0 with rfl | s0; · simp [hp.1.ne_zero]
  have q := Nat.one_lt_pow hf hp.1.one_lt
  have : NeZero (p ^ f - 1) := ⟨by omega⟩
  obtain ⟨i, -, rfl⟩ := U.root.eq_pow_of_pow_eq_one (ξ := s) (by rw [pow_sub₀ _ s0 q.le]; simp [h, s0])
  rw [map_pow, map_pow, U.e_t, pow_right_comm]

theorem t_digit : U.t ^ p ^ f = U.t := by rw [← pow_sub_one_mul (pow_ne_zero f hp.1.ne_zero), U.root.pow_eq_one, one_mul]

theorem digit_comm (hf : f ≠ 0) {s : K} (h : s ^ p ^ f = s) (σ τ : Emb p K) : σ s ^ p ^ U.r τ = τ s ^ p ^ U.r σ := by
  have : ∀ σ : Emb p K, σ s = U.e 0 s ^ p ^ U.r σ := fun σ => by rw [← e_digit U hf h, U.e_r]
  rw [this σ, this τ, pow_right_comm]

theorem exists_unif (hf : f ≠ 0) : ∃ V : Unif p K, V.π = p ∧ V.f = f ∧ V.d = U.r := by
  obtain ⟨V⟩ := LF.nonempty_unif p K
  have := LF.ultra p K
  have q := Nat.one_lt_pow hf hp.1.one_lt
  have t1 := LF.norm_le_of_pow_eq q (t_digit U)
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := V.existsUnique_digit t1
  obtain rfl : s = U.t := LF.digit_unique (n := p ^ (V.f * f))
    (by rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (LF.norm_p_lt p K) (mul_ne_zero V.f_pos.ne' hf)) t1
    ⟨Leg.CoverConjugation.pow_mul_digit s1 f, s2⟩ ⟨mul_comm f _ ▸ Leg.CoverConjugation.pow_mul_digit (t_digit U) V.f, by simp⟩
  have p0 : (0 : ℝ) < p := P.Phase.pR0
  have e : V.f = f := by
    apply le_antisymm
    · rw [← pow_le_pow_iff_right₀ (P.Phase.pR (p := p)), ← inv_mul_le_one₀ (by positivity), ← V.norm_pow, rank U, ← inv_pow,
        ← LF.norm_p p K]
      gcongr; exact V.max _ (LF.norm_p_lt p K)
    · have q' := Nat.one_lt_pow V.f_pos.ne' hp.1.one_lt
      have t0 := U.root.ne_zero (by omega)
      have := Nat.le_of_dvd (by omega) (U.root.dvd_of_pow_eq_one (p ^ V.f - 1) (by rw [pow_sub₀ _ t0 q'.le]; simp [s1, t0]))
      exact (Nat.pow_le_pow_iff_right hp.1.one_lt).1 (by omega)
  have n : ‖V.π‖ = ‖(p : K)‖ := by
    have := V.norm_pow
    rw [rank U, e, ← mul_pow, pow_eq_one_iff_of_nonneg (by positivity) hf] at this
    rw [LF.norm_p p K]; exact eq_inv_of_mul_eq_one_left this
  refine ⟨⟨p, LF.p_ne p K, LF.norm_p_lt p K, n ▸ V.max, V.f, n ▸ V.norm_pow, U.r, fun σ τ a ha => ?_⟩, rfl, e, rfl⟩
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := V.existsUnique_digit ha
  have : ∀ (σ : Emb p K) (k : ℕ), ‖σ a ^ k - σ s ^ k‖ < 1 := fun σ k =>
    (LF.norm_pow_sub_le (by rwa [Rec.norm_emb]) (by rw [Rec.norm_emb]; exact LF.norm_digit V s1) k).trans_lt
      (by rwa [← map_sub, Rec.norm_emb])
  refine (LF.norm_sub_le_max _ _ _).trans_lt (max_lt (this σ _) ?_)
  rw [digit_comm U hf (by rwa [e] at s1), norm_sub_rev]; exact this τ _

theorem exists_std (hf : 2 ≤ f) : ∃ S : Rec.Cover p K (Fin 1), (∀ τ, ∃ v, S.IsBase (fun _ => τ) v) ∧
    ∀ τ x, HasSum (fun l : ℤ => (p : ℂ_[p]) ^ (-l) * S.D.T x 0 (Rec.ppow p (U.r τ + f * l))) (S.q τ x) := by
  obtain ⟨V, h1, h2, h3⟩ := exists_unif U (by omega)
  obtain ⟨T⟩ := exists_tower V (N := f - 1) (by rw [rank U]; omega) (by omega)
  obtain ⟨v, hv⟩ := T.exists_bases
  exact ⟨T.G 0 (by omega), fun τ => ⟨_, hv 0 _ _ fun a b _ => by omega⟩, fun τ x => by
    simpa [h1, h2, h3] using T.isStd 0 (by omega) τ x⟩

theorem exists_cover (hf : 2 ≤ f) : ∃ C : Rec.Cover p K Unit, C.IsInd f U.r fun _ => 1 := by
  obtain ⟨S, -, hS⟩ := exists_std U hf
  let D : Rec.Disc p Unit S.X := ⟨fun x _ => S.D.T x 0, fun x y h => S.D.inj (funext (Fin.forall_fin_one.2 (congrFun h ()))),
    fun x _ => S.D.lt x 0, fun t h => (S.D.surj (fun _ => t ()) fun _ => h _).imp fun x e => funext fun _ => congrFun e 0⟩
  obtain ⟨r, h⟩ := reindex S.D D (.ofUnique _ _) fun _ _ => rfl
  obtain ⟨-, h'⟩ := reindex (S.D.prod S.D) (D.prod D) (.sumCongr (.ofUnique _ _) (.ofUnique _ _)) (by rintro x (i | i) <;> rfl)
  obtain ⟨b, hb⟩ := U.basis
  obtain ⟨a, N, a1, a2⟩ := S.frob
  exact ⟨⟨S.X, D, by rw [r]; exact S.rad_zero, fun _ a => (h' _).ge (S.add_mor 0 a), fun c _ a => (h _).ge (S.smul_mor c 0 a),
    ⟨a, N, a1, fun x _ => a2 x 0⟩, by rw [r]; exact S.contract, S.q, fun τ => (h _).ge (S.q_mem τ), S.q_add, S.q_smul⟩, hf,
    ⟨U.t, U.root, digit_comm U (by omega) (t_digit U), b.reindex (Equiv.prodPUnit _).symm, by simp [hb]⟩,
    fun τ x => by simpa [D] using hS τ x⟩

theorem exists_base {C : Rec.Cover p K Unit} (h : C.IsInd f U.r fun _ => 1) (τ) : ∃ v, C.IsBase (fun _ => τ) v := by
  obtain ⟨S, hv, hS⟩ := exists_std U h.two_le
  obtain ⟨w, hw⟩ := hv τ
  choose φ hφ using fun x => S.D.surj (fun _ => C.D.T x ()) fun _ => C.D.lt x ()
  have q : ∀ τ x, S.q τ (φ x) = C.q τ x := fun τ x => (hS τ _).unique (by simpa [hφ] using h.q_eq τ x)
  have r : ∀ x, S.D.rad (φ x) = C.D.rad x := fun x => by
    rw [Rec.Disc.rad, hφ]; exact (pi_norm_const (C.D.T x () 1)).trans (pi_norm_const (ι := Unit) (C.D.T x () 1)).symm
  obtain ⟨v, e⟩ := C.D.surj (fun _ => S.D.T w 0) fun _ => S.D.lt w 0
  obtain rfl : φ v = w := S.D.inj (funext (Fin.forall_fin_one.2 (by rw [hφ, e])))
  have s : ∀ a : K, a • φ v = φ (a • v) := fun a =>
    Leg.CoverConjugation.ext_q (h.two_le.trans (rank U).ge) hw fun τ => by rw [S.q_smul, q, q, C.q_smul]
  obtain ⟨-, ⟨-, z1, z2, z3, z4, z5⟩, ne⟩ := hw
  simp only [s, q, r, hφ] at z1 z2 z3 z4 z5 ne
  refine ⟨v, injective_of_subsingleton _, ⟨fun _ => Rec.Disc.holIn_mono le_top (C.q_mem τ), fun _ => z1 0, .of_comp (f := φ) z2,
    fun _ => z3 0, z4, fun ρ hρ F h1 h2 => ?_⟩, by simpa using ne⟩
  have := z5 ρ hρ (F.map φ)
  simp only [Ultrafilter.coe_map, eventually_map, tendsto_map'_iff, comp_def, q, r, hφ] at this
  exact (this h1 fun _ => h2 ()).imp fun a ha _ => ha 0

omit U in
theorem mem_of_digits {R A : Type} [CommRing R] [NormedCommRing A] (φ : R →+* A) (le : ∀ a, ‖φ a‖ ≤ 1) (lt : ‖(p : A)‖ < 1)
    (S : Subring A) (cl : IsClosed (S : Set A)) (h : ∀ a, ∃ b, φ b ∈ S ∧ (p : R) ∣ a - b) (a : R) : φ a ∈ S := by
  have : ∀ n : ℕ, ∃ c, φ a - p ^ n * φ c ∈ S := fun n => by
    induction n with
    | zero => exact ⟨a, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨b, hb, d, e⟩ := h c
      refine ⟨d, Set.mem_of_eq_of_mem (s := (S : Set A)) ?_ (add_mem hc (mul_mem (pow_mem (natCast_mem S p) n) hb))⟩
      rw [eq_add_of_sub_eq e, map_add, map_mul, map_natCast]; ring
  choose c hc using this
  simpa using cl.mem_of_tendsto (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).zero_mul_isBoundedUnder_le
    (g := fun n => φ (c n)) (isBoundedUnder_of ⟨1, fun n => le _⟩)).const_sub (φ a)) (.of_forall hc)

open WittVector in
theorem exists_witt {B : P.Boundary p ℂ_[p]} (L : P.Cover B f κ) :
    ∃ o : WittVector p κ →+* K, (∀ r a, U.e r (o a) = B.type L.τ₀ r a) ∧ ∀ c, ‖c‖ ≤ 1 → ∃ a, o a = c := by
  have q := Nat.one_lt_pow (n := f) (by have := L.two_le; omega) hp.1.one_lt
  have : NeZero (p ^ f - 1) := ⟨by omega⟩
  have key : ∀ r a, ∃ c, (U.e 0 c, U.e r c) = (B.type L.τ₀ 0 a, B.type L.τ₀ r a) := fun r => by
    refine mem_of_digits (p := p) ((B.type L.τ₀ 0).prod (B.type L.τ₀ r)) (fun a => max_le (B.norm_j _) (B.norm_j _))
      (max_lt (LF.norm_p_lt p ℂ_[p]) (LF.norm_p_lt p ℂ_[p])) ((U.e 0).prod (U.e r)).toRingHom.range
      (LinearMap.range ((U.e 0).prod (U.e r)).toLinearMap).closed_of_finiteDimensional fun a => ⟨teichmuller p (a.coeff 0), ?_, ?_⟩
    · generalize a.coeff 0 = k
      rcases eq_or_ne k 0 with rfl | k0
      · rw [teichmuller_zero, map_zero]; exact zero_mem _
      obtain ⟨i, -, e⟩ := (U.root.map_of_injective (f := U.e 0) (U.e 0).injective).eq_pow_of_pow_eq_one
        (ξ := B.type L.τ₀ 0 (teichmuller p k)) (by rw [← map_pow, ← map_pow, ← L.card, FiniteField.pow_card_sub_one_eq_one k k0]; simp)
      refine ⟨U.t ^ i, Prod.ext ((map_pow (U.e 0) _ _).trans e) ((map_pow (U.e r) _ _).trans ?_)⟩
      rw [U.e_t, pow_right_comm, e]; simp [P.Boundary.type, iterateFrobenius_def]
    · rw [← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker, map_sub]; simp
  choose o ho using fun a => (key 0 a).imp fun _ h => (Prod.mk.inj h).1
  have inj : Injective (U.e 0) := (U.e 0).injective
  obtain ⟨o, rfl⟩ : ∃ o' : WittVector p κ →+* K, ⇑o' = o :=
    ⟨.mk' ⟨⟨o, inj (by simp [ho])⟩, fun _ _ => inj (by simp [ho])⟩ fun _ _ => inj (by simp [ho]), rfl⟩
  have nm : ∀ (k : ℕ) a, ‖o a‖ ≤ (p : ℝ)⁻¹ ^ k ↔ (p : WittVector p κ) ^ k ∣ a := fun k a => by
    rw [← Rec.norm_emb (U.e 0), ho, P.LubinTateResidues.norm_type_le_iff]
  refine ⟨o, fun r a => ?_, fun c hc => ?_⟩
  · obtain ⟨c, h⟩ := key r a
    rw [← (Prod.mk.inj h).2, inj ((Prod.mk.inj h).1.trans (ho a).symm)]
  have ht : U.t ∈ o.range := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := κˣ)
    rw [Nat.card_units, Nat.card_eq_fintype_card, L.card] at hg
    have : Injective (o.toMonoidHom.comp (teichmuller p)) := fun a b (e : o _ = o _) => by
      have := (nm 1 (teichmuller p a - teichmuller p b)).1 (by simp [e])
      rwa [pow_one, ← Ideal.mem_span_singleton, ← ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero] at this
    obtain ⟨i, -, e⟩ := ((IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 hg)).map_of_injective this).eq_pow_of_pow_eq_one
      U.root.pow_eq_one
    exact ⟨_, (map_pow o _ i).trans e⟩
  have hz : ∀ z : ℤ_[p], algebraMap ℚ_[p] K z ∈ o.range := fun z => by
    have j : ℤ_[p] →+* WittVector p κ := (WittVector.map (ZMod.castHom dvd_rfl κ)).comp (fromPadicInt p)
    refine ⟨j z, mem_of_digits (p := p) ((o.comp j).prod ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom))
      (fun a => max_le (by simpa using nm 0 (j a)) ((norm_algebraMap' K _).trans_le a.2)) (max_lt (LF.norm_p_lt p K) (LF.norm_p_lt p K))
      ((RingHom.fst K K).eqLocus (.snd K K)) isClosed_diagonal (fun a => ⟨a.appr 1, ?_, ?_⟩) z⟩
    · rw [map_natCast]; exact natCast_mem _ _
    · simpa [Ideal.mem_span_singleton] using a.appr_spec 1
  obtain ⟨b, hb⟩ := U.basis
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i => (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (LF.norm_p_lt p ℚ_[p])).mul_const
    (b.repr c i)).norm.eventually_le_const (u := 1) (by simp))).exists
  obtain ⟨a, ha⟩ : p ^ k * c ∈ o.range := by
    rw [← b.sum_repr c, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have : algebraMap ℚ_[p] K (p ^ k * b.repr c i) * _ ∈ _ := mul_mem (hz ⟨_, hk i⟩) (pow_mem ht i)
    rwa [map_mul, map_pow, map_natCast, ← hb, mul_assoc, ← Algebra.smul_def] at this
  obtain ⟨a, rfl⟩ := (nm k a).1 (by rw [ha, norm_mul, norm_pow, LF.norm_p p K]; exact mul_le_of_le_one_right (by positivity) hc)
  exact ⟨a, by simpa [LF.p_ne p K] using ha⟩

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.UnramifiedCover
