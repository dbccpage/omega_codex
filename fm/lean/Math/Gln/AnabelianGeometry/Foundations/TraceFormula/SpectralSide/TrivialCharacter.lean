import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralSide.TraceIdentity
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.MovingDivisor
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem powerSum_map_pow (A : Multiset Om) (e j : ℕ) : psm (A.map (· ^ e)) j = psm A (e * j) := by
  simp [psm, pow_mul]

def TrivialCharacterSystem (C : CoordinateChart K) (l : ℕ) [Fact l.Prime] (S : ValuationSubringSet K) (c : ℕ) (hc : 1 ≤ c) : Sys C l S where
  c := c
  d := 1
  hc := hc
  ρ := 1
  cont := fun _ _ => continuous_const
  fin := ⟨⊥, inferInstance, fun g i j => by
    simp only [MonoidHom.one_apply, Units.val_one, Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]⟩
  unr := fun _ _ _ _ _ => rfl

theorem spectralSide_trivialCharacter_of_multiplicityOne : BaseChangeHypotheses₂ → EigenvalueFamilyIndependence → MapsToCuspFormsBothSides → SatakeTypeRealization → CuspidalStrongMultiplicityOne → B2 → B1 := by
  intro hKt hI hSC hCS hO hB2 l _ ka K _ _ _ C _ S j sq hC hl hs k A T hT hA
  obtain ⟨hWD, hE0, hE1, -, -, hWE, hWL, -, -, -, -, -, hS1, hTW, -⟩ := id hKt
  have := hC.2.2.1
  have hF := hC.2.2.2.1
  obtain ⟨gen, K1, om1, hW1⟩ := hWD ka K hF
  obtain ⟨K0, om, hW, hK⟩ := FunctionFieldLFunctionRoots₂.weilDataMovable_holds ka K hF gen K1 om1 T hW1
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one ka (PadicAlgCl l)
  have fr : IsGlobalCharacterFrame ka K (PadicAlgCl l) gen K0 om ψ := ⟨‹_›, hF, inferInstance, inferInstance, hW, hψ⟩
  choose t ht using hW.2.2.1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun e => B.Voc_unif_ne_zero V (ht V) (by rw [e, map_zero])
  have hpi : ∀ V, B.IsUnif V (pi V : K) := ht
  have hs0 : sq ^ 2 = Nat.card ka := by rw [hs, hC.2.1]
  have hsq : sq ≠ 0 := fun e => by
    rw [e, zero_pow two_ne_zero] at hs0
    exact Nat.card_pos.ne' (Nat.cast_eq_zero.1 hs0.symm)
  obtain ⟨φ, v₀, hv₀, g1, g2, ⟨N₀, g3, g4, g5⟩, g6⟩ := hA
  have cA : Cusp (k + 1) sq S A := ⟨by omega, φ, N₀, g3, g4, g5⟩
  obtain ⟨M, m₀, v, ω, hM, hv, hω, hc⟩ := hCS ka K _ gen K0 om ψ k fr pi T hpi hK sq A hs0
    ⟨φ, v₀, ⟨v₀, (hT _).2 hv₀, rfl⟩, g1, g2, ⟨N₀, g3, g4, fun V hV => g5 V fun e => hV ⟨V, (hT _).2 e, rfl⟩⟩, g6⟩
  obtain ⟨D, hD, rfl, hDM, hty⟩ := (hWE ka K _ gen K0 om ψ k fr pi T hpi hK v hv M (m₀ + k + 2) hM (by omega)).2 ω hω
  have hb : 1 ≤ D.b := Nat.mul_pos (Nat.mul_pos (by omega) hD.2.2.1) ((FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.2.2.2.2.1 D.z).1
  refine ⟨D.b, hb, fun X hX hco => ?_⟩
  obtain ⟨h1, hn, -, -, -, hu, hx⟩ := hE0 ka K X ℚ 1 hX le_rfl
  obtain ⟨N', hN, -⟩ := (hE1 ka K X ℚ 1 hX le_rfl).1 D.N
  obtain ⟨C', hp, hf, hC'⟩ := (hB2 l ka K C S j sq hC hl hs X (TrivialCharacterSystem C l S X.n hn) D.T hT hX rfl rfl
    ((Set.finite_singleton 1).subset (by rintro _ ⟨g, rfl⟩; rfl))).1
  have : Fact C'.p.Prime := ⟨hC'.1⟩
  have hs1 : (sq ^ X.n) ^ 2 = ((C'.p ^ C'.f : ℕ) : PadicAlgCl l) := by
    rw [← pow_mul, mul_comm, pow_mul, hs, hp, hf, pow_mul]; push_cast; rfl
  have hs' : (sq ^ X.n) ^ 2 = Nat.card X.kb := by rw [hs1, hC'.2.1]
  obtain ⟨Φ', hΦ'⟩ := (hWL ka K X _ (k + 1) hX (by omega) inferInstance D N' hD hN).2 0
  obtain ⟨Φ, hΦ⟩ := (hWL ka K (one ka K) _ (k + 1) h1 (by omega) inferInstance D D.N hD (pb_one_self _)).2 0
  obtain ⟨n', A', cu', hA'⟩ := hS1 ka K X _ (k + 1) hX (by omega) inferInstance D N' hD hN _ Φ' hs' hΦ'
  obtain ⟨n, A1, cu, hA1⟩ := hS1 ka K (one ka K) _ (k + 1) h1 (by omega) inferInstance D D.N hD (pb_one_self _) _ Φ hs0 hΦ
  obtain ⟨c0, c1⟩ := hc (m₀ + k + 2) (by omega) D Φ hD rfl hDM hty hΦ
  have eA : HeckeEigenspace (one ka K) D D.N sq A ≠ ⊥ := fun e => c0 (by
    beta_reduce; rw [e, trc]; split_ifs
    · rw [Subsingleton.elim (Exists.choose _) 0, map_zero]
    · rfl)
  obtain ⟨i₀, hi₀⟩ := (hA1.1 A).1 eA
  have nS : ∀ x : P ka K, D.N x = 0 ↔ x.1 ∉ S := fun x => by rw [weightData_level_eq_zero_iff hD, hT]
  have nS' : ∀ V : P X.kb X.L, N' V = 0 ↔ V.1 ∉ {V : ValuationSubring X.L | V.comap (algebraMap K X.L) ∈ S} := fun V => by
    obtain ⟨x, e, -⟩ := (hu V).1
    rw [hN x V e, nS, ← e]; rfl
  replace cu : ∀ i, Cusp (k + 1) sq S (A1 i) := fun i => cusp_mono₂ (S := Pl' D.N.support) (fun V ⟨z, hz, e⟩ => by
    by_contra h; exact Finsupp.mem_support_iff.1 hz ((nS z).2 (e ▸ h))) (cu i)
  replace cu' : ∀ i, Cusp (k + 1) (sq ^ X.n) {V : ValuationSubring X.L | V.comap (algebraMap K X.L) ∈ S} (A' i) := fun i => cusp_mono₂ (S := Pl' N'.support) (fun V ⟨z, hz, e⟩ => by
    by_contra h; exact Finsupp.mem_support_iff.1 hz ((nS' z).2 (e ▸ h))) (cu' i)
  have hg : ∀ x : P ka K, {V | liesOverPlace₄ X x V}.ncard ≠ 0 := fun x => by rw [(hx x).1]; exact (Nat.gcd_pos_of_pos_left _ hn).ne'
  choose V₀ hV₀ using fun x => Set.nonempty_of_ncard_ne_zero (hg x)
  let vv : P ka K → P X.kb X.L → P X.kb X.L := fun x V => if liesOverPlace₄ X x V then V else V₀ x
  have hvv : ∀ x V, liesOverPlace₄ X x (vv x V) := fun x V => by
    simp only [vv]; split_ifs with h; exacts [h, hV₀ x]
  have hv2 : ∀ x V, liesOverPlace₄ X x V → vv x V = V := fun x V h => if_pos h
  have oS : ∀ x ∉ D.T, ∀ V, liesOverPlace₄ X x V → V.1 ∉ {V : ValuationSubring X.L | V.comap (algebraMap K X.L) ∈ S} := fun x h V e =>
    (nS' V).1 ((hN x V e).trans (hD.2.2.2.1 x h))
  have : Nonempty (P X.kb X.L × ℕ) := ⟨V₀ v, 0⟩
  refine Exists.elim (exists_eq_of_isolated_term hI (I := {x // x ∉ D.T}) (J := P X.kb X.L × ℕ)
    (fun i x y => ev (k + 1) sq (A1 i) (x.1, ((X.n / Nat.gcd X.n x.1.deg * (y.2 + 1) : ℕ) : ℤ)))
    (fun i x y => ev (k + 1) (sq ^ X.n) (A' i) (vv x.1 y.1, ((y.2 + 1 : ℕ) : ℤ))) _ _ i₀
    (fun T₀ y => spectral_trace_identity hKt hSC fr hpi hK hD hb hty X hX hN hco hs0 hs' hΦ hΦ' hA1 hA' T₀ _ (fun x => hvv x.1 (y x).1) fun x => (y x).2)
    (by rw [← es_congr_of_eq_off_support (one ka K) D D.N sq hi₀]; exact c0) (fun i hi => ?_) (fun i i' hi => ?_)) fun r hr => ?_
  rotate_left 2
  · refine ⟨A' r, cu' r, fun x hxT V hV => newton_multiset_eq_of_card_eq_of_powerSums_eq ?_ fun a => ?_⟩
    · rw [Multiset.card_map, cusp_satake_card (cu' r) (oS x hxT V hV), cusp_satake_card cA (by rwa [← hT])]
    · have e := congrFun (congrFun hr ⟨x, hxT⟩) (V, a)
      simp only [ev_natCast_eq_pow_mul_powerSum, hv2 x V hV] at e
      rw [powerSum_map_pow, hi₀ x (hD.2.2.2.1 x hxT)]
      refine mul_left_cancel₀ (pow_ne_zero _ hsq) (Eq.trans ?_ e)
      rw [← pow_mul]
      congr 2
      have e1 := ((hx x).2.1 _ hV).1
      have e2 := Nat.div_mul_cancel (Nat.gcd_dvd_left X.n x.deg)
      generalize X.n / Nat.gcd X.n x.deg = a at *
      generalize Nat.gcd X.n x.deg = g at *
      rw [← e1, ← e2]; ring
  · obtain ⟨c, q1, q2⟩ := (hO l ka K C S j sq hC hl hs (k + 1) A (A1 i) cA (cu i)).2 X.n hn (((hi.image Subtype.val).union D.T.finite_toSet).subset fun x h => by
      by_contra e
      simp only [Set.mem_union, not_or, Finset.mem_coe] at e
      have xS : x.1 ∉ S := by rw [← hT]; exact e.2
      refine h (newton_multiset_eq_of_card_eq_of_powerSums_eq (by rw [Multiset.card_map, Multiset.card_map, cusp_satake_card cA xS, cusp_satake_card (cu i) xS]) fun a => ?_)
      have e' := congrFun (not_not.1 fun H => e.1 ⟨⟨x, e.2⟩, H, rfl⟩) (V₀ v, a)
      simp only [ev_natCast_eq_pow_mul_powerSum] at e'
      rw [powerSum_map_pow, powerSum_map_pow, hi₀ x (hD.2.2.2.1 x e.2)]
      exact (mul_left_cancel₀ (pow_ne_zero _ hsq) e').symm)
    have q3 := q2 fun c' h => (c1 A).2 c0 c' fun V hV => h V (by rwa [← hT])
    have q4 := (hTW ka K (one ka K) _ (k + 1) h1 (by omega) inferInstance D D.N hD (pb_one_self _) sq c A Φ hs0 hΦ eA).1.1
      ((hA1.1 _).2 ⟨i, fun V hV => (q1 V ((nS V).1 hV)).symm⟩)
    have q5 : c = 1 := by simpa [Nat.Coprime.gcd_eq_one hco] using pow_gcd_eq_one.2 ⟨q3, q4⟩
    refine hA1.2.1 i i₀ fun V hV => ?_
    rw [q1 V ((nS V).1 hV), ← hi₀ V hV, q5]; simp [Sat.tw]
  · refine hA'.2.1 i i' fun V hV => (hO l X.kb X.L C' _ j _ hC' (hp ▸ hl) hs1 (k + 1) _ _ (cu' i) (cu' i')).1
      ((((hi.image Subtype.val).union D.T.finite_toSet).biUnion fun x _ => Set.finite_of_ncard_ne_zero (hg x)).subset fun W h => ?_) V ((nS' V).1 hV)
    obtain ⟨x, hW, -⟩ := (hu W).1
    refine Set.mem_biUnion (x := x) ?_ hW
    by_contra e
    simp only [Set.mem_union, not_or, Finset.mem_coe] at e
    refine h (newton_multiset_eq_of_card_eq_of_powerSums_eq (by rw [cusp_satake_card (cu' i) (oS x e.2 W hW), cusp_satake_card (cu' i') (oS x e.2 W hW)]) fun a => ?_)
    have e' := congrFun (not_not.1 fun H => e.1 ⟨⟨x, e.2⟩, H, rfl⟩) (W, a)
    simp only [ev_natCast_eq_pow_mul_powerSum, hv2 x W hW] at e'
    exact mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hsq)) e'
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
