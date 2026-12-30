import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.Part02
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterTwists.ChangeOfChart
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ConstantsInValuationRing
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ComapNeTop
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.FunctionalEquationPowerSeries
open HE Cv Cv.GodementJacquetCoefficient B2 ConverseTheoremTwists
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem gj {Om : Type} [Field Om] {gen om} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {D : B.HDiv ka K} {y : P ka K} {m k : ℕ} (E : HeckeEigenvalueFrame gen (D - (2 * m) • FunctionFieldLFunctionRoots.fD {y}) om ψ pi)
    (hι : Nonempty (Om ≃+* ℂ)) {sq : Om} (hs : sq ^ 2 = Nat.card ka) (Dy : D y = 0) {T : Finset (P ka K)} (yT : y ∉ T) {φ : Fam ka K (k + 1) → Om} {A : Sat ka K Om} (hφ : Eig sq (pl T) φ A)
    {ch₁ ch₂} (W₁ : IsSplitPlaceCharacterData (D - (2 * m) • FunctionFieldLFunctionRoots.fD {y}) om ψ pi {y} m ch₁) (W₂ : IsSplitPlaceCharacterData (D - (2 * m) • FunctionFieldLFunctionRoots.fD {y}) om ψ pi {y} m ch₂)
    (h12 : ∀ x ∈ T, ch₂ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = ch₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1))) :
    ∃ (a : ℤ) (Γ : PowerSeries Om), ∀ ch, ch = ch₁ ∨ ch = ch₂ → ∀ e, zc (PowerSeries.mk (PartialLSeriesCoeff ({y} ∪ T) (A.mul (chS pi ch)))) e =
      CharacterOfDet ch (pD pi (k + 1) D) * zc (PowerSeries.rescale (sq ^ 2)⁻¹ (PowerSeries.mk (PartialLSeriesCoeff ({y} ∪ T) (A.mul (chS pi ch)).inv)) * Γ) (a - e) := by
  refine E.comp hι hs (Finset.Subset.refl _) (by simpa using yT) Finset.subset_union_right (by simpa using yT) hφ (D₀ := fun _ _ => Finsupp.single y (-m))
    (U := fun V => if V = y then -1 else 0) (J := fun V => LocalCongruenceSubgroup₂ V _ m) (fun V a _ _ => Finsupp.single_eq_of_ne (by simpa using a)) (fun V a => if_neg (by simpa using a))
    (fun V a => ?_) (isAdelicFamily_pD D) (fun V => E.cg_le (by omega)) (fun V c a => (E.mem_cg (by omega)).2 (HeckeRootBoundMain.cong_mono (E.hp V) (by omega) a)) (fun ch W V a => ?_) W₁ W₂ h12
  · have : V ≠ y := fun e => a (by simp [e])
    simp [pD, fD_apply, this]
  · obtain rfl : V = y := by simpa using a
    have e' : (D - (2 * m) • FunctionFieldLFunctionRoots.fD {V}) V - -m = -m := by rw [W.2.2.1 V a]; ring
    have e : pD pi (k + 1) D V = 1 := by rw [pD, Dy]; exact WhittakerUnfolding.uniformizerDiagonal_zero₂
    simp only [Finsupp.sub_apply (D - (2 * m) • FunctionFieldLFunctionRoots.fD {V}), Finsupp.single_eq_same, e', e, if_true]
    exact ⟨E.tl_twist_at_place_of_mem W (.inr hφ) a yT, tr_S _ _⟩
theorem mul_of {Om : Type} [Field Om] (A : Sat ka K Om) {X : Sat ka K Om} {V c} (h : X V = {c}) : A.mul X V = (A V).map (c * ·) := by
  simp [Sat.mul, h, Multiset.bind_singleton, mul_comm]
theorem root_ex {Om : Type} [Field Om] [CharZero Om] [IsAlgClosed Om] {p : ℕ} (hp : p.Prime) (F : Finset Om) : ∃ (j : ℕ) (ζ : Om), ζ ^ p ^ j = 1 ∧ ζ ∉ F := by
  have : NeZero (p ^ F.card) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Om (p ^ F.card)
  obtain ⟨x, a, b⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := F) (t := Polynomial.nthRootsFinset (p ^ F.card) 1) (by
    rw [h.card_nthRootsFinset]; exact Nat.lt_pow_self hp.one_lt)
  exact ⟨_, x, (Polynomial.mem_nthRootsFinset (NeZero.pos _) 1).1 a, b⟩
theorem cross {R : Type} [CommRing R] [IsDomain R] {L₁ L₂ U₁ U₂ g₁ g₂ H₁ H₂ y₁ y₂ x₁ x₂ β β' : R} (h : L₁ * g₂ * H₁ * U₂ = L₂ * g₁ * H₂ * U₁) (h1 : L₁ * (x₁ * β') = U₁ * (y₁ * β))
    (h2 : L₂ * (x₂ * β') = U₂ * (y₂ * β)) (a : L₂ ≠ 0) (b : U₁ ≠ 0) (c : β ≠ 0) (d : β' ≠ 0) : g₁ * x₁ * (H₂ * y₂) = g₂ * x₂ * (H₁ * y₁) :=
  mul_left_cancel₀ (mul_ne_zero (mul_ne_zero a b) (mul_ne_zero c d)) (by
    linear_combination (-(x₁ * β' * y₂ * β)) * h + (g₂ * H₁ * U₂ * y₂ * β) * h1 - (g₂ * H₁ * U₁ * y₁ * β) * h2)
variable {l : ℕ} [Fact l.Prime]
theorem loc_insert {T : Finset (P ka K)} {z} (hz : z ∉ T) (A : Sat ka K (PadicAlgCl l)) : loc l ka (insert z T) A = PowerEulerPolynomial z.deg (A z) * ∏ x ∈ T, PowerEulerPolynomial x.deg (A x) := Finset.prod_insert hz
theorem at_z (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (kc : CharacterFacts) (pf : ProductFormulaForAll) (hι : Nonempty (PadicAlgCl l ≃+* ℂ)) {C : CoordinateChart K} [Fact C.p.Prime] {y z : P ka K} (j : HR.Qb →+* PadicAlgCl l) {sq : PadicAlgCl l}
    (ok : IsAdmissibleCurveCoordinates C ka {y.1}) (hl : l ≠ C.p) (hs : sq ^ 2 = ((C.p ^ C.f : ℕ) : PadicAlgCl l)) {T : Finset (P ka K)} (zT : z ∉ T) (yT : y ∉ insert z T) {k : ℕ} {φ : Fam ka K (k + 1) → PadicAlgCl l} {A}
    (hφ : Eig sq (pl T) φ A) (σ : Sys C l {V | ∃ x ∈ insert z T, x.1 = V}) (c1 : σ.c = 1) (hσ : ∀ V ∉ insert z T, σ.sat ka V = A V) (hd : (A z).card = σ.d) (A0 : 0 ∉ A z)
    (hQ : ∀ a ∈ A z, ∀ b ∈ A z, a ≠ (sq ^ 2) ^ z.deg * b) : σ.sat ka z = A z ∧ ∀ s, below s = z.1 → ∀ g : ConstantExtensionFixingSubgroup C σ.c, InertAt (g : GK K) s → σ.ρ g = 1 := by
  have := ok.2.2.1
  have hy : ∀ x : P ka K, x ∈ ({y} : Finset _) ↔ x.1 ∈ ({y.1} : ValuationSubringSet K) := fun x => Finset.mem_singleton.trans Subtype.ext_iff
  have ny : ∀ x ∈ insert z T, x ∉ ({y} : Finset _) := fun x a b => yT (Finset.mem_singleton.1 b ▸ a)
  have zz := Finset.mem_insert_self z T
  obtain ⟨_, Y, Y', hY, hW⟩ := pf l ka K C _ j sq ok hl hs _ σ ⟨z, zz⟩ ⟨y, rfl⟩ (fun x a => (hy x).not.1 (ny x a)) c1
  suffices h : A z ≤ Y z by
    obtain ⟨a, -, b⟩ := hY z zz
    have e := Multiset.eq_of_le_of_card_le h (a.trans hd.ge)
    exact (b (e ▸ hd)).imp_left fun c => c.symm.trans e.symm
  obtain ⟨i, ζ, ζ1, ζ2⟩ := root_ex ok.1 ((A z).bind fun a => (A z + Y' z).map (a / ·)).toFinset
  have p0 := pow_ne_zero i ok.1.ne_zero
  have ζ0 : ζ ≠ 0 := fun e => by rw [e, zero_pow p0] at ζ1; exact zero_ne_one ζ1
  obtain ⟨μ₁, a1, b1, d1, e1⟩ := kc.2.2.1 l ka K C _ j sq ok hl hs (insert z T) i 1 fun x a => ⟨(hy x).not.1 (ny x a), by simp⟩
  obtain ⟨μ₂, a2, b2, d2, e2⟩ := kc.2.2.1 l ka K C _ j sq ok hl hs (insert z T) i (fun x => if x = z then ζ else 1) fun x a => ⟨(hy x).not.1 (ny x a), by split_ifs <;> simp [ζ1]⟩
  choose t ht using (FunctionFieldLFunctionRoots.base_holds ka K ok.2.2.2.1).1
  let pi : P ka K → Kˣ := fun V => Units.mk0 (t V) fun h => B.Voc_unif_ne_zero V (ht V) (by simp [h])
  obtain ⟨m₀, hF⟩ := kc.2.2.2 l ka K C _ j sq ok hl hs {y} pi hy ht
  obtain ⟨m₁, P1⟩ := hW μ₁ a1
  obtain ⟨m₂, P2⟩ := hW μ₂ a2
  obtain ⟨m, hm, ch, D, as, -⟩ := kc.2.1 l ka K C _ j sq ok hl hs ∅ (m₀ μ₁ + m₀ μ₂ + m₁ + m₂ + 1) (by simp)
  obtain ⟨_, B₁, B₁', -, L1, L1', -, -, Y0, -, F1⟩ := P1 m (by omega) ch D as
  obtain ⟨_, B₂, B₂', -, L2, L2', -, -, -, -, F2⟩ := P2 m (by omega) ch D as
  obtain ⟨gen, om, ψ, be, hF⟩ := hF m ch D (by omega) as
  obtain ⟨c₁, u1, v1, w1⟩ := hF μ₁ a1 b1 (fin_range b1 p0 _ d1) (by omega)
  obtain ⟨c₂, u2, v2, w2⟩ := hF μ₂ a2 b2 (fin_range b2 p0 _ d2) (by omega)
  have E := ev_of kf kl be
  obtain ⟨-, -, -, _, _, _, -, -, -, as⟩ := as
  have Dy := ((as y _ (ht y)).1 rfl).1
  have W₁ := divisor_condition_of_character_eq E.hp (Finset.singleton_nonempty y) (by omega) (by simpa using Dy) u1 w1
  have W₂ := divisor_condition_of_character_eq E.hp (Finset.singleton_nonempty y) (by omega) (by simpa using Dy) u2 w2
  have r : ∀ x ∈ insert z T, (c₂ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) : PadicAlgCl l) = c₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) * if x = z then ζ else 1 := fun x a => by
    have a1 := v1 x (ny x a)
    have a2 := v2 x (ny x a)
    rw [mul_of _ (e1 x a)] at a1
    simp only [Pi.one_apply, one_mul, Multiset.map_id'] at a1
    rw [mul_of _ (e2 x a), a1, Multiset.map_singleton, Multiset.singleton_inj] at a2
    rw [← a2, mul_comm]
  have r1 : ∀ x ∈ T, c₂ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) = c₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single x 1)) := fun x a => Units.ext (by
    rw [r x (Finset.mem_insert_of_mem a), if_neg (ne_of_mem_of_not_mem a zT), mul_one])
  have r2 := r z zz
  rw [if_pos rfl] at r2
  have hs' : sq ^ 2 = Nat.card ka := by rw [hs, ok.2.1]
  obtain ⟨a, Γ, G⟩ := gj E hι hs' Dy (fun a => yT (Finset.mem_insert_of_mem a)) hφ W₁ W₂ r1
  have z1 : z ∉ {y} ∪ T := Finset.notMem_union.2 ⟨ny z zz, zT⟩
  have hS : ∀ V : P ka K, V.1 ∉ ({y.1} ∪ {V | ∃ x ∈ insert z T, x.1 = V} : ValuationSubringSet K) ↔ V ≠ z ∧ V ∉ {y} ∪ T := fun V => by
    rw [Set.mem_union, ← hy, val_mem_sS_iff_mem]; simp; tauto
  have hA : ∀ (μ : Sys C l {y.1}) (c : FunctionFieldLFunctionRoots.Ide ka K →* (PadicAlgCl l)ˣ), (∀ V ∉ ({y} : Finset _), (ch.sat ka).mul (μ.sat ka) V = chS pi c V) → ∀ V, V ≠ z → V ∉ {y} ∪ T →
      (σ.sat ka).mul ((ch.sat ka).mul (μ.sat ka)) V = A.mul (chS pi c) V := fun μ c h V a b => by
    rw [Finset.notMem_union] at b
    rw [mul_of _ (h V b.1), mul_chS_apply_eq_map, hσ V (by simp [a, b.2])]
  have dz := E.deg_ne z
  have c0 := (c₁ (FunctionFieldLFunctionRoots.piE pi (Finsupp.single z 1))).ne_zero
  have q0 := pow_ne_zero 2 (E.sq_ne hs')
  have k1 := rem E z1 L1 hS (hA _ _ v1)
  have k2 := rem E z1 L2 hS (hA _ _ v2)
  have k3 := rem (A := (A.mul (chS pi c₁)).inv) E z1 L1' hS fun V a b => congrArg (Multiset.map (·⁻¹)) (hA _ _ v1 V a b)
  have k4 := rem (A := (A.mul (chS pi c₂)).inv) E z1 L2' hS fun V a b => congrArg (Multiset.map (·⁻¹)) (hA _ _ v2 V a b)
  have key := two dz q0 (w_ne (isAdelicFamily_pD D)) (w_ne (isAdelicFamily_pD D)) (by simpa [mul_chS_apply_eq_map] using A0) (by simpa [mul_chS_apply_eq_map] using A0) L1'.1 L2'.1
    k1 k2 k3 k4
    (G _ (.inl rfl)) (G _ (.inr rfl))
  have β : ∀ X : Sat ka K (PadicAlgCl l), ∏ x ∈ T, PowerEulerPolynomial x.deg (X.mul ((ch.sat ka).mul (μ₂.sat ka)) x) = ∏ x ∈ T, PowerEulerPolynomial x.deg (X.mul ((ch.sat ka).mul (μ₁.sat ka)) x) := fun X =>
    Finset.prod_congr rfl fun x a => by rw [mul_of _ (v1 x (ny x (Finset.mem_insert_of_mem a))), mul_of _ (v2 x (ny x (Finset.mem_insert_of_mem a))), r1 x a]
  have n0 : ∀ X : Sat ka K (PadicAlgCl l), ∏ x ∈ T, PowerEulerPolynomial x.deg (X x) ≠ 0 := fun X => Finset.prod_ne_zero_iff.2 fun x _ => Ld_ne_zero (E.deg_ne x) _
  have l1 : ∀ B : Multiset (PadicAlgCl l), (B.map fun b => 1 - Polynomial.C (sq ^ 2 / b) * Polynomial.X).prod = PowerEulerPolynomial 1 (B.map (sq ^ 2 / ·)) := fun B => by simp [PowerEulerPolynomial]
  rw [prod_one_sub_eq_powerEulerPolynomial_one, l1, loc_insert zT, loc_insert zT, mul_of _ (v1 z (ny z zz)), mul_of _ (v1 z (ny z zz))] at F1
  rw [prod_one_sub_eq_powerEulerPolynomial_one, l1, loc_insert zT, loc_insert zT, mul_of _ (v2 z (ny z zz)), mul_of _ (v2 z (ny z zz)), β, β] at F2
  rw [mul_chS_apply_eq_map, mul_chS_apply_eq_map] at key
  have fin := cross key F1 F2 (Ld_ne_zero one_ne_zero _) (Ld_ne_zero one_ne_zero _) (n0 _) (n0 _)
  simp only [← powerEulerPolynomial_add, r2] at fin
  refine le_of (Y' := Y' z) (ζ := ζ) c0 hQ (fun a ha b hb e => ζ2 ?_) ?_
  · have : b ≠ 0 := fun e' => A0 (by simpa [e, e'] using ha)
    simp only [Multiset.mem_toFinset, Multiset.mem_bind, Multiset.mem_map]
    exact ⟨a, ha, b, hb, by rw [e]; field_simp⟩
  · have := powerEulerPolynomial_injective dz (by simp [A0, Y0, ζ0, E.sq_ne hs']) (by simp [A0, Y0, ζ0, E.sq_ne hs']) fin
    simpa only [Multiset.map_add, Multiset.map_map, Function.comp_def, mul_assoc, mul_left_comm ((sq ^ 2) ^ z.deg)] using this
end FunctionalEquationPowerSeries
open HE Cv B2 FunctionalEquationPowerSeries
theorem j4a_holds : J4a := by
  intro oc ks kf kl kc rs pf l _ ka K _ _ _ C _ S j sq ok hl hs k A S' R cu fS c1 hR
  have := ok.2.2.1
  have := FunctionFieldLFunctionRoots.infPl_holds ka K ok.2.2.2.1
  have : Algebra.IsAlgebraic ℚ HR.Qb := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ι, -⟩ := oc l j (IsAlgClosed.lift (R := ℚ) (M := ℂ) (S := HR.Qb)).toRingHom
  obtain ⟨-, r2, -, r4⟩ := rs l ka K C S j sq ok hl hs
  replace r2 := r2 k A cu
  replace r4 := (r4 k A cu ι 1 1 le_rfl one_pos).1
  obtain ⟨k1, φ, N, cf, g0, hN⟩ := cu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
  obtain ⟨Z, hZ⟩ := ((ok.2.2.2.2.1.union fS).preimage (f := fun V : P ka K => V.1) Subtype.val_injective.injOn).exists_finset_coe
  replace hZ : ∀ V, V ∈ Z ↔ V.1 ∈ S ∨ V.1 ∈ S' := fun V => by rw [← Finset.mem_coe, hZ]; rfl
  have key : ∀ z : P ka K, z.1 ∉ S → R.sat ka z = A z ∧ ∀ s, below s = z.1 → ∀ g : ConstantExtensionFixingSubgroup C R.c, InertAt (g : GK K) s → R.ρ g = 1 := fun z hz => by
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert z (Z.erase z))
    have o : ∀ V ∉ insert z (Z.erase z), V.1 ∉ S ∧ V.1 ∉ S' := fun V a => not_or.1 ((hZ V).not.1 fun b => a (Finset.insert_erase_subset _ _ b))
    obtain ⟨m, t, ok'⟩ := chart ks.1 ok (Set.finite_singleton y.1) ⟨y, rfl⟩
    have d : k + 1 = R.d := by
      have e := (hN y (o y hy).1).2.1
      rw [← hR y (o y hy).2, Sys.sat] at e
      split_ifs at e
      · rw [← e, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      · simp at e
    refine at_z (C := ⟨C.p, C.f, m, t⟩) kf kl kc pf ⟨ι⟩ j ok' hl hs (Finset.notMem_erase z Z) hy (φ := φ) ⟨N, cf, g0, fun V a => hN V fun b => a ⟨V, Finset.mem_erase.2 ⟨fun e => hz (e ▸ b), (hZ V).2 (.inl b)⟩, rfl⟩⟩
      (mv R m t _ fun s a b => R.unr s a (o ⟨below s, FunctionFieldLFunctionRoots.constantsMemValuationRing_holds ka K _, FunctionFieldLFunctionRoots.cComapNeTop_holds K K s a⟩ fun c => b ⟨_, c, rfl⟩).2) c1 (fun V a => hR V (o V a).2)
      ((hN z hz).2.1.trans d) (fun a => ((r2 z hz).1 0 a).2 rfl) fun a ha b hb e => ?_
    obtain ⟨c, hc, e'⟩ := Multiset.mem_map.1 (((r2 z hz).2 ι).ge |> Multiset.mem_of_le <| Multiset.mem_map_of_mem _ hb)
    have i1 := r4 z hz a ha
    have i2 := r4 z hz c hc
    rw [← RCLike.norm_conj, e'] at i2
    have := mul_lt_mul'' i1 i2 (norm_nonneg _) (norm_nonneg _)
    rw [← norm_mul, ← map_mul, e, mul_inv_cancel_right₀ ((r2 z hz).1 b hb).2, map_pow, map_pow, norm_pow, norm_pow, pow_two, mul_pow] at this
    exact this.false
  exact ⟨mv R C.m C.t S fun s a b => (key ⟨below s, FunctionFieldLFunctionRoots.constantsMemValuationRing_holds ka K _, FunctionFieldLFunctionRoots.cComapNeTop_holds K K s a⟩ b).2 s rfl, c1, rfl, HEq.rfl, fun V a => (key V a).1⟩
end PadicSections.G.FunctionFieldLanglands
