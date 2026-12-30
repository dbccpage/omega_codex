import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SupportCounts
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.MackeyEulerFactors
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {F K : Fld} [NumberField F] [NumberField K]

theorem card_satake_eq_rank₂ (I : In) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) {w : AutomorphicTensorProduct.Pl K} (hs : SphI B w) : Multiset.card (satI B w) = rank B := by
  obtain ⟨Y, -, e1, e2⟩ := exists_small_exponents_of_spherical I B w uB hs
  have r1 := CuspFormLocalComponents₂.rank_isobaricSupport B w
  rw [e2, rk, Multiset.map_map] at r1
  have : (Y.map (dm ∘ fun z => ch (nu (ptV K w) z))) = Y.map fun _ => 1 :=
    Multiset.map_congr rfl fun r _ => dim_charClass (nu_cont _)
  rw [this] at r1
  rw [e1, Multiset.card_map, ← r1]; simp

theorem card_tv_eq_relfinrank_mul_rank (I : In) (h : F ≤ K) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) {v : AutomorphicTensorProduct.Pl F} (hv : UnrIn h v) (hs : ∀ w ∈ ov h v, SphI B w) :
    Multiset.card (tv h B v) = F.relfinrank K * rank B := by
  have fsum : ∑ w ∈ ov h v, fd h w = F.relfinrank K := by
    have : ∑ᶠ w ∈ {w | und h w = v}, fd h w = F.relfinrank K := hv
    rwa [show {w | und h w = v} = ↑(ov h v) from Set.ext fun _ => BaseChangeAndInduction.mem_placesOver₆.symm, finsum_mem_coe_finset] at this
  rw [card_tv_eq_sum_fd_mul_card_satI, ← fsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w m => by rw [card_satake_eq_rank₂ I uB (hs w m)]

theorem unr_ae (h : F ≤ K) : ∀ᶠ v : AutomorphicTensorProduct.Pl F in cofinite, UnrIn h v := by
  obtain ⟨S₀, hS₀⟩ := ex_B₀ F K
  exact S₀.finite_toSet.eventually_cofinite_notMem.mono fun v hv =>
    V4.unrIn_of h v fun P hP e g hg => hS₀ v hv P hP e hg.1

theorem fp {M : Type*} [CommMonoid M] (h : F ≤ K) (g : AutomorphicTensorProduct.Pl K → M) (x : AutomorphicTensorProduct.Pl F) :
    ∏ᶠ (y) (_ : und h y = x), g y = ∏ y ∈ ov h x, g y := by
  rw [← finprod_mem_coe_finset]
  simp only [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆]

theorem cnt_ex {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {Y : Isob k} {Y' : Isob K} (ex : IsExactAtSplitPlaces h Y Y') {v w e}
    (he : IsSplitCompletionIso (incl h) v w e) (s : ℂ) :
    (isobaricSupport Y' w).count (ch (nu _ (-s))) = (isobaricSupport Y v).count (ch (nu _ (-s))) := by
  rw [ex v w e he, ← SplitPlaceTransport.pull_nu he (-s)]
  exact Multiset.count_map_eq_count' _ _ (pull_inj e.symm) _

theorem card_placesOver_eq_four_of_split (Q : QuadraticTowerSquare F) {v : AutomorphicTensorProduct.Pl F} (sp : Q.Spl {v}) : (ov Q.le v).card = 4 := by
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over F v
  haveI := hP
  obtain ⟨e', he⟩ := spl_ex Q sp (Finset.mem_singleton_self v) (und_plc_eq_of_under_eq Q.le P e)
  exact (sp4 Q he).2.2

theorem sum_ov_trans {E K : Fld} [NumberField E] [NumberField K] (h : F ≤ E) (h' : E ≤ K) (v : AutomorphicTensorProduct.Pl F) (g : AutomorphicTensorProduct.Pl K → ℕ) :
    ∑ x ∈ ov (h.trans h') v, g x = ∑ w ∈ ov h v, ∑ x ∈ ov h' w, g x := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := ov (h.trans h') v) (t := ov h v) (g := und h') (fun x hx => BaseChangeAndInduction.mem_placesOver₆.2 (by
    rw [← BaseChangeAndInduction.placeUnder_trans₂ h h' x]; exact BaseChangeAndInduction.mem_placesOver₆.1 hx))]
  refine Finset.sum_congr rfl fun w hw => Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, BaseChangeAndInduction.mem_placesOver₆]
  constructor
  · exact fun a => a.2
  · exact fun a => ⟨by rw [BaseChangeAndInduction.placeUnder_trans₂ h h' x, a]; exact BaseChangeAndInduction.mem_placesOver₆.1 hw, a⟩

theorem pair_mono {B B' : Finset (AutomorphicTensorProduct.Pl F)} {χ₁ χ₂ : Hecke F} (hs : B ⊆ B') (p : Pair B' χ₁ χ₂) : Pair B χ₁ χ₂ := by
  obtain ⟨a, b, p₁, n₁, p₂, n₂, c⟩ := p
  exact ⟨a, fun v m => b v (hs m), p₁, fun m => n₁ (hs m), p₂, fun m => n₂ (hs m), c⟩

theorem prod_eulerPoly_induction_square (I : In) (hc : WeakInductionBaseChangeOverBase) (hb : BCN) (tK : IsTotallyRealOrCM₂ K) (h : F ≤ K) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) (Q : QuadraticTowerSquare F) (Q' : QuadraticTowerSquare K)
    (e : Q'.k = K ⊔ Q.k) (r : Q.k.relfinrank Q'.k = F.relfinrank K) (hk : Q.k ≤ Q'.k) (B' : Finset (AutomorphicTensorProduct.Pl K)) (sp : Q'.Spl B')
    (hB' : ∀ w ∉ B', SphI B w) : ∃ (A : Isob Q.k) (B₁ : Isob Q'.k), AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.Unit B₁ ∧ IsExactAtSplitPlaces Q'.le B B₁ ∧
      rank A = F.relfinrank K * rank B ∧ (∀ᶠ x in cofinite, satI A x = (tv h B (und Q.le x)).map (· ^ fd Q.le x)) ∧
      ∀ᶠ v in cofinite, ∏ y ∈ ov (h.trans Q'.le) v, expand ℂ (fd (h.trans Q'.le) y) (AutomorphicTensorProduct.eulerPolynomial₂ (satI B₁ y)) =
        ∏ x ∈ ov Q.le v, expand ℂ (fd Q.le x) (AutomorphicTensorProduct.eulerPolynomial₂ (satI A x)) := by
  obtain ⟨B₁, w₁, x₁, u₁, -⟩ := hb K Q' B' B tK sp hB'
  have u₂ := u₁ uB
  obtain ⟨A, uA, wa⟩ := (hc Q.k Q.base Q'.k hk Q'.base).1 B₁ u₂
  have g1 : ∀ᶠ x : AutomorphicTensorProduct.Pl Q.k in cofinite, ∀ w ∈ ov h (und Q.le x), ∀ a ∈ satI B w, a ≠ 0 :=
    (eventually_iff_forall_placesOver (h := Q.le)).2 (((eventually_iff_forall_placesOver (h := h)).1 (sat_nz I B)).mono fun v H x hx => by rw [BaseChangeAndInduction.mem_placesOver₆.1 hx]; exact H)
  have sat : ∀ᶠ x in cofinite, satI A x = (tv h B (und Q.le x)).map (· ^ fd Q.le x) := by
    filter_upwards [x2.mackey h Q.le Q'.le hk e r, wa, (eventually_iff_forall_placesOver (h := hk)).1 w₁, sat_nz I A, g1] with x M W Wb nA nB
    have ht := inducedSatake_ne_zero h B _ nB
    refine SupportCharacterSeparation.eul_inj nA (fun a m => ?_) ?_
    · obtain ⟨r', m', rfl⟩ := Multiset.mem_map.1 m
      exact pow_ne_zero _ (ht r' m')
    · rw [W, fp, M (tv h B (und Q.le x)) (satI B) ht nB (eulerPoly_inducedSatake h B _)]
      exact Finset.prod_congr rfl fun y hy => by rw [Wb y hy]
  have rk : rank A = F.relfinrank K * rank B := by
    have : Infinite (AutomorphicTensorProduct.Pl Q.k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    have g2 : ∀ᶠ x : AutomorphicTensorProduct.Pl Q.k in cofinite, UnrIn h (und Q.le x) ∧ ∀ w ∈ ov h (und Q.le x), SphI B w :=
      (eventually_iff_forall_placesOver (h := Q.le)).2 (((unr_ae h).and ((eventually_iff_forall_placesOver (h := h)).1 (AutomorphicTensorProduct.sph_ev I B))).mono fun v H x hx => by
        rw [BaseChangeAndInduction.mem_placesOver₆.1 hx]; exact H)
    obtain ⟨x, a, b, c⟩ := (sat.and ((AutomorphicTensorProduct.sph_ev I A).and g2)).exists
    rw [← card_satake_eq_rank₂ I uA b, a, Multiset.card_map, card_tv_eq_relfinrank_mul_rank I h uB c.1 c.2]
  refine ⟨A, B₁, uA, u₂, x₁, rk, sat, ?_⟩
  filter_upwards [(eventually_iff_forall_placesOver (h := Q.le)).1 wa] with v W
  show ∏ y ∈ ov (Q.le.trans hk) v, expand ℂ (fd (Q.le.trans hk) y) (AutomorphicTensorProduct.eulerPolynomial₂ (satI B₁ y)) = _
  rw [prod_placesOver_trans Q.le hk v]
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [W x hx, fp, map_prod]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [expand_expand, BaseChangeAndInduction.fd_trans Q.le hk, BaseChangeAndInduction.mem_placesOver₆.1 hy]

end TotallyRealFunctoriality.QuadraticStepLifting
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {F K : Fld} [NumberField F] [NumberField K]

def InductionDescentRelation (h : F ≤ K) (B : Isob K) (Q : QuadraticTowerSquare F) (A : Isob Q.k) : Prop := AutomorphicTensorProduct.Unit A ∧ rank A = F.relfinrank K * rank B ∧
  ∃ (Q' : QuadraticTowerSquare K) (B₁ : Isob Q'.k), AutomorphicTensorProduct.Unit B₁ ∧ IsExactAtSplitPlaces Q'.le B B₁ ∧ (∀ w, Q.Spl {und h w} → Q'.Spl {w}) ∧
    ∀ᶠ v in cofinite, ∏ y ∈ ov (h.trans Q'.le) v, expand ℂ (fd (h.trans Q'.le) y) (AutomorphicTensorProduct.eulerPolynomial₂ (satI B₁ y)) =
        ∏ x ∈ ov Q.le v, expand ℂ (fd Q.le x) (AutomorphicTensorProduct.eulerPolynomial₂ (satI A x))

theorem exists_square_induced_satake (I : In) (hc : WeakInductionBaseChangeOverBase) (hb : BCN) (hv : V4) (tF : IsTotallyRealOrCM₂ F) (tK : IsTotallyRealOrCM₂ K) (h : F ≤ K) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B)
    (S : Finset (AutomorphicTensorProduct.Pl F)) : ∃ (Q : QuadraticTowerSquare F) (A : Isob Q.k), Q.Spl S ∧ Pair S Q.χ₁ Q.χ₂ ∧ InductionDescentRelation h B Q A ∧
      ∀ᶠ x in cofinite, satI A x = (tv h B (und Q.le x)).map (· ^ fd Q.le x) := by
  obtain ⟨B₀, H⟩ := sq_up tK h
  have fb : {w | ¬ SphI B w}.Finite := AutomorphicTensorProduct.sph_ev I B
  obtain ⟨T, hT⟩ : ∃ T : Finset (AutomorphicTensorProduct.Pl F), T = S ∪ B₀ ∪ fb.toFinset.image (und h) := ⟨_, rfl⟩
  obtain ⟨Q, s, p⟩ := hv F T tF
  have hST : S ⊆ T := hT ▸ fun x m => Finset.mem_union_left _ (Finset.mem_union_left _ m)
  have hB₀ : B₀ ⊆ T := hT ▸ fun x m => Finset.mem_union_left _ (Finset.mem_union_right _ m)
  obtain ⟨Q', e, r, a, b⟩ := H T Q hB₀ p
  have hk : Q.k ≤ Q'.k := e ▸ le_sup_right
  have spw : ∀ w, und h w ∈ T → Q.Spl {und h w} := fun w m v hv => by
    obtain rfl := Finset.mem_singleton.1 hv
    exact s _ m
  have sp : Q'.Spl (T.biUnion (ov h)) := fun w m => by
    obtain ⟨v, mv, mw⟩ := Finset.mem_biUnion.1 m
    have e' := BaseChangeAndInduction.mem_placesOver₆.1 mw
    exact a w (spw w (e' ▸ mv)) w (Finset.mem_singleton_self _)
  have hB' : ∀ w ∉ T.biUnion (ov h), SphI B w := fun w m => by
    by_contra c
    refine m (Finset.mem_biUnion.2 ⟨und h w, ?_, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩)
    rw [hT]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fb.mem_toFinset.2 c))
  obtain ⟨A, B₁, uA, u₁, x₁, rk, sat, eul⟩ := prod_eulerPoly_induction_square I hc hb tK h uB Q Q' e r hk _ sp hB'
  exact ⟨Q, A, fun v m => s v (hST m), pair_mono hST p, ⟨uA, rk, Q', B₁, u₁, x₁, a, eul⟩, sat⟩

theorem count_support_induction_eq_sum (I : In) (h : F ≤ K) {B : Isob K} {U : Isob F} (Q : QuadraticTowerSquare F) {A : Isob Q.k} (Q' : QuadraticTowerSquare K) {B₁ : Isob Q'.k}
    (uA : AutomorphicTensorProduct.Unit A) (u₁ : AutomorphicTensorProduct.Unit B₁) (ex₁ : IsExactAtSplitPlaces Q'.le B B₁) (ex : IsExactAtSplitPlaces Q.le U A)
    (ss : ∀ w, Q.Spl {und h w} → Q'.Spl {w})
    (eul : ∀ᶠ v in cofinite, ∏ y ∈ ov (h.trans Q'.le) v, expand ℂ (fd (h.trans Q'.le) y) (AutomorphicTensorProduct.eulerPolynomial₂ (satI B₁ y)) =
        ∏ x ∈ ov Q.le v, expand ℂ (fd Q.le x) (AutomorphicTensorProduct.eulerPolynomial₂ (satI A x))) {v : AutomorphicTensorProduct.Pl F} (sv : Q.Spl {v}) (s : ℂ) :
    (isobaricSupport U v).count (ch (nu _ (-s))) = ∑ w ∈ ov h v, (isobaricSupport B w).count (ch (nu _ (-s))) := by
  have E := aiE I.gammaComparisonOverExtensions₂ I.glob (h.trans Q'.le) Q.le u₁ uA eul v s
  rw [sum_ov_trans h Q'.le v] at E
  have L : ∀ w ∈ ov h v, ∑ y ∈ ov Q'.le w, (isobaricSupport B₁ y).count (ch (nu _ (-s))) = 4 * (isobaricSupport B w).count (ch (nu _ (-s))) := fun w hw => by
    have sw : Q'.Spl {w} := ss w (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact sv)
    rw [Finset.sum_congr rfl (g := fun _ => (isobaricSupport B w).count (ch (nu _ (-s)))) fun y hy => by
      obtain ⟨e, he⟩ := spl_ex Q' sw (Finset.mem_singleton_self w) (BaseChangeAndInduction.mem_placesOver₆.1 hy)
      exact cnt_ex ex₁ he s, Finset.sum_const, card_placesOver_eq_four_of_split Q' sw, smul_eq_mul]
  have R : ∑ x ∈ ov Q.le v, (isobaricSupport A x).count (ch (nu _ (-s))) = 4 * (isobaricSupport U v).count (ch (nu _ (-s))) := by
    rw [Finset.sum_congr rfl (g := fun _ => (isobaricSupport U v).count (ch (nu _ (-s)))) fun x hx => by
      obtain ⟨e, he⟩ := spl_ex Q sv (Finset.mem_singleton_self v) (BaseChangeAndInduction.mem_placesOver₆.1 hx)
      exact cnt_ex ex he s, Finset.sum_const, card_placesOver_eq_four_of_split Q sv, smul_eq_mul]
  rw [Finset.sum_congr rfl L, R, ← Finset.mul_sum] at E
  omega

end TotallyRealFunctoriality.QuadraticStepLifting

namespace TotallyRealFunctoriality

theorem weak_induction_real_or_cm (I : AutomorphicTensorProduct.In) (hc : WeakInductionBaseChangeOverBase) (hb : BCN) (hd : DescentFromSplitSquares) (hv : V4) : WeakInductionRealOrCM := by
  intro F K _ _ h tF tK B uB
  obtain ⟨U, hU⟩ := hd F (QuadraticStepLifting.tv h B) (QuadraticStepLifting.InductionDescentRelation h B) tF fun S => by
    obtain ⟨Q, A, a, b, c, d⟩ := QuadraticStepLifting.exists_square_induced_satake I hc hb hv tF tK h uB S
    exact ⟨Q, A, a, b, c, d⟩
  have uU : AutomorphicTensorProduct.Unit U := by
    obtain ⟨Q, A, -, -, R, -, -, -, u, -⟩ := hU ∅
    exact u R.1
  refine ⟨U, uU, ?_⟩
  filter_upwards [QuadraticStepLifting.unr_ae h, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (AutomorphicTensorProduct.sph_ev I B)] with v hu hs
  obtain ⟨Q, A, sv, -, ⟨uA, rA, Q', B₁, u₁, x₁, ss, eul⟩, rU, -, ex, -, -⟩ := hU {v}
  have := QuadraticStepLifting.place I h uB (rU.trans rA) v hu hs (QuadraticStepLifting.count_support_induction_eq_sum I h Q Q' uA u₁ x₁ ex ss eul sv)
  rw [this.2, QuadraticStepLifting.eulerPoly_inducedSatake, QuadraticStepLifting.fp]

end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)

section
variable {x : Pt}
theorem supportCount_unramified_eq_sum (Y : Multiset ℂ) (T : Multiset (Cl x)) (s : ℂ) :
    FF (Y.map fun z => ch (nu x z)) T s = (Y.map fun z => T.count (ch (nu x (-(z + s))))).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons z Y ih =>
    have e : tw (nu x s) (ch (nu x z)) = mirrorClass (ch (nu x (-(z + s)))) := by
      rw [twist_charClass, classDual_character, BaseChangeAndInduction.nu_neg, add_comm z s, BaseChangeAndInduction.nu_add]
      exact congrArg ch (MonoidHom.ext fun a => by simp)
    have o : FF {ch (nu x z)} T s = T.count (ch (nu x (-(z + s)))) := by
      rw [FF, Multiset.map_singleton, scalarProduct_singleton_left, e, Multiset.count_map_eq_count' _ _ classDual_injective]
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ← ih, ← o, ← twistDualCount_add_left, Multiset.singleton_add]

theorem grp {G : Type*} [CommGroup G] (a b m : G) : a⁻¹ * b = m ↔ a = m⁻¹ * b := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem char_norm_neg_add_eq_iff (z s : ℂ) (μ : Chr x) (c : Continuous μ) : ch (nu x (-(z + s))) = ch μ ↔ ch (nu x z) = ch (μ⁻¹ * nu x (-s)) := by
  rw [charClass_injective.eq_iff, charClass_injective.eq_iff, neg_add, BaseChangeAndInduction.nu_add, BaseChangeAndInduction.nu_neg z]
  exact grp (G := Chr x) _ _ _

theorem cnt_one (Y : Multiset ℂ) (s : ℂ) (μ : Chr x) (c : Continuous μ) :
    (Y.map fun z => ({ch μ} : Multiset (Cl x)).count (ch (nu x (-(z + s))))).sum =
      (Y.map fun z => ch (nu x z)).count (ch (μ⁻¹ * nu x (-s))) := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons z Y ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons, Multiset.count_singleton, add_comm]
    simp only [char_norm_neg_add_eq_iff z s μ c, eq_comm]
end

theorem sum_swap {ι κ : Type*} (Y : Multiset κ) (T : Finset ι) (g : ι → κ → ℕ) :
    (Y.map fun z => ∑ y ∈ T, g y z).sum = ∑ y ∈ T, (Y.map (g y)).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons a Y ih => simp [Finset.sum_add_distrib, ih]

theorem ev_tens (s t : Multiset ℂ) (X : ℂ) : SupportCharacterSeparation.ev (tens s t) X = (s.map fun a => SupportCharacterSeparation.ev t (a * X)).prod := by
  rw [tens, SupportCharacterSeparation.ev_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [SupportCharacterSeparation.ev, Multiset.map_map, Function.comp]
  exact congrArg _ (Multiset.map_congr rfl fun b _ => by ring)

theorem mk_eul {ι : Type*} (T : Finset ι) (f : ι → ℕ) (g : ι → Multiset ℂ) (t s : Multiset ℂ)
    (e : AutomorphicTensorProduct.eulerPolynomial₂ t = ∏ i ∈ T, expand ℂ (f i) (AutomorphicTensorProduct.eulerPolynomial₂ (g i))) :
    ∏ i ∈ T, expand ℂ (f i) (AutomorphicTensorProduct.eulerPolynomial₂ (tens (s.map (· ^ f i)) (g i))) = AutomorphicTensorProduct.eulerPolynomial₂ (tens s t) := Polynomial.funext fun X => by
  have et : ∀ Z, SupportCharacterSeparation.ev t Z = ∏ i ∈ T, SupportCharacterSeparation.ev (g i) (Z ^ f i) := fun Z => by
    rw [← SupportCharacterSeparation.ev_eul, e, eval_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [expand_eval, SupportCharacterSeparation.ev_eul]
  rw [eval_prod, SupportCharacterSeparation.ev_eul, ev_tens]
  simp only [expand_eval, SupportCharacterSeparation.ev_eul, ev_tens, et, Multiset.map_map, Function.comp, mul_pow]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [Finset.prod_mul_distrib, ih]

variable {F L : Fld} [NumberField F] [NumberField L]

theorem sum_supportCount_baseChange_eq (L' : GammaComparisonOverExtensions) (gl : Glob) (hL : F ≤ L) {A : Isob F} {A₁ : Isob L} (uA : AutomorphicTensorProduct.Unit A) (u₁ : AutomorphicTensorProduct.Unit A₁)
    (W : WBC hL A A₁) (θ : CF L) (uθ : θ.f.Unitary) {J : Isob F} (uJ : AutomorphicTensorProduct.Unit J) (WJ : IsWeakAutomorphicInduction hL {θ} J) (v : AutomorphicTensorProduct.Pl F) (s : ℂ) :
    ∑ y ∈ ov hL v, FF (isobaricSupport A₁ y) (supp (localComponentClass θ.f y)) s = FF (isobaricSupport A v) (isobaricSupport J v) s := by
  have e := sum_count_eq_of_eulerFactor_eventually_eq L' gl (pI hL A₁ u₁ θ uθ) (pairOfIsobaricConstituents A J uA uJ) (by
    filter_upwards [(eventually_iff_forall_placesOver (h := hL)).1 W, WJ] with v a b
    rw [prod_eulerFactor_inducedPair, prod_eulerFactor_pair_eq_tensor, ← mk_eul (ov hL v) (fd hL) (fun y => sat (θ.f.loc y)) (satI J v) (satI A v)]
    · refine Finset.prod_congr rfl fun y hy => ?_
      rw [a y hy, BaseChangeAndInduction.mem_placesOver₆.1 hy]
    · rw [b, fp]
      simp only [satI, Multiset.singleton_bind]) v s
  simpa only [sum_count_inducedPair, sum_count_pair_eq_supportCount] using e

abbrev rankOneFormOfHecke (χ : Hecke L) : CF L := cf ((Hecke.one L).cusp.tw χ) one_pos

theorem clv_oC_eq_ch_lch (gl : Glob) (χ : Hecke L) (y : AutomorphicTensorProduct.Pl L) : localComponentClass (rankOneFormOfHecke χ).f y = ch (lch χ y) := by
  show localComponentClass ((Hecke.one L).cusp.tw χ) y = _
  rw [((gl L 1 (Hecke.one L).cusp y one_pos).2.2.2.2.2.2.2.1 χ).1, localClass_hecke_one_eq_nu_zero, BaseChangeAndInduction.nu_zero, twist_charClass]
  congr 1
  exact MonoidHom.ext fun a => by simp

theorem unitary_oC_of_UH (gl : Glob) (χ : Hecke L) (u : UH χ) (y : AutomorphicTensorProduct.Pl L) : (rankOneFormOfHecke χ).f.Unitary :=
  ((gl L 1 (Hecke.one L).cusp y one_pos).2.2.2.2.2.2.2.1 χ).2 u Ar.one_unitary

theorem sum_count_baseChange_twist_eq (I : In) (hL : F ≤ L) {A : Isob F} {A₁ : Isob L} (uA : AutomorphicTensorProduct.Unit A) (u₁ : AutomorphicTensorProduct.Unit A₁)
    (W : WBC hL A A₁) (χ : Hecke L) (uθ : (rankOneFormOfHecke χ).f.Unitary) {J : Isob F} (uJ : AutomorphicTensorProduct.Unit J) (WJ : IsWeakAutomorphicInduction hL {rankOneFormOfHecke χ} J) {v : AutomorphicTensorProduct.Pl F}
    {Y : Multiset ℂ} (hY : isobaricSupport A v = Y.map fun z => ch (nu _ z)) (s : ℂ) :
    ∑ y ∈ ov hL v, (isobaricSupport A₁ y).count (ch ((lch χ y)⁻¹ * nu _ (-s))) =
      ∑ y ∈ ov hL v, (Y.map fun z => ch (nu (ptV L y) z)).count (ch ((lch χ y)⁻¹ * nu _ (-s))) := by
  have gl := I.glob
  have c : ∀ y, Continuous (lch χ y) := fun y => χ.loc_cont y
  have sp : ∀ y, supp (localComponentClass (rankOneFormOfHecke χ).f y) = {ch (lch χ y)} := fun y => by rw [clv_oC_eq_ch_lch gl, (cuspidal_charClass (c y)).supp]
  have e := sum_supportCount_baseChange_eq I.gammaComparisonOverExtensions₂ gl hL uA u₁ W (rankOneFormOfHecke χ) uθ uJ WJ v s
  simp only [sp, FF_singleton_ch_eq_count] at e
  rw [e, hY, supportCount_unramified_eq_sum]
  have a : ∀ z : ℂ, (isobaricSupport J v).count (ch (nu _ (-(z + s)))) =
      ∑ y ∈ ov hL v, ({ch (lch χ y)} : Multiset (Cl (ptV L y))).count (ch (nu _ (-(z + s)))) := fun z => by
    have := aiE I.gammaComparisonOverExtensions₂ gl hL (le_refl F) (B := {rankOneFormOfHecke χ}) (A := J) (fun _ m => Multiset.mem_singleton.1 m ▸ uθ) uJ (by
      filter_upwards [WJ] with v b
      rw [Ar.placesOver_refl₃, Finset.prod_singleton, Ar.fd_refl, expand_one, b, fp]) v (z + s)
    rw [Ar.placesOver_refl₃, Finset.sum_singleton] at this
    rw [← this]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [isobaricSupport, Multiset.singleton_bind, sp]
  simp only [a]
  rw [sum_swap]
  exact Finset.sum_congr rfl fun y _ => cnt_one Y s _ (c y)

end TotallyRealFunctoriality.QuadraticStepLifting
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

theorem nu_fin {x : Pt} {z : ℂ} {n : ℕ} (hz : ((SymplecticTransfer.qv x.v : ℂ) ^ (-z)) ^ n = 1) (a) : (nu x z a) ^ n = 1 := Units.ext (by
  rw [Units.val_pow_eq_pow_val, Units.val_one, E.coe_normQuasicharacter, show (-(E.F.od a : ℂ) * z) = (E.F.od a : ℂ) * (-z) by ring,
    Complex.cpow_int_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
    show (x.q : ℂ) = (SymplecticTransfer.qv x.v : ℂ) by exact_mod_cast ClassFieldsTheory.H.residueCard_cast_eq x, hz, one_zpow])

variable {F L : Fld} [NumberField F] [NumberField L]

theorem count_baseChange_isolated_place (I : In) (hL : F ≤ L) (ha : ∀ B : Isob L, AutomorphicTensorProduct.Unit B → ∃ J : Isob F, AutomorphicTensorProduct.Unit J ∧ IsWeakAutomorphicInduction hL B J) {A : Isob F} {A₁ : Isob L}
    (uA : AutomorphicTensorProduct.Unit A) (u₁ : AutomorphicTensorProduct.Unit A₁) (W : WBC hL A A₁) {v : AutomorphicTensorProduct.Pl F} {Y : Multiset ℂ} (hY : isobaricSupport A v = Y.map fun z => ch (nu _ z))
    {y₀ : AutomorphicTensorProduct.Pl L} (hy : y₀ ∈ ov hL v) {ξ : Chr (ptV L y₀)} (c : Continuous ξ) {n : ℕ} (n0 : 0 < n) (hn : ∀ a, ξ a ^ n = 1) (s : ℂ) :
    (isobaricSupport A₁ y₀).count (ch (ξ⁻¹ * nu _ (-s))) +
        ∑ y ∈ (ov hL v).erase y₀, (isobaricSupport A₁ y).count (ch ((1 : Chr (ptV L y))⁻¹ * nu _ (-s))) =
      (Y.map fun z => ch (nu (ptV L y₀) z)).count (ch (ξ⁻¹ * nu _ (-s))) +
        ∑ y ∈ (ov hL v).erase y₀, (Y.map fun z => ch (nu (ptV L y) z)).count (ch ((1 : Chr (ptV L y))⁻¹ * nu _ (-s))) := by
  obtain ⟨χ, f, e1, e2⟩ := SupportCharacterSeparation.exists_heckeChar_loc_eq_of_finiteOrder (ov hL v) hy c n0 hn
  have u := SupportCharacterSeparation.isUnitaryHeckeCharacter_of_finiteOrder f
  have uθ := unitary_oC_of_UH I.glob χ u y₀
  obtain ⟨J, uJ, WJ⟩ := ha {rankOneFormOfHecke χ} fun _ m => Multiset.mem_singleton.1 m ▸ uθ
  have e := sum_count_baseChange_twist_eq I hL uA u₁ W χ uθ uJ WJ hY s
  rw [← Finset.add_sum_erase _ _ hy, ← Finset.add_sum_erase _ _ hy] at e
  have l0 : lch χ y₀ = ξ := e1
  have l1 : ∀ y ∈ (ov hL v).erase y₀, lch χ y = 1 := fun y m => e2 y (Finset.mem_of_mem_erase m) (Finset.ne_of_mem_erase m)
  have s1 : ∑ y ∈ (ov hL v).erase y₀, (isobaricSupport A₁ y).count (ch ((lch χ y)⁻¹ * nu _ (-s))) =
      ∑ y ∈ (ov hL v).erase y₀, (isobaricSupport A₁ y).count (ch ((1 : Chr (ptV L y))⁻¹ * nu _ (-s))) :=
    Finset.sum_congr rfl fun y m => by rw [l1 y m]
  have s2 : ∑ y ∈ (ov hL v).erase y₀, (Y.map fun z => ch (nu (ptV L y) z)).count (ch ((lch χ y)⁻¹ * nu _ (-s))) =
      ∑ y ∈ (ov hL v).erase y₀, (Y.map fun z => ch (nu (ptV L y) z)).count (ch ((1 : Chr (ptV L y))⁻¹ * nu _ (-s))) :=
    Finset.sum_congr rfl fun y m => by rw [l1 y m]
  rw [l0, s1, s2] at e
  exact e

theorem count_support_baseChange_eq (I : In) (hL : F ≤ L) (ha : ∀ B : Isob L, AutomorphicTensorProduct.Unit B → ∃ J : Isob F, AutomorphicTensorProduct.Unit J ∧ IsWeakAutomorphicInduction hL B J) {A : Isob F} {A₁ : Isob L}
    (uA : AutomorphicTensorProduct.Unit A) (u₁ : AutomorphicTensorProduct.Unit A₁) (W : WBC hL A A₁) {v : AutomorphicTensorProduct.Pl F} {Y : Multiset ℂ} (hY : isobaricSupport A v = Y.map fun z => ch (nu _ z))
    {y₀ : AutomorphicTensorProduct.Pl L} (hy : y₀ ∈ ov hL v) (u : ℂ) :
    (isobaricSupport A₁ y₀).count (ch (nu _ u)) = (Y.map fun z => ch (nu (ptV L y₀) z)).count (ch (nu _ u)) := by
  set S := isobaricSupport A₁ y₀ + Y.map fun z => ch (nu (ptV L y₀) z) with hS
  let ζ : ℕ → ℂ := fun n => Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ))
  have p := fun n : ℕ => Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero
  have z0 : ∀ n, ζ n ≠ 0 := fun n => Complex.exp_ne_zero _
  let g : ℕ → Cl (ptV L y₀) := fun n => ch (nu (ptV L y₀) (SupportCharacterSeparation.lq y₀ (ζ n) + u))
  have inj : Function.Injective g := fun n m e => by
    have := (ch_nu_eq_iff_cpow_neg_eq (x := ptV L y₀)).1 e
    have e' : (SymplecticTransfer.qv y₀ : ℂ) ^ (-(SupportCharacterSeparation.lq y₀ (ζ n) + u)) = (SymplecticTransfer.qv y₀ : ℂ) ^ (-(SupportCharacterSeparation.lq y₀ (ζ m) + u)) := this
    rw [SupportCharacterSeparation.qPow_neg_add, SupportCharacterSeparation.qPow_neg_add, SupportCharacterSeparation.lq_spec y₀ (z0 n), SupportCharacterSeparation.lq_spec y₀ (z0 m)] at e'
    have e3 := mul_right_cancel₀ (SupportCharacterSeparation.qPow_ne_zero y₀ _) e'
    have q := p m
    rw [show Complex.exp (2 * Real.pi * Complex.I / (m + 1 : ℕ)) = ζ n from e3.symm] at q
    exact Nat.succ_injective ((p n).unique q)
  obtain ⟨a, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective inj).exists_notMem_finset S.toFinset
  have hn' : g n ∉ S := fun m => hn (Multiset.mem_toFinset.2 m)
  let ξ : Chr (ptV L y₀) := nu _ (-SupportCharacterSeparation.lq y₀ (ζ n))
  have eξ : ξ⁻¹ * nu (ptV L y₀) (-(-u)) = nu _ (SupportCharacterSeparation.lq y₀ (ζ n) + u) := by
    show (nu (ptV L y₀) (-SupportCharacterSeparation.lq y₀ (ζ n)))⁻¹ * _ = _
    rw [neg_neg, BaseChangeAndInduction.nu_neg, BaseChangeAndInduction.nu_add]
    exact MonoidHom.ext fun a => by simp
  have fin : ∀ a, ξ a ^ (n + 1) = 1 := nu_fin (x := ptV L y₀) (z := -SupportCharacterSeparation.lq y₀ (ζ n)) (by
    show ((SymplecticTransfer.qv y₀ : ℂ) ^ (- -SupportCharacterSeparation.lq y₀ (ζ n))) ^ (n + 1) = 1
    rw [Complex.cpow_neg, SupportCharacterSeparation.lq_spec y₀ (z0 n), inv_pow, (p n).pow_eq_one, inv_one])
  have a1 := count_baseChange_isolated_place I hL ha uA u₁ W hY hy (ξ := ξ) (nu_cont _) n.succ_pos fin (-u)
  have a2 := count_baseChange_isolated_place I hL ha uA u₁ W hY hy (ξ := 1) continuous_const one_pos (fun _ => one_pow _) (-u)
  rw [eξ] at a1
  have c1 : (isobaricSupport A₁ y₀).count (g n) = 0 := Multiset.count_eq_zero_of_notMem fun m => hn' (Multiset.mem_add.2 (.inl m))
  have c2 : (Y.map fun z => ch (nu (ptV L y₀) z)).count (g n) = 0 :=
    Multiset.count_eq_zero_of_notMem fun m => hn' (Multiset.mem_add.2 (.inr m))
  have e1 : (1 : Chr (ptV L y₀))⁻¹ * nu _ (-(-u)) = nu _ u := by
    rw [neg_neg]; exact MonoidHom.ext fun a => by simp
  rw [e1] at a2
  show _ = _
  have a1' : (isobaricSupport A₁ y₀).count (g n) + _ = (Y.map fun z => ch (nu (ptV L y₀) z)).count (g n) + _ := a1
  rw [c1, c2, zero_add, zero_add] at a1'
  rw [a1'] at a2
  omega

theorem satake_baseChange_of_split (I : In) {K : Fld} [NumberField K] (h : F ≤ K) (Q : QuadraticTowerSquare K)
    (ha : ∀ B : Isob Q.k, AutomorphicTensorProduct.Unit B → ∃ J : Isob F, AutomorphicTensorProduct.Unit J ∧ IsWeakAutomorphicInduction (h.trans Q.le) B J) {A : Isob F} {A₁ : Isob Q.k} {U : Isob K}
    (uA : AutomorphicTensorProduct.Unit A) (u₁ : AutomorphicTensorProduct.Unit A₁) (rU : rank U = rank A) (W : WBC (h.trans Q.le) A A₁) (ex : IsExactAtSplitPlaces Q.le U A₁)
    {w : AutomorphicTensorProduct.Pl K} (sw : Q.Spl {w}) (hs : SphI A (und h w)) :
    satI U w = (satI A (und h w)).map (· ^ fd h w) := by
  obtain ⟨Y, hb, e1, e2⟩ := exists_small_exponents_of_spherical I A _ uA hs
  obtain ⟨P, hP, e⟩ := WeilDeligneTheory.exists_over K w
  haveI := hP
  have hy₀ : und Q.le (placeUnderMaximalIdeal₃ Q.k P) = w := und_plc_eq_of_under_eq Q.le P e
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : AutomorphicTensorProduct.Pl Q.k, und Q.le y₀ = w := ⟨_, hy₀⟩
  obtain ⟨e₀, he⟩ := spl_ex Q sw (Finset.mem_singleton_self w) hy₀
  have hy : y₀ ∈ ov (h.trans Q.le) (und h w) := BaseChangeAndInduction.mem_placesOver₆.2 (by rw [BaseChangeAndInduction.placeUnder_trans₂ h Q.le y₀, hy₀])
  have f1 := SplitPlaceTransport.residueDegree_eq_one_of_localIso he
  have qe : (SymplecticTransfer.qv y₀ : ℂ) = (SymplecticTransfer.qv w : ℂ) := by
    rw [show SymplecticTransfer.qv y₀ = SymplecticTransfer.qv w by rw [qv_eq_qv_placeUnder_pow_residueDegree Q.le y₀, f1, pow_one, hy₀]]
  have tY : (satI A (und h w)).map (· ^ fd h w) = Y.map fun z => (SymplecticTransfer.qv w : ℂ) ^ (-z) := by
    rw [e1, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => (SupportCharacterSeparation.qv_cpow_eq_qv_placeUnder_cpow_pow h w _).symm
  set t := (satI A (und h w)).map (· ^ fd h w) with ht'
  have ht : ∀ r ∈ t, r ≠ 0 := fun r m => by
    rw [tY] at m
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
    exact SupportCharacterSeparation.qPow_ne_zero w _
  have hr : rank U = Multiset.card t := by rw [rU, ht', Multiset.card_map, card_satake_eq_rank₂ I uA hs]
  have hc : ∀ r ∈ t, (isobaricSupport U w).count (ch (nu _ (SupportCharacterSeparation.lq w r))) = t.count r := fun r m => by
    have c1 := cnt_ex ex he (-SupportCharacterSeparation.lq w r)
    rw [neg_neg] at c1
    rw [← c1, count_support_baseChange_eq I (h.trans Q.le) ha uA u₁ W e2 hy, count_unramifiedChar_eq_count_cpow (x := ptV Q.k y₀)]
    show ((Y.map fun z => (SymplecticTransfer.qv y₀ : ℂ) ^ (-z))).count ((SymplecticTransfer.qv y₀ : ℂ) ^ (-SupportCharacterSeparation.lq w r)) = _
    rw [qe, ← tY, SupportCharacterSeparation.lq_spec w (ht r m)]
  have S := sup_eq I ht hr hc
  have hZ : ∀ z ∈ t.map (SupportCharacterSeparation.lq w), |z.re| < 1 / 2 := fun z m => by
    obtain ⟨r, m₁, rfl⟩ := Multiset.mem_map.1 m
    have r0 := ht r m₁
    rw [tY] at m₁
    obtain ⟨z₀, hz, rfl⟩ := Multiset.mem_map.1 m₁
    have e3 : (SymplecticTransfer.qv w : ℂ) ^ (-SupportCharacterSeparation.lq w ((SymplecticTransfer.qv w : ℂ) ^ (-z₀))) = (SymplecticTransfer.qv w : ℂ) ^ (-z₀) := SupportCharacterSeparation.lq_spec w r0
    rw [re_eq e3]
    exact hb z₀ hz
  have S' : isobaricSupport U w = (t.map (SupportCharacterSeparation.lq w)).map fun z => ch (nu (ptV K w) z) := by
    rw [Multiset.map_map]; exact S
  exact sat_of_sup I ht (SplitPlaceTransport.mem_sph I.glob hZ S') S

end TotallyRealFunctoriality.QuadraticStepLifting
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
namespace TotallyRealFunctoriality.QuadraticStepLifting
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)

variable {F K : Fld} [NumberField F] [NumberField K]

def BaseChangeDescentRelation (h : F ≤ K) (A : Isob F) (Q : QuadraticTowerSquare K) (A₁ : Isob Q.k) : Prop :=
  AutomorphicTensorProduct.Unit A₁ ∧ rank A₁ = rank A ∧ WBC (h.trans Q.le) A A₁

def tb (h : F ≤ K) (A : Isob F) (w : AutomorphicTensorProduct.Pl K) : Multiset ℂ := (satI A (und h w)).map (· ^ fd h w)

theorem exists_square_baseChange_satake (I : In) (hc : WeakInductionBaseChangeOverBase) (hb : BCN) (hv : V4) (tF : IsTotallyRealOrCM₂ F) (tK : IsTotallyRealOrCM₂ K) (h : F ≤ K) {A : Isob F} (uA : AutomorphicTensorProduct.Unit A)
    (S : Finset (AutomorphicTensorProduct.Pl K)) : ∃ (Q' : QuadraticTowerSquare K) (A₁ : Isob Q'.k), Q'.Spl S ∧ Pair S Q'.χ₁ Q'.χ₂ ∧ BaseChangeDescentRelation h A Q' A₁ ∧
      ∀ᶠ y in cofinite, satI A₁ y = (tb h A (und Q'.le y)).map (· ^ fd Q'.le y) := by
  obtain ⟨B₀, H⟩ := sq_up tK h
  have fb : {v | ¬ SphI A v}.Finite := AutomorphicTensorProduct.sph_ev I A
  obtain ⟨T, hT⟩ : ∃ T : Finset (AutomorphicTensorProduct.Pl F), T = S.image (und h) ∪ B₀ ∪ fb.toFinset := ⟨_, rfl⟩
  obtain ⟨Q, s, p⟩ := hv F T tF
  have hST : ∀ w ∈ S, und h w ∈ T := fun w m => hT ▸ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ m))
  have hB₀ : B₀ ⊆ T := hT ▸ fun x m => Finset.mem_union_left _ (Finset.mem_union_right _ m)
  obtain ⟨Q', e, r, a, b⟩ := H T Q hB₀ p
  have hk : Q.k ≤ Q'.k := e ▸ le_sup_right
  have sp : Q'.Spl S := fun w m => by
    refine a w (fun v hv => ?_) w (Finset.mem_singleton_self _)
    obtain rfl := Finset.mem_singleton.1 hv
    exact s _ (hST w m)
  have hB' : ∀ v ∉ T, SphI A v := fun v m => by
    by_contra c
    exact m (hT ▸ Finset.mem_union_right _ (fb.mem_toFinset.2 c))
  obtain ⟨A₂, w₂, -, u₂, -⟩ := hb F Q T A tF s hB'
  obtain ⟨A₁, u₁, w₁⟩ := (hc Q.k Q.base Q'.k hk Q'.base).2 A₂ (u₂ uA)
  have W : WBC (h.trans Q'.le) A A₁ := weakBaseChange_trans₃ w₂ w₁
  refine ⟨Q', A₁, sp, b S hST, ⟨u₁, rank_eq_of_weakBaseChange I.glob W, W⟩, ?_⟩
  filter_upwards [W] with y e
  rw [e, tb, Multiset.map_map, BaseChangeAndInduction.placeUnder_trans₂ h Q'.le y]
  refine Multiset.map_congr rfl fun a _ => ?_
  show a ^ fd (h.trans Q'.le) y = (a ^ fd h (und Q'.le y)) ^ fd Q'.le y
  rw [BaseChangeAndInduction.fd_trans h Q'.le, pow_mul]

end TotallyRealFunctoriality.QuadraticStepLifting

namespace TotallyRealFunctoriality

theorem weak_base_change_real_or_cm (I : AutomorphicTensorProduct.In) (hc : WeakInductionBaseChangeOverBase) (hb : BCN) (hd : DescentFromSplitSquares) (hv : V4) : WeakBaseChangeRealOrCM := by
  have ha := weak_induction_real_or_cm I hc hb hd hv
  intro F K _ _ h tF tK A uA
  obtain ⟨U, hU⟩ := hd K (QuadraticStepLifting.tb h A) (QuadraticStepLifting.BaseChangeDescentRelation h A) tK fun S => by
    obtain ⟨Q, A₁, a, b, c, d⟩ := QuadraticStepLifting.exists_square_baseChange_satake I hc hb hv tF tK h uA S
    exact ⟨Q, A₁, a, b, c, d⟩
  have uU : AutomorphicTensorProduct.Unit U := by
    obtain ⟨Q, A₁, -, -, R, -, -, -, u, -⟩ := hU ∅
    exact u R.1
  refine ⟨U, uU, ?_⟩
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (AutomorphicTensorProduct.sph_ev I A)] with w hs
  obtain ⟨Q, A₁, sw, -, ⟨u₁, rA, W⟩, rU, -, ex, -, -⟩ := hU {w}
  have tL : IsTotallyRealOrCM₂ Q.k := .inr inferInstance
  exact QuadraticStepLifting.satake_baseChange_of_split I h Q (fun B uB => ha F Q.k (h.trans Q.le) tF tL B uB) uA u₁ (rU.trans rA) W ex sw hs

end TotallyRealFunctoriality
end
end
