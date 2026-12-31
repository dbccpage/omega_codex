import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part10
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Finset Polynomial IntermediateField Module
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem p2_top {n : ℕ} (S : Submodule k (Fin n → k)) (h : ∀ t : Fin n → k, (∀ v ∈ S, ∑ i, t i * v i = 0) → t = 0) : S = ⊤ := by
  by_contra n
  obtain ⟨f, f0, f1⟩ := S.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 n)
  have := h (fun i => f fun j => if i = j then 1 else 0) fun v m => by
    have e : f v = 0 := f1 m
    rw [LinearMap.pi_apply_eq_sum_univ] at e
    simpa [mul_comm] using e
  refine f0 (LinearMap.ext fun v => ?_)
  rw [LinearMap.pi_apply_eq_sum_univ]
  exact sum_eq_zero fun i _ => by rw [congrFun this i]; simp
variable {p : ℕ} [Fact p.Prime]
theorem p2_grp [Algebra (ZMod p) k] {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (h : Nat.card {l : G →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ n) :
    ∃ (γ : Fin n → G) (l : G → Fin n → ZMod p), Function.Surjective l ∧ ∀ c : G → k, (∀ a b, c (a * b) = c a + c b) → IsLocallyConstant c → ∀ g, c g = ∑ i, l g i • c (γ i) := by
  let T : Submodule (ZMod p) (G → ZMod p) :=
    { carrier := {u | (∀ a b, u (a * b) = u a + u b) ∧ IsLocallyConstant u}
      add_mem' := fun a b => ⟨fun x y => by simp only [Pi.add_apply, a.1, b.1]; ring, a.2.add b.2⟩
      zero_mem' := ⟨by simp, IsLocallyConstant.const 0⟩
      smul_mem' := fun c _ a => ⟨fun x y => by simp only [Pi.smul_apply, a.1, smul_add], a.2.comp (c • ·)⟩ }
  have hp : p.Prime := Fact.out
  let e : T ≃ {l : G →* Multiplicative (ZMod p) // IsLocallyConstant l} :=
    ⟨fun u => ⟨MonoidHom.mk' (fun g => .ofAdd (u.1 g)) u.2.1, u.2.2⟩, fun l => ⟨fun g => (l.1 g).toAdd, l.1.map_mul, l.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_congr e] at h
  have : Finite T := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero _ hp.ne_zero)
  rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  let b := finBasisOfFinrankEq (ZMod p) T (Nat.pow_right_injective hp.two_le h)
  let l : G →* Multiplicative (Fin n → ZMod p) := MonoidHom.mk' (fun g => .ofAdd fun i => (b i).1 g) fun x y => funext fun i => (b i).2.1 x y
  have su := p2_top (AddSubgroup.toZModSubmodule p l.range.toAddSubgroup') fun t o =>
    funext (Fintype.linearIndependent_iff.1 b.linearIndependent t (Subtype.ext (funext fun g => by simpa using o _ ⟨g, rfl⟩)))
  have su : Function.Surjective fun g i => (b i).1 g := fun t => (show t ∈ AddSubgroup.toZModSubmodule p l.range.toAddSubgroup' from su ▸ trivial)
  choose γ hγ using fun i => su (Pi.single i 1)
  refine ⟨γ, _, su, fun c a lc g => ?_⟩
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff (ZMod p)]
  intro φ
  let u : T := ⟨φ ∘ c, fun x y => by simp [a], lc.comp φ⟩
  have e : ∀ g, φ (c g) = ∑ i, b.repr u i * (b i).1 g := fun g => by
    refine (congrFun (congrArg Subtype.val (b.sum_repr u)) g).symm.trans ?_
    rw [Submodule.coe_sum, Finset.sum_apply]; rfl
  rw [map_sub, map_sum, e g, sub_eq_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, e]
  simp [congrFun (hγ i), Pi.single_apply, mul_comm]
variable [CharP k p]
theorem p2_dual [Algebra (ZMod p) k] {G P : Type} [AddCommGroup P] [Module k P] {n : ℕ} {γ : Fin n → G} {l : G → Fin n → ZMod p} (su : Function.Surjective l) (c : G → Dual k P)
    (hc : ∀ g a, c g a = ∑ i, l g i • c (γ i) a) (ρ : E →ₗ[k] Dual k P) (Ω : Submodule k E) (M : AddSubmonoid E) (le : ∀ m ∈ M, m ∈ Ω) (inj : ∀ m ∈ Ω, ρ m = 0 → m = 0)
    (ker : ∀ m ∈ Ω, ∀ a, (∀ g, c g a = 0) → ρ m a = 0) (fr : ∀ a, ∃ a', (∀ g, c g a' = c g a ^ p) ∧ ∀ m ∈ M, ρ m a' = ρ m a ^ p)
    {m : Fin n → E} (mM : ∀ i, m i ∈ M) (li : LinearIndependent k m) : (M : Set E).Finite ∧ ∃ μ : G → E, Set.range μ = M ∧ ∀ g, ρ (μ g) = c g := by
  have h1 : ∀ m ∈ Ω, ρ m ∈ Submodule.span k (Set.range (c ∘ γ)) := fun m o => mem_span_of_iInf_ker_le_ker fun a z => ker m o a fun g => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Function.comp] at z
    rw [hc]; simp [z]
  have l2 : LinearIndependent k (ρ ∘ m) := li.map (Submodule.disjoint_def.2 fun x a b => inj x (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact le _ (mM i)) a) b)
  have l3 : LinearIndependent k (c ∘ γ) := linearIndependent_iff_card_le_finrank_span.2 ((linearIndependent_iff_card_le_finrank_span.1 l2).trans
    (have := Module.Finite.span_of_finite k (Set.finite_range (c ∘ γ)); Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 _ (le _ (mM i))))))
  have s2 := LinearMap.range_eq_top.1 (p2_top (LinearMap.pi (c ∘ γ)).range fun t o =>
    funext (Fintype.linearIndependent_iff.1 l3 t (LinearMap.ext fun a => by simpa using o _ ⟨a, rfl⟩)))
  have h2 : ∀ m ∈ M, ∃ t : Fin n → ZMod p, ∀ a, ρ m a = ∑ i, t i • c (γ i) a := fun m o => by
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (h1 m (le m o))
    have e : ∀ a, ρ m a = ∑ i, t i * c (γ i) a := fun a => by simp [← ht]
    have : ∀ i, ∃ u, algebraMap (ZMod p) k u = t i := fun i => by
      obtain ⟨a, ha⟩ := s2 (Pi.single i 1)
      have ha : ∀ j, c (γ j) a = if j = i then 1 else 0 := fun j => by simpa [Pi.single_apply] using congrFun ha j
      obtain ⟨a', a1, a2⟩ := fr a
      have := a2 m o
      refine (bot_le (a := (algebraMap (ZMod p) k).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self k p).2 ?_)
      simpa [e, a1, ha, (Fact.out : p.Prime).ne_zero] using this.symm
    choose u hu using this
    exact ⟨u, fun a => by simp [e, Algebra.smul_def, hu]⟩
  let mm : (Fin n → ZMod p) → E := fun t => ∑ i, algebraMap _ k (t i) • m i
  have m1 : ∀ t, mm t ∈ M := fun t => sum_mem fun i _ => by
    rw [← ZMod.natCast_zmod_val (t i), map_natCast, Nat.cast_smul_eq_nsmul]; exact nsmul_mem (mM i) _
  have i2 : ∀ a ∈ M, ∀ b ∈ M, (∀ x, ρ a x = ρ b x) → a = b := fun a u b v e =>
    sub_eq_zero.1 (inj _ (sub_mem (le a u) (le b v)) (by rw [map_sub, sub_eq_zero]; exact LinearMap.ext e))
  choose τ hτ using fun t => h2 _ (m1 t)
  have : Function.Injective τ := fun t t' e => funext fun i => (algebraMap _ k).injective
    (Fintype.linearIndependent_iffₛ.1 li _ _ (i2 _ (m1 t) _ (m1 t') fun x => by rw [hτ, hτ, e]) i)
  choose σ hσ using Finite.surjective_of_injective this
  have e : ∀ g x, ρ (mm (σ (l g))) x = c g x := fun g x => by rw [hτ, hσ, hc]
  have r : Set.range (fun g => mm (σ (l g))) = M := Set.ext fun a => ⟨by rintro ⟨g, rfl⟩; exact m1 _, fun o => by
    obtain ⟨t, ht⟩ := h2 a o
    obtain ⟨g, rfl⟩ := su t
    exact ⟨g, i2 _ (m1 _) _ o fun x => by rw [e, ht, hc]⟩⟩
  exact ⟨(Set.finite_range mm).subset (r ▸ by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩), _, r, fun g => LinearMap.ext (e g)⟩
theorem exists_pow_mul_mem_and_eq_sum_pow_prime [IsAlgClosed k] (F : Type) [Field F] [Algebra k F] [Algebra F E] [IsScalarTower k F E] [Algebra.EssFiniteType k F] (td : Algebra.trdeg k F = 1) :
    (∀ a : F, {O : ValuationSubring F | (∀ c, algebraMap k F c ∈ O) ∧ a ∉ O}.Finite) ∧ ∀ W (s : F) (r : E →ₗ[k] k), p2L W (algebraMap F E s) r → ∀ a : F,
      (∃ n, algebraMap F E a * algebraMap F E s ^ n ∈ W) ∧ ∃ b : Fin p → E, algebraMap F E a = ∑ i, b i ^ p * algebraMap F E s ^ i.1 := by
  obtain ⟨I, v, -, -, -, v1, v2, -⟩ := MarkedExtensions₂.riemannInequality_of_subspaceExtensionStatement MarkedExtensions₂.subspaceExtensionStatement_holds k F (fg_top_iff.2 ‹_›) td
  refine ⟨fun a => ?_, fun W s r h a => ⟨?_, ?_⟩⟩
  · by_cases a0 : a = 0
    · simp [a0]
    obtain ⟨D, e, -⟩ := v2 a a0
    refine (D.support.finite_toSet.image fun x => (v x).valuationSubring).subset ?_
    rintro O ⟨o, n⟩
    obtain ⟨x, rfl⟩ := v1 O (fun e => n (e ▸ trivial)) o
    exact ⟨x, Finsupp.mem_support_iff.2 fun z => n (by simp [e, z]), rfl⟩
  · have n : s⁻¹ ∉ W.comap (algebraMap F E) := by simpa using h.s0
    obtain ⟨x, e⟩ := v1 (W.comap (algebraMap F E)) (fun e => n (e ▸ trivial)) fun c => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]; exact h.c c
    rw [e, Valuation.mem_valuationSubring_iff, map_inv₀, not_le, one_lt_inv_iff₀] at n
    obtain ⟨m, hm⟩ := MarkedExtensions₂.exists_pow_mul_le_exp (y := v x a) n.2 0
    refine ⟨m, ?_⟩
    rw [← map_pow, ← map_mul, ← ValuationSubring.mem_comap, e]
    simpa [mul_comm] using hm
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨S, s1, s2⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (show S.card = 1 by simpa [td] using s1.cardinalMk_eq_trdeg)
  rw [Finset.coe_singleton] at s2
  let A := (frobenius F p).fieldRange
  have hA : ∀ z : F, z ^ p ∈ A⟮t⟯ := fun z => A⟮t⟯.algebraMap_mem ⟨_, z, rfl⟩
  have top : A⟮t⟯ = ⊤ := eq_top_iff.2 fun z _ => by
    have : CharP k⟮t⟯ p := charP_of_injective_algebraMap (algebraMap k _).injective p
    have m := mem_adjoin_simple_self k⟮t⟯ z
    rw [adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable' k⟮t⟯ F z p] at m
    refine adjoin_le_subfield _ _ (K := A⟮t⟯.toSubfield) ?_ (Set.singleton_subset_iff.2 (hA z)) m
    rintro _ ⟨y, rfl⟩
    refine adjoin_le_subfield _ _ (K := A⟮t⟯.toSubfield) ?_ (Set.singleton_subset_iff.2 (mem_adjoin_simple_self A t)) y.2
    rintro _ ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hp.pos
    rw [map_pow]; exact hA _
  have mo := monic_X_pow_sub_C (R := A) ⟨_, t, rfl⟩ hp.ne_zero
  have ae : aeval t (X ^ p - C (⟨_, t, rfl⟩ : A)) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C]; exact sub_self _
  have it : IsIntegral A t := ⟨_, mo, ae⟩
  have f1 := adjoin.finiteDimensional it
  have f2 := (adjoin.finrank it).trans_le (natDegree_le_natDegree (minpoly.min A t mo ae))
  rw [top] at f1 f2
  rw [finrank_top', natDegree_X_pow_sub_C] at f2
  have : FiniteDimensional A F := topEquiv.toLinearEquiv.finiteDimensional
  have li : LinearIndependent A fun i : Fin p => s ^ i.1 := Fintype.linearIndependent_iff.2 fun g e i => by
    choose b hb using fun i => (g i).2
    by_contra n
    have b0 : algebraMap F E (b i) ≠ 0 := fun z => n (Subtype.ext (by rw [← hb, (map_eq_zero _).1 z, map_zero]; rfl))
    have := h.bas (a := fun j => (algebraMap F E s)⁻¹ / algebraMap F E (b i) * algebraMap F E (b j)) (by
      simp only [mul_pow, mul_assoc, ← mul_sum, ← map_pow, ← map_mul, ← map_sum]
      rw [show ∑ j, b j ^ p * s ^ j.1 = 0 from e ▸ sum_congr rfl fun j _ => congrArg (· * _) (hb j)]
      simp) i
    exact h.s0 (by simpa [b0] using this)
  obtain ⟨g, e⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 
    ((li.span_eq_top_of_card_eq_finrank' (le_antisymm li.fintype_card_le_finrank (by simpa using f2))).ge (Submodule.mem_top (x := a)))
  choose b hb using fun i => (g i).2
  refine ⟨fun i => algebraMap F E (b i), ?_⟩
  simp only [← map_pow, ← map_mul, ← map_sum]
  exact congrArg _ (e ▸ sum_congr rfl fun j _ => congrArg (· * _) (hb j).symm)
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
omit [Fact p.Prime] in
theorem p2_K (X : CharPTower p) (V : OpenSubgroup X.F) (h : X.IsUnramifiedOrdinary) : ∃ K : IntermediateField X.k X.E, (∀ a, a ∈ K ↔ X.IsFixedBySubgroup₆ V a) ∧ Algebra.EssFiniteType X.k K ∧ Algebra.trdeg X.k K = 1 := by
  classical
  obtain ⟨-, -, -, -, dx, -, ⟨L, fd, hL⟩, -⟩ := h
  have ht : Transcendental X.k X.x := fun a => by
    obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
    rw [← e, X.d.map_algebraMap] at dx
    exact zero_ne_one dx
  let K : IntermediateField L X.E := (FixedPoints.subfield V.toSubgroup X.E).toIntermediateField fun a γ => (hL a).1 a.2 γ trivial
  have e : L.toSubfield = FixedPoints.subfield X.F X.E := SetLike.ext fun a => (hL a).trans ⟨fun o γ => o γ trivial, fun o γ _ => o γ⟩
  have := Fintype.ofFinite (X.F ⧸ V.toSubgroup)
  have : Module.Finite L K := Module.rank_lt_aleph0_iff.1 ((rank_le (n := Fintype.card (X.F ⧸ V.toSubgroup)) fun s li => by
    have l1 : LinearIndepOn L.toSubfield id (Subtype.val '' (s : Set K)) := LinearIndepOn.id_image (LinearIndependent.map' li K.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective))
    rw [e, ← coe_image] at l1
    have l2 : LinearIndependent X.E fun (a : s.image Subtype.val) (q : X.F ⧸ V.toSubgroup) => q.out • a.1 := by
      refine .of_comp (LinearMap.funLeft X.E X.E (QuotientGroup.mk : X.F → _)) ?_
      convert FixedPoints.linearIndependent_smul_of_linearIndependent X.F X.E l1 using 0
      refine iff_of_eq (congrArg (fun v : s.image Subtype.val → X.F → X.E => LinearIndependent X.E v) (_root_.funext fun a => _root_.funext fun g => ?_))
      obtain ⟨b, -, hb⟩ := mem_image.1 a.2
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
      change (g : X.F ⧸ V.toSubgroup).out • a.1 = g • a.1
      rw [hu, mul_smul, ← hb]
      exact congrArg _ (b.2 u)
    simpa [card_image_of_injective _ Subtype.val_injective] using l2.fintype_card_le_finrank).trans_lt Cardinal.natCast_lt_aleph0)
  have : Module.Finite X.k⟮X.x⟯ K := .trans L K
  have : IsScalarTower X.k L X.E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower X.k X.k⟮X.x⟯ K := .of_algebraMap_eq fun _ => rfl
  refine ⟨K.restrictScalars X.k, fun a => ⟨fun o γ m => o ⟨γ, m⟩, fun o γ => o γ γ.2⟩, (?_ : Algebra.EssFiniteType X.k K), (?_ : Algebra.trdeg X.k K = 1)⟩
  · have := essFiniteType_iff.2 (fg_adjoin_of_finite (F := X.k) (Set.finite_singleton X.x))
    exact .comp _ X.k⟮X.x⟯ _
  · have := IsLocalization.isAlgebraic (RatFunc X.k) (nonZeroDivisors X.k[X])
    have := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap X.k⟮X.x⟯ K).injective
    rw [← trdeg_add_eq X.k X.k⟮X.x⟯, trdeg_eq_zero (A := K), add_zero, ← (RatFunc.algEquivOfTranscendental _ ht).trdeg_eq, ← trdeg_add_eq X.k X.k[X], trdeg_eq_zero (R := X.k[X])]
    simp
end ProPGrothendieck.CurveTowers.S
