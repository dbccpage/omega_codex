import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.BlockSums.TraceDeterminant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.BlockSums.CocycleSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesTranslation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.StableSubspaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem exists_continuous_characters_of_quotient {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (U : Subgroup V) [U.Normal] (o : IsOpen (U : Set V)) (f : U.index ≠ 0) (c : ∀ a b, (a * b)⁻¹ * (b * a) ∈ U) :
    ∃ (I : Type) (_ : Fintype I) (ψ : I → V →* ℂ_[p]), ψ.Injective ∧ (∃ i, ψ i = 1) ∧ (∀ i, Continuous (ψ i) ∧ U ≤ (ψ i).ker) ∧ ∀ y, (y ∈ U → ∑ i, ψ i y = U.index) ∧ (y ∉ U → ∑ i, ψ i y = 0) := by
  let _ : CommGroup (V ⧸ U) := { (inferInstance : Group (V ⧸ U)) with
    mul_comm := fun a b => QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b => QuotientGroup.eq.2 (c a b) }
  have : Finite (V ⧸ U) := Nat.finite_of_card_ne_zero f
  have : DiscreteTopology (V ⧸ U) := QuotientGroup.discreteTopology o
  have : NeZero ((Monoid.exponent (V ⧸ U) : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have k := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (V ⧸ U) ℂ_[p]
  have : Finite (V ⧸ U →* ℂ_[p]ˣ) := Nat.finite_of_card_ne_zero (k ▸ f)
  have := Fintype.ofFinite (V ⧸ U →* ℂ_[p]ˣ)
  have e : ∀ (i : V ⧸ U →* ℂ_[p]ˣ), ∀ y ∈ U, i y = 1 := fun i y m => by rw [(QuotientGroup.eq_one_iff y).2 m, map_one]
  refine ⟨_, this, fun i => (Units.coeHom _).comp (i.comp (QuotientGroup.mk' U)), fun i j e => MonoidHom.ext fun a => QuotientGroup.induction_on a fun a => Units.ext (DFunLike.congr_fun e a), ⟨1, rfl⟩,
    fun i => ⟨(continuous_of_discreteTopology (f := fun a => (i a : ℂ_[p]))).comp QuotientGroup.continuous_mk, fun y m => congrArg Units.val (e i y m)⟩, fun y => ⟨fun m => ?_, fun m => ?_⟩⟩
  · simp [e _ y m, ← Nat.card_eq_fintype_card, k, Subgroup.index]
  · obtain ⟨i, hi⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (V ⧸ U) ℂ_[p] (mt (QuotientGroup.eq_one_iff y).1 m)
    exact sum_hom_units_eq_zero (G := V ⧸ U →* ℂ_[p]ˣ) (R := ℂ_[p]) ⟨⟨fun i => i y, rfl⟩, fun _ _ => rfl⟩ fun o => hi (Units.ext (DFunLike.congr_fun o i))
theorem continuous_monoidHom_ext_generators : ForallSurfaceLayer fun p _ _ _ _ G O _ x χ => (∀ k ∈ HomologyTrivialStabilizer₂ p G O, Continuous k ∧ (∀ a b, k (a * b) = k a * k b) ∧ (∀ y, χ (k y) = χ y) ∧ ∃ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ) ∧
    ∀ (R : Type) [Monoid R] [TopologicalSpace R] [T2Space R] (θ θ' : O →* R), Continuous θ → Continuous θ' → (∀ i, θ (x i) = θ' (x i)) → θ = θ' := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf hi hG O h x χ cr u
  refine ⟨fun k m => ?_, fun R _ _ _ θ θ' c c' e => ?_⟩
  · have j := (foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G hp pp sf hi hG O h x χ cr u k m).1
    obtain ⟨⟨_, ⟨κ, hκ, rfl⟩, hk⟩, hl⟩ := m
    exact ⟨continuous_induced_rng.2 (((hG κ hκ).1.comp continuous_subtype_val).congr fun y => (hk y).symm), fun y z => Subtype.ext (by simp [hk]),
      fun y => universal_character_eq_of_padicInt_homs_eq u (fun ψ c e => ((foxVectorStatement_holds p Q g a b G hp pp sf hi hG O h x χ cr u).2.2.2 _ ψ c e).exists) fun l c => hl l c y, j⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cr.1).isCompact
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ pp ⟨N.map O.subtype, cr.1.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  exact MonoidHom.ext (SurfaceGroupOuterActions.M.mk_dense hO u.2.1 (θ.eqLocus θ') (isClosed_eq c c') (by rintro (i | i) <;> exact e _))
section
variable {p : ℕ} [Fact p.Prime]
theorem injective_padicInt_to_padicComplex : Function.Injective (zC p) := (injective_iff_map_eq_zero _).2 fun a o => by rwa [← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at o
theorem padic_hom_eq_of_complex_homology_eq {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q} (o : IsOpen (O : Set Q)) {y z : O} (H : ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l y = l z)
    (l : O →* Multiplicative ℤ_[p]) (c : Continuous l) : l y = l z := by
  classical
  let f : Q → ℂ_[p] := fun q => if m : q ∈ O then zC p (l ⟨q, m⟩).toAdd else 0
  have e : ∀ v : O, f v = zC p (l v).toAdd := fun v => dif_pos v.2
  have k := H f ⟨?_, fun q m => dif_neg m, fun u m v n => by rw [e ⟨u, m⟩, e ⟨v, n⟩, ← map_add, ← toAdd_mul, ← map_mul, ← e]; rfl⟩
  · rw [e, e] at k
    exact injective_padicInt_to_padicComplex k
  · rw [← continuousOn_univ, ← Set.union_compl_self (O : Set Q)]
    exact ((continuousOn_iff_continuous_domRestrict (f := f)).2 ((continuous_padicInt_to_padicComplex₂.comp (continuous_toAdd.comp c)).congr fun v => (e v).symm)).union_of_isOpen
      (continuousOn_const.congr fun q m => dif_neg m) o (O.isClosed_of_isOpen o).isOpen_compl
theorem exists_linear_relation_of_mul_eq_mul {R N : Type} [CommRing R] [Nontrivial R] (f g : N → R) (H : ∀ u v, f u * g v = f v * g u) : ∃ a b : R, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ u, a * f u + b * g u = 0 := by
  by_cases e : ∀ u, f u = 0
  · exact ⟨1, 0, .inl one_ne_zero, fun u => by simp [e]⟩
  · obtain ⟨v, n⟩ := not_forall.1 e
    exact ⟨-g v, f v, .inr n, fun u => by linear_combination -H u v⟩
theorem trace_layer_eq_sum_trace_blocks {Q R K I : Type} [Group Q] [TopologicalSpace Q] [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Fintype I]
    {O O' : Subgroup Q} [O'.Normal] (le : O' ≤ O) {θ : O →* R} {Ψ : I → O →* R}
    (sh : ∀ c ∈ ContinuousTwistedCocycles (θ.comp (O'.subgroupOf O).subtype), ∃ b : I → O → R, (∀ i, b i ∈ ContinuousTwistedCocycles (Ψ i)) ∧ ∃ a, ∀ y : O'.subgroupOf O, c y = ∑ i, b i y + a * (θ y - 1))
    (cθ : Continuous θ) (ψ1 : Ψ.Injective) (θU : ∀ i, ∀ y ∈ O'.subgroupOf O, Ψ i y = θ y) {y0 : O'} (y1 : θ (Subgroup.inclusion le y0) ≠ 1) {r r' : ℕ} {π : I → (O → R) →ₗ[R] Fin r → K} {π' : (O' → R) →ₗ[R] Fin r' → K}
    (p1 : ∀ i v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles (Ψ i), v = s • π i c) (p2 : ∀ i, ∀ c ∈ ContinuousTwistedCocycles (Ψ i), π i c = 0 ↔ ∀ y, (Ψ i (Subgroup.inclusion le y0) - 1) * c y = c (Subgroup.inclusion le y0) * (Ψ i y - 1))
    (q1 : ∀ v, ∃ s : K, ∃ c ∈ ContinuousTwistedCocycles (θ.comp (Subgroup.inclusion le)), v = s • π' c)
    (q2 : ∀ c ∈ ContinuousTwistedCocycles (θ.comp (Subgroup.inclusion le)), π' c = 0 ↔ ∀ y, (θ.comp (Subgroup.inclusion le) y0 - 1) * c y = c y0 * (θ.comp (Subgroup.inclusion le) y - 1))
    {k : O → O} {k' : O' → O'} (ek : ∀ y, Subgroup.inclusion le (k' y) = k (Subgroup.inclusion le y)) {A : I → Matrix _ _ K} {B : Matrix _ _ K} (p3 : ∀ i, ∀ c ∈ ContinuousTwistedCocycles (Ψ i), c ∘ k ∈ ContinuousTwistedCocycles (Ψ i) ∧ π i (c ∘ k) = π i c ᵥ* A i)
    (q3 : ∀ c ∈ ContinuousTwistedCocycles (θ.comp (Subgroup.inclusion le)), c ∘ k' ∈ ContinuousTwistedCocycles (θ.comp (Subgroup.inclusion le)) ∧ π' (c ∘ k') = π' c ᵥ* B) : B.trace = ∑ i, (A i).trace := by
  classical
  set ι := Subgroup.inclusion le
  have cι : Continuous ι := continuous_subtype_val.subtype_mk _
  let S : (∀ i, ContinuousTwistedCocycles (Ψ i)) →ₗ[R] O' → R := LinearMap.funLeft R R ι ∘ₗ ∑ i, (ContinuousTwistedCocycles _).subtype ∘ₗ LinearMap.proj i
  have eS : ∀ c y, S c y = ∑ i, (c i).1 (ι y) := fun c y => by simp [S, LinearMap.funLeft_apply]
  have mS : ∀ c, S c ∈ ContinuousTwistedCocycles (θ.comp ι) := fun c => mem_continuousTwistedCocycles_iff₂.2 ⟨(continuous_finsetSum _ fun i _ => (mem_continuousTwistedCocycles_iff₂.1 (c i).2).1.comp cι).congr fun y => (eS c y).symm, fun y w => by
    simp only [eS, map_mul, (mem_continuousTwistedCocycles_iff₂.1 (c _).2).2, θU _ (ι y) y.2, Finset.sum_add_distrib, Finset.mul_sum, MonoidHom.comp_apply]⟩
  let q : (∀ i, ContinuousTwistedCocycles (Ψ i)) →ₗ[R] I → _ → K := LinearMap.pi fun i => π i ∘ₗ (ContinuousTwistedCocycles _).subtype ∘ₗ LinearMap.proj i
  have bz : π' (fun y => θ (ι y) - 1) = 0 := (q2 _ (character_sub_one_mem_Zc (cθ.comp cι))).2 fun _ => rfl
  have sq : ∀ v, v ∈ Submodule.span K (Set.range q) := fun v => by
      rw [← Finset.univ_sum_single v]
      refine sum_mem fun i _ => ?_
      obtain ⟨s, c, m, e⟩ := p1 i (v i)
      rw [e, Pi.single_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i ⟨c, m⟩, funext fun j => ?_⟩)
      obtain rfl | o := eq_or_ne j i
      · simp [q]
      · simp [q, o]
  obtain ⟨L, hL⟩ := exists_linearEquiv_of_ker_iff (K := K) q (π' ∘ₗ S) sq (fun v => by
      obtain ⟨s, c, m, rfl⟩ := q1 v
      let e := Subgroup.subgroupOfEquivOfLe le
      obtain ⟨β, m', α, o⟩ := sh (c ∘ e) (mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _),
          fun y w => by rw [Function.comp_apply, map_mul, (mem_continuousTwistedCocycles_iff₂.1 m).2]; rfl⟩)
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun i => ⟨β i, m' i⟩, ?_⟩)
      rw [show c = S (fun i => ⟨β i, m' i⟩) + α • fun y => θ (ι y) - 1 from funext fun y => by rw [Pi.add_apply, eS]; exact o (e.symm y), map_add, map_smul, bz, smul_zero, add_zero]
      rfl)
    fun c => by
      rw [LinearMap.comp_apply, q2 _ (mS c)]
      simp only [eS]
      refine ⟨fun o y => ?_, fun o => funext fun i => (p2 i _ (c i).2).2 (coboundary_of_sum_cocycles_distinct_characters (χ := θ) ψ1 θU (fun i => (c i).2) (y0 := ι y0) y0.2 y1 (fun w m => o ⟨w, m⟩) i)⟩
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (p2 i _ (c i).2).1 (congrFun o i) (ι y)
      rwa [θU _ (ι y) y.2, θU _ (ι y0) y0.2] at this
  exact trace_eq_sum_trace_of_vecMul L _ _ fun w => by
    induction sq w using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨c, rfl⟩ := m
      rw [hL, LinearMap.comp_apply, ← (q3 _ (mS c)).2, show (fun i => q c i ᵥ* A i) = q fun i => ⟨_, (p3 i _ (c i).2).1⟩ from funext fun i => (p3 i _ (c i).2).2.symm, hL]
      exact congrArg π' (funext fun y => by rw [Function.comp_apply, eS, eS, ek]; rfl)
    | zero => simp [funext_iff]
    | add a b _ _ s t => rw [map_add, add_vecMul, ← s, ← t, ← map_add]; exact congrArg L (funext fun i => add_vecMul ..)
    | smul a b _ s => rw [map_smul, smul_vecMul, ← s, ← map_smul]; exact congrArg L (funext fun i => smul_vecMul a (b i) (A i))
end
theorem g4_of (b1 : ProPGrothendieck.IR.B1) (sh : ProPGrothendieck.IR.AbelianQuotientLayerCocycles) (rk : ProPGrothendieck.IR.SurfaceRankInPowerSeriesRing) (r1 : ProPGrothendieck.IR.R1) (ni : ProPGrothendieck.IR.TranslateGramDetNeZero) : ProPGrothendieck.IR.G4 := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ M O O' h x χ cκ eG cO cO' le u hM ir n hn nt r2
  classical
  obtain ⟨h', x', χ', u'⟩ := universalStatement_holds p Q g a b G hp pp sf inn hG O' cO'.1
  obtain ⟨f1, f2, -, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cO u
  obtain ⟨f1', f2', -, f4'⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O' h' x' χ' cO' u'
  obtain ⟨t1, dn⟩ := continuous_monoidHom_ext_generators p Q g a b G hp pp sf inn hG O h x χ cO u
  have t1' := (continuous_monoidHom_ext_generators p Q g a b G hp pp sf inn hG O' h' x' χ' cO' u').1
  have MG : cs M ⊆ cs G := Set.image_mono fun k m => ((hM k).1 m).1
  obtain ⟨k0, γ0, i0, k1, k2⟩ := (rk p Q g a b G hp pp sf inn hG O h x χ cO u _ MG).1 ((r1 p Q g a b G hp pp sf inn hG E κ M O O' h x χ cκ eG cO cO' le u hM ir).2.2 r2)
  refine (rk p Q g a b G hp pp sf inn hG O' h' x' χ' cO' u' _ le_rfl).2 (by_contra fun H => k2 ?_)
  let N : Submonoid (Function.End O) := ⟨⟨HomologyTrivialStabilizer₂ p (cs M) O, gi_comp⟩, gi_id⟩
  let ι := Subgroup.inclusion le
  have cι : Continuous ι := continuous_subtype_val.subtype_mk _
  have n1 : ∀ (v : N) (y : O'), (v.1 (ι y) : Q) ∈ O' := fun ⟨v, ⟨_, ⟨c, m, rfl⟩, e⟩, _⟩ y => by
    rw [e]; exact cO'.2 c (hG c ((hM c).1 m).1).1 _ y.2
  let κ' : N →* Function.End O' := ⟨⟨fun v y => ⟨_, n1 v y⟩, rfl⟩, fun _ _ => rfl⟩
  have n2 : ∀ v, κ' v ∈ HomologyTrivialStabilizer₂ p (cs G) O' := fun ⟨v, ⟨_, ⟨c, m, rfl⟩, e⟩, _⟩ => ⟨⟨_, ⟨c, ((hM c).1 m).1, rfl⟩, fun y => e _⟩, fun l cl y =>
    padic_hom_eq_of_complex_homology_eq cO'.1 (fun f o => (congrArg f (e (ι y))).trans (congrFun (((hM c).1 m).2 f o) y)) l cl⟩
  have n3 : ∀ v : N, v.1 ∈ HomologyTrivialStabilizer₂ p (cs G) O := fun v => ⟨v.2.1.imp fun c m => ⟨MG m.1, m.2⟩, v.2.2⟩
  let U := O'.subgroupOf O
  have hf : ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → ∃ F : O →* Multiplicative (ZMod (p ^ n)), ∀ y : O, f y = (F y).toAdd := fun f o =>
    ⟨.mk' (fun y => .ofAdd (f y)) fun y z => o.2.2 _ y.2 _ z.2, fun _ => rfl⟩
  have hU : ∀ y : O, (∀ F : O →* Multiplicative (ZMod (p ^ n)), F y = 1) → y ∈ U := fun y e => (hn _).2 ⟨y.2, fun f o => by
    obtain ⟨F, k⟩ := hf f o
    exact (k y).trans (congrArg _ (e F))⟩
  have pw : ∀ y : O, y ^ p ^ n ∈ U := fun y => hU _ fun F => by
    rw [map_pow, ← ofAdd_toAdd (F y), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have : O'.Normal := ⟨fun y m q => cO'.2 (MulAut.conj q) (hG _ (inn ⟨q, rfl⟩)).1 y m⟩
  have oU : IsOpen (U : Set O) := cO'.1.preimage continuous_subtype_val
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen cO.1).isCompact
  have := U.quotient_finite_of_isOpen oU
  have ix : U.index ≠ 0 := U.index_ne_zero_of_finite
  obtain ⟨I, _, ψ, ψ1, ⟨j0, ψ0⟩, ψ2, ψ3⟩ := exists_continuous_characters_of_quotient (p := p) U oU ix fun y z => hU _ fun F => by
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (F z), inv_mul_cancel]
  have ψ4 : ∀ i y, ψ i y ^ p ^ n = 1 := fun i y => (map_pow _ _ _).symm.trans ((ψ2 i).2 (pw y))
  choose ev ce ee using fun i => (exists_injective_translation (fun j => ψ i (x j)) fun j => norm_sub_one_lt_one_of_pow_prime_pow_eq_one₆ (ψ4 _ _)).imp fun _ k => And.intro k.1 k.2.2
  obtain ⟨k, t, g1, g2, g3⟩ := ni p Q g a b G hp pp sf inn hG E κ M O O' h x χ cκ eG cO cO' le u hM ir nt I ψ ev n ψ1 fun i => ⟨MonoidHom.ext (ψ4 i), (ψ2 i).1, ce i, ee i⟩
  clear r2 nt ir hn hM eG cκ hG inn sf pp rk r1 ni hU hf
  have : IsDomain (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) := NoZeroDivisors.to_isDomain _
  let K := FractionRing (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h))
  let z : SurfacePowerSeriesRing p h →+* SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h) := MvPowerSeries.map (zC p)
  have cz : Continuous z := continuous_mvPowerSeries_map₂ continuous_padicInt_to_padicComplex₂
  have zi : Function.Injective z := fun f g e => MvPowerSeries.ext fun d => injective_padicInt_to_padicComplex (by simpa [z] using congrArg (coeff d) e)
  have ki : Function.Injective (algebraMap (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) K) := IsFractionRing.injective (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) K
  let θ : O →* SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h) := z.toMonoidHom.comp χ
  have cθ : Continuous θ := cz.comp u.2.2.1
  let Ψ : I → O →* SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h) := fun i => (C : ℂ_[p] →+* (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h))).toMonoidHom.comp (ψ i)
  have eθ : ∀ i, (ev i).toMonoidHom.comp χ = θ * Ψ i := fun i => dn (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) _ _ ((ce i).comp u.2.2.1) (cθ.mul (continuous_C.comp (ψ2 i).1)) fun j => by
    simp only [MonoidHom.mul_apply, θ, Ψ, z, MonoidHom.comp_apply, u.2.2.2, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, ee]
    simp [mul_comm]
  have e0 : ev j0 = z := continuous_eval_mvPowerSeries_ext (ce _) cz fun j => by simpa [ψ0, z] using ee j0 j
  have c1 : ∀ y, constantCoeff (χ y) = 1 := kl_one f1 _ (by simp)
  obtain ⟨e', ⟨ce', ee'⟩, -⟩ := f4' _ (χ.comp ι) (u.2.2.1.comp cι) fun y => c1 _
  have eθ' : (z.comp e').toMonoidHom.comp χ' = θ.comp ι := MonoidHom.ext fun y => congrArg z (DFunLike.congr_fun ee' y)
  have ΨU : ∀ i, ∀ y ∈ U, Ψ i y = 1 := fun i y m => (congrArg C ((ψ2 i).2 m)).trans (map_one _)
  have θU : ∀ i, ∀ y ∈ U, (θ * Ψ i) y = θ y := fun i y m => by rw [MonoidHom.mul_apply, ΨU i y m, mul_one]
  let y0 : O' := ⟨_, pw (x (i0 0))⟩
  have y1 : θ (ι y0) ≠ 1 := fun o => by
    have : χ (x (i0 0) ^ p ^ n) = 1 := zi (o.trans (map_one _).symm)
    rw [map_pow, u.2.2.2, ← one_pow (p ^ n)] at this
    have := eq_of_pow_eq_of_constantCoeff_eq (pow_ne_zero n (Fact.out : p.Prime).ne_zero) this (by simp) (by simp)
    simpa using congrArg (coeff (.single (i0 0) 1)) this
  choose π ρ p1 p2 p3 using fun i => exists_rep_trace_det_cohomology K u f1 (ce i) (eθ i) (eθ i ▸ f2 (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) _ (ce i)) (y0 := ι y0) (by rwa [θU i (ι y0) y0.2]) N.subtype fun v => t1 _ (n3 v)
  obtain ⟨π', ρ', q1, q2, q3⟩ := exists_rep_trace_det_cohomology K u' f1' (cz.comp ce') eθ' (eθ' ▸ f2' (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) _ (cz.comp ce')) (y0 := y0) y1 κ' fun v => t1' _ (n2 v)
  obtain ⟨w, hw⟩ : IsUnit (U.index : SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) := map_natCast (C : ℂ_[p] →+* SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) _ ▸ (Nat.cast_ne_zero.2 ix).isUnit.map C
  have tr : ∀ v, (ρ' v).trace = ∑ i, (ρ i v).trace := fun v => trace_layer_eq_sum_trace_blocks le (sh O _ U I θ Ψ w oU cθ hw ix ΨU fun y => ⟨fun m => by rw [hw, ← map_natCast C, ← (ψ3 y).1 m, map_sum]; rfl,
    fun m => by rw [← map_zero C, ← (ψ3 y).2 m, map_sum]; rfl⟩) cθ (fun i j e => ψ1 (MonoidHom.ext fun y => C_injective (mul_left_cancel₀ ((Group.isUnit y).map θ).ne_zero
      (DFunLike.congr_fun e y)))) θU y1 p1 p2 q1 q2 (fun _ => rfl) (fun i => (p3 i v).1) (q3 v).1
  clear p1 p2 q1 q2 hw w ψ1 ψ2 ψ3 ψ4 f1 f2 f1' f2' f4' dn t1
  choose J' t' δ' j' using fun v => (t1' _ (n2 v)).2.2.2
  choose w hw using fun v => (isUnit_of_isSurfaceCohomologyMatrix (j' v)).exists_left_inv
  let γ := fun v => t' v ^ (2 * h' - 2) * w v
  have eγ : ∀ v, γ v * δ' v = t' v ^ (2 * h' - 2) := fun v => by rw [mul_assoc, hw, mul_one]
  obtain ⟨α, β, nz, ln⟩ := exists_linear_relation_of_mul_eq_mul (fun v => pderiv (R := ℤ_[p]) (i0 0) (e' (γ v))) (fun v => pderiv (R := ℤ_[p]) (i0 1) (e' (γ v))) fun v v' => by
    simp only [pderiv_chain_rule ce' _ (γ _), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    have := congrArg e' (not_not.1 fun o => H ⟨κ' ∘ ![v, v'], γ ∘ ![v, v'], ![l, m], fun j => ⟨n2 _, _, _, _, j' _, eγ _⟩, o⟩)
    simp only [det_fin_two, of_apply, Function.comp_apply, cons_val_zero, cons_val_one, map_sub, map_mul, map_zero] at this
    linear_combination (pderiv (R := ℤ_[p]) (i0 0) (e' (X l)) * pderiv (R := ℤ_[p]) (i0 1) (e' (X m))) * this
  have dz : ∀ j f, pderiv (R := ℂ_[p]) j (z f) = z (pderiv (R := ℤ_[p]) j f) := fun j f => MvPowerSeries.ext fun d => by simp [z, coeff_pderiv]
  obtain ⟨φ, φ1, φ2⟩ := exists_dualNumber_hom_extending_derivation (K := K) (.mk' (fun f : (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) => z α * pderiv (R := ℂ_[p]) (i0 0) f + z β * pderiv (R := ℂ_[p]) (i0 1) f) fun f g => by simp only [map_add]; ring) fun f g => by
    simp only [AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]; ring
  replace φ2 : ∀ f, (φ (algebraMap (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) K (z f))).snd = algebraMap (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) K (z (α * pderiv (R := ℤ_[p]) (i0 0) f + β * pderiv (R := ℤ_[p]) (i0 1) f)) := fun f => by
    rw [φ2, AddMonoidHom.mk'_apply, dz, dz, map_add z, map_mul z, map_mul z]
  have : CharZero K := algebraRat.charZero _
  obtain ⟨s, hs⟩ : ∃ s, 2 * h' = s + 1 + 2 := ⟨2 * h' - 3, by have := u'.2.1.1; omega⟩
  have core := snd_eq_zero_on_block_of_sum b1 ρ (span_eq_top_of_trace_form_det_ne_zero _ (fun i => ⟨k i, g1 i⟩) (by
    refine ne_of_eq_of_ne ?_ ((map_ne_zero_iff _ ki).2 g3)
    rw [RingHom.map_det]
    congr 1
    ext i j
    obtain ⟨J, δ, o⟩ := g2 i j
    simp only [of_apply, ← map_mul, RingHom.mapMatrix_apply, map_apply, Matrix.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => ((p3 l _).2 J _ δ o).1)) φ φ1 (detMonoidHom.comp ρ') (s := s) (fun v => by
    obtain ⟨a1, a2⟩ := (q3 v).2 _ _ _ (j' v)
    rw [← tr, a1, MonoidHom.comp_apply, coe_detMonoidHom, a2]
    refine ⟨(((isUnit_of_isSurfaceCohomologyMatrix (j' v)).map _).map _).ne_zero, (map_ne_zero_iff _ ki).2 ((map_ne_zero_iff _ zi).2 fun o => ?_), algebraMap (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) K (z (e' (γ v))), ?_, by rw [φ2, ln, map_zero, map_zero]⟩
    · obtain ⟨-, o1, m, o2, -, o3, -⟩ := j' v
      have := tt_cc ce' (fun i => by simpa [u'.2.2.2, c1] using congrArg constantCoeff (DFunLike.congr_fun ee' (x' i))) (t' v)
      rw [o, map_zero, o3, map_sub, map_sub, o2, map_one, AddMonoidHom.map_trace, o1, trace_one, Fintype.card_sum, Fintype.card_fin, ← two_mul, hs] at this
      exact Nat.cast_add_one_ne_zero (R := ℤ_[p]) s (by push_cast at this; linear_combination -this)
    · simp only [RingHom.comp_apply, ← map_mul, ← map_pow, eγ, show 2 * h' - 2 = s + 1 by omega]) j0
  have fin : ∀ j, α * pderiv (R := ℤ_[p]) (i0 0) (γ0 j) + β * pderiv (R := ℤ_[p]) (i0 1) (γ0 j) = 0 := fun j => by
    obtain ⟨m, J, t, δ, o, e⟩ := k1 j
    obtain ⟨a1, a2⟩ := (p3 j0 ⟨_, m⟩).2 _ _ _ o
    have := core ⟨_, m⟩ (algebraMap (SurfaceGroupOuterActions.PS p (Fin h ⊕ Fin h)) K (z (γ0 j))) (a2 ▸ (((isUnit_of_isSurfaceCohomologyMatrix o).map _).map _).ne_zero) (by rw [a1, a2, e0, ← map_mul, ← map_mul, e, map_pow, map_pow])
    rwa [φ2, map_eq_zero_iff _ ki, map_eq_zero_iff _ zi] at this
  refine exists_vecMul_eq_zero_iff.1 ⟨![α, β], fun o => nz.elim (· (congrFun o 0)) (· (congrFun o 1)), funext fun j => ?_⟩
  simpa [vecMul, dotProduct] using fin j
end ProPGrothendieck.IR
