import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.KernelHomology.FoxVectors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.FiniteOrderTwists

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule Finsupp Matrix PowerSeries
open scoped Classical MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {U Γ : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [Group Γ] {ψ : Pt p U} (t : ψ ∈ FiniteOrderCharacters₂ p U)
include t
theorem h4_sh : ∃ (m : ℕ) (T : End ℂ_[p] (ψ.ker → ℂ_[p])) (ζ : ℂ_[p]), IsPrimitiveRoot ζ m ∧ 0 < m ∧ ψ ^ m = 1 ∧ (∀ a, ∀ c ∈ ContinuousTwistedCocycles (ψ ^ a), c ∘ (↑) ∈ T.eigenspace (ζ ^ a) ∧ c ∘ (↑) ∈ ContinuousTwistedCocycles (1 : Pt p ψ.ker)) ∧
    ∀ f ∈ ContinuousTwistedCocycles (1 : Pt p ψ.ker), ∃ c : Fin m → U → ℂ_[p], (∀ a, c a ∈ ContinuousTwistedCocycles (ψ ^ a.1)) ∧ f = ∑ a, c a ∘ (↑) := by
  have o : IsOpen (ψ.ker : Set U) := IsLocallyConstant.isOpen_fiber t 1
  have := ψ.ker.quotient_finite_of_isOpen o
  have i0 := ψ.ker.index_ne_zero_of_finite
  let φ := QuotientGroup.lift ψ.ker ψ le_rfl
  have inj : Function.Injective φ := (injective_iff_map_eq_one φ).2 fun q => QuotientGroup.induction_on q fun y e => (QuotientGroup.eq_one_iff y).2 e
  have := isCyclic_of_injective_ringHom φ inj
  obtain ⟨q, e⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := U ⧸ ψ.ker)
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  have w : ∀ y, ψ y ^ ψ.ker.index = 1 := fun y => by rw [← map_pow]; exact ψ.ker.pow_index_mem y
  refine ⟨ψ.ker.index, LinearMap.funLeft _ _ (MulAut.conjNormal q), ψ q, by rw [Subgroup.index, ← e, ← orderOf_injective φ inj]; exact .orderOf _, Nat.pos_of_ne_zero i0, MonoidHom.ext w, fun a c m => ⟨End.mem_eigenspace_iff.2 (funext fun y => ?_),
    mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp continuous_subtype_val, fun s u => by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, show ψ s = 1 from s.2]⟩⟩, fun f m => ?_⟩
  · have := (mem_Zc_iff_continuous_cocycle.1 m).2 (q * y * q⁻¹) q
    rw [inv_mul_cancel_right, (mem_Zc_iff_continuous_cocycle.1 m).2, MonoidHom.pow_apply _ _ (_ * _), show ψ (q * y * q⁻¹) = 1 from (MulAut.conjNormal q y).2] at this
    show c (q * y * q⁻¹) = ψ q ^ a * c y
    rw [MonoidHom.pow_apply] at this
    linear_combination -this
  · obtain ⟨c, k, a, l⟩ := sh_holds U ℂ_[p] ψ.ker (Fin ψ.ker.index) 1 (fun i => ψ ^ i.1) (.mk0 _ (Nat.cast_ne_zero.2 i0)) o continuous_const rfl i0 (fun i y m => by simp [show ψ y = 1 from m])
      (fun y => ⟨fun m => by simp [show ψ y = 1 from m], fun n => by
        simp only [MonoidHom.pow_apply]
        rw [Fin.sum_univ_eq_sum_range, geom_sum_eq n, w, sub_self, zero_div]⟩) f m
    exact ⟨c, by simpa using k, funext fun y => by simpa using l y⟩
omit t
theorem h4_A {L C : Type} [CommRing L] [Field C] (e : Fin 2 → L →+* C⟦X⟧) (h : ∀ i j (f : L →₀ C), (f.sum fun a c => c • e i a) = 0 → (f.sum fun a c => c • e j a) = 0) (k : ∀ i a, constantCoeff (e i a) = constantCoeff (e 0 a)) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra C A) (s : Fin 2 → A →ₐ[C] C⟦X⟧) (ε : A →ₐ[C] C) (ι : L →+* A), ∀ i, Function.Injective (s i) ∧ (∀ a, constantCoeff (s i a) = ε a) ∧ ∀ a, s i (ι a) = e i a := by
  let F := MonoidAlgebra.lift C (Fin 2 → C⟦X⟧) L (RingHom.pi e)
  have f : ∀ (f : MonoidAlgebra C L) i, F f i = f.coeff.sum fun a c => c • e i a := fun f i => by simp [F, MonoidAlgebra.lift_apply, Finsupp.sum]
  let s := fun i => (Pi.evalAlgHom C _ i).comp F.range.val
  refine ⟨F.range, inferInstance, inferInstance, s, (⟨constantCoeff, by simp⟩ : C⟦X⟧ →ₐ[C] C).comp (s 0), (RingHom.pi e).codRestrict F.range fun a => ⟨.single a 1, by simp [F]⟩,
    fun i => ⟨(injective_iff_map_eq_zero _).2 ?_, ?_, fun _ => rfl⟩⟩
  · rintro ⟨_, a, rfl⟩ z
    exact Subtype.ext (funext fun j => (f a j).trans (h i j a.coeff ((f a i).symm.trans z)))
  · rintro ⟨_, a, rfl⟩
    show constantCoeff (F a i) = constantCoeff (F a 0)
    simp [f, Finsupp.sum, k i]
variable [T2Space U] [TotallyDisconnectedSpace U]
theorem exists_exp_lines_same_relations (ln : LineDenseInHull) (p2 : p ≠ 2) (hU : ProP p U) {O : Subgroup U} {h} {x : Fin h ⊕ Fin h → O} {ω : O →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x ω) (γ : Fin 2 → O → ℂ_[p]) (z : ∀ i, γ i ∈ ContinuousTwistedCocycles (1 : Pt p O)) (k : ∀ i j y, γ i y = 0 → γ j y = 0) :
    ∃ e : Fin 2 → SurfacePowerSeriesRing p h →+* ℂ_[p]⟦X⟧, (∀ i n, Continuous fun f => coeff n (e i f)) ∧ (∀ i y, e i (ω y) = rescale (γ i y) (PowerSeries.exp _)) ∧
      ∀ i j (f : SurfacePowerSeriesRing p h →₀ ℂ_[p]), (f.sum fun a c => c • e i a) = 0 → (f.sum fun a c => c • e j a) = 0 := by
  obtain ⟨e, he⟩ := t_conj_range_of_uv ln p2 hU u
  replace z : ∀ i, γ i ∘ Subtype.val ∈ ContinuousTwistedCocycles (1 : Pt p (⊤ : Subgroup O)) := fun i => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 (z i)).1.comp continuous_subtype_val, fun s t => (mem_Zc_iff_continuous_cocycle.1 (z i)).2 s t⟩
  exact ⟨fun i => e (γ i ∘ Subtype.val), fun i => (he _ (z i)).1, fun i y => (he _ (z i)).2.1 ⟨y, trivial⟩, fun i j => (he _ (z i)).2.2 _ (z j) fun y => k i j y.1⟩
attribute [local irreducible] ContinuousTwistedCocycles
set_option maxHeartbeats 800000 in
theorem h4_core (eg : TwoLinesComparison) (ln : LineDenseInHull) (p2 : p ≠ 2) (hU : ProP p U) (t : ψ ∈ FiniteOrderCharacters₂ p U) {h} {x : Fin h ⊕ Fin h → ψ.ker} {ω : ψ.ker →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter x ω) (r : Γ →* MulAut U) (cr : ∀ k, Continuous (r k) ∧ ∀ y, ψ (r k y) = ψ y) (G : ℕ → Prop)
    (Y : ℕ → Submodule ℂ_[p] (U → ℂ_[p])) {g} (g1 : g ∈ Y 1) (g2 : g ∉ TwistedCoboundaries ψ) (g3 : ∀ k, g ∘ r k = g) (G1 : G 1) (hb : ∀ a, ¬ G a → ∀ c ∈ ContinuousTwistedCocycles (ψ ^ a), ∀ k, ∀ y ∈ ψ.ker, c (r k y) = c y)
    (hg : ∀ a, G a → ψ ^ a ≠ 1 ∧ Y a ≤ ContinuousTwistedCocycles (ψ ^ a) ∧ (∀ k, ∀ c ∈ ContinuousTwistedCocycles (ψ ^ a), c ∘ r k - c ∈ Y a) ∧ ∀ (k : ℕ) (E : U → ℂ_[p]⟦X⟧) (R : (U → ℂ_[p]⟦X⟧) → Prop), (∀ y, E y = rescale (g y) (PowerSeries.exp _)) →
      (∀ b, R b ↔ ∃ r : ℂ_[p]⟦X⟧, ∀ y ∈ ψ.ker, X ^ k ∣ b y - r * (E y - 1)) → ∃ M : Submodule ℂ_[p] (U → ℂ_[p]⟦X⟧), (∀ c, c ∈ Y a ↔ ∃ b ∈ M, constantCoeff ∘ b = c) ∧ ∀ b ∈ M, (∀ n, Continuous fun y => coeff n (b y)) ∧
      (∀ y ∈ ψ.ker, ∀ z, X ^ k ∣ b (y * z) - b y - E y * b z) ∧ (∀ k, b ∘ r k ∈ M) ∧ (constantCoeff ∘ b ∈ TwistedCoboundaries (ψ ^ a) → R b) ∧ (a = 1 → constantCoeff ∘ b = g → R ((X : ℂ_[p]⟦X⟧) • b)))
    {a₀ : ℕ} (n0 : ¬ p ∣ a₀) {b : Γ →₀ ℂ_[p]} (b0 : (b.sum fun _ c => c) = 0) (b1 : annihilatesSubquotient (ruP p r) ⊥ (ContinuousTwistedCocycles (ψ ^ a₀)) b)
    (b2 : ∀ W (n : ℕ), TwistedCoboundaries ψ ≤ W → isGroupInvariantSubmodule (ruP p r) W → W ≤ Y 1 → (∀ c ∈ Y 1, (linearCombination ℂ_[p] (ruP p r) b ^ n) c ∈ W) → W = Y 1) (bY : TwistedCoboundaries ψ ≤ Y 1) : False := by
  obtain ⟨m, T, ζ, pr, m0, pm, ev, sh⟩ := h4_sh t
  have ub := ub_of_uv hU u
  have n1 : ψ ≠ 1 := by simpa using (hg 1 G1).1
  have gz := (hg 1 G1).2.1 g1
  obtain ⟨n, hn⟩ := hU ψ.ker u.1 inferInstance
  obtain ⟨σ, cσ, -, -, hσ⟩ := ProPGrothendieck.FreeQuotientUniqueCurveFinGen.a1_gal n n0
  have gz' : σ ∘ g ∈ ContinuousTwistedCocycles (ψ ^ a₀) := mem_Zc_iff_continuous_cocycle.2 ⟨cσ.comp (mem_Zc_iff_continuous_cocycle.1 gz).1, fun s v => by
    have : σ (ψ s) = ψ s ^ a₀ := hσ _ (by rw [pow_succ, pow_mul, ← hn, ← map_pow, show ψ _ = 1 from ψ.ker.pow_index_mem s, one_pow])
    simp [(mem_Zc_iff_continuous_cocycle.1 gz).2, this]⟩
  obtain ⟨γ, γ0, γ1⟩ : ∃ γ : Fin 2 → U → ℂ_[p], γ 0 = g ∧ γ 1 = σ ∘ g := ⟨![g, σ ∘ g], rfl, rfl⟩
  have γz : ∀ i, γ i ∘ (↑) ∈ ContinuousTwistedCocycles (1 : Pt p ψ.ker) := Fin.forall_fin_two.2 ⟨by rw [γ0]; exact (ev _ _ gz).2, by rw [γ1]; exact (ev _ _ gz').2⟩
  have γk : ∀ i y, γ i y = 0 ↔ g y = 0 := Fin.forall_fin_two.2 ⟨by simp [γ0], by simp [γ1]⟩
  have γr : ∀ i k y, γ i (r k y) = γ i y := Fin.forall_fin_two.2 ⟨fun k y => by rw [γ0]; exact congrFun (g3 k) y, fun k y => by rw [γ1]; exact congrArg σ (congrFun (g3 k) y)⟩
  obtain ⟨e, e1, e2, e3⟩ := exists_exp_lines_same_relations ln p2 hU u _ γz fun i j y o => (γk j _).2 ((γk i _).1 o)
  simp only [Function.comp_apply] at e2
  have cc : ∀ i, Continuous (constantCoeff.comp (e i)) := fun i => (e1 i 0).congr fun f => by simp
  have c1 : ∀ i y, constantCoeff (e i (ω y)) = 1 := fun i y => by rw [e2, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
  obtain ⟨A, _, _, s, ε, ι, hs⟩ := h4_A e e3 fun i => DFunLike.congr_fun (ringHom_ext_of_character ub (cc i) (cc 0) fun y => (c1 i y).trans (c1 0 y).symm)
  choose α f1 f2 using exists_foxVector p2 hU u
  let ρ (k : Γ) (y : ψ.ker) : ψ.ker := ⟨r k y, ((cr k).2 y).trans y.2⟩
  have eX : ∀ i j, e i (.X j) = rescale (γ i (x j)) (PowerSeries.exp _) - 1 := fun i j => by rw [← e2, u.2.2.2]; simp
  choose ξ hξ using fun i j => X_dvd_iff.2 (show constantCoeff (e i (.X j)) = 0 by rw [eX, ← e2, map_sub, c1]; simp)
  have ξ0 : ∀ i j, constantCoeff (ξ i j) = γ i (x j) := fun i j => by
    have := congrArg (coeff 1) ((hξ i j).symm.trans (eX i j))
    simpa [coeff_succ_X_mul, coeff_one] using this
  let v : (U → ℂ_[p]) →ₗ[ℂ_[p]] _ := LinearMap.funLeft ℂ_[p] ℂ_[p] fun j => (x j : U)
  let J (k : Γ) : Matrix _ _ A := of fun i j => ι (α (ρ k (x i)) j)
  have fx : ∀ f ∈ ContinuousTwistedCocycles (1 : Pt p ψ.ker), ∀ y, f y = ∑ j, ε (ι (α y j)) * f (x j) := fun f m y => by
    simpa only [← (hs 0).2.1, (hs 0).2.2, RingHom.comp_apply] using f1 y _ _ (cc 0) f (by rwa [show (constantCoeff.comp (e 0)).toMonoidHom.comp ω = 1 from MonoidHom.ext (c1 0)])
  have Jv : ∀ a, ∀ c ∈ ContinuousTwistedCocycles (ψ ^ a), ∀ k, (J k).map ε *ᵥ v c = v (c ∘ r k) := fun a c m k => funext fun i => (fx _ (ev a c m).2 (ρ k (x i))).symm
  have zs : ∀ a, isGroupInvariantSubmodule (ruP p r) (ContinuousTwistedCocycles (ψ ^ a)) := fun a => (coboundaries_cocycles_invariant_and_le (ψ := ψ ^ a) ((IsLocallyConstant.continuous t).pow a) fun k => ⟨(cr k).1, fun y => by simp [(cr k).2]⟩).2.1
  obtain ⟨B, hB⟩ : ∃ B, B = b.sum fun k c => c • (J k).map ε := ⟨_, rfl⟩
  have Bv : ∀ a, ∀ c ∈ ContinuousTwistedCocycles (ψ ^ a), B *ᵥ v c = v (linearCombination ℂ_[p] (ruP p r) b c) := fun a c m => by
    simp only [hB, r_ap, Finsupp.sum, sum_mulVec, smul_mulVec, Jv a c m, map_sum, map_smul]; rfl
  have ind : ∀ c : Fin m → U → ℂ_[p], (∀ a, c a ∈ ContinuousTwistedCocycles (ψ ^ a.1)) → v (∑ a, c a) = 0 → ∀ a, ∀ y ∈ ψ.ker, c a y = 0 := fun c k z a y o => by
    have i := T.eigenspaces_iSupIndep.comp (f := fun a : Fin m => ζ ^ a.1) fun a b o => Fin.ext (pr.pow_inj a.2 b.2 o)
    refine congrFun ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1 i Finset.univ (fun a => c a ∘ (↑)) (fun a _ => (ev _ _ (k a)).1) (funext fun y => ?_) a (Finset.mem_univ a)) ⟨y, o⟩
    rw [fx _ (sum_mem fun a _ => (ev _ _ (k a)).2)]
    exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (by simpa [v, LinearMap.funLeft_apply] using congrFun z j)
  have m1 : 1 < m := by_contra fun o => n1 (by rwa [show m = 1 by omega, pow_one] at pm)
  let a₁ : Fin m := ⟨a₀ % m, Nat.mod_lt _ m0⟩
  have ea : ψ ^ a₁.1 = ψ ^ a₀ := (pow_eq_pow_mod _ pm).symm
  let Y' (a : Fin m) := if G a then Y a else ⊥
  have y1 : ∀ a, Y' a ≤ ContinuousTwistedCocycles (ψ ^ a.1) := fun a => by simp only [Y']; split_ifs with o; exacts [(hg _ o).2.1, bot_le]
  have y2 : ∀ a, isGroupInvariantSubmodule (ruP p r) (Y' a) := fun a k c o => by
    simp only [Y'] at o ⊢
    split_ifs at o ⊢ with w
    exacts [show c ∘ r k ∈ _ by simpa using add_mem ((hg _ w).2.2.1 k c ((hg _ w).2.1 o)) o, by simp [show c = 0 from o]]
  let Z := ((Submodule.pi Set.univ Y') ⊓ LinearMap.ker (LinearMap.proj a₁)).map (v ∘ₗ ∑ a, LinearMap.proj a)
  have mZ : ∀ w, w ∈ Z ↔ ∃ c : Fin m → _, ((∀ a, c a ∈ Y' a) ∧ c a₁ = 0) ∧ v (∑ a, c a) = w := fun w => by simp [Z, Submodule.mem_pi, -map_sum]
  let S := {Y | LinearMap.range (B ^ Fintype.card (Fin h ⊕ Fin h)).mulVecLin ≤ Y ∧ ∀ k, ∀ w ∈ Y, (J k).map ε *ᵥ w ∈ Y}
  have lS : IsLeast S (sInf S) := ⟨⟨le_sInf fun _ o => o.1, fun k w o => mem_sInf.2 fun Y q => q.2 k w (mem_sInf.1 o Y q)⟩, fun _ => sInf_le⟩
  have lZ : sInf S ≤ Z := sInf_le ⟨by
    rintro _ ⟨w, rfl⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_one_of_ne_zero (show Fintype.card (Fin h ⊕ Fin h) ≠ 0 by have := u.2.1.1; simp; omega)
    rw [hd, pow_succ', mulVecLin_apply, ← mulVec_mulVec]
    generalize B ^ d *ᵥ w = w
    obtain ⟨f, k₀, rfl⟩ := (mu_eq_zero_iff_exists_cocycle p2 hU u (cc 0) w).1 (by simp [SurfaceGroupOuterActions.mu, c1])
    rw [show (constantCoeff.comp (e 0)).toMonoidHom.comp ω = 1 from MonoidHom.ext (c1 0)] at k₀
    obtain ⟨c, k, rfl⟩ := sh f k₀
    have q : ∀ c : U → ℂ_[p], linearCombination ℂ_[p] (ruP p r) b c = ∑ k ∈ b.support, b k • (c ∘ r k - c) := fun c => by
      simp only [r_ap, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, show ∑ k ∈ b.support, b k = 0 from b0, zero_smul, sub_zero]; rfl
    refine (mZ _).2 ⟨fun a => if G a then linearCombination ℂ_[p] (ruP p r) b (c a) else 0, ⟨fun a => ?_, ?_⟩, ?_⟩
    · simp only [Y']; split_ifs with o
      exacts [by rw [q]; exact sum_mem fun j _ => smul_mem _ _ ((hg _ o).2.2.1 j _ (k a)), rfl]
    · simp [show linearCombination ℂ_[p] (ruP p r) b (c a₁) = 0 from b1 _ (by rw [← ea]; exact k a₁)]
    · rw [show (∑ a, c a ∘ (↑)) ∘ x = ∑ a, v (c a) by ext; simp [v, LinearMap.funLeft_apply], mulVec_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Bv _ _ (k a)]
      split_ifs with o
      exacts [rfl, funext fun j => by simp [q, v, LinearMap.funLeft_apply, hb _ o _ (k a) _ _ (x j).2]], fun k w o => by
    obtain ⟨c, ⟨i, j⟩, rfl⟩ := (mZ _).1 o
    exact (mZ _).2 ⟨fun a => c a ∘ r k, ⟨fun a => y2 a k _ (i a), by simp [j]⟩, by simp only [map_sum, mulVec_sum, fun a => Jv _ _ (y1 a (i a))]⟩⟩
  have vg : ∀ i, constantCoeff ∘ ξ i = v (γ i) := fun i => funext (ξ0 i)
  have gn : ¬ ∀ y ∈ ψ.ker, g y = 0 := fun o => g2 (mem_coboundaries_of_vanish_on_ker n1 (by simpa using gz) le_rfl o)
  have v0 : v g ≠ 0 := fun o => gn fun y w => (fx _ (ev _ _ gz).2 ⟨y, w⟩).trans (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (congrFun o j))
  have Jξ : ∀ k, J k *ᵥ (ι ∘ .X) = ι ∘ .X := fun k => funext fun i => (hs 0).1 (by
    have := congrArg (e 0) (f2 (ρ k (x i)))
    rw [map_sub, e2, map_one, show γ 0 (ρ k (x i)) = _ from γr 0 k _, ← eX] at this
    simpa [J, mulVec, dotProduct, (hs 0).2.2, -Fintype.sum_sum_type] using this)
  have y3 : isGroupInvariantSubmodule (ruP p r) (Y 1) := by rw [← show Y' ⟨1, m1⟩ = Y 1 from if_pos G1]; exact y2 _
  have := eg ℂ_[p] A Γ _ s ε J (ι ∘ .X) ξ b (sInf S) (fun i => ⟨(hs i).1, (hs i).2.1, funext fun j => ((hs i).2.2 _).trans (hξ i j)⟩) Jξ b0 (by rw [← hB]; convert lS) (by
    rw [vg, γ0]
    refine ((b2 (Y 1 ⊓ (sInf S).comap v) (Fintype.card (Fin h ⊕ Fin h)) (le_inf bY (span_le.2 ?_)) (fun k c o => ⟨y3 k c o.1, ?_⟩) inf_le_left fun c o => ?_).ge g1).2
    · rintro _ rfl
      exact mem_comap.2 (by convert zero_mem (sInf S); exact funext fun j => sub_eq_zero.2 (x j).2)
    · exact mem_comap.2 (by convert lS.1.2 k _ o.2; exact (Jv 1 c ((hg 1 G1).2.1 o.1) k).symm)
    · have : ∀ n : ℕ, (linearCombination ℂ_[p] (ruP p r) b ^ n) c ∈ Y 1 ∧ B ^ n *ᵥ v c = v ((linearCombination ℂ_[p] (ruP p r) b ^ n) c) := fun n => by
        induction n with
        | zero => simpa
        | succ n i => rw [pow_succ', pow_succ', End.mul_apply, ← mulVec_mulVec, i.2]; exact ⟨y3.kl b _ i.1, Bv 1 _ ((hg 1 G1).2.1 i.1)⟩
      exact ⟨(this _).1, lS.1.1 ⟨v c, (this _).2⟩⟩) (by rwa [vg, γ0]) fun k => ?_
  · obtain ⟨c, ⟨i, j⟩, o⟩ := (mZ _).1 (lZ this)
    refine gn fun y w => ?_
    have := ind (c - Pi.single a₁ (σ ∘ g)) (fun a => sub_mem (y1 a (i a)) (by
      by_cases q : a = a₁
      · rw [q, Pi.single_eq_same, ea]; exact gz'
      · simp [q])) (by simp only [Pi.sub_apply, Finset.sum_sub_distrib, map_sub, o, vg, γ1]; simp) a₁ y w
    simpa [j] using this
  choose! M M1 M2 using fun a o => (hg a o).2.2.2 (k + 2) _ _ (fun _ => rfl) fun _ => .rfl
  have Ex : ∀ j, rescale (g (x j)) (PowerSeries.exp _) - 1 = X * ξ 0 j := fun j => by rw [← hξ, eX, γ0]
  have dk : (X : ℂ_[p]⟦X⟧) ^ (k + 1) ∣ X ^ (k + 2) := pow_dvd_pow _ (by omega)
  refine ⟨⟨⟨⟨{w | ∃ (β : Fin m → U → ℂ_[p]⟦X⟧) (q : ℂ_[p]⟦X⟧), (∀ a : Fin m, G a ∧ β a ∈ M a ∨ β a = 0) ∧ ∀ j, X ^ (k + 1) ∣ w j - (∑ a, β a (x j) + q * (X * ξ 0 j))}, ?_⟩, 0, 0, fun _ => .inr rfl, by simp⟩, ?_⟩, fun w o => ?_, ?_, ?_⟩
  · rintro w w' ⟨β, q, i, j⟩ ⟨β', q', i', j'⟩
    refine ⟨β + β', q + q', fun a => ?_, fun l => by convert (j l).add (j' l) using 1; simp only [Pi.add_apply, Finset.sum_add_distrib]; ring⟩
    rcases i a with o | o <;> rcases i' a with o' | o' <;> simp [o, o', add_mem]
  · rintro d w ⟨β, q, i, j⟩
    exact ⟨d • β, C d * q, fun a => (i a).imp (And.imp_right (smul_mem _ _)) (by simp [·]), fun l => by convert (j l).mul_left (C d) using 1; simp only [Pi.smul_apply, smul_eq_C_mul, ← Finset.mul_sum]; ring⟩
  · obtain ⟨c, ⟨i, -⟩, rfl⟩ := (mZ _).1 (lZ o)
    choose β j l using fun a : Fin m => show ∃ β, (G a.1 ∧ β ∈ M a.1 ∨ β = 0) ∧ constantCoeff ∘ β = c a by
      have := i a
      simp only [Y'] at this
      split_ifs at this with o
      exacts [((M1 _ o _).1 this).imp fun _ z => ⟨.inl ⟨o, z.1⟩, z.2⟩, ⟨0, .inr rfl, by rw [show c a = 0 from this]; ext; simp⟩]
    exact ⟨fun j => ∑ a, β a (x j), ⟨β, 0, j, by simp⟩, funext fun j => by simp [v, LinearMap.funLeft_apply, ← l]⟩
  · obtain ⟨β, i, j⟩ := (M1 1 G1 g).1 g1
    obtain ⟨q, l⟩ := (M2 1 G1 β i).2.2.2.2 rfl j
    replace l : ∀ j, X ^ (k + 1) ∣ β (x j) - q * ξ 0 j := fun j => (mul_dvd_mul_iff_left X_ne_zero).1 (by convert l _ (x j).2 using 1; exacts [by ring, by rw [Ex, Pi.smul_apply, smul_eq_mul]; ring])
    obtain ⟨j', o⟩ := Function.ne_iff.1 v0
    obtain ⟨d, z⟩ := X_dvd_iff.2 (show constantCoeff (1 - q) = 0 from mul_right_cancel₀ (show g (x j') ≠ 0 from o) (by
      have := X_dvd_iff.1 ((dvd_pow_self _ k.succ_ne_zero).trans (l j'))
      rw [map_sub, map_mul, ξ0, γ0, show constantCoeff (β _) = g _ from congrFun j _] at this
      rw [map_sub, map_one]; linear_combination this))
    refine ⟨Pi.single ⟨1, m1⟩ β, d, fun a => (em (a = ⟨1, m1⟩)).imp (by rintro rfl; simp [G1, i]) (by simp [·]), fun j => ?_⟩
    rw [← Finset.sum_apply, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
    convert (l j).neg_right using 1
    linear_combination ξ 0 j * z
  rintro w ⟨β, q, i, j⟩
  refine ⟨fun k' => ⟨fun a => β a ∘ r k', q, fun a => (i a).imp (fun o => ⟨o.1, (M2 _ o.1 _ o.2).2.2.1 k'⟩) (by simp [·]), fun l => ?_⟩, fun z => ?_⟩
  · have a1 : ∀ a, X ^ (k + 1) ∣ β a (r k' (x l)) - ∑ j, e 0 (α (ρ k' (x l)) j) * β a (x j) := fun a => (i a).elim (fun o => dk.trans (X_pow_dvd_sub_sum_foxVector (β := β a ∘ (↑)) (f1 (ρ k' (x l))) (e1 0)
      (fun n => ((M2 _ o.1 _ o.2).1 n).comp continuous_subtype_val) fun s t => by rw [e2, γ0]; exact (M2 _ o.1 _ o.2).2.1 _ s.2 _)) (by simp [·])
    have a2 : ∑ j, e 0 (α (ρ k' (x l)) j) * (X * ξ 0 j) = X * ξ 0 l := by simpa [J, mulVec, dotProduct, (hs 0).2.2, hξ, -Fintype.sum_sum_type] using congrArg (s 0) (congrFun (Jξ k') l)
    convert (Finset.dvd_sum (s := Finset.univ) fun t _ => (j t).mul_left (e 0 (α (ρ k' (x l)) t))).sub (Finset.dvd_sum (s := Finset.univ) fun a _ => a1 a) using 1
    simp only [J, mulVec, dotProduct, map_apply, of_apply, (hs 0).2.2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_left_comm _ q, Function.comp, ← Finset.mul_sum _ _ q, a2]
    rw [Finset.sum_comm (γ := Fin m)]
    simp only [← Finset.mul_sum]
    ring
  · have cz : ∀ a, constantCoeff ∘ β a ∈ ContinuousTwistedCocycles (ψ ^ a.1) := fun a => (i a).elim (fun o => (hg _ o.1).2.1 ((M1 _ o.1 _).2 ⟨_, o.2, rfl⟩)) fun o => by rw [o]; convert zero_mem (ContinuousTwistedCocycles _); ext; simp
    have := ind _ cz (funext fun l => by simpa [v, LinearMap.funLeft_apply, show constantCoeff (w l) = 0 from congrFun z l] using X_dvd_iff.1 ((dvd_pow_self _ k.succ_ne_zero).trans (j l)))
    choose d l using fun a => show ∃ d, ∀ j, X ^ (k + 1) ∣ β a (x j) - d * (X * ξ 0 j) from (i a).elim (fun o => ((M2 _ o.1 _ o.2).2.2.2.1 (mem_coboundaries_of_vanish_on_ker (hg _ o.1).1 (cz a) (fun y w => by simp [show ψ y = 1 from w]) (this a))).imp
      fun d z j => by rw [← Ex]; exact dk.trans (z _ (x j).2)) fun o => ⟨0, by simp [o]⟩
    refine ⟨(∑ a, d a + q) * X, fun t => (pow_dvd_pow _ k.le_succ).trans ?_⟩
    convert (j t).add (Finset.dvd_sum (s := Finset.univ) fun a _ => l a t) using 1
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
end ProPGrothendieck.VirtuallySolubleAction
