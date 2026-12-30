import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionNine.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part28

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.CurveTowers.L ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S Filter Topology
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
def Pq {p : ℕ} [Fact p.Prime] {E U V : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup V] [Module ℚ_[p] V] (Y : Cy p (Au p) E) (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (ι : V →ₗ[ℚ_[p]] U) (ρ : Au p → End ℚ_[p] V)
    (d s : End ℚ_[p] V) (t : (End ℚ_[p] E)ˣ) (m : ℕ) (S : Set ℕ) : Prop := Polynomial.aeval d (Polynomial.cyclotomic (p ^ (m + 1)) ℤ) = 0 ∧ ∃ (r : ℕ) (N : Fin r → Submodule (RationalSubfieldOfPadics p) (V →ₗ[ℚ_[p]] E)), (∀ i, ∀ j ∈ N i, ∃ j' ∈ L, j = j' ∘ₗ ι) ∧
      finrank ℚ_[p] V ≤ r * (p ^ m * (p - 1)) ∧ iSupIndep N ∧ IndependenceExtendsToPadics (⨆ i, N i) ∧ ∀ i, N i ≠ ⊥ ∧ ∃ x ∈ S, ∀ j ∈ N i, j ∈ Y.EquivariantMaps₂ ρ ∧ j ∘ₗ d ∈ N i ∧ (∀ k, Y.q k ∘ₗ j ∈ N i) ∧ j ∘ₗ s = t.1 ∘ₗ j ∘ₗ d ^ x
variable {p : ℕ} [Fact p.Prime] {F κ : Type} [Field F] [Algebra (Qb p) F] [IsAlgClosed F] [Field κ] {b : ConstantFieldWithResidueMap p (Qb p) κ} {i : padicAbsGaloisGroup p →* Au p} (bj : b.j = algebraMap _ _) (i1 : ∀ σ c, i σ c = σ • c) {C : IntermediateField (Qb p) F}
include bj i1
set_option maxHeartbeats 3200000 in
theorem sectionNine_lemma1 (i2 : ∀ σ, Iso σ ↔ σ ∈ i.range) (t4 : ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S.T4) (p2 : p ≠ 2) {a : κ} {ε} (ss : IsSupersingularParameter p ε a) {δ ς : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (Qb p) F} {m S} (ta : CyclicCoveringWithTails C δ ς m S) {σ : padicAbsGaloisGroup p} (sσ : ς.1.2 = σ.toRingEquiv) :
    ∃ (T : PicardTorsionBasis p (Qb p) C) (Θ : (Fin T.w → ℚ_[p]) →ₗ[ℚ_[p]] PadicGermSpace p (Qb p) F) (τ : Au p → ConstantPreservingAut₃ (Qb p) C) (k₁ : FinitePadicSubfield p) (M : GaussModel b C) (z : ConstantPreservingAut₃ (Qb p) C) (ρ : Au p → End ℚ_[p] (ms T z - 1).range) (d s : End ℚ_[p] (ms T z - 1).range),
      Injective Θ ∧ (ms T z - 1).range.map Θ = NewPart C δ m ∧ Ac b.j k₁ τ ∧ IsGoodChart τ a M ∧ IsCommutingOrderPrimeAut τ M.t k₁ z ∧ (∀ (γ : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (Qb p) F) (t : ConstantPreservingAut₃ (Qb p) C), (∀ z : C, γ.1.1 z = t.σ z) → ∀ v, Θ (ms T t v) = cq γ.1.2 • ac p γ (Θ v)) ∧ (∀ σ, IsIsometryFixingField k₁ σ → ∀ v, (ρ σ v).1 = ms T (τ σ) v) ∧
      (∀ v, Θ (d v) = ac p δ (Θ v) ∧ Θ (s v) = cq ς.1.2 • ac p ς (Θ v)) ∧ (NewPart C δ m = ⊥ ∨ PadicSections.G.LocalCurveModels.IsInertiaElement₄ (fl ⊥) (i σ)) ∧ ∀ (k : FinitePadicSubfield p) (Λ : AbsoluteGenusZero.N.Lw b a ε k) (c : AbsoluteGenusZero.N.Lc τ T Λ M) (Y : Cy p (Au p) Λ.E.toSv.Z) (t : (End ℚ_[p] Λ.E.toSv.Z)ˣ), k₁.1 ≤ k.1 → Λ.IsCompatibleCyclotomicDatum (fl ⊥) Y → i σ ∈ Y.I → t.1 = Y.t (i σ) →
        ∃ le : (ms T z - 1).range ≤ c.U, Pq Y c.lat (Submodule.inclusion le) ρ d s t m S := by
  classical
  obtain ⟨hC, d1, kp, dn, ⟨u, um, tr, du, su⟩, r, U, rk, tl⟩ := ta
  choose ds hx x xm w wm tu wP t1 dx t2 t3 using tl
  choose e eS he using hx
  choose n t2 using t2
  have ka := curveKummerClass_of_freeValues AbsoluteGenusZero.completeCurveMapsFreeValues_holds
  have ff := (ka p F _ hC).1
  obtain ⟨T, _, Θ, ti, tr', -, nt⟩ := germ_map_cyclotomic_twist_equivariant hC ge_holds ka kummerMapNaturality_holds (automorphismSumsCorrespondences_of_germsNatural ge_holds ka)
  replace nt := fun a s o v => (nt a s o v).1
  let G : Subgroup (AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (Qb p) F) := ⟨⟨⟨{γ | (∀ z, γ.1.1 z ∈ C ↔ z ∈ C) ∧ γ.1.1 u = u}, fun s t => ⟨fun z => (s.1 _).trans (t.1 z), (congrArg _ t.2).trans s.2⟩⟩, fun _ => .rfl, rfl⟩,
    fun {γ} s => ⟨fun z => (s.1 _).symm.trans (iff_of_eq (congrArg (· ∈ C) (γ.1.1.apply_symm_apply z))), γ.1.1.symm_apply_eq.2 s.2.symm⟩⟩
  choose s hs using fun γ : G => exists_restrict_aut_of_mapsTo γ.1 (fun z => (γ.2.1 z).2) fun z => (γ⁻¹.2.1 z).2
  let R : G →* _ := .mk' (fun γ => (s γ).σ) fun γ γ' => RingEquiv.ext fun z => Subtype.ext (by rw [← hs, RingAut.mul_apply, ← hs, ← hs]; rfl)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G →* End ℚ_[p] (Fin T.w → ℚ_[p]), ∀ γ, ρ γ = ms T (s γ) := ⟨⟨⟨fun γ => ms T (s γ), lq_one T R.map_one⟩, fun γ γ' => lq_mul T (R.map_mul γ γ')⟩, fun _ => rfl⟩
  obtain ⟨d, rfl⟩ : ∃ d : G, d.1 = δ := ⟨⟨δ, fun z => (kp z).1, du⟩, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ y : G, y.1 = ς := ⟨⟨ς, fun z => (kp z).2, su⟩, rfl⟩
  have se (γ γ' : G) (o : ∀ z ∈ C, γ.1.1.1 z = γ'.1.1.1 z) : s γ = s γ' := lq_ext (RingEquiv.ext fun z => Subtype.ext (by rw [← hs, ← hs, o _ z.2]))
  have dN : R d ^ p ^ (m + 1) = 1 := (R.map_pow d _).symm.trans ((congrArg ConstantPreservingAut₃.σ (se _ 1 fun z o => (dn z o).1)).trans R.map_one)
  have p1 (j : ℕ) : (d ^ j).1.1.2 = 1 := show d.1.1.2 ^ j = 1 by rw [d1, one_pow]
  have o1 (j : ℕ) : OnK (s (d ^ j)) 1 := p1 j ▸ onConstants_of_restrict_eq (hs _)
  have oj (γ : G) (o : γ.1.1.2 = σ.toRingEquiv) : AutLiesOver b (s γ) (i σ) := ⟨_, onConstants_of_restrict_eq (hs γ), fun c => by rw [o, bj]; exact (galois_apply_algebraMap_const i1 σ c).symm⟩
  have o2 (j) : AutLiesOver b (s ((d ^ e j)⁻¹ * y)) (i σ) := oj _ (show (d ^ e j).1.1.2⁻¹ * y.1.1.2 = _ by rw [p1, inv_one, one_mul, sσ])
  have lt (j) (z : C) (o : (U j).valuation z < 1) : ((U j).comap (algebraMap C F)).valuation z < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 o).imp Subtype.ext id)
  have gs (j) := Gs_comap_of_valuation_sub_eq_one (x := ⟨x j, xm j⟩) bj (tu j)
  have iu (j) : AutomorphismPlaceCondition (s ((d ^ e j)⁻¹ * y)) ((U j).comap (algebraMap C F)) := fun z o => lt j _ (show (U j).valuation (((s _).σ z).1 - z) < 1 from hs _ z ▸ he j z z.2 o)
  have st (j) (q : ℕ) : ∀ a ∈ (U j).comap (algebraMap C F), R (d ^ (p ^ m * q)) a ∈ (U j).comap (algebraMap C F) := by
    induction q with
    | zero => simp
    | succ q h => exact fun a o => by rw [mul_add_one, pow_add, map_mul]; exact h _ (show ((s (d ^ p ^ m)).σ a).1 ∈ U j from Set.mem_of_eq_of_mem (hs (d ^ p ^ m) a).symm (t3 j a a.2 o))
  have tu' (j) : IsOnePartOverDisc b (s (d ^ (p ^ m * n j))) ⟨x j, xm j⟩ ⟨w j, wm j⟩ ((U j).comap (algebraMap C F)) := ⟨gs j, wP j, lt _ _ (t1 j), Subtype.ext ((hs _ _).symm.trans (MulAction.mem_stabilizer_iff.1 (pow_mem (show d.1.1.1 ∈ MulAction.stabilizer _ (x j) from dx j) _))),
    lt _ _ ((congrArg (fun z => (U j).valuation (z - w j - 1)) (hs (d ^ (p ^ m * n j)) ⟨w j, wm j⟩).symm).trans_lt (t2 j)), st j _⟩
  have gk : IsIsometryFixingField (fl ⊥) (i σ) := (gk_iff_fixes_intermediateField i1 i2 ⊥ σ).2 (by rintro _ ⟨c, rfl⟩; exact σ.commutes c)
  have tr : Transcendental (Qb p) (⟨u, um⟩ : C) := fun o => tr (isAlgebraic_iff.1 o)
  obtain ⟨k₂, τ, ac⟩ := Pf.hA0 p _ κ C b ff
  obtain ⟨B, hB⟩ := hC.1
  obtain ⟨k₁, h1⟩ := ev_and ⟨k₂, fun _ o => o⟩ (eventually_exists_lift_action bj i1 hC ac (B ∪ B.image d.1.1.1))
  have cm (σ) (o : IsIsometryFixingField k₁ σ) : Commute (τ σ).σ (R d) := RingEquiv.ext fun z => Subtype.ext (by
    obtain ⟨σ, rfl⟩ := (i2 σ).1 o.1
    obtain ⟨γ, -, f, g⟩ := (h1 _ o).2 σ rfl
    refine (g _).symm.trans (.trans (congrArg _ (hs d z).symm) (.trans ?_ ((congrArg _ (g z)).trans (hs d _))))
    exact (hB.ge.trans ((adjoin_le_iff (T := ((γ * d.1).1.1.toRingHom.eqLocusField (d.1 * γ).1.1.toRingHom).toIntermediateField fun c => ((γ * d.1).2 c).trans (.trans (congrArg _ (show γ.1.2 (d.1.1.2 c) = d.1.1.2 (γ.1.2 c) by rw [d1]; rfl))
      ((d.1 * γ).2 c).symm))).2 fun z n => (f _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ n))).trans (congrArg _ (f z (Finset.mem_union_left _ n)).symm))) z.2)
  replace ac := galoisAction_mono_of_isCurveGroupOver ac fun σ o => (h1 σ o).1
  obtain ⟨x', -, xt, xg⟩ := Pf.hM5 p _ κ C b k₁ _ _ ff tr (Set.finite_range fun j => (U j).comap (algebraMap C F)) (by rintro _ ⟨j, rfl⟩; exact ⟨_, gs j⟩)
  obtain ⟨M, mt, mv, gh, -⟩ := q0_holds p _ κ C b a ε k₁ τ T p2 ss ac _ x' 0 Fin.elim0 tr xt (fun i => i.elim0) (fl ⊥)
  choose f hf using fun j => mv _ (xg _ ⟨j, rfl⟩)
  have m1 (j : ℕ) : (s (d ^ j)).σ M.t = M.t := aut_apply_eq_of_mem_closure_of_autLiesOver (σ := 1) mt ⟨1, o1 j, fun _ => rfl⟩ ⟨fun _ => rfl, fun _ _ => rfl⟩ (Subtype.ext ((hs _ _).symm.trans (d ^ j).2.2))
  have dk (j : ℕ) (k : FinitePadicSubfield p) (le : k₁.1 ≤ k.1) : IsCommutingOrderPrimeAut τ M.t k (s (d ^ (p ^ m * j))) := ⟨o1 _, show R _ ^ p = 1 by rw [map_pow, ← pow_mul, mul_right_comm, ← pow_succ, pow_mul, dN, one_pow], m1 _, fun σ o =>
    show _ * R _ = R _ * _ by rw [map_pow]; exact ((cm σ ⟨o.1, fun c n => o.2 c (le n)⟩).pow_right _).eq⟩
  have cτ (σ) (o : IsIsometryFixingField k₁ σ) : Commute (ms T (τ σ)) (ρ d) := by
    obtain ⟨σ, rfl⟩ := (i2 σ).1 o.1
    obtain ⟨γ, -, -, g⟩ := (h1 _ o).2 σ rfl
    obtain ⟨t, ht⟩ := exists_restrict_aut_of_mapsTo (γ * d.1) (fun z n => show γ.1.1 _ ∈ C from g ⟨_, (kp z).1.2 n⟩ ▸ Subtype.prop _) fun z n => (d⁻¹.2.1 _).2 (show γ.1.1.symm z ∈ C from
      (γ.1.1.symm_apply_eq.2 ((g _).trans (congrArg _ ((τ _).σ.apply_symm_apply ⟨z, n⟩))).symm) ▸ Subtype.prop _)
    have q : t.σ = (τ (i σ)).σ * R d := RingEquiv.ext fun z => Subtype.ext ((ht z).symm.trans ((congrArg γ.1.1 (hs d z)).trans (g _)))
    rw [hρ]; exact (lq_mul T q).symm.trans (lq_mul T (q.trans (cm _ o).eq))
  have cy : Commute (ρ y) (ρ d) := by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hρ, hρ, se (y * d) (d * y) fun z o => (dn z o).2]
  have zl : (ρ d ^ p ^ m) ^ p = 1 := by rw [← map_pow, ← map_pow, hρ]; exact lq_one T (show R _ = 1 by rw [map_pow, map_pow, ← pow_mul, ← pow_succ, dN])
  have nv : (ρ d ^ p ^ m - 1).range.map Θ = NewPart C d.1 m := by
    rw [NewPart, ← tr', ← LinearMap.range_comp, ← LinearMap.range_comp]
    exact congrArg _ (LinearMap.ext fun v => (map_sub Θ _ _).trans (congrArg (· - Θ v) (by rw [← map_pow, hρ, nt _ _ (hs (d ^ p ^ m)), p1, isRationalCorrespondence₂_one, one_smul]; rfl)))
  replace rk : finrank ℚ_[p] (ρ d ^ p ^ m - 1).range ≤ _ := (Submodule.equivMapOfInjective _ ti _).finrank_eq.trans_le ((congrArg (fun N : Submodule ℚ_[p] _ => finrank ℚ_[p] N) nv).trans_le rk)
  have rs (A) (c : Commute A (ρ d)) : ∃ g : End ℚ_[p] (ρ d ^ p ^ m - 1).range, ∀ v, (g v).1 = A v :=
    ⟨A.restrict fun v n => n.elim fun y o => ⟨A y, o ▸ (LinearMap.congr_fun ((c.pow_right _).sub_right (.one_right A)).eq y).symm⟩, fun _ => rfl⟩
  choose! g hg using fun σ o => rs _ (cτ σ o)
  have hρ' (γ v) : ρ γ v = ms T (s γ) v := LinearMap.congr_fun (hρ γ) v
  obtain ⟨δ, hδ⟩ := rs _ (.refl _)
  obtain ⟨ς, hς⟩ := rs _ cy
  refine ⟨T, Θ, τ, k₁, M, s (d ^ p ^ m), ?_⟩
  rw [← hρ, ρ.map_pow]
  refine ⟨g, δ, ς, ti, nv, ac, gh, by simpa only [mul_one] using dk 1 k₁ le_rfl, nt, hg, fun v => ⟨by rw [hδ, hρ' d, nt _ _ (hs d), d1, isRationalCorrespondence₂_one, one_smul], by rw [hς, hρ' y, nt _ _ (hs y)]⟩, r.eq_zero_or_pos.imp (fun o => by
    rw [← nv, Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (rk.trans_eq (by rw [o, zero_mul]))), Submodule.map_bot]) fun o => ⟨gk, lq_in (o2 ⟨0, o⟩) (gs _) (iu _) gk.1⟩, fun k Λ c Y t le is sI et => ?_⟩
  have mf (γ) (o : AutLiesOver b (s γ) (i σ)) : (s γ).σ M.t = M.t := aut_apply_eq_of_mem_closure_of_autLiesOver mt o gk (Subtype.ext ((hs _ _).symm.trans γ.2.2))
  have od := And.intro (o1 1) (m1 1)
  rw [pow_one] at od
  have key : ∀ (E : Type) [AddCommGroup E] [Module ℚ_[p] E] (Y : Cy p (Au p) E) (W : Submodule ℚ_[p] (Fin T.w → ℚ_[p])) (L : Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E)) (t : (End ℚ_[p] E)ˣ), (∀ σ ∈ Y.H, IsIsometryFixingField k₁ σ) → i σ ∈ Y.I → t.1 = Y.t (i σ) → AbsoluteGenusZero.N.IsStableMapLattice b Y τ L M.t →
      (∃ K : Fin r → Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E), iSupIndep K ∧ ∀ j, K j ≤ L ∧ (∀ y ∈ K j, (∀ q, Y.q q ∘ₗ y ∈ K j) ∧ ∀ g : End ℚ_[p] W, (∀ v, (g v).1 = ms T (s d) v) → y ∘ₗ g ∈ K j) ∧
        ∀ z x w, IsCommutingOrderPrimeAut τ M.t k z → IsOnePartOverDisc b z x w (M.V (f j)) → CyclicPlaceCondition b (K j) M.t Y z (M.V (f j))) → ∃ le : (ρ d ^ p ^ m - 1).range ≤ W, Pq Y L (Submodule.inclusion le) g δ ς t m S := by
    clear et sI is t Y c Λ
    intro E _ _ Y W L t gk' sI et ⟨a1, _, a3, a4⟩ ⟨K, ki, hK⟩
    obtain ⟨D, D1, D2⟩ := a4 1 (one_mem _) (s d) ⟨1, od.1, fun _ => rfl⟩ od.2
    obtain ⟨Z, Z1, -⟩ := a4 _ sI (s y) (oj y sσ) (mf y (oj y sσ))
    rw [← hρ] at D1 Z1
    simp only [inv_one, Y.mul.1, End.one_eq_id, LinearMap.id_comp] at D2
    have Dp (j : ℕ) : ∀ v, ((D ^ j) v).1 = ρ (d ^ j) v := by
      induction j with
      | zero => exact fun v => (LinearMap.congr_fun ρ.map_one _).symm
      | succ j o => exact fun v => by rw [pow_succ, pow_succ, map_mul, End.mul_apply, End.mul_apply, o, D1]
    have A (σ) (o : σ ∈ Y.H) := And.intro ((injective_iff_map_eq_zero _).2 (eq_zero_of_matrix_push_eq_zero T (τ σ))) (And.intro (cτ σ (gk' σ o)) (a3 σ o))
    have Q (q) : Commute t.1 (Y.q q) := by rw [et]; exact (Y.anticommutingUnits.1 q).2 _ sI
    have H (j) : K j ≤ L ∧ (∀ y ∈ K j, (∀ q, Y.q q ∘ₗ y ∈ K j) ∧ y ∘ₗ D ∈ K j) ∧ ∃ x ∈ S, ∃ y ∈ K j, y ≠ 0 ∧ (∀ v : W, (ρ d ^ p ^ m) v = v → y v = 0) ∧ y ∘ₗ Z = t.1 ∘ₗ y ∘ₗ D ^ x := by
      have w0 := (congrArg (IsOnePartOverDisc b _ _ _) (hf j)).mpr (tu' j)
      obtain ⟨v, v1, v0, v2, v3⟩ := (hK j).2.2 _ _ _ (dk (n j) k le) w0
      have w1 (z : W) (o : (ρ d ^ p ^ m) z = z) : v z = 0 := v2 z (by rw [← hρ, ρ.map_pow, pow_mul, End.pow_apply]; exact iterate_fixed o _)
      have w2 (z : W) : v (Z z) = t.1 (v ((D ^ e j) z)) := by
        rw [et]
        refine v3 _ sI _ (o2 j) (mf _ (o2 j)) (by rw [hf]; exact iu j) _ _ ?_
        rw [Z1, Dp, ← hρ, map_mul, ← End.mul_apply, mul_assoc, ρ.map_pow, (cy.pow_right _).eq, ← mul_assoc, ← ρ.map_pow, ← map_mul, inv_mul_cancel, map_one, one_mul]
      refine ⟨(hK j).1, fun y o => ⟨((hK j).2.1 y o).1, ((hK j).2.1 y o).2 D fun v => (D1 v).trans (hρ' d _)⟩, e j, eS j, v, v1, v0, w1, LinearMap.ext fun z => ?_⟩
      simp only [LinearMap.comp_apply, w2]
    have le' := range_pow_sub_one_le_formal_part s5_holds zl cy a1 A D1 D2 Z1 Q ki H t4 p2 rk
    obtain ⟨c1, N, c2, c3⟩ := s7_key s5_holds zl cy a1 A D1 D2 Z1 Q ki H le' (inf_eq_right.2 le').symm g δ ς (fun σ o => hg σ (gk' σ o)) hδ hς
    exact ⟨le', c1, r, N, c2, rk, c3⟩
  have gk' (σ) (o : σ ∈ Y.H) : IsIsometryFixingField k₁ σ := ⟨((is.2.2 σ).1.1 o).1, fun c n => ((is.2.2 σ).1.1 o).2 c (le n)⟩
  have lp := lp_pt c is (s d) od.1 od.2 f fun j j' q o => by
    obtain ⟨q', v⟩ := (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos _, dN⟩).mem_powers_iff_mem_zpowers.2 ⟨q, rfl⟩
    refine ds j j' q' fun z n => ?_
    have := o ⟨z, n⟩
    rw [hf, hf, show (s d).σ ^ q = (s (d ^ q')).σ from v.symm.trans (R.map_pow d q').symm] at this
    exact (iff_of_eq (congrArg (· ∈ U j') (hs (d ^ q') ⟨z, n⟩))).trans this
  exact @key Λ.E.toSv.Z _ Λ.E.toSv.md Y c.U c.lat t gk' sI et (q3_holds p _ κ C b a ε k₁ τ T p2 ss ac _ k Λ Y M c is) lp
end ProPGrothendieck.ProPGrothendieckLemmas.L
