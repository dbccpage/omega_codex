import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Assembly

noncomputable section
namespace ProPGrothendieck.CurveTowers.L
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N Multiplicative
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
theorem lq_in {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {s : ConstantPreservingAut₃ Ω F} {σ : Au l} {x : F} {P : ValuationSubring F}
    (o : AutLiesOver b s σ) (gs : PadicSections.G.LocalCurveModels.LiesOverGaussPoint₂ b x P) (u : AutomorphismPlaceCondition s P) (i : ∀ z, ‖σ z‖ = ‖z‖) : ∀ c, ‖c‖ ≤ 1 → ‖σ c - c‖ < 1 := CurveTowers.N.norm_sub_lt_one_of_forall_isAlgebraic i fun c a m => by
  obtain ⟨g, e, e'⟩ := o
  obtain ⟨c, rfl⟩ := (b.ok.2.2.2 c).2 a
  have v := u _ ((gs.1 c).2 ((b.ok.2.2.1 c).2 m))
  rw [show s.σ (algebraMap Ω F c) = algebraMap Ω F (g c) from e c, ← map_sub] at v
  rw [← e', ← map_sub]
  refine not_le.1 fun n => ?_
  have n0 : g c - c ≠ 0 := fun z => by rw [z, map_zero, norm_zero] at n; exact n.not_gt one_pos
  have w := (P.valuation_le_one_iff _).2 ((gs.1 (g c - c)⁻¹).2 ((b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ n)))
  rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 n0))] at w
  exact v.not_ge w
def statementWithDegreeMap : Prop := AbsoluteGenusZero.N.ForAllCurveActions fun l _ Ω _ F _ _ _ _ b _ _ k₁ τ T => ∀ (G : Type) [Group G] (π : G →* Au l) (s : G → ConstantPreservingAut₃ Ω F) (k₀ : FinitePadicSubfield l) (d : G) (m N : ℕ) (t x w : F) P (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (g : G →* End ℚ_[l] V)
    (dg : G →* Multiplicative ℤ) (I : Subgroup G), (∀ γ, γ ∈ I ↔ HasFrobeniusDegree₂ k₀ (π γ) (dg γ).toAdd) → d ∈ I → Transcendental Ω t → (∀ γ, AutLiesOver b (s γ) (π γ) ∧ (s γ).σ t = t ∧ (∀ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ) ∧ Commute (s γ).σ (s d).σ ∧ ∀ v, (g γ v).1 = ms T (s γ) v) →
  π d = 1 → (s d).σ ^ l ^ (m + 1) = 1 → (∀ σ, IsIsometryFixingField k₁ σ → ∃ γ, π γ = σ ∧ s γ = τ σ ∧ dg γ = 1) → V = (ms T (s (d ^ l ^ m)) - 1).range → finrank ℚ_[l] V ≤ N * (l ^ m * (l - 1)) → IsOnePartOverDisc b (s (d ^ l ^ m)) x w P →
  (∃ γ : Fin N → I, ∀ i j, i ≠ j → ∃ σ ∈ I, ∃ a : Fin N → ℕ, ¬ a i ≡ a j [MOD l ^ (m + 1)] ∧ ∀ e, AutomorphismPlaceCondition (s (d ^ a e * (γ e * σ * (γ e).1⁻¹))) P) →
  (∀ W : Submodule ℚ_[l] V, (∀ γ, ∀ v ∈ W, g γ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧ (∀ f, (∀ γ, Commute f (g γ)) → f ∈ Algebra.adjoin ℚ_[l] {g d}) ∧
  ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (t' : F') (r : ℕ) (Ψ : Submodule ℚ_[l] (V →ₗ[ℚ_[l]] Fin r → Fin T'.w → ℚ_[l])), Ac b.j k₁ τ' → Transcendental Ω t' → Ψ ≠ ⊥ →
    (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∀ γ, IsIsometryFixingField k₁ (π γ) → s γ = τ (π γ) → ∀ v i, ψ (g γ v) i = ms T' (τ' (π γ)) (ψ v i)) →
    (∀ γ ∈ I, ∃ (s' : ConstantPreservingAut₃ Ω F') (A : Fin r → Fin r → End ℚ_[l] (Fin T'.w → ℚ_[l])), AutLiesOver b s' (π γ) ∧ s'.σ t' = t' ∧ (∀ i j, IsRationalCorrespondence₂ T' (A i j)) ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ j, ms T' s' (A i j (ψ v j))) ∧
      ∀ y j, (fun i => ms T' s' (A i j y)) ∈ ⨆ ψ ∈ Ψ, ψ.range) → ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ i, ∃ φ, ∃ n ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (n • ψ v i)
set_option maxHeartbeats 800000 in
theorem lq_core (t1 : N.T1) (t2 : N.T2) (pk : L.WeightFirstStatement) : statementWithDegreeMap := by
  classical
  rintro l _ Ω κ F _ _ _ _ b a ε k₁ τ T l2 ss ac G _ π s k₀ d m N t x w P V g dg I hI dI ht hs pd dn lf hV rk td ⟨γ, hγ⟩
  choose! σ σ1 hσ using hγ
  let r : G →* F ≃+* F := .mk' (fun γ => (s γ).σ) fun γ => (hs γ).2.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G →* End ℚ_[l] (Fin T.w → ℚ_[l]), ∀ γ, ρ γ = ms T (s γ) := ⟨⟨⟨fun γ => ms T (s γ), lq_one T r.map_one⟩, fun γ γ' => lq_mul T (r.map_mul γ γ')⟩, fun _ => rfl⟩
  have dc : ∀ γ, Commute (ρ γ) (ρ d) := fun γ => by
    rw [Commute, SemiconjBy, ← map_mul, hρ, hρ, hρ]; exact lq_mul T ((r.map_mul γ d).trans (hs γ).2.2.2.1.eq)
  have zl : (s (d ^ l ^ m)).σ ^ l = 1 := (congrArg (· ^ l) (r.map_pow d _)).trans ((pow_mul _ _ _).symm.trans dn)
  have zl' : ρ (d ^ l ^ m) ^ l = 1 := by rw [← map_pow, hρ]; exact lq_one T ((r.map_pow _ _).trans zl)
  have oz : AutLiesOver b (s (d ^ l ^ m)) 1 := by simpa [pd] using (hs (d ^ l ^ m)).1
  have dk : IsCommutingOrderPrimeAut τ t k₁ (s (d ^ l ^ m)) := ⟨let ⟨f, a, e⟩ := oz; fun c => (a c).trans (congrArg _ (b.j.injective (e c))), zl, (hs _).2.1, fun σ o => by
    obtain ⟨γ, -, e, -⟩ := lf σ o
    rw [← e, show (s (d ^ l ^ m)).σ = _ from r.map_pow d _]
    exact ((hs γ).2.2.2.1.pow_right _).eq⟩
  obtain ⟨S, sf, sI, sd, sγ, sσ⟩ : ∃ S : Set G, S.Finite ∧ S ⊆ I ∧ d ∈ S ∧ (∀ i, (γ i).1 ∈ S) ∧ ∀ i j, i ≠ j → σ i j ∈ S :=
    ⟨insert d (Set.range (fun i => (γ i).1) ∪ (fun e : _ × _ => σ e.1 e.2) '' {e | e.1 ≠ e.2}), Set.toFinite _, by
      rintro _ (rfl | ⟨i, rfl⟩ | ⟨e, n, rfl⟩)
      exacts [dI, (γ i).2, σ1 _ _ n], .inl rfl, fun i => .inr (.inl ⟨i, rfl⟩), fun i j n => .inr (.inr ⟨(i, j), n, rfl⟩)⟩
  have key : ∀ (k : FinitePadicSubfield l) (E : Type) [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l (Au l) E) W (U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)), k₁.1 ≤ k.1 → (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) →
      ExtendsToAllDegrees k₀ C W → IsStableMapLattice (T := T) (U := U) b C τ L t → WeightActionCondition b L t k₀ W → CyclicPlaceCondition b L t C (s (d ^ l ^ m)) P → ∃ (C' : Cy l G E) (le : V ≤ U), (∀ σ ∈ C.H, ∃ γ ∈ C'.H, π γ = σ) ∧ (∀ γ ∈ C'.H, IsIsometryFixingField k (π γ) ∧ s γ = τ (π γ)) ∧
        C'.q = C.q ∧ (∀ γ ∈ C'.H, C'.t γ = C.t (π γ)) ∧ (∀ γ ∈ I, C'.t γ⁻¹ = W (π γ)⁻¹) ∧ CurveTowers.N.DeckActionConditions C' g (Submodule.span _ {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ Submodule.inclusion le}) S d m N := by
    intro k E _ _ C W U L k1 hC wt ⟨a1, a2, a3, _⟩ a4 ⟨j, j1, j0, j2, j3⟩
    have g1 : ∀ σ ∈ C.H, IsIsometryFixingField k₁ σ := fun σ o => ⟨((hC σ).1.1 o).1, fun c n => ((hC σ).1.1 o).2 c (k1 n)⟩
    let τ₀ : C.H.comap π →* F ≃+* F := .mk' (fun γ => (τ (π γ)).σ) fun γ γ' => (congrArg (fun σ => (τ σ).σ) (π.map_mul γ γ')).trans (ac.mul _ _ (g1 _ γ.2) (g1 _ γ'.2))
    let H := ((r.comp (C.H.comap π).subtype).eqLocus τ₀).map (C.H.comap π).subtype ⊓ dg.ker
    have hH : ∀ γ, γ ∈ H ↔ (π γ ∈ C.H ∧ s γ = τ (π γ)) ∧ dg γ = 1 := fun γ => and_congr_left' ⟨by rintro ⟨γ, o, rfl⟩; exact ⟨γ.2, lq_ext o⟩, fun o => ⟨⟨γ, o.1⟩, congrArg ConstantPreservingAut₃.σ o.2, rfl⟩⟩
    have h : ∀ σ ∈ C.H, ∃ γ ∈ H, π γ = σ := fun σ o => let ⟨γ, e, f, f'⟩ := lf σ (g1 σ o); ⟨γ, (hH γ).2 ⟨e ▸ ⟨o, f⟩, f'⟩, e⟩
    obtain ⟨C', cH, cI, cq, c1, c2⟩ := CurveTowers.N.exists_pullback_with_inertia_action C π H I h (W ∘ π) fun γ o => let a := wt _ _ ((hI γ).1 o)
      ⟨fun u => a.1 (congrArg toAdd ((hH γ).1 u).2), a.2.1, fun γ' o' => (congrArg W (π.map_mul γ γ')).trans (a.2.2 _ _ ((hI γ').1 o'))⟩
    rw [← cH] at hH h c1
    have c3 : ∀ γ ∈ I, C'.t γ⁻¹ = W (π γ)⁻¹ := fun γ o => (c2 _ (inv_mem o)).trans (congrArg W (π.map_inv γ))
    have c4 : ∀ γ ∈ I, (∀ c, ‖c‖ ≤ 1 → ‖π γ c - c‖ < 1) → π γ ∈ C.I ∧ C'.t γ = C.t (π γ) := fun γ o u =>
      ⟨(hC _).2.2 ⟨((hI γ).1 o).1, u⟩, (c2 γ o).trans ((wt _ 0 ⟨((hI γ).1 o).1, CurveTowers.N.hasWeilDegree_zero_iff.2 u⟩).1 rfl)⟩
    have b3 : ∀ γ ∈ C'.H, ∃ g : End ℚ_[l] U, (∀ v, U.subtype (g v) = ρ γ (U.subtype v)) ∧ ∀ j ∈ L, j ∘ₗ g = C'.t γ ∘ₗ j := fun γ o => by rw [hρ, c1 γ o, ((hH γ).1 o).1.2]; exact a3 _ ((hH γ).1 o).1.1
    have b4 : ∀ γ ∈ C'.I, ∃ g : End ℚ_[l] U, (∀ v, U.subtype (g v) = ρ γ (U.subtype v)) ∧ ∀ j ∈ L, C'.t γ⁻¹ ∘ₗ j ∘ₗ g ∈ L := fun γ o => by
      rw [cI] at o
      rw [hρ, c3 γ o]; exact a4 _ _ _ ((hI γ).1 o) (hs γ).1 (hs γ).2.1
    have so := fun (W : Type) [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W] => CurveTowers.N.So_span_comp_of_finrank_le (W := W) s5_holds C' ρ U.subtype U.injective_subtype L a1 (cq ▸ a2) b3 b4 (cI ▸ sI) sd
      (fun n => (c4 _ (zpow_mem dI n) fun c _ => by simp [pd]).2.trans (by rw [map_zpow, pd, one_zpow, C.mul.1])) zl' dc j1 j0 (fun v o => j2 v (hρ _ ▸ o)) (fun i => ⟨_, sγ i⟩) fun i i' n =>
        let ⟨a, e, f⟩ := hσ i i' n; ⟨σ i i', sσ _ _ n, a, e, fun y δ o u v v' q => by
          rw [cI] at u
          have f' : AutomorphismPlaceCondition (s δ) P := o ▸ f y
          obtain ⟨u1, u2⟩ := c4 δ u (lq_in (hs δ).1 td.1 f' ((hI δ).1 u).1.1)
          rw [u2]
          exact j3 _ u1 _ (hs δ).1 (hs δ).2.1 f' v v' (hρ δ ▸ q)⟩
    rw [hρ, ← hV] at so
    have : ∀ γ, ∃ f : End ℚ_[l] ↥(U ⊓ V), γ ∈ C'.H ∨ γ ∈ C'.I → ∀ v, (f v).1 = ρ γ v := fun γ => by
      by_cases o : γ ∈ C'.H ∨ γ ∈ C'.I
      · obtain ⟨f, e⟩ : ∃ f : End ℚ_[l] U, ∀ v, U.subtype (f v) = ρ γ (U.subtype v) := o.elim (fun o => (b3 γ o).imp fun _ => And.left) fun o => (b4 γ o).imp fun _ => And.left
        exact ⟨(ρ γ).restrict fun v n => ⟨Set.mem_of_eq_of_mem (e ⟨v, n.1⟩).symm (f _).2, Set.mem_of_eq_of_mem (hρ γ ▸ ((hs γ).2.2.2.2 ⟨v, n.2⟩).symm) (g γ ⟨v, n.2⟩).2⟩, fun _ _ => rfl⟩
      · exact ⟨0, fun n => (o n).elim⟩
    choose f hf using this
    have le : V ≤ U := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (rk.trans (t1 l _ _ _ _ _ _ _ _ _ _ l2 (so _ (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _) f hf
      (fun u => ⟨fun ⟨v, e⟩ => e ▸ v.2.2, fun o => ⟨⟨u, u.2, o⟩, rfl⟩⟩) ((Submodule.finrank_mono inf_le_right).trans rk))).1.ge))
    exact ⟨C', le, h, fun γ o => ⟨(hC _).1.1 ((hH γ).1 o).1.1, ((hH γ).1 o).1.2⟩, cq, c1, c3,
      so _ _ (Submodule.inclusion_injective le) g (fun γ _ v => hρ γ ▸ (hs γ).2.2.2.2 v) (fun u => ⟨fun ⟨v, e⟩ => e ▸ v.2, fun o => ⟨⟨u, o⟩, rfl⟩⟩) rk⟩
  obtain ⟨k, E, _, _, C, W, U, L, -, -, k1, hC, wt, a1, a2, a4, -⟩ := pk l Ω κ F b a ε k₁ τ T l2 ss ac F τ T k₀ t x w _ P t 0 Fin.elim0 ac ht ht dk td fun i => i.elim0
  obtain ⟨C', le, -, -, -, -, -, so⟩ := key k E C W U L k1 hC wt a1 a2 a4
  have sI' : ∀ γ ∈ insert 1 S, γ ∈ I := fun γ o => o.elim (fun e => e ▸ I.one_mem) fun o => sI o
  obtain ⟨fr, -, -, u1, u2⟩ := t1 l _ _ _ _ _ _ _ _ _ _ l2 so
  refine ⟨fun W o => u1 W fun γ _ => o γ, fun f o => u2 f fun γ _ => o γ, fun F' _ _ τ' T' t' n Ψ ac' ht' n0 hΨ hA => ?_⟩
  clear u1 u2 so le C' a4 a2 a1 wt hC k1 L U C W
  have := (sf.insert 1).fintype
  choose s' A o1 o2 o3 o4 o5 using fun γ : ↥(insert 1 S) => hA γ (sI' γ γ.2)
  choose a' Na N0 co ea using o3
  let e := Fintype.equivFin (↥(insert 1 S) × Fin n × Fin n)
  obtain ⟨k, E, _, _, C, W, U, L, U', L', k1, hC, wt, a1, a2, a4, ⟨b1, b2, b3, -⟩, b4, b5, b6, b7⟩ := pk l Ω κ F b a ε k₁ τ T l2 ss ac F' τ' T' k₀ t x w _ P t' _ (fun i => a' (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2) ac' ht ht' dk td fun i => co _ _ _
  obtain ⟨C', le, h, hH, cq, ct, cw, so⟩ := key k E C W U L k1 hC wt a1 a2 a4
  obtain ⟨-, d2, ⟨f1, J, f2, f3⟩, -⟩ := t1 l _ _ _ _ _ _ _ _ _ _ l2 so
  choose! c c1 c2 using h
  have eq : ∀ ψ ∈ Ψ, ∀ γ ∈ C'.H, ∀ v i, ψ (g γ v) i = ms T' (τ' (π γ)) (ψ v i) := fun ψ o γ u => (hΨ ψ o).2 γ ⟨(hH γ u).1.1, fun c n => (hH γ u).1.2 c (k1 n)⟩ (hH γ u).2
  have sp := fun ψ (o : ψ ∈ Ψ) i => b5 _ (fun σ => g (c σ)) (LinearMap.proj i ∘ₗ ψ) ⟨fun σ u => f1 _ (c1 σ u), J, fun i σ u => (f2 i _ (c1 σ u)).trans (by rw [ct _ (c1 σ u), c2 σ u]), f3⟩
    fun σ u => LinearMap.ext fun v => (eq ψ o _ (c1 σ u) v i).trans (by rw [c2 σ u]; rfl)
  let up : (Fin n → U') →ₗ[ℚ_[l]] Fin n → Fin T'.w → ℚ_[l] := U'.subtype.compLeft _
  have ui : Injective up := fun y y' o => funext fun i => Subtype.ext (congrFun o i)
  have lift : ∀ ψ ∈ Ψ, ∃ ψ' : V →ₗ[ℚ_[l]] Fin n → U', up ∘ₗ ψ' = ψ := fun ψ o => ⟨.pi fun i => (LinearMap.proj i ∘ₗ ψ).codRestrict U' fun v => (sp ψ o i v).1, rfl⟩
  let cu : (V →ₗ[ℚ_[l]] Fin n → U') →ₗ[ℚ_[l]] V →ₗ[ℚ_[l]] Fin n → Fin T'.w → ℚ_[l] := LinearMap.llcomp _ _ _ _ up
  let Ψ' := Ψ.comap cu
  have wl : ⨆ ψ ∈ Ψ, ψ.range ≤ (⨆ ψ ∈ Ψ', LinearMap.range ψ).map up := iSup₂_le fun ψ o => by
    obtain ⟨ψ, rfl⟩ := lift ψ o
    rintro _ ⟨v, rfl⟩
    exact ⟨_, Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem o ⟨v, rfl⟩), rfl⟩
  obtain ⟨ψ, p1, p0, p2⟩ := t2 l _ _ _ _ _ _ _ _ _ _ l2 so U' n L' Ψ' b1 (cq ▸ b2) (fun o => n0 (eq_bot_iff.2 fun ψ u => by
      obtain ⟨ψ, rfl⟩ := lift ψ u
      rw [show ψ = 0 from o.le u]; exact zero_mem _))
    (fun ψ o => ⟨(hΨ _ o).1, fun i => ⟨fun v u => Subtype.ext ((sp _ o i v).2 u), fun j u γ q => by
      obtain ⟨f, e1, e2⟩ := b3 _ ((hC _).1.2 (hH γ q).1)
      rw [ct γ q]
      exact LinearMap.ext fun v => (congrArg j (Subtype.ext ((eq _ o γ q v i).trans (e1 _).symm))).trans (LinearMap.congr_fun (e2 j u) _)⟩⟩) fun γ q => by
      obtain ⟨f, e1, e2⟩ := b4 _ _ _ ((hI γ).1 (sI' γ q)) (o1 ⟨γ, q⟩) (o2 _)
      have mi : Injective (ms T' (s' ⟨γ, q⟩)) := (injective_iff_map_eq_zero _).2 (eq_zero_of_matrix_push_eq_zero T' _)
      have fs : Surjective f := LinearMap.injective_iff_surjective.1 fun y y' o => Subtype.ext (mi (by rw [← e1, ← e1, o]))
      have au : ∀ i j y, A ⟨γ, q⟩ i j y ∈ U' := fun i j y => by
        obtain ⟨z, -, o⟩ := wl (o5 ⟨γ, q⟩ y j)
        obtain ⟨z', u⟩ := fs (z i)
        exact mi ((e1 z').symm.trans ((congrArg _ u).trans (congrFun o i))) ▸ z'.2
      refine ⟨fun i j => f ∘ₗ (A ⟨γ, q⟩ i j).restrict fun y _ => au i j y, fun i j y u => ?_, fun ψ o v i => Subtype.ext ((o4 ⟨γ, q⟩ _ o v i).trans ?_), fun y j => ?_⟩
      · have := L'.smul_mem (Na ⟨γ, q⟩ i j : RationalSubfieldOfPadics l)⁻¹ (b6 (e (⟨γ, q⟩, i, j)) (Na ⟨γ, q⟩ i j • (A ⟨γ, q⟩ i j).restrict fun y _ => au i j y) (fun v => by simp only [e.symm_apply_apply, ea]; rfl) _ (e2 y u))
        rw [LinearMap.comp_smul, ← Int.cast_smul_eq_zsmul (RationalSubfieldOfPadics l), inv_smul_smul₀ (Int.cast_ne_zero.2 (N0 _ i j)), ← cw γ (sI' γ q)] at this
        exact this
      · rw [AddSubmonoidClass.coe_finsetSum]
        exact Finset.sum_congr rfl fun j _ => (e1 ⟨_, au i j _⟩).symm
      · obtain ⟨z, u, o⟩ := wl (o5 ⟨γ, q⟩ y j)
        exact Set.mem_of_eq_of_mem (ui (o.trans (funext fun i => (e1 ⟨_, au i j _⟩).symm))).symm u
  subst hV
  obtain ⟨n', hn⟩ : ∃ n', finrank ℚ_[l] (ms T (s (d ^ l ^ m)) - 1).range = 2 * n' := fr ▸ ((((Fact.out : l.Prime).even_sub_one l2).mul_left _).mul_left _).two_dvd
  have mem : ∀ y ∈ Submodule.span (RationalSubfieldOfPadics l) {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ Submodule.inclusion le}, ∃ j ∈ L, y = j ∘ₗ Submodule.inclusion le := fun y o => Submodule.span_induction (fun _ ⟨j, a, _, b⟩ => ⟨j, a, b⟩) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨c, f, rfl⟩; exact ⟨_, add_mem b f, rfl⟩) (by rintro c _ _ ⟨a, b, rfl⟩; exact ⟨_, L.smul_mem c b, rfl⟩) o
  obtain ⟨y, y1, y2⟩ := exists_linearIndependent_mem_of_rank_span _ (4 * n') (d2.trans (by rw [← fr, hn]; omega))
  choose y' y3 y4 using fun i => mem _ (y1 i)
  have pw : ∀ i : ℕ, (up ∘ₗ ψ) ∘ₗ g (d ^ i) ∈ Ψ := fun i => by
    induction i with
    | zero => rw [pow_zero, map_one]; exact p1
    | succ i o => rw [pow_succ, map_mul]; exact (hΨ _ o).1
  have zi : Injective ⇑(g (d ^ l ^ m) - 1) := (injective_iff_map_eq_zero _).2 fun v o => Subtype.ext (lq_inj (hρ _ ▸ zl') v.2 (((hs _).2.2.2.2 v).symm.trans (congrArg _ (sub_eq_zero.1 o))))
  refine ⟨_, sub_mem (pw (l ^ m)) p1, fun o => p0 (LinearMap.ext fun v => ?_), fun i => ?_⟩
  · obtain ⟨v, rfl⟩ := LinearMap.injective_iff_surjective.1 zi v
    exact ui (((up ∘ₗ ψ).map_sub _ _).trans ((LinearMap.congr_fun o v).trans up.map_zero.symm))
  · obtain ⟨φ, n₁, n1, cr, hφ⟩ := b7 _ le (fun σ => g (c σ)) n' (LinearMap.proj i ∘ₗ ψ) rfl hn (fun σ o => by
      have u := (hC σ).1.2 o
      refine ⟨lq_det s6_holds l2 ac.ff.2.1 T oz ((congrArg (AutLiesOver b (s (c σ))) (c2 σ u)).mp (hs (c σ)).1) (hρ _ ▸ zl') (by rw [← hρ, ← hρ, map_pow]; exact (dc _).pow_right _) _ (hs _).2.2.2.2 hn, fun v => ⟨?_, ?_⟩⟩
      · rw [(hs _).2.2.2.2, (hH _ (c1 σ u)).2, c2 σ u]
      · exact (eq _ p1 _ (c1 σ u) v i).trans (by rw [c2 σ u]; rfl)) ⟨fun q => ⟨_, y3 q⟩, funext y4 ▸ y2⟩ fun j o => mem _ (p2 j o i)
    refine ⟨φ, n₁, n1, cr, fun v => (hφ v ((g (d ^ l ^ m) - 1) v) (congrArg (· - v.1) ((hs _).2.2.2.2 v))).trans ?_⟩
    exact congrArg (fun y => T'.b (n₁ • y i)) ((up ∘ₗ ψ).map_sub _ _)
theorem lq_of (t1 : N.T1) (t2 : N.T2) (pk : L.WeightFirstStatement) : L.WeightSecondStatement := by
  rintro l _ Ω κ F _ _ _ _ b a ε k₁ τ T l2 ss ac G _ π s k₀ d m N t x w P V g _ rfl ht hs pd dn lf hV rk td ⟨γ, hγ⟩
  have o1 : HasFrobeniusDegree₂ k₀ 1 0 := ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, CurveTowers.N.hasWeilDegree_zero_iff.2 fun c _ => by simp⟩
  let I : Subgroup (G × Multiplicative ℤ) :=
    { carrier := {γ | HasFrobeniusDegree₂ k₀ (π γ.1) γ.2.toAdd}
      one_mem' := show HasFrobeniusDegree₂ k₀ (π 1) 0 from π.map_one ▸ o1
      mul_mem' := fun {y z} u v => show HasFrobeniusDegree₂ k₀ (π (y.1 * z.1)) (y.2.toAdd + z.2.toAdd) from π.map_mul _ _ ▸
        ⟨⟨fun c => (u.1.1 _).trans (v.1.1 c), fun c n => (congrArg (π y.1) (v.1.2 c n)).trans (u.1.2 c n)⟩, CurveTowers.N.hasWeilDegree_mul u.1.1 v.1.1 u.2 v.2⟩
      inv_mem' := fun {y} u => show HasFrobeniusDegree₂ k₀ (π y.1⁻¹) (-y.2.toAdd) from π.map_inv _ ▸
        ⟨⟨fun c => (u.1.1 _).symm.trans (congrArg _ ((π y.1).apply_symm_apply c)), fun c n => (π y.1).symm_apply_eq.2 (u.1.2 c n).symm⟩, CurveTowers.N.hasWeilDegree_inv u.1.1 u.2⟩ }
  choose n hn using fun i => (γ i).2
  obtain ⟨u1, u2, u3⟩ := lq_core t1 t2 pk l Ω κ F b a ε k₁ τ T l2 ss ac (G × Multiplicative ℤ) (π.comp (.fst _ _)) (fun γ => s γ.1) k₀ (d, 1) m N t x w P V (g.comp (.fst _ _)) (.snd _ _) I
    (fun _ => .rfl) (show HasFrobeniusDegree₂ k₀ (π d) 0 from pd ▸ o1) ht (fun γ => ⟨(hs γ.1).1, (hs γ.1).2.1, fun γ' => (hs γ.1).2.2.1 γ'.1, (hs γ.1).2.2.2⟩) pd dn
    (fun σ o => let ⟨γ, e, f⟩ := lf σ o; ⟨(γ, 1), e, f, rfl⟩) hV rk td ⟨fun i => ⟨(γ i, ofAdd (n i)), hn i⟩, fun i j o => let ⟨σ, ⟨n', e⟩, f⟩ := hγ i j o; ⟨(σ, ofAdd n'), e, f⟩⟩
  exact ⟨fun W o => u1 W fun γ => o γ.1, fun f o => u2 f fun γ => o γ.1, fun F' _ _ τ' T' t' r Ψ ac' ht' n0 hΨ hA =>
    u3 F' τ' T' t' r Ψ ac' ht' n0 (fun ψ o => ⟨(hΨ ψ o).1, fun γ => (hΨ ψ o).2 γ.1⟩) fun γ o => hA γ.1 ⟨_, o⟩⟩
end ProPGrothendieck.CurveTowers.L
