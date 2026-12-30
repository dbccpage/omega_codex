import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part21.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part25.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
def LQ' : Prop := ForAllCurveActions fun l _ Ω _ F _ _ _ _ b a ε k₁ τ T => ∀ (G : Type) [Group G] (π : G →* Au l) (s : G → ConstantPreservingAut₃ Ω F) (k₀ : FinitePadicSubfield l) (d δ : G) (m : ℕ) (t x w : F) (V : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (g : G →* End ℚ_[l] V)
    (I H₁ : Set G), I = {γ | PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ (π γ)} → Transcendental Ω t → (∀ γ, AutLiesOver b (s γ) (π γ) ∧ (s γ).σ t = t ∧ (∀ γ', (s (γ * γ')).σ = (s γ).σ * (s γ').σ) ∧ Commute (s γ).σ (s d).σ ∧ ∀ v, (g γ v).1 = ms T (s γ) v) →
  π d = 1 → (s d).σ ^ l ^ (m + 1) = 1 → (∀ σ, IsIsometryFixingField k₁ σ → ∃ γ ∈ H₁, π γ = σ) → (∀ γ ∈ H₁, s γ = τ (π γ)) → V = (ms T (s (d ^ l ^ m)) - 1).range → finrank ℚ_[l] V ≤ 1 * (l ^ m * (l - 1)) → IsTailOverDisc b (s (d ^ l ^ m)) x w →
  δ ∈ I → (s δ).σ x = x → (s δ).σ w = w → ∀ (V₁ : Type) [AddCommGroup V₁] [Module ℚ_[l] V₁] [FiniteDimensional ℚ_[l] V₁] (g₁ : G → End ℚ_[l] V₁),
    (∃ ks : FinitePadicSubfield l, ∀ (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (C : Cy l (Au l) Λ.E.toSv.Z), ks.1 ≤ k.1 → Λ.IsCompatibleCyclotomicDatum k₀ C → MotivicMarkedExtensions.S.NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ H₁ ∧ π γ ∈ C.H) ∧ a = (C.t (π γ), g₁ γ)} (g₁ d) →
      ∀ n (W : Submodule ℚ_[l] ((Fin n → V₁) × V)), (∀ w ∈ W, ∀ γ, (g₁ γ ∘ w.1, g γ w.2) ∈ W) → ∀ w ∈ W, (0, w.2) ∈ W) ∧ ∀ (F' : Type) [Field F'] [Algebra Ω F'] τ' (T' : PicardTorsionBasis l Ω F') (t' : F') (r : ℕ)
    (Ψ : Submodule ℚ_[l] (V × V₁ →ₗ[ℚ_[l]] Fin r → Fin T'.w → ℚ_[l])), g₁ 1 = 1 → Ac b.j k₁ τ' → Transcendental Ω t' → (∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0) →
    (∀ ψ ∈ Ψ, ψ ∘ₗ (g d).prodMap (g₁ d) ∈ Ψ ∧ ∀ γ ∈ H₁, IsIsometryFixingField k₁ (π γ) → ∀ v i, ψ ((g γ).prodMap (g₁ γ) v) i = ms T' (τ' (π γ)) (ψ v i)) →
    (∀ γ ∈ I, ∃ (s' : ConstantPreservingAut₃ Ω F') (A : Fin r → Fin r → End ℚ_[l] (Fin T'.w → ℚ_[l])), AutLiesOver b s' (π γ) ∧ s'.σ t' = t' ∧ (∀ i j, IsRationalCorrespondence₂ T' (A i j)) ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ ((g γ).prodMap (g₁ γ) v) i = ∑ j, ms T' s' (A i j (ψ v j))) ∧
      (∀ y j, (fun i => ms T' s' (A i j y)) ∈ ⨆ ψ ∈ Ψ, ψ.range) ∧ ∀ i j, HoldsOnOpenSubgroup₂ fun σ => ms T' s' * A i j * ms T' (τ' σ) = ms T' (τ' (π γ * σ * (π γ)⁻¹)) * (ms T' s' * A i j)) →
    ∃ ks : FinitePadicSubfield l, ∀ (k : FinitePadicSubfield l) (Λ : Lw b a ε k) (C : Cy l (Au l) Λ.E.toSv.Z), ks.1 ≤ k.1 → Λ.IsCompatibleCyclotomicDatum k₀ C → MotivicMarkedExtensions.S.NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ H₁ ∧ π γ ∈ C.H) ∧ a = (C.t (π γ), g₁ γ)} (g₁ d) →
      ∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0 ∧ ∀ i, ∃ φ, ∃ n ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (n • ψ (v, 0) i)
theorem inertia_conj_of_isCurveGroupOver {l : ℕ} [Fact l.Prime] {k₀ k : FinitePadicSubfield l} (n : FieldPairCondition k₀ k) {γ σ : Au l} (g : IsIsometryFixingField k₀ γ) (i : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k σ) : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k (γ * σ * γ⁻¹) :=
  have e : ∀ c, γ (γ⁻¹ c) = c := γ.apply_symm_apply
  have u : ∀ c, ‖γ⁻¹ c‖ = ‖c‖ := fun c => (g.1 _).symm.trans (congrArg _ (e c))
  ⟨⟨fun c => (g.1 _).trans ((i.1.1 _).trans (u c)), fun c m => (congrArg γ (i.1.2 _ ((n.2 γ g _).1 ((e c).symm ▸ m)))).trans (e c)⟩,
    fun c m => ((congrArg _ ((congrArg (γ (σ (γ⁻¹ c)) - ·) (e c).symm).trans (γ.map_sub _ _).symm)).trans (g.1 _)).trans_lt (i.2 _ ((u c).trans_le m))⟩
set_option maxHeartbeats 600000 in
theorem n_lq (t3 : MotivicMarkedExtensions.S.T3) : LQ' := by
  classical
  obtain ⟨s1, s5, s6⟩ : S1 ∧ S5 ∧ S6 := ⟨s1_holds, s5_holds, s6_holds⟩
  rintro l _ Ω κ F _ _ _ _ b a ε k₁ τ T l2 ss ac G _ π s k₀ d δ m t x w V g _ H₁ rfl ht hs pd dn lf₁ h1 hV rk td dI dx dw V₁ _ _ _ g₁
  have lf : ∀ σ, IsIsometryFixingField k₁ σ → ∃ γ, π γ = σ ∧ s γ = τ σ := fun σ o => let ⟨γ, q, e⟩ := lf₁ σ o; ⟨γ, e, e ▸ h1 γ q⟩
  let r : G →* F ≃+* F := .mk' (fun γ => (s γ).σ) fun γ => (hs γ).2.2.1
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G →* End ℚ_[l] (Fin T.w → ℚ_[l]), ∀ γ, ρ γ = ms T (s γ) := ⟨⟨⟨fun γ => ms T (s γ), lq_one T r.map_one⟩, fun γ γ' => lq_mul T (r.map_mul γ γ')⟩, fun _ => rfl⟩
  have dc : ∀ γ, Commute (ρ γ) (ρ d) := fun γ => by
    rw [Commute, SemiconjBy, ← map_mul, hρ, hρ, hρ]; exact lq_mul T ((r.map_mul γ d).trans (hs γ).2.2.2.1.eq)
  have zl : (s (d ^ l ^ m)).σ ^ l = 1 := (congrArg (· ^ l) (r.map_pow d _)).trans ((pow_mul _ _ _).symm.trans dn)
  have zl' : ρ (d ^ l ^ m) ^ l = 1 := by rw [← map_pow, hρ]; exact lq_one T ((r.map_pow _ _).trans zl)
  have oz : AutLiesOver b (s (d ^ l ^ m)) 1 := by simpa [pd] using (hs (d ^ l ^ m)).1
  have dk : IsCommutingOrderPrimeAut τ t k₁ (s (d ^ l ^ m)) := ⟨let ⟨f, a, e⟩ := oz; fun c => (a c).trans (congrArg _ (b.j.injective (e c))), zl, (hs _).2.1, fun σ o => by
    obtain ⟨γ, -, e⟩ := lf σ o
    rw [← e, show (s (d ^ l ^ m)).σ = _ from r.map_pow d _]
    exact ((hs γ).2.2.2.1.pow_right _).eq⟩
  have sI' : ∀ γ ∈ insert 1 ({d, δ} : Set G), PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ (π γ) := by
    have : PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ 1 := ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun c _ => (congrArg _ (sub_self c)).trans_lt (norm_zero.trans_lt one_pos)⟩
    rintro _ (rfl | rfl | rfl)
    exacts [π.map_one ▸ this, pd ▸ this, dI]
  have sI : ∀ I : Subgroup (Au l), (∀ σ, σ ∈ I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ) → ({d, δ} : Set G) ⊆ I.comap π := fun I h γ o => (h _).2 (sI' γ (.inr o))
  have key : ∀ (k : FinitePadicSubfield l) (E : Type) [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l (Au l) E) (U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)), k₁.1 ≤ k.1 → (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) →
      IsStableMapLattice (T := T) (U := U) b C τ L t → HasTailMap₂ b C L t (s (d ^ l ^ m)) x w → ∃ (H : Subgroup G) (h : _) (le : V ≤ U), (∀ γ, γ ∈ H ↔ IsIsometryFixingField k (π γ) ∧ s γ = τ (π γ)) ∧
        (C.pb π H h).DeterminantHypotheses g (Submodule.span _ {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ Submodule.inclusion le}) {d, δ} d m 1 := by
    intro k E _ _ C U L k1 hC ⟨a1, a2, a3, a4⟩ ⟨j, j1, j0, j2, j3⟩
    have g1 : ∀ σ ∈ C.H, IsIsometryFixingField k₁ σ := fun σ o => ⟨((hC σ).1.1 o).1, fun c n => ((hC σ).1.1 o).2 c (k1 n)⟩
    let τ₀ : C.H.comap π →* F ≃+* F := .mk' (fun γ => (τ (π γ)).σ) fun γ γ' => (congrArg (fun σ => (τ σ).σ) (π.map_mul γ γ')).trans (ac.mul _ _ (g1 _ γ.2) (g1 _ γ'.2))
    let H := ((r.comp (C.H.comap π).subtype).eqLocus τ₀).map (C.H.comap π).subtype
    have hH : ∀ γ, γ ∈ H ↔ π γ ∈ C.H ∧ s γ = τ (π γ) := fun γ => ⟨by rintro ⟨γ, o, rfl⟩; exact ⟨γ.2, lq_ext o⟩, fun o => ⟨⟨γ, o.1⟩, congrArg ConstantPreservingAut₃.σ o.2, rfl⟩⟩
    have h : ∀ σ ∈ C.H, ∃ γ ∈ H, π γ = σ := fun σ o => let ⟨γ, e, f⟩ := lf σ (g1 σ o); ⟨γ, (hH γ).2 (e ▸ ⟨o, f⟩), e⟩
    have b3 : ∀ γ ∈ H, ∃ g : End ℚ_[l] U, (∀ v, U.subtype (g v) = ρ γ (U.subtype v)) ∧ ∀ j ∈ L, j ∘ₗ g = C.t (π γ) ∘ₗ j := fun γ o => by rw [hρ, ((hH γ).1 o).2]; exact a3 _ ((hH γ).1 o).1
    have b4 : ∀ γ ∈ C.I.comap π, ∃ g : End ℚ_[l] U, (∀ v, U.subtype (g v) = ρ γ (U.subtype v)) ∧ ∀ j ∈ L, C.t (π γ⁻¹) ∘ₗ j ∘ₗ g ∈ L := fun γ o => by rw [hρ, map_inv]; exact a4 _ o _ (hs γ).1 (hs γ).2.1
    have so := fun (W : Type) [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W] => lq_so (W := W) s5 l2 (C.pb π H h) ρ U.subtype U.injective_subtype L a1 a2 b3 b4 (sI _ fun σ => (hC σ).2) (.inl rfl)
      (fun n => show C.t (π _) = 1 by rw [map_zpow, pd, one_zpow, C.mul.1]) zl' dc j1 j0 (fun v o => j2 v (hρ _ ▸ o)) (fun _ : Fin 1 => ⟨d, .inl rfl⟩) fun i i' n => (n (Subsingleton.elim _ _)).elim
    rw [hρ, ← hV] at so
    have : ∀ γ, ∃ f : End ℚ_[l] ↥(U ⊓ V), γ ∈ H ∨ γ ∈ C.I.comap π → ∀ v, (f v).1 = ρ γ v := fun γ => by
      by_cases o : γ ∈ H ∨ γ ∈ C.I.comap π
      · obtain ⟨f, e⟩ : ∃ f : End ℚ_[l] U, ∀ v, U.subtype (f v) = ρ γ (U.subtype v) := o.elim (fun o => (b3 γ o).imp fun _ => And.left) fun o => (b4 γ o).imp fun _ => And.left
        exact ⟨(ρ γ).restrict fun v n => ⟨Set.mem_of_eq_of_mem (e ⟨v, n.1⟩).symm (f _).2, Set.mem_of_eq_of_mem (hρ γ ▸ ((hs γ).2.2.2.2 ⟨v, n.2⟩).symm) (g γ ⟨v, n.2⟩).2⟩, fun _ _ => rfl⟩
      · exact ⟨0, fun n => (o n).elim⟩
    choose f hf using this
    have le : V ≤ U := inf_eq_right.1 (Submodule.eq_of_le_of_finrank_le inf_le_right (rk.trans (s1 l _ _ _ _ _ _ _ _ _ _ (so _ (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _) f hf
      (fun u => ⟨fun ⟨v, e⟩ => e ▸ v.2.2, fun o => ⟨⟨u, u.2, o⟩, rfl⟩⟩) ((Submodule.finrank_mono inf_le_right).trans rk)) _ rfl).1.ge))
    exact ⟨H, h, le, fun γ => (hH γ).trans (and_congr_left' (hC _).1), so _ _ (Submodule.inclusion_injective le) g (fun γ _ v => hρ γ ▸ (hs γ).2.2.2.2 v) (fun u => ⟨fun ⟨v, e⟩ => e ▸ v.2, fun o => ⟨⟨u, o⟩, rfl⟩⟩) rk⟩
  have jz : ∀ (k : FinitePadicSubfield l) (E : Type) [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l (Au l) E) (U : Submodule ℚ_[l] (Fin T.w → ℚ_[l])) (L : Submodule (RationalSubfieldOfPadics l) (U →ₗ[ℚ_[l]] E)), (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) →
      HasTailMap₂ (T := T) b C L t (s (d ^ l ^ m)) x w → ∀ le : V ≤ U, ∃ j ∈ Submodule.span (RationalSubfieldOfPadics l) {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ Submodule.inclusion le}, j ≠ 0 ∧ j ∘ₗ g δ = C.t (π δ) ∘ₗ j := fun k E _ _ C U L hC a4 le => (by
      obtain ⟨j, j1, j0, j2, j3⟩ := a4
      refine ⟨j ∘ₗ Submodule.inclusion le, Submodule.subset_span ⟨j, j1, 0, rfl⟩, fun o => j0 (LinearMap.ext fun u => ?_), LinearMap.ext fun v => j3 _ ((hC _).2.2 dI) _ (hs δ).1 (hs δ).2.1 dx dw _ _ ((hs δ).2.2.2.2 v)⟩
      obtain ⟨v, q⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero (g (d ^ l ^ m) - 1)).2 fun v o => Subtype.ext (lq_inj (hρ _ ▸ zl') (hV.le v.2) (((hs _).2.2.2.2 v).symm.trans (congrArg _ (sub_eq_zero.1 o))))) ⟨_, hV.ge ⟨u, rfl⟩⟩
      have := j2 (u - Submodule.inclusion le v) ((map_sub _ u.1 v.1).trans (sub_eq_sub_iff_sub_eq_sub.1 ((congrArg Subtype.val q).symm.trans (congrArg (· - v.1) ((hs _).2.2.2.2 v)))))
      exact (sub_eq_zero.1 ((j.map_sub _ _).symm.trans this)).trans (LinearMap.congr_fun o v))
  refine ⟨?_, fun F' _ _ τ' T' t' n Ψ g11 ac' ht' n0 hΨ hA => ?_⟩
  · obtain ⟨ks, k1, pk⟩ := picard_maps_statement_holds l Ω κ F b a ε k₁ τ T l2 ss ac F τ T k₀ t x w _ t 0 Fin.elim0 ac ht ht dk td fun i => i.elim0
    suffices ∀ (k : FinitePadicSubfield l) (E : Type) [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l (Au l) E), k₁.1 ≤ k.1 → (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) → PicardMapsCondition b C τ τ T T k t x w (s (d ^ l ^ m)) t Fin.elim0 →
        MotivicMarkedExtensions.S.NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ H₁ ∧ π γ ∈ C.H) ∧ a = (C.t (π γ), g₁ γ)} (g₁ d) → ∀ n (W : Submodule ℚ_[l] ((Fin n → V₁) × V)), (∀ w ∈ W, ∀ γ, (g₁ γ ∘ w.1, g γ w.2) ∈ W) → ∀ w ∈ W, (0, w.2) ∈ W from
      ⟨ks, fun k Λ C kk is => this k _ C (k1.trans kk) (fun σ => ⟨(is.2.2 σ).1, (is.2.2 σ).2.1⟩) (pk k Λ C kk is)⟩
    rintro k E _ _ C k1 hC ⟨U, L, -, -, a1, a4, -⟩ nh
    obtain ⟨H, h, le, hH, so⟩ := key k _ C U L k1 hC a1 a4
    obtain ⟨j, j1, j0, j2⟩ := jz k E C U L hC a4 le
    exact MotivicMarkedExtensions.S.zero_snd_mem_of_invariant_submodule (fun W o => s2_of s1 l _ _ _ _ _ _ _ _ _ _ so W fun γ _ => o γ) j0 nh (by
      rintro _ ⟨γ, rfl | o, rfl⟩
      exacts [⟨_, rfl, j2⟩, ⟨γ, rfl, so.la.2.1 j1 γ ((hH γ).2 ⟨(hC _).1.1 o.2, h1 γ o.1⟩)⟩])
  have := (Set.toFinite (insert 1 ({d, δ} : Set G))).fintype
  choose s' A o1 o2 o3 o4 o5 o6 using fun γ : ↥(insert 1 ({d, δ} : Set G)) => hA γ (sI' γ γ.2)
  choose a' Na N0 co ea using o3
  let e := Fintype.equivFin (↥(insert 1 ({d, δ} : Set G)) × Fin n × Fin n)
  obtain ⟨ks, k1, pk⟩ := picard_maps_statement_holds l Ω κ F b a ε k₁ τ T l2 ss ac F' τ' T' k₀ t x w _ t' _ (fun i => a' (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2) ac' ht ht' dk td fun i => co _ _ _
  suffices ∀ (k : FinitePadicSubfield l) (E : Type) [AddCommGroup E] [Module ℚ_[l] E] (C : Cy l (Au l) E), k₁.1 ≤ k.1 → (∀ σ, (σ ∈ C.H ↔ IsIsometryFixingField k σ) ∧ (σ ∈ C.I ↔ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₀ σ)) → (∀ (k' : FinitePadicSubfield l) y, (∀ σ, PadicSections.G.LocalCurveModels.IsInertiaElement₄ k' σ → C.t σ y = y) → y = 0) → FieldPairCondition k₀ k →
      PicardMapsCondition b C τ τ' T T' k t x w (s (d ^ l ^ m)) t' (fun i => a' (e.symm i).1 (e.symm i).2.1 (e.symm i).2.2) → MotivicMarkedExtensions.S.NoPairEquivariantMap {a | ∃ γ, (γ = δ ∨ γ ∈ H₁ ∧ π γ ∈ C.H) ∧ a = (C.t (π γ), g₁ γ)} (g₁ d) →
      ∃ ψ ∈ Ψ, ψ ∘ₗ .inl _ _ _ ≠ 0 ∧ ∀ i, ∃ φ, ∃ n ≠ (0 : ℤ), IsCorrespondence₂ φ ∧ ∀ v : V, φ (T.b v) = T'.b (n • ψ (v, 0) i) from
    ⟨ks, fun k Λ C kk is => this k _ C (k1.trans kk) (fun σ => ⟨(is.2.2 σ).1, (is.2.2 σ).2.1⟩) (n_nz is) is.1 (pk k Λ C kk is)⟩
  clear pk k1 ks
  rintro k E _ _ C k1 hC nz nl ⟨U, L, U', L', a1, a4, ⟨b1, b2, b3, b4⟩, b5, b6, b7, k', m9⟩ nh
  obtain ⟨H, h, le, hH, so⟩ := key k _ C U L k1 hC a1 a4
  obtain ⟨fr, d2, -, fu, -⟩ := s1 l _ _ _ _ _ _ _ _ _ _ so _ rfl
  obtain ⟨f1, J, f2, f3⟩ := id fu
  choose! c c1 c2 using id h
  have eq : ∀ ψ ∈ Ψ, ∀ γ ∈ H, ∀ v i, ψ (g γ v, 0) i = ms T' (τ' (π γ)) (ψ (v, 0) i) := fun ψ o γ u v i => by
    obtain ⟨γ', q, e⟩ := lf₁ _ (gk_of_field_le k1 ((hH γ).1 u).1)
    rw [show g γ v = g γ' v from Subtype.ext (by rw [(hs _).2.2.2.2, (hs _).2.2.2.2, h1 _ q, e, ((hH γ).1 u).2]), ← e, ← (hΨ ψ o).2 γ' q (e ▸ gk_of_field_le k1 ((hH γ).1 u).1), LinearMap.prodMap_apply, map_zero]
  have sp := fun ψ (o : ψ ∈ Ψ) i => b5 _ (fun σ => g (c σ)) (LinearMap.proj i ∘ₗ ψ ∘ₗ .inl _ _ _) ⟨fun σ u => f1 _ (c1 σ u), J, fun i σ u => (f2 i _ (c1 σ u)).trans (congrArg (C.t · ∘ₗ J i) (c2 σ u)), f3⟩
    fun σ u => LinearMap.ext fun v => (eq ψ o _ (c1 σ u) v i).trans (by rw [c2 σ u]; rfl)
  let up : (Fin n → U') →ₗ[ℚ_[l]] Fin n → Fin T'.w → ℚ_[l] := U'.subtype.compLeft _
  have ui : Injective up := fun y y' o => funext fun i => Subtype.ext (congrFun o i)
  obtain ⟨k₅, h5⟩ := ev_all Finset.univ fun z : _ × _ × _ => o6 z.1 z.2.1 z.2.2
  obtain ⟨k₆, n6, l6⟩ := exists_common_extension_field k₀ ![k, k', k₅]
  have cJ : ∀ σ, PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₆ σ → ∃ γ ∈ {γ | γ ∈ H ∧ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₆ (π γ)}, π γ = σ := fun σ o => have u := (hC σ).1.2 (gk_of_field_le (l6 0) o.1); ⟨c σ, ⟨c1 σ u, (c2 σ u).symm ▸ o⟩, c2 σ u⟩
  have mi : ∀ s, Injective (ms T' s) := fun s => (injective_iff_map_eq_zero _).2 (eq_zero_of_matrix_push_eq_zero T' _)
  obtain ⟨ψ₀, p1, ψ, pe, p0, p2⟩ := MotivicMarkedExtensions.S.exists_ne_zero_map_comp_proj_mem t3 so (jz k E C U L hC a4 le)
    (q4_top _ fu) (fun γ => ms T' (τ' (π γ))) (J := {γ | γ ∈ H ∧ PadicSections.G.LocalCurveModels.IsInertiaElement₄ k₆ (π γ)}) (D := {γ | γ ∈ H₁ ∧ π γ ∈ C.H}) (fun _ o => o.1) (fun γ o => (hH γ).2 ⟨(hC _).1.1 o.2, h1 γ o.1⟩)
    (fun y o => nz k₆ y fun σ q => let ⟨γ, u, e⟩ := cJ σ q; e ▸ o γ u) (fun σ o σ' o' => m9 _ _ ⟨gk_of_field_le (l6 1) o.2.1, o.2.2⟩ (gk_of_field_le (l6 1) o'.2.1)) L' b1 b2 (fun γ o => ⟨mi _, fun σ q => by
      have u := ((hH γ).1 o).1
      obtain ⟨σ', q', e⟩ := cJ _ (inertia_conj_of_isCurveGroupOver n6 (gk_of_field_le nl.1 u) q.2)
      exact ⟨σ', q', (lq_mul T' (ac'.mul _ _ (gk_of_field_le k1 u) (gk_of_field_le k1 ((hH σ).1 q.1).1))).symm.trans ((congrArg (fun z => ms T' (τ' z)) (by rw [e, inv_mul_cancel_right])).trans
        (lq_mul T' (ac'.mul _ _ (gk_of_field_le k1 ((hH σ').1 q'.1).1) (gk_of_field_le k1 u))))⟩, b3 _ ((hC _).1.2 ((hH γ).1 o).1)⟩) Ψ g₁ g11 n0
    (fun ψ o => ⟨(hΨ ψ o).1, fun i => ⟨fun γ u v => eq ψ o γ u v i, fun γ u v => by rw [← (hΨ ψ o).2 γ u.1 (gk_of_field_le k1 ((hC _).1.1 u.2)), LinearMap.prodMap_apply, map_zero], fun v _ => (sp ψ o i v).2⟩⟩)
    (fun γ i j => if q : γ ∈ insert 1 ({d, δ} : Set G) then ms T' (s' ⟨γ, q⟩) * A ⟨γ, q⟩ i j else 0) (fun γ q => by
      simp only [dif_pos q]
      obtain ⟨f, e1, e2⟩ := b4 _ ((hC _).2.2 (sI' γ q)) _ (o1 ⟨γ, q⟩) (o2 _)
      have fs : Surjective f := LinearMap.injective_iff_surjective.1 fun y y' o => Subtype.ext (mi _ (by rw [← e1, ← e1, o]))
      refine ⟨fun i j => ⟨fun σ u => ?_, fun y u => ?_⟩, o4 ⟨γ, q⟩, o5 ⟨γ, q⟩⟩
      · obtain ⟨σ', q', e⟩ := cJ _ (inertia_conj_of_isCurveGroupOver n6 (sI' γ q).1 u.2)
        exact ⟨σ', q', e ▸ h5 _ (gk_of_field_le (l6 2) u.2.1) (⟨γ, q⟩, i, j) (Finset.mem_univ _)⟩
      obtain ⟨y', u', r⟩ := b6 (e (⟨γ, q⟩, i, j)) _ (e2 y u)
      refine ⟨_, L'.smul_mem (Na ⟨γ, q⟩ i j : RationalSubfieldOfPadics l)⁻¹ u', fun v v' o => ?_⟩
      obtain ⟨z, rfl⟩ := fs v'
      rw [LinearMap.smul_apply, r v (Na ⟨γ, q⟩ i j • z) (by simp only [e.symm_apply_apply, ea]; exact congrArg (Na ⟨γ, q⟩ i j • ·) (mi _ ((e1 z).symm.trans o))), map_zsmul, ← Int.cast_smul_eq_zsmul (RationalSubfieldOfPadics l), inv_smul_smul₀ (Int.cast_ne_zero.2 (N0 _ i j)), ← map_inv]
      rfl) nh
  replace pe : ∀ v, up (ψ v) = ψ₀ (v, 0) := LinearMap.congr_fun pe
  subst hV
  obtain ⟨n', hn⟩ : ∃ n', finrank ℚ_[l] (ms T (s (d ^ l ^ m)) - 1).range = 2 * n' := fr ▸ ((((Fact.out : l.Prime).even_sub_one l2).mul_left _).mul_left _).two_dvd
  have mem : ∀ y ∈ Submodule.span (RationalSubfieldOfPadics l) {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ Submodule.inclusion le}, ∃ j ∈ L, y = j ∘ₗ Submodule.inclusion le := fun y o => Submodule.span_induction (fun _ ⟨j, a, _, b⟩ => ⟨j, a, b⟩) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨c, f, rfl⟩; exact ⟨_, add_mem b f, rfl⟩) (by rintro c _ _ ⟨a, b, rfl⟩; exact ⟨_, L.smul_mem c b, rfl⟩) o
  obtain ⟨y, y1, y2⟩ := exists_linearIndependent_mem_of_rank_span _ (4 * n') (d2.trans (by rw [← fr, hn]; omega))
  choose y' y3 y4 using fun i => mem _ (y1 i)
  have pw : ∀ i : ℕ, ψ₀ ∘ₗ (g (d ^ i)).prodMap (g₁ d ^ i) ∈ Ψ := fun i => by
    induction i with
    | zero => rw [pow_zero, map_one, pow_zero]; exact p1
    | succ i o => rw [pow_succ, map_mul, pow_succ]; exact (hΨ _ o).1
  have pe' : ∀ v, (ψ₀ ∘ₗ (g (d ^ l ^ m)).prodMap (g₁ d ^ l ^ m) - ψ₀ :) (v, 0) = up (ψ ((g (d ^ l ^ m) - 1) v)) := fun v => by simp [pe]
  have zi : Injective ⇑(g (d ^ l ^ m) - 1) := (injective_iff_map_eq_zero _).2 fun v o => Subtype.ext (lq_inj (hρ _ ▸ zl') v.2 (((hs _).2.2.2.2 v).symm.trans (congrArg _ (sub_eq_zero.1 o))))
  refine ⟨_, sub_mem (pw (l ^ m)) p1, fun o => p0 (LinearMap.ext fun v => ?_), fun i => ?_⟩
  · obtain ⟨v, rfl⟩ := LinearMap.injective_iff_surjective.1 zi v
    exact ui ((pe' v).symm.trans ((LinearMap.congr_fun o v).trans up.map_zero.symm))
  · obtain ⟨φ, n₁, n1, cr, hφ⟩ := b7 _ le (fun σ => g (c σ)) n' (LinearMap.proj i ∘ₗ ψ) rfl hn (fun σ o => by
      have u := (hC σ).1.2 o
      refine ⟨lq_det s6 l2 ac.ff.2.1 T oz ((congrArg (AutLiesOver b (s (c σ))) (c2 σ u)).mp (hs (c σ)).1) (hρ _ ▸ zl') (by rw [← hρ, ← hρ, map_pow]; exact (dc _).pow_right _) _ (hs _).2.2.2.2 hn, fun v => ⟨?_, ?_⟩⟩
      · rw [(hs _).2.2.2.2, ((hH _).1 (c1 σ u)).2, c2 σ u]
      · exact (congrFun (pe _) i).trans ((eq _ p1 _ (c1 σ u) v i).trans (by rw [c2 σ u, ← pe]; rfl))) ⟨fun q => ⟨_, y3 q⟩, funext y4 ▸ y2⟩ fun j o => mem _ (p2 j o i)
    refine ⟨φ, n₁, n1, cr, fun v => (hφ v ((g (d ^ l ^ m) - 1) v) (congrArg (· - v.1) ((hs _).2.2.2.2 v))).trans ?_⟩
    exact congrArg (fun y => T'.b (n₁ • y i)) (pe' v).symm
end ProPGrothendieck.AbsoluteGenusZero.N
