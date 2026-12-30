import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SpecialisationCompactness
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.EulerFactorDivision
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.NormalBoundaryRing
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Defs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Filter Function

variable {p d : ℕ} [Fact p.Prime] {D : Setting p} {X : R.SliceRing p d} (T : Tower D X.Λ) {N : D.Layer → ℕ}

theorem TorusRestriction.map_map {G H K : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
    [CommGroup K] [TopologicalSpace K] [IsFiniteZpModule p K] {E : Edge p G} {E' : Edge p H} {E'' : Edge p K} {φ ψ χ} (a : E.IsHom E' φ) (b : E'.IsHom E'' ψ)
    (c : E.IsHom E'' χ) (e : ∀ g, ψ (φ g) = χ g) : (Edge.map b (.id X.Λ)).comp (Edge.map a (.id X.Λ)) = Edge.map c (.id X.Λ) := by
  obtain rfl : ψ.comp φ = χ := DFunLike.ext _ _ e
  exact RingHom.ext fun x => by rw [RingHom.comp_apply, Edge.map_map (h := a) (f := .id _) b _ c x]; simp only [RingHom.id_comp]

theorem TorusRestriction.res_res {S S' : Lev D} (h : S' ≤ S) (x) : Lev.res X.Λ (bot_le : ⊥ ≤ S') (Lev.res X.Λ h x) = Lev.res X.Λ bot_le x := by
  have : (Lev.res X.Λ (bot_le : ⊥ ≤ S')).comp (Lev.res X.Λ h) = Lev.res X.Λ bot_le :=
    TorusRestriction.map_map (Lev.isHom h) (Lev.isHom bot_le) (Lev.isHom bot_le) (toTor_surjective.forall.2 fun _ => by simp only [Tor.map_toTor])
  rw [← this, RingHom.comp_apply]

theorem TorusRestriction.cancel {A B : Type} [CommRing A] [CommRing B] [IsDomain B] (ρ : A →+* B) {F F' e₁ a x : A} {f e e₂ b : B} {n : ℕ} (z : f ≠ 0) (e0 : e ≠ 0)
    (h : ρ F = e * f) (h₁ : F = e₁ * F') (h₂ : ρ F' = e₂ * f) (k : ρ a = (e * e) ^ n * b) (k₁ : a = (e₁ * e₁) ^ n * x) : ρ x = (e₂ * e₂) ^ n * b := by
  obtain rfl : e = ρ e₁ * e₂ := mul_right_cancel₀ z (by rw [← h, h₁, map_mul, h₂, mul_assoc])
  simp only [k₁, map_mul, map_pow] at k
  exact mul_left_cancel₀ (pow_ne_zero n (mul_self_ne_zero.2 (left_ne_zero_of_mul e0))) (k.trans (by ring))

set_option maxHeartbeats 600000 in
theorem Tower.restrict (h : ∀ 𝓒 : Finset (D.Layer × Finset D.Probe), ∀ᶠ S : Lev D in atTop,
      ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (j : _ →+* K), Injective j ∧ T.Solved S j N 𝓒)
    {K : Type} [Field K] [IsAlgClosed K] {j : _ →+* K} (hj : Injective j) : T.Solved ⊥ j N Set.univ := by
  refine TorusRestriction.compact (fun L Q w => N L ≤ Q.card → Rational (.range (j ∘ algebraMap (Iwasawa X.Λ (D.T (⊥ : Lev D).S)) _)) (.range j) w) fun 𝓒 => ?_
  obtain ⟨S, desc, K₀, _, _, j₀, h₀, lam, w, hl, s⟩ := ((frequently_descends D X.Λ).and_eventually (h 𝓒)).exists
  have inj (S : Lev D) : Injective (algebraMap (Iwasawa X.Λ (D.T S.S)) (S.edge.𝔸 X.Λ)) := by apply Edge.algebraMap_injective
  have cz (S) := (RingHom.charZero_iff (inj S)).1 inferInstance
  have sol (L Q) (g : (L, Q) ∈ 𝓒 ∧ L.Safe ∧ L.Splits Q) := (s L Q g.1 g.2.1 g.2.2).1
  choose! e _ e0 he using fun L Q => T.norm_relation_layer (bot_le : ⊥ ≤ S) (L := L) (Q := Q)
  obtain ⟨w', hw⟩ := TorusRestriction.down (cz ⊥) h₀ hj (Lev.res X.Λ bot_le) (T.F ⊥) sol fun L Q => algebraMap _ _ (e L Q)
  refine ⟨lam, w', hl, fun L Q c sf sp => ?_⟩
  obtain ⟨s', div⟩ := hw L Q ⟨c, sf, sp⟩ ((map_ne_zero_iff _ (inj _)).2 (e0 L Q sf sp)) (he L Q sf sp)
  replace s' := s' fun ab => T.norm_blk S sf sp ab K j hj
  refine ⟨s', fun le => ⟨fun m => (((s L Q c sf sp).2 le).both m).elim fun a h => (div none m a h).imp fun _ => (·.1), fun Y hY m => ?_⟩⟩
  by_cases! z : ∀ t J, (T.F ⊥).lay L Q t J = 0
  · refine TorusRestriction.os_mem_subring (j.comp (algebraMap (Iwasawa X.Λ (D.T (⊥ : Lev D).S)) _)).range (some Y) m fun t a => ?_
    rw [(s'.isLagrangianPlucker_of_solves t).eq_zero (fun J => by rw [s'.form, Forms.map_lay, z, map_zero]) a]; exact Subring.zero_mem _
  obtain ⟨t, J, z⟩ := z
  obtain ⟨a, ha⟩ := ((s L Q c sf sp).2 le).tensor Y hY m
  obtain ⟨b, hb, eb⟩ := div (some Y) m _ ha
  refine (desc a b fun S' le => ?_).imp fun _ e => (congrArg j e).trans hb
  obtain ⟨e₁, m₁, n₁, h₁⟩ := T.norm_relation_layer le sf sp
  obtain ⟨e₂, m₂, -, h₂⟩ := T.norm_relation_layer (bot_le : ⊥ ≤ S') sf sp
  obtain ⟨K₁, _, _, j₁, i₁⟩ := TorusRestriction.exists_field (S'.edge.𝔸 X.Λ)
  obtain ⟨_, k⟩ := TorusRestriction.down (cz S') h₀ i₁ (Lev.res X.Λ le) (T.F S') sol fun _ _ => algebraMap _ _ e₁
  obtain ⟨x, -, ex⟩ := (k L Q ⟨c, sf, sp⟩ ((map_ne_zero_iff _ (inj _)).2 n₁) h₁).2 (some Y) m _ ha
  refine ⟨x, _, pow_mem (mul_mem m₁ m₁) m.length, _, pow_mem (mul_mem m₂ m₂) m.length, ?_, ?_⟩ <;> rw [RingHom.map_pow, RingHom.map_mul]
  exacts [ex, TorusRestriction.cancel _ z ((map_ne_zero_iff _ (inj _)).2 (e0 L Q sf sp)) ((TorusRestriction.res_res le _).trans (he L Q sf sp t J)) (h₁ t J) (h₂ t J)
    ((TorusRestriction.res_res le _).trans eb) ex]

end ArtinSoluble.L.LagrangianBundles
