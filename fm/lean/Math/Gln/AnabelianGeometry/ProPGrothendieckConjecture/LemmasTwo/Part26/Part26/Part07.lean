import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part26.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open AbsoluteGrothendieck.L0 (Qb)
theorem th_mk {G P : Type} [Group G] [Group P] (af : P →* G) (inj : Function.Injective af) (θ : G) (h : ∀ d, ∃ d', θ * af d = af d' * θ)
    (h' : ∀ d, ∃ d', θ⁻¹ * af d = af d' * θ⁻¹) : ∃ c : MulAut P, ∀ d, θ * af d = af (c d) * θ := by
  choose f hf using h
  choose f' hf' using h'
  have L : Function.LeftInverse f' f := fun d => inj (mul_right_cancel (b := θ⁻¹) (by rw [← hf' (f d), eq_mul_inv_of_mul_eq (hf d).symm]; group))
  have R : Function.RightInverse f' f := fun d => inj (mul_right_cancel (b := θ) (by rw [← hf (f' d), eq_mul_of_mul_inv_eq (hf' d).symm]; group))
  refine ⟨⟨⟨f, f', L, R⟩, fun d e => inj (mul_right_cancel (b := θ) ?_)⟩, hf⟩
  calc af (f (d * e)) * θ = θ * af d * af e := by rw [← hf, map_mul, mul_assoc]
    _ = af (f d) * (θ * af e) := by rw [hf d, mul_assoc]
    _ = af (f d * f e) * θ := by rw [hf e, map_mul, mul_assoc]
theorem continuous_mulAut_of_intertwining {P F : Type} [Field F] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] (af : P →* RingAut F) (inj : Function.Injective af)
    (op : ∀ z, IsOpen {d | af d z = z}) {θ : RingAut F} {c : MulAut P} (h : ∀ d, θ * af d = af (c d) * θ) : Continuous c := by
  refine continuous_of_continuousAt_one c ?_
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨V, VU, oV, m1⟩ := mem_nhds_iff.1 hU
  have cl : ∀ z, IsClosed {d | af d z = z} := fun z => ((MulAction.stabilizer (RingAut F) z).comap af).isClosed_of_isOpen (op z)
  obtain ⟨B, hB⟩ := oV.isClosed_compl.isCompact.elim_finite_subcover (fun z : F => {d | af d z = z}ᶜ) (fun z => (cl z).isOpen_compl) (fun d hd => by
    by_contra q
    have q' : ∀ z, af d z = z := fun z => by_contra fun n => q (Set.mem_iUnion.2 ⟨z, n⟩)
    exact hd (by rw [inj (show af d = af 1 from RingEquiv.ext fun z => by rw [q' z, map_one]; rfl)]; exact m1))
  refine Filter.mem_map.2 (Filter.mem_of_superset ((isOpen_biInter_finset (s := B) (f := fun z => {d | af d (θ⁻¹ z) = θ⁻¹ z}) fun z _ => op _).mem_nhds
    (Set.mem_iInter₂.2 fun z _ => by rw [Set.mem_ofPred_eq, map_one]; rfl)) fun d hd => VU ?_)
  by_contra q
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 (hB q)
  obtain ⟨zB, hz⟩ := Set.mem_iUnion.1 hz
  refine hz ?_
  show af (c d) z = z
  rw [eq_mul_inv_of_mul_eq (h d).symm]
  show θ (af d (θ⁻¹ z)) = z
  rw [show af d (θ⁻¹ z) = θ⁻¹ z from Set.mem_iInter₂.1 hd z zB]
  exact θ.apply_symm_apply z
theorem th_of (df : DecompositionFieldImmediate) (km : TowerLayersStatement) : TameGeneratorStatement := by
  intro p _ X N ⟨_, ⟨B, hB⟩, ad, nm⟩
  obtain ⟨na, vc, -, sm, -⟩ := X.gd
  obtain ⟨-, -, -, -, sur, fT, -⟩ := km p X ⊤ _ rfl
  have : CharZero X.T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) X.T.KK).injective
  have : CharZero N := ⟨fun a b h => Nat.cast_injective (R := X.T.KK) (by simpa using congrArg Subtype.val h)⟩
  have : IsGalois N X.T.KK := { to_isSeparable := inferInstance, to_normal := nm }
  have NT : ∀ a ∈ N, a ∈ fx (Qb p) X.T.af ⊤ := fun a o => ad ▸ IntermediateField.subset_adjoin _ _ o
  have vp : X.v (p : X.T.KK) < 1 := by
    have := (Padic.norm_natCast_lt_one_iff (p := p) (n := p)).2 dvd_rfl
    rwa [← norm_algebraMap' (Qb p), map_natCast, ← vc, map_natCast] at this
  have V1 : ∀ a : X.T.KK, a ≠ 0 → ∃ c : Qb p, X.v a = ‖c‖ := fun a a0 => by
    obtain ⟨n, n0, g, e⟩ := exists_abv_pow_eq_abv_algebraMap (K := N) na df a0
    have g0 : g.1 ≠ 0 := fun q => (pow_pos (X.v.pos a0) n).ne' (e.trans (by rw [show algebraMap N X.T.KK g = g.1 from rfl, q, map_zero]))
    obtain ⟨N', ϖ, -, b1, -, b2⟩ := sm.2.1 {⟨g.1, NT _ g.2⟩}
    obtain ⟨z, hz⟩ := (b2 _ (b1 _ (Finset.mem_singleton_self _))).1 g0
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ ^ z) (Nat.pos_of_ne_zero n0)
    exact ⟨c, (pow_left_inj₀ (X.v.nonneg _) (norm_nonneg _) n0).1 (by rw [e, ← norm_pow, hc, norm_zpow]; exact hz)⟩
  have lc : ∀ A : Finset X.T.KK, ∃ π ≠ 0, ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, X.v a = X.v π ^ n := fun A => by
    classical
    choose! c hc using V1
    obtain ⟨N', ϖ, -, b1, -, b2⟩ := sm.2.1 (insert ⟨algebraMap _ _ (p : Qb p), IntermediateField.algebraMap_mem _ _⟩
      (A.image fun a => (⟨algebraMap _ _ (c a), IntermediateField.algebraMap_mem _ _⟩ : fx (Qb p) X.T.af ⊤)))
    have p0 : (p : X.T.KK) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have ϖ0 : ϖ ≠ 0 := fun q => by
      obtain ⟨z, hz⟩ := (b2 _ (b1 _ (Finset.mem_insert_self _ _))).1 (show algebraMap (Qb p) X.T.KK (p : Qb p) ≠ 0 by rw [map_natCast]; exact p0)
      replace hz : X.v (algebraMap (Qb p) X.T.KK (p : Qb p)) = ‖ϖ‖ ^ z := hz
      rw [map_natCast, q, norm_zero] at hz
      rcases eq_or_ne z 0 with rfl | z0
      · rw [zpow_zero] at hz; exact vp.ne hz
      · rw [zero_zpow _ z0] at hz; exact (X.v.pos p0).ne' hz
    refine ⟨algebraMap _ _ ϖ, (map_ne_zero _).2 ϖ0, fun a m a0 => ?_⟩
    obtain ⟨z, hz⟩ := (b2 _ (b1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)))).1
      ((map_ne_zero _).2 fun q => (X.v.pos a0).ne' (by rw [hc a a0, q, norm_zero]))
    exact ⟨z, by rw [vc, hc a a0, ← vc]; exact hz⟩
  obtain ⟨θ, i1, i2, i3⟩ := th_inf (K := N) na df vp lc
  have st : ∀ ρ : RingAut X.T.KK, (∀ a ∈ N, ρ a = a) → ∀ z ∈ fx (Qb p) X.T.af ⊤, ρ z ∈ fx (Qb p) X.T.af ⊤ := fun ρ fN z hz => by
    obtain ⟨g, hg⟩ := exists_padicAbsGaloisGroup_pow_apply_algebraMap (θ := ρ) fun c => fN _ (hB.ge (Subfield.subset_closure (Or.inr ⟨c, rfl⟩)))
    rw [← ad] at hz ⊢
    exact IntermediateField.adjoin_induction (Qb p) (p := fun z _ => ρ z ∈ IntermediateField.adjoin (Qb p) (N : Set X.T.KK))
      (fun x hx => (fN x hx).symm ▸ IntermediateField.subset_adjoin _ _ hx) (fun x => (show ρ _ = _ from hg 1 x) ▸ IntermediateField.algebraMap_mem _ _)
      (fun x y _ _ a b => (map_add ρ x y).symm ▸ add_mem a b) (fun x _ a => (map_inv₀ ρ x).symm ▸ inv_mem a) (fun x y _ _ a b => (map_mul ρ x y).symm ▸ mul_mem a b) hz
  have cj : ∀ ρ : RingAut X.T.KK, (∀ a ∈ N, ρ a = a) → ∀ d, ∃ d', ρ * X.T.af d = X.T.af d' * ρ := fun ρ fN d => by
    have fN' : ∀ a ∈ N, ρ⁻¹ a = a := fun a h => (ρ.symm_apply_eq).2 (fN a h).symm
    obtain ⟨d', -, h⟩ := sur (AlgEquiv.ofRingEquiv (f := ρ * X.T.af d * ρ⁻¹) fun z => by
      show ρ (X.T.af d (ρ⁻¹ z.1)) = z.1
      rw [(fT _).1 (st _ fN' _ z.2) d trivial]; exact ρ.apply_symm_apply _)
    exact ⟨d', mul_inv_eq_iff_eq_mul.1 (RingEquiv.ext h)⟩
  have tN : ∀ a ∈ N, (θ : X.T.KK ≃+* X.T.KK) a = a := fun a h => θ.commutes ⟨a, h⟩
  obtain ⟨c, hc⟩ := th_mk X.T.af X.T.inj (θ : X.T.KK ≃+* X.T.KK) (cj _ tN) (cj _ fun a h => (RingEquiv.symm_apply_eq _).2 (tN a h).symm)
  have pw : ∀ (n : ℕ) a, ((θ : X.T.KK ≃+* X.T.KK) ^ n : RingAut X.T.KK) a = (θ ^ n) a := fun n => n.rec (fun _ => rfl) fun n ih a => by
    rw [pow_succ, pow_succ]; exact ih _
  exact ⟨θ, c, ⟨tN, continuous_mulAut_of_intertwining X.T.af X.T.inj X.T.lin.2 hc, hc, fun a => (i2 a).imp fun m y => ⟨y.1, (pw m a).trans y.2⟩⟩,
    fun a => ⟨i1 a, fun h => (i3 a h).imp fun k y => y.elim fun g e => ⟨g.1, g.2, e⟩⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
