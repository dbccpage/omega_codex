import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.ResidueField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Ideal.Quotient

theorem exists_den {R : Type} [CommRing R] [IsDomain R] {N : Submodule R (FractionRing R)} (hN : N.FG) :
    ∃ u : R, u ≠ 0 ∧ ∀ x ∈ N, ∃ r : R, algebraMap R (FractionRing R) r = u • x := by
  obtain ⟨s, rfl⟩ := hN
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) s
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, fun x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem x hx => exact hb x hx
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, hr⟩ := hx; obtain ⟨r', hr'⟩ := hy
    exact ⟨r + r', by rw [map_add, hr, hr', smul_add]⟩
  | smul c x _ hx =>
    obtain ⟨r, hr⟩ := hx
    exact ⟨c * r, by rw [map_mul, hr]; simp only [Algebra.smul_def]; ring⟩

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

theorem local_alg_quot [h : 𝔶.IsPrime] : IsLocalHom (algebraMap O (𝒰 O D.K n ⧸ 𝔶)) := by
  have := Summands₂.mk_local (O := O) (D := D) h.ne_top
  refine ⟨fun a ha => ?_⟩
  have e : algebraMap O (𝒰 O D.K n ⧸ 𝔶) a = mkₐ O 𝔶 (algebraMap O _ a) := ((mkₐ O 𝔶).commutes a).symm
  rw [e] at ha
  have h3 := (isUnit_of_map_unit (mkₐ O 𝔶) _ ha).map (Ser.const O)
  rwa [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at h3

omit [IsScal p O] in
theorem co_map_lin {m : ℕ} {R : Type} [CommRing R] (f : 𝒰 O D.K m → R) (hadd : ∀ a b, f (a + b) = f a + f b) (h1 : f 1 = 0)
    (h0 : f 0 = 0) (a : SCo D.K m) : ((uS O D.K m).map f).co a = f (Ser.X O a) + ((uS O D.K m).map fun _ => (0 : R)).co a := by
  rcases a with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩) | ⟨g, (⟨i, k⟩ | j)⟩ | ⟨v, i⟩ | ⟨v, (⟨i, k⟩ | j)⟩ <;>
    simp [Sol.co, Loc.co, Par.co, ElementCoordinate.val, uS, Sol.of, Loc.of, Par.of, ElementCoordinate.of, Matrix.one_apply, hadd, h1] <;>
    (try split_ifs) <;> (try simp [h1, h0]) <;> (try ring)

theorem frame_equations_of_vanishing {m : ℕ} (S : D.K.Lev) {B : Type} [CommRing B] (Λ : 𝒰 O D.K m →+* B) (hΛ : ∀ r ∈ sols O m S, Λ r = 0) :
    ((uS O D.K m).map Λ).x 1 = 1 ∧
    (∀ g h, ((uS O D.K m).map Λ).x (g * h) =
      groupLaw₂ ((uS O D.K m).map Λ).t (((uS O D.K m).map Λ).x g) (((uS O D.K m).map Λ).x h)) ∧
    (∀ g ∈ inertiaOff D.K.G S.set, ((uS O D.K m).map Λ).x g = 1) ∧
    (∀ v : TamePrime D.K, (((uS O D.K m).map Λ).x (tau v.1)).y =
      1 + orderPolyShift ((uS O D.K m).map Λ).t (((uS O D.K m).map Λ).η v) (((uS O D.K m).map Λ).x (frob v.1)).y) ∧
    (∀ v : TamePrime D.K, v.1 ∉ S.primes → ((uS O D.K m).map Λ).η v = 0) ∧
    ∀ (v : WildPrime D.K) (g : Dec v.1), groupLaw₂ ((uS O D.K m).map Λ).t (((uS O D.K m).map Λ).x g) (((uS O D.K m).map Λ).j v) =
      groupLaw₂ ((uS O D.K m).map Λ).t (((uS O D.K m).map Λ).j v) (((uS O D.K m).map Λ).c v g) := by
  have hne : sols O m S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have := Summands₂.mk_local (O := O) (D := D) hne
  have hQ : IsSol S ((uS O D.K m).map (Ideal.Quotient.mkₐ O (sols O m S))) :=
    (sols_le_ker _).1 fun r hr => by
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hr
  set Λ' := Ideal.Quotient.lift (sols O m S) Λ hΛ
  have e : (uS O D.K m).map Λ = ((uS O D.K m).map (Ideal.Quotient.mkₐ O (sols O m S))).map Λ' := rfl
  rw [e]
  set Q := (uS O D.K m).map (Ideal.Quotient.mkₐ O (sols O m S))
  refine ⟨?_, fun g h => ?_, fun g hg => ?_, fun v => ?_, fun v hv => ?_, fun v g => ?_⟩
  · show El.map Λ' (Q.x 1) = 1
    rw [hQ.rep.one, El.map_one]
  · simp only [Sol.map_x, hQ.rep.mul g h, map_groupMul]; rfl
  · show El.map Λ' (Q.x g) = 1
    rw [hQ.unr g hg, El.map_one]
  · show Matrix.map (Q.x (tau v.1)).y Λ' = 1 + orderPolyShift (Λ' ∘ Q.t) (Λ' ∘ Q.η v) (Matrix.map (Q.x (frob v.1)).y Λ')
    rw [hQ.chart v, Matrix.map_add Λ' (map_add Λ'), Matrix.map_one Λ' (map_zero Λ') (map_one Λ'), map_orderPolyShift]
  · show Λ' ∘ Q.η v = 0
    rw [hQ.η_zero v hv]; funext i; simp
  · have := congrArg (El.map Λ') (hQ.frame v g)
    simp only [map_groupMul] at this
    exact this

theorem toLoc_X {m : ℕ} (a : LCo D.K m) : toLoc O D.K m (Ser.X O a) = Ser.X O (SCo.loc a) := by
  unfold toLoc Loc.hom
  exact (Ser.ev_X (a := (uS O D.K m).toLoc.co) (fun b => Summands₂.universalSolution_coord_mem (O := O) (D := D) (SCo.loc b)) a).trans
    (Summands₂.universalSolution_coord_eq_X (O := O) (D := D) (SCo.loc a))

theorem cont_tan [𝔶.IsPrime] [IsCNL (𝒰 O D.K n ⧸ 𝔶)] {m : ℕ} (φ : 𝒰 O D.K m →ₐ[O] (𝒰 O D.K n ⧸ 𝔶)) [IsLocalHom φ]
    (S : D.K.Lev) (hφ : ∀ r ∈ sols O m S, φ r = 0) {d : 𝒰 O D.K m →ₗ[O] Kap 𝔶}
    (hd : d ∈ Tan ((IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)).comp φ) (sols O m S ∪ Set.range (toLoc O D.K m)))
    {N : Submodule (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)} (hN : N.FG) (hdN : ∀ r, d r ∈ N) (a : ElementCoordinate m) :
    IsCont (𝒰 O D.K n ⧸ 𝔶) fun g : D.K.G => ElementCoordinate.val (((uS O D.K m).map d).x g) a := by
  classical
  have hLR : IsLocalRing (𝒰 O D.K n ⧸ 𝔶) := IsCNL.isLocalRing
  have hJ : Ring.jacobson (𝒰 O D.K n ⧸ 𝔶) = maximalIdeal (𝒰 O D.K n ⧸ 𝔶) := IsLocalRing.ringJacobson_eq_maximalIdeal _
  have hφm : ∀ x ∈ maximalIdeal (𝒰 O D.K m), φ x ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) := fun x hx =>
    (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hx (isUnit_of_map_unit φ x hu)
  have hφp : ∀ j : ℕ, ∀ x ∈ maximalIdeal (𝒰 O D.K m) ^ j, φ x ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) ^ j := fun j x hx => by
    have h1 : (maximalIdeal (𝒰 O D.K m) ^ j).map φ ≤ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) ^ j := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun y hy => Ideal.mem_comap.2 (hφm y hy)) j
    exact h1 (Ideal.mem_map_of_mem φ hx)
  have hsm : ∀ (r : 𝒰 O D.K n ⧸ 𝔶) (x : Kap 𝔶),
      (IsScalarTower.toAlgHom O (𝒰 O D.K n ⧸ 𝔶) (Kap 𝔶)) r * x = r • x := fun r x => by
    rw [IsScalarTower.toAlgHom_apply, Algebra.smul_def]
  have hpow : ∀ j : ℕ, ∀ r ∈ maximalIdeal (𝒰 O D.K m) ^ (j + 1), d r ∈ Ring.jacobson (𝒰 O D.K n ⧸ 𝔶) ^ j • N := by
    intro j
    induction j with
    | zero => intro r _; simpa using hdN r
    | succ j ih =>
      intro r hr
      rw [pow_succ'] at hr
      refine Submodule.mul_induction_on hr (fun x hx y hy => ?_) (fun x y hx hy => ?_)
      · rw [hd.1 x y, AlgHom.comp_apply, AlgHom.comp_apply, hsm, hsm]
        refine add_mem ?_ ?_
        · rw [pow_succ', Submodule.mul_smul]
          exact Submodule.smul_mem_smul (hJ ▸ hφm x hx) (ih y hy)
        · exact Submodule.smul_mem_smul (hJ ▸ hφp _ y hy) (hdN x)
      · rw [map_add]; exact add_mem hx hy
  have d1 : d 1 = 0 := by have := SerAux.tan_const hd 1; rwa [map_one] at this
  obtain ⟨c, hc1, hc⟩ : ∃ c ∈ Submodule.span (𝒰 O D.K n ⧸ 𝔶) {(1 : Kap 𝔶)},
      ∀ g : D.K.G, ElementCoordinate.val (((uS O D.K m).map d).x g) a = d (Ser.X O (SCo.x g a)) - c := by
    rcases a with ⟨i, k⟩ | j
    · refine ⟨if i = k then 1 else 0, by split_ifs; exacts [Submodule.mem_span_singleton_self 1, zero_mem _], fun g => ?_⟩
      simp only [ElementCoordinate.val, Sol.map_x, El.map_y, Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]
      simp only [uS, Sol.of, ElementCoordinate.of, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, map_add]
      split_ifs <;> simp [d1]
    · exact ⟨0, zero_mem _, fun g => by simp [ElementCoordinate.val, uS, Sol.of, ElementCoordinate.of]⟩
  have hne : sols O m S ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  have := Summands₂.mk_local (O := O) (D := D) hne
  have hQ : IsSol S ((uS O D.K m).map (Ideal.Quotient.mkₐ O (sols O m S))) :=
    (sols_le_ker _).1 fun r hr => by
      rw [RingHom.mem_ker, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hr
  obtain ⟨N₀, -, -, c₀⟩ := hQ.rep.cont a
  refine ⟨N ⊔ Submodule.span _ {1}, hN.sup (Submodule.fg_span_singleton 1), fun g => ?_, fun j t => ?_⟩
  · show ElementCoordinate.val (((uS O D.K m).map d).x g) a ∈ _
    rw [hc g]
    exact sub_mem (Submodule.mem_sup_left (hdN _)) (Submodule.mem_sup_right hc1)
  · have hJ₀ : Ring.jacobson (𝒰 O D.K m ⧸ sols O m S) = maximalIdeal _ := IsLocalRing.ringJacobson_eq_maximalIdeal _
    have hmax : maximalIdeal (𝒰 O D.K m ⧸ sols O m S) ≤ (maximalIdeal (𝒰 O D.K m)).map (Ideal.Quotient.mk (sols O m S)) :=
      fun y hy => by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact Ideal.mem_map_of_mem _ ((mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 hy (hu.map _))
    filter_upwards [c₀ (j + 1) t] with t' ht'
    have hv : ∀ g : D.K.G, ElementCoordinate.val (((uS O D.K m).map (Ideal.Quotient.mkₐ O (sols O m S))).x g) a =
        Ideal.Quotient.mk (sols O m S) (Ser.X O (SCo.x g a)) := fun g => by
      rw [show ((uS O D.K m).map (Ideal.Quotient.mkₐ O (sols O m S))).x g =
        ((uS O D.K m).x g).map (Ideal.Quotient.mk (sols O m S)) from rfl, Summands₂.val_map]
      exact congrArg _ (Summands₂.universalSolution_coord_eq_X (O := O) (D := D) (SCo.x g a))
    simp only [hv, ← map_sub] at ht'
    have h1 : Ideal.Quotient.mk (sols O m S) (Ser.X O (SCo.x t' a) - Ser.X O (SCo.x t a)) ∈
        ((maximalIdeal (𝒰 O D.K m)) ^ (j + 1)).map (Ideal.Quotient.mk (sols O m S)) := by
      rw [Ideal.map_pow]
      refine Ideal.pow_right_mono hmax _ ?_
      rw [← hJ₀]
      exact Submodule.smul_le.2 (fun r hr x _ => Ideal.mul_mem_right x _ hr) ht'
    obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 h1
    have hs : Ser.X O (SCo.x t' a) - Ser.X O (SCo.x t a) - x ∈ sols O m S := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hxe, sub_self]
    show ElementCoordinate.val (((uS O D.K m).map d).x t') a - ElementCoordinate.val (((uS O D.K m).map d).x t) a ∈ _
    rw [hc t', hc t, sub_sub_sub_cancel_right, ← map_sub]
    have e : Ser.X O (SCo.x t' a) - Ser.X O (SCo.x t a) = x + (Ser.X O (SCo.x t' a) - Ser.X O (SCo.x t a) - x) := by ring
    rw [e, map_add, hd.2 _ (Or.inl hs), add_zero]
    exact Submodule.smul_mono le_rfl le_sup_left (hpow j x hx)

end ArtinAllFieldsProofs.TwoBlockLinking
