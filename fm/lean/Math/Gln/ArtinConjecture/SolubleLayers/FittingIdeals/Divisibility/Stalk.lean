import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.StalkQuasiIsomorphism
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.StalkSheaf
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems
namespace ArtinSoluble.R.Divides.Stalk
open Bundle Glue ArtinSoluble.Cech Cx
open scoped Classical
variable {R S P G : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R}

theorem exists_ring (v : S) (T : Submonoid S) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra S B)
    (ε : LocalizedModule T (S ⧸ Ideal.span {v}) ≃ₗ[S] B), ε (.mk 1 1) = 1 ∧ algebraMap S B v = 0 ∧
    (∀ s ∈ T, IsUnit (algebraMap S B s)) ∧ (∀ a : B, ∃ s ∈ T, ∃ x, algebraMap S B x = s • a) ∧
    ∀ (A : Type) [CommRing A] [Algebra S A], algebraMap S A v = 0 → (∀ s ∈ T, IsUnit (algebraMap S A s)) →
      Nonempty (B →ₐ[S] A) := by
  obtain ⟨B, _, _, _, _, _⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra S B) (_ : Algebra (S ⧸ Ideal.span {v}) B),
      IsScalarTower S (S ⧸ Ideal.span {v}) B ∧ IsLocalization (Algebra.algebraMapSubmonoid (S ⧸ Ideal.span {v}) T) B :=
    ⟨Localization (Algebra.algebraMapSubmonoid (S ⧸ Ideal.span {v}) T), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  have e := IsScalarTower.algebraMap_apply S (S ⧸ Ideal.span {v}) B
  refine ⟨B, _, _, IsLocalizedModule.iso T (IsScalarTower.toAlgHom S (S ⧸ Ideal.span {v}) B).toLinearMap,
    by simp, by simp [e], fun s hs => ?_, fun a => ?_, fun A _ _ hv hT => ⟨IsLocalization.liftAlgHom
      (M := Algebra.algebraMapSubmonoid (S ⧸ Ideal.span {v}) T) (f := Ideal.Quotient.liftₐ _ (Algebra.ofId S A) ?_) ?_⟩⟩
  · rw [e]
    exact IsLocalization.map_units (M := Algebra.algebraMapSubmonoid (S ⧸ Ideal.span {v}) T) B ⟨_, s, hs, rfl⟩
  · obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj T (IsScalarTower.toAlgHom S (S ⧸ Ideal.span {v}) B).toLinearMap a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨s, s.2, x, (e x).trans h.symm⟩
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [hv]
  · rintro ⟨_, s, hs, rfl⟩
    exact hT s hs

theorem exists_hat {v : S} {T : Submonoid S} {A A' : Type} [CommRing A] [Algebra S A] [CommRing A'] [Algebra S A']
    (π : A →ₐ[S] A') {m : ℕ} (hv : algebraMap S A v ^ m = 0) (hv' : algebraMap S A' v = 0)
    (hT : ∀ s ∈ T, IsUnit (algebraMap S A s)) (j : LocalizedModule T (S ⧸ Ideal.span {v}) →ₗ[S] A')
    (hj : j (.mk 1 1) = 1) : ∃ κ : AdicCompletion (.span {v}) (LocalizedModule T S) →ₗ[S] A,
      ∀ h z, π (κ z) = j (hatLift (v := v) (m := 1) (locMap T (Submodule.mkQ _)) h z) := by
  have un : ∀ {A : Type} [CommRing A] [Algebra S A] {s}, IsUnit (algebraMap S A s) →
      IsUnit (algebraMap S (Module.End S A) s) := fun {A} _ _ s h =>
    (Algebra.lmul S A).commutes s ▸ h.map (Algebra.lmul S A)
  let κ := LocalizedModule.lift T (Algebra.linearMap S A) fun s => un (hT s s.2)
  have e : π.toLinearMap ∘ₗ κ = j ∘ₗ locMap T (Submodule.mkQ _) :=
    IsLocalizedModule.ext T (LocalizedModule.mkLinearMap T S) (fun s => un (π.commutes s.1 ▸ (hT s s.2).map π))
      (LinearMap.ext_ring (by
        change π (κ (.mk 1 1)) = j (locMap T _ (.mk 1 1))
        rw [locMap_mk, LocalizedModule.lift_mk_one]
        simpa using hj.symm))
  refine ⟨hatLift (m := m + 1) κ fun x => by simp [Algebra.smul_def, pow_succ, hv], fun h z => ?_⟩
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective _ _ z
  refine Eq.trans (?_ : π (κ (x.1 (m + 1))) = π (κ (x.1 1))) congr($e (x.1 1))
  obtain ⟨y, hy⟩ := mem_pow_smul.1 (SModEq.sub_mem.1 (x.2 (Nat.le_add_left 1 m)).symm)
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hy, map_smul, map_smul, pow_one, Algebra.smul_def, hv', zero_mul]

theorem splitKer_of_isQuasiIsoMod (a : Datum P G u f) (I : Face) [Fintype (G ⧸ a.N)] {H B : Type} [AddCommGroup H]
    [Module R H] [Module S H] [IsScalarTower R S H] [CommRing B] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
    (ε : H ≃ₗ[S] B) {T : Submonoid S} {v : S} (hv : algebraMap S B v = 0) (hT : ∀ s ∈ T, IsUnit (algebraMap S B s))
    (frac : ∀ a : B, ∃ s ∈ T, ∃ x, algebraMap S B x = s • a)
    (ker : ∀ x, algebraMap S B x = 0 → ∃ s ∈ T, v ∣ s * x) {m n n' : ℕ} {t : R}
    {c : Matrix (K2 a.N (a.faceIndexUnion I)) (K2 a.N (a.faceIndexUnion I)) R} (hc : IsEqn a.W m t c)
    (hu : algebraMap R B (u ^ m) = 0) (ht : IsUnit (algebraMap R B t)) {d : (Fin n → S) →ₗ[S] Fin n' → S} {α' β'}
    (q : IsQuasiIsoMod T v { C := Fin n → S, Z := Fin n' → S, d := d } (a.s I S H) α' β')
    (α : (Fin n → S) →ₗ[S] P ⊕ P → G → H) (β : (Fin n' → S) →ₗ[S] P → G → H) (hα : ∀ x, (α' x).1 = α x)
    (hβ : ∀ y, (β' y).1 = β y) (comm : ∀ x, β (d x) = α x ∘ .inl) :
    SplitKer (coneFirstMatrix a.N (a.faceIndexUnion I) d (changeCoefficients₂ ε.toLinearMap α)) (coneSecondMatrix a.N (a.faceIndexUnion I) (changeCoefficients₂ ε.toLinearMap β))
      (coneEquationMatrix B n' c) := by
  have eα : ∀ x, changeCoefficients₂ ε.toLinearMap α x = push ε (α' x).1 := fun x => hα x ▸ rfl
  have eβ : ∀ y, changeCoefficients₂ ε.toLinearMap β y = push ε (β' y).1 := fun y => hβ y ▸ rfl
  have mem : ∀ w : a.W.completeSections S a.N (a.faceIndexUnion I) H, a.W.Mem a.N (a.faceIndexUnion I) (push ε w.1) := fun w =>
    IsAdicSection.mem_push (m := m) w.2 (ε.toLinearMap.restrictScalars R) fun x => by rw [Algebra.smul_def, hu, zero_mul]
  refine splitKer_of_exact hc hu (fun x => eα x ▸ mem _) (fun x => congrArg (push ε) (comm x))
    (fun y => eβ y ▸ IsFn.push (β' y).2 (map_zero ε)) ht hT frac (fun x h1 h2 => ?_) (fun y w hw h => ?_) fun z hz => ?_
  · obtain ⟨s, hs, h⟩ := common_denom (fun i => ker _ (congrFun h1 i)) fun i s r h => mul_assoc r s _ ▸ h.mul_left r
    choose y hy using h
    have h3 : α x = 0 := funext₂ fun i g => ε.map_eq_zero_iff.1 (congrFun₂ h2 i g)
    obtain ⟨r, hr, x', h⟩ := q.inj (s • x) y (funext fun i => by simp [hy]) (Subtype.ext (by simp [hα, h3]))
    funext i
    simpa [hv, (hT r hr).mul_right_eq_zero, (hT s hs).mul_right_eq_zero] using congrArg (algebraMap S B) (congrFun h i).symm
  · obtain ⟨s, hs, x, y', h1, h2⟩ := q.mid y ⟨_, (hw.push (ε.symm.toLinearMap.restrictScalars R)).cmem⟩
      (Subtype.ext (funext₂ fun q g => ε.eq_symm_apply.2 (congrFun₂ ((eβ y).symm.trans h) q g)))
    refine ⟨s, hs, x, funext fun i => ?_, funext₂ fun i g => ?_⟩
    · simp [show d x = _ from h1, hv]
    · simp [eα, h2]
  · obtain ⟨s, hs, y, w, h⟩ := q.surj ⟨_, hz.push (map_zero ε.symm)⟩
    exact ⟨s, hs, y, _, mem w, funext₂ fun q g => by simpa [eβ] using congr(ε ($h.1 q g))⟩

theorem act_one {I E : Type} (v : I → G → E) : Bundle.act 1 v = v := by funext i g; simp [Bundle.act]

theorem restricts_of_from {ι σ : Type} [Preorder ι] [Preorder σ] {Z : Cplx S G ι} {L : ι} {M : Z.Matrix L}
    (D : Glue.Family P G σ u f) (w) (a : σ) (hM : M.From (D.sys (.hat u f S) w).two a)
    (hr : ((D.change (Coeff.red u f S) w).two.app a).IsRed (algebraMap R S u)) (i : Fin 5) :
    Restricts M (D.W w) (D.N a) ((D.datum w a).faceIndexUnion (.of i)) (mon f (.of i)) := by
  intro m A _ _ _ _ η hu hT
  have sp := (Glue.enlargeOn (le_refl (D.datum w a)) le_rfl (le_refl (.of i))).split
  have : (D.N a).FiniteIndex := sp.finiteIndex
  let _ := Fintype.ofFinite (G ⧸ D.N a)
  obtain ⟨t, ht, c, hc⟩ := exists_isEqn sp (m + 1)
  obtain ⟨e, he, hom⟩ := hM
  have q := isQuasiIsoMod_of (C := (D.datum w a).cx (.bar u f S)) he hr (fun x => cech_ext fun k =>
    (show ∀ n, n ≤ 0 → ∀ x y : (((D.datum w a).cube (.bar u f S)).obj k.face).X n, x = y by
      rintro _ ⟨⟩ x y; rfl) _ k.deg_le _ _) (isQuasiIsoAfterInverting_bar (D.datum w a) i)
  obtain ⟨B, _, _, ε, ε1, hv, hTB, frac, univ⟩ := exists_ring (algebraMap R S u) (mon (algebraMap R S ∘ f) (.of i))
  algebraize [(algebraMap S B).comp (algebraMap R S)]
  let pr := cechProj ((D.datum w a).cube (.hat u f S)) i
  let p1 := ((D.W w).completeSections S (D.N a) ((D.datum w a).faceIndexUnion (.of i)) ((Coeff.hat u f S).M (.of i))).subtype ∘ₗ pr.f 1
  let α : (Fin M.n1 → S) →ₗ[S] P ⊕ P → G → (Coeff.hat u f S).M (.of i) := p1 ∘ₗ e.c
  let β : (Fin M.n2 → S) →ₗ[S] P → G → (Coeff.hat u f S).M (.of i) :=
    (fn S (D.N a) ((D.datum w a).faceIndexUnion (.of i)) ((Coeff.hat u f S).M (.of i))).subtype ∘ₗ pr.f 2 ∘ₗ
      Submodule.subtype _ ∘ₗ e.z
  have comm : ∀ x, β (M.d x) = α x ∘ .inl := fun x =>
    congrArg Subtype.val ((congrArg (fun z => pr.f 2 z.1) (e.comm x)).trans (pr.comm 1 (e.c x)).symm)
  have H := splitKer_of_isQuasiIsoMod (D.datum w a) (.of i) (H := (Coeff.bar u f S).M (.of i)) ε hv hTB frac
    (fun x hx => by
      have : ε (x • .mk 1 1) = 0 := by rw [map_smul, ε1, Algebra.smul_def, hx, zero_mul]
      rw [ε.map_eq_zero_iff, LocalizedModule.smul'_mk, Cech.mk_eq_zero] at this
      exact this.imp fun s h => ⟨h.1, (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (by simpa [Algebra.smul_def] using h.2)⟩) hc
    (by rw [map_pow, IsScalarTower.algebraMap_apply R S, hv, zero_pow m.succ_ne_zero])
    (hTB _ ((mon_map f _).ge ⟨t, ht, rfl⟩)) q (changeCoefficients₂ ((Coeff.red u f S).app _) α) (changeCoefficients₂ ((Coeff.red u f S).app _) β)
    (fun x => (congrArg Subtype.val (cechProj_cech (cubeMap (le_refl (D.datum w a)) 1 (Coeff.red u f S)) i (e.c x))).trans
      ((secMap_same (le_refl (D.datum w a)) le_rfl 1 _ ((Coeff.bar u f S).lives _) rfl _).trans (by rw [act_one]; rfl)))
    (fun y => (congrArg Subtype.val (cechProj_cech (cubeMap (le_refl (D.datum w a)) 1 (Coeff.red u f S)) i (e.z y).1)).trans
      (congrArg (push ((Coeff.red u f S).app _)) (act_one (β y))))
    fun x => congrArg (push ((Coeff.red u f S).app _)) (comm x)
  have hTA : ∀ s ∈ mon (algebraMap R S ∘ f) (.of i), IsUnit (algebraMap S A s) := by
    rw [mon_map]
    rintro _ ⟨s, hs, rfl⟩
    exact IsScalarTower.algebraMap_apply R S A s ▸ hT s hs
  obtain ⟨A', _, _, π, hπ, _, hv'⟩ : ∃ (A' : Type) (_ : CommRing A') (_ : Algebra S A') (π : A →ₐ[S] A'),
      Function.Surjective π ∧ IsLocalHom π.toRingHom ∧ π (algebraMap R A u) = 0 :=
    ⟨A ⧸ Ideal.span {algebraMap R A u}, _, _, Ideal.Quotient.mkₐ S _, Ideal.Quotient.mk_surjective,
      isLocalHom_of_le_jacobson_bot _ ((Ideal.span_singleton_le_iff_mem _).2
        (Ideal.radical_le_jacobson ⟨m, by rwa [← map_pow]⟩)), Ideal.Quotient.mk_singleton_self _⟩
  algebraize [(algebraMap S A').comp (algebraMap R S)]
  rw [IsScalarTower.algebraMap_apply R S, π.commutes] at hv'
  obtain ⟨j⟩ := univ A' hv' fun s hs => π.commutes s ▸ (hTA s hs).map π
  obtain ⟨κ, hκ⟩ : ∃ κ : (Coeff.hat u f S).M (.of i) →ₗ[S] A, ∀ z, π (κ z) = j (ε ((Coeff.red u f S).app _ z)) :=
    (exists_hat π (m := m) (by rwa [← IsScalarTower.algebraMap_apply, ← map_pow]) hv' hTA
      (j.toLinearMap ∘ₗ ε.toLinearMap) ((congrArg j ε1).trans (map_one j))).imp fun _ h => h fun x => by
        rw [← map_pow, algebraMap_smul]; exact (Loc.lives kill_bar).kill x
  replace hu : algebraMap R A (u ^ (m + 1)) = 0 := by rw [pow_succ, map_mul, hu, zero_mul]
  have mem : ∀ x, (D.W w).Mem (D.N a) ((D.datum w a).faceIndexUnion (.of i)) (changeCoefficients₂ κ α x) := fun x =>
    IsAdicSection.mem_push (m := m + 1) (pr.f 1 (e.c x)).2 (κ.restrictScalars R) fun x => by rw [Algebra.smul_def, hu, zero_mul]
  refine inFitt_of_splitKer (β := changeCoefficients₂ κ β) hc hu mem (.of_map π.toRingHom hπ
    (coneSecondMatrix_mul_coneFirstMatrix fun x => congrArg (push κ) (comm x)) (coneEquationMatrix_mul_coneFirstMatrix hc hu mem) ?_) M.g1 M.g2 M.g_comm (fun g => ?_) η
  · replace H := H.map j.toRingHom
    rw [map_mat] at H ⊢
    convert H using 2 <;> exact LinearMap.ext fun x => funext₂ fun _ _ => hκ _
  · obtain ⟨h, hh, -⟩ := hom g
    refine ⟨changeCoefficients₂ κ (p1 ∘ₗ h), fun x => ?_⟩
    have h1 : α (M.g1 g x) = Bundle.act g (α x) + p1 (h (M.d x)) :=
      (congrArg p1 (hh x)).trans ((map_add p1 _ _).trans (congrArg (· + _)
        ((congrArg Subtype.val (cechProj_cech (cubeMap (le_refl (D.datum w a)) g (Coeff.hat u f S).id) i (e.c x))).trans
          (secMap_same (le_refl (D.datum w a)) le_rfl g _ ((Coeff.hat u f S).lives _) rfl _))))
    exact funext₂ fun k y => (congrArg κ (congrFun₂ h1 k y)).trans (map_add κ _ _)

end ArtinSoluble.R.Divides.Stalk
