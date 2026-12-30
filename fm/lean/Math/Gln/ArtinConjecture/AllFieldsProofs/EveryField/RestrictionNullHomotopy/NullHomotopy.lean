import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ConeNullhomotopicModP
open CategoryTheory CochainComplex

variable {R : Type} [CommRing R]

def Kills (q s : R) (C : ArtinAllFields.OperatorCalculus.Cx R) : Prop :=
  ∀ i j k, i + 1 = j → j + 1 = k → ∀ z : C.X j, (∃ y, (C.d j k).hom z = q • y) → ∃ w y, s • z = (C.d i j).hom w + q • y

theorem ghost {q s : R} {C : ArtinAllFields.OperatorCalculus.Cx R} (fr : ∀ i, Module.Free R (C.X i)) (top : ∀ i > 0, Subsingleton (C.X i)) (kl : Kills q s C) :
    ∀ n : ℕ, ∀ i j k, i + 1 = j → j + 1 = k → 1 - (n : ℤ) ≤ j →
      ∃ (a : C.X j →ₗ[R] C.X i) (c : C.X k →ₗ[R] C.X j) (g : C.X j →ₗ[R] C.X j),
        ∀ z, s ^ n • z = (C.d i j).hom (a z) + c ((C.d j k).hom z) + q • g z := by
  intro n
  induction n with
  | zero =>
    intro i j k _ _ h
    have := top j (by omega)
    exact ⟨0, 0, 0, fun z => Subsingleton.elim _ _⟩
  | succ n ih =>
    intro i j k hij hjk h
    obtain ⟨a₁, c₁, g₁, e₁⟩ := ih j k (k + 1) hjk rfl (by push_cast at h; omega)
    let φ : C.X j →ₗ[R] C.X j := s ^ n • LinearMap.id - a₁ ∘ₗ (C.d j k).hom
    have closed (z) : (C.d j k).hom (φ z) = q • g₁ ((C.d j k).hom z) := by
      have e := e₁ ((C.d j k).hom z)
      have dd : (C.d k (k + 1)).hom ((C.d j k).hom z) = 0 := congr($(C.d_comp_d j k (k + 1)).hom z)
      rw [dd, map_zero, add_zero] at e
      simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, map_smul]
      rw [e, add_sub_cancel_left]
    have := fr j
    let b := Module.Free.chooseBasis R (C.X j)
    choose w y hw using fun l => kl i j k hij hjk (φ (b l)) ⟨_, closed (b l)⟩
    let a := b.constr ℕ w
    let g := b.constr ℕ y
    have e : s • φ = (C.d i j).hom ∘ₗ a + q • g := b.ext fun l => by simp [a, g, hw]
    refine ⟨a, s • a₁, g, fun z => ?_⟩
    have := congr($e z)
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.add_apply, smul_sub,
      sub_eq_iff_eq_add] at this
    rw [pow_succ', mul_smul, this, LinearMap.smul_apply]
    abel

theorem rankAt_of_kills {q s : R} {C : ArtinAllFields.OperatorCalculus.Cx R} (fr : ∀ i, Module.Free R (C.X i)) (top : ∀ i > 0, Subsingleton (C.X i)) (kl : Kills q s C)
    {n : ℕ} {j : ℤ} (h : 1 - (n : ℤ) ≤ j) : ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (Ideal.span {q})) (s ^ n • 𝟙 C) j 0 := by
  obtain ⟨a, c, g, e⟩ := ghost fr top kl n (j - 1) j (j + 1) (by omega) rfl h
  refine ⟨1, by simp, ModuleCat.ofHom a, ModuleCat.ofHom c, 0, 0, ?_⟩
  convert Submodule.smul_mem_smul (I := RingHom.ker (Ideal.Quotient.mk (Ideal.span {q})))
    (N := (⊤ : Submodule R (C.X j ⟶ C.X j))) (r := q) (n := ModuleCat.ofHom g)
    (by simp [Ideal.mk_ker, Ideal.mem_span_singleton_self]) trivial using 1
  ext z
  simp [e z]
  abel

theorem exists_of_rankAt {q t : R} (nil : IsNilpotent q) {C : ArtinAllFields.OperatorCalculus.Cx R} {j : ℤ}
    (h : ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (Ideal.span {q})) (t • 𝟙 C) j 0) :
    ∃ a b g, t • 𝟙 (C.X j) = a ≫ C.d (j - 1) j + C.d j (j + 1) ≫ b + q • g := by
  obtain ⟨u, hu, a, b, s, t', m⟩ := h
  rw [Ideal.mk_ker, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
  obtain ⟨g, -, eg⟩ := m
  obtain ⟨c, hc⟩ := hu.exists_right_inv
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {q})), Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hc
  obtain ⟨d, hd⟩ := hc
  have w : IsUnit (u * c) := by
    rw [show u * c = 1 + d * q by linear_combination -hd]
    exact ((Commute.all d q).isNilpotent_mul_left nil).isUnit_add_left_of_commute isUnit_one (Commute.all _ _)
  obtain ⟨v, hv⟩ := (isUnit_of_mul_isUnit_left w).exists_left_inv
  have st : s ≫ t' = 0 := by
    rw [show s = 0 from ModuleCat.hom_ext (LinearMap.ext fun z => Subsingleton.elim (α := Fin 0 → R) _ _), Limits.zero_comp]
  refine ⟨v • a, v • b, v • g, ?_⟩
  rw [st, sub_zero] at eg
  have := congrArg (v • ·) eg
  simp only [smul_sub, HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, smul_smul, ← mul_assoc, hv, one_mul] at this
  rw [Linear.smul_comp, Linear.comp_smul, smul_comm q v, smul_smul, this]
  abel

section Cone
variable {C C' : ArtinAllFields.OperatorCalculus.Cx R} (φ : C ⟶ C')

abbrev fstAt (j k : ℤ) (h : j + 1 = k) : (mappingCone φ).X j →ₗ[R] C.X k := ((mappingCone.fst φ).1.v j k h).hom
abbrev sndAt (j : ℤ) : (mappingCone φ).X j →ₗ[R] C'.X j := ((mappingCone.snd φ).v j j (add_zero j)).hom
abbrev mkAt (j k : ℤ) (h : j + 1 = k) (a : C.X k) (b : C'.X j) : (mappingCone φ).X j :=
  ((mappingCone.inl φ).v k j (by omega)).hom a + ((mappingCone.inr φ).f j).hom b

variable {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k)

theorem fst_mk (a b) : fstAt φ j k hjk (mkAt φ j k hjk a b) = a := by
  simp [fstAt, mkAt, ← CategoryTheory.comp_apply, ← ModuleCat.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]

theorem snd_mk (a b) : sndAt φ j (mkAt φ j k hjk a b) = b := by
  simp [sndAt, mkAt, ← CategoryTheory.comp_apply, ← ModuleCat.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]

theorem cone_ext {z z' : (mappingCone φ).X j} (h₁ : fstAt φ j k hjk z = fstAt φ j k hjk z') (h₂ : sndAt φ j z = sndAt φ j z') : z = z' := by
  have e (w) : mkAt φ j k hjk (fstAt φ j k hjk w) (sndAt φ j w) = w := congr($(mappingCone.id_X φ j k hjk).hom w)
  rw [← e z, ← e z', h₁, h₂]

theorem fst_d (z) : fstAt φ j k hjk (((mappingCone φ).d i j).hom z) = -(C.d j k).hom (fstAt φ i j hij z) :=
  congr($(mappingCone.d_fst_v φ i j k hij hjk).hom z)

theorem snd_d (z) : sndAt φ j (((mappingCone φ).d i j).hom z) = (φ.f j).hom (fstAt φ i j hij z) + (C'.d i j).hom (sndAt φ i z) :=
  congr($(mappingCone.d_snd_v φ i j hij).hom z)

theorem subsingleton_cone (h₁ : Subsingleton (C.X k)) (h₂ : Subsingleton (C'.X j)) (e : j + 1 = k) : Subsingleton ((mappingCone φ).X j) :=
  ⟨fun _ _ => cone_ext φ e (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

theorem free_cone (h₁ : Module.Free R (C.X k)) (h₂ : Module.Free R (C'.X j)) (e : j + 1 = k) : Module.Free R ((mappingCone φ).X j) :=
  .of_equiv (LinearEquiv.ofBijective ((fstAt φ j k e).prod (sndAt φ j))
    ⟨fun _ _ h => cone_ext φ e congr($h.1) congr($h.2), fun x => ⟨mkAt φ j k e x.1 x.2, Prod.ext (fst_mk φ e _ _) (snd_mk φ e _ _)⟩⟩).symm

end Cone

theorem cone_closed {s : R} {C C' : ArtinAllFields.OperatorCalculus.Cx R} (φ : C ⟶ C') (su : ∀ j, Function.Surjective (φ.f j).hom)
    (kl : ∀ j k l, j + 1 = k → k + 1 = l → ∀ z : C.X k, (C.d k l).hom z = 0 → (φ.f k).hom z = 0 →
      ∃ c : C.X j, (φ.f j).hom c = 0 ∧ (C.d j k).hom c = s • z)
    {i j k : ℤ} (hij : i + 1 = j) (hjk : j + 1 = k) (z : (mappingCone φ).X j) (hz : ((mappingCone φ).d j k).hom z = 0) :
    ∃ w, s • z = ((mappingCone φ).d i j).hom w := by
  have e₁ := fst_d φ hjk (rfl : k + 1 = k + 1) z
  have e₂ := snd_d φ hjk z
  rw [hz, map_zero] at e₁ e₂
  obtain ⟨b, hb⟩ := su j (sndAt φ j z)
  set a := fstAt φ j k hjk z
  have nat (x) : (φ.f k).hom ((C.d j k).hom x) = (C'.d j k).hom ((φ.f j).hom x) := congr($((φ.comm j k).symm).hom x)
  obtain ⟨c, rc, dc⟩ := kl j k (k + 1) hjk rfl (a + (C.d j k).hom b)
    (by rw [map_add, neg_eq_zero.1 e₁.symm, zero_add]; exact congr($(C.d_comp_d j k (k + 1)).hom b)) (by rw [map_add, nat, hb, ← e₂])
  refine ⟨mkAt φ i j hij (s • b - c) 0, cone_ext φ hjk ?_ ?_⟩
  · rw [fst_d φ hij hjk, fst_mk, map_smul, map_sub, map_smul, dc, smul_add]; abel
  · rw [snd_d φ hij, fst_mk, snd_mk, map_smul, map_sub, map_smul, rc, hb]; simp

theorem kills_cone {q s : R} {C C' D D' : ArtinAllFields.OperatorCalculus.Cx R} (φ : C ⟶ C') (ψ : D ⟶ D') (u : C ⟶ D) (v : C' ⟶ D') (sq : φ ≫ v = u ≫ ψ)
    (su : ∀ j, Function.Surjective (u.f j).hom) (sv : ∀ j, Function.Surjective (v.f j).hom)
    (ku : ∀ j x, (u.f j).hom x = 0 → ∃ y, x = q • y) (kv : ∀ j x, (v.f j).hom x = 0 → ∃ y, x = q • y)
    (qu : ∀ j x, (u.f j).hom (q • x) = 0) (qv : ∀ j x, (v.f j).hom (q • x) = 0)
    (cl : ∀ i j k, i + 1 = j → j + 1 = k → ∀ z, ((mappingCone ψ).d j k).hom z = 0 → ∃ w, s • z = ((mappingCone ψ).d i j).hom w) :
    Kills q s (mappingCone φ) := by
  intro i j k hij hjk z ⟨y, hy⟩
  have nu (i j) (x) : (u.f j).hom ((C.d i j).hom x) = (D.d i j).hom ((u.f i).hom x) := congr($((u.comm i j).symm).hom x)
  have nv (i j) (x) : (v.f j).hom ((C'.d i j).hom x) = (D'.d i j).hom ((v.f i).hom x) := congr($((v.comm i j).symm).hom x)
  have nsq (j) (x) : (v.f j).hom ((φ.f j).hom x) = (ψ.f j).hom ((u.f j).hom x) := congr(($(sq).f j).hom x)
  have e₁ := fst_d φ hjk (rfl : k + 1 = k + 1) z
  have e₂ := snd_d φ hjk z
  rw [hy, map_smul] at e₁ e₂
  obtain ⟨w', hw⟩ := cl i j k hij hjk (mkAt ψ j k hjk ((u.f k).hom (fstAt φ j k hjk z)) ((v.f j).hom (sndAt φ j z))) (by
    refine cone_ext ψ (rfl : k + 1 = k + 1) ?_ ?_
    · rw [fst_d ψ hjk rfl, fst_mk, map_zero, neg_eq_zero, ← nu, ← qu (k + 1) (-fstAt φ k (k + 1) rfl y), smul_neg, e₁, neg_neg]
    · rw [snd_d ψ hjk, fst_mk, snd_mk, map_zero, ← nsq, ← nv, ← map_add, ← e₂, qv])
  obtain ⟨a₀, ha⟩ := su j (fstAt ψ i j hij w')
  obtain ⟨b₀, hb⟩ := sv i (sndAt ψ i w')
  let w := mkAt φ i j hij a₀ b₀
  obtain ⟨y₁, h₁⟩ := ku k (fstAt φ j k hjk (s • z - ((mappingCone φ).d i j).hom w)) (by
    have := congrArg (fstAt ψ j k hjk) hw
    rw [map_smul, fst_mk, fst_d ψ hij hjk, ← ha, ← nu] at this
    rw [map_sub, map_smul, fst_d φ hij hjk, fst_mk, map_sub, map_smul, map_neg, this, sub_self])
  obtain ⟨y₂, h₂⟩ := kv j (sndAt φ j (s • z - ((mappingCone φ).d i j).hom w)) (by
    have := congrArg (sndAt ψ j) hw
    rw [map_smul, snd_mk, snd_d ψ hij, ← ha, ← hb, ← nsq, ← nv, ← map_add] at this
    rw [map_sub, map_smul, snd_d φ hij, fst_mk, snd_mk, map_sub, map_smul, this, sub_self])
  refine ⟨w, mkAt φ j k hjk y₁ y₂, ?_⟩
  rw [← sub_eq_iff_eq_add']
  refine cone_ext φ hjk ?_ ?_
  · rw [h₁, map_smul, fst_mk]
  · rw [h₂, map_smul, snd_mk]

end ArtinAllFieldsProofs.ConeNullhomotopicModP
