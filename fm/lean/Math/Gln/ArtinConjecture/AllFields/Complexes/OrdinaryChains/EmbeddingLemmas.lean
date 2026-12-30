import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.FieldEmbedding
noncomputable section
open Matrix NumberField Topology Function IsDedekindDomain
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
namespace ArtinAllFields.Cx.FieldEmbedding
open Ch
local notation "𝐯" => ArtinSoluble.Z.K.Ad.val
variable {p N : ℕ} {K L M : Type} [Field K] [Field L] [Field M] (i : K →+* L) (j : L →+* M)

theorem comp_mem_subspaceBaseChange {F : CoordSubspace K N} {x : Fin N → K} : i ∘ x ∈ subspaceBaseChange i F ↔ x ∈ F := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨x, h, rfl⟩⟩
  let := i.toAlgebra
  have H : ∀ v ∈ Submodule.span L ((i ∘ ·) '' F), ∀ φ : L →ₗ[K] K, φ ∘ v ∈ F := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      intro φ
      convert F.smul_mem (φ 1) hx using 1
      ext k
      simpa [Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra] using φ.map_smul (x k) 1
    | zero => simp
    | add v w _ _ hv hw => intro φ; convert add_mem (hv φ) (hw φ) using 1; ext; simp
    | smul a v _ hv => exact fun φ => hv (φ ∘ₗ LinearMap.mulLeft K a)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i.injective)
  convert H _ h φ using 1
  exact funext fun k => (LinearMap.congr_fun hφ (x k)).symm

theorem subspaceBaseChange_injective : Injective (subspaceBaseChange (N := N) i) := fun F F' e =>
  Submodule.ext fun x => by rw [← comp_mem_subspaceBaseChange i, e, comp_mem_subspaceBaseChange]

def subspaceComap (F : CoordSubspace L N) : CoordSubspace K N :=
  F.comap (⟨⟨(i ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩ : (Fin N → K) →ₛₗ[i] Fin N → L)

theorem subspaceBaseChange_le {F : CoordSubspace K N} {F' : CoordSubspace L N} : subspaceBaseChange i F ≤ F' ↔ F ≤ subspaceComap i F' :=
  Submodule.span_le.trans Set.image_subset_iff

@[simp] theorem subspaceBaseChange_id (F : CoordSubspace K N) : subspaceBaseChange (.id K) F = F := eq_of_forall_ge_iff fun _ => subspaceBaseChange_le _

theorem subspaceBaseChange_comp (F : CoordSubspace K N) : subspaceBaseChange (j.comp i) F = subspaceBaseChange j (subspaceBaseChange i F) :=
  eq_of_forall_ge_iff fun _ => by simp only [subspaceBaseChange_le]; rfl

@[simp] theorem subspaceBaseChange_bot : subspaceBaseChange (N := N) i ⊥ = ⊥ := le_bot_iff.1 ((subspaceBaseChange_le i).2 bot_le)

@[simp] theorem subspaceBaseChange_top : subspaceBaseChange (N := N) i ⊤ = ⊤ :=
  (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun L _)).2 fun k =>
    Submodule.subset_span ⟨Pi.single k 1, trivial, by ext; simp [Pi.single_apply]⟩

theorem subspaceBaseChange_move (γ : GeneralLinearOver K N) (F : CoordSubspace K N) : subspaceBaseChange i (CoordSubspace.move γ F) = CoordSubspace.move (generalLinearEmbeddingMap i γ) (subspaceBaseChange i F) := by
  change Submodule.span L (_ '' (_ '' _)) = Submodule.map _ (Submodule.span L _)
  rw [Submodule.map_span, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun x _ => funext (i.map_mulVec γ.val x))

theorem exists_proper_iff : (∃ F : CoordSubspace K N, F ≠ ⊥ ∧ F ≠ ⊤) ↔ 1 < N := by
  constructor
  · rintro ⟨F, a, b⟩
    simpa using (Submodule.one_le_finrank_iff.2 a).trans_lt (Submodule.finrank_lt b)
  · refine fun h => ⟨K ∙ Pi.single ⟨1, h⟩ 1, by simp, fun e => ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (e.ge (Submodule.mem_top (x := 1)))
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by simpa) (⟨1, h⟩ : Fin N)
    simpa [hk] using congrFun hc k

variable [NumberField K] [NumberField L] (T : Set (Pl K))

theorem exists_above (v : Pl K) : ∃ w, below i w = v := by
  let := i.toAlgebra
  obtain ⟨Q, hQ, e⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  exact ⟨⟨Q, hQ.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, HeightOneSpectrum.ext e.over.symm⟩

theorem val_finiteAdeleEmbeddingMap (w : Pl L) : ∃ e : ℕ, e ≠ 0 ∧ ∀ x, 𝐯 w (finiteAdeleEmbeddingMap i x) = 𝐯 (below i w) x ^ e :=
  letI := i.toAlgebra
  ⟨_, HeightOneSpectrum.ramificationIdx_ne_zero (𝓞 K) (𝓞 L) (FaithfulSMul.algebraMap_injective _ _) w, fun _ =>
    HeightOneSpectrum.Extension.valued_adicCompletionSemialgHom K L (⟨w, rfl⟩ : (below i w).Extension (𝓞 L)) _⟩

theorem val_le_iff (w : Pl L) (x y : Af K) : 𝐯 w (finiteAdeleEmbeddingMap i x) ≤ 𝐯 w (finiteAdeleEmbeddingMap i y) ↔ 𝐯 (below i w) x ≤ 𝐯 (below i w) y := by
  obtain ⟨e, he, h⟩ := val_finiteAdeleEmbeddingMap i w
  rw [h, h, pow_le_pow_iff_left₀ zero_le zero_le he]

theorem val_eq_one_iff (w : Pl L) (x : Af K) : 𝐯 w (finiteAdeleEmbeddingMap i x) = 1 ↔ 𝐯 (below i w) x = 1 := by
  simpa only [map_one, le_antisymm_iff] using (val_le_iff i w x 1).and (val_le_iff i w 1 x)

theorem finiteAdeleEmbeddingMap_mem_integers_iff {x : Af K} : finiteAdeleEmbeddingMap i x ∈ integralFiniteAdeles₈ L ↔ x ∈ integralFiniteAdeles₈ K :=
  (forall_congr' fun w => by simpa only [map_one] using val_le_iff i w x 1).trans
    (Surjective.forall (exists_above i) (p := fun v => 𝐯 v x ≤ 1)).symm

theorem finiteAdeleEmbeddingMap_injective : Injective (finiteAdeleEmbeddingMap i) := fun _ _ e =>
  ev_ext ((Surjective.forall (exists_above i)).2 fun w => (locMap i w).injective (congrArg (ev w) e))

theorem closed : IsClosedEmbedding (finiteAdeleEmbeddingMap i) := by
  have nh := (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂ (k := L)).mem_nhds (zero_mem _)
  have := ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.locallyCompactSpace_of_mem_nhds_of_addGroup nh
  refine .of_continuous_injective_isClosedMap (continuous_finiteAdeleEmbeddingMap i) (finiteAdeleEmbeddingMap_injective i)
    (isProperMap_iff_isCompact_preimage.2 ⟨continuous_finiteAdeleEmbeddingMap i, fun S hS => ?_⟩).isClosedMap
  obtain ⟨m, hm, h⟩ := ArtinSoluble.Z.K.Ad.absorb (hS.image (f := fun x (_ : Unit) => x) (by fun_prop))
    ((continuous_apply (A := fun _ => Af L) ()).tendsto 0 nh)
  refine (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.image (f := (algebraMap K (Af K) (m : K)⁻¹ * ·)) (by fun_prop)).of_isClosed_subset
    (hS.isClosed.preimage (continuous_finiteAdeleEmbeddingMap i)) fun x hx => ⟨m * x, (finiteAdeleEmbeddingMap_mem_integers_iff i).1 (by simpa using h _ ⟨_, hx, rfl⟩), ?_⟩
  beta_reduce
  rw [← mul_assoc, ← map_natCast (algebraMap K (Af K)), ← map_mul, inv_mul_cancel₀ (by simpa), map_one, one_mul]

theorem map_idem : finiteAdeleEmbeddingMap i (idem T) = idem (below i ⁻¹' T) :=
  ev_ext fun w => by by_cases h : below i w ∈ T <;> simp [ev_finiteAdeleEmbeddingMap, ev_idem, h]

theorem adelicGeneralLinearMap_mix (a b : GA K N) : adelicGeneralLinearMap i (mix T (a, b)) = mix (below i ⁻¹' T) (adelicGeneralLinearMap i a, adelicGeneralLinearMap i b) :=
  Units.ext (Matrix.ext fun _ _ => by simp [val_mix, map_idem])

theorem ideleMap_mix (a b : (Af K)ˣ) : ideleMap i (mix T (a, b)) = mix (below i ⁻¹' T) (ideleMap i a, ideleMap i b) :=
  Units.ext (by simp [val_mix, map_idem])

theorem adelicGeneralLinearMap_diag (t : Fin N → (Af K)ˣ) : adelicGeneralLinearMap i (Cx.diag t) = Cx.diag (ideleMap i ∘ t) :=
  Units.ext (diagonal_map (map_zero (finiteAdeleEmbeddingMap i)))

theorem adelicGeneralLinearMap_rat (γ : GeneralLinearOver K N) : adelicGeneralLinearMap i (rat γ) = rat (generalLinearEmbeddingMap i γ) := Units.ext (Matrix.ext fun _ _ => finiteAdeleEmbeddingMap_algebraMap i _)

theorem ideleMap_princ (x : Kˣ) : ideleMap i (princ x) = princ (Units.map i.toMonoidHom x) := Units.ext (finiteAdeleEmbeddingMap_algebraMap i _)

theorem isUnit_of_val {x : Af K} (h : ∀ v, 𝐯 v x ≠ 0) (h' : ∀ᶠ v in .cofinite, 𝐯 v x = 1) : IsUnit x :=
  FiniteAdeleRing.isUnit_iff.2 ⟨fun v => Valued.v.ne_zero_iff.1 (h v), h'⟩

theorem isUnit_integers_iff₂ {x : integralFiniteAdeles₈ K} : IsUnit x ↔ ∀ v, 𝐯 v x.1 = 1 := by
  constructor
  · intro h v
    obtain ⟨y, e⟩ := h.exists_right_inv
    exact eq_one_of_one_le_mul_left (x.2 v) (y.2 v) (by rw [← map_mul, ← Subring.coe_mul, e]; simp)
  · intro h
    obtain ⟨y, e⟩ := (isUnit_of_val (x := x.1) (by simp [h]) (.of_forall h)).exists_right_inv
    exact .of_mul_eq_one ⟨y, fun v => le_of_eq (by simpa [h] using congrArg (𝐯 v) e)⟩ (Subtype.ext e)

theorem mem_cong {a : GA K N} : a ∈ cong p K N ↔ (∀ v, 𝐯 v a.val.det = 1) ∧ ∀ k l, ∃ x ∈ integralFiniteAdeles₈ K, (a.val - 1) k l = p * x := by
  have ker (b : GL (Fin N) (integralFiniteAdeles₈ K)) : GeneralLinearGroup.map (Ideal.Quotient.mk (.span {(p : integralFiniteAdeles₈ K)})) b = 1 ↔
      ∀ k l, ∃ x ∈ integralFiniteAdeles₈ K, ((integralFiniteAdeles₈ K).subtype.mapMatrix b.val - 1) k l = p * x := by
    rw [← map_one (GeneralLinearGroup.map (Ideal.Quotient.mk _)), GeneralLinearGroup.ext_iff, ← map_one (integralFiniteAdeles₈ K).subtype.mapMatrix]
    exact forall₂_congr fun k l => Ideal.Quotient.eq.trans (Ideal.mem_span_singleton.trans
      ⟨fun ⟨x, e⟩ => ⟨x, x.2, congrArg Subtype.val e⟩, fun ⟨x, h, e⟩ => ⟨⟨x, h⟩, Subtype.ext e⟩⟩)
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨fun v => (congrArg _ ((integralFiniteAdeles₈ K).subtype.map_det b.val).symm).trans (isUnit_integers_iff₂.1 b.det.isUnit v), (ker b).1 hb⟩
  · rintro ⟨d, h⟩
    have m k l : a.val k l ∈ integralFiniteAdeles₈ K := by
      obtain ⟨x, hx, e⟩ := h k l
      rw [Matrix.sub_apply, sub_eq_iff_eq_add] at e
      exact e ▸ add_mem (mul_mem (natCast_mem _ _) hx) (by rw [one_apply]; split_ifs <;> simp)
    let b : Matrix (Fin N) (Fin N) (integralFiniteAdeles₈ K) := .of fun k l => ⟨_, m k l⟩
    exact ⟨.mk'' b (isUnit_integers_iff₂.2 fun v => (congrArg _ ((integralFiniteAdeles₈ K).subtype.map_det b)).trans (d v)), (ker _).2 h, Units.ext rfl⟩

theorem map_mem_cong {a : GA K N} : adelicGeneralLinearMap i a ∈ cong p L N ↔ a ∈ cong p K N := by
  have H (y : Af K) : (∃ x ∈ integralFiniteAdeles₈ L, finiteAdeleEmbeddingMap i y = p * x) ↔ ∃ x ∈ integralFiniteAdeles₈ K, y = p * x := by
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨x, hx, e⟩ => ⟨_, (finiteAdeleEmbeddingMap_mem_integers_iff i).2 hx, by simp [e]⟩⟩
    rcases eq_or_ne p 0 with rfl | hp
    · exact ⟨0, zero_mem _, finiteAdeleEmbeddingMap_injective i (by simp [e])⟩
    have u : IsUnit (p : Af K) := by simpa only [map_natCast] using (Nat.cast_ne_zero (R := K) |>.2 hp).isUnit.map (algebraMap K (Af K))
    obtain ⟨z, rfl⟩ := u.dvd (a := y)
    have : finiteAdeleEmbeddingMap i z = x := (u.map (finiteAdeleEmbeddingMap i)).mul_left_cancel (by simpa using e)
    exact ⟨z, (finiteAdeleEmbeddingMap_mem_integers_iff i).1 (this ▸ hx), rfl⟩
  rw [mem_cong, mem_cong, show (adelicGeneralLinearMap i a).val = (finiteAdeleEmbeddingMap i).mapMatrix a.val from rfl, ← RingHom.map_det,
    ← map_one (finiteAdeleEmbeddingMap i).mapMatrix, ← map_sub, Surjective.forall (exists_above i)]
  exact (forall_congr' fun w => val_eq_one_iff i w _).and (forall₂_congr fun _ _ => H _)

end ArtinAllFields.Cx.FieldEmbedding
