import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.StandardParabolic
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Function Module
namespace ArtinAllFields.Cx.FlagStrata
open Ch Lc
open BorelIwasawa (standardFlagStabilizer)
variable {p N : ℕ} [hp : Fact p.Prime] {K R J : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) {S : Set (Pl K)}
  {δ : Fin N → (Af K)ˣ →* Rˣ} {F : CoordSubspace K N} {Γ : Subgroup (GeneralLinearOver K N)} {I I' : Pos K} {A : Set (Pos K)}

theorem finrank_move (γ : GeneralLinearOver K N) (F) : finrank K (CoordSubspace.move γ F) = finrank K F :=
  (Submodule.equivMapOfInjective γ.val.mulVecLin (mulVec_injective_of_isUnit γ.isUnit) _).finrank_eq.symm

variable (p S) in
def IsClosedStableSet (Z : Set (GA K N)) : Prop := IsClosed Z ∧ ∀ a ∈ Z, ∀ h : standardFlagStabilizer p N S, a * h ∈ Z

theorem IsClosedStableSet.down {Z : Set (GA K N)} (h : IsClosedStableSet p S Z) : ∃ Y : Set (GA K N ⧸ standardFlagStabilizer p N S), IsClosed Y ∧ QuotientGroup.mk ⁻¹' Y = Z :=
  have e : QuotientGroup.mk ⁻¹' (QuotientGroup.mk '' Z : Set (GA K N ⧸ standardFlagStabilizer p N S)) = Z :=
    Set.ext fun a => ⟨fun ⟨b, m, e⟩ => by simpa using h.2 b m ⟨_, QuotientGroup.eq.1 e⟩, fun m => ⟨a, m, rfl⟩⟩
  ⟨_, (QuotientGroup.isQuotientMap_mk _).isClosed_preimage.1 (by rw [e]; exact h.1), e⟩

theorem spec_of_eq (h : ∀ v ∈ S, I v = I' v) : X.Spec S I I' := fun v m => by simp [h v m]

theorem eq_of_spec (h : X.Spec S I I') (k : X.Spec S I' I) : ∀ v ∈ S, I v = I' v := fun v m => EndAndLeviPositions.lo_ext fun i =>
  EndAndLeviPositions.sl_inj.1 (((EndAndLeviPositions.spec_iff.1 h v m).2 i).antisymm ((EndAndLeviPositions.spec_iff.1 k v m).2 i))

theorem isSupp_not (I) : X.IsSupp S {I' | ¬ X.Spec S I' I} := fun _ n _ s t => n (EndAndLeviPositions.spec_trans s t)

theorem cl_pos (fin : S.Finite) (hA : X.IsSupp S A) (F : CoordSubspace K N) : IsClosedStableSet p S {a | X.pos F a ∈ A} :=
  ⟨⟨isOpen_iff_eventually.2 fun a n => (EndAndLeviPositions.eventually_spec fin F a).mono fun _ s m => n (hA _ m _ s)⟩,
    fun a m h => hA _ m _ (spec_of_eq X fun _ k => (pos_mul_of_mem_stb X h.2 k a).symm)⟩

theorem proj_stalk (h : IsChar p S δ) (Z₀ Z : Set (GA K N)) :
    Projective R (↥(X.ps R S δ ⊓ vanish R R Z₀) ⧸ (vanish R R Z).comap (Submodule.subtype _)) := by
  obtain ⟨_, b, m, k, -⟩ := BorelIwasawa.bas_rel (R' := R) (δ' := δ) R X h (fun _ _ => rfl) Z₀ Z
  have := k.free m
  infer_instance

theorem projective_secs {Z₀ Z : Set (GA K N ⧸ standardFlagStabilizer p N S)} {𝒮 : Submodule R (GA K N → R)}
    (h : Projective R (↥(𝒮 ⊓ vanish R R (QuotientGroup.mk ⁻¹' Z₀)) ⧸ (vanish R R (QuotientGroup.mk ⁻¹' Z)).comap (Submodule.subtype _))) :
    Projective R (secs Z₀ Z 𝒮) := by
  have := BorelIwasawa.isClosed_stb_coe (p := p) (N := N) (S := S)
  unfold secs
  generalize 𝒮 ⊓ _ = M at h
  exact .of_equiv (Submodule.quotEquivOfEq ((vanish R R (QuotientGroup.mk ⁻¹' Z)).comap M.subtype) _ (by ext; simp [Subtype.ext_iff, funext_iff]) ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (LinearMap.submoduleMap_surjective (cut Z) M))

theorem sigmaCompact : SigmaCompactSpace (GA K N) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have := TopologicalSpace.SeparableSpace.of_denseRange _ (ArtinSoluble.Z.K.Ad.dense_diag (k := K) (n := Fin N))
  have := (ArtinSoluble.Z.K.Ad.hasBasis_box (0 : Fin N → Af K)).isCountablyGenerated
  have := Adic.secondCountable (Fin N → Af K)
  have : SecondCountableTopology (Mat K N N) := inferInstanceAs (SecondCountableTopology (Fin N → Fin N → Af K))
  have := (MulOpposite.opHomeomorph (M := Mat K N N)).symm.secondCountableTopology
  have := (Units.isEmbedding_embedProduct (M := Mat K N N)).secondCountableTopology
  infer_instance

variable (small : ∀ γ ∈ Γ, CoordSubspace.move γ F = F) (big : ∀ γ, (∀ E, E ≤ F ∨ F ≤ E → CoordSubspace.move γ E = E) → γ ∈ Γ)
include small big

theorem rational {e : Matrix (Fin N) (Fin N) K} (he : e * e = e) (hF : ∀ x, x ∈ F ↔ e *ᵥ x = x) {D} (hD : D * D = D) {b : GA K N}
    (ad : IsAdapted₃ (e.map (algebraMap K _)) D b) : ∃ (κ : Γ →* parab hD) (Δ : Subgroup Γ), Δ = ((lev hD).comp κ).ker ∧ (∀ γ : Γ, rat γ.1 = b * κ γ * b⁻¹) ∧
      IsMulCommutative Δ ∧ (Bijective fun γ : Δ => γ ^ p) ∧ (∀ x, lev hD x = 1 → x ∈ closure (Set.range fun γ : Δ => κ γ)) ∧
      ∀ u : Kˣ, ∃ z, (lev hD (κ z)).1.1 = (princ u).1 • D + 1 - D := by
  obtain ⟨φ, ad, inj, de, val, sm⟩ : ∃ φ : Matrix (Fin N) (Fin N) K →+* Mat K N N, IsAdapted₃ (φ e) D b ∧ Injective φ ∧ DenseRange φ ∧ (∀ γ, (rat γ).1 = φ γ.1) ∧
      ∀ u : K, φ (u • e) = algebraMap K (Af K) u • φ e :=
    ⟨(algebraMap K _).mapMatrix, ad, fun x y h => Matrix.ext fun i j => let ⟨v, _⟩ := EpsilonCharacter.wild_nonempty p K
      (algebraMap K (v.adicCompletion K)).injective (congrArg (ev v) (congrFun₂ h i j)),
      DenseRange.piMap fun _ : Fin N => ArtinSoluble.Z.K.Ad.dense_diag (k := K) (n := Fin N), fun _ => rfl, fun u => Matrix.ext fun _ _ => map_mul (algebraMap K (Af K)) _ _⟩
  have par (γ : Γ) : φ e * ((rat γ.1).1 * φ e) = (rat γ.1).1 * φ e := by
    simp only [val, ← map_mul]
    refine congrArg φ (ext_iff_mulVec.2 fun x => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hF]
    exact (small _ γ.2).le ⟨_, (hF _).2 (by rw [mulVec_mulVec x e e, he]), rfl⟩
  replace big {u : K} {γ : GeneralLinearOver K N} (s : IsScalarOnImage e u γ.1) : γ ∈ Γ := big γ fun E c => by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun x m => show γ.1 *ᵥ x ∈ E from ?_) (finrank_move ..)
    obtain c | c := c
    · have := congrArg (· *ᵥ x) s.1
      simp only [← mulVec_mulVec, smul_mulVec, (hF x).1 (c m)] at this
      exact this ▸ E.smul_mem u m
    · exact (E.sub_mem_iff_left m).1 (c ((hF _).2 (by simp [mulVec_sub, s.2, add_mulVec, sub_mulVec])))
  obtain ⟨κ, hκ⟩ : ∃ κ : Γ →* parab hD, ∀ γ, (κ γ).1 = b⁻¹ * rat γ.1 * b :=
    ⟨.mk' (fun γ => ⟨b⁻¹ * rat γ.1 * b, (ad.inv.mul ⟨par γ, par γ⁻¹⟩).mul ad⟩) fun _ _ => Subtype.ext (by simp [mul_assoc]), fun _ => rfl⟩
  have conj (γ : Γ) : rat γ.1 = b * κ γ * b⁻¹ := by simp [hκ, mul_assoc]
  have sc (u : K) (γ : Γ) : IsScalarOnImage D (algebraMap K (Af K) u) (κ γ).1.1 ↔ IsScalarOnImage e u γ.1.1 := by
    trans IsScalarOnImage (φ e) (algebraMap K (Af K) u) (rat γ.1).1
    · exact ⟨by rw [conj]; exact ad.sc, by rw [hκ]; exact ad.inv.sc⟩
    · simp only [IsScalarOnImage, ← inj.eq_iff, val, map_mul, map_add, map_sub, map_one, sm]
  have mem (γ) : γ ∈ ((lev hD).comp κ).ker ↔ IsScalarOnImage e (1 : K) γ.1.1 := by rw [← sc, map_one]; exact lev_eq_one _ hD _
  refine ⟨κ, _, rfl, conj, ?_⟩
  generalize ((lev hD).comp κ).ker = Δ at mem
  have one (γ : Δ) := (mem γ).1 γ.2
  have ex {x y : Δ} (h : x.1.1.1 = y.1.1.1) : x = y := Subtype.ext (Subtype.ext (Units.ext h))
  have mul (x y : Δ) : (x * y).1.1.1 = x.1.1.1 + y.1.1.1 - 1 := (one x).mul (one y)
  have pow (x : Δ) (n : ℕ) : (x ^ n).1.1.1 = 1 + (n : K) • (x.1.1.1 - 1) := by
    induction n with | zero => simp | succ n ih => rw [pow_succ, mul, ih]; module
  obtain ⟨n, hn⟩ : ∃ n : _ → Δ, ∀ m, (n m).1.1 = un he m :=
    have s (m) := (lev_eq_one K he _).1 (levi_unipotent he m)
    ⟨fun m => ⟨⟨_, big (s m)⟩, (mem _).2 (s m)⟩, fun _ => rfl⟩
  have p0 : (p : K) ≠ 0 := NeZero.ne _
  refine ⟨⟨⟨fun x y => ex (by rw [mul, mul, add_comm])⟩⟩, ⟨fun x y h => ex ?_, fun x => ⟨n ((p : K)⁻¹ • x.1.1.1), ex ?_⟩⟩, fun x h => ?_, fun u => ?_⟩
  · simpa only [pow, add_right_inj, smul_right_inj p0, sub_left_inj] using congrArg (·.1.1.1) h
  · simp only [Subgroup.coe_pow, hn]
    rw [← Subgroup.coe_pow, ← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul K, smul_inv_smul₀ p0, (one x).un he]
  · have hE : φ e * φ e = φ e := by rw [← map_mul, he]
    obtain ⟨f, c, hf⟩ : ∃ f : Mat K N N → parab hD, Continuous f ∧ ∀ m, (f m).1 = b⁻¹ * un hE m * b :=
      ⟨fun m => ⟨_, (ad.inv.mul (un hE m).2).mul ad⟩, (((continuous_unipotent₃ hE).subtype_val.const_mul _).mul_const _).subtype_mk _, fun _ => rfl⟩
    have : (un hE (b * x.1 * b⁻¹).1).1 = b * x.1 * b⁻¹ := Units.ext ((ad.sc ((lev_eq_one (Af K) hD x).1 h)).un hE)
    refine Set.mem_of_eq_of_mem (Subtype.ext (by rw [hf, this]; simp [mul_assoc]))
      (map_mem_closure c (de (b * x.1 * b⁻¹).1) (Set.forall_mem_range.2 fun m => ⟨n m, Subtype.ext ?_⟩))
    rw [hf, hκ, hn, show rat (un he m).1 = un hE (φ m) from Units.ext (by simp only [val, val_unipotent₂, map_add, map_mul, map_sub, map_one])]
  · obtain ⟨z, s⟩ := exists_sc he u
    exact ⟨_, (sc_iff hD _).1 ((sc u ⟨z, big s⟩).2 s)⟩

set_option maxHeartbeats 400000 in
theorem const (h : IsChar p S δ) [MulAction Γ J] (free : ∀ (γ : Γ) (j : J), γ • j = j → γ = 1) {Z₀ Z : Set (GA K N ⧸ standardFlagStabilizer p N S)} (c₀ : IsClosed Z₀) (c : IsClosed Z)
    (s₀ : Stable Z₀ (X.emb.comp Γ.subtype)) (s : Stable Z (X.emb.comp Γ.subtype)) (str : ∀ a : GA K N, ↑a ∈ Z \ Z₀ → ∀ v ∈ S, X.pos F a v = I v)
    {a : GA K N} (ha : ↑a ∈ Z \ Z₀) {u : Kˣ} (hu : IsSUnit S (princ u)) :
    ∏ i, (δ i (part {v ∈ S | i.1 ∈ I v} (princ u)) : R) - 1 ∈ ann (cs J (secs Z₀ Z (X.ps R S δ)) (X.emb.comp Γ.subtype)) := by
  replace ha := str a ha
  obtain ⟨T, hT⟩ : ∃ T : Fin N → Set (Pl K), ∀ v i, v ∈ T i ↔ if v ∈ S then i.1 ∈ I v else i.1 < finrank K F :=
    ⟨fun i => {v | if v ∈ S then i.1 ∈ I v else i.1 < finrank K F}, fun _ _ => .rfl⟩
  have w := wt_cell X T δ h.lev (k := finrank K F) (fun v => by
    by_cases m : v ∈ S
    · exact ⟨(X.pos F a v).attachFin fun _ m => Finset.mem_range.1 (EndAndLeviPositions.pos_subset X F a v m), by simp [X.card_pos], by simp [hT, m, ha]⟩
    · exact ⟨(Finset.range (finrank K F)).attachFin fun _ m => (Finset.mem_range.1 m).trans_le (by simpa using F.finrank_le), by simp, by simp [hT, m]⟩) hu
  obtain ⟨e, he, hF⟩ := exists_proj F
  have adapt {a} (ha : ∀ v ∈ S, X.pos F a v = I v) : ∃ b, IsAdapted₃ (e.map (algebraMap K _)) (prj T) b ∧ (X.nat b : GA K N ⧸ standardFlagStabilizer p N S) = a := by
    obtain ⟨k, m, f⟩ := exists_fits (F := F) X T h.lev a fun v i => by simp +contextual only [hT, ha]
    exact ⟨_, (ad_iff_fits T he hF _).2 f, by rw [X.nat_nat, QuotientGroup.mk_mul_of_mem _ m]⟩
  obtain ⟨Y, lc, hY⟩ : ∃ Y : Set (GA K N ⧸ standardFlagStabilizer p N S), IsLocallyClosed Y ∧ ∀ a : GA K N, ↑a ∈ Y ↔ ∀ v ∈ S, X.pos F a v = I v := by
    obtain ⟨_, c, e⟩ := (cl_pos X (A := {I' | X.Spec S I I'}) h.lev.finite (fun _ a _ => EndAndLeviPositions.spec_trans a) F).down
    obtain ⟨_, d, f⟩ := (cl_pos X h.lev.finite (isSupp_not X I) F).down
    exact ⟨_, c.isLocallyClosed.inter d.isOpen_compl.isLocallyClosed, fun a => ((Set.ext_iff.1 e a).and (Set.ext_iff.1 f a).not).trans
      ⟨fun h => eq_of_spec X (not_not.1 h.2) h.1, fun h => ⟨spec_of_eq X fun v m => (h v m).symm, not_not.2 (spec_of_eq X h)⟩⟩⟩
  obtain ⟨b, ad, eb⟩ := adapt ha
  obtain rfl : Y = Set.range fun x : parab (prj_sq T) => ↑(X.nat b * X.nat x.1) := by
    refine Set.Subset.antisymm (QuotientGroup.forall_mk.2 fun a m => ?_) (Set.forall_mem_range.2 fun x => (hY _).2 fun v m => ?_)
    · obtain ⟨c, k, e⟩ := adapt ((hY a).1 m)
      exact ⟨⟨_, ad.inv.mul k⟩, by simp only [← map_mul, mul_inv_cancel_left, e]⟩
    rw [← hY, ← eb, hY] at ha
    rw [← ha v m, ← EndAndLeviPositions.pos_nat X (F' := F) (F := F) (b * x.1 * b⁻¹) (X.nat b)]
    · simp only [← map_mul, inv_mul_cancel_right]
    refine (mulVec_surjective_iff_isUnit.2 (evG v b).isUnit).forall.2 fun y => ?_
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel_right, (ad_iff_fits T he hF _).1 ad v, (ad_iff_fits T he hF _).1 (ad.mul x.2) v]
  obtain ⟨κ, Δ, hΔ, conj, _, div, dense, ex⟩ := rational (p := p) small big he hF (prj_sq T) ad
  obtain ⟨z, hz⟩ := ex u
  obtain ⟨g, ch, adic, tame, ori⟩ := exists_orientation_character X T h.lev
  have := sigmaCompact (K := K) (N := N)
  have : SigmaCompactSpace (parab (prj_sq T)) := (isClosed_parab _).sigmaCompactSpace
  have := BorelIwasawa.isClosed_stb_coe (p := p) (N := N) (S := S)
  have d := diag_mem X T δ h.lev hu
  rw [show (Cx.diag fun i => part (T i) (princ u)) = (lev _ (κ z)).1 from Units.ext (.trans (Matrix.ext fun i j => by
    by_cases e : i = j <;> simp [val_diag, prj, e, val_part']; ring) hz.symm)] at d
  refine (isPar X T δ h.lev).main (a := X.nat b) (κ := κ) ⟨BorelIwasawa.tower, BorelIwasawa.chi_smooth X h, fun _ => BorelIwasawa.mem_ps X, c₀, c⟩ adic tame h.nil free s₀ s
    (fun γ => (congrArg X.nat (conj γ)).trans (by rw [map_mul, map_mul, map_inv]; rfl)) lc (QuotientGroup.forall_mk.2 fun a m => (hY a).2 (str a m))
    (ω := (Units.coeHom _).comp ((eps p .univ ℤ_[p]).comp (cellDet X S T)⁻¹)) ori ?_ Δ hΔ div dense (z := z) rfl (lev_comm _ hz) (t := princ u) (fun x k => ?_) d.1 ?_
  · exact projective_secs (proj_stalk X h _ _)
  · obtain ⟨m, rfl⟩ := exists_unipotent_of_levi_eq_one _ k
    rw [conj_unipotent _ hz, toCell_smul]
  · have (i : Fin N) : S ∩ T i = {v ∈ S | i.1 ∈ I v} := Set.ext fun v => and_congr_right fun m => by simp [hT, m]
    simp only [this] at w
    rw [← d.2] at w
    rw [sub_add_cancel, ← Units.coe_prod]
    exact congrArg Units.val w

end ArtinAllFields.Cx.FlagStrata
