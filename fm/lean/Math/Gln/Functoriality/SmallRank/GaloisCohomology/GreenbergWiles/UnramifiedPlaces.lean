import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.PermutationModules
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l}

def SubgroupPreimageInGalois (S : Subgroup E.Γ) : Subgroup G where
  carrier := {g | ∃ h : g ∈ Gal E.F, E.p ⟨g, h⟩ ∈ S}
  one_mem' := ⟨one_mem _, by convert S.one_mem using 1; exact map_one E.p⟩
  mul_mem' := fun {a b} ⟨h1, s1⟩ ⟨h2, s2⟩ => ⟨mul_mem h1 h2, by
    convert S.mul_mem s1 s2 using 1; exact map_mul E.p ⟨a, h1⟩ ⟨b, h2⟩⟩
  inv_mem' := fun {a} ⟨h1, s1⟩ => ⟨inv_mem h1, by
    convert S.inv_mem s1 using 1; exact map_inv E.p ⟨a, h1⟩⟩

theorem gal_le_subgroupPreimageInGalois (S : Subgroup E.Γ) : Gal E.K ≤ SubgroupPreimageInGalois S := fun g hg =>
  ⟨gal_le hg, by rw [(E.p_one (g := ⟨g, gal_le hg⟩)).2 hg]; exact S.one_mem⟩

theorem isClosed_subgroupPreimageInGalois (S : Subgroup E.Γ) : IsClosed (SubgroupPreimageInGalois S : Set G) :=
  haveI := E.fd
  Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono (gal_le_subgroupPreimageInGalois S) (isOpen_Gal E.K))

def SubgroupFixedField₃ (S : Subgroup E.Γ) : Fld := IntermediateField.fixedField (SubgroupPreimageInGalois S)

theorem gal_subgroupFixedField₂ (S : Subgroup E.Γ) : Gal (SubgroupFixedField₃ S) = SubgroupPreimageInGalois S :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨SubgroupPreimageInGalois S, isClosed_subgroupPreimageInGalois S⟩

theorem subgroupFixedField_le₂ (S : Subgroup E.Γ) : SubgroupFixedField₃ S ≤ E.K := fun a ha =>
  mem_of_fixed fun g hg => ha ⟨g, gal_le_subgroupPreimageInGalois S hg⟩

theorem finiteDimensional_subgroupFixedField₂ (S : Subgroup E.Γ) : FiniteDimensional ℚ (SubgroupFixedField₃ S) :=
  haveI := E.fd
  FiniteDimensional.of_injective (IntermediateField.inclusion (subgroupFixedField_le₂ S)).toLinearMap
    (IntermediateField.inclusion (subgroupFixedField_le₂ S)).injective

theorem mem_subgroupPreimageInGalois_iff {S : Subgroup E.Γ} {g : Gal E.F} : (g : G) ∈ SubgroupPreimageInGalois S ↔ E.p g ∈ S :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.2, h⟩⟩

def xs (S : Subgroup E.Γ) (w : ClassFieldsTheory.Pl E.K) : Pt :=
  ptP (SubgroupFixedField₃ S) (finiteDimensional_subgroupFixedField₂ S) (ptV E.K w).P (ptV E.K w).max

theorem fixedFieldPoint_le_placePoint (S : Subgroup E.Γ) (w : ClassFieldsTheory.Pl E.K) : (xs S w).IsLocalExtension (ptV E.K w) := ⟨subgroupFixedField_le₂ S, rfl⟩

theorem mem_fixedFieldPoint_decomposition_iff₂ (S : Subgroup E.Γ) (w : ClassFieldsTheory.Pl E.K) {g : G} :
    g ∈ (xs S w).D ↔ g ∈ Dec (ptV E.K w).P ∧ g ∈ SubgroupPreimageInGalois S := by
  change g ∈ Dec _ ⊓ Gal (SubgroupFixedField₃ S) ↔ _
  rw [gal_subgroupFixedField₂]; rfl

theorem fixedFieldPoint_conj_mem_decomposition₃ (S : Subgroup E.Γ) (w : ClassFieldsTheory.Pl E.K) :
    ∀ g ∈ (xs S w).D, ∀ h ∈ (ptV E.K w).D, g * h * g⁻¹ ∈ (ptV E.K w).D := fun g hg h hh => by
  obtain ⟨g1, ⟨gF, -⟩⟩ := (mem_fixedFieldPoint_decomposition_iff₂ S w).1 hg
  exact ⟨(Dec _).mul_mem ((Dec _).mul_mem g1 hh.1) ((Dec _).inv_mem g1), E.gal.2 g gF h hh.2⟩

theorem place_of_placePoint_eq (w : ClassFieldsTheory.Pl E.K) : ptK E (ptV E.K w).P (ptV E.K w).max = w :=
  HeightOneSpectrum.ext (ptV E.K w).ov

theorem out_w {w : ClassFieldsTheory.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) : Out E.F E.T (ptV E.K w).P :=
  fun P' hP' ⟨g, hg, e⟩ => hw ⟨P', hP'⟩ (E.p ⟨g, hg⟩) (by
    rw [y_eq, smul_pt]
    refine Eq.trans ?_ (place_of_placePoint_eq w)
    exact pt_congr E _ _ e.symm)

theorem fixedFieldPoint_inertia_le_decomposition₂ (S : Subgroup E.Γ) {w : ClassFieldsTheory.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) :
    LocalInertiaGroup (xs S w).k (xs S w).P ≤ (ptV E.K w).D := fun g ⟨g1, g2⟩ => by
  have gF : g ∈ Gal E.F := ((gal_subgroupFixedField₂ S ▸ g2 : g ∈ SubgroupPreimageInGalois S)).1
  exact ⟨Ine_le_Dec _ g1, E.unr _ (ptV E.K w).max (out_w hw) ⟨g1, gF⟩⟩

theorem exists_fixedFieldPoint_decomposition_lift (S : Subgroup E.Γ) {w : ClassFieldsTheory.Pl E.K} (hS : S ≤ MulAction.stabilizer E.Γ w) {σ : E.Γ}
    (hσ : σ ∈ S) : ∃ d : Gal E.F, (d : G) ∈ (xs S w).D ∧ E.p d = σ := by
  obtain ⟨h, rfl⟩ := E.p_surj σ
  have e : E.p h • w = w := hS hσ
  rw [← place_of_placePoint_eq w, smul_pt] at e
  obtain ⟨k, hk, e2⟩ := pt_same E _ _ e
  let d : Gal E.F := ⟨k, gal_le hk⟩ * h
  have pd : E.p d = E.p h := by
    rw [map_mul, (E.p_one (g := ⟨k, gal_le hk⟩)).2 hk, one_mul]
  refine ⟨d, (mem_fixedFieldPoint_decomposition_iff₂ S w).2 ⟨?_, mem_subgroupPreimageInGalois_iff.2 (pd ▸ hσ)⟩, pd⟩
  change (k * (h : G)) • (ptV E.K w).P = (ptV E.K w).P
  rw [mul_smul]; exact e2.symm

theorem place_over_self_of_smul_eq {σ : E.Γ} {w : ClassFieldsTheory.Pl E.K} (h : σ • w = w) : PlaceLiesOverAlong₂ σ.1.toRingHom w w := by
  have := ovS E σ w
  rwa [h] at this

theorem withZero_eq_one_of_pow_eq_one {a : WithZero (Multiplicative ℤ)} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = 1) : a = 1 := by
  induction a using WithZero.recZeroCoe with
  | zero => rw [zero_pow hn] at h; exact absurd h zero_ne_one
  | coe k =>
    rw [← WithZero.coe_pow, ← WithZero.coe_one, WithZero.coe_inj] at h
    rw [← WithZero.coe_one, WithZero.coe_inj]
    have : n • Multiplicative.toAdd k = 0 := by rw [← toAdd_pow, h]; rfl
    rw [smul_eq_zero] at this
    rcases this with h0 | h0
    · exact absurd h0 hn
    · exact Multiplicative.toAdd.injective (h0.trans rfl)

theorem cont_iso {w : ClassFieldsTheory.Pl E.K} (f : FinitePlaceCompletion w →+* FinitePlaceCompletion w) (h : ∀ b, Valued.v (f b) = Valued.v b) :
    Continuous f := by
  refine continuous_of_continuousAt_zero f fun s hs => ?_
  rw [map_zero] at hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  exact Filter.mem_map.2 (Valued.mem_nhds_zero.2 ⟨γ, fun x hx => hγ (by
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
    rw [h]; exact hx)⟩)

end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {l : ℕ} {E : Dat l} (O : Obj E) {S : Subgroup (Gal E.F)} {E' : Fld}
  (hE' : Gal E' = S.map (Gal E.F).subtype) [NumberField E'] (hS : E.p.ker ≤ S)
lemma ideleComponent_action_of_smul_eq {σ : E.Γ} {w : ClassFieldsTheory.Pl E.K} (h : σ • w = w) {f : FinitePlaceCompletion w →+* FinitePlaceCompletion w} (hf : Ex σ.1.toRingHom f)
    (a : E.FiniteIdeles₂) : evI w (1, O.aJ σ a) = un f (evI w (1, a)) := by
  rw [O.haJ]; exact ideleComponent_ideleInclusion₂ (IsPerfectModEll.place_over_self_of_smul_eq h) hf _
include hE' hS
lemma loc_desc (j : GroupRingModuleOfAction O.aJ) (hj : ∀ s ∈ S, o (E.p s) • j = j) (v : ClassFieldsTheory.Pl E') {w : ClassFieldsTheory.Pl E.K}
    (hw : w ∈ placesOver₅ (le_K hE' hS) v) :
    ∃ z : (FinitePlaceCompletion v)ˣ, un (exT (c := (IntermediateField.inclusion (le_K hE' hS)).toRingHom) ⟨w, hw⟩) z =
      evI w (1, j.val) := by
  set hle := le_K hE' hS
  let x := mid hle hw
  let y := ptV E.K w
  have le : x.IsLocalExtension y := mid_le hle hw
  let f : x.K →+* y.K := exT (c := (IntermediateField.inclusion hle).toRingHom) ⟨w, hw⟩
  have hf : x.IsExt y f := (isExt_iff le.1).2 (isContinuousExtension_placesOverHom _)
  have xD : ∀ d : x.D, (d : G) ∈ Dec y.P ∧ (d : G) ∈ Gal E' := fun d => d.2
  have nrm' : ∀ g ∈ x.D, ∀ h ∈ y.D, g * h * g⁻¹ ∈ y.D := fun g hg h hh =>
    ⟨(Dec _).mul_mem ((Dec _).mul_mem hg.1 hh.1) ((Dec _).inv_mem hg.1), nrm hE' g hg.2 h hh.2⟩
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := ClassFieldsTheory.locGal x y le nrm' f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  set c := evI w (1, j.val)
  have fix : ∀ τ : (y.K ≃ₐ[x.K] y.K), τ c.val = c.val := fun τ => by
    obtain ⟨d, rfl⟩ := rs τ
    have dF : (d : G) ∈ Gal E.F := gal_intermediate_le_gal_base hE' (xD d).2
    let s : Gal E.F := ⟨d, dF⟩
    have sS : s ∈ S := (mem_gal_iff_mem_subgroup hE' s).1 (xD d).2
    have hσw : E.p s • w = w := by
      have := IsPerfectModEll.smul_pt E s y.P y.max
      rw [IsPerfectModEll.place_of_placePoint_eq] at this
      rw [this]
      exact (IsPerfectModEll.pt_congr E _ _ (xD d).1).trans (IsPerfectModEll.place_of_placePoint_eq w)
    have hex : Ex (E.p s).1.toRingHom (r d).toAlgHom.toRingHom :=
      ⟨IsPerfectModEll.cont_iso (E := E) _ (rv d), fun a => rc d a _ (E.p_val s a)⟩
    have h1 := ideleComponent_action_of_smul_eq O hσw hex j.val
    have h2 : O.aJ (E.p s) j.val = j.val := by
      have := congrArg GroupRingModuleOfAction.val (hj s sS)
      rwa [GroupRingModuleOfAction.val_smul] at this
    rw [h2] at h1
    exact (congrArg Units.val h1).symm
  obtain ⟨z0, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := x.K) (E := y.K) c.val).2 fix
  have z0 : z0 ≠ 0 := by rintro rfl; rw [map_zero] at hz; exact c.ne_zero hz.symm
  exact ⟨Units.mk0 _ z0, Units.ext hz⟩
theorem desc (j : GroupRingModuleOfAction O.aJ) (hj : ∀ s ∈ S, o (E.p s) • j = j) : ∃ a : IdeleGroup₄ E', a.1 = 1 ∧
    (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom a).2 = j.val := by
  set hle := le_K hE' hS
  set c := (IntermediateField.inclusion hle).toRingHom
  have exw : ∀ v : ClassFieldsTheory.Pl E', ∃ w, w ∈ placesOver₅ hle v := fun v => by
    obtain ⟨w, hw⟩ := exists_place_above₅ c v
    exact ⟨w, F.mem_placesOverHom.2 hw⟩
  choose W hW using exw
  choose z hz using fun v => loc_desc O hE' hS j hj v (hW v)
  have hT : {w : ClassFieldsTheory.Pl E.K | Valued.v (evI w (1, j.val) : FinitePlaceCompletion w) ≠ 1}.Finite :=
    (FiniteAdeleRing.isUnit_iff.1 j.val.isUnit).2
  have Winj : Function.Injective W := fun v v' e => by
    have h1 := F.mem_placesOverHom.1 (hW v)
    have h2 := F.mem_placesOverHom.1 (hW v')
    rw [e] at h1
    exact HeightOneSpectrum.ext (h1.symm.trans h2)
  have h1 : ∀ᶠ v in Filter.cofinite, Valued.v ((z v : FinitePlaceCompletion v)) = 1 := by
    refine (hT.preimage Winj.injOn).subset fun v hv => ?_
    intro e
    apply hv
    obtain ⟨n, hn, he⟩ := (isContinuousExtension_placesOverHom (c := c) ⟨W v, hW v⟩).val (F.mem_placesOverHom.1 (hW v))
    have hzv := congrArg (fun t : (FinitePlaceCompletion (W v))ˣ => Valued.v (t : FinitePlaceCompletion (W v))) (hz v)
    change Valued.v (exT (c := c) ⟨W v, hW v⟩ (z v : FinitePlaceCompletion v)) = _ at hzv
    rw [he, e] at hzv
    exact IsPerfectModEll.withZero_eq_one_of_pow_eq_one hn hzv
  obtain ⟨y, hy⟩ := exists_unit (E := E') (fun v => (z v : FinitePlaceCompletion v)) (fun v => (z v).ne_zero) h1
  refine ⟨(1, y), rfl, ?_⟩
  have key : ∀ v u (h : PlaceLiesOverAlong₂ c v u), evI u (io c (1, y)) = evI u (1, j.val) := by
    intro v u h
    obtain ⟨fu, hfu⟩ := h.ex
    rw [ideleComponent_ideleInclusion₂ h hfu]
    have ev : evI v ((1, y) : IdeleGroup₄ E') = z v := Units.ext (hy v)
    rw [ev]
    have hu : u ∈ placesOver₅ hle v := F.mem_placesOverHom.2 h
    obtain ⟨g, hg, eg⟩ := trans_primes E' (ptV E.K (W v)).P (ptV E.K u).P
      ((under_prime_eq_of_mem_placesOver hle (hW v)).trans (under_prime_eq_of_mem_placesOver hle hu).symm)
    let s : Gal E.F := ⟨g, gal_intermediate_le_gal_base hE' hg⟩
    have sS : s ∈ S := (mem_gal_iff_mem_subgroup hE' s).1 hg
    have hσ : E.p s • W v = u := by
      have := IsPerfectModEll.smul_pt E s (ptV E.K (W v)).P (ptV E.K (W v)).max
      rw [IsPerfectModEll.place_of_placePoint_eq] at this
      rw [this]
      exact (IsPerfectModEll.pt_congr E _ _ eg.symm).trans (IsPerfectModEll.place_of_placePoint_eq u)
    obtain ⟨fσ, hfσ⟩ := (IsPerfectModEll.ovS E (E.p s) (W v)).ex
    have h3 := IsPerfectModEll.ideleComponent_smul O (E.p s) (W v) hfσ j.val
    have h2 : O.aJ (E.p s) j.val = j.val := by
      have := congrArg GroupRingModuleOfAction.val (hj s sS)
      rwa [GroupRingModuleOfAction.val_smul] at this
    rw [h2] at h3
    have hcomp : (E.p s).1.toRingHom.comp c = c := RingHom.ext fun t => Subtype.ext (by
      change (((E.p s).1 (c t) : E.K) : Qb) = ((c t : E.K) : Qb)
      rw [E.p_val]; exact mem_Gal.1 hg _ t.2)
    have hex := hfσ.comp (isContinuousExtension_placesOverHom (c := c) ⟨W v, hW v⟩)
    rw [hcomp] at hex
    subst hσ
    rw [h3, ← hz v, Ex.uniq hfu hex]
    rfl
  exact congrArg Prod.snd (idele_ext₃ (ideleInclusion_fst₂ _) fun u => key _ u (liesOver_placeBelow₂ c u))
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
theorem h90 {K Δ : Type} [Field K] [Group Δ] [Fintype Δ] (ι : Δ →* RingAut K) (hι : Function.Injective ι)
    (B : Δ → Kˣ) (hB : ∀ σ τ, B (σ * τ) = B σ * Units.map (ι σ).toMonoidHom (B τ)) :
    ∃ W : Kˣ, ∀ σ, B σ = Units.map (ι σ).toMonoidHom W / W := by
  have li : LinearIndependent K (fun σ : Δ => ((ι σ).toMonoidHom : K → K)) :=
    (linearIndependent_monoidHom K K).comp (fun σ => (ι σ).toMonoidHom) fun σ τ e =>
      hι (RingEquiv.ext fun a => DFunLike.congr_fun e a)
  obtain ⟨z, hz⟩ : ∃ z, ∑ σ, (B σ : K) * ι σ z ≠ 0 := by
    by_contra h
    push Not at h
    have := (Fintype.linearIndependent_iff.1 li) (fun σ => (B σ : K)) (funext fun a => by
      simpa [Finset.sum_apply] using h a) 1
    exact (B 1).ne_zero this
  set s := ∑ σ, (B σ : K) * ι σ z
  have key : ∀ τ, ι τ s * B τ = s := fun τ => by
    simp only [s, map_sum, map_mul, Finset.sum_mul]
    refine (Fintype.sum_bijective (τ * ·) (Group.mulLeft_bijective τ) _ _ fun σ => ?_)
    have := congrArg Units.val (hB τ σ)
    simp only [Units.val_mul, Units.coe_map] at this
    rw [this, map_mul]
    change _ = _ * (ι τ * ι σ) z
    simp [mul_comm, mul_left_comm, mul_assoc]
  refine ⟨(Units.mk0 s hz)⁻¹, fun τ => Units.ext ?_⟩
  have h1 := key τ
  have hs : ι τ s ≠ 0 := by simpa using hz
  simp only [Units.val_div_eq_div_val, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
  change (B τ : K) = ι τ s⁻¹ / s⁻¹
  rw [map_inv₀, inv_div_inv, eq_div_iff hs, mul_comm]; exact h1
variable {l : ℕ} {E : Dat l} (O : Obj E)
lemma exists_eq_principal_add_nsmul {n : ℕ} (hn : 0 < n) (b : GroupRingModuleOfAction O.aJ) (h : O.Φ b = 0) : ∃ a b', O.Φ b' = 0 ∧ b = O.κ a + n • b' := by
  have h1 : globalArtinMap₂ E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  obtain ⟨u, e, ⟨e1, e2⟩, e3, e4⟩ := exists_fp_eq_prin_mul_pow (noReal E) hn h1
  refine ⟨GroupRingModuleOfAction.mk _ u, jm E O e, GroupRingModuleOfAction.ext (by rw [val_Φ, e3]; rfl), GroupRingModuleOfAction.ext ?_⟩
  rw [GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_nsmul, O.hκ]
  exact congrArg Prod.snd e4
lemma exists_principal_of_nsmul_eq {n : ℕ} (hn : 0 < n) (b : GroupRingModuleOfAction O.aJ) (a) (h : O.Φ b = 0) (e : n • b = O.κ a) : ∃ a', O.κ a' = b := by
  have h1 : globalArtinMap₂ E.K (1, b.val) = 1 := by rw [← O.hΦ, h]; rfl
  have e2 : (n • b).val = (O.κ a).val := congrArg GroupRingModuleOfAction.val e
  rw [GroupRingModuleOfAction.val_nsmul, O.hκ] at e2
  obtain ⟨u, hu⟩ := exists_fp_eq_prin_of_pow_eq (noReal E) (l := n) hn h1 (a := a.val) (Prod.ext (by simp [fp_apply]) (by
    simpa [fp_apply] using e2))
  exact ⟨GroupRingModuleOfAction.mk _ u, GroupRingModuleOfAction.ext (by rw [O.hκ]; exact (congrArg Prod.snd hu).symm)⟩
theorem h1_kill (Δ : Subgroup E.Γ) (c : Δ → GroupRingModuleOfAction O.aJ) (hc : ∀ σ τ, c (σ * τ) = c σ + o (σ : E.Γ) • c τ)
    (hΦ : ∀ σ, O.Φ (c σ) = 0) : ∃ k, O.Φ k = 0 ∧ ∀ σ : Δ, c σ = o (σ : E.Γ) • k - k := by
  have : Fintype Δ := Fintype.ofFinite _
  set n := Fintype.card Δ
  have hn : 0 < n := Fintype.card_pos
  set d := ∑ τ, c τ
  have hd : ∀ σ : Δ, o (σ : E.Γ) • d = d - n • c σ := by
    intro σ
    rw [Finset.smul_sum]
    have : ∀ τ : Δ, o (σ : E.Γ) • c τ = c (σ * τ) - c σ := fun τ => by rw [hc]; abel
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    rw [Fintype.sum_bijective (σ * ·) (Group.mulLeft_bijective σ) (fun τ => c (σ * τ)) (fun τ => c τ)
      (fun _ => rfl)]
  have hΦd : O.Φ d = 0 := by simp [d, map_sum, hΦ]
  obtain ⟨u, e, he, hde⟩ := exists_eq_principal_add_nsmul O hn d hΦd
  have hq : ∀ σ : Δ, ∃ β, O.κ β = c σ - e + o (σ : E.Γ) • e := fun σ => by
    refine exists_principal_of_nsmul_eq O hn _ (u - o (σ : E.Γ) • u) ?_ ?_
    · rw [map_add, map_sub, LinearMap.map_smul, hΦ, he, smul_zero]; simp
    · have h1 : n • c σ = d - o (σ : E.Γ) • d := by rw [hd σ]; abel
      rw [map_sub, LinearMap.map_smul, smul_add, smul_sub, h1, hde, smul_add, smul_comm n (o (σ : E.Γ)) e]
      abel
  choose β hβ using hq
  have hβc : ∀ σ τ, β (σ * τ) = β σ + o (σ : E.Γ) • β τ := fun σ τ => f_inj E O (by
    rw [map_add, LinearMap.map_smul, hβ, hβ, hβ, hc, Subgroup.coe_mul, map_mul, mul_smul]
    simp only [smul_add, smul_sub]
    abel)
  let ι : Δ →* RingAut E.K := (E.res.range.subtype).comp Δ.subtype
  have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.ext h)
  obtain ⟨W, hW⟩ := h90 ι hι (fun σ => (β σ).val) fun σ τ => by
    rw [hβc, GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_smul]; rfl
  refine ⟨O.κ (GroupRingModuleOfAction.mk _ W) - e, by rw [map_sub, f_ker E O, he, sub_zero], fun σ => ?_⟩
  have hb : β σ = o (σ : E.Γ) • GroupRingModuleOfAction.mk _ W - GroupRingModuleOfAction.mk _ W := GroupRingModuleOfAction.ext (by
    rw [hW σ, sub_eq_add_neg, GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_neg, GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, div_eq_mul_inv]; rfl)
  have := hβ σ
  rw [hb, map_sub, LinearMap.map_smul] at this
  rw [smul_sub, show o (σ : E.Γ) • O.κ (GroupRingModuleOfAction.mk _ W) = c σ - e + o (σ : E.Γ) • e + O.κ (GroupRingModuleOfAction.mk _ W) by
    rw [← this]; abel]
  abel
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {l : ℕ} {E : Dat l} (O : Obj E)
lemma exists_isTransferImage_global (S : Subgroup (Gal E.F)) (g : Gal E.F) : ∃ x, IsTransferImage E.p O.r S g x := by
  have ht : ∀ γ, γ ∈ S.map E.p → ∃ s, s ∈ S ∧ E.p s = γ := fun γ ⟨s, hs, e⟩ => ⟨s, hs, e⟩
  let t : E.Γ → Gal E.F := fun γ => if h : γ ∈ S.map E.p then (ht γ h).choose else 1
  exact ⟨_, t, fun γ hγ => by simp only [t, dif_pos hγ]; exact (ht γ hγ).choose_spec, rfl⟩
theorem f_globalRecSurjective : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) → ∀ x : GroupRingModuleOfAction O.aX,
    (∀ s ∈ S, o (E.p s) • x = x) → ∃ g ∈ S, IsTransferImage E.p O.r S g x := by
  intro S hS _ x hx
  obtain ⟨E', fd, hE'⟩ := ex_fld S hS
  have : NumberField E' := CharactersWithLocalConditions.nf E'
  let Δ := S.map E.p
  obtain ⟨j, rfl⟩ := f_Φ_surj O x
  have hxΔ : ∀ σ : Δ, o (σ : E.Γ) • O.Φ j = O.Φ j := fun σ => by
    obtain ⟨s, hs, e⟩ := σ.2
    rw [← e]; exact hx s hs
  obtain ⟨k, hk, hck⟩ := h1_kill O Δ (fun σ => o (σ : E.Γ) • j - j) (fun σ τ => by
      rw [Subgroup.coe_mul, map_mul, mul_smul, smul_sub]; abel)
    fun σ => by rw [map_sub, LinearMap.map_smul, hxΔ, sub_self]
  let j₀ := j - k
  have hj₀ : ∀ s ∈ S, o (E.p s) • j₀ = j₀ := fun s hs => by
    show o (E.p s) • (j - k) = j - k
    have := hck ⟨E.p s, s, hs, rfl⟩
    simp only at this
    rw [smul_sub]
    rw [show o (E.p s) • k = o (E.p s) • j - j + k by rw [this]; abel]
    abel
  have hΦ0 : O.Φ j₀ = O.Φ j := by rw [map_sub, hk, sub_zero]
  obtain ⟨a, a1, ha⟩ := desc O hE' hS j₀ hj₀
  obtain ⟨g', hg'⟩ := toAb_surj (globalArtinMap₂ E' a)
  let g : S := (eS hE').symm g'
  have eg : eS hE' g = g' := (eS hE').apply_symm_apply g'
  obtain ⟨x', hx'⟩ := exists_isTransferImage_global O S g
  have kk := key O hE' hS g x' hx' a (by rw [eg, hg'])
  have : x' = O.Φ j := by
    refine GroupRingModuleOfAction.ext ?_
    rw [kk, ← hΦ0, O.hΦ, ← phi_fp (noReal E)]
    congr 1
    exact Prod.ext rfl ha
  exact ⟨g, g.2, this ▸ hx'⟩
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
namespace PolarisedDeformation.GreenbergWilesCohomology
theorem f_globalRecSurjective {l} (E : Dat l) (O : Obj E) : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) →
    ∀ x : GroupRingModuleOfAction O.aX, (∀ s ∈ S, o (E.p s) • x = x) → ∃ g ∈ S, IsTransferImage E.p O.r S g x := ArithmeticModuleLemmas.f_globalRecSurjective O
example {l} (E : Dat l) (O : Obj E) (h : O.IsClassFieldData) : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) →
    ∀ x : GroupRingModuleOfAction O.aX, (∀ s ∈ S, o (E.p s) • x = x) → ∃ g ∈ S, IsTransferImage E.p O.r S g x := h.globalRecSurjective
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
theorem transfer_res {A C : Type} [Group A] [CommGroup C] {H : Subgroup A} [H.FiniteIndex] (ψ : A →* C)
    (g : A) : (ψ.comp H.subtype).transfer g = ψ g ^ H.index := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot, H.index_eq_sum_minimalPeriod g,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_mul, map_inv, map_pow]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
section
variable {k : Fld} [NumberField k]
def cc (w : {w : InfinitePlace k // w.IsReal}) : Gal k :=
  ⟨(ex_conj (k := k) w.1).choose, conj_mem w.2 (ex_conj (k := k) w.1).choose_spec⟩
lemma cc_spec (w : {w : InfinitePlace k // w.IsReal}) : IsConjAt k w.1 (cc w) :=
  (ex_conj (k := k) w.1).choose_spec
theorem phi_inf_gen (x) :
    globalArtinMap₂ k (x, 1) = ∏ w ∈ Finset.univ.filter fun w => (x.1 w : ℝ) < 0, toAb (cc w) := by
  have hs := globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k
  have e := idele_eq_real_mul_complex_mul_finite₂ ((x, 1) : IdeleGroup₄ k)
  rw [e, map_mul, map_mul, hs.2.2.2, mul_one, show ((1, (((x, 1) : IdeleGroup₄ k)).2) : IdeleGroup₄ k) = 1 from rfl,
    map_one, mul_one, map_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun w _ => ?_
  split_ifs with h
  · exact (hs.2.2.1 w _).2 h _ (cc_spec w)
  · exact (hs.2.2.1 w _).1 (lt_of_le_of_ne (not_lt.1 h) (Units.ne_zero _).symm)
theorem phi_onto (g : Gal k) : ∃ a, globalArtinMap₂ k a = toAb g := by
  obtain ⟨C, c1, c2⟩ := cpt_cov' (k := k)
  let xT : Finset {w : InfinitePlace k // w.IsReal} → IdeleGroup₄ k := fun T =>
    ((fun w => if w ∈ T then -1 else 1, 1), 1)
  have hxT : ∀ x, ∃ T, globalArtinMap₂ k (x, 1) = globalArtinMap₂ k (xT T) := fun x => by
    refine ⟨Finset.univ.filter fun w => (x.1 w : ℝ) < 0, ?_⟩
    rw [phi_inf_gen, show xT _ = (((xT (Finset.univ.filter fun w => (x.1 w : ℝ) < 0)).1), 1) from rfl,
      phi_inf_gen]
    congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, xT]
    split_ifs with h <;> simp [h]
  let P : Finset (Ab (Gal k)) := Finset.univ.powerset.image fun T => globalArtinMap₂ k (xT T)
  have hZ : IsCompact (globalArtinMap₂ k '' C * (P : Set (Ab (Gal k)))) :=
    (c1.image (globalArtinMap_spec₂ ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).1).mul P.finite_toSet.isCompact
  have a := dense_phi ClassFieldsTheory.classFieldTheory_of_reciprocity hZ.isClosed (fun a => by
    obtain ⟨c, hc', u, x, rfl⟩ := c2 a
    obtain ⟨T, hT⟩ := hxT x
    refine ⟨globalArtinMap₂ k c, ⟨c, hc', rfl⟩, globalArtinMap₂ k (x, 1), ?_, ?_⟩
    · rw [hT]; exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨T, Finset.mem_powerset.2 (Finset.subset_univ _), rfl⟩)
    · rw [map_mul, map_mul, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k).2.1, one_mul]) g
  obtain ⟨_, ⟨c, -, rfl⟩, p, hp, e⟩ := a
  obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  exact ⟨c * xT T, by rw [map_mul]; exact e⟩
end
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {l : ℕ} {E : Dat l} (O : Obj E) {S : Subgroup (Gal E.F)} {E' : Fld}
  (hE' : Gal E' = S.map (Gal E.F).subtype) [NumberField E'] (hS : E.p.ker ≤ S)
include hE' hS
lemma comp_c (s : Gal E.F) (hs : s ∈ S) :
    (E.p s).1.toRingHom.comp (IntermediateField.inclusion (le_K hE' hS)).toRingHom =
      (IntermediateField.inclusion (le_K hE' hS)).toRingHom := RingHom.ext fun t => Subtype.ext (by
  change (((E.p s).1 _ : E.K) : Qb) = _
  rw [E.p_val]; exact mem_Gal.1 ((mem_gal_iff_mem_subgroup hE' s).2 hs) _ t.2)
lemma smul_idele_inclusion_eq_self (a : IdeleGroup₄ E') : ∀ s ∈ S, o (E.p s) • (GroupRingModuleOfAction.mk O.aJ (io (IntermediateField.inclusion
    (le_K hE' hS)).toRingHom a).2) = GroupRingModuleOfAction.mk O.aJ (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom a).2 :=
  fun s hs => GroupRingModuleOfAction.ext (by
    rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk]
    have := O.haJ (E.p s) (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom a).2
    rw [IsPerfectModEll.ideleMap_snd, ← IsPerfectModEll.ideleMap_comp, comp_c hE' hS s hs] at this
    exact congrArg Prod.snd this)
lemma exists_subfield_unit_of_invariant (u : GroupRingModuleOfAction E.aK) (hu : ∀ s ∈ S, o (E.p s) • u = u) :
    ∃ v₀ : E'ˣ, u.val = Units.map (IntermediateField.inclusion (le_K hE' hS)).toRingHom.toMonoidHom v₀ := by
  have mem : ((u.val : E.K) : Qb) ∈ E' := mem_of_fixed fun g hg => by
    let s : Gal E.F := ⟨g, gal_intermediate_le_gal_base hE' hg⟩
    have := congrArg (fun x : GroupRingModuleOfAction E.aK => ((x.val : E.K) : Qb)) (hu s ((mem_gal_iff_mem_subgroup hE' s).1 hg))
    simp only [GroupRingModuleOfAction.val_smul] at this
    exact (E.p_val s _).symm.trans this
  have z0 : (⟨_, mem⟩ : E') ≠ 0 := fun e => u.val.ne_zero (Subtype.ext (by simpa using congrArg Subtype.val e))
  exact ⟨Units.mk0 _ z0, Units.ext (Subtype.ext rfl)⟩
omit hE' hS in
lemma idele_inclusion_snd_injective {k L : Fld} [NumberField k] [NumberField L] (c : k →+* L) {a b : IdeleGroup₄ k}
    (h : (io c a).2 = (io c b).2) : a.2 = b.2 := by
  have := idele_ext₃ (a := ((1, a.2) : IdeleGroup₄ k)) (b := (1, b.2)) rfl fun v => by
    obtain ⟨w, hw⟩ := exists_place_above₅ c v
    obtain ⟨f, hf⟩ := hw.ex
    have h1 := ideleComponent_ideleInclusion₂ hw hf a
    have h2 := ideleComponent_ideleInclusion₂ hw hf b
    have e : evI w (io c a) = evI w (io c b) := by
      change evI w (1, (io c a).2) = evI w (1, (io c b).2); rw [h]
    rw [h1, h2] at e
    exact Units.ext (f.injective (congrArg Units.val e))
  have h2 := congrArg (fun x : IdeleGroup₄ k => x.2) this
  exact h2
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {l : ℕ} {E : Dat l} (O : Obj E) {S : Subgroup (Gal E.F)} {E' : Fld}
  (hE' : Gal E' = S.map (Gal E.F).subtype) [NumberField E'] (hS : E.p.ker ≤ S)
omit [NumberField E'] in
include hE' in
theorem decomp {n : ℕ} (hn : 0 < n) (j : GroupRingModuleOfAction O.aJ) (hj0 : O.Φ j = 0) (hjS : ∀ s ∈ S, o (E.p s) • j = j) :
    ∃ u e, (∀ s ∈ S, o (E.p s) • u = u) ∧ (∀ s ∈ S, o (E.p s) • e = e) ∧ O.Φ e = 0 ∧
      j = O.κ u + n • e := by
  obtain ⟨u, e, he, hj⟩ := exists_eq_principal_add_nsmul O hn j hj0
  let Δ := S.map E.p
  have inv : ∀ σ : Δ, o (σ : E.Γ) • j = j := fun σ => by
    obtain ⟨s, hs, e⟩ := σ.2; rw [← e]; exact hjS s hs
  have hne : n • e = j - O.κ u := by rw [hj]; abel
  have hq : ∀ σ : Δ, ∃ β, O.κ β = o (σ : E.Γ) • e - e := fun σ => by
    refine exists_principal_of_nsmul_eq O hn _ (u - o (σ : E.Γ) • u) ?_ ?_
    · rw [map_sub, LinearMap.map_smul, he, smul_zero, sub_zero]
    · rw [smul_sub, smul_comm n (o (σ : E.Γ)) e, hne, smul_sub, inv σ, map_sub, LinearMap.map_smul]; abel
  choose β hβ using hq
  have hβc : ∀ σ τ, β (σ * τ) = β σ + o (σ : E.Γ) • β τ := fun σ τ => f_inj E O (by
    rw [map_add, LinearMap.map_smul, hβ, hβ, hβ, Subgroup.coe_mul, map_mul, mul_smul, smul_sub]; abel)
  let ι : Δ →* RingAut E.K := (E.res.range.subtype).comp Δ.subtype
  obtain ⟨W, hW⟩ := h90 ι (fun a b h => Subtype.ext (Subtype.ext h)) (fun σ => (β σ).val) fun σ τ => by
    rw [hβc, GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_smul]; rfl
  have hb : ∀ σ, β σ = o (σ : E.Γ) • GroupRingModuleOfAction.mk _ W - GroupRingModuleOfAction.mk _ W := fun σ => GroupRingModuleOfAction.ext (by
    rw [hW σ, sub_eq_add_neg, GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_neg, GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, div_eq_mul_inv]; rfl)
  set w := GroupRingModuleOfAction.mk E.aK W
  have he' : ∀ s ∈ S, o (E.p s) • (e - O.κ w) = e - O.κ w := fun s hs => by
    have := hβ ⟨E.p s, s, hs, rfl⟩
    rw [hb, map_sub, LinearMap.map_smul] at this
    simp only at this
    rw [smul_sub, show o (E.p s) • e = o (E.p s) • O.κ w - O.κ w + e by rw [this]; abel]; abel
  refine ⟨u + n • w, e - O.κ w, fun s hs => f_inj E O ?_, he', by rw [map_sub, f_ker E O, he, sub_zero], ?_⟩
  · have h1 : O.κ (u + n • w) = j - n • (e - O.κ w) := by rw [map_add, map_nsmul, hj]; rw [smul_sub]; abel
    rw [LinearMap.map_smul, h1, smul_sub, hjS s hs, smul_comm _ n, he' s hs]
  · rw [map_add, map_nsmul, hj, smul_sub]; abel
include hE' hS
theorem kill (b : IdeleGroup₄ E') (hΦ : globalArtinMap₂ E.K (1, (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom b).2) = 1)
    (h' : Gal E') (hh : globalArtinMap₂ E' b = toAb h') : toAb h' ^ ((Gal E.K).subgroupOf (Gal E')).index = 1 := by
  have := fi2 hE' hS
  apply ab_sep
  intro χ hχ F hF
  let χK : Gal E.K →* ℂˣ := χ.comp (Subgroup.inclusion (gal_top_le_gal_of_ker_le hE' hS))
  have hχK : HasFiniteLevel₄ χK := hχ.res _
  let χ' := χ.comp ((Gal E.K).subgroupOf (Gal E')).subtype
  have e' : ∀ (g : (Gal E.K).subgroupOf (Gal E')) (g' : Gal E.K), ((g : Gal E') : G) = g' → χ' g = χK g' :=
    fun g g' e => congrArg χ (Subtype.ext e)
  have hV := fl_transfer E.fd hχK χ' e'
  have h3 := hecke_spec hV.cont b h' hh
  rw [hecke_transfer (le_K hE' hS) (noReal E) (nrm hE') hχK χ' e' b] at h3
  obtain ⟨F', -, -, h4⟩ := hecke_lift hχK.cont
  rw [h4, ← phi_fp (noReal E)] at h3
  change (F' (globalArtinMap₂ E.K (1, (io (IntermediateField.inclusion (le_K hE' hS)).toRingHom b).2)))⁻¹ = _ at h3
  rw [hΦ, map_one, inv_one, eq_comm, inv_eq_one, transfer_res] at h3
  rw [map_pow, hF, h3, map_one]
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter ClassFieldsTheory.D
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
variable {l : ℕ} {E : Dat l}
example : IsGalois E.F Qb := inferInstance
example : CompactSpace G := inferInstance
theorem conj_form {c : G} (φ : Qb →+* ℂ) (hφ : ∀ z, φ (c z) = starRingEnd ℂ (φ z)) :
    ∃ j, ∃ h : Gal E.F, c = ((h * E.c j * h⁻¹ : Gal E.F) : G) := by
  have : IsTotallyReal E.F := E.tr.2
  set v := InfinitePlace.mk (φ.comp (algebraMap E.F Qb))
  obtain ⟨φv, hv1, hv2⟩ := E.hc v
  have rv : ∀ ψ : E.F →+* ℂ, ComplexEmbedding.IsReal ψ := fun ψ =>
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  have e1 : φ.comp (algebraMap E.F Qb) = φv.comp (algebraMap E.F Qb) := by
    have := hv1.trans rfl
    rw [InfinitePlace.mk_eq_iff, ComplexEmbedding.isReal_iff.1 (rv _), or_self] at this
    exact this.symm
  obtain ⟨σ, hσ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := E.F) φ φv e1
  have hφ' : ∀ y, φ y = φv (σ y) := fun y => by rw [← hσ]; simp
  let h : G := σ.symm.restrictScalars ℚ
  have hF : h ∈ Gal E.F := mem_Gal.2 fun x hx => by
    change σ.symm x = x
    exact (σ.symm.commutes ⟨x, hx⟩ : _)
  refine ⟨v, ⟨h, hF⟩, AlgEquiv.ext fun z => φ.injective ?_⟩
  rw [hφ, hφ', hφ']
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, AlgEquiv.mul_apply, h]
  change _ = φv (σ (σ.symm ((E.c v : G) ((σ.symm.restrictScalars ℚ)⁻¹ z))))
  rw [AlgEquiv.apply_symm_apply, hv2]
  congr 2
variable (O : Obj E)
theorem f_globalRecInjective : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) → ∀ g ∈ S,
    IsTransferImage E.p O.r S g 0 → g ∈ Subgroup.closure (CommutatorSet₃ S ∪ {n | E.p n = 1 ∧ O.r n = 0} ∪
      {x | x ∈ S ∧ ∃ j h, x = h * E.c j * h⁻¹}) := by
  intro S hS _ g hg hv
  obtain ⟨E', fd, hE'⟩ := ex_fld S hS
  have : NumberField E' := CharactersWithLocalConditions.nf E'
  set Z := Subgroup.closure (CommutatorSet₃ S ∪ {n | E.p n = 1 ∧ O.r n = 0} ∪ {x | x ∈ S ∧ ∃ j h, x = h * E.c j * h⁻¹})
  set c := (IntermediateField.inclusion (le_K hE' hS)).toRingHom
  let g₀ : S := ⟨g, hg⟩
  set g' := eS hE' g₀
  obtain ⟨a, ha⟩ := phi_onto (k := E') g'
  have kk := key O hE' hS g₀ 0 hv a ha
  have hΦa : globalArtinMap₂ E.K (1, (io c a).2) = 1 := by
    rw [← phi_fp (noReal E)] at kk; exact kk.symm
  set j := GroupRingModuleOfAction.mk O.aJ (io c a).2
  have hj0 : O.Φ j = 0 := GroupRingModuleOfAction.ext (by rw [O.hΦ]; exact hΦa)
  have := fi2 hE' hS
  set n := ((Gal E.K).subgroupOf (Gal E')).index
  have hn : 0 < n := Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero)
  obtain ⟨u, e, hu, he, hΦe, hj⟩ := decomp O hE' hn j hj0 (smul_idele_inclusion_eq_self O hE' hS a)
  obtain ⟨v₀, hv₀⟩ := exists_subfield_unit_of_invariant hE' hS u hu
  obtain ⟨b, b1, hb⟩ := desc O hE' hS e he
  have hpr : (io c (principalIdele₄ E' v₀)).2 = (principalIdele₄ E.K u.val).2 := by
    have := idele_ext₃ (a := ((1, (io c (principalIdele₄ E' v₀)).2) : IdeleGroup₄ E.K)) (b := (1, (principalIdele₄ E.K u.val).2)) rfl fun w => by
      change evI w (io c (principalIdele₄ E' v₀)) = evI w (principalIdele₄ E.K u.val)
      rw [ideleInclusion_principalIdele₂, hv₀]
    have h2 := congrArg (fun x : IdeleGroup₄ E.K => x.2) this
    exact h2
  have hjv : j.val = (principalIdele₄ E.K u.val).2 * e.val ^ n := by rw [hj, GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_nsmul, O.hκ]
  have ha2 : a.2 = (principalIdele₄ E' v₀ * b ^ n).2 := idele_inclusion_snd_injective c (by
    rw [map_mul, map_pow, Prod.snd_mul, Prod.pow_snd, hpr, hb]; exact hjv)
  have hsplit : a = ((a.1 * (principalIdele₄ E' v₀).1⁻¹, 1) : IdeleGroup₄ E') * principalIdele₄ E' v₀ * ((1, b.2) : IdeleGroup₄ E') ^ n :=
    Prod.ext (by simp) (by rw [ha2]; simp)
  obtain ⟨h', hh'⟩ := toAb_surj (globalArtinMap₂ E' (1, b.2))
  have hΦe' : globalArtinMap₂ E.K (1, e.val) = 1 := by rw [← O.hΦ, hΦe]; rfl
  have hk := kill hE' hS (1, b.2) (by rw [IsPerfectModEll.ideleMap_snd, hb]; exact hΦe') h' hh'
  have hphi : toAb g' = globalArtinMap₂ E' ((a.1 * (principalIdele₄ E' v₀).1⁻¹, 1)) := by
    rw [← ha]
    conv_lhs => rw [hsplit]
    rw [map_mul, map_mul, map_pow, (ClassFieldsTheory.classFieldTheory_of_reciprocity.gr E').2.1, hh', hk, mul_one, mul_one]
  rw [phi_inf_gen] at hphi
  let CS : Subgroup (Gal E') := Subgroup.closure (Set.range cc)
  let tA : Gal E' →* Ab (Gal E') := QuotientGroup.mk' _
  obtain ⟨C, hCS, hCe⟩ : toAb g' ∈ CS.map tA := by
    rw [hphi]
    exact Subgroup.prod_mem _ fun w _ => ⟨cc w, Subgroup.subset_closure ⟨w, rfl⟩, rfl⟩
  have hC : toAb g' = toAb C := hCe.symm
  have hcl : C⁻¹ * g' ∈ (commutator (Gal E')).topologicalClosure := toAb_eq.1 hC.symm
  have cE : CompactSpace (Gal E') := isCompact_iff_compactSpace.1 (isClosed_Gal E').isCompact
  have cK : CompactSpace (Gal E.K) := isCompact_iff_compactSpace.1 (isClosed_Gal E.K).isCompact
  have := E.fd
  let N := (Gal E.K).subgroupOf (Gal E')
  have hNn : N.Normal := ⟨fun n hn g => nrm hE' g g.2 n hn⟩
  have hNo : IsOpen (N : Set (Gal E')) := (isOpen_Gal E.K).preimage continuous_subtype_val
  have hcl2 := PolarisedDeformation.GreenbergWilesCohomology.closed (Gal E') N hNo hcl
  let ψ : Gal E' →* Gal E.F := Subgroup.inclusion (gal_intermediate_le_gal_base hE')
  have hψS : ∀ x : Gal E', ψ x ∈ S := fun x => (mem_gal_iff_mem_subgroup hE' (ψ x)).1 x.2
  have i1 : commutator (Gal E') ≤ Z.comap ψ := Subgroup.commutator_le.2 fun a _ b _ => by
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.subset_closure (Or.inl (Or.inl ⟨ψ a, hψS a, ψ b, hψS b, commutatorElement_def _ _⟩))
  let ι : Gal E.K →* Gal E' := Subgroup.inclusion (gal_top_le_gal_of_ker_le hE' hS)
  let M' := ((commutator (Gal E.K)).topologicalClosure).map ι
  have hM'c : IsClosed (M' : Set (Gal E')) := by
    rw [Subgroup.coe_map]
    exact (Continuous.isClosedMap (continuous_subtype_val.subtype_mk _)) _
      (Subgroup.isClosed_topologicalClosure _)
  have i2 : ⁅N, N⁆ ≤ M' := Subgroup.commutator_le.2 fun a ha b hb =>
    ⟨_, Subgroup.le_topologicalClosure _ (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top (⟨a, ha⟩ : Gal E.K)) (Subgroup.mem_top (⟨b, hb⟩ : Gal E.K))), by
        ext; simp [commutatorElement_def, ι]⟩
  have i3 : ⁅N, N⁆.topologicalClosure ≤ M' := Subgroup.topologicalClosure_minimal _ i2 hM'c
  have i4 : M' ≤ Z.comap ψ := by
    rintro _ ⟨k, hk, rfl⟩
    apply Subgroup.subset_closure
    refine Or.inl (Or.inr ⟨E.p_one.2 k.2, ?_⟩)
    rw [IsPerfectModEll.r_of O (ψ (ι k)) k.2]
    show GroupRingModuleOfAction.mk _ (toAb k) = 0
    have hk1 : toAb k = 1 := (QuotientGroup.eq_one_iff k).2 hk
    rw [hk1]; rfl
  have i5 : C ∈ Z.comap ψ := (Subgroup.closure_le _).2 (fun x hx => by
    obtain ⟨w, rfl⟩ := hx
    apply Subgroup.subset_closure
    refine Or.inr ⟨hψS _, ?_⟩
    obtain ⟨φ, -, hφ⟩ := cc_spec w
    obtain ⟨jj, hh, e⟩ := conj_form (E := E) φ hφ
    exact ⟨jj, hh, Subtype.ext e⟩) hCS
  have h1 : C⁻¹ * g' ∈ Z.comap ψ := (sup_le i1 (i3.trans i4)) hcl2
  have h2 := (Z.comap ψ).mul_mem i5 h1
  rw [mul_inv_cancel_left] at h2
  exact h2
end PolarisedDeformation.GreenbergWilesCohomology.ArithmeticModuleLemmas
namespace PolarisedDeformation.GreenbergWilesCohomology
theorem f_globalRecInjective {l} (E : Dat l) (O : Obj E) : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) →
    ∀ g ∈ S, IsTransferImage E.p O.r S g 0 → g ∈ Subgroup.closure (CommutatorSet₃ S ∪ {n | E.p n = 1 ∧ O.r n = 0} ∪
      {x | x ∈ S ∧ ∃ j h, x = h * E.c j * h⁻¹}) := ArithmeticModuleLemmas.f_globalRecInjective O
example {l} (E : Dat l) (O : Obj E) (h : O.IsClassFieldData) : ∀ S : Subgroup (Gal E.F), E.p.ker ≤ S → IsPGroup l (S.map E.p) →
    ∀ g ∈ S, IsTransferImage E.p O.r S g 0 → g ∈ Subgroup.closure (CommutatorSet₃ S ∪ {n | E.p n = 1 ∧ O.r n = 0} ∪
      {x | x ∈ S ∧ ∃ j h, x = h * E.c j * h⁻¹}) := h.globalRecInjective
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l}

theorem loc_key {w : ClassFieldsTheory.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) (S : Subgroup E.Γ)
    (hS : S ≤ MulAction.stabilizer E.Γ w) :
    ∃ au : E.Γ → FinitePlaceCompletion w →+* FinitePlaceCompletion w, (∀ σ ∈ S, Ex σ.1.toRingHom (au σ)) ∧
    (∀ c ∈ CompletionUnits w, (∀ σ ∈ S, un (au σ) c = c) →
      ∃ b ∈ CompletionUnits w, c = ∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) b) ∧
    (∀ c ∈ CompletionUnits w, ∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) c = 1 →
      c ∈ Subgroup.closure {z | ∃ σ ∈ S, ∃ b ∈ CompletionUnits w, z = un (au σ) b / b}) := by
  let x := xs S w
  let y := ptV E.K w
  have le := fixedFieldPoint_le_placePoint S w
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext x y le).exists
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := ClassFieldsTheory.locGal x y le (fixedFieldPoint_conj_mem_decomposition₃ S w) f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  let au : E.Γ → FinitePlaceCompletion w →+* FinitePlaceCompletion w := fun σ =>
    if h : σ • w = w then (place_over_self_of_smul_eq h).ex.choose else RingHom.id _
  have auxiliaryRing_ex : ∀ σ ∈ S, Ex σ.1.toRingHom (au σ) := fun σ hσ => by
    have h : σ • w = w := hS hσ
    simp only [au, dif_pos h]; exact (place_over_self_of_smul_eq h).ex.choose_spec
  have dF : ∀ d : x.D, (d : G) ∈ Gal E.F := fun d => ((mem_fixedFieldPoint_decomposition_iff₂ S w).1 d.2).2.1
  have dS : ∀ d : x.D, E.p ⟨d, dF d⟩ ∈ S := fun d => mem_subgroupPreimageInGalois_iff.1 ((mem_fixedFieldPoint_decomposition_iff₂ S w).1 d.2).2
  have L6 : ∀ d : x.D, (r d).toAlgHom.toRingHom = au (E.p ⟨d, dF d⟩) := fun d =>
    Ex.uniq ⟨cont_iso (E := E) _ (rv d), fun a => rc d a _ (E.p_val ⟨d, dF d⟩ a)⟩ (auxiliaryRing_ex _ (dS d))
  have exd : ∀ σ : S, ∃ d : x.D, E.p ⟨d, dF d⟩ = σ := fun σ => by
    obtain ⟨d, hd, e⟩ := exists_fixedFieldPoint_decomposition_lift S hS σ.2
    exact ⟨⟨d, hd⟩, e⟩
  let φ : S → (y.K ≃ₐ[x.K] y.K) := fun σ => r (exd σ).choose
  have φau : ∀ σ : S, (φ σ).toAlgHom.toRingHom = au σ := fun σ =>
    (L6 _).trans (congrArg au (exd σ).choose_spec)
  have au_inj : ∀ σ τ : S, au σ = au τ → σ = τ := fun σ τ h => Subtype.ext (Subtype.ext
    (RingEquiv.ext fun a => (algebraMap E.K (FinitePlaceCompletion w)).injective (by
      have h1 := (auxiliaryRing_ex σ σ.2).2 a
      have h2 := (auxiliaryRing_ex τ τ.2).2 a
      rw [h] at h1
      exact h1.symm.trans h2)))
  have φ_bij : Function.Bijective φ := ⟨fun σ τ h => au_inj σ τ ((φau σ).symm.trans
    ((congrArg (fun t : y.K ≃ₐ[x.K] y.K => t.toAlgHom.toRingHom) h).trans (φau τ))), fun τ => by
      obtain ⟨d, rfl⟩ := rs τ
      refine ⟨⟨_, dS d⟩, AlgEquiv.ext fun b => ?_⟩
      exact DFunLike.congr_fun ((φau ⟨_, dS d⟩).trans (L6 d).symm) b⟩
  have hprod : ∀ b : (FinitePlaceCompletion w)ˣ, ∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) b =
      ∏ τ : (y.K ≃ₐ[x.K] y.K), un τ.toAlgHom.toRingHom b := fun b => by
    rw [Finset.prod_subtype (Finset.univ.filter (· ∈ S)) (p := (· ∈ S)) (by simp)]
    rw [← φ_bij.prod_comp (fun τ : (y.K ≃ₐ[x.K] y.K) => un τ.toAlgHom.toRingHom b)]
    exact Finset.prod_congr rfl fun σ _ => (congrArg (fun q => un q b) (φau σ)).symm
  have iso : ∀ (τ : y.K ≃ₐ[x.K] y.K) b, Valued.v (τ b) = Valued.v b := fun τ b => by
    obtain ⟨d, rfl⟩ := rs τ; exact rv d b
  have ov : PlaceLiesOverAlong₂ (inc le.1) x.v y.v := liesOver_of_smul_eq (inc le.1) 1 (fun a => rfl) (by rw [one_smul]; rfl)
  have A' : ∀ c ∈ CompletionUnits w, (∀ τ : (y.K ≃ₐ[x.K] y.K), τ c.val = c.val) →
      ∃ b ∈ CompletionUnits w, c = ∏ τ : (y.K ≃ₐ[x.K] y.K), un τ.toAlgHom.toRingHom b := fun c hc hfix => by
    obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := x.K) (E := y.K) c.val).2 hfix
    have z0 : z ≠ 0 := by
      rintro rfl; rw [map_zero] at hz; exact c.ne_zero hz.symm
    obtain ⟨e0, he0, hv⟩ := e.val ov
    have hzv : Units.mk0 z z0 ∈ CompletionUnits x.v := mem_completionUnits_iff_valued.2 (withZero_eq_one_of_pow_eq_one he0 (by
      rw [Units.val_mk0, ← hv]; change Valued.v (algebraMap x.K y.K z) = 1; rw [hz]; exact mem_completionUnits_iff_valued.1 hc))
    obtain ⟨b, hb⟩ := ClassFieldsTheory.locUnr ClassFieldsTheory.herbrandQuotientProperties_holds x y le (fixedFieldPoint_inertia_le_decomposition₂ S hw) _ hzv
    rw [localNorm_eq₂ le.1 e, Units.val_mk0] at hb
    have hc' : c.val = ∏ τ : (y.K ≃ₐ[x.K] y.K), τ (b : y.K) := by
      rw [← hz, hb, Algebra.norm_eq_prod_automorphisms]
    have hbv : Valued.v b.val ^ Fintype.card (y.K ≃ₐ[x.K] y.K) = 1 := by
      have h2 : Valued.v (∏ τ : (y.K ≃ₐ[x.K] y.K), τ b.val) =
          ∏ τ : (y.K ≃ₐ[x.K] y.K), Valued.v (τ b.val) := map_prod _ _ _
      simp only [iso, Finset.prod_const, Finset.card_univ] at h2
      have h3 : Valued.v (∏ τ : (y.K ≃ₐ[x.K] y.K), τ b.val) = 1 := by
        rw [← hc']; exact mem_completionUnits_iff_valued.1 hc
      exact h2.symm.trans h3
    refine ⟨b, mem_completionUnits_iff_valued.2 (withZero_eq_one_of_pow_eq_one Fintype.card_ne_zero hbv), Units.ext ?_⟩
    rw [hc', Units.coe_prod]
    rfl
  refine ⟨au, auxiliaryRing_ex, fun c hc hfix => ?_, fun c hc hn => ?_⟩
  · obtain ⟨b, hb, e1⟩ := A' c hc fun τ => by
      obtain ⟨σ, rfl⟩ := φ_bij.2 τ
      have := congrArg Units.val (hfix σ σ.2)
      rw [← φau σ] at this
      exact this
    exact ⟨b, hb, e1.trans (hprod b).symm⟩
  · obtain ⟨s, hs, hcy⟩ := ClassFieldsTheory.Loc.unr_cyc le (fixedFieldPoint_inertia_le_decomposition₂ S hw)
    let σ0 := r ⟨s, hs⟩
    have hσ0 : ∀ τ, τ ∈ Subgroup.zpowers σ0 := fun τ => by
      obtain ⟨g, rfl⟩ := rs τ
      obtain ⟨n, hn⟩ := hcy g g.2
      have := (rk (((⟨s, hs⟩ : x.D) ^ n)⁻¹ * g)).2 (by simpa using hn)
      rw [map_mul, map_inv, inv_mul_eq_one, map_zpow] at this
      exact ⟨n, this⟩
    have h1 := ClassFieldsTheory.Loc.herbrandQuotient_localUnits_eq_one₂ (v := x.v) (w := y.v) ClassFieldsTheory.herbrandQuotientProperties_holds iso hσ0
    have h0 : (ClassFieldsTheory.Loc.ff (ClassFieldsTheory.Loc.aO iso) σ0).ker ≤ (ClassFieldsTheory.Loc.gg (ClassFieldsTheory.Loc.aO iso)).range := fun c hc => by
      change ClassFieldsTheory.Loc.ff (ClassFieldsTheory.Loc.aO iso) σ0 c = 1 at hc
      rw [ClassFieldsTheory.Loc.coboundaryHom_apply, div_eq_one] at hc
      have fx : σ0 c.1.val = c.1.val := congrArg (fun t : CompletionUnits y.v => t.1.val) hc
      let St : Subgroup (y.K ≃ₐ[x.K] y.K) := MulAction.stabilizer _ (c.1.val : y.K)
      have hst : σ0 ∈ St := fx
      obtain ⟨b, hb, e1⟩ := A' c.1 c.2 fun τ => (Subgroup.zpowers_le.2 hst) (hσ0 τ)
      refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
      rw [ClassFieldsTheory.Loc.groupNormHom_apply₂, SubmonoidClass.coe_finsetProd]
      exact e1.symm
    rw [ClassFieldsTheory.Loc.hq, Subgroup.relIndex_eq_one.2 h0, Nat.cast_one, one_div, inv_eq_one, Nat.cast_eq_one,
      Subgroup.relIndex_eq_one] at h1
    have hk : (⟨c, hc⟩ : CompletionUnits w) ∈ (ClassFieldsTheory.Loc.gg (ClassFieldsTheory.Loc.aO iso)).ker := by
      change ClassFieldsTheory.Loc.gg (ClassFieldsTheory.Loc.aO iso) ⟨c, hc⟩ = 1
      rw [ClassFieldsTheory.Loc.groupNormHom_apply₂]
      refine Subtype.ext ?_
      rw [SubmonoidClass.coe_finsetProd, OneMemClass.coe_one]
      exact (hprod c).symm.trans hn
    obtain ⟨b, hb⟩ := h1 hk
    rw [ClassFieldsTheory.Loc.coboundaryHom_apply] at hb
    refine Subgroup.subset_closure ⟨_, dS ⟨s, hs⟩, b.1, b.2, ?_⟩
    rw [← L6]
    exact (congrArg Subtype.val hb).symm
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l} (O : Obj E)

def atPlace₃ (w : ClassFieldsTheory.Pl E.K) (c : (FinitePlaceCompletion w)ˣ) : GroupRingModuleOfAction O.aJ := GroupRingModuleOfAction.mk _ (atI w c).2

theorem ideleComponent_ideleAtPlace (w : ClassFieldsTheory.Pl E.K) (c : (FinitePlaceCompletion w)ˣ) : evI w (1, (atPlace₃ O w c).val) = c := by
  rw [atPlace₃, GroupRingModuleOfAction.val_mk, one_at]; exact (isLocalIdeleAtFinitePlace_localIdele _ _).self

theorem ideleComponent_ideleAtPlace_of_ne {w u : ClassFieldsTheory.Pl E.K} (h : u ≠ w) (c : (FinitePlaceCompletion w)ˣ) : evI u (1, (atPlace₃ O w c).val) = 1 := by
  rw [atPlace₃, GroupRingModuleOfAction.val_mk, one_at]; exact (isLocalIdeleAtFinitePlace_localIdele _ _).ne h

theorem ideleAtPlace_mul (w : ClassFieldsTheory.Pl E.K) (c d : (FinitePlaceCompletion w)ˣ) : atPlace₃ O w (c * d) = atPlace₃ O w c + atPlace₃ O w d :=
  GroupRingModuleOfAction.ext (by rw [atPlace₃, atPlace₃, atPlace₃, GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, map_mul]; rfl)

theorem atPlace_one (w : ClassFieldsTheory.Pl E.K) : atPlace₃ O w 1 = 0 :=
  GroupRingModuleOfAction.ext (by rw [atPlace₃, GroupRingModuleOfAction.val_mk, map_one]; rfl)

theorem ideleAtPlace_inv (w : ClassFieldsTheory.Pl E.K) (c : (FinitePlaceCompletion w)ˣ) : atPlace₃ O w c⁻¹ = -atPlace₃ O w c :=
  GroupRingModuleOfAction.ext (by rw [atPlace₃, atPlace₃, GroupRingModuleOfAction.val_neg, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, map_inv]; rfl)

theorem ideleAtPlace_div (w : ClassFieldsTheory.Pl E.K) (c d : (FinitePlaceCompletion w)ˣ) : atPlace₃ O w (c / d) = atPlace₃ O w c - atPlace₃ O w d := by
  rw [div_eq_mul_inv, ideleAtPlace_mul, ideleAtPlace_inv, sub_eq_add_neg]

theorem ideleAtPlace_injective (w : ClassFieldsTheory.Pl E.K) {c d : (FinitePlaceCompletion w)ˣ} (h : atPlace₃ O w c = atPlace₃ O w d) : c = d := by
  rw [← ideleComponent_ideleAtPlace O w c, ← ideleComponent_ideleAtPlace O w d, h]

theorem ideleAtPlace_prod (w : ClassFieldsTheory.Pl E.K) (s : Finset E.Γ) (f : E.Γ → (FinitePlaceCompletion w)ˣ) :
    atPlace₃ O w (∏ i ∈ s, f i) = ∑ i ∈ s, atPlace₃ O w (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, atPlace_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ideleAtPlace_mul, ih]

theorem proj_ideleAtPlace (w : ClassFieldsTheory.Pl E.K) (c : (FinitePlaceCompletion w)ˣ) : O.pr w (atPlace₃ O w c) = atPlace₃ O w c :=
  idele_ext₅ O fun u => by
    by_cases h : u = w
    · subst h; rw [ideleComponent_proj]
    · rw [ideleComponent_proj_of_ne O h, ideleComponent_ideleAtPlace_of_ne O h]

theorem atPlace_mem_U {w : ClassFieldsTheory.Pl E.K} (hw : ∀ i (γ : E.Γ), γ • E.y i ≠ w) {c : (FinitePlaceCompletion w)ˣ} (hc : c ∈ CompletionUnits w) :
    atPlace₃ O w c ∈ O.U := (O.hU _).2 fun u _ => by
  by_cases h : u = w
  · subst h; rw [ideleComponent_ideleAtPlace]; exact hc
  · rw [ideleComponent_ideleAtPlace_of_ne O h]; exact one_mem _

theorem eq_ideleAtPlace_of_proj_eq {w : ClassFieldsTheory.Pl E.K} {a : GroupRingModuleOfAction O.aJ} (h : O.pr w a = a) : a = atPlace₃ O w (evI w (1, a.val)) :=
  h.symm.trans (GroupRingModuleOfAction.ext (O.hpr w a))

theorem smul_ideleAtPlace_of_smul_eq {w : ClassFieldsTheory.Pl E.K} {σ : E.Γ} (hσ : σ • w = w) {f : FinitePlaceCompletion w →+* FinitePlaceCompletion w}
    (hf : Ex σ.1.toRingHom f) (c : (FinitePlaceCompletion w)ˣ) : o σ • atPlace₃ O w c = atPlace₃ O w (un f c) :=
  GroupRingModuleOfAction.ext (by rw [atPlace₃, atPlace₃, GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk]; exact aJ_atI O σ (place_over_self_of_smul_eq hσ) hf c)
end IsPerfectModEll

open IsPerfectModEll
variable {l : ℕ}

theorem f_unr (E : Dat l) (O : Obj E) : ∀ w, (∀ i (γ : E.Γ), γ • E.y i ≠ w) →
    ∀ S ≤ MulAction.stabilizer E.Γ w,
    (∀ a ∈ O.U, O.pr w a = a → (∀ g ∈ S, o g • a = a) → ∃ b ∈ O.U, O.pr w b = b ∧ a = GroupRingNormElement₂ S • b) ∧
    ∀ a ∈ O.U, O.pr w a = a → GroupRingNormElement₂ S • a = 0 →
      a ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b ∈ O.U, O.pr w b = b ∧ x = o g • b - b} := by
  intro w hw S hS
  obtain ⟨au, hau, hA, hB⟩ := loc_key hw S hS
  have hcU : ∀ a ∈ O.U, evI w (1, a.val) ∈ CompletionUnits w := fun a ha => (O.hU a).1 ha w hw
  have nm : ∀ c : (FinitePlaceCompletion w)ˣ, GroupRingNormElement₂ S • atPlace₃ O w c = atPlace₃ O w (∏ σ ∈ Finset.univ.filter (· ∈ S), un (au σ) c) :=
    fun c => by
      rw [ideleAtPlace_prod, GroupRingNormElement₂, Finset.sum_smul]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hσ' : σ ∈ S := (Finset.mem_filter.1 hσ).2
      exact smul_ideleAtPlace_of_smul_eq O (hS hσ') (hau σ hσ') c
  refine ⟨fun a ha hp hinv => ?_, fun a ha hp hn => ?_⟩
  · set c := evI w (1, a.val)
    have ea := eq_ideleAtPlace_of_proj_eq O hp
    obtain ⟨b, hb, e1⟩ := hA c (hcU a ha) fun σ hσ => by
      have := hinv σ hσ
      rw [ea, smul_ideleAtPlace_of_smul_eq O (hS hσ) (hau σ hσ)] at this
      exact ideleAtPlace_injective O w this
    refine ⟨atPlace₃ O w b, atPlace_mem_U O hw hb, proj_ideleAtPlace O w b, ?_⟩
    rw [nm, ← e1]; exact ea
  · set c := evI w (1, a.val)
    have ea := eq_ideleAtPlace_of_proj_eq O hp
    rw [ea, nm, ← atPlace_one O w] at hn
    have hc := hB c (hcU a ha) (ideleAtPlace_injective O w hn)
    rw [ea]
    refine Subgroup.closure_induction (p := fun z _ => atPlace₃ O w z ∈ AddSubgroup.closure
      {x | ∃ g ∈ S, ∃ b ∈ O.U, O.pr w b = b ∧ x = o g • b - b}) ?_ ?_ ?_ ?_ hc
    · rintro z ⟨σ, hσ, b, hb, rfl⟩
      refine AddSubgroup.subset_closure ⟨σ, hσ, atPlace₃ O w b, atPlace_mem_U O hw hb, proj_ideleAtPlace O w b, ?_⟩
      rw [ideleAtPlace_div, smul_ideleAtPlace_of_smul_eq O (hS hσ) (hau σ hσ)]
    · rw [atPlace_one]; exact zero_mem _
    · intro x y _ _ hx hy
      rw [ideleAtPlace_mul]; exact add_mem hx hy
    · intro x _ hx
      rw [ideleAtPlace_inv]; exact neg_mem hx

section test
variable (E : Dat l) (O : Obj E) (h : O.IsClassFieldData)
example : ∀ w, (∀ i (γ : E.Γ), γ • E.y i ≠ w) → ∀ S ≤ MulAction.stabilizer E.Γ w,
    (∀ a ∈ O.U, O.pr w a = a → (∀ g ∈ S, o g • a = a) → ∃ b ∈ O.U, O.pr w b = b ∧ a = GroupRingNormElement₂ S • b) ∧
    ∀ a ∈ O.U, O.pr w a = a → GroupRingNormElement₂ S • a = 0 →
      a ∈ AddSubgroup.closure {x | ∃ g ∈ S, ∃ b ∈ O.U, O.pr w b = b ∧ x = o g • b - b} := h.unr
end test
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll

section tr
variable {G₁ G₂ A : Type} [Group G₁] [Group G₂] [CommGroup A]

def ext1 {H : Subgroup G₁} (χ : H →* A) (x : G₁) : A := if h : x ∈ H then χ ⟨x, h⟩ else 1

theorem ext1_of {H : Subgroup G₁} (χ : H →* A) {x : G₁} (h : x ∈ H) : ext1 χ x = χ ⟨x, h⟩ := dif_pos h

theorem tr_formula {H : Subgroup G₁} [H.FiniteIndex] (χ : H →* A) (f : G₁ ⧸ H → G₁)
    (hf : ∀ q, (f q : G₁ ⧸ H) = q) (g : G₁) :
    χ.transfer g = (let _ := H.fintypeQuotientOfFiniteIndex;
      ∏ q : G₁ ⧸ H, ext1 χ ((f q)⁻¹ * (g * f (g⁻¹ • q)))) := by
  let Tr : H.LeftTransversal := ⟨Set.range f, Subgroup.isComplement_range_left hf⟩
  have key : ∀ q, (Tr.2.leftQuotientEquiv q : G₁) = f q := fun q =>
    Subgroup.IsComplement.leftQuotientEquiv_apply hf q
  rw [MonoidHom.transfer_def χ Tr g]
  simp only [Subgroup.leftTransversals.diff]
  refine Finset.prod_congr rfl fun q _ => ?_
  have e : ((Tr.2.leftQuotientEquiv q : G₁)⁻¹ * ((g • Tr).2.leftQuotientEquiv q : G₁)) =
      (f q)⁻¹ * (g * f (g⁻¹ • q)) := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, key, key]; rfl
  have : ∀ (x y : G₁) (hx : x ∈ H), x = y → χ ⟨x, hx⟩ = ext1 χ y := by
    rintro x y hx rfl; exact (ext1_of χ hx).symm
  exact this _ _ _ e

theorem transfer_iso (e : G₁ ≃* G₂) {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} [H₁.FiniteIndex]
    [H₂.FiniteIndex] (hH : ∀ g, g ∈ H₁ ↔ e g ∈ H₂) (χ₁ : H₁ →* A) (χ₂ : H₂ →* A)
    (hχ : ∀ (h : H₁) (h' : H₂), (h' : G₂) = e h → χ₁ h = χ₂ h') (g : G₁) :
    χ₂.transfer (e g) = χ₁.transfer g := by
  have hr : ∀ a b : G₁, (QuotientGroup.leftRel H₁) a b ↔ (QuotientGroup.leftRel H₂) (e a) (e b) :=
    fun a b => by
      rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, hH, map_mul, map_inv]
  let qe : G₁ ⧸ H₁ ≃ G₂ ⧸ H₂ := Quotient.congr e.toEquiv hr
  have qe_mk : ∀ a : G₁, qe (a : G₁ ⧸ H₁) = (e a : G₂ ⧸ H₂) := fun a => rfl
  have qe_smul_eq_map_smul : ∀ (a : G₁) q, qe (a • q) = e a • qe q := fun a q => by
    induction q using QuotientGroup.induction_on with
    | H b =>
      show qe ((a * b : G₁) : G₁ ⧸ H₁) = _
      rw [qe_mk, qe_mk, map_mul]; rfl
  let f₁ : G₁ ⧸ H₁ → G₁ := fun q => q.out
  have hf₁ : ∀ q, (f₁ q : G₁ ⧸ H₁) = q := fun q => q.out_eq'
  let f₂ : G₂ ⧸ H₂ → G₂ := fun q => e (f₁ (qe.symm q))
  have hf₂ : ∀ q, (f₂ q : G₂ ⧸ H₂) = q := fun q => by
    rw [← qe_mk, hf₁, Equiv.apply_symm_apply]
  have hext : ∀ x : G₁, ext1 χ₂ (e x) = ext1 χ₁ x := fun x => by
    by_cases hx : x ∈ H₁
    · rw [ext1_of χ₁ hx, ext1_of χ₂ ((hH x).1 hx)]
      exact (hχ _ _ rfl).symm
    · rw [ext1, ext1, dif_neg hx, dif_neg fun h => hx ((hH x).2 h)]
  rw [tr_formula χ₂ f₂ hf₂, tr_formula χ₁ f₁ hf₁]
  let _ := H₁.fintypeQuotientOfFiniteIndex
  let _ := H₂.fintypeQuotientOfFiniteIndex
  simp only []
  refine Fintype.prod_equiv qe.symm _ _ fun q => ?_
  obtain ⟨q₁, rfl⟩ := qe.surjective q
  have h1 : (e g)⁻¹ • qe q₁ = qe (g⁻¹ • q₁) := by rw [qe_smul_eq_map_smul, map_inv]
  simp only [f₂, h1, Equiv.symm_apply_apply]
  rw [← map_inv, ← map_mul, ← map_mul, hext]

theorem transfer_map {B : Type} [CommGroup B] {H : Subgroup G₁} [H.FiniteIndex] (χ : H →* A)
    (ψ : A →* B) (g : G₁) : (ψ.comp χ).transfer g = ψ (χ.transfer g) := by
  have hf : ∀ q : G₁ ⧸ H, ((q.out : G₁) : G₁ ⧸ H) = q := fun q => q.out_eq'
  rw [tr_formula _ _ hf, tr_formula _ _ hf]
  simp only []
  rw [map_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  unfold ext1
  split_ifs
  · rfl
  · exact (map_one ψ).symm
end tr

theorem eq_one_of_forall_continuous_character {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)} {a : (FinitePlaceCompletion v)ˣ}
    (h : ∀ χ : (FinitePlaceCompletion v)ˣ →* ℂˣ, Continuous χ → χ a = 1) : a = 1 := by
  by_contra ha
  by_cases hod : od a = 0
  · have hv : Valued.v ((a : FinitePlaceCompletion v) - 1) ≠ 0 := by
      rw [Valuation.ne_zero_iff, sub_ne_zero]; exact fun e => ha (Units.ext e)
    obtain ⟨π, hπ⟩ := ex_pi v
    obtain ⟨L, hL⟩ : ∃ L : ℤ, Valued.v ((a : FinitePlaceCompletion v) - 1) = WithZero.exp L := ⟨_, (WithZero.exp_log hv).symm⟩
    let V : Subgroup (FinitePlaceCompletion v)ˣ := PrincipalUnits₅ v (L - 1) ⊔ Subgroup.zpowers π
    have hV : IsOpen (V : Set (FinitePlaceCompletion v)ˣ) := Subgroup.isOpen_mono le_sup_left (isOpen_principalUnits₃ v _)
    have hπV : π ∈ V := (le_sup_right : Subgroup.zpowers π ≤ V) (Subgroup.mem_zpowers π)
    have := finiteIndex_of_isOpen_of_uniformizer_mem₂ hV hπ hπV
    have aV : a ∉ V := fun m => by
      obtain ⟨u, hu, z, hz, e⟩ := Subgroup.mem_sup.1 m
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have hu0 : od u = 0 := completion_ord_eq_iff.2 (by rw [neg_zero, WithZero.exp_zero]; exact hu.1)
      have hk : k = 0 := by
        have h3 := congrArg od e
        rw [completion_ord_mul, hu0, completion_ord_zpow, hπ, hod] at h3
        linarith
      subst hk
      rw [zpow_zero, mul_one] at e
      subst e
      have h2 := hu.2
      rw [hL, WithZero.exp_le_exp] at h2
      omega
    have : Finite ((FinitePlaceCompletion v)ˣ ⧸ V) := Subgroup.finite_quotient_of_finiteIndex
    obtain ⟨c, hc⟩ := ClassFieldsTheory.R.sep (a := (QuotientGroup.mk a : (FinitePlaceCompletion v)ˣ ⧸ V))
      (fun e => aV ((QuotientGroup.eq_one_iff a).1 e))
    refine hc (h (c.comp (QuotientGroup.mk' V)) (cont_of_ker _ (hV.mem_nhds V.one_mem) fun z hz => ?_))
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz, map_one]
  · let χ : (FinitePlaceCompletion v)ˣ →* ℂˣ := (zpowersHom ℂˣ (Units.mk0 (2 : ℂ) two_ne_zero)).comp (ClassFieldsTheory.Loc.odH v)
    have hχ : ∀ z, (χ z : ℂ) = 2 ^ od z := fun z => by
      show ((Units.mk0 (2 : ℂ) two_ne_zero ^ od z : ℂˣ) : ℂ) = _
      rw [Units.val_zpow_eq_zpow_val, Units.val_mk0]
    have := h χ (cont_of_ker _ ((isOpen_completionUnits v).mem_nhds (one_mem _)) fun z hz => Units.ext (by
      rw [hχ, mem_completionUnits_iff_ord.1 hz, zpow_zero, Units.val_one]))
    have e := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) this
    simp only [hχ, Units.val_one, NormOneClass.norm_one, norm_zpow, Complex.norm_two] at e
    exact hod (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) (e.trans (zpow_zero (2 : ℝ)).symm))

theorem isTransferImage_ex {Γ H J : Type} [Group Γ] [Group H] [Fintype Γ] [AddCommGroup J] (p : H →* Γ)
    (r : H → J) (S : Subgroup H) (g : H) : ∃ x, IsTransferImage p r S g x := by
  let t : Γ → H := fun γ => if h : γ ∈ S.map p then (Subgroup.mem_map.1 h).choose else 1
  refine ⟨_, t, fun γ hγ => ?_, rfl⟩
  simp only [t, dif_pos hγ]
  exact (Subgroup.mem_map.1 hγ).choose_spec
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll

theorem transfer_one {G₁ A : Type} [Group G₁] [CommGroup A] {H : Subgroup G₁} [H.FiniteIndex]
    (g : G₁) : (1 : H →* A).transfer g = 1 := by
  have := transfer_map (1 : H →* A) (1 : A →* A) g
  rw [MonoidHom.one_apply] at this
  rw [← this]; rfl

theorem hV : ClassFieldsTheory.T.GlobalTransferIdeles := ClassFieldsTheory.globVer ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.wa ClassFieldsTheory.openSub

theorem loc_tr (x y : Pt) (le : x.IsLocalExtension y) (hle : y.W ≤ x.W) (g : x.W) {f : x.K →+* y.K}
    (hf : x.IsExt y f) :
    haveI := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex le
    ((weilReciprocityMap y).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom).transfer g = un f (weilReciprocityMap x g) := by
  haveI := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex le
  let recY : y.W.subgroupOf x.W →* y.Kˣ := (weilReciprocityMap y).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
  let b : y.Kˣ := un f (weilReciprocityMap x g)
  have hUp : ClassFieldsTheory.Up x y (weilReciprocityMap x g) b := fun f' hf' => by
    rw [(WeilDeligneTheory.F.ext x y le).unique hf' hf]; rfl
  obtain ⟨c, c0, Hc⟩ := ClassFieldsTheory.D.exists_det_induced_local_eq_mul ClassFieldsTheory.classFieldTheory_of_reciprocity hV le g
  obtain ⟨c', c0', Hc'⟩ := ClassFieldsTheory.D.eig_ind x.W y.W g
  have comp : ∀ χ : y.Kˣ →* ℂˣ, ∀ (h : y.W.subgroupOf x.W) (h' : y.W), ((h : x.W) : G) = h' →
      (χ.comp recY) h = (χ.comp (weilReciprocityMap y)) h' := fun χ h h' e => by
    simp only [MonoidHom.comp_apply, recY]
    congr 2
    exact Subtype.ext e
  have cc : c = c' := by
    have e1 := Hc 1 (continuous_const : Continuous fun _ : y.Kˣ => (1 : ℂˣ)) b hUp
    have e2 := Hc' ((1 : y.Kˣ →* ℂˣ).comp (weilReciprocityMap y)) ((1 : y.Kˣ →* ℂˣ).comp recY) (comp 1)
    have := ClassFieldsTheory.D.Eig.uniq e1 (e2.congr fun n => rfl)
    rw [MonoidHom.one_comp, transfer_one] at this
    simpa using this
  refine mul_inv_eq_one.1 (eq_one_of_forall_continuous_character fun χ hχ => ?_)
  rw [map_mul, map_inv, mul_inv_eq_one, ← transfer_map]
  have e3 := Hc χ hχ b hUp
  have e4 := Hc' (χ.comp (weilReciprocityMap y)) (χ.comp recY) (comp χ)
  have := ClassFieldsTheory.D.Eig.uniq e3 (e4.congr fun n => rfl)
  rw [← cc] at this
  exact Units.ext (mul_right_cancel₀ c0 this).symm
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l}

theorem base_le_subgroupFixedField₂ (S : Subgroup E.Γ) : E.F ≤ SubgroupFixedField₃ S := fun a ha =>
  (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => mem_Gal.1 hg.1 a ha

def xS (P : E.T) (S : Subgroup (Gal E.F)) : Pt :=
  ptP (SubgroupFixedField₃ (S.map E.p)) (finiteDimensional_subgroupFixedField₂ _) P.1 (E.reps.1 P.1 P.2)

theorem subgroupLocalPoint_le_top_point (P : E.T) (S : Subgroup (Gal E.F)) : (xS P S).IsLocalExtension (E.x P) := ⟨subgroupFixedField_le₂ _, rfl⟩
theorem base_point_le_subgroupLocalPoint (P : E.T) (S : Subgroup (Gal E.F)) : (xF E P).IsLocalExtension (xS P S) := ⟨base_le_subgroupFixedField₂ _, rfl⟩

variable {P : E.T} {S : Subgroup (Gal E.F)} (hS1 : S ≤ E.D P) (hS2 : E.D P ⊓ E.p.ker ≤ S)
include hS1 hS2

theorem memW (g : Gal E.F) : (g : G) ∈ (xS P S).W ↔ g ∈ S := by
  rw [(weil.sub _ _ (base_point_le_subgroupLocalPoint P S)).1]
  change (g : G) ∈ WW E.F P.1 ⊓ Gal (SubgroupFixedField₃ (S.map E.p)) ↔ _
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs, e⟩ := Subgroup.mem_map.1 (mem_subgroupPreimageInGalois_iff.1 (gal_subgroupFixedField₂ (S.map E.p) ▸ h2))
    have : s⁻¹ * g ∈ S := hS2 (Subgroup.mem_inf.2 ⟨(E.D P).mul_mem ((E.D P).inv_mem (hS1 hs)) (memD.2 h1),
      MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, e, inv_mul_cancel])⟩)
    simpa using mul_mem hs this
  · intro h
    exact ⟨memD.1 (hS1 h), (gal_subgroupFixedField₂ (S.map E.p)).symm ▸ mem_subgroupPreimageInGalois_iff.2 ⟨g, h, rfl⟩⟩

omit hS1 hS2 in
theorem WxF (w : (xS P S).W) : (w : G) ∈ Gal E.F :=
  Gal_anti (base_le_subgroupFixedField₂ _) (((weil.le _).2.trans loc_le) w.2)

theorem memWy (g : Gal E.F) : (g : G) ∈ (E.x P).W ↔ g ∈ S ∧ E.p g = 1 := by
  rw [(weil.sub _ _ (subgroupLocalPoint_le_top_point P S)).1, Subgroup.mem_inf, memW hS1 hS2, E.p_one]; rfl

omit hS1 hS2 in
theorem psi_mul (O : Obj E) (w : ClassFieldsTheory.Pl E.K) (a b : (FinitePlaceCompletion w)ˣ) :
    Multiplicative.ofAdd (GroupRingModuleOfAction.mk O.aJ (atI w (a * b)⁻¹).2) =
      Multiplicative.ofAdd (GroupRingModuleOfAction.mk O.aJ (atI w a⁻¹).2) * Multiplicative.ofAdd (GroupRingModuleOfAction.mk O.aJ (atI w b⁻¹).2) := by
  rw [mul_inv, map_mul]; rfl

def eS : S ≃* (xS P S).W where
  toFun s := ⟨s.1.1, (memW hS1 hS2 s.1).2 s.2⟩
  invFun w := ⟨⟨w.1, WxF w⟩, (memW hS1 hS2 _).1 w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem key_value_of_isVerlagerung (O : Obj E) {g : Gal E.F} (hg : g ∈ S) {x : GroupRingModuleOfAction O.aJ} (hx : IsTransferImage E.p (O.ρ P) S g x)
    {f : (xS P S).K →+* (E.x P).K} (hf : (xS P S).IsExt (E.x P) f) :
    x = GroupRingModuleOfAction.mk _ (atI (E.y P) (un f (weilReciprocityMap (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩))⁻¹).2 := by
  have hle : (E.x P).W ≤ (xS P S).W := by
    rw [(weil.sub _ _ (subgroupLocalPoint_le_top_point P S)).1]; exact inf_le_left
  haveI : (E.p.ker.subgroupOf S).FiniteIndex := by
    have : E.p.ker.subgroupOf S = (E.p.comp S.subtype).ker := by
      ext; simp [Subgroup.mem_subgroupOf]
    rw [this]; infer_instance
  haveI := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex (subgroupLocalPoint_le_top_point P S)
  let χ' : E.p.ker.subgroupOf S →* Multiplicative (GroupRingModuleOfAction O.aJ) :=
    MonoidHom.mk' (fun n => Multiplicative.ofAdd (O.ρ P n.1.1)) fun a b => by
      show Multiplicative.ofAdd (O.ρ P (a.1.1 * b.1.1)) = _
      rw [(f_ρ_eqv E O P).1 _ (hS1 a.1.2) _ (hS1 b.1.2) a.2 b.2]; rfl
  have h1 := PolarisedDeformation.GreenbergWilesCohomology.verLem E.Γ (Gal E.F) E.p (GroupRingModuleOfAction O.aJ) (Multiplicative (GroupRingModuleOfAction O.aJ)) (O.ρ P) S
    (MonoidHom.id _) χ' (fun _ => rfl) ⟨g, hg⟩ x hx
  let ψ : (E.x P).Kˣ →* Multiplicative (GroupRingModuleOfAction O.aJ) :=
    MonoidHom.mk' (fun c => Multiplicative.ofAdd (GroupRingModuleOfAction.mk O.aJ (atI (E.y P) c⁻¹).2)) fun a b =>
      psi_mul O (E.y P) a b
  let recY := (weilReciprocityMap (E.x P)).comp (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
  have h2 := transfer_iso (eS hS1 hS2) (H₁ := E.p.ker.subgroupOf S) (H₂ := (E.x P).W.subgroupOf (xS P S).W)
    (fun s => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
      exact ⟨fun h => (memWy hS1 hS2 s.1).2 ⟨s.2, h⟩, fun h => ((memWy hS1 hS2 s.1).1 h).2⟩)
    χ' (ψ.comp recY) (fun h h' e => by
      have m := mem_weil_of_mem_decomposition (hS1 h.1.2) h.2
      show Multiplicative.ofAdd (O.ρ P h.1.1) = _
      rw [ρ_of O P _ m]
      have : (⟨(h.1.1 : G), m⟩ : (E.x P).W) = (Subgroup.subgroupOfEquivOfLe hle) h' :=
        Subtype.ext (congrArg Subtype.val e).symm
      rw [this]; rfl) ⟨g, hg⟩
  rw [transfer_map, loc_tr _ _ (subgroupLocalPoint_le_top_point P S) hle _ hf] at h2
  have h3 : Multiplicative.ofAdd x = ψ (un f (weilReciprocityMap (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩)) :=
    h1.trans h2.symm
  exact Multiplicative.ofAdd.injective h3
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l}

theorem subgroupLocalPoint_conj_mem_decomposition (P : E.T) (S : Subgroup (Gal E.F)) :
    ∀ g ∈ (xS P S).D, ∀ h ∈ (E.x P).D, g * h * g⁻¹ ∈ (E.x P).D := fun g hg h hh => by
  have gF : g ∈ Gal E.F := Gal_anti (base_le_subgroupFixedField₂ _) hg.2
  exact ⟨(Dec _).mul_mem ((Dec _).mul_mem hg.1 hh.1) ((Dec _).inv_mem hg.1), E.gal.2 g gF h hh.2⟩

theorem stab_D {P : E.T} {d : Gal E.F} (hd : (d : G) ∈ Dec P.1) : E.p d • E.y P = E.y P := by
  rw [y_eq, smul_pt]
  exact pt_congr E _ _ hd

theorem rec_one (O : Obj E) {P : E.T} {S : Subgroup (Gal E.F)} (hS1 : S ≤ E.D P)
    (hS2 : E.D P ⊓ E.p.ker ≤ S) {g : Gal E.F} (hg : g ∈ S) (hx : IsTransferImage E.p (O.ρ P) S g 0) :
    weilReciprocityMap (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩ = 1 := by
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext (xS P S) (E.x P) (subgroupLocalPoint_le_top_point P S)).exists
  have h := key_value_of_isVerlagerung hS1 hS2 O hg hx hf
  have h2 : atPlace₃ O (E.y P) (un f (weilReciprocityMap (xS P S) ⟨g, (memW hS1 hS2 g).2 hg⟩))⁻¹ = atPlace₃ O (E.y P) 1 := by
    rw [atPlace_one]; exact h.symm
  have h3 := inv_eq_one.1 (ideleAtPlace_injective O _ h2)
  refine Units.ext (f.injective ((congrArg Units.val h3).trans ?_))
  show (1 : (E.x P).K) = f 1
  exact (map_one f).symm
end IsPerfectModEll

open IsPerfectModEll
variable {l : ℕ}

theorem exists_isTransferImage_of_local_invariant₂ (E : Dat l) (O : Obj E) : ∀ i, ∀ S ≤ E.D i, E.D i ⊓ E.p.ker ≤ S → ∀ a, O.pr (E.y i) a = a →
    (∀ s ∈ S, o (E.p s) • a = a) → ∃ g ∈ S, IsTransferImage E.p (O.ρ i) S g a := by
  intro P S hS1 hS2 a hp hinv
  let X := xS P S
  let Y := E.x P
  have le := subgroupLocalPoint_le_top_point P S
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext X Y le).exists
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := ClassFieldsTheory.locGal X Y le (subgroupLocalPoint_conj_mem_decomposition P S) f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  set c := evI (E.y P) (1, a.val)
  have ea := eq_ideleAtPlace_of_proj_eq O hp
  have dF : ∀ d : X.D, (d : G) ∈ Gal E.F := fun d => Gal_anti (base_le_subgroupFixedField₂ _) d.2.2
  have hfix : ∀ τ : (Y.K ≃ₐ[X.K] Y.K), τ c.val = c.val := fun τ => by
    obtain ⟨d, rfl⟩ := rs τ
    let d' : Gal E.F := ⟨d, dF d⟩
    have hd : (d' : G) ∈ SubgroupPreimageInGalois (S.map E.p) := gal_subgroupFixedField₂ (S.map E.p) ▸ d.2.2
    obtain ⟨s, hs, es⟩ := Subgroup.mem_map.1 (mem_subgroupPreimageInGalois_iff.1 hd)
    have hst : E.p d' • E.y P = E.y P := stab_D d.2.1
    obtain ⟨g0, hg0⟩ := (place_over_self_of_smul_eq hst).ex
    have h1 := hinv s hs
    rw [es, ea, smul_ideleAtPlace_of_smul_eq O hst hg0] at h1
    have h2 := congrArg Units.val (ideleAtPlace_injective O _ h1)
    have h3 : (r d).toAlgHom.toRingHom = g0 :=
      Ex.uniq ⟨cont_iso (E := E) _ (rv d), fun a => rc d a _ (E.p_val d' a)⟩ hg0
    have := DFunLike.congr_fun h3 c.val
    exact this.trans h2
  obtain ⟨z, hz⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := X.K) (E := Y.K) c.val).2 hfix
  have z0 : z ≠ 0 := by
    rintro rfl; rw [map_zero] at hz; exact c.ne_zero hz.symm
  obtain ⟨g', hg'⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity X (Units.mk0 z z0)⁻¹
  let g : Gal E.F := ⟨g', WxF g'⟩
  have hg : g ∈ S := (memW hS1 hS2 g).1 g'.2
  obtain ⟨x, hx⟩ := isTransferImage_ex E.p (O.ρ P) S g
  refine ⟨g, hg, ?_⟩
  have hk := key_value_of_isVerlagerung hS1 hS2 O hg hx hf
  have : (⟨(g : G), (memW hS1 hS2 g).2 hg⟩ : X.W) = g' := rfl
  rw [this, hg'] at hk
  have hb : (un f (Units.mk0 z z0)⁻¹)⁻¹ = c := by
    rw [map_inv, inv_inv]
    exact Units.ext hz
  have h5 : GroupRingModuleOfAction.mk O.aJ ((atI (E.y P)) ((un f) (Units.mk0 z z0)⁻¹)⁻¹).2 = atPlace₃ O (E.y P) c :=
    congrArg (fun t => GroupRingModuleOfAction.mk O.aJ (atI (E.y P) t).2) hb
  have hxa : x = a := hk.trans (h5.trans ea.symm)
  exact hxa ▸ hx

section test
variable (E : Dat l) (O : Obj E) (h : O.IsClassFieldData)
example : ∀ i, ∀ S ≤ E.D i, E.D i ⊓ E.p.ker ≤ S → ∀ a, O.pr (E.y i) a = a →
    (∀ s ∈ S, o (E.p s) • a = a) → ∃ g ∈ S, IsTransferImage E.p (O.ρ i) S g a := h.locS
end test
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

def ball (N : ℤ) : AddSubgroup (FinitePlaceCompletion v) where
  carrier := {x | Valued.v x ≤ WithZero.exp N}
  add_mem' {a b} ha hb := by
    show Valued.v (a + b) ≤ _
    exact (Valuation.map_add _ a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, Valuation.map_neg] using ha

theorem mem_ball {N : ℤ} {x : FinitePlaceCompletion v} : x ∈ ball v N ↔ Valued.v x ≤ WithZero.exp N := Iff.rfl

theorem mu_exp : ∃ μ : ℕ, 0 < μ ∧ ∀ ζ : (FinitePlaceCompletion v)ˣ, ∀ k : ℕ, 0 < k → ζ ^ k = 1 → ζ ^ μ = 1 := by
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  obtain ⟨N, E, -, h⟩ := ClassFieldsTheory.Loc.exp_lat v
  obtain ⟨i, hi, hf, -⟩ := h (Multiplicative (ball v N)) (fun a => ((Multiplicative.toAdd a : ball v N) : FinitePlaceCompletion v))
    (fun _ _ => rfl) (fun a b e => Multiplicative.toAdd.injective (Subtype.ext e)) (fun a => (mem_ball v).1 (Multiplicative.toAdd a).2)
    (by
      refine Filter.mem_of_superset ((open_le v N).mem_nhds (by simp)) fun x hx => ?_
      exact ⟨Multiplicative.ofAdd ⟨x, (mem_ball v).2 hx⟩, rfl⟩)
  refine ⟨i.range.index, Nat.pos_of_ne_zero hf.1, fun ζ k hk e => ?_⟩
  have hζ : ζ ∈ CompletionUnits v := by
    have h1 := congrArg od e
    rw [← zpow_natCast, completion_ord_zpow, show od (1 : (FinitePlaceCompletion v)ˣ) = 0 by simp [od]] at h1
    exact mem_completionUnits_iff_ord.2 ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hk.ne'))
  obtain ⟨a, ha⟩ := Subgroup.pow_index_mem i.range (⟨ζ, hζ⟩ : CompletionUnits v)
  have h2 : i (a ^ k) = 1 := by
    rw [map_pow, ha, ← pow_mul, mul_comm, pow_mul]
    exact Subtype.ext (by simp [e])
  have h3 : a ^ k = 1 := hi (h2.trans (map_one i).symm)
  have h4 : (k : FinitePlaceCompletion v) * ((Multiplicative.toAdd a : ball v N) : FinitePlaceCompletion v) = 0 := by
    have := congrArg (fun t : Multiplicative (ball v N) => ((Multiplicative.toAdd t : ball v N) : FinitePlaceCompletion v)) h3
    simpa [toAdd_pow, nsmul_eq_mul] using this
  have h5 : a = 1 := by
    rcases mul_eq_zero.1 h4 with h6 | h6
    · exact absurd h6 (by exact_mod_cast hk.ne')
    · exact Multiplicative.toAdd.injective (Subtype.ext h6)
  have := congrArg (fun t : CompletionUnits v => ((t : (FinitePlaceCompletion v)ˣ))) ha
  simp only [h5, map_one, OneMemClass.coe_one, SubmonoidClass.coe_pow] at this
  exact this.symm
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter WithZero
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem pow_open {m : ℕ} (hm : 0 < m) :
    IsOpen (((powMonoidHom m : (FinitePlaceCompletion v)ˣ →* (FinitePlaceCompletion v)ˣ).range : Subgroup (FinitePlaceCompletion v)ˣ) : Set (FinitePlaceCompletion v)ˣ) := by
  let _ : NontriviallyNormedField (FinitePlaceCompletion v) := Valued.toNontriviallyNormedField _ _
  have : CharZero (FinitePlaceCompletion v) := algebraRat.charZero _
  obtain ⟨E, h1, s, hs, -, add, -⟩ := ClassFieldsTheory.Loc.exp_loc (F := FinitePlaceCompletion v)
  have h2 : {x : FinitePlaceCompletion v | Valued.v (x - 1) ≤ exp (-1)} ∈ 𝓝 1 :=
    ((open_le v (-1)).preimage (continuous_sub_right 1)).mem_nhds (by simp)
  rw [← h1] at h2
  obtain ⟨N, hN⟩ := small v (inter_mem hs h2)
  have u : ∀ x, Valued.v x ≤ exp N → Valued.v (E x) = 1 := fun x hx => by
    rw [← add_sub_cancel 1 (E x)]
    exact Valuation.map_one_add_of_lt _ (lt_of_le_of_lt (hN _ hx).2 (by rw [← exp_zero, exp_lt_exp]; omega))
  have ne : ∀ x, Valued.v x ≤ exp N → E x ≠ 0 := fun x hx e => by
    have := u x hx; rw [e, map_zero] at this; exact zero_ne_one this
  have h0 : Valued.v (0 : FinitePlaceCompletion v) ≤ exp N := by simp
  have E0 : E 0 = 1 := by
    have := add 0 (hN 0 h0).1 0 (hN 0 h0).1
    rw [add_zero] at this
    have h := ne 0 h0
    field_simp at this
    exact this.symm
  have hm0 : (m : FinitePlaceCompletion v) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨d, hd⟩ : ∃ d : ℤ, Valued.v (m : FinitePlaceCompletion v) = exp d :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hm0)).symm⟩
  have key : ∀ x, Valued.v x ≤ exp (N + d) → ∃ z : (FinitePlaceCompletion v)ˣ, (z : FinitePlaceCompletion v) ^ m = E x := fun x hx => by
    let y := x / m
    have hy : Valued.v y ≤ exp N := by
      simp only [y, map_div₀, hd]
      rw [div_le_iff₀ (by simp), ← exp_add]
      exact hx
    have ind : ∀ k : ℕ, E ((k : FinitePlaceCompletion v) * y) = E y ^ k ∧ Valued.v ((k : FinitePlaceCompletion v) * y) ≤ exp N := by
      intro k
      induction k with
      | zero => simp [E0]
      | succ k ih =>
        have hk : Valued.v ((k : FinitePlaceCompletion v) * y + y) ≤ exp N :=
          (Valuation.map_add _ _ _).trans (max_le ih.2 hy)
        refine ⟨?_, ?_⟩
        · rw [Nat.cast_succ, add_mul, one_mul, add _ (hN _ ih.2).1 _ (hN _ hy).1, ih.1, pow_succ]
        · rw [Nat.cast_succ, add_mul, one_mul]; exact hk
    refine ⟨Units.mk0 (E y) (ne y hy), ?_⟩
    rw [Units.val_mk0, ← (ind m).1]
    congr 1
    simp only [y]
    field_simp
  have h3 : E '' {x | Valued.v x ≤ exp (N + d)} ∈ 𝓝 (1 : FinitePlaceCompletion v) :=
    h1 ▸ image_mem_map ((open_le v _).mem_nhds (by simp))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (mem_of_superset (Units.continuous_val.continuousAt.preimage_mem_nhds (x := 1) h3) ?_)
  rintro w ⟨x, hx, e⟩
  obtain ⟨z, hz⟩ := key x hx
  exact ⟨z, Units.ext (by rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, hz, e])⟩
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {H : Type} [Group H] (S : Subgroup H) (Z : Set H)

def NN : Subgroup H := Subgroup.closure (CommutatorSet₃ S ∪ Z)

variable {S Z}

theorem Cm_le : CommutatorSet₃ S ⊆ S := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

theorem commutatorClosure_le (hZS : Z ⊆ S) : NN S Z ≤ S :=
  (Subgroup.closure_le _).2 (Set.union_subset Cm_le hZS)

theorem Cm_conj {s : H} (hs : s ∈ S) {c : H} (hc : c ∈ CommutatorSet₃ S) : s * c * s⁻¹ ∈ CommutatorSet₃ S := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  refine ⟨s * a * s⁻¹, mul_mem (mul_mem hs ha) (inv_mem hs), s * b * s⁻¹,
    mul_mem (mul_mem hs hb) (inv_mem hs), ?_⟩
  group

theorem conj_mem_commutatorClosure₂ (hZc : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) {s : H} (hs : s ∈ S) {x : H}
    (hx : x ∈ NN S Z) : s * x * s⁻¹ ∈ NN S Z := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact Subgroup.subset_closure (Or.inl (Cm_conj hs hy))
    · exact Subgroup.subset_closure (Or.inr (hZc s hs y hy))
  | one => simp
  | mul a b _ _ ha hb =>
    have : s * (a * b) * s⁻¹ = (s * a * s⁻¹) * (s * b * s⁻¹) := by group
    rw [this]; exact mul_mem ha hb
  | inv a _ ha =>
    have : s * a⁻¹ * s⁻¹ = (s * a * s⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem ha

theorem commutatorClosure_subgroupOf_normal₂ (hZc : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) : ((NN S Z).subgroupOf S).Normal :=
  ⟨fun x hx s => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    simpa using conj_mem_commutatorClosure₂ hZc s.2 hx⟩

theorem commutator_mem_commutatorClosure₂ (a b : S) : a * b * a⁻¹ * b⁻¹ ∈ (NN S Z).subgroupOf S := by
  rw [Subgroup.mem_subgroupOf]
  exact Subgroup.subset_closure (Or.inl ⟨a, a.2, b, b.2, rfl⟩)

@[reducible] def qComm (hZc : ∀ s ∈ S, ∀ z ∈ Z, s * z * s⁻¹ ∈ Z) : CommGroup (S ⧸ (NN S Z).subgroupOf S) :=
  haveI := commutatorClosure_subgroupOf_normal₂ hZc
  { (QuotientGroup.Quotient.group _ : Group (S ⧸ (NN S Z).subgroupOf S)) with
    mul_comm := fun x y => by
      induction x using QuotientGroup.induction_on with
      | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      convert commutator_mem_commutatorClosure₂ (S := S) (Z := Z) b⁻¹ a⁻¹ using 1
      group }
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace IsPerfectModEll
variable {l : ℕ} {E : Dat l} (O : Obj E)

theorem ideleAtPlace_inv_eq_zero_of_eq_one (w : ClassFieldsTheory.Pl E.K) (c : (FinitePlaceCompletion w)ˣ) (h : c = 1) : atPlace₃ O w c⁻¹ = 0 := by
  rw [h, inv_one, atPlace_one]

def Zs (P : E.T) : Set (Gal E.F) := {n | n ∈ E.D P ∧ E.p n = 1 ∧ O.ρ P n = 0}

theorem Z_iff {P : E.T} {n : Gal E.F} (h1 : n ∈ E.D P) (h2 : E.p n = 1) :
    O.ρ P n = 0 ↔ weilReciprocityMap (E.x P) ⟨n, mem_weil_of_mem_decomposition h1 h2⟩ = 1 := by
  rw [ρ_of O P n (mem_weil_of_mem_decomposition h1 h2)]
  constructor
  · intro h
    have h' : atPlace₃ O (E.y P) (weilReciprocityMap (E.x P) ⟨n, mem_weil_of_mem_decomposition h1 h2⟩)⁻¹ = atPlace₃ O (E.y P) 1 := by rw [atPlace_one]; exact h
    exact inv_eq_one.1 (ideleAtPlace_injective O _ h')
  · intro h
    exact ideleAtPlace_inv_eq_zero_of_eq_one O _ _ h

variable {P : E.T} {S : Subgroup (Gal E.F)} (hS1 : S ≤ E.D P) (hS2 : E.D P ⊓ E.p.ker ≤ S)

include hS2 in
theorem Z_sub : Zs O P ⊆ S := fun n hn => hS2 (Subgroup.mem_inf.2 ⟨hn.1, MonoidHom.mem_ker.2 hn.2.1⟩)

include hS1 in
theorem Z_conj : ∀ s ∈ S, ∀ z ∈ Zs O P, s * z * s⁻¹ ∈ Zs O P := fun s hs z hz =>
  ⟨(E.D P).mul_mem ((E.D P).mul_mem (hS1 hs) hz.1) ((E.D P).inv_mem (hS1 hs)), by simp [hz.2.1], by
    rw [(f_ρ_eqv E O P).2 s (hS1 hs) z hz.1 hz.2.1, hz.2.2, smul_zero]⟩

include hS1 hS2 in
theorem commutatorClosure_le_ker_localReciprocity₂ : (NN S (Zs O P)).subgroupOf S ≤
    ((weilReciprocityMap (xS P S)).comp (eS hS1 hS2).toMonoidHom).ker := by
  intro s hs
  rw [Subgroup.mem_subgroupOf] at hs
  suffices H : ∀ x ∈ NN S (Zs O P), ∀ h : x ∈ S,
      (weilReciprocityMap (xS P S)).comp (eS hS1 hS2).toMonoidHom ⟨x, h⟩ = 1 from H _ hs s.2
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    intro h
    rcases hy with ⟨a, ha, b, hb, rfl⟩ | hy
    · have : (⟨a * b * a⁻¹ * b⁻¹, h⟩ : S) = ⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹ := rfl
      rw [this, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
    · have hr := (Z_iff O hy.1 hy.2.1).1 hy.2.2
      obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext (xS P S) (E.x P) (subgroupLocalPoint_le_top_point P S)).exists
      have e := (isExt_iff (subgroupLocalPoint_le_top_point P S).1).1 hf
      have hn := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity (xS P S) (E.x P) (subgroupLocalPoint_le_top_point P S) ((eS hS1 hS2) ⟨y, h⟩)
        ⟨y, mem_weil_of_mem_decomposition hy.1 hy.2.1⟩ rfl
      rw [hr, localNorm_eq₂ (subgroupLocalPoint_le_top_point P S).1 e, Units.val_one] at hn
      refine Units.ext ?_
      rw [MonoidHom.comp_apply]
      exact hn.trans (by let _ := f.toAlgebra; exact map_one _)
  | one => intro h; exact map_one _
  | mul a b ha hb iha ihb =>
    intro h
    have ha' := commutatorClosure_le (Z_sub O hS2) ha
    have hb' := commutatorClosure_le (Z_sub O hS2) hb
    have : (⟨a * b, h⟩ : S) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [this, map_mul, iha ha', ihb hb', one_mul]
  | inv a ha iha =>
    intro h
    have ha' := commutatorClosure_le (Z_sub O hS2) ha
    have : (⟨a⁻¹, h⟩ : S) = ⟨a, ha'⟩⁻¹ := rfl
    rw [this, map_inv, iha ha', inv_one]
end IsPerfectModEll
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
open IsPerfectModEll
variable {l : ℕ}

theorem mem_closure_of_local_isTransferImage_zero (E : Dat l) (O : Obj E) : ∀ i, ∀ S ≤ E.D i, E.D i ⊓ E.p.ker ≤ S → ∀ g ∈ S,
    IsTransferImage E.p (O.ρ i) S g 0 →
      g ∈ Subgroup.closure (CommutatorSet₃ S ∪ {n | n ∈ E.D i ∧ E.p n = 1 ∧ O.ρ i n = 0}) := by
  intro P S hS1 hS2 g hg hx
  change g ∈ NN S (Zs O P)
  have hZc := Z_conj O hS1
  letI : CommGroup (S ⧸ (NN S (Zs O P)).subgroupOf S) := qComm hZc
  haveI := commutatorClosure_subgroupOf_normal₂ hZc
  let π : S →* S ⧸ (NN S (Zs O P)).subgroupOf S := QuotientGroup.mk' _
  have πc : ∀ a b : S, π (a * b * a⁻¹) = π b := fun a b => by
    rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
  let X := xS P S
  let Y := E.x P
  have le := subgroupLocalPoint_le_top_point P S
  obtain ⟨f, hf⟩ := (WeilDeligneTheory.F.ext X Y le).exists
  obtain ⟨hG, r, rs, rk, rv, rc⟩ := ClassFieldsTheory.locGal X Y le (subgroupLocalPoint_conj_mem_decomposition P S) f hf
  let _ := f.toAlgebra
  have e := (isExt_iff le.1).1 hf
  have := e.smul
  have := e.fin
  let n := Fintype.card (Y.K ≃ₐ[X.K] Y.K)
  have hn : 0 < n := Fintype.card_pos
  obtain ⟨μ, hμ, hμ'⟩ := mu_exp X.v
  have hm : 0 < μ * n := Nat.mul_pos hμ hn
  obtain ⟨N', fdN', hN'⟩ := rec_small ClassFieldsTheory.classFieldTheory_of_reciprocity (x := Y) (pow_open Y.v hm)
  haveI := fdN'
  haveI := E.fd
  have hYX : Y.W ≤ X.W := by rw [(weil.sub _ _ le).1]; exact inf_le_left
  let φY : Y.W →* S := (eS hS1 hS2).symm.toMonoidHom.comp (Subgroup.inclusion hYX)
  let θ := π.comp φY
  have θZ : ∀ u : Y.W, weilReciprocityMap Y u = 1 → θ u = 1 := fun u hu => by
    have hs := (memWy hS1 hS2 (φY u)).1 u.2
    refine (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2
      (Subgroup.subset_closure (Or.inr ⟨hS1 hs.1, hs.2, ?_⟩)))
    exact (Z_iff O (hS1 hs.1) hs.2).2 hu
  let WK : Subgroup S := E.p.ker.subgroupOf S
  let T : Subgroup (S ⧸ (NN S (Zs O P)).subgroupOf S) := (WK.map π).map (powMonoidHom (μ * n))
  let l' : X.W →* (S ⧸ (NN S (Zs O P)).subgroupOf S) ⧸ T :=
    (QuotientGroup.mk' T).comp (π.comp (eS hS1 hS2).symm.toMonoidHom)
  have hl : ∀ h : X.W, (h : G) ∈ LocalInertiaGroup X.k X.P → (h : G) ∈ Gal (N' ⊔ E.K) → l' h = 1 := by
    intro h h1 h2
    have hK : (h : G) ∈ Gal E.K := Gal_anti le_sup_right h2
    have hN : (h : G) ∈ Gal N' := Gal_anti le_sup_left h2
    have hY : (h : G) ∈ Y.W := by rw [(weil.sub _ _ le).1]; exact ⟨h.2, hK⟩
    have hI : (h : G) ∈ LocalInertiaGroup Y.k Y.P := ⟨h1.1, hK⟩
    obtain ⟨c, hc⟩ := hN' ⟨h, hY⟩ hI hN
    obtain ⟨w, hw⟩ := rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity Y c
    have hu : weilReciprocityMap Y (⟨h, hY⟩ * (w ^ (μ * n))⁻¹) = 1 := by
      rw [map_mul, map_inv, map_pow, hw, ← hc, powMonoidHom_apply, mul_inv_cancel]
    have h3 := θZ _ hu
    rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at h3
    refine (QuotientGroup.eq_one_iff _).2 ?_
    show π ((eS hS1 hS2).symm h) ∈ T
    have e1 : π ((eS hS1 hS2).symm h) = θ ⟨h, hY⟩ := rfl
    rw [e1, h3]
    exact ⟨θ w, ⟨φY w, Subgroup.mem_subgroupOf.2 (MonoidHom.mem_ker.2
      ((memWy hS1 hS2 _).1 w.2).2), rfl⟩, rfl⟩
  obtain ⟨η, -, hη⟩ := fac_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (x := X) l' (N' ⊔ E.K) hl
  have hg1 := rec_one O hS1 hS2 hg hx
  have hT : π ⟨g, hg⟩ ∈ T := by
    have h1 : l' ⟨g, (memW hS1 hS2 g).2 hg⟩ = 1 := by rw [← hη, hg1, map_one]
    exact (QuotientGroup.eq_one_iff _).1 h1
  obtain ⟨y0, hy0, hyg⟩ := Subgroup.mem_map.1 hT
  obtain ⟨w, hwK, rfl⟩ := Subgroup.mem_map.1 hy0
  have wp : E.p w = 1 := MonoidHom.mem_ker.1 (Subgroup.mem_subgroupOf.1 hwK)
  have wY : ((w : Gal E.F) : G) ∈ Y.W := (memWy hS1 hS2 w).2 ⟨w.2, wp⟩
  let W0 : Y.W := ⟨w, wY⟩
  have θW : θ W0 = π w := rfl
  let recE := (weilReciprocityMap X).comp (eS hS1 hS2).toMonoidHom
  let ρE := QuotientGroup.lift _ recE (commutatorClosure_le_ker_localReciprocity₂ O hS1 hS2)
  have e1 : recE w ^ (μ * n) = 1 := by
    have h := congrArg ρE hyg
    rw [powMonoidHom_apply, map_pow] at h
    have ha : ρE (π w) = recE w := QuotientGroup.lift_mk _ _ _
    have hb : ρE (π ⟨g, hg⟩) = recE ⟨g, hg⟩ := QuotientGroup.lift_mk _ _ _
    rw [ha, hb] at h
    exact h.trans hg1
  have e2 : weilReciprocityMap X ((eS hS1 hS2) w) ^ μ = 1 := hμ' _ _ hm e1
  have hnm := rec_norm ClassFieldsTheory.classFieldTheory_of_reciprocity X Y le ((eS hS1 hS2) w) W0 rfl
  rw [localNorm_eq₂ le.1 e] at hnm
  let U := W0 ^ μ
  have nz : Algebra.norm X.K ((weilReciprocityMap Y U : Y.Kˣ) : Y.K) = 1 := by
    rw [map_pow, Units.val_pow_eq_pow_val, map_pow, ← hnm, ← Units.val_pow_eq_pow_val, e2, Units.val_one]
  have prodτ : ∏ τ : (Y.K ≃ₐ[X.K] Y.K), un τ.toAlgHom.toRingHom (weilReciprocityMap Y U) = 1 := Units.ext (by
    rw [Units.coe_prod, Units.val_one]
    change ∏ τ : (Y.K ≃ₐ[X.K] Y.K), τ ((weilReciprocityMap Y U : Y.Kˣ) : Y.K) = 1
    rw [← Algebra.norm_eq_prod_automorphisms, nz, map_one])
  have hτ : ∀ τ : (Y.K ≃ₐ[X.K] Y.K), ∃ u' : Y.W, θ u' = θ U ∧
      un τ.toAlgHom.toRingHom (weilReciprocityMap Y U) = weilReciprocityMap Y u' := by
    intro τ
    obtain ⟨d, rfl⟩ := rs τ
    obtain ⟨s0, hs0, hd⟩ := weil.dense X E.K E.fd d d.2
    have hs0D := (weil.le X).2 hs0
    have hrd : r ⟨s0, hs0D⟩ = r d := by
      have : r (⟨s0, hs0D⟩⁻¹ * d) = 1 :=
        (rk _).2 ⟨(Dec _).mul_mem ((Dec _).inv_mem hs0D.1) d.2.1, hd⟩
      rw [map_mul, map_inv, inv_mul_eq_one] at this; exact this
    let s : S := (eS hS1 hS2).symm ⟨s0, hs0⟩
    have hP : Y.P = s0 • Y.P := hs0D.1.symm
    obtain ⟨F, t⟩ := exists_localTransport (x := Y) (x' := Y) (σ := (E.p s).1) (s := s0) (fun a => E.p_val s a) hP
    obtain ⟨u', e1', e2'⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity U
    refine ⟨u', ?_, ?_⟩
    · have : φY u' = s * φY U * s⁻¹ := Subtype.ext (Subtype.ext e1')
      show π (φY u') = π (φY U)
      rw [this, πc]
    · rw [e2', ← hrd]
      have hF : (r ⟨s0, hs0D⟩).toAlgHom.toRingHom = F.toRingHom :=
        Ex.uniq ⟨cont_iso (E := E) _ (rv _), fun a => rc _ a _ (E.p_val s a)⟩ t.ex
      rw [hF]
  choose u' hu' using hτ
  let V : Y.W := ((Finset.univ : Finset (Y.K ≃ₐ[X.K] Y.K)).toList.map fun τ => U * (u' τ)⁻¹).prod
  have hV : ∀ (B : Type) [CommGroup B] (φ : Y.W →* B), φ V = ∏ τ, φ (U * (u' τ)⁻¹) := by
    intro B _ φ
    rw [map_list_prod, List.map_map]
    exact Finset.prod_map_toList _ _
  have key : weilReciprocityMap Y (U ^ n * V⁻¹) = 1 := by
    rw [map_mul, map_inv, map_pow, hV _ (weilReciprocityMap Y)]
    simp only [map_mul, map_inv, ← (hu' _).2]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, prodτ, inv_one, mul_one, Finset.prod_const,
      Finset.card_univ, mul_inv_cancel]
  have key2 := θZ _ key
  rw [map_mul, map_inv, map_pow, hV _ θ, mul_inv_eq_one] at key2
  have key3 : ∏ τ, θ (U * (u' τ)⁻¹) = 1 :=
    Finset.prod_eq_one fun τ _ => by rw [map_mul, map_inv, (hu' τ).1, mul_inv_cancel]
  rw [key3, map_pow, θW, ← pow_mul] at key2
  have h5 : π ⟨g, hg⟩ = 1 := by rw [← hyg, powMonoidHom_apply, key2]
  exact Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h5)

section test
variable (E : Dat l) (O : Obj E) (h : O.IsClassFieldData)
example : ∀ i, ∀ S ≤ E.D i, E.D i ⊓ E.p.ker ≤ S → ∀ g ∈ S, IsTransferImage E.p (O.ρ i) S g 0 →
    g ∈ Subgroup.closure (CommutatorSet₃ S ∪ {n | n ∈ E.D i ∧ E.p n = 1 ∧ O.ρ i n = 0}) := h.locI
end test
end PolarisedDeformation.GreenbergWilesCohomology
end
end
