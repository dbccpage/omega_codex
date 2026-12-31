import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitField
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Twists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalLemmas
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.FreeLevels
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.LocalRank
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {L L' : LimitField p} {S Z : Set (Place p)} {g a x y : 𝔾 p} {s : PadicAbsoluteGaloisGroup₂ p}
  {G : Type} [CommGroup G] [TopologicalSpace G]

theorem Torus.zpFinite (h : IsLevel L.toSubgroup S) : IsFiniteZpModule p (Torus L.toSubgroup S) := 
  have := System.zpFinite h; IsFiniteZpModule.of_surjective _ Torus.ofCl_surjective
theorem Torus.torsionFree (h : IsLevel L.toSubgroup S) : IsMulTorsionFree (Torus L.toSubgroup S) := by
  have := System.zpFinite h
  have e : (CommGroup.torsion (Cl L.toSubgroup S)).topologicalClosure = CommGroup.torsion _ :=
    SetLike.coe_injective (Set.Finite.isClosed (IsFiniteZpModule.finite_torsion (p := p) (G := Cl L.toSubgroup S))).closure_eq
  change IsMulTorsionFree (_ ⧸ (CommGroup.torsion (Cl L.toSubgroup S)).topologicalClosure)
  rw [e]; infer_instance
instance [h : Fact (IsLevel L.toSubgroup S)] : IsFiniteZpModule p (Torus L.toSubgroup S) := Torus.zpFinite h.1
instance [h : Fact (IsLevel L.toSubgroup S)] : IsMulTorsionFree (Torus L.toSubgroup S) := Torus.torsionFree h.1

theorem isClosed_unitsIn [IsFiniteZpModule p G] (π : L.toSubgroup →ₜ* G) (h : Z ⊆ pPlaces p) : IsClosed (unitsIn π Z : Set G) := by
  let F (w : Place p) : Subgroup G := (w.I.subgroupOf L).map π.toMonoidHom
  have le (w) (g : L.toSubgroup) : F w ≤ F (g.1 • w) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g * x * g⁻¹, Place.conj_mem_I_smul.2 hx, by simp⟩
  obtain ⟨n, v, hv⟩ := (isLevel_pPlaces L.toSubgroup).1.exists_reps
  have c : SupClosed {H : Subgroup G | IsClosed (H : Set G)} := fun a ha b hb => by
    rw [Set.mem_setOf, Subgroup.mul_normal]; exact (ha.isCompact.mul hb.isCompact).isClosed
  rw [unitsIn, ← sSup_image]
  refine c.sSup_mem ((Set.finite_range (F ∘ v)).subset ?_) (isClosed_singleton (x := (1 : G))) ?_ <;> rintro _ ⟨w, hw, rfl⟩
  · obtain ⟨i, g, hg, rfl⟩ := hv.surj w (h hw)
    exact ⟨i, (le _ ⟨g, hg⟩).antisymm ((le _ ⟨g, hg⟩⁻¹).trans (congrArg F (inv_smul_smul g _)).le)⟩
  · exact ((w.isClosed_I.preimage (continuous_subtype_val (p := (· ∈ L.toSubgroup)))).isCompact.image π.continuous).isClosed

theorem BaseAux.descend {K G H : Type} [Group K] [Group G] [Group H] [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace H]
    [CompactSpace K] [T2Space G] (π : K →ₜ* G) (h : Function.Surjective π) (a : K →ₜ* H) (k : ∀ x, π x = 1 → a x = 1) :
    ∃ l : G →ₜ* H, ∀ x, l (π x) = a x := by
  obtain ⟨b, hb⟩ : ∃ b : G →* H, ∀ g, b (π g) = a g :=
    ⟨_, π.toMonoidHom.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv h) ⟨a.toMonoidHom, k⟩⟩
  exact ⟨⟨b, (π.continuous.isClosedMap.isQuotientMap π.continuous h).continuous_iff.2 (a.continuous.congr fun x => (hb x).symm)⟩, hb⟩

namespace Base
variable (B : Base p)

theorem j_eq : B.j = B.toZ.emb 1 :=
  RingHom.ext fun x => UniformSpace.Completion.coe_injective _ ((B.coe_j x).trans (B.toZ.coe_emb 1 x).symm)
theorem dec₀_spec (s : PadicAbsoluteGaloisGroup₂ p) : ∃ g : GQ, B.dec₀ s = ofAbsGaloisRat p g ∧ ∀ x, B.j (g x) = s (B.j x) := 
  Classical.epsilon_spec (p := fun d : PadicAbsoluteGaloisGroup₂ p →ₜ* 𝔾 p => ∀ s, ∃ g : GQ, d s = ofAbsGaloisRat p g ∧ ∀ x, B.j (g x) = s (B.j x))
    ⟨B.toZ.dec 1, fun s => ⟨_, rfl, B.j_eq ▸ B.toZ.emb_loc 1 s⟩⟩ s
theorem dec₀_eq : B.dec₀ = B.toZ.dec 1 := ContinuousMonoidHom.ext fun s => by
  obtain ⟨g, e, h⟩ := B.dec₀_spec s
  rw [e, B.toZ.dec_apply]
  exact congrArg _ (AlgEquiv.ext fun x => B.j.injective (by rw [h, j_eq, B.toZ.emb_loc]))
theorem mem_v₀ {x : AlgebraicIntegers₃} : x ∈ B.v₀.ideal ↔ ‖B.j x‖ < 1 := 
  Classical.epsilon_spec (p := fun v : QPlace => ∀ x : AlgebraicIntegers₃, x ∈ v.ideal ↔ ‖B.j x‖ < 1) ⟨B.toZ.inducedPlace 1, B.j_eq ▸ B.toZ.ind_inducedPlace 1⟩ x
theorem v₀_eq : B.v₀ = B.toZ.inducedPlace 1 := QPlace.ext (Ideal.ext fun x => by rw [mem_v₀, j_eq]; exact (B.toZ.ind_inducedPlace 1 x).symm)
theorem place_eq (g : 𝔾 p) : B.place g = g⁻¹ • B.toZ.place 1 := by rw [place, v₀_eq]; rfl
theorem conj_dec : g * B.dec g s * g⁻¹ = B.toZ.dec 1 s := by simp [dec_apply, dec₀_eq, mul_assoc]
@[simp] theorem dec_one : B.dec 1 s = B.dec₀ s := by simp [dec_apply]
theorem place_mem (g : 𝔾 p) : B.place g ∈ pPlaces p := B.place_eq g ▸ Place.smul_mem_pPlaces.2 (B.toZ.place_mem 1)
theorem place_mul (g a : 𝔾 p) : B.place (g * a) = a⁻¹ • B.place g := by simp only [place, mul_inv_rev, mul_smul]
theorem dec_injective (g : 𝔾 p) : Function.Injective (B.dec g) := fun s t e =>
  B.toZ.dec_injective 1 (by rw [← B.conj_dec (g := g), e, conj_dec])
theorem mem_D : x ∈ (B.place g).D ↔ ∃ s, B.dec g s = x := by
  rw [place_eq, Place.mem_D_smul, inv_inv]
  exact ⟨fun h => (B.toZ.exists_dec 1 h).imp fun s e => by simp [dec_apply, dec₀_eq, e, mul_assoc],
    fun ⟨s, e⟩ => by rw [← e, conj_dec]; exact B.toZ.dec_mem_D 1 s⟩
theorem dec_mem_I : B.dec g s ∈ (B.place g).I ↔ HasDeg s 0 := by
  rw [place_eq, Place.mem_I_smul, inv_inv, conj_dec, B.toZ.dec_mem_I]; simp [HasDeg, PadicHodge.Deg]
theorem eps_dec : eps p (B.dec g s) = cyclotomicCharacter (PadicAlgCl p) p s.toRingEquiv := by
  rw [← B.toZ.eps_dec 1, ← B.conj_dec (g := g)]; simp
theorem index_EL_eq_two : B.LimitFieldOfE.toSubgroup.index = 2 := (Subgroup.index_comap_of_surjective _ toAbsGaloisRat_surjective).trans B.index
theorem mem_E₀ : x ∈ B.E₀ ↔ toAbsoluteGalois p x B.root = B.root :=
  (IntermediateField.mem_fixingSubgroup_iff B.F₀ (toAbsoluteGalois p x)).trans
    ((IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (toAbsoluteGalois p x)).trans (by simp))
theorem root_cases (g : GQ) : g B.root = B.root ∨ g B.root = -B.root :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, B.root_sq])
theorem conj_root_ne : Qb.conj B.root ≠ B.root := fun e => B.im_root.ne' (Complex.conj_eq_iff_im.1 (by rw [← Qb.toComplex_conj, e]))
theorem index_E₀ : B.E₀.toSubgroup.index = 2 := Subgroup.index_eq_two_iff.2 ⟨complexConjugation p, fun b => by
  have e := (B.root_cases Qb.conj).resolve_left B.conj_root_ne
  have n : -B.root ≠ B.root := e ▸ B.conj_root_ne
  rcases B.root_cases (toAbsoluteGalois p b) with h | h <;> simp [mem_E₀, complexConjugation, e, h, n]⟩
theorem complexConjugation_notMem_E₀ : complexConjugation p ∉ B.E₀ := by simpa [mem_E₀, complexConjugation] using B.conj_root_ne
theorem auxElement_mem_limitFieldOfE : B.dec g s ∈ B.LimitFieldOfE := (Subgroup.normal_of_index_eq_two B.index_EL_eq_two).conj_mem' (B.dec₀ s)
  (B.split _ (B.toZ.char_inducedPlace 1) ((B.toZ.mem_D_inducedPlace 1).2 ⟨s, B.dec₀_eq ▸ (B.toZ.toAbsoluteGalois_decomposition_eq_local 1 s).symm⟩)) g
theorem dec₀_mem_E₀ : B.dec₀ s ∈ B.E₀ ↔ s (B.j B.root) = B.j B.root := by
  obtain ⟨g, e, h⟩ := B.dec₀_spec s
  rw [mem_E₀, e, toAbsGaloisRat_ofAbsGaloisRat, ← h, B.j.injective.eq_iff]
theorem dec_mem_E₀ : B.dec g s ∈ B.E₀ ↔ ∀ z : PadicAlgCl p, z ^ p ^ 2 = z → s z = z := by
  rw [← BaseAux.quad (c := -B.d₀) (r := B.j B.root) B.odd (by simp [← map_pow, B.root_sq]) (by simpa using B.inert), ← dec₀_mem_E₀, dec_apply]
  exact (Subgroup.normal_of_index_eq_two B.index_E₀).mem_comm_iff.trans (by simp)
theorem place_eq_iff : B.place a = B.place g ↔ ∃ s, a = B.dec₀ s * g := by
  obtain ⟨x, rfl⟩ := mul_left_surjective g a
  rw [place_mul, inv_smul_eq_iff, eq_comm, ← Place.mem_D, mem_D]
  exact exists_congr fun s => by rw [dec_apply, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]
theorem exists_place {w : Place p} (h : w ∈ pPlaces p) : ∃ g ∈ B.E₀, B.place g = w := by
  obtain ⟨g, rfl⟩ : ∃ g, B.place g = w := (Place.char_eq_iff.1 (Eq.trans (B.toZ.place_mem 1) (Eq.symm h))).elim fun g e =>
    ⟨g⁻¹, by rwa [place_eq, inv_inv]⟩
  obtain ⟨s, hs⟩ := BaseAux.exists_moves (c := -B.d₀) (r := B.j B.root) (by simp [← map_pow, B.root_sq]) (by simpa using B.inert)
  by_cases m : g ∈ B.E₀
  exacts [⟨g, m, rfl⟩, ⟨_, (Subgroup.mul_mem_iff_of_index_two B.index_E₀).2 (iff_of_false (mt B.dec₀_mem_E₀.1 hs) m), B.place_eq_iff.2 ⟨s, rfl⟩⟩]
theorem pr_eq_iff_exists_mul : B.pr L g = B.pr L a ↔ ∃ s, ∃ x ∈ L, a = B.dec₀ s * g * x :=
  (CompatibilityTheory.DoubleCoset.eq B.dec₀.toMonoidHom.range L.toSubgroup g a).trans (by simp)
theorem pr_eq_iff_place_mem_prime : B.pr L g = B.pr L a ↔ B.place a ∈ (B.place g).prime L := by
  simp only [pr_eq_iff_exists_mul, mul_assoc]
  exact ⟨fun ⟨s, x, hx, e⟩ => ⟨x⁻¹, inv_mem hx, by rw [← place_mul, B.place_eq_iff.2 ⟨s, e⟩]⟩, fun ⟨x, hx, e⟩ =>
    ((B.place_eq_iff (a := a) (g := g * x⁻¹)).1 (by rw [place_mul, inv_inv, e])).imp fun s e => ⟨_, L.toSubgroup.inv_mem hx, e⟩⟩
variable {B} in theorem PrimesAboveP.emb_spec (v : B.PrimesAboveP L) : v.emb ∈ B.E₀ ∧ B.pr L v.emb = v := by
  refine Classical.epsilon_spec (p := fun g => g ∈ B.E₀ ∧ B.pr L g = v) ?_
  obtain ⟨a⟩ := v
  obtain ⟨g, h, e⟩ := B.exists_place (B.place_mem a)
  exact ⟨g, h, (B.pr_eq_iff_place_mem_prime (a := a)).2 (e ▸ Place.mem_prime_self _ _)⟩
variable {B} in theorem PrimesAboveP.emb_mem (v : B.PrimesAboveP L) : v.emb ∈ B.E₀ := v.emb_spec.1
variable {B} in @[simp] theorem PrimesAboveP.prime_of_embedding_eq (v : B.PrimesAboveP L) : B.pr L v.emb = v := v.emb_spec.2
theorem isReps (L : LimitField p) : IsReps L.toSubgroup (pPlaces p) fun v : B.PrimesAboveP L => B.place v.emb := by
  refine ⟨fun _ => B.place_mem _, fun w hw => ?_, fun u v g hg e => by simpa using (B.pr_eq_iff_place_mem_prime (L := L)).2 ⟨g, hg, e⟩⟩
  obtain ⟨g, -, rfl⟩ := B.exists_place hw
  exact ⟨B.pr L g, B.pr_eq_iff_place_mem_prime.1 (PrimesAboveP.prime_of_embedding_eq _)⟩
instance [B.Over L.toSubgroup] : HasQuad (B.fld L g) := ⟨fun z hz s => (B.dec_mem_E₀ (g := g)).1 (Over.le_E₀ (L := L.toSubgroup) s.2) z hz⟩
theorem finrank_fld : Module.finrank ℚ_[p] (B.fld L g) = (B.place g).locDeg L := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, fixingSubgroup_fld, Subgroup.index_comap]
  exact congrArg _ (Subgroup.ext fun _ => B.mem_D.symm)

theorem emb_eq_iff {t : PadicAbsoluteGaloisGroup₂ p} : s.toAlgHom.comp (B.fld L g).val = t.toAlgHom.comp (B.fld L g).val ↔
    (QuotientGroup.mk (B.dec₀ s * g) : 𝔾 p ⧸ L.toSubgroup) = QuotientGroup.mk (B.dec₀ t * g) := by
  trans s⁻¹ * t ∈ (B.fld L g).fixingSubgroup
  · rw [eq_comm]; simp [AlgHom.ext_iff, AlgEquiv.symm_apply_eq]
  · rw [fixingSubgroup_fld, QuotientGroup.eq]; simp [dec_apply, mul_assoc]

theorem exists_embEquiv (L : LimitField p) : ∃ e : (Σ v : B.PrimesAboveP L, Emb p v.K) ≃ 𝔾 p ⧸ L.toSubgroup,
    ∀ (v : B.PrimesAboveP L) (s : PadicAbsoluteGaloisGroup₂ p), e ⟨v, s.toAlgHom.comp v.K.val⟩ = QuotientGroup.mk (B.dec₀ s * v.emb) := by
  have (K : PField p) (σ : Emb p K) : ∃ s : PadicAbsoluteGaloisGroup₂ p, s.toAlgHom.comp K.val = σ :=
    ⟨.ofBijective (σ.liftNormal (PadicAlgCl p)) (AlgHom.normal_bijective _ _ _ _), AlgHom.ext (σ.liftNormal_commutes (PadicAlgCl p))⟩
  choose l hl using this
  refine ⟨.ofBijective (fun x => QuotientGroup.mk (B.dec₀ (l _ x.2) * x.1.emb)) ⟨?_, ?_⟩, fun v s => B.emb_eq_iff.1 (hl _ _)⟩
  · rintro ⟨u, σ⟩ ⟨v, τ⟩ e
    obtain rfl : u = v := by
      rw [← u.prime_of_embedding_eq, ← v.prime_of_embedding_eq, pr_eq_iff_exists_mul]
      exact ⟨(l _ τ)⁻¹ * l _ σ, _, QuotientGroup.eq.1 e, by simp [mul_assoc]⟩
    exact congrArg _ ((hl _ σ).symm.trans ((B.emb_eq_iff.2 e).trans (hl _ τ)))
  · rintro ⟨g⟩
    obtain ⟨s, x, hx, e⟩ := B.pr_eq_iff_exists_mul.1 (B.pr L g).prime_of_embedding_eq
    exact ⟨⟨B.pr L g, s.toAlgHom.comp (B.pr L g).K.val⟩, (B.emb_eq_iff.1 (hl _ _)).trans
      ((QuotientGroup.mk_mul_of_mem _ hx).symm.trans (congrArg _ e.symm))⟩

theorem side_eq [B.Over L.toSubgroup] (h : g ∈ B.E₀) (s : PadicAbsoluteGaloisGroup₂ p) :
    ArtinSoluble.L.side (s.toAlgHom.comp (B.fld L g).val) = B.side (B.dec₀ s * g) := by
  simp only [ArtinSoluble.L.side, side, decide_eq_decide, mul_mem_cancel_right h, ← dec_one, dec_mem_E₀]
  exact ⟨fun k z hz => k ⟨z, HasQuad.mem z hz⟩ (Subtype.ext hz), fun k z hz => k z (congrArg Subtype.val hz)⟩

def toE : B.LimitFieldOfE.toSubgroup →ₜ* B.E.toSubgroup :=
  ⟨(toAbsoluteGalois p).toMonoidHom.subgroupComap B.E, ((toAbsoluteGalois p).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem inertia_le (hx : x ∈ (B.place g).I) : x ∈ B.LimitFieldOfE := (B.mem_D.1 (Place.I_le_D _ hx)).elim fun _ e => e ▸ B.auxElement_mem_limitFieldOfE

open R.Setting.Aux BaseAux in
theorem exists_isEll : ∃ l, B.IsEll l ∧
    ∀ g (x y : B.LimitFieldOfE.toSubgroup), toAbsoluteGalois p y = toAbsoluteGalois p (g * x * g⁻¹) → (l y).toAdd = B.sign g • (l x).toAdd := by
  have hv := B.toZ.char_inducedPlace 1
  obtain ⟨t, a, h0, h1, h2, h3⟩ := ClassicalResults.anticyclotomic_rank (F := ⊤) (M := B.E.toSubgroup) B.E.isOpen le_top (by simpa using B.index)
    (fun c hc => ⟨trivial, fun h => B.imaginary (by
      obtain ⟨s, rfl⟩ := isComplexConjugation_iff.1 hc
      simpa using (Subgroup.normal_of_index_eq_two B.index).mem_comm h)⟩)
    hv (inf_le_left.trans (B.split _ hv)) (Subgroup.relIndex_eq_one.2 (B.split _ hv)).ge
  let l (c : ℚ_[p]) := (scale c).comp ((a 0).comp B.toE)
  have hl (c x) : (l c x).toAdd = c * (a 0 (B.toE x)).toAdd := rfl
  have cj (c g) (x y : B.LimitFieldOfE.toSubgroup) (e : toAbsoluteGalois p y = toAbsoluteGalois p (g * x * g⁻¹)) : (l c y).toAdd = B.sign g • (l c x).toAdd := by
    rw [hl, hl, sign]
    split_ifs with m
    · rw [show B.toE y = B.toE (⟨g, m⟩ * x * ⟨g, m⟩⁻¹) from Subtype.ext e]; simp
    · rw [h2 0 (toAbsoluteGalois p g) trivial m (B.toE x) (B.toE y) (e.trans (by simp; rfl))]; simp
  let d : PadicAbsoluteGaloisGroup₂ p →ₜ* B.LimitFieldOfE.toSubgroup := ⟨(B.dec 1).toMonoidHom.codRestrict _ fun _ => B.auxElement_mem_limitFieldOfE, (B.dec 1).continuous.subtype_mk _⟩
  let ε := (eps p).comp (B.dec 1)
  have ker (s) (hs : B.dec 1 s ∈ (B.place 1).I) (h : lg (ε s) = 1) : l 1 (d s) = 1 := by
    obtain ⟨k, k0, hk⟩ := (isOfFinOrder_of_lg_eq_one h).exists_pow_eq_one
    exact (pow_eq_one_iff_left k0.ne').1 ((map_pow _ s k).symm.trans (eq_one_of_eps ((l 1).comp d)
      (B.dec_mem_I.1 (map_pow (B.dec 1) s k ▸ pow_mem hs k)) ε (fun _ => B.eps_dec) ((map_pow _ _ _).trans hk)))
  obtain ⟨s, hs⟩ := (B.toZ.mem_D_inducedPlace 1).1 (QPlace.I_le_D _ (h0 0))
  have sI : B.dec 1 s ∈ (B.place 1).I := by
    rw [dec_one, dec₀_eq, place_eq, inv_one, one_smul, B.toZ.dec_mem_I, ← B.toZ.loc_mem_I 1, hs]; exact h0 0
  have s0 : ((a 0 (B.toE (d s))).toAdd : ℚ_[p]) ≠ 0 := by
    rw [show B.toE (d s) = t 0 from Subtype.ext (show toAbsoluteGalois p (B.dec 1 s) = _ by simpa [dec₀_eq])]
    exact PadicInt.coe_ne_zero.2 fun e => (h1 0 0).1 e rfl
  refine ⟨l ((lg (ε s)).toAdd / (a 0 (B.toE (d s))).toAdd), ⟨fun w hw x hx => ?_, fun g x hx => ?_⟩, cj _⟩
  · refine (congrArg (scale _) (show a 0 (B.toE x) = 1 from ?_)).trans (map_one _)
    obtain e | ⟨v, hv, m⟩ := toAbsGaloisRat_eq_one_or_mem_inertia hw hx
    · rw [show B.toE x = 1 from Subtype.ext e, map_one]
    · exact h3 0 v (fun s _ e => hv (by simp [← e])) _ m
  obtain ⟨r, e⟩ := B.mem_D.1 (Place.I_le_D _ hx)
  have : (l 1 (d r)).toAdd * (lg (ε s)).toAdd = (l 1 (d s)).toAdd * (lg (ε r)).toAdd :=
    proportional (I := (B.place 1).I.comap (B.dec 1).toMonoidHom) ((B.place 1).isClosed_I.preimage (B.dec 1).continuous).isCompact
      ((l 1).comp d) (lg.comp ε) ker (B.dec_mem_I.2 (B.dec_mem_I.1 (e ▸ hx))) sI
  rw [← cj _ g x (d r) (by rw [← e, conj_dec, ← dec₀_eq, ← dec_one]; rfl), ← e, eps_dec, ← B.eps_dec (g := 1)]
  refine (tendsto_padicLog_unit (ε r)).trans (congrArg nhds (show (lg (ε r)).toAdd = _ from ?_)).le
  rw [hl, hl] at this
  rw [hl, div_mul_eq_mul_div, eq_div_iff s0]
  linear_combination -this

theorem eq_one_of_unr (a : B.LimitFieldOfE.toSubgroup →ₜ* Multiplicative ℤ_[p]) (h : ∀ (w : Place p) x, x.1 ∈ w.I → a x = 1) (x) : a x = 1 := by
  obtain ⟨b, hb⟩ := BaseAux.descend B.toE (MonoidHom.subgroupComap_surjective_of_surjective _ _ toAbsGaloisRat_surjective) a fun x e => by
    refine IsFiniteZpModule.eq_one (p := p) fun U => ?_
    obtain ⟨y, hy, k⟩ := isFixedField_of_unramOutside (K := B.LimitFieldOfE) (fun g e => by simp [LimitFieldOfE, e]) (isPrimeSet_empty _) (by simp)
      (L := ⟨(U.toSubgroup.comap a.toMonoidHom).map (Subgroup.subtype _), B.LimitFieldOfE.isOpen.isOpenMap_subtype_val _ (U.isOpen.preimage a.continuous)⟩)
      (fun w _ y hy => ⟨⟨y, hy.2⟩, Set.mem_of_eq_of_mem (s := (U : Set _)) (h w ⟨y, hy.2⟩ hy.1) (one_mem U), rfl⟩) x (congrArg Subtype.val e)
    exact (Subtype.ext k : y = x) ▸ hy
  refine (hb x).symm.trans (ClassicalResults.padicInt_character_trivial_of_unramified B.E.isOpen b (fun v y hy => ?_) _)
  rw [← h (.ofQ p v) ⟨ofAbsGaloisRat p y, by simpa [LimitFieldOfE] using y.2⟩ (Place.ofAbsGaloisRat_mem_I_ofQ.2 hy), ← hb]
  exact congrArg b (Subtype.ext (toAbsGaloisRat_ofAbsGaloisRat _).symm)

theorem isEll_unique {l l'} (h : B.IsEll l) (h' : B.IsEll l') : l = l' := by
  obtain ⟨a, ha⟩ := BaseAux.exists_scale (l * l'⁻¹)
  replace ha (x) : a x = 1 ↔ l x = l' x := (ha x).trans mul_inv_eq_one
  refine ContinuousMonoidHom.ext fun x => (ha x).1 (B.eq_one_of_unr a (fun w x hx => (ha x).2 ?_) x)
  by_cases m : w ∈ pPlaces p
  · obtain ⟨g, -, rfl⟩ := B.exists_place m
    exact Multiplicative.toAdd.injective (smul_left_cancel _ (tendsto_nhds_unique (h.log g x hx) (h'.log g x hx)))
  · rw [h.unr w m x hx, h'.unr w m x hx]

def ellHom := Classical.epsilon B.IsEll
theorem ell_eq (h : x ∈ B.LimitFieldOfE) : B.ell x = (B.ellHom ⟨x, h⟩).toAdd := dif_pos h
theorem ellHom_spec : B.IsEll B.ellHom ∧
    ∀ g (x y : B.LimitFieldOfE.toSubgroup), toAbsoluteGalois p y = toAbsoluteGalois p (g * x * g⁻¹) → (B.ellHom y).toAdd = B.sign g • (B.ellHom x).toAdd := by
  obtain ⟨l, h⟩ := B.exists_isEll
  rwa [ellHom, B.isEll_unique (Classical.epsilon_spec ⟨l, h.1⟩) h.1]

theorem continuous_ell : Continuous B.ell := continuous_iff_continuousAt.2 fun x => by
  by_cases h : x ∈ B.LimitFieldOfE
  · exact ((continuousOn_iff_continuous_restrict (f := B.ell) (s := B.LimitFieldOfE)).2 ((continuous_toAdd.comp B.ellHom.continuous).congr fun x =>
      (B.ell_eq x.2).symm)).continuousAt (B.LimitFieldOfE.isOpen.mem_nhds h)
  · exact Filter.EventuallyEq.continuousAt (y := 0) (Filter.mem_of_superset (B.LimitFieldOfE.isClosed.compl_mem_nhds h) fun _ h => dif_neg h)
theorem ell_mul (hx : x ∈ B.LimitFieldOfE) (hy : y ∈ B.LimitFieldOfE) : B.ell (x * y) = B.ell x + B.ell y := by
  rw [B.ell_eq hx, B.ell_eq hy, B.ell_eq (mul_mem hx hy)]; exact map_mul B.ellHom ⟨x, hx⟩ ⟨y, hy⟩
theorem ell_conj (g x : 𝔾 p) : B.ell (g * x * g⁻¹) = B.sign g • B.ell x := by
  have m : g * x * g⁻¹ ∈ B.LimitFieldOfE ↔ x ∈ B.LimitFieldOfE := (Subgroup.normal_of_index_eq_two B.index_EL_eq_two).mem_comm_iff.trans (by simp)
  by_cases h : x ∈ B.LimitFieldOfE
  · rw [B.ell_eq h, B.ell_eq (m.2 h)]; exact B.ellHom_spec.2 g _ _ rfl
  · simp [ell, m, h]
theorem ell_unr {w : Place p} (hw : w ∉ pPlaces p) (hx : x ∈ w.I) : B.ell x = 0 := by
  by_cases h : x ∈ B.LimitFieldOfE
  exacts [(B.ell_eq h).trans (B.ellHom_spec.1.unr w hw ⟨x, h⟩ hx), dif_neg h]
theorem ell_fixed (x : 𝔾 p) : B.ell (ofAbsGaloisRat p (toAbsoluteGalois p x)) = B.ell x := by
  have m : ofAbsGaloisRat p (toAbsoluteGalois p x) ∈ B.LimitFieldOfE ↔ x ∈ B.LimitFieldOfE := by simp [LimitFieldOfE]
  by_cases h : x ∈ B.LimitFieldOfE
  · rw [B.ell_eq h, B.ell_eq (m.2 h), B.ellHom_spec.2 1 ⟨x, h⟩ _ (by simp)]; simp [sign]
  · simp [ell, m, h]
theorem ell_inertia (hx : x ∈ (B.place g).I) : B.ell x = B.sign g • P.padicLogarithm ((eps p x : ℤ_[p]) : ℚ_[p]) := by
  have h := B.inertia_le hx
  rw [B.ell_eq h, ← tendsto_nhds_unique (B.ellHom_spec.1.log g ⟨x, h⟩ hx) (BaseAux.tendsto_padicLog_unit (eps p x)), smul_smul,
    Int.units_mul_self, one_smul]
theorem exists_ell_ne (L : LimitField p) {w : Place p} (hw : w ∈ pPlaces p) : ∃ x ∈ w.I, x ∈ L ∧ B.ell x ≠ 0 := by
  obtain ⟨u, hu⟩ : IsUnit (1 - -p : ℤ_[p]) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (by simpa using PadicInt.p_nonunit (p := p))
  obtain ⟨x, hx, e⟩ := exists_mem_I_eps_eq hw u
  obtain ⟨g, -, rfl⟩ := B.exists_place hw
  have := L.toSubgroup.quotient_finite_of_isOpen L.isOpen
  obtain ⟨n, n0, -, hn⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite x
  refine ⟨_, pow_mem hx n, hn, fun z => ?_⟩
  rw [B.ell_inertia (pow_mem hx n), smul_eq_zero_iff_eq, map_pow, e] at z
  obtain ⟨k, k0, hk⟩ := ((BaseAux.isOfFinOrder_of_lg_eq_one z).of_pow n0.ne').exists_pow_eq_one
  have : (1 + p) ^ k = 1 := Nat.cast_injective (R := ℤ_[p]) (by simpa [hu] using congrArg Units.val hk)
  simp [k0.ne', NeZero.ne p] at this

class HasEll (π : L.toSubgroup →ₜ* G) : Prop where
  ellOn_apply : ∀ x, B.ellOn π (π x) = .ofAdd (B.ell x)

variable (L) in
def ellRestrict [B.Over L.toSubgroup] : L.toSubgroup →ₜ* Multiplicative ℚ_[p] :=
  ⟨.mk' (fun x => .ofAdd (B.ell x)) fun x y => B.ell_mul (Over.le_E x.2) (Over.le_E y.2), B.continuous_ell.comp continuous_subtype_val⟩
theorem hasEll_mk {π : L.toSubgroup →ₜ* G} (l : G →ₜ* Multiplicative ℚ_[p]) (h : ∀ x, l (π x) = .ofAdd (B.ell x)) : B.HasEll π :=
  ⟨Classical.epsilon_spec (p := fun l : G →ₜ* Multiplicative ℚ_[p] => ∀ x, l (π x) = .ofAdd (B.ell x)) ⟨l, h⟩⟩
theorem hasEll_of [B.Over L.toSubgroup] [T2Space G] {π : L.toSubgroup →ₜ* G} (h : Function.Surjective π)
    (k : ∀ x, π x = 1 → B.ell x = 0) : B.HasEll π := (BaseAux.descend π h (B.ellRestrict L) k).elim B.hasEll_mk
theorem hasEll_cl [B.Over L.toSubgroup] (h : pPlaces p ⊆ S) : B.HasEll (toCl L.toSubgroup S) := by
  obtain ⟨a, ha⟩ := BaseAux.exists_scale (B.ellRestrict L)
  obtain ⟨f, hf⟩ := Cl.exists_lift (S := S) (fun _ n => (not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p)) n)).imp fun U k =>
    ⟨k, IsFiniteZpModule.exists_pow_mem U⟩) a fun w hw x hx => (ha x).2 (B.ell_unr (Set.notMem_subset h hw) hx)
  exact B.hasEll_of (toCl_surjective _ _) fun x e => (ha x).1 (by rw [← hf, e, map_one])
theorem hasEll_torus [B.Over L.toSubgroup] (h : pPlaces p ⊆ S) : B.HasEll (toTorus L.toSubgroup S) := 
  B.hasEll_mk (Torus.lift (B.ellOn (toCl L.toSubgroup S))) (B.hasEll_cl h).1
instance [B.Over L.toSubgroup] [h : Fact (IsLevel L.toSubgroup S)] : B.HasEll (toCl L.toSubgroup S) := B.hasEll_cl h.1.2
instance [B.Over L.toSubgroup] [h : Fact (IsLevel L.toSubgroup S)] : B.HasEll (toTorus L.toSubgroup S) := B.hasEll_torus h.1.2

variable [IsFiniteZpModule p G] (π : L.toSubgroup →ₜ* G) [B.HasEll π]

def edgeAt (h : Z ⊆ pPlaces p) (ne : Z.Nonempty) : Edge p G :=
  .of (B.ellOn π) (unitsIn π Z) (IsFiniteZpModule.subgroup _ (isClosed_unitsIn π h)) (by
    obtain ⟨w, hw⟩ := ne
    obtain ⟨x, hx, hL, n⟩ := B.exists_ell_ne L (h hw)
    exact ⟨π ⟨x, hL⟩, Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨⟨x, hL⟩, hx, rfl⟩), by rw [HasEll.ellOn_apply]; exact n⟩)

def edge : Edge p G := B.edgeAt π subset_rfl ⟨_, B.place_mem 1⟩

@[simp] theorem edge_ℓ : (B.edge π).ℓ = B.ellOn π := rfl
@[simp] theorem edge_D : (B.edge π).D = unitsIn π (pPlaces p) := rfl

end Base
end ArtinSoluble.L
