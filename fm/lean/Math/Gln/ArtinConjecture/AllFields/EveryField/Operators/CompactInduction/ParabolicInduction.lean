import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.HNNExtension
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.EF.Op.Th
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Sh Sh.Par BlockPoles Function Topology
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (T : Set (Pl K))
  (δ : Fin N → (Af K)ˣ →* Rˣ) (B : Blk N M K) {J : Subgroup (GA K M)} (W : Rep.{0} R J)

structure IsSub {Q : Subgroup (GA K N)} (σ : Representation R Q W) : Prop where
  mem : ∀ b, b ∈ Q ↔ ∃ g ∈ J, ∃ t, B.IsTri X (part T b) g t
  act : ∀ (q : Q) (g : J) t, B.IsTri X (part T q.1) g t → ∀ w, σ q w = ((X.wt T δ t)⁻¹ * nu R X B g).val • W.ρ g w

variable {T δ B}

theorem exists_sub (fin : B.V.Finite) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (co : IsCompactOpenSubgroupAt B.V J) (h : IsSmoothRep W) [Module.Finite R W] :
    ∃ (Q : Subgroup (GA K N)) (σ : Representation R Q W), IsSub X T δ B W σ ∧ IsClosed (Q : Set (GA K N)) ∧ ∃ V ∈ 𝓝 (1 : GA K N), ∀ q : Q, part T q.1 ∈ V → σ q = 1 := by
  obtain ⟨π, τ, cπ, cτ, k⟩ := exists_proj X fin
  obtain ⟨χ, lc, e⟩ : ∃ χ : blockParabolicSubgroup₃ B →* Rˣ, IsLocallyConstant χ ∧ ∀ b, (X.wt T δ (τ b))⁻¹ * nu R X B (π b) = χ b :=
    ⟨((X.wt T δ).comp τ)⁻¹ * (nu R X B).comp π, ((wt_smooth X nil sm).comp_continuous cτ).inv.mul ((nu_smooth X fin nil).comp_continuous cπ), fun _ => rfl⟩
  obtain ⟨P, cl, mem⟩ : ∃ P : Subgroup (GA K N), IsClosed (P : Set (GA K N)) ∧ ∀ b, b ∈ P ↔ ∃ m, π ⟨b, m⟩ ∈ J :=
    ⟨(J.comap π).map (blockParabolicSubgroup₃ B).subtype, isClosed_parabolic.isClosedMap_subtype_val _ (co.compact.isClosed.preimage cπ), by simp⟩
  let i : P →* blockParabolicSubgroup₃ B := Subgroup.inclusion fun b m => ((mem b).1 m).1
  let j : P →* J := (π.comp i).codRestrict J fun b => ((mem b).1 b.2).2
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have cj : Continuous j := (cπ.comp ci).subtype_mk _
  obtain ⟨A, eA⟩ : ∃ A : Representation R P W, ∀ b, A b = (χ (i b)).val • W.ρ (j b) :=
    ⟨⟨⟨fun b => (χ (i b)).val • W.ρ (j b), by simp⟩, by simp only [map_mul, Units.val_mul, smul_mul_smul_comm, implies_true]⟩, fun _ => rfl⟩
  refine ⟨P.comap (part T), A.comp ((part T).subgroupComap P), ⟨fun b => (mem _).trans ⟨fun ⟨m, n⟩ => ⟨_, n, _, k ⟨_, m⟩⟩, fun ⟨g, n, t, h⟩ =>
    ⟨tri_mem h, (tri_unique h (k ⟨_, tri_mem h⟩)).1 ▸ n⟩⟩, fun q ⟨g, n⟩ t h w => ?_⟩, cl.preimage (continuous_part T), ?_⟩
  · have m := tri_mem h
    obtain ⟨rfl, rfl⟩ : g = _ ∧ _ := tri_unique h (k ⟨_, m⟩)
    rw [MonoidHom.comp_apply, eA, e]; rfl
  have fix : ∀ᶠ g in 𝓝 1, W.ρ g = 1 := by
    obtain ⟨s, sp⟩ := Module.Finite.fg_top (R := R) (M := W)
    exact (s.eventually_all.2 fun v _ => h v).mono fun g e => LinearMap.ext_on sp e
  have : ∀ᶠ b in 𝓝 1, A b = 1 := by
    filter_upwards [(lc.comp_continuous ci).eventually_eq 1, (cj.tendsto' 1 1 j.map_one).eventually fix] with b (x : χ _ = χ _) y
    simp [eA, x, y]
  obtain ⟨V, m, s⟩ := (mem_nhds_subtype _ _ _).1 this
  exact ⟨V, m, fun q n => @s ((part T).subgroupComap P q) n⟩

variable {X W} {Q : Subgroup (GA K N)} {σ : Representation R Q W} (S : IsSub X T δ B W σ)
include S

theorem IsSub.off (g) : part Tᶜ g ∈ Q := (S.mem _).2 ⟨1, J.one_mem, 1, by simp [part_part, tri_one]⟩

variable (fin : T.Finite) (le : B.V ⊆ T)
include fin le

theorem IsSub.mem_top_apply_one_of_isPar {F : GA K N → (compactInductionFunctor R B.V J).obj W} (h : IsPar X T B δ _ F) : Mem σ ⊤ fun a => (F a).1 1 := by
  have eqv {b g t} (k : B.IsTri X b g t) (a) : ((X.wt T δ t)⁻¹ * nu R X B g).val • (F (a * b)).1 (g⁻¹ * 1) = (F a).1 1 := congr($(h.eqv k a).1 1)
  have lc := ArtinAllFields.Cx.Ind.lc_of_smooth h.sm
  obtain ⟨ι, cι, hι⟩ := exists_levi X (fin.subset le)
  choose D c z using fun v : (compactInductionFunctor R B.V J).obj W => v.2.2.2
  have cp : IsCompact (cong 1 K N : Set (GA K N)) := isCompact_cong
  refine ⟨fun q _ a => ?_, lc.comp fun v => v.1 1, _, cp.mul (((finite_image lc cp).isCompact_biUnion fun v _ => c v).image cι), fun a n => ?_⟩
  · obtain ⟨g, m, t, k⟩ := (S.mem _).1 q.2
    rw [S.act q ⟨g, m⟩ t k, ← h.off a, ← eqv k (part T a), ← map_mul, h.off, ← (F (a * q)).2.1 (g, ⟨g, m⟩, 1) ⟨k.at_, rfl⟩ (g⁻¹ * 1)]
    simp only [one_smul, mul_one, inv_mul_cancel]
  obtain ⟨b, m, i⟩ := BorelIwasawa.iwasawa a
  obtain ⟨g, t, k⟩ := exists_tri X (fin.subset le) (borel_le_parabolic m)
  by_contra no
  refine n ?_
  rw [← eqv k a, mul_one, z _ _ fun j e d => no ⟨⟨b * ι (g⁻¹ * j.1), (S.mem _).2 ⟨_, ?_, _, tri_on (tri_mul k (hι _).2) le⟩⟩, trivial,
    _, i, _, ⟨_, Set.mem_biUnion ⟨_, i, rfl⟩ d, rfl⟩, mul_assoc ..⟩, smul_zero]
  rw [map_mul, map_inv, k.at_, mul_inv_cancel_left, e.1]; exact j.2.1.2

theorem IsSub.exists_par (nil : IsNilpotent (p : R)) {f} (h : Mem σ ⊤ f) : ∃ F : GA K N → (compactInductionFunctor R B.V J).obj W, IsPar X T B δ _ F ∧ ∀ a, (F a).1 1 = f a := by
  replace fin := fin.subset le
  obtain ⟨ι, cι, hι⟩ := exists_levi X fin
  have eqv {b t} (g : J) (k : B.IsTri X b g t) (a) : ((X.wt T δ t)⁻¹ * nu R X B g).val • W.ρ g (f (a * b)) = f a := by
    rw [← h.eqv ⟨b, (S.mem _).2 ⟨_, g.2, _, tri_on k le⟩⟩ trivial a, S.act _ g _ (tri_on k le), wt_part, Set.inter_self]
  have off (a) : f (part T a) = f a := by
    rw [← h.eqv ⟨_, S.off a⟩ trivial, S.act _ 1 1 (by simp [part_part, tri_one])]; simp [part_mul_compl]
  have this (a) : ∃ v : (compactInductionFunctor R B.V J).obj W, ∀ y, v.1 y = (nu R X B y).val • f (a * ι y) := by
    obtain ⟨C, c, s⟩ := h.cpt
    obtain ⟨π, τ, cπ, -, k⟩ := exists_proj X fin
    refine ⟨⟨fun y => (nu R X B y).val • f (a * ι y), fun j e y => ?_, ?_, π '' {b | part T a * b.1 ∈ part T '' C}, .image ?_ cπ, fun y no => ?_⟩, fun _ => rfl⟩
    · dsimp only
      rw [← eqv j.2.1 (e.1 ▸ (hι j.1).2) (a * ι y), ← e.1, nu_part X fin, e.2]; simp [mul_assoc, smul_smul]
    · filter_upwards [(nu_smooth X fin nil).eventually_eq 1, ((conj_nhds a).comp (cι.tendsto' 1 1 ι.map_one)).eventually h.smooth] with x u v y
      rw [← v (a * ι y)]; simp [u, mul_assoc]
    · exact ((Homeomorph.mulLeft (part T a)).isClosedEmbedding.comp isClosed_parabolic.isClosedEmbedding_subtypeVal).isCompact_preimage (c.image (continuous_part T))
    refine smul_eq_zero_of_right _ (by_contra fun n => ?_)
    obtain ⟨q, -, m⟩ := s _ n
    obtain ⟨g, mg, t, tr⟩ := (S.mem _).1 q.2
    have tr' := tri_mul (tri_on (hι y).2 le) tr
    refine no (y⁻¹ * (part B.V y * g), ⟨g, mg⟩, 1) ⟨by simp [part_part, tr.at_], rfl⟩ ⟨⟨_, tri_mem tr'⟩, ⟨_, m, by simp only [map_mul, mul_assoc]⟩, ?_⟩
    rw [← (tri_unique tr' (k ⟨_, tri_mem tr'⟩)).1, mul_inv_cancel_left]
  choose F e using this
  refine ⟨F, ⟨fun a => Subtype.ext (funext fun y => ?_), fun {b g t} k a => Subtype.ext (funext fun y => ?_),
    h.smooth.mono fun x k a => Subtype.ext (funext fun y => by rw [e, e, mul_assoc, k])⟩, fun a => by simp [e]⟩
  · rw [e, e, ← off, ← off (a * _)]; simp only [map_mul, part_part, Set.inter_self]
  change ((X.wt T δ t)⁻¹ * nu R X B g).val • (F (a * b)).1 (g⁻¹ * y) = _
  rw [e, e, ← eqv (b := ι y⁻¹ * b * ι (g⁻¹ * y)) (t := t) 1 (by simpa [k.at_, mul_assoc] using tri_mul (tri_mul (hι y⁻¹).2 k) (hι (g⁻¹ * y)).2) (a * ι y)]
  simp [smul_smul, mul_assoc, mul_comm (nu R X B y).val]

theorem IsSub.thick (nil : IsNilpotent (p : R)) (h : Thick p (.of (rep σ ⊤))) : Thick p ((par X T δ B).obj ((compactInductionFunctor R B.V J).obj W)) := by
  obtain ⟨Φ, e⟩ : ∃ Φ : indSub (parRel X T δ B) ((compactInductionFunctor R B.V J).obj W) →ₗ[R] fns σ ⊤, ∀ F a, (Φ F).1 a = (F.1 a).1 1 :=
    ⟨⟨⟨fun F => ⟨_, S.mem_top_apply_one_of_isPar fin le ((mem_par fin le).1 F.2)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (thick_congr Φ ⟨fun F F' k => Subtype.ext (funext fun a => Subtype.ext (funext fun y => ?_)), fun f => ?_⟩
    fun g F => Subtype.ext (funext fun a => by rw [rep_apply, e, e]; rfl)).2 h
  · obtain ⟨ι, -, hι⟩ := exists_levi X (fin.subset le)
    have this (F) : ((X.wt T δ 1)⁻¹ * nu R X B (part B.V y)).val • (Φ F).1 (a * ι y) = (F.1 a).1 y := by
      rw [e, ← inv_mul_cancel (part B.V y)]
      exact congr($(((mem_par fin le).1 F.2).eqv (hι y).2 a).1 (part B.V y)).trans (apply_part (fun b => by simp [part_part]) (F.1 a).2 y)
    rw [← this, ← this, k]
  · obtain ⟨F, m, k⟩ := S.exists_par fin le nil f.2
    exact ⟨⟨F, (mem_par fin le).2 m⟩, Subtype.ext (funext fun a => (e ..).trans (k a))⟩

end ArtinAllFields.EF.Op.Th
