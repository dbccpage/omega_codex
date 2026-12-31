import Gln.GaussianModel.ArthurParameters.Tower.VectorClass
import Gln.GaussianModel.ArthurParameters.Tower.Poles
import Gln.GaussianModel.ArthurParameters.Tower.Lift.FibreRegularity

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Spectator Function Axes Pairing Descent Filter
open scoped RamanujanBound.Pairing.Corner

noncomputable section

set_option linter.unusedSectionVars false

variable {k : Type} [Field k] {q : ℕ} {X P : Variety k} {𝔏 ℜ : (base k q).Alg} {𝒜 : X.Alg} {R : Type} [Ring R]

theorem HasPoles.of_iso {C : Type*} [Category C] [Preadditive C] {U : C ⥤ ModuleCat.{0} R} [U.Additive] {M N : GrMod 𝒜.deg C} {r h y b}
    (p : HasPoles (plain N) U r h y b) (i : M ≅ N) : HasPoles (plain M) U r h y b := by
  obtain ⟨P, _, σ, y', eq, op, poles, higher⟩ := p
  let f := GrMod.modMap U (plainMap i.hom)
  let e := LinearEquiv.ofBijective f.hom ⟨(GrMod.injective_modMap ..).2 fun a => ((GrMod.eval _ _ a ⋙ U).mapIso i).toLinearEquiv.injective,
    (GrMod.surjective_modMap ..).2 fun a => ((GrMod.eval _ _ a ⋙ U).mapIso i).toLinearEquiv.surjective⟩
  refine ⟨P.comap f.hom, inferInstance, σ, y', eq, fun r m h => ?_, fun b x h => by simpa only [Submodule.mem_comap, map_smul] using poles b _ (f.map_mem h),
    fun j lt b x h => (X.congrH _ (e.ofSubmodule' P)).map_eq_zero_iff.1 ((map_smul ..).trans (higher j lt b _ ?_))⟩
  · rw [Submodule.mem_comap, GrMod.modMap_op]; exact op r _ h
  · exact (Mod.mapH (M := Mod.sub _ (P.comap f.hom)) (N := Mod.sub _ P) ⟨(e.ofSubmodule' P).toLinearMap, f.map_mem⟩ _).map_mem h

theorem Segre.off_of_forall [BigLength R] (c : Segre q X) {Q : (c.big 𝒜 ℜ).Large R} {y} {n : ℕ} (h : ∀ l : Fin (q + 1), Off (central _ (elementT X l ^ n * y)) Q) :
    Off (central _ y) Q := fun K e i j =>
  Faint.of_mem (S := {algebraMap _ _ (elementT X (c.label i) ^ n * y) * (c.big 𝒜 ℜ).x i}) (n := n + 1) (by rintro _ rfl; rw [← map_mul]; exact Algebra.commutes _)
    (by rintro _ rfl; exact h _ K e i j) (Ideal.mem_span_singleton'.2 ⟨algebraMap _ _ ((y * (X.fst _).ring (c.S.val i)) ^ n), by
      simp only [← map_mul, ← map_pow]; congr 1; ring⟩)

variable [X.Projective]

theorem exists_finset_sup {ι : Type} (I : ι → Ideal X.A) : ∃ S : Finset ι, ⨆ i, I i ≤ ⨆ i ∈ S, I i := by
  classical
  obtain ⟨_, ⟨S, rfl⟩, h⟩ := (wellFounded_gt (α := Ideal X.A)).has_min (.range fun S : Finset ι => ⨆ i ∈ S, I i) (Set.range_nonempty _)
  exact ⟨S, iSup_le fun i => by_contra fun n => h _ ⟨insert i S, Finset.iSup_insert ..⟩ (right_lt_sup.2 n)⟩

variable (𝔏 ℜ 𝒜) in
theorem exists_poles (c : Segre q X) {Z : Set X.Point} (B : X.PoleBound Z c.S.deg) {σ : Z → X.Form} (hσ : ∀ w, (σ w).val ∉ w.1.ideal) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ d : ℕ, ∀ w ∈ Z, ∀ j b : ℕ, ε * b + d ≤ j * B.m → ∃ y : X.Form, y.deg = ((d + j) * B.m) • c.S.deg ∧ y.val ∉ w.ideal ∧
    ∀ {E : Type} [SmallCategory E] [Preadditive E] {R : Type} [Ring R] (V : Values 𝔏 𝒜 E) (U : E ⥤ ModuleCat.{0} R) [U.Additive], (∀ w, Splits (V.el U) (σ w)) →
      (∀ N, B.Holds ε ((V.el U).obj N)) → ∀ {N : Spectator.Sheaf 𝔏} (α : N.Second ℜ) (t : (X.prod (base k q)).A),
      HasPoles (plain (V.total α)) U c.r c.coords.S.deg (t * (X.fst _).ring y.val) b := by
  choose i hi using fun w : Z => B.avoids w w.2
  choose n τ mem hτ using fun w : Z => ((c.polarises.nsmul B.pos.ne').ample.eventually_generated (-(σ w).deg)).exists.imp fun _ h => h w.1
  choose d H using fun w => eventually_atTop.1 (eventually_hasPoles 𝔏 ℜ 𝒜 (σ := σ w * ⟨_, τ w, mem w⟩) c ⟨_, _, B.mem (i w)⟩ B.pos rfl (add_neg_cancel_left ..) hε B.D B.C)
  obtain ⟨S, le⟩ := exists_finset_sup fun w => Ideal.span {B.σ (i w) * ((σ w).val * τ w)}
  refine ⟨S.sup d, fun w hw j b l => ?_⟩
  obtain ⟨v, m, ne⟩ : ∃ v ∈ S, B.σ (i v) * ((σ v).val * τ v) ∉ w.ideal := by
    by_contra! h
    exact w.isPrime.mul_notMem (hi ⟨w, hw⟩) (w.isPrime.mul_notMem (hσ ⟨w, hw⟩) (hτ ⟨w, hw⟩))
      (le.trans (iSup₂_le fun v m => (Ideal.span_singleton_le_iff_mem _).2 (h v m)) (Submodule.mem_iSup_of_mem ⟨w, hw⟩ (Ideal.subset_span rfl)))
  obtain ⟨a, a', deg, H⟩ := H v _ (Finset.le_sup m) j b l
  exact ⟨_, deg, w.isPrime.mul_notMem (fun h => ne (Ideal.mul_mem_right _ _ (w.isPrime.mem_of_pow_mem a h))) fun h => ne (Ideal.mul_mem_left _ _ (w.isPrime.mem_of_pow_mem a' h)),
    fun V U _ split poles => H V U ((split v).mul _) (poles · _)⟩

variable (𝒜 ℜ) in
abbrev Segre.line (c : Segre q X) (L : X.System (Fin 2)) : (c.big 𝒜 ℜ).Line :=
  ⟨(X.fst _).deg L.deg, central _ ((X.fst _).ring (L.val 0)), central _ ((X.fst _).ring (L.val 1)), (c.toBase 𝒜 ℜ).mem (L.mem 0), (c.toBase 𝒜 ℜ).mem (L.mem 1), fun j =>
    (Ideal.radical_le_radical_iff.2 L.irr_le (c.polarises.mem_radical (c.S.mem j))).imp fun m h => by
      rw [← map_pow, mul_pow, mul_comm, map_mul, ← map_pow]
      refine Ideal.mul_mem_left _ _ ((Ideal.span_le (I := .comap (algebraMap X.A (box 𝒜 ℜ).B)
        (.span {algebraMap X.A _ (L.val 0), algebraMap X.A _ (L.val 1)}))).2 (Set.range_subset_iff.2 (Fin.forall_fin_two.2 ?_)) h)
      exact ⟨Ideal.subset_span (.inl rfl), Ideal.subset_span (.inr rfl)⟩⟩

section

variable {K : Type} [Field K] {D : LenCat K} {s b : ℕ} {L : Fin s → X.System (Fin 2)} {S : Finset X.G} {M : ℝ} {η : ℕ → ℝ} {ρ : ℕ → ℕ} {T : Fin s → Bool → Finset K}
  {Y : Descent.Cube s ⥤ GrMod ℜ.deg (GrMod 𝒜.deg D)}

abbrev IsCube.nest (h : IsCube L S b M η ρ T Y) : Descent.Cube s ⥤ GrMod (box 𝒜 ℜ).deg D where
  obj v := Balanced.nest (h.glues v).scalar
  map f := Balanced.nestMap _ _ (Y.map f)
  map_id v := GrMod.hom_ext fun a => congr((($(Y.map_id v)).app a.2).app a.1)
  map_comp f g := GrMod.hom_ext fun a => congr((($(Y.map_comp f g)).app a.2).app a.1)

theorem IsCube.act (h : IsCube L S b M η ρ T Y) (v j) {g g' x} (m : x ∈ X.deg (g' - g)) :
    (h.nest.obj v).act (g, j) (g', j) (algebraMap _ _ ((X.fst (base k q)).ring x)) =
      (((Y.obj v).obj j).restrict (𝒜' := X.deg) (.id _) (algebraMap X.A 𝒜.B) fun _ _ => 𝒜.algebraMap_mem).act g g' x := by
  rw [algebraMap_fst, GrMod.restrict_act _ _ _ _ m]; exact Balanced.act_inl (h.glues v).scalar g g' j _

theorem IsCube.roofs_of_isCube {c : Segre q X} (h : IsCube L ((Finset.Iic b).image (· • c.S.deg)) b M η ρ T Y) (e : Enlargement D) :
    Roofs c.coords e (fun i => c.line ℜ 𝒜 (L i)) b M η ρ T h.nest := by
  have mem {d : ℕ} (le : d ≤ b) : d • c.S.deg ∈ if 0 ≤ (d : ℤ) ∧ (d : ℤ) ≤ b then (Finset.Iic b).image (· • c.S.deg) else ∅ := by
    rw [ite_eq_left (by omega)]; exact Finset.mem_image_of_mem _ (Finset.mem_Iic.2 le)
  refine ⟨fun v d => ?_, fun d le => ?_, (h.roofs 0).disjoint, (h.roofs 0).card, fun v i σ side ⟨g, j⟩ => ?_, fun i u v f st d le => ?_⟩
  any_goals rw [c.nsmul_deg]
  · refine (h.glues v).bijOn e (fun j => ((elements c.toCoords _ e.F).saturated_iff).1 fun a => ?_) _ d
    exact (isIso_toH₀ (toAlg c.toCoords 𝒜) (c.S.fits c.polarises) e (N := (Y.obj v).obj j) ((h.roofs j).saturated v) a).1
  · exact (h.roofs d).size _ (mem le)
  · rw [show ((g, j) + (c.line ℜ 𝒜 (L i)).deg : (X.prod (base k q)).G) = (g + (L i).deg, j) from Prod.ext rfl (add_zero j),
      h.act v j (by simpa using (L i).mem 0), h.act v j (by simpa using (L i).mem 1)]
    exact ⟨((h.roofs j).onRoots v i σ side g).1, ((h.roofs j).onRoots v i σ side g).2⟩
  · exact (h.roofs d).near i u v f st _ (mem le)

end

variable [P.Projective] {Γ Ω : Type} [Group Γ] {π : P.Covering Γ} [π.Smooth] [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ]
  (𝒪 : π.Operators 𝒞) {f : Map X P} {s : ℕ}

variable (𝔏) in
theorem exists_descend (p : ℕ) [Fact p.Prime] [CharP k p] [Infinite k] (flat : f.FlatOn .univ) (inj : Function.Injective f.deg)
    (L : Fin s → X.System (Fin 2)) {H : X.G} (hH : X.Polarises H) {g : Fin s → P.G} {J : Fin s → Finset (Fin s)} (hJ : ∀ v, v ∈ J v)
    (hg : ∀ v, f.deg (g v) = ∑ i ∈ J v, (L i).deg) {Z : Set X.Point} (hZ : ∀ w, f.pt w ∈ π.Z → Average.Generic L w → w ∈ Z) (acyclic : Acyclic ℜ (1 : ℤ)) (cost : ℕ) :
    ∃ n ≠ (0 : ℕ), ∃ ε > 0, ∃ b, ∀ (B : X.PoleBound Z (n • H)) (σ : Z → X.Form), (∀ w, (σ w).val ∉ w.1.ideal) → ∃ S j₀, ∀ M, ∀ δ > 0, ∃ η W : ℕ → ℝ, (∀ i, 0 < η i) ∧
      ∀ {K : Type} [Field K] [Algebra k K] {D : LenCat K} {l} (Φ : Corner 𝔏 𝒪 f B ε σ l D) {N : Spectator.Sheaf 𝔏} (α : N.Second ℜ) {Y ρ T},
      IsCube L S j₀ M η ρ T Y → (Y.obj .corner ≅ α.family.map Φ.Φ) → ∃ cl : Bundle ℜ → P.Point → P.Mod → 𝒞 → ℝ,
        (∀ {n} (θ : Fin n → _), IsRound cost θ → IsNear π g b δ (W (ρ s)) (vector θ cl)) ∧
        ∀ W n (N' : ℕ → _), (∀ s, IsSections α W ((s + 1) * n) (N' s)) → ∀ x V A, cl W x V A = extra q fun s => l ((N' s).twist 0) x V A := by
  obtain ⟨n, gen, n0⟩ := ((hH.ample.eventually_generated 0).and (Filter.eventually_ne_atTop 0)).exists
  obtain ⟨S, hS⟩ := gen.exists_system (d := X.dim + 1 + 1) (by omega)
  rw [zero_add] at hS
  obtain ⟨c, hc⟩ := (exists_segre ⟨_, S, hS ▸ hH.nsmul n0⟩ q).imp fun _ h => h.trans hS
  obtain ⟨ε, hε, scale⟩ := exists_scale c.r
  obtain ⟨b, scaled⟩ := exists_vector ℜ c 𝒪 flat inj cost
  refine ⟨n, n0, ε, hε, b, hc ▸ fun B σ hσ => ?_⟩
  obtain ⟨d, poles⟩ := exists_poles 𝔏 ℜ (𝒪.toAlg.comap f) c B hσ hε.le
  obtain ⟨b₁, j, le, D⟩ := exists_descent c.coords p (c.regular (acyclic_of_resolvable (𝒪.comap f flat).resolvable c.polarises) acyclic)
    (fun i => c.line ℜ (𝒪.toAlg.comap f) (L i)) scale B.pos d
  refine ⟨(Finset.Iic b₁).image (· • c.S.deg), b₁, fun M δ hδ => ?_⟩
  obtain ⟨η, W, pos, D⟩ := D M δ hδ
  refine ⟨η, W, pos, fun {K} _ _ C l Φ N α Y ρ T cube iso => ?_⟩
  have e := C.enlarge
  obtain ⟨A, Q, ext, descends, off, inv⟩ := D e _ ρ T (cube.roofs_of_isCube e)
  replace iso : cube.nest.obj .corner ≅ Φ.values.total α := ⟨Balanced.nestMap _ _ iso.hom, Balanced.nestMap _ _ iso.inv,
    GrMod.hom_ext fun a => congr((($(iso.hom_inv_id)).app a.2).app a.1), GrMod.hom_ext fun a => congr((($(iso.inv_hom_id)).app a.2).app a.1)⟩
  have far : Far c 𝒪 Q := fun w hw => by
    by_cases h : Average.Generic L w
    · obtain ⟨y, deg, ne, H⟩ := poles w (hZ w hw h) j b₁ le
      exact ⟨y, .inl ⟨ne, c.off_of_forall (n := (d + j) * B.m) fun i => off _ ((X.prod _).mul_mem (baseCoordinate_pow_mem_deg i _) ((X.fst _).map_mem y.mem)
        (by rw [c.nsmul_deg, ← deg]; exact Prod.ext (zero_add _) (add_zero _))) ((H Φ.values e.F (Φ.splits e) (Φ.poles · e) α _).of_iso iso) _ rfl⟩⟩
    simp only [Average.Generic, not_forall] at h
    obtain ⟨u, mem, ne⟩ := h
    obtain ⟨g, cl, deg⟩ := Covering.Operators.aeval_lines_mem L u ne
    refine ⟨⟨g, _, deg⟩, .inr ⟨mem, inv _ ((AddSubmonoid.closure_le (S := .comap (X.fst (base k q)).deg (.closure (.range fun i => (X.fst (base k q)).deg (L i).deg)))).2
      (Set.range_subset_iff.2 fun i => AddSubmonoid.subset_closure ⟨i, rfl⟩) cl) _ ?_⟩⟩
    rintro ⟨a, j⟩ ⟨b, j'⟩ w
    obtain rfl : j = j' := (zero_add j).symm.trans (congrArg Prod.snd w)
    obtain rfl : g = b - a := eq_sub_of_add_eq (congrArg Prod.fst w)
    exact (congrArg IsIso (cube.act _ j deg)).mpr ((cube.roofs j).generic u ne a b deg)
  refine ⟨cls c 𝒪 flat inj A.obj, fun θ round => isNear_of_descends c 𝒪 flat inj (scaled round e.R) (fun i => c.line ℜ _ (L i)) hJ
    (fun v => (congrArg _ (hg v)).trans (map_sum ..)) descends, fun W n N' S x V a => ?_⟩
  rw [← c.extra (f := (cls c 𝒪 flat inj · W x V a)) (fun t u v => congr($(cls_ext c 𝒪 flat inj t u v) W x V a)) A.2 n]
  exact congrArg _ (funext fun s => by rw [← far.cls c 𝒪 flat inj (ext.iso₂ ((GrMod.mapCoefficientsFunctor _ e.F ⋙ Axes.of _ e.R).mapIso iso)) A.2, ← Φ.cls_total c flat inj e hσ (S s)]; rfl)

end

end ArthurParameters.Tower
