import Gln.ArtinConjecture.AllFields.Chains.Orbits
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
noncomputable section
open scoped Classical
open CategoryTheory Limits Representation
namespace ArtinAllFields.Ch.Syzygy₂
attribute [-simp] Subgroup.coe_subtype
variable {R G G' M N N' : Type} [CommRing R] [Group G] [Group G'] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']

theorem acyclic (ρ : Representation R G M) (j : M →ₗ[R] G →₀ M) (eqv : ∀ g x, j (ρ g x) = (j x).mapDomain (· * g⁻¹))
    (sum : ∀ x, ((j x).sum fun g y => ρ g⁻¹ y) = x) (n : ℕ) : IsZero (groupHomology (.of ρ) (n + 1)) := by
  let ι := (⊥ : Subgroup G).subtype
  let σ : Representation R (⊥ : Subgroup G) M := ρ.comp ι
  have z := (isZero_groupHomology_succ_of_subsingleton (.of σ) n).of_iso (groupHomology.indIso ⊥ _ _)
  let s : Rep.of ρ ⟶ Rep.ind ι (.of σ) := Rep.ofHom (σ := ind ι σ) ⟨Finsupp.lsum R (IndV.mk ι σ) ∘ₗ j, fun g => LinearMap.ext fun x => by
    show (j (ρ g x)).sum (fun g y => IndV.mk ι σ g y) = ind ι σ g ((j x).sum fun g y => IndV.mk ι σ g y)
    rw [eqv, Finsupp.sum_mapDomain_index_inj (mul_left_injective _), map_finsuppSum]
    exact Finsupp.sum_congr fun _ _ => (ind_mk ..).symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Rep.ind ι (.of σ) ⟶ .of ρ, ∀ g y, r.hom (IndV.mk ι σ g y) = ρ g⁻¹ y :=
    ⟨(Rep.indResHomEquiv ι (.of σ) (.of ρ)).symm (𝟙 _), fun g y => by simp [Rep.indResHomEquiv]⟩
  have : s ≫ r = 𝟙 _ := by
    ext x
    show r.hom ((j x).sum fun g y => IndV.mk ι σ g y) = x
    simp only [map_finsuppSum, hr, sum]
  exact @IsZero.of_mono _ _ _ _ _ ((groupHomology.functor R G (n + 1)).map s) (SplitMono.map ⟨r, this⟩ _).mono z

theorem shift {α : Representation R G M} {β : Representation R G N} {γ : Representation R G N'} (f : α.IntertwiningMap β) (g : β.IntertwiningMap γ)
    (inj : Function.Injective f) (ex : Function.Exact f g) (su : Function.Surjective g) (z : ∀ n, IsZero (groupHomology (.of β) (n + 1))) :
    (∀ n, IsZero (groupHomology (.of γ) (n + 1 + 1)) ↔ IsZero (groupHomology (.of α) (n + 1))) ∧
    (IsZero (groupHomology (.of γ) 1) ↔ ∀ x, Coinvariants.mk β (f x) = 0 → Coinvariants.mk α x = 0) := by
  let X : ShortComplex (Rep R G) := .mk (Rep.ofHom f) (Rep.ofHom g) (by ext x; exact ex.apply_apply_eq_zero x)
  have h : X.ShortExact := .mk' ((forget₂ _ (ModuleCat R)).reflects_exact_of_faithful _ ((ShortComplex.moduleCat_exact_iff _).2 fun x => (ex x).1))
    ((Rep.mono_iff_injective _).2 inj) ((Rep.epi_iff_surjective _).2 su)
  refine ⟨fun n => ?_, ?_⟩
  · have := groupHomology.isIso_δ_of_isZero h (n + 1) (z _) (z _)
    exact (asIso (groupHomology.δ h (n + 1 + 1) (n + 1) rfl)).isZero_iff
  have := groupHomology.mono_δ_of_isZero h 0 (z _)
  have a : Mono (groupHomology.map (.id G) (A := .of α) (B := .of β) (Rep.ofHom f) 0) ↔ groupHomology.δ h (0 + 1) 0 rfl = 0 :=
    (groupHomology.mapShortComplex₁_exact h rfl).mono_g_iff
  rw [← mono_comp_iff_of_mono _ (groupHomology.H0Iso _).hom, groupHomology.map_id_comp_H0Iso_hom, mono_comp_iff_of_isIso, ModuleCat.mono_iff_injective,
    injective_iff_map_eq_zero] at a
  exact .trans ⟨fun k => k.eq_of_src _ _, IsZero.of_mono_eq_zero (groupHomology.δ h (0 + 1) 0 rfl)⟩ (a.symm.trans (Coinvariants.mk_surjective α).forall)

def subRep (τ : Representation R G M) (S : AddSubgroup M) (st : ∀ g, ∀ x ∈ S, τ g x ∈ S) : Representation ℤ G S where
  toFun g := (AddMonoidHom.mk' (fun x : S => (⟨τ g x, st g x x.2⟩ : S)) (by simp)).toIntLinearMap
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

variable [DifferentialGrading M] [DifferentialGrading N] [DifferentialGrading N']

structure Cover (τ : Representation R G M) (π : M →ₗ[R] N) : Prop where
  up : IsDifferentialGraded R M
  down : IsDifferentialGraded R N
  act : ∀ g, IsHom 0 (τ g)
  hom : IsHom 0 π
  surj : Function.Surjective π
  inv : ∀ g x, π (τ g x) = π x
  ker : ∀ {V : Type} [AddCommGroup V] (φ : M →+ V), (∀ g x, φ (τ g x) = φ x) → ∀ x, π x = 0 → φ x = 0
  free : ∃ j : M →ₗ[R] G →₀ M, (∀ g x, j (τ g x) = (j x).mapDomain (· * g⁻¹)) ∧ ∀ x, ((j x).sum fun g y => τ g⁻¹ y) = x

namespace Cover
variable {τ : Representation R G M} {π : M →ₗ[R] N} (c : Cover τ π) {n : ℤ}
include c

theorem mem (g x) (m : x ∈ DifferentialGrading.X n) : τ g x ∈ DifferentialGrading.X n := by simpa using (c.act g).deg m
theorem part (g x) : τ g (c.up.part n x) = c.up.part n (τ g x) := by simpa using (c.act g).deg.map_part c.up c.up n x

theorem lift {y : N} (m : y ∈ DifferentialGrading.X n) : ∃ x ∈ DifferentialGrading.X n, π x = y := by
  obtain ⟨x, rfl⟩ := c.surj y
  exact ⟨_, c.up.part_mem n x, by rw [c.hom.deg.map_part c.up c.down, add_zero, c.down.part_self m]⟩

theorem of_subgroup [Finite G] {τ' : Representation R G' M} {π' : M →ₗ[R] N'} (c' : Cover τ' π') (P : Subgroup G) (u : IsUnit (P.index : R))
    (le : ∀ g ∈ P, ∃ h, τ g = τ' h) (ge : ∀ h, ∃ g, τ' h = τ g) (ex : ExactAt N' n) : ExactAt N n := fun y my cl => by
  have := Fintype.ofFinite (G ⧸ P)
  obtain ⟨x, m, rfl⟩ := c.lift my
  obtain ⟨T, hT⟩ : ∃ T : M →ₗ[R] M, ∀ x, T x = ∑ q : G ⧸ P, τ q.out⁻¹ x := ⟨∑ q : G ⧸ P, τ q.out⁻¹, by simp⟩
  have k : π' (T (d x)) = 0 := c.ker (π' ∘ₗ T).toAddMonoidHom (fun g x => by
    show π' (T _) = π' (T _)
    simp only [hT, map_sum]
    refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_).symm
    obtain ⟨h, e⟩ := le _ (QuotientGroup.eq.1 ((QuotientGroup.out_eq' (g • q)).trans (MulAction.Quotient.mk_smul_out P g q).symm))
    rw [← c'.inv h, ← e]; simp) _ (c.hom.comm x ▸ cl)
  obtain ⟨y, e⟩ := ex (π' (T x)) (by rw [hT, ← add_zero n]; exact c'.hom.deg (sum_mem fun _ _ => c.mem _ _ m))
    (by rw [c'.hom.comm, ← k]; simp only [hT, map_sum, (c.act _).comm])
  obtain ⟨y, rfl⟩ := c'.surj y
  have k : π (d y - T x) = 0 := c'.ker π.toAddMonoidHom (fun h x => by obtain ⟨g, e⟩ := ge h; rw [e]; exact c.inv g x) _ (by simp [← c'.hom.comm, e])
  obtain ⟨r, hr⟩ := u.exists_left_inv
  refine ⟨r • π y, ?_⟩
  rw [map_sub, sub_eq_zero] at k
  rw [c.down.d_smul, c.hom.comm, k, hT, map_sum]
  simp only [c.inv, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  exact (congrArg (· • _) hr).trans (one_smul _ _)

def chains (n : ℤ) := subRep τ (DifferentialGrading.X n) c.mem

def cycles (n : ℤ) := subRep τ (DifferentialGrading.X n ⊓ (d (M := M)).ker) fun g x m =>
  ⟨c.mem g x m.1, ((c.act g).comm x).trans ((congrArg _ m.2).trans (map_zero _))⟩

def pr (n : ℤ) : M →+ DifferentialGrading.X (M := M) n := (c.up.part n).toAddMonoidHom.codRestrict _ (c.up.part_mem n)
theorem proj_act₂ (g x) : c.pr n (τ g x) = c.chains n g (c.pr n x) := Subtype.ext (c.part g x).symm
theorem proj_val₂ (x : DifferentialGrading.X (M := M) n) : c.pr n x = x := Subtype.ext (c.up.part_self x.2)

theorem chains_acyclic (i : ℕ) : IsZero (groupHomology (.of (c.chains n)) (i + 1)) := by
  obtain ⟨j, a, b⟩ := c.free
  refine acyclic _ ((Finsupp.mapRange.addMonoidHom (c.pr n)).comp (j.toAddMonoidHom.comp (DifferentialGrading.X n).subtype)).toIntLinearMap (fun g x => ?_) (fun x => ?_) i
  · exact (congrArg (Finsupp.mapRange (c.pr n) (map_zero _)) (a g x)).trans (Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)).symm
  · show (Finsupp.mapRange (c.pr n) (map_zero _) (j x)).sum _ = _
    rw [Finsupp.sum_mapRange_index (by simp)]
    simp only [← c.proj_act₂, ← map_finsuppSum, b, c.proj_val₂]

theorem mk_eq_zero (x : DifferentialGrading.X (M := M) n) : Coinvariants.mk (c.chains n) x = 0 ↔ π x = 0 :=
  ⟨fun e => (congrArg (Coinvariants.lift _ (π.toAddMonoidHom.comp (DifferentialGrading.X n).subtype).toIntLinearMap fun g => LinearMap.ext fun x => c.inv g x) e).trans (map_zero _),
    fun e => (congrArg _ (c.proj_val₂ x).symm).trans <|
      c.ker ((Coinvariants.mk (c.chains n)).toAddMonoidHom.comp (c.pr n)) (by simp [c.proj_act₂]) _ e⟩

theorem step (ex : ∀ m ≥ n, ExactAt M m) : (∀ i, IsZero (groupHomology (.of (c.cycles n)) (i + 1 + 1)) ↔ IsZero (groupHomology (.of (c.cycles (n + 1))) (i + 1))) ∧
    (IsZero (groupHomology (.of (c.cycles n)) 1) ↔ ExactAt N (n + 1 + 1)) := by
  let D (n : ℤ) : (c.chains (n + 1)).IntertwiningMap (c.cycles n) :=
    ⟨(((d (M := M)).comp (DifferentialGrading.X (n + 1)).subtype).codRestrict (DifferentialGrading.X n ⊓ (d (M := M)).ker) fun x => by exact ⟨by simpa using c.up.d_mem x.2, c.up.dd _⟩).toIntLinearMap,
      fun g => LinearMap.ext fun x => Subtype.ext ((c.act g).comm x)⟩
  have su (m) (l : n ≤ m) : Function.Surjective (D m) := fun z =>
    let ⟨y, a, b⟩ := c.up.exists_homog z.2.1 (ex m l z z.2.1 z.2.2); ⟨⟨y, a⟩, Subtype.ext b⟩
  have le : DifferentialGrading.X (n + 1) ⊓ (d (M := M)).ker ≤ DifferentialGrading.X (n + 1) := inf_le_left
  have k := shift (α := c.cycles (n + 1)) (β := c.chains (n + 1)) ⟨(AddSubgroup.inclusion le).toIntLinearMap, fun _ => rfl⟩ (D n) (AddSubgroup.inclusion_injective le)
    (fun x => ⟨fun e => ⟨⟨x, x.2, congrArg Subtype.val e⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact Subtype.ext z.2.2⟩) (su n le_rfl) c.chains_acyclic
  refine ⟨k.1, k.2.trans ⟨fun h y my cl => ?_, fun h z e => ?_⟩⟩
  · obtain ⟨x, m, rfl⟩ := c.lift my
    have le : Coinvariants.ker (c.cycles (n + 1)) ≤ (LinearMap.ker (π.toAddMonoidHom.comp (DifferentialGrading.X (n + 1 + 1)).subtype).toIntLinearMap).map (D (n + 1)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨g, z⟩, rfl⟩
      obtain ⟨y, rfl⟩ := su _ (by omega) z
      exact ⟨c.chains _ g y - y, show π (τ g y - y) = 0 by simp [c.inv], Subtype.ext (show d (τ g y - y) = τ g (d y.1) - d y.1 by simp [(c.act g).comm])⟩
    obtain ⟨u, a, b⟩ := le ((Coinvariants.mk_eq_zero _).1 (h (D _ ⟨x, m⟩) ((c.mk_eq_zero _).2 ((c.hom.comm x).symm.trans cl))))
    obtain ⟨y, e⟩ := ex _ (by omega) _ (sub_mem m u.2) (by rw [map_sub, sub_eq_zero]; exact (congrArg Subtype.val b).symm)
    exact ⟨π y, by rw [c.hom.comm, e, map_sub, show π u = 0 from a, sub_zero]⟩
  · obtain ⟨x, rfl⟩ := su _ (by omega) z
    obtain ⟨y, e⟩ := h (π x) (by simpa using c.hom.deg x.2) ((c.hom.comm _).trans ((c.mk_eq_zero _).1 e))
    obtain ⟨y, rfl⟩ := c.surj y
    have z : D (n + 1) (c.pr _ (d y)) = 0 := Subtype.ext ((c.up.d_part _ _).trans (by simp [c.up.dd]))
    have := c.ker (.mk' (fun x => Coinvariants.mk (c.cycles (n + 1)) (D _ (c.pr _ x))) (by simp))
      (by simp [c.proj_act₂, IntertwiningMap.isIntertwining]) (x - d y) (by simp [← c.hom.comm, e])
    simpa only [AddMonoidHom.mk'_apply, map_sub, z, map_zero, sub_zero, c.proj_val₂] using this

theorem homology (i : ℕ) (ex : ∀ m ≥ n, ExactAt M m) : IsZero (groupHomology (.of (c.cycles n)) (i + 1)) ↔ ExactAt N (n + i + 2) := by
  induction i generalizing n with
  | zero => exact (c.step ex).2.trans (by rw [iff_iff_eq]; congr 1; omega)
  | succ i ih => exact (((c.step ex).1 i).trans (ih fun m l => ex m (by omega))).trans (by rw [iff_iff_eq]; congr 1; omega)

end Cover

variable {Γ I A : Type} [Group Γ] [AddCommGroup A] [Module R A] {Φ : Sys R Γ I A}
open Sys

theorem exists_cover (v : Φ.Valid) : ∃ τ : Representation R Γ (Φ.res (⊥ : Subgroup Γ).subtype).Ch,
    ∀ {G : Type} [Group G] (ι : G →* Γ), Function.Injective ι → ∃ π : _ →ₗ[R] (Φ.res ι).Ch, Cover (τ.comp ι) π := by
  obtain ⟨τ, k⟩ := v.exists_deck (⊥ : Subgroup Γ).subtype (.id Γ) Subtype.val_injective (by simp) Function.surjective_id
  have u := v.res (⊥ : Subgroup Γ).subtype Subtype.val_injective
  have hτ (γ s a) : (Φ.res _).of (s.map (Φ.act γ)) (Φ.ρ γ a) = τ γ (Sys.of _ s a) := ((k γ).2.2 s a).symm
  refine ⟨τ, fun {G} _ ι inj => ?_⟩
  have w := v.res ι inj
  have o := (Φ.res (⊥ : Subgroup Γ).subtype).isCo_of
  have m : (Φ.res (⊥ : Subgroup Γ).subtype).IsMap (Φ.res ι) 1 id id :=
    ⟨fun γ _ => by simp [Subsingleton.elim γ 1], fun _ _ => ⟨by simp, by simp⟩, fun γ => by simp [Subsingleton.elim γ 1], by simp, by simp⟩
  have e {s a} (h : a ∈ Φ.sub s) : (Φ.res (⊥ : Subgroup Γ).subtype).map (Φ.res ι) id id (Sys.of _ s a) = Sys.of _ s a := by rw [m.map_of h, List.map_id, id]
  obtain ⟨fr, hfr⟩ := w.exists_frame
  have ra (γ) : (Φ.res ι).act γ = Φ.act (ι γ) := rfl
  simp only [ra] at hfr
  have σ : (Φ.res ι).IsCo fun s a => τ (ι (fr s)) (Sys.of _ s a) :=
    ⟨by simp, fun s => (o.post _).lin s, fun s => (o.post _).null s, fun γ s a _ _ => by by_cases n : s = [] <;> simp [n, ra, hτ, hfr]⟩
  have j : (Φ.res (⊥ : Subgroup Γ).subtype).IsCo fun s a => (Finsupp.lsingle (fr s) ∘ₗ τ (ι (fr s))) (Sys.of _ s a) :=
    ⟨by simp, fun s => (o.post _).lin s, fun s => (o.post _).null s, fun γ s a _ _ => by rw [Subsingleton.elim γ 1, u.list_one, u.ρ_one]⟩
  refine ⟨_, u.isDifferentialGraded₂, w.isDifferentialGraded₂, fun g => (k (ι g)).2.1, m.isHom u w, Ch.ind (fun s a h => ⟨_, e h⟩) ?_, fun g => Ch.ind (fun s a h => ?_) (by simp +contextual),
    fun φ inv x z => ?_, Sys.desc _ fun s a => (Finsupp.lsingle (fr s) ∘ₗ τ (ι (fr s))) (Sys.of _ s a),
    fun g => Ch.ind' (by simp) (fun s n a h => ?_) fun x y a b => by simp only [map_add, a, b, Finsupp.mapDomain_add],
    Ch.ind (fun s a h => by rw [j.desc_of h]; simp) fun x y a b => by rw [map_add, Finsupp.sum_add_index' (by simp) (by simp), a, b]⟩
  rotate_left
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add ..⟩
  · rw [MonoidHom.comp_apply, ← hτ, e h, e (v.sub_act _ _ _ h)]; exact w.of_act g h
  swap
  · have : ∀ x, φ ((Φ.res ι).desc (fun s a => τ (ι (fr s)) (Sys.of _ s a)) (Sys.map _ _ id id x)) = φ x :=
      Ch.ind (fun s a h => by rw [e h, σ.desc_of h]; exact inv _ _) (by simp +contextual)
    rw [← this, z, map_zero, map_zero]
  · rw [MonoidHom.comp_apply, ← hτ, j.desc_of h, j.desc_of (v.sub_act _ _ _ h)]; simp [hτ, hfr, n]

theorem exactAt_finite {p : ℕ} [Fact p.Prime] (v : Φ.Valid) (nil : IsNilpotent (p : R)) {n}
    (h : ∀ Δ : Subgroup Γ, Finite Δ → IsPGroup p Δ → ExactAt (Φ.res Δ.subtype).Ch n) [Finite G] (ι : G →* Γ) (inj : Function.Injective ι) :
    ExactAt (Φ.res ι).Ch n := by
  obtain ⟨τ, k⟩ := exists_cover v
  have P : Sylow p G := default
  obtain ⟨π, c⟩ := k ι inj
  obtain ⟨π', c'⟩ := k (P.1.map ι).subtype Subtype.val_injective
  obtain ⟨e, nil⟩ := nil
  refine c.of_subgroup c' P ?_ (fun g m => ⟨⟨_, g, m, rfl⟩, rfl⟩) (by rintro ⟨_, g, m, rfl⟩; exact ⟨g, rfl⟩)
    (h _ (.of_surjective _ (ι.subgroupMap_surjective P)) (P.2.map ι))
  exact isCoprime_zero_left.1 (nil ▸ ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 P.not_dvd_index).cast.pow_left)

theorem exactAt_of_hDim (v : Φ.Valid) {b e : ℕ} (dim : HasHomologicalDimensionLE Γ b) (h : ∀ Δ : Subgroup Γ, Finite Δ → ∀ n > (e : ℤ), ExactAt (Φ.res Δ.subtype).Ch n)
    {n : ℤ} (l : e + b + 2 < n) : ExactAt Φ.Ch n := by
  obtain ⟨τ, k⟩ := exists_cover v
  obtain ⟨π, c⟩ := k (.id Γ) Function.injective_id
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = e + 1 + i + 2 := ⟨(n - e - 3).toNat, by omega⟩
  have ex (m) (l : m ≥ (e + 1 : ℤ)) := h ⊥ inferInstance m l
  refine (c.homology i ex).1 (dim _ _ (fun F fin j l => ?_) _ (by omega))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l.ne'
  obtain ⟨π', c'⟩ := k F.subtype Subtype.val_injective
  exact (c'.homology j ex).2 (h F fin _ (by omega))

end ArtinAllFields.Ch.Syzygy₂
