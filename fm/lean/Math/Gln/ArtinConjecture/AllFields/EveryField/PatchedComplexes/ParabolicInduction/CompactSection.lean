import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.CompactInduction
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.Par
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Function Topology
variable {p N M : ℕ} {K R R' H : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {X : Side p K} {S T Q : Set (Pl K)}
  {B : Blk N M K} {v : Pl K} {b b' : GA K N} {g g' : GA K M} {t u : Fin N → (Af K)ˣ}
  [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] {δ : Fin N → (Af K)ˣ →* Rˣ} {V : Rep.{0} R (GA K M)}

variable (X T δ B V) in
structure IsPar (f : GA K N → V) : Prop where
  off : ∀ a, f (part T a) = f a
  eqv : ∀ {b g t}, B.IsTri X b g t → ∀ a, ((X.wt T δ t)⁻¹ * nu R X B g).val • V.ρ g (f (a * b)) = f a
  sm : ∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a

variable (X T δ) in
structure IsPs (f : GA K N → R) : Prop where
  off : ∀ a, f (part T a) = f a
  eqv : ∀ {b t}, X.IsTri b t → ∀ a, f (a * b) = X.wt T δ t * f a
  sm : ∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a

theorem mem_rel (fin : B.V.Finite) {r} : (b, g, r) ∈ parRel X T δ B ↔ ∃ t, B.IsTri X (part T b) g t ∧ r = ((X.wt T δ t)⁻¹ * nu R X B g).val := by
  rw [nu_eq X fin, ← finprod_mem_eq_finite_toFinset_prod]; rfl

theorem mem_par (fin : T.Finite) (le : B.V ⊆ T) {f} : f ∈ indSub (parRel X T δ B) V ↔ IsPar X T B δ V f := by
  replace fin := fin.subset le
  refine ⟨fun h => ?_, fun h => ⟨fun ⟨b, g, r⟩ m a => ?_, h.sm, _, isCompact_cong (p := 1), fun a n => ?_⟩⟩
  · have off := apply_part (T := T) (fun b => (mem_rel fin).2 ⟨1, by simp [part_part, tri_one]⟩) h
    refine ⟨off, fun {b g t} k a => .trans ?_ (h.1 _ ((mem_rel fin).2 ⟨_, tri_on k le, rfl⟩) a), h.2.1⟩
    rw [wt_part, Set.inter_self]
  · obtain ⟨t, k, rfl⟩ := (mem_rel fin).1 m
    simpa only [← map_mul, h.off] using h.eqv k (part T a)
  · obtain ⟨b, m, c⟩ := BorelIwasawa.iwasawa a
    obtain ⟨g, t, k⟩ := exists_tri X fin (borel_le_parabolic m)
    exact (n _ ((mem_rel fin).2 ⟨_, tri_on k le, rfl⟩) c).elim

variable (N K) in
def noBlk : Blk N 0 K := ⟨∅, 0, by simp⟩

omit [Fact p.Prime] in
theorem noBlk_tri {g} : (noBlk N K).IsTri X b g t ↔ X.IsTri b t :=
  ⟨fun h i j l => ArtinSoluble.Z.K.Ad.ev_ext fun v => h.tri v i j l (·.1.1),
    fun h => ⟨Subsingleton.elim _ _, fun _ m => m.elim, fun _ _ m => m.1.elim, fun v i j l _ => congrArg (ev v) (h i j l)⟩⟩

theorem ps_eq : indSub (psRel X T δ) (.trivial R Unit R) = indSub (parRel X T δ (noBlk N K)) (.trivial R _ R) := by
  have e (P : GA K N → R → Prop) : (∀ b ∈ psRel X T δ, P b.1 b.2.2) ↔ ∀ b ∈ parRel X T δ (noBlk N K), P b.1 b.2.2 := by
    simp only [psRel, parRel, noBlk_tri]; simp [noBlk]
  ext f
  exact (e fun b r => ∀ a, r • f (a * b) = f a).and (and_congr_right' (exists_congr fun C => and_congr_right'
    (forall_congr' fun a => imp_congr_left (e fun b _ => a * b ∉ C))))

theorem mem_ps (fin : T.Finite) {f} : f ∈ indSub (psRel X T δ) (.trivial R Unit R) ↔ IsPs X T δ f := by
  rw [ps_eq, mem_par (B := noBlk N K) fin (Set.empty_subset _)]
  have : nu R X (noBlk N K) = 1 := by simp [nu, noBlk]
  exact ⟨fun h => ⟨h.off, fun k a => by simp [← h.eqv (g := 1) (noBlk_tri.2 k) a], h.sm⟩,
    fun h => ⟨h.off, fun k a => by simp [this, h.eqv (noBlk_tri.1 k)], h.sm⟩⟩

variable (X T δ) in
def psEquiv : ps X T δ ≃ₗ[R] (par X T δ (noBlk N K)).obj (.trivial R _ R) := .ofEq _ _ ps_eq

theorem isSm_trivial_rep : IsSmoothRep (.trivial R (GA K M) R) := fun _ => .of_forall fun _ => rfl

theorem lc_apply {Y Z A : Type} [TopologicalSpace Y] {F : Y → Z → A} (h : ∀ z, IsLocallyConstant (F · z)) {f : Y → Z} (k : IsLocallyConstant f) :
    IsLocallyConstant fun y => F y (f y) := (IsLocallyConstant.iff_eventually_eq _).2 fun y => by
  filter_upwards [k.eventually_eq y, (h (f y)).eventually_eq y] with x a b; rw [a, b]

theorem lc_orbit (h : IsSmoothRep V) (w) : IsLocallyConstant (V.ρ · w) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
  rw [← map_mul_left_nhds_one, Filter.eventually_map]; exact (h w).mono fun x e => by simp [e]

variable (X T B) in
structure IsSec (C : Set (GA K N)) : Prop where
  compact : IsCompact C
  meets : ∀ a, ∃ h, part T h ∈ blockParabolicSubgroup₃ B ∧ a * h ∈ C
  basis : ∃ (ι : Type) (e : ι → C → ℤ), ∀ (R W : Type) [CommRing R] [AddCommGroup W] [Module R W],
    ∃ E : (ι →₀ W) ≃ₗ[R] LocallyConstant C W, ∀ k w c, E (.single k w) c = e k c • w
  equiv : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (δ : Fin N → _ →* Rˣ), IsNilpotent (p : R) → (∀ i, IsLocallyConstant (δ i ∘ part T)) → ∀ V, IsSmoothRep V →
    ∃ e : (par X T δ B).obj V ≃ₗ[R] LocallyConstant C V, ∀ f c, e f c = f.1 c

variable (X) (fin : T.Finite) (nil : IsNilpotent (p : R)) (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) (le : B.V ⊆ T)
include fin nil sm le

theorem exists_rep (h : IsSmoothRep V) : ∃ A : Representation R ((blockParabolicSubgroup₃ B).comap (part T)) V, (∀ w, IsLocallyConstant (A · w)) ∧
    (∀ b ∈ parRel X T δ B, ∃ m, ∀ w, b.2.2 • V.ρ b.2.1 w = A ⟨b.1, m⟩ w) ∧ ∀ b ∈ (blockParabolicSubgroup₃ B).comap (part T), ∃ x, (b, x) ∈ parRel X T δ B := by
  replace fin := fin.subset le
  obtain ⟨π, τ, cπ, cτ, k⟩ := exists_proj X fin
  obtain ⟨χ, lc, e⟩ : ∃ χ : blockParabolicSubgroup₃ B →* Rˣ, IsLocallyConstant χ ∧ ∀ b, (X.wt T δ (τ b))⁻¹ * nu R X B (π b) = χ b :=
    ⟨((X.wt T δ).comp τ)⁻¹ * (nu R X B).comp π, ((wt_smooth X nil sm).comp_continuous cτ).inv.mul ((nu_smooth X fin nil).comp_continuous cπ), fun _ => rfl⟩
  let A : Representation R (blockParabolicSubgroup₃ B) V := ⟨⟨fun b => (χ b).val • V.ρ (π b), by simp⟩, by simp only [map_mul, Units.val_mul, smul_mul_smul_comm, implies_true]⟩
  refine ⟨A.comp ((part T).subgroupComap _), fun w => ?_, fun ⟨b, g, r⟩ m => ?_, fun b m => ⟨_, (mem_rel fin).2 ⟨_, k ⟨_, m⟩, rfl⟩⟩⟩
  · exact (lc.comp₂ ((lc_orbit h w).comp_continuous cπ) fun r w => r.val • w).comp_continuous (f := (part T).subgroupComap (blockParabolicSubgroup₃ B))
      (((continuous_part T).comp continuous_subtype_val).subtype_mk _)
  · obtain ⟨t, h, rfl⟩ := (mem_rel fin).1 m
    replace m := tri_mem h
    obtain ⟨rfl, rfl⟩ := tri_unique h (k ⟨_, m⟩)
    exact ⟨m, fun w => by rw [e]; rfl⟩

omit nil sm in
theorem exists_sec : ∃ C, IsSec X T B C := by
  have cl : IsClosed ((blockParabolicSubgroup₃ B).comap (part T) : Set (GA K N)) := isClosed_parabolic.preimage (continuous_part T)
  obtain ⟨C, c, l, cpt, cc, lc, eq, mul, fix⟩ : ∃ (C : Set (GA K N)) (c : GA K N → C) (l : GA K N → (blockParabolicSubgroup₃ B).comap (part T)), IsCompact C ∧ Continuous c ∧
      Continuous l ∧ (∀ a, a * l a = c a) ∧ (∀ a h, h * l (a * h.1) = l a ∧ c (a * h.1) = c a) ∧ ∀ x : C, c x = x := by
    obtain ⟨σ, s⟩ := BorelIwasawa.tower.exists_sec cl
    refine ⟨σ '' cong 1 K N, fun a => ⟨σ a, let ⟨b, m, k⟩ := BorelIwasawa.iwasawa a; ⟨_, k, s.inv a b (borel_le_parabolic (BorelIwasawa.part_mem_borel m T))⟩⟩, fun a => ⟨_, s.mem a⟩⁻¹,
      isCompact_cong.image s.cont, s.cont.subtype_mk _, ((s.cont.inv.mul continuous_id).subtype_mk _).inv, by simp,
      fun a h => by simp [Subtype.ext_iff, s.inv a _ h.2, mul_assoc], ?_⟩
    rintro ⟨_, a, _, rfl⟩; exact Subtype.ext (by simpa using (s.inv (σ a) _ (s.mem a)).symm)
  have mem (a) : a * l a ∈ C := eq a ▸ (c a).2
  refine ⟨C, cpt, fun a => ⟨_, (l a).2, mem a⟩, ?_, fun R _ _ δ nil sm V h => ?_⟩
  · obtain ⟨ι, e, ind, -, h⟩ := BorelIwasawa.tower.exists_basis (R := ℤ) (χ := 1) cl .one ∅ C
    refine ⟨ι, fun k c => e k c, fun R W _ _ _ => ?_⟩
    obtain ⟨E, k⟩ : ∃ E : (ι →₀ W) →ₗ[R] LocallyConstant C W, ∀ k w c, E (.single k w) c = e k c • w :=
      ⟨Finsupp.lsum R fun k => ⟨⟨fun w => ⟨_, ((ind k).lc.comp_continuous continuous_subtype_val).comp (· • w)⟩,
        fun _ _ => LocallyConstant.ext fun _ => smul_add ..⟩, fun r w => LocallyConstant.ext fun c => smul_comm (e k c) r w⟩, fun k w c => by rw [Finsupp.lsum_single]; rfl⟩
    have ap (x c) : E x c = Cx.Ind.comb e x c := by
      induction x using Finsupp.induction_linear with
      | add x y a b => simp [a, b]
      | _ => simp [k]
    refine ⟨.ofBijective E ⟨(injective_iff_map_eq_zero E).2 fun x z => (h W).1 x fun a m => by rw [← ap x ⟨a, m⟩, z]; rfl, fun φ => ?_⟩, k⟩
    obtain ⟨x, k⟩ := (h W).2 (φ ∘ c) ⟨by simp only [comp, mul, MonoidHom.one_apply, one_smul, implies_true], φ.2.comp_continuous cc, C, cpt, fun a _ => ⟨_, mem a⟩⟩ (by simp)
    exact ⟨x, LocallyConstant.ext fun y => by rw [ap, k _ y.2, comp, fix]⟩
  obtain ⟨A, smA, rel, ex⟩ := exists_rep X fin nil sm le h
  have un {f f' : GA K N → V} (h : ∀ b ∈ parRel X T δ B, ∀ a, b.2.2 • V.ρ b.2.1 (f (a * b.1)) = f a)
      (h' : ∀ b ∈ parRel X T δ B, ∀ a, b.2.2 • V.ρ b.2.1 (f' (a * b.1)) = f' a) (e : ∀ a ∈ C, f a = f' a) (a) : f a = f' a := by
    obtain ⟨x, m⟩ := ex _ (l a).2
    rw [← h _ m, ← h' _ m, e _ (mem a)]
  let E : (par X T δ B).obj V →ₗ[R] LocallyConstant C V :=
    ⟨⟨fun f => ⟨_, (Cx.Ind.lc_of_smooth f.2.2.1).comp_continuous continuous_subtype_val⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨.ofBijective E ⟨fun f f' e => Subtype.ext (funext (un f.2.1 f'.2.1 fun a m => LocallyConstant.congr_fun e ⟨a, m⟩)), fun φ => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨f, lf, hf⟩ : ∃ f : GA K N → V, IsLocallyConstant f ∧ ∀ a, f a = A (l a) (φ (c a)) :=
    ⟨_, lc_apply (F := fun a w => A (l a) w) (fun w => (smA w).comp_continuous lc) (φ.2.comp_continuous cc), fun _ => rfl⟩
  have eqv : ∀ b ∈ parRel X T δ B, ∀ a, b.2.2 • V.ρ b.2.1 (f (a * b.1)) = f a := fun b m a => by
    obtain ⟨m, e⟩ := rel b m
    rw [e, hf, hf, ← (mul a ⟨_, m⟩).1, (mul a ⟨_, m⟩).2, map_mul]; rfl
  have : ∀ᶠ x in 𝓝 1, ∀ a ∈ C, f (x * a) - f a = 0 := cpt.eventually_forall_of_forall_eventually fun a _ => by
    simpa using ((lf.comp_continuous continuous_mul).sub (lf.comp_continuous continuous_snd)).eventually_eq (1, a)
  refine ⟨⟨f, eqv, this.mono fun x e => un (fun b m a => by rw [← mul_assoc, eqv b m]) eqv fun a m => sub_eq_zero.1 (e a m), C, cpt,
    fun a n => (ex _ (l a).2).elim fun _ m => (n _ m (mem a)).elim⟩, LocallyConstant.ext fun x => (hf x).trans ?_⟩
  simp [fix, show l x = 1 by simpa [fix] using eq x]

theorem isMod_par (h : IsSmoothRep V) [Module.Free R V] : IsMod T ((par X T δ B).obj V) := by
  obtain ⟨C, -, -, ⟨ι, _, b⟩, e⟩ := exists_sec X fin le
  exact isMod_ind (fun f => ((mem_par fin le).1 f.2).off) (.of_equiv ((b R V).choose ≪≫ₗ (e R δ nil sm V h).choose.symm))

theorem par_exact {U W : Rep.{0} R (GA K M)} (f : U ⟶ V) (g : V ⟶ W) (hU : IsSmoothRep U) (hV : IsSmoothRep V) (e : Exact f.hom g.hom) :
    Exact ((par X T δ B).map f).hom ((par X T δ B).map g).hom := fun y => by
  obtain ⟨C, s⟩ := exists_sec X fin le
  obtain ⟨E, hE⟩ := s.equiv R δ nil sm U hU
  obtain ⟨F, hF⟩ := s.equiv R δ nil sm V hV
  refine ⟨fun z => ?_, fun ⟨x, k⟩ => k ▸ Subtype.ext (funext fun a => e.apply_apply_eq_zero (x.1 a))⟩
  obtain ⟨x, k⟩ := E.surjective ((F y).map (invFun f.hom))
  refine ⟨x, F.injective (LocallyConstant.ext fun c => (hF ..).trans (show f.hom (x.1 c) = _ from ?_))⟩
  rw [← hE, k]
  exact invFun_eq (f := f.hom) ((e _).1 (by rw [hF]; exact congrFun (congrArg Subtype.val z) c))

omit fin sm le in
theorem map_eps (φ : R →+* R') (x) : Units.map φ.toMonoidHom (eps p S R x) = eps p S R' x := by
  suffices ∀ a : ℤ_[p], φ (algebraMap _ R a) = algebraMap _ R' a from Units.ext (this _)
  intro a
  obtain ⟨n, h⟩ := nil
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
  rw [sub_eq_iff_eq_add.1 e]
  simp [h, show (p : R') ^ n = 0 by simpa using congrArg φ h]

theorem exists_parabolicInduction_baseChange (φ : R →+* R') {δ' : Fin N → (Af K)ˣ →* R'ˣ} (e : ∀ i a, δ' i (part T a) = φ (δ i (part T a))) {V'} (h : IsSmoothRep V) (w : Semi φ V V') :
    ∃ w' : Semi φ ((par X T δ B).obj V) ((par X T δ' B).obj V'), (IsBC w.f → IsBC w'.f) ∧ ∀ f a, (w'.f f).1 a = w.f (f.1 a) := by
  have e (i a) : Units.map φ.toMonoidHom (δ i (part T a)) = δ' i (part T a) := Units.ext (e i a).symm
  have ch (g t) : Units.map φ.toMonoidHom ((X.wt T δ t)⁻¹ * nu R X B g) = (X.wt T δ' t)⁻¹ * nu R' X B g := by
    simp only [nu_eq X (fin.subset le), Side.wt, MonoidHom.finsetProd_apply, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply,
      MonoidHom.pow_apply, map_mul, map_inv, map_prod, map_pow, e, map_eps nil]
  have mem {f} (m : IsPar X T B δ V f) : IsPar X T B δ' V' fun a => w.f (f a) :=
    ⟨fun a => by rw [m.off], fun k a => by rw [← m.eqv k a, LinearMap.map_smulₛₗ, w.eqv, ← ch]; rfl, m.sm.mono fun x k a => by rw [k]⟩
  obtain ⟨w', k⟩ : ∃ w' : Semi φ ((par X T δ B).obj V) ((par X T δ' B).obj V'), ∀ f a, (w'.f f).1 a = w.f (f.1 a) :=
    ⟨⟨⟨⟨fun f => ⟨_, (mem_par fin le).2 (mem ((mem_par fin le).1 f.2))⟩, fun _ _ => Subtype.ext (funext fun _ => w.f.map_add ..)⟩,
      fun _ _ => Subtype.ext (funext fun _ => w.f.map_smulₛₗ ..)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨w', fun ⟨κ, b, b', hb⟩ => ?_, k⟩
  obtain ⟨C, -, -, ⟨ι, _, bas⟩, eq⟩ := exists_sec X fin le
  obtain ⟨E, hE⟩ := eq R δ nil sm V h
  obtain ⟨E', hE'⟩ := eq R' δ' (by simpa using nil.map φ) (fun i => by simpa only [comp_def, e] using (sm i).comp (Units.map φ.toMonoidHom)) V'
    (isSm_of_basis_eventually_fixed b' fun i => (h (b i)).mono fun g k => by rw [← hb, ← w.eqv, k])
  obtain ⟨F, hF⟩ := bas R V
  obtain ⟨F', hF'⟩ := bas R' V'
  refine ⟨_, (Finsupp.basis fun _ => b).map (F ≪≫ₗ E.symm), (Finsupp.basis fun _ => b').map (F' ≪≫ₗ E'.symm),
    fun i => E'.injective (LocallyConstant.ext fun c => ?_)⟩
  rw [hE', k, ← hE]; simp [hF, hF', hb]

end ArtinAllFields.EF.Sh.Par
